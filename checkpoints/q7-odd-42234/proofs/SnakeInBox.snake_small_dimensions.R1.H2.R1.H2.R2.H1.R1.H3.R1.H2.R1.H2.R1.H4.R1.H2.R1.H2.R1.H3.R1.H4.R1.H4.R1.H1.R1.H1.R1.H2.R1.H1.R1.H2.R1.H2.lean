import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2223158 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1859795) (lf 155653) (lf 155653)) (node (lf 100617059360931) (lf 3539327) (lf 100617059360931) (lf 100617059360931)) (lf 35738356228129) (lf 14832853197)) (node (node (lf 1695879) (lf 70926889590881) (lf 1695879) (lf 1695879)) (node (lf 11611234469) (lf 15033491552) (lf 11611234469) (lf 11611234469)) (lf 56630687883331) (lf 15504007363)) (node (node (lf 10268893321) (lf 3211553) (lf 10268893321) (lf 10268893321)) (node (lf 1499191) (lf 10201579544) (lf 1499191) (lf 1499191)) (lf 14027432133) (lf 136904835915945)) (node (node (lf 8191210140627843104918) (lf 3408215) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 103916399648923) (lf 138551351017536) (lf 103916399648923) (lf 103916399648923)) (lf 1810581) (lf 139104396091565))) (node (node (node (lf 172037) (lf 17249018041) (lf 172037) (lf 172037)) (node (lf 89464347790445215167578120) (lf 12482723845) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115557171377) (lf 53332690001999)) (node (node (lf 1234000593027235859) (lf 141303956119745) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 4228243499) (lf 10201735192) (lf 4228243499) (lf 4228243499)) (lf 57729796874311) (lf 1062977070778040484)) (node (node (lf 102814874558611) (lf 3178801) (lf 102814874558611) (lf 102814874558611)) (node (lf 1515577) (lf 12214255668) (lf 1515577) (lf 1515577)) (lf 7449862223) (lf 9150666052578913616040)) (node (node (lf 123708011454617) (lf 3408225) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738222026781) (lf 128657222615126) (lf 35738222026781) (lf 35738222026781)) (lf 1761433) (lf 69826438324327))) (node (node (node (lf 40134926082057) (lf 141304224768189) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034107016) (lf 15704342533) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1450199766641705027) (lf 123710025162959)) (node (node (lf 702645114753925252) (lf 3547567) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 62125695688749) (lf 14630920282) (lf 62125695688749) (lf 62125695688749)) (lf 58829979607107) (lf 1044962122311188646)) (node (node (lf 6241361941) (lf 3473723) (lf 6241361941) (lf 6241361941)) (node (lf 66524279119897) (lf 109963377180726) (lf 66524279119897) (lf 66524279119897)) (lf 53331750395977) (lf 129207851638955)) (node (node (lf 8338730055520019054755) (lf 3539307) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 139101174472861) (lf 131956428636256) (lf 139101174472861) (lf 139101174472861)) (lf 1794139) (lf 1080995317913600174))) (node (node (node (lf 1417349) (lf 1720445434923302974) (lf 1417349) (lf 1417349)) (node (lf 129205167055019) (lf 11275395112) (lf 129205167055019) (lf 129205167055019)) (lf 125907840311491) (lf 12987084341976316379168)) (node (node (lf 118208171532435) (lf 3162391) (lf 118208171532435) (lf 118208171532435)) (node (lf 132504104607917) (lf 1187966) (lf 132504104607917) (lf 132504104607917)) (lf 1053962173398212802) (lf 62129454227497)) (node (node (lf 4228128799) (lf 3342661) (lf 4228128799) (lf 4228128799)) (node (lf 1116998273120780456) (lf 125356808634426) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 8855446076609906933904) (lf 62129722662957)) (node (node (lf 56627600613411) (lf 3424633) (lf 56627600613411) (lf 56627600613411)) (node (lf 69823216705567) (lf 136355146301546) (lf 69823216705567) (lf 69823216705567)) (lf 8191345281055680184474) (lf 141303419363561)))) (node (node (node (node (lf 1204357) (lf 1024121) (lf 1204357) (lf 1204357)) (node (lf 6715398561535624495238) (lf 139269) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 70922862567457) (lf 139103053766813)) (node (node (lf 927837191354318982) (lf 70926621089889) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12685025453) (lf 15436144742) (lf 12685025453) (lf 12685025453)) (lf 127007083520195) (lf 8634112179769926238370)) (node (node (lf 1269787) (lf 3211559) (lf 1269787) (lf 1269787)) (node (lf 1396146674501730326) (lf 105564391079976) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 15906480325) (lf 132506789388457)) (node (node (lf 53330676293663) (lf 3539287) (lf 53330676293663) (lf 53330676293663)) (node (lf 105015911211163) (lf 123158724870216) (lf 105015911211163) (lf 105015911211163)) (lf 1761367) (lf 9298240007368015970476))) (node (node (node (lf 1220741) (lf 16980599003) (lf 1220741) (lf 1220741)) (node (lf 97318121824421) (lf 13422362629) (lf 97318121824421) (lf 97318121824421)) (lf 141300197728433) (lf 69825498701855)) (node (node (lf 10403111059) (lf 3162371) (lf 10403111059) (lf 10403111059)) (node (lf 11879702699) (lf 1187892) (lf 11879702699) (lf 11879702699)) (lf 12101532530700077023240) (lf 1892455)) (node (node (lf 120407194820755) (lf 3391797) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524279136309) (lf 14362001460) (lf 66524279136309) (lf 66524279136309)) (lf 14966989007) (lf 59930564976683)) (node (node (lf 1335331) (lf 3514795) (lf 1335331) (lf 1335331)) (node (lf 68723570860061) (lf 14362329174) (lf 68723570860061) (lf 68723570860061)) (lf 16711868569) (lf 69826438324271))) (node (node (node (lf 7379454313395251101828) (lf 141304224653533) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 58827831877675) (lf 16643981317) (lf 58827831877675) (lf 58827831877675)) (lf 13624729795) (lf 1008928926708973774)) (node (node (lf 47830433718291) (lf 3195149) (lf 47830433718291) (lf 47830433718291)) (node (lf 35737416605737) (lf 15302008932) (lf 35737416605737) (lf 35737416605737)) (lf 129206509478091) (lf 62129454243941)) (node (node (lf 12684861595) (lf 3309887) (lf 12684861595) (lf 12684861595)) (node (lf 66524279021593) (lf 125356540198966) (lf 66524279021593) (lf 66524279021593)) (lf 101553310987325458780586000) (lf 9224444023324234301610)) (node (node (lf 55528894308389) (lf 3375473) (lf 55528894308389) (lf 55528894308389)) (node (lf 1135011022429847708) (lf 126459138850916) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 1558297154291458122) (lf 62129722695761))) (node (node (node (lf 918828892453732484) (lf 2105473) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053944579064430763) (lf 12214919222) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 15369576645) (lf 141302345490641)) (node (node (lf 7895918115861830975622) (lf 3375385) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8855301943827497320592) (lf 102264782405656) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 6241755211) (lf 66528037642313)) (node (node (lf 4228112407) (lf 3375433) (lf 4228112407) (lf 4228112407)) (node (lf 1531963) (lf 136351925076026) (lf 1531963) (lf 1531963)) (lf 1728707) (lf 139104396091627)) (node (node (lf 56628003266595) (lf 3539321) (lf 56628003266595) (lf 56628003266595)) (node (lf 106115691405487) (lf 138554572243056) (lf 106115691405487) (lf 106115691405487)) (lf 9224371956382669815962) (lf 141303419314385)))) (node (node (node (node (lf 1335431) (lf 1024053) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 10200743941) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 96718788228421268288241696) (lf 139103322218701)) (node (node (lf 401425) (lf 141304224751857) (lf 401425) (lf 401425)) (node (lf 15906349229) (lf 16107233392) (lf 15906349229) (lf 15906349229)) (lf 127007486173379) (lf 128108474425541)) (node (node (lf 32437673615379) (lf 3375401) (lf 32437673615379) (lf 32437673615379)) (node (lf 105015777091735) (lf 123156577386536) (lf 105015777091735) (lf 105015777091735)) (lf 5436465227) (lf 136905372803273)) (node (node (lf 53330676293657) (lf 3490139) (lf 53330676293657) (lf 53330676293657)) (node (lf 9224227824150620029098) (lf 131954818023496) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1540282755446259734) (lf 69826572574827))) (node (node (node (lf 73735) (lf 16846119099) (lf 73735) (lf 73735)) (node (lf 101716705222821) (lf 14630469637) (lf 101716705222821) (lf 101716705222821)) (lf 9445602264933595545760) (lf 69825364451407)) (node (node (lf 14161240211) (lf 3227907) (lf 14161240211) (lf 14161240211)) (node (lf 11745452199) (lf 12483436602) (lf 11745452199) (lf 11745452199)) (lf 14027399365) (lf 13208364209916567142438)) (node (node (lf 981871590655615122) (lf 3408183) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 31339772715033) (lf 15435874356) (lf 31339772715033) (lf 31339772715033)) (lf 16040714443) (lf 13355938164705535279146)) (node (node (lf 11476967587) (lf 3424615) (lf 11476967587) (lf 11476967587)) (node (lf 95507501207548606221221916) (lf 128657491050586) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 2040009) (lf 132507192090831))) (node (node (node (lf 237573) (lf 1153060609606910172) (lf 237573) (lf 237573)) (node (lf 10994736874783114616866) (lf 1032197) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8338874188302428700867) (lf 1004422578034032798)) (node (node (lf 47830836371475) (lf 3326221) (lf 47830836371475) (lf 47830836371475)) (node (lf 91880723694654925561987088) (lf 15704662122) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 120410416439491) (lf 66528037642343)) (node (node (lf 14832378013) (lf 3440961) (lf 14832378013) (lf 14832378013)) (node (lf 101717107875993) (lf 136351656640566) (lf 101717107875993) (lf 101717107875993)) (lf 132506252353743) (lf 62129722712165)) (node (node (lf 125905692598437) (lf 3482023) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823350956091) (lf 138553766936676) (lf 69823350956091) (lf 69823350956091)) (lf 138003676373211) (lf 111225898279995991999184944))) (node (node (node (lf 385055) (lf 70927023841345) (lf 385055) (lf 385055)) (node (lf 3288703019) (lf 12886007872) (lf 3288703019) (lf 3288703019)) (lf 43435608825923) (lf 15101206689)) (node (node (lf 18143619768341) (lf 3490073) (lf 18143619768341) (lf 18143619768341)) (node (lf 12282388627) (lf 119856968712216) (lf 12282388627) (lf 12282388627)) (lf 7315529805) (lf 132506789404901)) (node (node (lf 10805829783) (lf 3490121) (lf 10805829783) (lf 10805829783)) (node (lf 1414164371881812010) (lf 117660629778496) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 14430134419) (lf 130307900350669)) (node (node (lf 88859811084653856798556166) (lf 3441021) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 105015911309487) (lf 16912466044) (lf 105015911309487) (lf 105015911309487)) (lf 53332555816989) (lf 9445818464107210014896)))) (node (node (node (node (lf 1597603) (lf 8121032761) (lf 1597603) (lf 1597603)) (node (lf 57728185999399) (lf 425989) (lf 57728185999399) (lf 57728185999399)) (lf 106115691421857) (lf 9298167940976811278492)) (node (node (lf 1450129) (lf 141304224686273) (lf 1450129) (lf 1450129)) (node (lf 3288719399) (lf 16912539772) (lf 3288719399) (lf 3288719399)) (lf 8486430125394151096454) (lf 130307766132901)) (node (node (lf 10404368998033204142098) (lf 3506473) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 855785096552530070) (lf 131952670539816) (lf 855785096552530070) (lf 855785096552530070)) (lf 5302214727) (lf 9150666052579048063176)) (node (node (lf 106113677910169) (lf 3342685) (lf 106113677910169) (lf 106113677910169)) (node (lf 9224227823600260169882) (lf 119861129461846) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 999917328870719638) (lf 62129856897103))) (node (node (node (lf 1122439) (lf 68726792364093) (lf 1122439) (lf 1122439)) (node (lf 8560118009301034123428) (lf 15301640197) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1597507) (lf 105784551419033653416149022)) (node (node (lf 29139004497941) (lf 3416479) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452263) (lf 13422960712) (lf 16040452263) (lf 16040452263)) (lf 8560226109437932765320) (lf 131407277777063)) (node (node (lf 6241361947) (lf 3522871) (lf 6241361947) (lf 6241361947)) (node (lf 35737953542169) (lf 16912449588) (lf 35737953542169) (lf 35737953542169)) (lf 8781650092566125297862) (lf 131407546245291)) (node (node (lf 12013854883) (lf 3359083) (lf 12013854883) (lf 12013854883)) (node (lf 139101174472891) (lf 14630764634) (lf 139101174472891) (lf 139101174472891)) (lf 15101141145) (lf 131407411994831))) (node (node (node (lf 1286289) (lf 1153060608667254972) (lf 1286289) (lf 1286289)) (node (lf 129204227498147) (lf 1187975) (lf 129204227498147) (lf 129204227498147)) (lf 11953940561512599404548) (lf 12987084341976450695248)) (node (node (lf 84023517546408279781031942) (lf 3260687) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 132503030849705) (lf 16644186232) (lf 132503030849705) (lf 132503030849705)) (lf 981897982156300482) (lf 66527500754985)) (node (node (lf 8117414157133615939732) (lf 3547567) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136902151184553) (lf 109963645616186) (lf 136902151184553) (lf 136902151184553)) (lf 132506252353737) (lf 68726792478821)) (node (node (lf 1026915284316102788) (lf 3342709) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 69823350956079) (lf 136354877866086) (lf 69823350956079) (lf 69823350956079)) (lf 122610245066955) (lf 111225898279994892218925104))) (node (node (node (lf 1433745) (lf 70927023743073) (lf 1433745) (lf 1433745)) (node (lf 7315267629) (lf 14362402902) (lf 7315267629) (lf 7315267629)) (lf 56630151028807) (lf 15772459235)) (node (node (lf 10330428896601853558792) (lf 3244315) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33538661720085) (lf 128653061865496) (lf 33538661720085) (lf 33538661720085)) (lf 14027432139) (lf 136905372803303)) (node (node (lf 14966579355) (lf 3342667) (lf 14966579355) (lf 14966579355)) (node (lf 105016045559987) (lf 126456722931776) (lf 105016045559987) (lf 105016045559987)) (lf 1728709) (lf 139104396091621)) (node (node (lf 127004935774371) (lf 3408255) (lf 127004935774371) (lf 127004935774371)) (lf 864796144299262110) (lf 15101305051) (lf 9445818463007429755056))))) (node (node (node (node (node (lf 286725) (lf 1859763) (lf 286725) (lf 286725)) (node (lf 127005338427555) (lf 57349) (lf 127005338427555) (lf 127005338427555)) (lf 35738356162593) (lf 16980353243)) (node (node (lf 1433759) (lf 70926889525345) (lf 1433759) (lf 1433759)) (node (lf 12684992683) (lf 15301640199) (lf 12684992683) (lf 12684992683)) (lf 56630687948871) (lf 15504007331)) (node (node (lf 10268876937) (lf 3277089) (lf 10268876937) (lf 10268876937)) (node (lf 34638441930775) (lf 11274715176) (lf 34638441930775) (lf 34638441930775)) (lf 14832771277) (lf 128108608430249)) (node (node (lf 1318945) (lf 3424599) (lf 1318945) (lf 1318945)) (node (lf 103916399583387) (lf 12885934144) (lf 103916399583387) (lf 103916399583387)) (lf 1613973) (lf 139104127590605))) (node (node (node (lf 303109) (lf 16712016057) (lf 303109) (lf 303109)) (node (lf 89464347826474012186542088) (lf 12483338298) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115557171361) (lf 69825498701911)) (node (node (lf 10134659219) (lf 141303419248833) (lf 10134659219) (lf 10134659219)) (node (lf 4228243495) (lf 11274616849) (lf 4228243495) (lf 4228243495)) (lf 12101532530700077023300) (lf 1044961022799544484)) (node (node (lf 120407060603027) (lf 3211569) (lf 120407060603027) (lf 120407060603027)) (node (lf 35737953558581) (lf 12482723892) (lf 35737953558581) (lf 35737953558581)) (lf 100949364644900102929465414) (lf 1925227)) (node (node (lf 8264866511433774596240) (lf 3440993) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 68723839311931) (lf 131955757547606) (lf 68723839311931) (lf 68723839311931)) (lf 15101255881) (lf 61030076833871))) (node (node (node (lf 79790579942186610048679940) (lf 139105067180253) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1400875) (lf 15704563818) (lf 1400875) (lf 1400875)) (lf 13356277955) (lf 123710025162911)) (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (node (lf 35737416622121) (lf 15033171985) (lf 35737416622121) (lf 35737416622121)) (lf 12175256455500821782594) (lf 1071984270166769830)) (node (node (lf 85837127663781805736280084) (lf 3506491) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35737953443865) (lf 117659958689846) (lf 35737953443865) (lf 35737953443865)) (lf 62127843418185) (lf 9224444023324234498250)) (node (node (lf 1351717) (lf 3309933) (lf 1351717) (lf 1351717)) (node (lf 864795044787617948) (lf 136354475212896) (lf 864795044787617948) (lf 864795044787617948)) (lf 52233044189259) (lf 1080995317645164718))) (node (node (node (lf 1417373) (lf 14093889002892771967038) (lf 1417373) (lf 1417373)) (node (lf 129205167022243) (lf 425991) (lf 129205167022243) (lf 129205167022243)) (lf 15369543875) (lf 123710025212065)) (node (node (lf 118209782145171) (lf 3211543) (lf 118209782145171) (lf 118209782145171)) (node (lf 132504104607913) (lf 92369177608216) (lf 132504104607913) (lf 132504104607913)) (lf 1679437) (lf 66527500738633)) (node (node (lf 6375612447) (lf 3162439) (lf 6375612447) (lf 6375612447)) (node (lf 1116998273120780440) (lf 126456320278586) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 8855446076609772716176) (lf 110016824868412175078228012)) (node (node (lf 30239724216359) (lf 3449251) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823216672799) (lf 138554169589866) (lf 69823216672799) (lf 69823216672799)) (lf 9224371956933029675162) (lf 141303419363505)))) (node (node (node (node (lf 1335429) (lf 991333) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 1187845) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 35737953509409) (lf 15101305037)) (node (node (lf 1187857) (lf 70926621089857) (lf 1187857) (lf 1187857)) (node (lf 15906250925) (lf 15704342535) (lf 15906250925) (lf 15906250925)) (lf 127007486189767) (lf 1876069)) (node (node (lf 32437673631771) (lf 3227943) (lf 32437673631771) (lf 32437673631771)) (node (lf 1396149973036613654) (lf 109962437656616) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 15906611405) (lf 136904835899593)) (node (node (lf 35736342732825) (lf 3359067) (lf 35736342732825) (lf 35736342732825)) (node (lf 102816351084699) (lf 125357748158536) (lf 102816351084699) (lf 102816351084699)) (lf 188022797295686) (lf 9298240007367613317292))) (node (node (node (lf 1351813) (lf 16980598971) (lf 1351813) (lf 1351813)) (node (lf 101716168335525) (lf 13422862408) (lf 101716168335525) (lf 101716168335525)) (lf 141300197728417) (lf 52232909938767)) (node (node (lf 12013723795) (lf 3187075) (lf 12013723795) (lf 12013723795)) (node (lf 11879702695) (lf 12214255633) (lf 11879702695) (lf 11879702695)) (lf 12101532530700077006856) (lf 1612349146718330950)) (node (node (lf 120409073901723) (lf 3424565) (lf 120409073901723) (lf 120409073901723)) (node (lf 35737953558569) (lf 14630469684) (lf 35737953558569) (lf 35737953558569)) (lf 16040730831) (lf 61030076604459)) (node (node (lf 2617548835) (lf 3539297) (lf 2617548835) (lf 2617548835)) (node (lf 35738221977645) (lf 123159932829786) (lf 35738221977645) (lf 35738221977645)) (lf 1843401) (lf 69826438291535))) (node (node (node (lf 237585) (lf 141304224653501) (lf 237585) (lf 237585)) (node (lf 58827831894059) (lf 16644087928) (lf 58827831894059) (lf 58827831894059)) (lf 14161600707) (lf 1008928926708973726)) (node (node (lf 30238650343447) (lf 3244301) (lf 30238650343447) (lf 30238650343447)) (node (lf 62125695672361) (lf 15435874321) (lf 62125695672361) (lf 62125695672361)) (lf 120410282221763) (lf 66527500755045)) (node (node (lf 14832345243) (lf 3350935) (lf 14832345243) (lf 14832345243)) (node (lf 106115288719529) (lf 126456051843126) (lf 106115288719529) (lf 106115288719529)) (lf 101553901283135817486237712) (lf 9224435015574619766954)) (node (node (lf 88255274414894044026257412) (lf 3408241) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1135012671898615964) (lf 128658162139236) (lf 1135012671898615964) (lf 1135012671898615964)) (lf 1558297154291458074) (lf 62129722499121))) (node (node (node (lf 253969) (lf 70927023841401) (lf 253969) (lf 253969)) (node (lf 1053944578930204834) (lf 12482723847) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 15369609413) (lf 15101305041)) (node (node (lf 7896026202252887867526) (lf 3408153) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8855301943827363070096) (lf 105563317338136) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 7315497035) (lf 66528037642281)) (node (node (lf 6375596055) (lf 3408201) (lf 6375596055) (lf 6375596055)) (node (lf 34638710399003) (lf 138550948364346) (lf 34638710399003) (lf 34638710399003)) (lf 1728659) (lf 132507057873101)) (node (node (lf 56628540137507) (lf 3187075) (lf 56628540137507) (lf 56628540137507)) (node (lf 106115691405471) (lf 16107159664) (lf 106115691405471) (lf 106115691405471)) (lf 1810525) (lf 141303419314353)))) (node (node (node (node (lf 1597575) (lf 827445) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 10201636888) (lf 1384489) (lf 1384489)) (lf 96718788228421268019740704) (lf 139103322218653)) (node (node (lf 663569) (lf 141304224751841) (lf 663569) (lf 663569)) (node (lf 8707709976289488486564) (lf 16643981319) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127008023044291) (lf 130307497681093)) (node (node (lf 50031738740763) (lf 3408169) (lf 50031738740763) (lf 50031738740763)) (node (lf 101717107859607) (lf 125355600674856) (lf 101717107859607) (lf 101717107859607)) (lf 5436465223) (lf 136905372803241)) (node (node (lf 87045020344130017658339344) (lf 3539291) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 9224227824150620029082) (lf 136352864600136) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1540282755446259734) (lf 62129856929871))) (node (node (node (lf 188423) (lf 1135045110511911098) (lf 188423) (lf 188423)) (node (lf 97318121808009) (lf 14630821978) (lf 97318121808009) (lf 97318121808009)) (lf 9445602264933595480224) (lf 69825364451359)) (node (node (lf 7748434236364146507923) (lf 3252619) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819226795) (lf 12885426193) (lf 12819226795) (lf 12819226795)) (lf 15638012101) (lf 1612349146650951718)) (node (node (lf 981886983818403986) (lf 3424567) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 66524279136297) (lf 15704342580) (lf 66524279136297) (lf 66524279136297)) (lf 14966972615) (lf 1630363545428901930)) (node (node (lf 12013838499) (lf 3457383) (lf 12013838499) (lf 12013838499)) (node (lf 95509714816837451367415836) (lf 131956025983066) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 1646745) (lf 132507192090799))) (node (node (node (lf 368645) (lf 1153060609606910140) (lf 368645) (lf 368645)) (node (lf 102816082665643) (lf 1089662) (lf 102816082665643) (lf 102816082665643)) (lf 1613893) (lf 1843297)) (node (node (lf 47832446984211) (lf 3162383) (lf 47832446984211) (lf 47832446984211)) (node (lf 91882494649641645491191824) (lf 16107044881) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 129206509461699) (lf 62129454243913)) (node (node (lf 12684861589) (lf 3473729) (lf 12684861589) (lf 12684861589)) (node (lf 136901614297257) (lf 138550679928886) (lf 136901614297257) (lf 136901614297257)) (lf 123709085556937) (lf 68727060930667)) (node (node (lf 774711505958748292) (lf 3506545) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 35738356211759) (lf 15301853284) (lf 35738356211759) (lf 35738356211759)) (lf 122610379350171) (lf 111225344864161882050265136))) (node (node (node (lf 647199) (lf 70927023808625) (lf 647199) (lf 647199)) (node (lf 7315234859) (lf 13422362631) (lf 7315234859) (lf 7315234859)) (lf 47833655337027) (lf 17248821409)) (node (node (lf 13745439023113) (lf 3522841) (lf 13745439023113) (lf 13745439023113)) (node (lf 12550824099) (lf 123155503644696) (lf 12550824099) (lf 12550824099)) (lf 6241755205) (lf 136904835916005)) (node (node (lf 12819112095) (lf 3539273) (lf 12819112095) (lf 12819112095)) (node (lf 1414164371881811994) (lf 119859653066816) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 14698569923) (lf 130307900350637)) (node (node (lf 88859811120685952352403462) (lf 3506557) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 105015911309471) (lf 68725987057741) (lf 8892402629997261095088)))) (node (node (node (node (lf 873787397950718084) (lf 1693423836756508728) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 57727649128485) (lf 1089588) (lf 57727649128485) (lf 57727649128485)) (lf 141300197744829) (lf 1826911)) (node (node (lf 1712273) (lf 141304224555201) (lf 1712273) (lf 1712273)) (node (lf 4228259887) (lf 1032199) (lf 4228259887) (lf 4228259887)) (lf 8486466154191170060422) (lf 128108474179749)) (node (node (lf 87421711769747) (lf 3522857) (lf 87421711769747) (lf 87421711769747)) (node (lf 828762948696850582) (lf 136350717116456) (lf 828762948696850582) (lf 828762948696850582)) (lf 6375989323) (lf 8855486620552901755048)) (node (node (lf 123708011454623) (lf 3318163) (lf 123708011454623) (lf 123708011454623)) (node (lf 1548349) (lf 123159664394326) (lf 1548349) (lf 1548349)) (lf 1843415) (lf 62129856897071))) (node (node (node (lf 1237127) (lf 14020102025498287898684) (lf 1237127) (lf 1237127)) (node (lf 8560081976655523119240) (lf 15301910628) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 4765294659) (lf 123710025195735)) (node (node (lf 10268876947) (lf 3449251) (lf 10268876947) (lf 10268876947)) (node (lf 16040583343) (lf 14362001425) (lf 16040583343) (lf 16040583343)) (lf 1663051) (lf 131407143297191)) (node (node (lf 4093911069) (lf 3359035) (lf 4093911069) (lf 4093911069)) (node (lf 66524816023605) (lf 1032244) (lf 66524816023605) (lf 66524816023605)) (lf 1712209) (lf 130307900137643)) (node (node (lf 15235080355) (lf 3391851) (lf 15235080355) (lf 15235080355)) (node (lf 139100906021037) (lf 125359358771296) (lf 139100906021037) (lf 139100906021037)) (lf 16711950489) (lf 131407411994799))) (node (node (node (lf 1417361) (lf 69826438225983) (lf 1417361) (lf 1417361)) (node (lf 129205167038635) (lf 10200743943) (lf 129205167038635) (lf 129205167038635)) (lf 13490495683) (lf 12987084341976450695200)) (node (node (lf 100615582834835) (lf 3293455) (lf 100615582834835) (lf 100615582834835)) (node (lf 132504104607919) (lf 16912449553) (lf 132504104607919) (lf 132504104607919)) (lf 1053955576194228418) (lf 57731273269289)) (node (node (lf 1302559) (lf 3424579) (lf 1302559) (lf 1302559)) (node (lf 136902151184537) (lf 117660227125306) (lf 136902151184537) (lf 136902151184537)) (lf 8265082710607389065360) (lf 68726792478797)) (node (node (lf 1368103) (lf 3252619) (lf 1368103) (lf 1368103)) (node (lf 69823350956063) (lf 138553901154406) (lf 69823350956063) (lf 69823350956063)) (lf 122610245001371) (lf 132507192107241))) (node (node (node (lf 1695889) (lf 70927023743041) (lf 1695889) (lf 1695889)) (node (lf 4094009381) (lf 14630469639) (lf 4094009381) (lf 4094009381)) (lf 56630687899719) (lf 15369789635)) (node (node (lf 10330428900450345598984) (lf 3277083) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4094074917) (lf 131951596797976) (lf 4094074917) (lf 4094074917)) (lf 13758980293) (lf 132506789404873)) (node (node (lf 12819095703) (lf 3490127) (lf 12819095703) (lf 12819095703)) (node (lf 105016045559979) (lf 128655746220096) (lf 105016045559979) (lf 105016045559979)) (lf 14832787653) (lf 132507057823949)) (node (node (lf 100617059377319) (lf 3441023) (lf 100617059377319) (lf 100617059377319)) (lf 864796144030826654) (lf 123709890977997) (lf 2056419))))) (node (node (node (node (node (lf 548869) (lf 1728691) (lf 548869) (lf 548869)) (node (lf 127005875298467) (lf 1105925) (lf 127005875298467) (lf 127005875298467)) (lf 35738222010401) (lf 14832853149)) (node (node (lf 1695903) (lf 70926889525313) (lf 1695903) (lf 1695903)) (node (lf 15906218155) (lf 15301927012) (lf 15906218155) (lf 15906218155)) (lf 98531217821735768159698950) (lf 15772442819)) (node (node (lf 12416393353) (lf 3309861) (lf 12416393353) (lf 12416393353)) (node (lf 1396149973103861798) (lf 100066832859176) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 15906513101) (lf 136905372803301)) (node (node (lf 35736342749209) (lf 3473751) (lf 35736342749209) (lf 35736342749209)) (node (lf 105015911276715) (lf 117661166649416) (lf 105015911276715) (lf 105015911276715)) (lf 14832672917) (lf 139104127590573))) (node (node (node (lf 565253) (lf 140754200363192) (lf 565253) (lf 565253)) (node (lf 89464347826477860678582280) (lf 12885426181) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 141300197728441) (lf 53332690001951)) (node (node (lf 10403094675) (lf 1157563658807279808) (lf 10403094675) (lf 10403094675)) (node (lf 7449468967) (lf 11275477032) (lf 7449468967) (lf 7449468967)) (lf 12101424440460528091144) (lf 1062975421309026468)) (node (node (lf 120409073885339) (lf 3309873) (lf 120409073885339) (lf 120409073885339)) (node (lf 31339772813353) (lf 12885426228) (lf 31339772813353) (lf 31339772813353)) (lf 14027448523) (lf 61030211084363)) (node (node (lf 8265006124671624741008) (lf 3473761) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 33539064504349) (lf 136353804124246) (lf 33539064504349) (lf 33539064504349)) (lf 16711950551) (lf 61030076833839))) (node (node (node (lf 6198790635083801870468) (lf 139105067180221) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 32438747504683) (lf 16107044869) (lf 32438747504683) (lf 32438747504683)) (lf 13624713411) (lf 122610245099727)) (node (node (lf 17044108140563) (lf 3178761) (lf 17044108140563) (lf 17044108140563)) (node (lf 62125695688745) (lf 15033573472) (lf 62125695688745) (lf 62125695688745)) (lf 12175328513094859710530) (lf 1071983720075411622)) (node (node (lf 10805813403) (lf 3522875) (lf 10805813403) (lf 10805813403)) (node (lf 66524816023593) (lf 119858981978166) (lf 66524816023593) (lf 66524816023593)) (lf 62128917192781) (lf 9224444023324234498218)) (node (node (lf 29139809902627) (lf 3342701) (lf 29139809902627) (lf 29139809902627)) (node (lf 1135012671898730668) (lf 138553498501216) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 51133398212635) (lf 1076488969238724782))) (node (node (node (lf 1679517) (lf 14093889002892771967038) (lf 1679517) (lf 1679517)) (node (lf 837765199746654370) (lf 1105972) (lf 837765199746654370) (lf 837765199746654370)) (lf 13758963909) (lf 15101321425)) (node (node (lf 118209782210711) (lf 3227927) (lf 118209782210711) (lf 118209782210711)) (node (lf 7084346957107568115856) (lf 10200973336) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 5436448843) (lf 66527500738601)) (node (node (lf 2080595991) (lf 3227975) (lf 2080595991) (lf 2080595991)) (node (lf 1116994424628641944) (lf 128655343566906) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 1761491) (lf 110016824881924623227781164)) (node (node (lf 56628003282983) (lf 3473785) (lf 56628003282983) (lf 56628003282983)) (node (lf 96111964126363120197550110) (lf 15704506474) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 9224371956933029609626) (lf 141303419347121)))) (node (node (node (node (lf 1597573) (lf 991285) (lf 1597573) (lf 1597573)) (node (lf 8486322021408760414342) (lf 1089553) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 70922862469153) (lf 16980386013)) (node (node (lf 139273) (lf 70926620958785) (lf 139273) (lf 139273)) (node (lf 12684992677) (lf 15704580202) (lf 12684992677) (lf 12684992677)) (lf 127008023060679) (lf 59930162274341)) (node (node (lf 50029859676187) (lf 3260711) (lf 50029859676187) (lf 50029859676187)) (node (lf 101717107957927) (lf 117659019165736) (lf 101717107957927) (lf 101717107957927)) (lf 8707854109071898132676) (lf 136904835899561)) (node (node (lf 53328528777241) (lf 3391835) (lf 53328528777241) (lf 53328528777241)) (node (lf 138001260044443) (lf 126457259802696) (lf 138001260044443) (lf 138001260044443)) (lf 188022797295638) (lf 1957999))) (node (node (node (lf 1613957) (lf 16846250203) (lf 1613957) (lf 1613957)) (node (lf 92919941079177) (lf 14362001413) (lf 92919941079177) (lf 92919941079177)) (lf 7121298999747529801888) (lf 69825364451415)) (node (node (lf 14161207443) (lf 3195139) (lf 14161207443) (lf 14161207443)) (node (lf 12819243183) (lf 12215001142) (lf 12819243183) (lf 12819243183)) (lf 13490512069) (lf 1612349146718330918)) (node (node (lf 120409073868947) (lf 3506485) (lf 120409073868947) (lf 120409073868947)) (node (lf 35737953558553) (lf 15033172020) (lf 35737953558553) (lf 35737953558553)) (lf 13893198023) (lf 1630363545496281162)) (node (node (lf 2886000675) (lf 3359079) (lf 2886000675) (lf 2886000675)) (node (lf 35738221977629) (lf 125358956118106) (lf 35738221977629) (lf 35738221977629)) (lf 2040033) (lf 69826438291503))) (node (node (node (lf 368657) (lf 141304224522429) (lf 368657) (lf 368657)) (node (lf 58827831861283) (lf 16912449541) (lf 58827831861283) (lf 58827831861283)) (lf 15235342531) (lf 1008928926708908190)) (node (node (lf 47830836387863) (lf 3260685) (lf 47830836387863) (lf 47830836387863)) (node (lf 62126769446957) (lf 15436226662) (lf 62126769446957) (lf 62126769446957)) (lf 129206375243971) (lf 57731273498697)) (node (node (lf 10805813397) (lf 3375425) (lf 10805813397) (lf 10805813397)) (node (lf 106115288719513) (lf 128655075131446) (lf 106115288719513) (lf 106115288719513)) (lf 101553901350691461298487312) (lf 9224444022773874507946)) (node (node (lf 125905424130211) (lf 3441009) (lf 125905424130211) (lf 125905424130211)) (node (lf 1564735) (lf 131956697071716) (lf 1564735) (lf 1564735)) (lf 12765570287955624935450) (lf 62129454063665))) (node (node (node (lf 385041) (lf 70927023841393) (lf 385041) (lf 385041)) (node (lf 1053944579064422562) (lf 12483354682) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8412634141899923931268) (lf 123709890896033)) (node (node (lf 7896026205551489900678) (lf 3424537) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12550856883) (lf 109961363914776) (lf 12550856883) (lf 12550856883)) (lf 5436448837) (lf 62129453998121)) (node (node (lf 6375858207) (lf 3424585) (lf 6375858207) (lf 6375858207)) (node (lf 33539064422427) (lf 12483280954) (lf 33539064422427) (lf 33539064422427)) (lf 14698602707) (lf 132507057873069)) (node (node (lf 56628540203047) (lf 3219847) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115691372719) (lf 138555109113976) (lf 106115691372719) (lf 106115691372719)) (lf 53332555817037) (lf 132506789224625)))) (node (node (node (node (lf 1335443) (lf 1675407239156629556) (lf 1335443) (lf 1335443)) (node (lf 26940786663433) (lf 11274616837) (lf 26940786663433) (lf 26940786663433)) (lf 96718788228420168508112928) (lf 16980353229)) (node (node (lf 1187977) (lf 141304224751809) (lf 1187977) (lf 1187977)) (node (lf 1433647) (lf 16644104312) (lf 1433647) (lf 1433647)) (lf 127008023109831) (lf 130307497681061)) (node (node (lf 50031738707987) (lf 3424553) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015642742935) (lf 126455112319016) (lf 105015642742935) (lf 105015642742935)) (lf 6376005711) (lf 132506789159081)) (node (node (lf 87046201075363972919820304) (lf 3178845) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 9224227824150619963546) (lf 138551887888456) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 14967038151) (lf 62129856929839))) (node (node (node (lf 319495) (lf 2072701) (lf 319495) (lf 319495)) (node (lf 101716168319113) (lf 15033171973) (lf 101716168319113) (lf 101716168319113)) (lf 9445602264933327044768) (lf 69825364418639)) (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (node (lf 16040452267) (lf 12886089792) (lf 16040452267) (lf 16040452267)) (lf 13490495625) (lf 128108608643239)) (node (node (lf 1286173) (lf 3473719) (lf 1286173) (lf 1286173)) (node (lf 66524279136281) (lf 16107044916) (lf 66524279136281) (lf 66524279136281)) (lf 16040714439) (lf 138004750246123)) (node (node (lf 15235063971) (lf 3506535) (lf 15235063971) (lf 15235063971)) (node (lf 106115557187757) (lf 136354072559706) (lf 106115557187757) (lf 106115557187757)) (lf 2039961) (lf 132507192058063))) (node (node (node (lf 630789) (lf 1153060609606779068) (lf 630789) (lf 630789)) (node (lf 129204361732267) (lf 1187847) (lf 129204361732267) (lf 129204361732267)) (lf 55530236715075) (lf 70925010329633)) (node (node (lf 47832447049751) (lf 3211535) (lf 47832447049751) (lf 47832447049751)) (node (lf 91882494649641645356941328) (lf 16107315312) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 129207314800843) (lf 62129454243881)) (node (node (lf 14832345237) (lf 3506497) (lf 14832345237) (lf 14832345237)) (node (lf 136901614297241) (lf 12214845494) (lf 136901614297241) (lf 136901614297241)) (lf 132505178579145) (lf 62129722712141)) (node (node (lf 1026913085091496068) (lf 3539313) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 35738356211743) (lf 128658296356966) (lf 35738356211743) (lf 35738356211743)) (lf 121510733439179) (lf 111225898279995991998988336))) (node (node (node (lf 9961593105864873607174) (lf 70927023808609) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288703013) (lf 13422878792) (lf 3288703013) (lf 3288703013)) (lf 56629748359235) (lf 9445746397716005126304)) (node (node (lf 18143619768329) (lf 3162395) (lf 18143619768329) (lf 18143619768329)) (node (lf 12550824083) (lf 125354526933016) (lf 12550824083) (lf 12550824083)) (lf 7315497029) (lf 128108608659657)) (node (node (lf 10671579287) (lf 3162443) (lf 10671579287) (lf 10671579287)) (node (lf 1414163272302936090) (lf 123158187999296) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 14698569875) (lf 139104127639757)) (node (node (lf 96218610196643) (lf 3359103) (lf 96218610196643) (lf 96218610196643)) (lf 864796144299327662) (lf 68725987057693) (lf 9445818464107209818288)))) (node (node (node (node (lf 1089541) (lf 17249018089) (lf 1089541) (lf 1089541)) (node (lf 89462576903014139050622984) (lf 12214255621) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 141300197744817) (lf 53332690034775)) (node (node (lf 1204243) (lf 141303956250849) (lf 1204243) (lf 1204243)) (node (lf 7449485359) (lf 1106046) (lf 7449485359) (lf 7449485359)) (lf 8486466157489772093574) (lf 130307497435301)) (node (node (lf 102815008792731) (lf 3195179) (lf 102815008792731) (lf 102815008792731)) (node (lf 855785096552431766) (lf 138549740404776) (lf 855785096552431766) (lf 855785096552431766)) (lf 6375989319) (lf 9150634525732254580904)) (node (node (lf 106113677893785) (lf 3342687) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738222026805) (lf 125358687682646) (lf 35738222026805) (lf 35738222026805)) (lf 1761481) (lf 69826572574799))) (node (node (node (lf 1368199) (lf 141304224768237) (lf 1368199) (lf 1368199)) (node (lf 8560118005452542083208) (lf 15435874309) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5033730115) (lf 123710025195727)) (node (node (lf 10537312403) (lf 3482023) (lf 10537312403) (lf 10537312403)) (node (lf 8781505959783715651750) (lf 14362484822) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 58829979623499) (lf 1071984270166999238)) (node (node (lf 6241394717) (lf 3391803) (lf 6241394717) (lf 6241394717)) (node (lf 31339638497305) (lf 102266795671606) (lf 31339638497305) (lf 31339638497305)) (lf 53331750412361) (lf 131407411962027)) (node (node (lf 12013887651) (lf 3441003) (lf 12013887651) (lf 12013887651)) (node (lf 139100906021021) (lf 126458870415456) (lf 139100906021021) (lf 139100906021021)) (lf 16711753881) (lf 1080995317913796814))) (node (node (node (lf 1679505) (lf 1720445434923434078) (lf 1679505) (lf 1679505)) (node (lf 102816082649251) (lf 10201653272) (lf 102816082649251) (lf 102816082649251)) (lf 125907571876035) (lf 106390194929471084095471648)) (node (node (lf 118209782161559) (lf 3326223) (lf 118209782161559) (lf 118209782161559)) (node (lf 106114751766697) (lf 16912621692) (lf 106114751766697) (lf 106114751766697)) (lf 1053962173398221003) (lf 66528037642341)) (node (node (lf 2214846491) (lf 3178821) (lf 2214846491) (lf 2214846491)) (node (lf 136901614182553) (lf 119859250413626) (lf 136901614182553) (lf 136901614182553)) (lf 8855378520966094717072) (lf 68727060930661)) (node (node (lf 25841275035683) (lf 3375481) (lf 25841275035683) (lf 25841275035683)) (node (lf 69823216705591) (lf 15436071014) (lf 69823216705591) (lf 69823216705591)) (lf 138003676356763) (lf 141303419363565))) (node (node (node (lf 1302663) (lf 70927023611969) (lf 1302663) (lf 1302663)) (node (lf 7315234853) (lf 14630838362) (lf 7315234853) (lf 7315234853)) (lf 47834057990211) (lf 15369789603)) (node (node (lf 10330428900450345582600) (lf 3522845) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3557072917) (lf 136349643374616) (lf 3557072917) (lf 3557072917)) (lf 14832738507) (lf 132506789404841)) (node (node (lf 14966579351) (lf 3178833) (lf 14966579351) (lf 14966579351)) (node (lf 105016045559963) (lf 131954281152576) (lf 105016045559963) (lf 105016045559963)) (lf 14161584277) (lf 132507057823917)) (node (node (lf 127005338443943) (lf 3473791) (lf 127005338443943) (lf 127005338443943)) (lf 860289795624386718) (lf 139103322218715) (lf 2056403))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 137454121795762) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005875364007) (lf 1089543) (lf 127005875364007) (lf 127005875364007)) (lf 35738221944865) (lf 139103053766861)) (node (node (lf 1695919) (lf 70926889394241) (lf 1695919) (lf 1695919)) (node (lf 11879686309) (lf 15435874311) (lf 11879686309) (lf 11879686309)) (lf 113812943986883) (lf 15772442787)) (node (node (lf 6789122479188201341064) (lf 3162407) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1396149973103861782) (lf 102265856147496) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 14832738501) (lf 132506789388489)) (node (node (lf 53328528793625) (lf 3490135) (lf 53328528793625) (lf 53328528793625)) (node (lf 105015911276699) (lf 119860189937736) (lf 105015911276699) (lf 105015911276699)) (lf 120960373522580) (lf 8855504637150434525356))) (node (node (node (lf 1122437) (lf 16980599019) (lf 1122437) (lf 1122437)) (node (lf 89464347826477860678565896) (lf 12885991488) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115557105825) (lf 69825498701903)) (node (node (lf 12013707411) (lf 1157561459784024256) (lf 12013707411) (lf 12013707411)) (node (lf 7449600047) (lf 426001) (lf 7449600047) (lf 7449600047)) (lf 12101532526851584983048) (lf 1062977070777794724)) (node (node (lf 102815008776339) (lf 3375413) (lf 102815008776339) (lf 102815008776339)) (node (lf 31339772813337) (lf 13422362676) (lf 31339772813337) (lf 31339772813337)) (lf 14027448519) (lf 61030211084331)) (node (node (lf 8265006124671490523280) (lf 3490145) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 68723570860085) (lf 138552827412566) (lf 68723570860085) (lf 68723570860085)) (lf 16711868617) (lf 69826438324303))) (node (node (node (lf 7379382255801213173892) (lf 139105067049149) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 32438613270563) (lf 16107217008) (lf 32438613270563) (lf 32438613270563)) (lf 15235326147) (lf 122610245099679)) (node (node (lf 30238247673875) (lf 3178765) (lf 30238247673875) (lf 30238247673875)) (node (lf 62126769446959) (lf 15301640209) (lf 62126769446959) (lf 62126769446959)) (lf 120410416455883) (lf 1908841)) (node (node (lf 10537361557) (lf 3277117) (lf 10537361557) (lf 10537361557)) (node (lf 66524816023577) (lf 123157516910646) (lf 66524816023577) (lf 66524816023577)) (lf 62128917192777) (lf 8781713157805590528170)) (node (node (lf 29140078370853) (lf 3285391) (lf 29140078370853) (lf 29140078370853)) (node (lf 1135012671898730652) (lf 15033417824) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 52232909840411) (lf 1974385))) (node (node (node (lf 1679533) (lf 1720444884026638398) (lf 1679533) (lf 1679533)) (node (lf 1053937981860438178) (lf 12214255623) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125907840344261) (lf 17248821471)) (node (node (lf 6715326495144419672198) (lf 3277079) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8855234388183685070992) (lf 100065759117336) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 5167996997) (lf 57731139051561)) (node (node (lf 4228112411) (lf 3342663) (lf 4228112411) (lf 4228112411)) (node (lf 1116998273120665752) (lf 131953878499386) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 1794259) (lf 132507057873125)) (node (node (lf 56628540153895) (lf 3506553) (lf 56628540153895) (lf 56628540153895)) (node (lf 106115691405495) (lf 136355548954736) (lf 106115691405495) (lf 106115691405495)) (lf 9224362949183415074970) (lf 132507057660081)))) (node (node (node (node (lf 1204359) (lf 1024101) (lf 1204359) (lf 1204359)) (node (lf 8486322024707362447494) (lf 1187973) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 96718788228421268288241712) (lf 15101304989)) (node (node (lf 270353) (lf 70926084087873) (lf 270353) (lf 270353)) (node (lf 15906218149) (lf 16107044871) (lf 15906218149) (lf 15906218149)) (lf 118211393151171) (lf 6778560549)) (node (node (lf 50031738724379) (lf 3309863) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015777091751) (lf 119858042454056) (lf 105015777091751) (lf 105015777091751)) (lf 1695823) (lf 128108474212521)) (node (node (lf 53330676293661) (lf 3440987) (lf 53330676293661) (lf 53330676293661)) (node (lf 7010609527555859234970) (lf 128656283091016) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 188022327394326) (lf 62129856929895))) (node (node (node (lf 1105927) (lf 16846250171) (lf 1105927) (lf 1105927)) (node (lf 128104447402149) (lf 14362386518) (lf 128104447402149) (lf 128104447402149)) (lf 9445602264933595545776) (lf 52232909938719)) (node (node (lf 12013756563) (lf 3219847) (lf 12013756563) (lf 12013756563)) (node (lf 16040468655) (lf 12482723857) (lf 16040468655) (lf 16040468655)) (lf 13490512009) (lf 1612345848116068390)) (node (node (lf 837756402579759250) (lf 3359031) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524816023607) (lf 15301640244) (lf 66524816023607) (lf 66524816023607)) (lf 14966972619) (lf 1630363545496281130)) (node (node (lf 11208532131) (lf 3408231) (lf 11208532131) (lf 11208532131)) (node (lf 68723839311925) (lf 126458467762266) (lf 68723839311925) (lf 68723839311925)) (lf 1843353) (lf 132507192090855))) (node (node (node (lf 630801) (lf 139104127525053) (lf 630801) (lf 630801)) (node (lf 10994520702001000833058) (lf 16912523388) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15235375299) (lf 1008928926440472734)) (node (node (lf 47832447000599) (lf 3293453) (lf 47832447000599) (lf 47832447000599)) (node (lf 62126769446953) (lf 15704342545) (lf 62126769446953) (lf 62126769446953)) (lf 129207314784459) (lf 57731273498665)) (node (node (lf 12684894365) (lf 3408193) (lf 12684894365) (lf 12684894365)) (node (lf 136902151184567) (lf 131953610063926) (lf 136902151184567) (lf 136902151184567)) (lf 114912858317001) (lf 1941613)) (node (node (lf 125905692565667) (lf 3457393) (lf 125905692565667) (lf 125905692565667)) (node (lf 35738356244535) (lf 136354743648356) (lf 35738356244535) (lf 35738356244535)) (lf 1558297154224209946) (lf 111225898279995991999184976))) (node (node (node (lf 647185) (lf 70927023841377) (lf 647185) (lf 647185)) (node (lf 1417261) (lf 12885426183) (lf 1417261) (lf 1417261)) (lf 1630279) (lf 17248821457)) (node (node (lf 1253401) (lf 3473689) (lf 1253401) (lf 1253401)) (node (lf 12282388643) (lf 117657945423896) (lf 12282388643) (lf 12282388643)) (lf 6241787981) (lf 66527500509225)) (node (node (lf 10805829787) (lf 3457353) (lf 10805829787) (lf 10805829787)) (node (lf 34638576050203) (lf 109964048269376) (lf 34638576050203) (lf 34638576050203)) (lf 14430134467) (lf 139104127639781)) (node (node (lf 88858040197222780681601030) (lf 3416479) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115691372703) (lf 16644030584) (lf 106115691372703) (lf 106115691372703)) (lf 68725987057755) (lf 9445818464107210014928)))) (node (node (node (node (lf 1597587) (lf 2039929) (lf 1597587) (lf 1597587)) (node (lf 57727649128487) (lf 11275378728) (lf 57727649128487) (lf 57727649128487)) (lf 106115691421881) (lf 16980353181)) (node (node (lf 1319057) (lf 141304224686305) (lf 1319057) (lf 1319057)) (node (lf 3288719403) (lf 16912449543) (lf 3288719403) (lf 3288719403)) (lf 7896134315035445444742) (lf 130307766132933)) (node (node (lf 10404224882845128286226) (lf 3457321) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 855785096552530086) (lf 128654135607336) (lf 855785096552530086) (lf 855785096552530086)) (lf 7449747535) (lf 136904835670185)) (node (node (lf 106113677910173) (lf 3277149) (lf 106113677910173) (lf 106113677910173)) (node (lf 9224218816401005428890) (lf 13422805064) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 14967038103) (lf 69826572574823))) (node (node (node (lf 581639) (lf 8389369917) (lf 581639) (lf 581639)) (node (lf 6789194545579406164104) (lf 15033475168) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602263833815416992) (lf 69825364418591)) (node (node (lf 29138736029715) (lf 3350935) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819226791) (lf 13422362641) (lf 12819226791) (lf 12819226791)) (lf 15638077641) (lf 131407277777095)) (node (node (lf 2214830107) (lf 3506487) (lf 2214830107) (lf 2214830107)) (node (lf 35737953542185) (lf 16643981364) (lf 35737953542185) (lf 35737953542185)) (lf 16040845519) (lf 131407546245323)) (node (node (lf 11476983971) (lf 3539303) (lf 11476983971) (lf 11476983971)) (node (lf 106115557187741) (lf 138553095848026) (lf 106115557187741) (lf 106115557187741)) (lf 16711950537) (lf 132507192058031))) (node (node (node (lf 9887797121271134814212) (lf 1139548160517701820) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 102815948431523) (lf 1105937) (lf 102815948431523) (lf 102815948431523)) (lf 55530505183301) (lf 53332555735073)) (node (node (lf 84022336846697872777953286) (lf 3244303) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106114751783081) (lf 16643981329) (lf 106114751783081) (lf 106114751783081)) (lf 129207314768067) (lf 66527500755017)) (node (node (lf 14832607389) (lf 3522881) (lf 14832607389) (lf 14832607389)) (node (lf 106115288604825) (lf 105565599039546) (lf 106115288604825) (lf 106115288604825)) (lf 132506252353741) (lf 62129722712109)) (node (node (lf 1026915284114751620) (lf 3309941) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 69823350956087) (lf 131956831289446) (lf 69823350956087) (lf 69823350956087)) (lf 121510733373595) (lf 111225898279995991730552880))) (node (node (node (lf 1302673) (lf 70927023808577) (lf 1302673) (lf 1302673)) (node (lf 4094042157) (lf 14362001415) (lf 4094042157) (lf 4094042157)) (lf 47834058006599) (lf 15504023779)) (node (node (lf 31338296188951) (lf 3195163) (lf 31338296188951) (lf 31338296188951)) (node (lf 837769598262853778) (lf 126454038577176) (lf 837769598262853778) (lf 837769598262853778)) (lf 7315628109) (lf 128108608659625)) (node (node (lf 12819095707) (lf 3195211) (lf 12819095707) (lf 12819095707)) (node (lf 1414164371814563866) (lf 125357211287616) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 1810643) (lf 139104127639725)) (node (node (lf 100616656707747) (lf 3383707) (lf 100616656707747) (lf 100616656707747)) (lf 864796144299327646) (lf 12839492372788972978204) (lf 9445818464106941382832)))) (node (node (node (node (lf 73733) (lf 141303956185273) (lf 73733) (lf 73733)) (node (lf 89464347826477860678582308) (lf 12214902838) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 141300197744801) (lf 69825498701915)) (node (node (lf 1812127763) (lf 141303956250817) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 10200743953) (lf 3154468903) (lf 3154468903)) (lf 1646665) (lf 1062977070778040516)) (node (node (lf 120407194837147) (lf 3260715) (lf 120407194837147) (lf 120407194837147)) (node (lf 855784546461073558) (lf 11275321384) (lf 855784546461073558) (lf 855784546461073558)) (lf 7449731143) (lf 9150666052579047833768)) (node (node (lf 123708011454621) (lf 3375457) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738222026797) (lf 126458199326806) (lf 35738222026797) (lf 35738222026797)) (lf 2040023) (lf 69826572574767))) (node (node (node (lf 1630343) (lf 141304224768221) (lf 1630343) (lf 1630343)) (node (lf 8560118009301034123400) (lf 15436128358) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5033746499) (lf 123710025195679)) (node (node (lf 10537345173) (lf 3514795) (lf 10537345173) (lf 10537345173)) (node (lf 1450033) (lf 14630469649) (lf 1450033) (lf 1450033)) (lf 58829979639883) (lf 1071984270166999206)) (node (node (lf 4093878293) (lf 3440955) (lf 4093878293) (lf 4093878293)) (node (lf 66524279119913) (lf 105565330604086) (lf 66524279119913) (lf 66524279119913)) (lf 62128917192783) (lf 131407411765419)) (node (node (lf 15235113123) (lf 3457387) (lf 15235113123) (lf 15235113123)) (node (lf 139101174472877) (lf 128657893703776) (lf 139101174472877) (lf 139101174472877)) (lf 1117015867253129368) (lf 1080995317913796782))) (node (node (node (lf 1286277) (lf 1720445434923434046) (lf 1286277) (lf 1286277)) (node (lf 129204361715875) (lf 11274616839) (lf 129204361715875) (lf 129204361715875)) (lf 13758931139) (lf 12987084341976450596896)) (node (node (lf 100615985488019) (lf 3424531) (lf 100615985488019) (lf 100615985488019)) (node (lf 132503030833321) (lf 1032209) (lf 132503030833321) (lf 132503030833321)) (lf 1053962173263995074) (lf 62129454227529)) (node (node (lf 2214846487) (lf 3227973) (lf 2214846487) (lf 2214846487)) (node (lf 864792845495894168) (lf 123157785346106) (lf 864792845495894168) (lf 864792845495894168)) (lf 8855446076609906966672) (lf 62129722662989)) (node (node (lf 30239321546787) (lf 3408249) (lf 30239321546787) (lf 30239321546787)) (node (lf 69823216705583) (lf 131957099724906) (lf 69823216705583) (lf 69823216705583)) (lf 9224371956933029675210) (lf 132507192107185))) (node (node (node (lf 1433735) (lf 70926889590897) (lf 1433735) (lf 1433735)) (node (lf 7315365933) (lf 15033171975) (lf 7315365933) (lf 7315365933)) (lf 56630151012419) (lf 15772475619)) (node (node (lf 10805780631) (lf 3178785) (lf 10805780631) (lf 10805780631)) (node (lf 11363464596172608667668) (lf 138548666662936) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906480331) (lf 136904835915977)) (node (node (lf 14966841503) (lf 3359063) (lf 14966841503) (lf 14966841503)) (node (lf 103916399648939) (lf 136352327729216) (lf 103916399648939) (lf 103916399648939)) (lf 1810629) (lf 139104396091597)) (node (node (lf 127005875314855) (lf 3506559) (lf 127005875314855) (lf 127005875314855)) (lf 1581121) (lf 123709890977949) (lf 2056371))))))
set_option maxRecDepth 524288 in
private def p2223158 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbfc49488b912d6242c0018a3c92172434012801f0e02302c2378489094e28a2459ca0b003a0e6c1d3839d149a289444a885310aa10dc28582dd0c2e01a2001c0511412008c01080030002280c17f8927118624ec4bf8371053e07bc484890b115e22cc47b88d70232318403a4c5f86b20b8c11f4c5b877e01a2629c40712d131464498c3d9432247e4088a4c923b21cc3cb881b10be244e4ee840793ee27d2127c9e113c627320cac4790d5500160ed80f702ca030c1098005049e1b1c0ca80cf143a244c52484070a1e076c50c81830212282c0288a090046008400e800114062474510811705da23dc18d831f115e0d3c1e688d5144a294403a8191054a28d448f89f51186249c17f839b075e2934449882b12cb21541cb88530c26142c61e491f90ce217c30d862d10d221ec4388a31148a29342fe85510ce9247650c8183116a249c461893b123a28941ce891e923b28641a7831d079a20941b88895074e2932203ca19030624742038a2514420e7445a8927118624ec48fc37107a22942489ca1d0d8e076c5058a050dd61b6437286ef148a28f451c8a290cee1b0435f848909161edc044890d063e0fbc51281910b5628d2486ca05003a23fe17882ef003523964ed890a832b093c0ed81951459238e44a8409869e20920cac8e50db2065451e424f800a084c0ed80f70306059406180511412008c010801f0002280c31580cf143a31545248a19049e089c4888913118622e44fa8929116a288408b82ed080e23dc18d831f0a1e22bc1a783cd11aa28945288075054a0bfc204885e916b2864505802300420bfc1cd839d074e204c5128a4d14720d3c48e88950636209404384370ffe1c14429878505cd093e0ed8a1d11c60a6450c805114120004501824f00ea235445788f7022e22d447f8c5a849f143c203824f1441101e176890d063d093e287891d144a101c2018c5b13ee093a48eca0b140a0d3c18e83ef07da0222486ca0b140a0fcc1f8808891ff230c49d837091cb167c52448e3879a100c18e834f144922d615f81830736101c1d38a25149a0d3c44a8436849f0afc0c1893b13ea0dc41cd8407144a0d3c12784368cab085c48c462b98aa2924206c59f1459093e434889f14a229143ce885e842f22fc4b840538ede209c4294005853e014c00282170db61b6451485b11491085e0b2824f06da03dc10b40d98ef22142002c05302ca0a7c127836d06de076c07b80511412008c01080030002280c51e800503e62424485890d115e22cc45a88f711ae239c08c807501b218ac10b86c714320bfc49388c312fe317a169c86704a3260c4f189fa842f008c010801f044e31444894005947a076c07b80230042033c51680050d8e065452485a714521b9c51c86770d7e1e34528821713ea230c48f421790be219c32a82d2832b1b1c37286ef147228a433b848d0d8100165168a09004a008c00f80051406089c48c88bf12e2167451488ff094e01d424288d713b62592029c165053e093c1b6836f01ee014c0288a09004a008c010801f000600045018217081a046462988e5145a238c62d88c312fe318403a88d5115e247412881951492286417f8929117225ac2d88c65945211ec25341959412280c03a88d31156316c46189f5032a2944631c7a110bd318631584830b15316e0118021123f249c48f48e3853e076c50480230042000c5018a3d03e6241c48588ab1166235c03a862b11c6292450c82ff124e24a446188b912fe25ac62d86ff18bf162c23786c10cee31764098a3891c7065440d89dd118627d447148e5853e282401180210002280c2c480d911ca22cc46b807514320bfc49488b912d6167462dc8ff1451316642f8a5098a7059414f821701ee033c0f38c5318af292462ac80d1431314e516824f06da282401280230042007c0028a030b4e28a462a807511ae22cc4b2848518a6129a62ac023004223fc629c96b18a322e4494891f85fe286247fc025003e314a471c86114a1103610b829f00a628240018a0311ee23ec45788b511aa238c484891f00ea09446288a1885a7169451a4195924223fc0298051141210340ca888905a5314607b80250046008400f82ff124e24a446188b9135a25ac62880cf145a203452485a71452314e2538513095531460018001140603640f984830f461aaa127c05300a2000c0008117049e23ec4e3891e989f27dc4d64c3b89fa30ea626c6a30d4214243be8068988314d46204c4b84c61d32624c7510e5d311e0fc87010d8131163d7874c988721ac42f49b993ee26e2620c2bb011130fe27f8c3d850a01a261dc4ff10a130e640283810bc530de33e8806986b03540698c30926b24d4619c9d1136530c60f581ed180b30140034c2f872605fc2f14c2d825a178a615c0cf060d30a60f38304984f19fc4034c258d4a1a7c38681d29847181c0344c21877a303260fc2f305ea006a60ec7450e9a0a4427f80689837235460cc057119322bc4644c178f1e1ab2454c8a9000d305634284d70e95304e0038057115227ac4634c1193ee24ba607c9ad0d5530363bb877500d1302e4018bfc98130f7442f4487890e301e2688450980b01d445689ed11a9300e46a8074980327dc4ee4bff888e11143a14bfd83fe1b025fdcb310da22cd25fcc33b167d2fde1a28b0497eb2fcc59f833b16412fce194832f1649) (ReplayFast.packedGroup 6 0x340610286c499ff08143604cfd832222d267dc4db0bd12ac6415882915622b04485c3d11215255e5008411118323044ab4cf98f8a1fda67bc47b19eb1e843554cf38c462172678c5470f9d33be44785470fb133b61e683dd08660ee45584ceb8f421ab222ac45508e6129a674c61b0bbd339e0678ce5879e0c1a497c5eb08a6161a474c92f13ee23a2671c82b072122b64f688ac99c3064420a4c1b983601d266fc40d0945303e4fb8c0e99bb1e8463d4cdb90262aa266cc39d0821231e46380569157186c30f85df158122a645588a898e320b42b68c7099af092412685cb0b92043c08a84c1097a304a4bac87b07a2218a1e3c9eb12e90f161e38063078933562b385e298cf22646698c5b0efe319a669c85510a6185c001436b8aae0daa668c34b199f07fc11f4c5b8782316a666c5050a021a7a665c34b062d331e6638cc98c221e0c4284cc798da2144429861318b5331661d84d89937125464d4cb39966331458586e11715331637686df162532ce6598bcc997b32e43c187851979330e56a887915c1330633b86a2997f32e43c0877f197b308c0348cbb8782215265cc85110a60efc6114cb7867a010407e4cb58b3e2ea2659cb910dce2c62658c82917de187c5da4c238c12308a657c87917dd328624586bc992b05442858c9492df27444b74c9b8f6a1af264cc3dd1959325e146806898f70f5c42f4c798cfe1af263ac1db0635230e46189ad0d5d319652480010b6a284262cc74f0fa9315e3118c5187ae218261ec623195a2856128858a9413278c4c1499d93ee25fa494c2cf044d23be23d86aa91bb19e440340018002315a45ec515193522de4ce87ad80ea22dc46e400180020c843d68a19067a285462c882491730e9c1b948b58a8e197a3d6ca1906721eb4512440d935a27dc4b44001803e0084061840d019e28740008a09187a28941a788bd01fa2864628834f104a1b1c0c180511442009400f8813147216c4382870d0de628a45228a3d0a8e11ec255896912d6230c45c89ad12521abc0ed88b4917b009400f88ef117a25bc50c882510261b1c51c85b10b5a1c145148c97146930f661e819118a316b451a4c3d8042007c07e88e91186262c50c8c99187a0e6c1ce8a4d144220ac42a85eb0b5a180c51a8a310c3a172a504ca0918a228d261ec3af1931282650e8821187a282400f802101fa23a446189f518ca0c6450c82ed19320e745104c6590d20f346574c3d8322282651288951879280e401874492cb04b42f4491f8f56217248dc82d100d245e30d8860922b1dec03448f79182246a46ac7970d6522be4f189148003000462b471788d21a7a315c77f0ff10dae3bd87f880071dfc64a4001800618ac0678a1d018600041e68a190e2e28941a78051063a28843d6836b104a326419e88af142a230c4d688d48f5b225448f4717879a042419c8c9907360dac1d78a21149a0bb463a400194a20594001862b019e287400083210f5a328451288af118626b450c833d142a209463586c70e2e1c4c51e8a29148a11ec3cb86aa91ab1b1c0ed81ff0e2e28f4514847b0d5d22be190896914320cf450a88250d8e009400f8c6b0e2e319451e47ad90d21eb451288a1113e28d4522862310c227d4461899f0cbe151c2d88a288f5b3284000429d88f6162a000ca51003e008407e88ef117a245c47488c313ea23b445d895118f228644b28a25069e00044128813147216b43828a3510f22912028c3e718f500060288a090046007c0008a0310c20a7442f86350c5a1e3408c88f7115e235403a82a50f5a1e7c3d4821d147a29145208a150df219fc655c1ff0d7d259600f802101fa23a446189f511da22ec4a88c79021232c4438887d149a28d44b28a2114320e7464c496585da25941cd8caa99630a742094c7990d231e451288a1146a32be5288cad8c46218263cc8690826294414ec05114120004501886110be18d4316829d18f132ae64c8a18891b123435e4ca990ba329e203899e9933008c010801f01fa0bfc64c88ea994b0adc0444ca39176268a650c3391431327e2f7865a993b32644a74c9b8a2e217264cc9ef1251325e2558547148932563c0806891e326a44784c9388d21a8a648c7a10d65323e4fd88bb12660c12646c92f13ee2532645c8bb13c123d64f588f4991327844f18950990f22e44dd8732990b2184290885e99070f5c1824c7980ea046446a8c5593da23da001c0f7000618ac0678c7918a931de17683b9072531565128a1d18ee28d462a8a49187a0d3c0128023003e225441286c71432204c51c85b10e1a1c145148a15148a151c1118655095532063ce885c98ff230c4fa886098fb0b8c21a4c7b85da0c624b2c82b141600744b24c79832228d463bcc550b5a292263ac82b072531ce45e891698e3191426a85e898df18ec2f14c6d8f0a01a2635c70118d30d644124c678c2a2142630c6770de61af262ec407124d31663868c5c927720a42f1490d90ea242e30f88609167191c2cc40058f1a1afa001c0c3000a18ac0678003143a28540ed83cd063a0d4c62b40038186059407b80050c56033c48586c7143a28540ed81830046008462a8a4906a60c6c50c87ff10060bb44128a2110d222cc17f8003124e28f446186bf13ea1e3462c490b943a28540ed81830046008462a8a4906a60c6c18e8a190ffe0bb41e68a211166)) (q (ReplayFast.packedGroup 6 0x385603383ca9c2713542ef4e11892a1b12707cd4d10bd325641583b9192a10da295c7f10a561fe26f3c82b1bcd383626a867f0f721d0a705c67f0d8927461938c2a937f27444df4e0983b611bc3604e0783a20902702c3591a9524ae4f1892a937727bc4dd4e03828a10c2700c6231bd937fe3b8874309f61a7a6fec179072537ee2ab8674992b214c64a88548ed71dac3b680689bf31d3c3e84df784b60e42469c8d300e937d625484ab08761162152c2a7054a0c126f9c62910c1233e02b899b119d37c6316858a9bdf20141c946718ce21fe24e7c9cf13a226926f6c0cf064e0c2468e85909bd7067c21948ad915a001a464c2d100ae23244914a0394060e424afc9db12bd37a614d82990609379e1dc88529bcb06e40db83909bc7099c1c84de199e6377e6a687d09bbb17ac32d4ddb84a2344a6ecc1db0611375e0f586ac9bab1e8442e4dd384c60e426e8c1db047d373e2b688069b9b05bc0a281a29b971c4c4124d4b8e1a20924c1c9e3130616324d6c7cf1a9626b24d8c9fb0f2e1b244d8446788ce1a7a60ec3990722052460e4dc98ede1d1248ac77d122934660588d1892c727ac4b14dc7905a1d126e2c1ff062d26c64f189b10d59370e3708d109b830f741b94dbf9812217c6dec3d1167d36ee102831e9b73019403187869b6f159c30188551b6b33542ef8291029230ec03449a78cee122c36043f7819e269c6d743f587ee020c1fa4db38c6e21826d8cd4f181133fe3418cfe9b5f033c2c74dad9afa217a6d5c4970a4e14d43f94da9856a099a6d3c6170c2a01a26d2c6110c2601a26d1c42508360c5a6d0c06500ce0f0a6cfc5470f1e1b4c3a987ce9b3b20c45b64d9b805a1a8a6ccc5050ab5365e1958d95879e0c126c9c1cd0d41329601e8ca49b231c143534d8f8292179a6c6c4bf097a092c60d48d393d6234a6c5c44509b536265da8d878b622e1a6c2c02902a6000a6c1c029005a161a6c0c2cf0fb135fe176880691db278c4764d7d9afa27f268dc0ed0c0635124b8cd1b12e125b64f1896c9273256449c4d7d98661aaa67dc017015233ea3a0c741073135ee057812e9ab320a43b78d5891ff283c52c88fe9af3162c3558d09986626124a9cd6f12a527d64fb89f510b933b604c8097079a33b4684843499db026404b8cec9aef1e343a14d758cf220bc4034d738de61afa6b1c09b0132358a6b8c46f0b1535be4e889ce9adb1b4c4774d6b88f6151c2514d378e0e1c5a699c7790136026444887050ff134c603c807b0f8934161e8885e82d3209c3a140ed82d22b642d680ec99471e5c23d8c01942a21724f0c0cf065a344c1eb89a79a3a0c1a4bfc6f70d3d235e46b807482d305a407648e78de21a7a200c341155105a6404860d15b903b65608097012a016402e8ac50c32160407689a7020e0c8457085b515b2168455e861d0b662ae407785eb080221d40b48ad50dd2328c69f416990ea17ac30e89e1195a05a442e82a70f1a29540458d370d8e206c4ef89dd13de27dc4c6897f0b92172c2c58519013e11ec03a8acd11b230044e3889911ce2ad462880d693c327ec4fa89e313ee260c4f0899f0b16206c2508658980321d460086f1183d300604d80990ff21fdc3bc878d1592217437189b393ea300440d49a7958a15dc2f58aa11abe2b642d8859f15722af430e89a71a622244570809b01322b3423d858b130a261c4e889a9136627fc6998d370fea1da46828ad09a672244570809b0132025c03c807b0f1a1f1442e88670ed221f41e687f9156a208c21a4d319122026c04c86f90ff21de460fccdb1591269e570861d00f2016c5078a5915aa330c2a38659134626844d389e313de26a44c1898d13fe344c2c585c910ba3434556847b09761e345688acd104e19fc69988070e9a307c6984d538dde206a076c0c315c203b4200c61f14aa022c2f580ef0b4216cc2da8abd15722b6443a858d130225fc4c389ef13ee26a44c6899f13ba27fc2e58d3f0cb61964656885d15aa04dc0ae88bd0f1a0a9c69b80750d8e236440d89c70802240c0c940ed95c2187c061809b0132025c03b8a590bd62a846b48abd01da16344bf898713ee26a44cf89ff1abe2b646a9886910fa330c55a834f086a10dc1e6884f10ce1e343fa4d538132025c656865b079a064455a88951aa535a62cf8d679abe2b626b2c80b1591358e3bc87f49ac30f744308d25060d357e4068aa89947328c40d4d5d9352269a6adc017025a33ea6acc80509ae30541c585e88d6f1a7c35b84509aaf06446898d559aa2196a6a9c34f086935464ce899e9a9f1f3c6a6c9f51a9727dc4e44d498f861d0a6a3c80915b9351656e8d4390222aa26a0c78f0d5534fe4448d289a7b04242e548bf917e269a69dc3470b422a8268ccd19100d34e639e83989a6f026c04c87f710921fca69ac78d10b922ee4d888bb13f62172699c07900b60064342874d100e0bb41324d3185de0992697c6f30f8534b60c8865a9a57079c3564d298a8e1962693c87b07ae323c6284d2593f624ce4f189329a4727ec690c9e31361347e1ee8866917f33bc45f89d29a3b261c68dc9a9126d346600a80170d11328e65189e09a2f072417f4d15859e0892689c0cf0b19344616787d09a1f0d4c6674d0d8f22217262bc87d18ad342e30185de9a130d3c5564d0786a60c6a682c6c70df233dc5664d038ff6) (q (ReplayFast.packedGroup 6 0x5240a985e70b0e3a762978d8a9d373a441b94d8f9052180c42a88510522159c6c18db71b1e054c0348c3b0bce3a660528cbe9b1f0a442b386031b0620a42c385b10a1211b403484451b1d3a5e14681d29d2b1ebc35e4e938f223022748c8f314013a3e5de879717813a363cb8c089d171bcc6604e8996ee1bcc5bc4e8788761162742c5470f221f3a741cacb150e306a740c1e503c2301273fc5ed1cfb150432c4e7b8d461a7c14781d2999b33342ad4e79859e103a0f9c0dd063106ae1138225035607ca73bc2cf14b13316413876f198a369c4284e7583ce33aa739cb6f069e2d02738cbdf0a8e2e3a662c7850cf2209c429828d05061a943a2874b08c614c46624e6f9aba1962736ccd706e139ae22981c3198139a6128885c9ccf32b470b8e6591822802731c47b1af1398638286a098530f746144e5f859e0cdc2074e5d87ba0c1a72dc9f910b9396629a84969caf2e3c5158ab91c8139563788b309ca715a423184509ca319dc34f4e4f858a1f5a726c3e107be306a725c8030631392637c88249c8f04546094e458a8e12a2721c093011e197a720c8271c76185c30a8c0d1c7f316c4294c5597762e7430e8bac95832b04009800f0022256a08bcc55022d38f60af809f026e045a71dc82710a221541e08c0c9c731d3c4284e37832638d6458890298ab31546014e33980625642624e319c620d1419d8b029c632c2419f8b249c5f38bc199833f164138be5818329160938b67168e2f175618b45cd4e2f8c3e188c5cc4e2d978e2ea430e8bb8996332c45e1425584aa1d2260ec263183914fe2a2853f183538ae40489d69c53033c2c84e279c4e2c141a48ae69c4f0cd41998ae29c4b2454034846b0d49388e15a82b90381388610186c49c3f098c3b587449c3b021c2978dff8e9a29741324d9b8a521582542cd9b150936f61e883dd167d366e4308c8d1b79356e6468b4f1a1a2d32663c78f0e5932fe0bc812e950b2d5c6288b3c8eb32a145ef8759179932560158d9a991b0f744304ab18a8e01042544a9d8a6e1f0c325c0830c9d192632580850c912a66040807d0c9d2a562b48685100d2a4668e8308951b1a0435e4049812a0122544ca89160a0cb45714a8986860cac5734a858ea61d745e54a8195e2033c5a24a7d81c60c6253cc44508be29b253ac2f7007600f418e4a71807e00f43624a6d8e8629743c54a578362295a534c6c9162929965a4835515e929861e7832b081d29763a182850e9929660c883430829295e14081d2949f0f3c19581e7060a32342074a3f97fe19e423584d90e8528ce44c8c94942f21f45584a0f9136331a48ec6d1123928164188d5a93ef20a465f49ef90de33ca00dca47003527b651789f693d7289c4f749e3943e27b24edca4f13d5276651b89e293af292c4ed49c794a627624d4ca4313ad266e51589c69323286c4d4498d9426266a4c5ca3f1321261e51d898c92f7285c4c549779446261a4adca3312f512161f384849297283c4bb4089941a256a01cc027007100be503802e803b00744a54049804e0122022c0270089011e01380468087023401880428027004c044401180220222007c00f0111006e548801a93ef29e400d49ef94e2006a4f6ca69003527ae54c801a93c72a0400d49db952a006a4ecca9d0035275e546801a938f29d400d49a994ca006a4cdca5d00352646544801a931b2a1400d498b94c2006a4c3ca6d003525ee53e801a92ef296400d495b94ae006a03fc07f003501f603e801a807f00fc00d403d807a006a01cc039003500be017801a9297281400d40818102006a01dc03b0035015e4a5805680eb266c03a48cd938e2332458c9c71161001e4ed800692b327b44bb490793d6241a470c9eb11c111064f184408143278c050494593de263249ec9ef127923f64fb898a828725640a148f392b2251246fc95911e5148e4d4852291b726a44c848d99352261a40ac9d9102923464eb88148a4725ec291444192b611020a1c8fd0285028646f80a080eb236c03a48cd91b201d202bc8d100ad232e46580569163233402b40079162001a625c687105e312a6f0c86f1bc130764178c1c8d6f1a0435b4c35806630d2618c035186136ae01f8daa9a3302bc68c4cfb8aea33ea6adc5751ab532fe44c8cbe940720bc5014d9f9106367a6ddc6791bfd337643b8cdc98ef20ac42a49a78dea269a622c2ef1b7512164158c7685ab19fc62242d181220b520c9c08f0325072e04882d08047008c0e540d78066035a0f8c03503e107be01a81ee83e700d40f94459806e1212012c02508b115260498548988f1a0c6234043803e010a2a6c0930a99152e049854a98731ffc61c4e1b912a379a6ccc09b1b3132be4448cae8ac3026c2b04497807e125a24dc03f0935127601f849c893300fc24c4049807201222b1c09b0ac5156e04d855a8abf026c2af455d81361572060c02901810b9e04c82e685cb026417242eb81320baa0d2c0970349011601c8044834f025c0d340478072011a0d1c0970345310601f8c4081cf00ec07340e9807603a2075c03b01d5083e01e820e841300f410442e981320ba20ecc02b03b1083601e820c842300f4108420b807a082a60ac82d182911b6016846c83af00ac0eb41d5805607520e9c02b03a5373604b8dcc9b1713ec6c54d9d9b3a2ee270cc2ed1b89385e0c883390821) (ReplayFast.packedGroup 6 0xa44ad858d1302262449c8307128a3e92474c0f911d20c227d9c1e71f6311ec6f64faf901a286a7d6c7a711a53eae158826681970f8c0658306805300b40148fa98c063e9e2b385869f4b172c1e681090725251e45889469447003400580091f220024005800d14a6287c4c885ad146e284c1938a231f47167c4f64a138b6a284a511ca2307ba188c7bf4f87801a002c0048f869f43076c5484f9f92720c227cec0d50b190ec6458894707613e6e30e8d289f33104c09d840e9f2f20344eb4f9586fe0992600c63518013e4e30e8f7c88ab0024006800b08aa3e464eb8f8d901a26427c2c9e307a20bb44bb4f8384c21d12719c17f02f20e52030c6bd0d821edc104402780c2009c015823d04820aac1744d8390f2294a22ac59f0b5a115264ac80f13b528ee1678a60941b20444ed4a0788f6350222acf8d14a628bc51b8009001600347c289db1f06360c2f586030b6216d44ad8a2b131a325422a898b08f60a744c089851412251461989a313f6172425d8a0d10f2291c50388691049281e3ff8803001a002c00486c71af233d43c68a06941b1ffc401800d00160024694885d148e1e343d08a0793521da43a144559f062834503800d001600247c886c70de61be43808a3b003625ec43c85471a52300402089a31342267c4b68a09128a101c75184550b1a1724656885d1a1a115c06682a71c653e467c18803001a002c00488250d7a21a4448878d00363e3e42e8ca71a513256004800d0016200c24d89911f2232547c74f918de63e3e4098a3a9f1b0024005800d1006208c64a8f8b94763e2640989909f0b28bc51b8d830bd616c40068009001616d47c2898c9f0f20444c84f8594563e144078a3a9f0b200c016800d0016002401586a30de61c343638705131625ec00d847b0082220c2a384a912de26946948f838c46294a3aec75d0035360e4028d829f0314bc2f34f7f819e0c1c49b88d91a253df64478d288ee31dcc3b880689ef7163c7bccd090d5d3dde20684a89eeb12042418c04992f214c42886a102ae325a7b9c3bb077a369c034850910a13dc66c7860310aa21441dd83bd0a1201a27b7c1250bcd3db64088bf09ed70e4c14183989ed32b14008800f13b13a5633f8e9481cf05d40734f678d021a0c4d44f65860e0a8c1844f6383fe0d4c11e4edb913e3b6a34cc6990d3614326ffc7ff100637fa7b0c011002600ea7afc7af0d7d3d7623588e69eb7024c04684ab156d18c6318885c9ac701ec03c87c51ac53d663168b9c9eaf028c0604c018f3a11dc60048b781f6237c4c44639916e18e27aac4490a5a125a7a9c61310a93cfe19b8f3e9ea334844774f4f90ba34343cb8bd49e8f38ec3098f469e9b024c04887d687bf0f7c7a5c79f10bd31b63c18c6c9e873d0c7a4c6790ede00ac01686a49e8f38ec6db83bf1b4936de4138db69e8b20a465e4f43904e014c1e08a0e891b19dc2464f3f87a23cfc73288609e830cfc19b8b7e9e7f0e7473c4ee986863ba273ec5471a5239f432f85f51e39257e012895f11953cf616587d89e770d0c0c884129e730f7448e4f3783c21ab279ac4451e6713ec2364f319dea161a771c3d11dc53b8637a8ee09e5f11cc2c54f2d8cee1c7a777c8271ddd3cae27d85e69e5315942b38e2c923f1eac23c8d7d123d14fe049853e9e4f0bc417789ea91fb23f44cf4f2587a2397e1ce8e5e9e471e343c886bf0cfe2dea790c3d110c13c7e32f8e7f1e3b061c60d4f1b8a8e3a8a78cc52d09b5240e48185de9e2f1d9c34f4f158d4a295c3a54f138aea3c46178880687c30f841b94f018de219dc3bc86a09c6b17c478045458cb619640af81930a8a38d2787c3d11e1b0e7470b4f0b8a8e34a409e865e9e131dbc5f04f078a861d543e74f0585de3c0e34388069e03043c2e54eff928a173a77ec041094d3bee77a85e69df3193c481c1790bcd23360c988cd120513be32f84ef0cb53bde10386c49deb051c05280c09de7051c2c34ef186e63a1e49e894e9c8b01042548e87095500c601b80311c8a29ca246c6f509193bbe3b788569ddb1dbc3524e4f8f3e393a775c53d08ee12a2774c3d11dc91b9636386e50db21bbc5978b311dc22c9a773c4f90ab53b961d18ee383221042554caa9001e004c00889909dc319dc38b41f3869a07ca76fc01112f53b7600889d69da73b4c57e4e7d8be639f276dc70508113b663d08bd89daf240460181931dab14f432f4ed38c4616845d240218b3e16d4577401f8042007c00080f89da311a43534c13838a304a74cc09f0b1922f631388bc9b6b20a4301885110aa159c74c8db49d9f2cd43cb8b309d9b2ccc3c88b349d9720a442a88530f0a308a764c6770d413b1e0c88ae49d8b079c59046fb8df61232761cbc10f222efa760c6790d41323e647885e9d7f06dc1324ead9d5a303465c4ebd830610da75dcb83079e2d5275cc205092a3aa275bc08d0122089a75ac34d085d22f645e8658997320a465c4eb38f2e2de2758cbcd0f222f2a757cb7b0f222df2756c8290c1232ea10dc7cf04361f52755c70510493aa6009800f00793a9e39784eb0e653a9633c87730d493a8e02084aa9d4319dc37886a09d3f1d7c2a287ce9d330f0462d8c3b0a12179c74c85869333015c4cc85f69b6b20a442a8db510a136de60688529b1f20a4301885510a20a442b38d831b6e363c3b7878300d2)))) (q (q (ReplayFast.packedGroup 6 0x2cd45928b23165a0b3c4478a4e9ee30b3460d400980123dc27b9c0091ee53d860048f6098db0024636477180121dc26dbc0091b6d39060048e40992f002464b4ecb80123b2a756c0091d5932e60048cb89d73002475c4ea980123aa26dac0091b6938960048e249c77002471d4cc58012331270fc0091c3d30760048c1c80ff002403f4a9980122a6203ec00900f900ee004803a94eb002453a40818012020201ec009007900fe004803e94e300245384a33801228ca6d3c0091b4d245600489149b4b00246d24f4580123d123b5c0090ed5334e0048cd2800700240014c678012319a65ec0091979283e0048a0e98b7002462d49f7801227da611c009184530fe0048c3e989b00246264c2580123092034c00900d130360048c0c984300246104f4982ae052c1ca4d418b0e337e0a980c092b71424236464d9f1200244ad88051f1a275c2d8899b0b3e27b4326876f13521de400d894b18da1e14401803d007e01fc01c85ad13b2151c7a4858708a61a5c360898b0da611ec66f8d409e931ffc401858302a6215444a8821103a0ba411f8e7a9cdb18b442e4e3f8b0e16cc060495b801219344a58da70f0a3e22326cf911cda18344ec86150c9a006c4a58e3f13d6167c44789ed12b63e5a71fc0090ffe225471f495b801239b4301895b0c1a276430e85eb0c9a006c401803d007e252c2a38d29134626945048d6f053a262c36086c50d8e1bcc380878d0fae1f3c4c3897b0ea20b3c4d489eb112a3902736c0090c9a006c3ff8805100600ec01f885110ae21a473689eb1f06256c7c88893138e3e2c4ec8c751e92166430f886313da27ec50485b113363f042c54f899f12261a7e0c009100600f401f847b131620743604fbf89f613627cac2831f293ebe14482e89f071ffc4288f8311263e427c1c00900fa1ffc42b8f8310a239b43268f8b801201f404088a71f0b167c3274e6d8012106c21283b914e919363ff864d1cda21427c1c7ff100a178c61c8f63829204ba7a4c3d71f091936004894b0ffe19346698e6d91223e42326c0090102185430184d912b6252c6d385eb1e9227643ff8c6713d62014401807d007600fc0178089003a0e6c1dd828312ee1d2c4d489c70c9a21f430f83d10b3227b465689f9127a25147364f498ffe3d1e3068eed912e2142745c28104c931d60048c749497292c4eb4d8390560ff20d1c151034531d63c6879714e2262a627c5471b61292e4058986946f002451b4a478c461962521c58f0a3a163251bc89b1e8d28be1a583e71c3128ae1a5831c944f20bc33f87bb1f05286e0ba80e88c5f18b468640278dfa32aa006c0c3063d002e066862f0b190026004800d0016009c7c54a13818631d24c8c62d0b19244606183cd06311156316886081ff18742c640dd912a209202fc7011ec500b62ef85370e8500ae15682e880530d3406e8050804f003400580091f2200a4013800d0016002400d85ad1b0628da014c029004e00b4006800b001200ac76d8d91144e1de45094027805a00ac7d78a4b1dda009c52387791b21009e006800900163ebc52580ff13163bb47a48a43005a00ac3e3878f00be1a9c3a78911104a2254513802708aa25ea488c02b005a017c353874f1dda3d24521800d0012002c7d78a4b01fe262c3c7802906a60d3c4bd8a2708ab1b541678a1b0fa1017e7d78a4b01fe3bb47a48a43001a0024005898b0f1e00a4363870d0e1625ec515805f069e289c1678a1b0fae151c4c8405f80163ebc52580ff00be1c34529870b1456003400486c71dda3d24521898b0052115418d80c3122216a4517847b1a8234242c7491182f6244250dc00b001200347d78a4b01fe017c1e68eed1e92290c4c5878f1392101c50d4a53856e082a07fc02d00563a2a02fc05f144e1f1c7768f4914863ebc5258029005a003400580090056262c3c780ff0d4e1d3c6278a5306a6009a529c1db001a0024005898b0f1e25ec16786d50fa227346908a52989f002c004800d0052115418b831f06420d541a980c3131a25ec16786d50fa22734476800d0016002462780411f2f16c44cd4c4f81f606444c8c5ad146d03fe7768f4914860034004800b1316017c7d78a4b00521154386870b12f603fc1058823062d2446004891081ff289c0048a2b0d8e00a422a808301fe0c5c18f83551223167c07440ff801600240068991066e0b3c01481db01fe0d544c68041044a24446278a5399d6294a07fc02908aa0c64061859f145e11ec7bd405f9dda00a47d78a4b08aa017c0058009069e225418b83191a962094379820b01060aac21a80ff01d216940d14eed801600240068a0d941a264250dc85f14a50a8e1518299081d153633c8eec805300a450d45138a261532509c9db10e2294a014c00d001600247cb802914253ef61678fbb8a8e1f5a13ac275081d3ee613083989f6f0aec1fd4fb5904e309a7d2c267072d0f5619183d501aa0c1a609c1c718253e8e64484109f0f18d423b858a99b320ac42b4a2386460f3c66c4a1f8f22217a014c00d001600247cb8009001600345068009001a002c7d18a23144e16b451b8a1f001a002c004802912b618744f08a5294473ebc52585ad14460024005800d1f0e276c7d78a4b14a6287c51b800b001200347d183b91056225442a85eb0016002400689911426188c4158455001a002c0048327019e) (q (ReplayFast.packedGroup 6 0x2b240768ac500f201dc03d8ad51986151c02e8ad10f22350c56e889519da40644148e050b6a2b045528aa10c3e1bb4431809798a63a8a02eced7012a01e402d807b00ba1f0c04b87ff0e8a06f44a582f504c9025e045807b00f201743e18ae1159a2b543cb80ed158a151c6618077012e20b44138ac115ba187c42e89ff1aba13d204bccdb1592025403d8a3f100d017602e849f1dae336c5648d67012a01e402d807b0de61a846b480150ad6025c6ba880711fe0994416878d09b21d1a04bcd1b0ffe025c80cc89510a123fe2b5809511fe201c4138adc9ad3336c56486f31296167c6b448ff81da2b1456a854719862b846b3809500f201dc03d856b100e20b456085ef0b3e2af44f78ca7148d025e04c809700f201dc02d805911fe06cc0e9894b06b20bd41e490189daf336c5648463011528fe2b38a3e9a9f20ac42944f58c3e17bc32c424f81da2b143a7902b15aa151c44487cf049e206a045cd670d2a127c045858909ea2b3404a8cdb15921a8c6a78d690d3e40ac817807b1cf63b5c24b80170896408a76bccdb159201e403d87c118c135a604a807b003206bc24b86c094ab2b540768ac515c2330c52a4d4f81da2b1404a8cdb1592022c34f902b15aa151c8178ad10e9e2b6444486e915c229563c88d4f2061282e04a807b0ad615a424b894b0d6306bc36044f58116336c56480ed158a025434f874f205640bc56a8ad10a8e1b4c3c78a071a422734814408b99b62b243638d69157a357c56c87050e1a1bcc56a8aa5159a2b8423d80ed158a151c52a808b141621e43118797181e267c4e489691e16197c3eb87cf0952128c16282cf059613d4020821518321ac476b8c3302c227f443250318c463432817ccdb15921dbc6a2502d802a0302815ccdb15921de46a2502999861f3a813c6270f3a3f42742c6ed1d0940962318586a047336c564807b1a36408c2c384631296125c623502380b216d4060502187ae3e0a80fc1b9041100160ed80049f3f118c73d49479f3e26da1d9c947076540761318744a03707dc18b501987fa10b2346c6e700820d0c0c882cf0a8e197c4d189a5115e25b46b782271d461a34677501784f209fc20a501589ee13c43304ed58c4e3b52809c1d90381404630f885ca01f20ac6bf500d8ada35fa805c761118d40264db89391905260e4c189fa9c1f1e447078dc2a00f090411f81af03ad401643e861f18a112662248498a0071da44285001933e197a7ffcf5113f503b60768d449ffb18b414e4a7988c629e27b8c7c31b8d0b1e1638f709ff71bcc4124ff58ae6201a31bc0cd0c6e16327f1c34b1b8924a62ba812d1062178a290c6ed00820d0c49445158a2a14843e74d658f223412076c0ed1126359a200c4d70bbd03b62d68ad901da10042d78aa081db16b456c8d650b5a2b645708ff50136025c07686750c361de43b78ad515a221cc68689fb19163f8a7fcc2650e992ff637b8bfc9fef0b3c20a4ff581da026c04b867500ee01ec42888290b3619427f7c3d718553fa600b80c081db17f40764fe390361ba42d58ab89b3f113424c4d7d815224ea698c1db0475025604a8d6699f3180c0764c1f825a0e5a48fc587014a178a455c80306960c6204ac0950b622ae204acae1012a2b5467c8ac50a8e336c5648677159a19e4568878f0da6017403d867b09b6346c60f87fb14aa022c50588ab10ba247c4fd89fd13fe34846b78d5d140e33ac6cf8f070f9e1f5c32c865f157a2b743a78757053204f42d48851112a30645508ab5030a300a67cccdb159219dc566867915a2025456a878f0da6017403d867b09b6346c40087fb00f201dc2d28abd1fd211ec6bc86670bbe3f8c570409599b62b2433c86770136026403c807b0e0a0254562889d19f1025604a86958b3e2af204accdb159219dc33c87051fde1a546998add15a22b3404d8099012a11ec69887f7104209045708aa50f4227bc36d8d7c9a63336c56486770cf234c27f7c09b013201e403d8fee9fe730cc4fe89ee9fd3346c04d80970b4a19d47f48abc9fe30e6c17f4fef8f8a1fca7f6c6d319e122ae40087fb11553fae09685e69ac7111c2364c1f983e19e456488691a862b743fd8d6315b2346c428876915aa19fc56686c915aa346c434809b012e2b846618797158a16942db8675157a2ae47f4c61b1cc5307e4348d4315ba1fec6b18ad91a36214404d809700b601745688c1f15aa1e1c33b8acd0f1e330c56285a50b6e19d455e8ab90c363f9e3698e629fcb111c4ad4c1f9a862b746b18ad91a66307a7f1c62d1581358e6a18add10d22b844398ad51aca19dc33c8d629bcb379410440ab815a02ac4034fe190222aa27efc80d1551077616281dd04493f764ce8f869fb7076c3604fd980ea243c0f74fd785c61fc27eac71306a620927e9c7510e593f46439885c9e672ffc7994e87967a2db473a8b6494a70c6c529831894c30f3c5308e8706e13f3e41782630e953d2e14d8f4a9f9b236c4ff4fcb8a16055c0344fc99f8e20ac3098da50006059e1dd8852822f173c2e481670272045a7e3c82b10aa21441de80029f8b1bf4556c1fd0d7d278e5568011001e004c4f14fc38cf619f44f14fc191320b8c3fc4f97899a1d2a7c5ca11153e233a7c4c6bf0d7a1224102803e9f03159c7c08cd4931b2a840088013001e26327c1c3230609293e5818b311642) (ReplayFast.packedGroup 6 0x6e40d9823a9087179c2ef81790c9d0aa615582e682df142c4218895055210cc217815106b601a41428395072237340b782f50bfa04c2154c50b10860a2c034814b1e920e4c15482f305ce1da4133506d86b210bc21882dd02a201a27d6c7a91f5941ae37e8fc0a0d31e84566506783fe0c6a832c56720c733542ef8125099e01a26fbc82f077637da830c82b100d415e4479056a0bf07343514f5d9eba217245dc7a1117633aa82ec8951c81416e1b8905984861d1282bc2cf1e75396635f8e590d8141564088b2884bf097c00850538d8a1afc37a8496a0a308140fb871ea09f15944068b28a09b0edc1da8068a0971ff440086a508d615ec824c857208f0ef41dd8068a08b21544289043877a31b26e4c7fd10023722820c4bd18353f2644b8fc884f70f9c18b427584f609d281fc32b03be320a81ec13100d205dc1dd903b84ae0e427e5c80f10222cba02cc0591f953f2602c8fc89f8f01647e34a3780b228da004c05900113dce02c8f7298db0164636477180b21dc26dbc0591b6d390602c8e409e8701647a14c9780b2325a765c0591d95363e02c8d8e9973016465c4eb980b23ae26dac0591b69389602c8e249c77016471d4cc580b2331270fc0591c3d307602c8c1c80230164008400f80b2003a009c059002528ce02c8a329b4f01646d3491580b224526d2c0591b493d1602c8f448ed701643b54d8580b23612669c05919a5000e02c800298cf01646334cbd80b232f2507c059141d316e02c8c5a93ef01644fb4c2380b2308a61fc059187d313602c8c4c808b0164022404780b2011a620c059188101a602c8068981b01646064c2180b2308281cc0590116003c0098011007e1b0a81bc0590c0a180403450358c3a0a72819c347103540c6465810b11ad40be14681d6a05719ec33e89d69dbb01640098edc9a0714cc29b8d02a05320b43a1502380b2369c3c4501997d60f5c5be4dad8f2e1b4c6d64fef904e36ea7f2c80310021fec61b867b12f53f3e02c86ff097216f40224fc580b230343a24f9580b215cc0348c230996177a76fc05900263b7a607c05906361b0460786be9eeb3dd443f888117813dd65e1888317cd37f60bf8dfc8a7b11e429e84a89ecf200c3608a8d1ec30ae4104460f80b2182c30780689ebb348c35642658e961d0c15a82649e1f1d0c3a486871dd30acc1324ee796ae21dc5b44ead80b2225475648d9936a2364311829c9dcb188c6514ee383ce1b6c3574d0988f6281c68485909daf14b422484d89d7f016426780690bfe047c2f14ea981c60c7a745c1cd1c453a0e0418087092e005c0744ca582ea3292740c753166538760bf8e1c9ca71bc435f4e218dea1afa70ec177127538363d08b329b9f2cbc4078b389ad30cd45904543994e32b2251c54308ae128a6b3c17f0ce9357e02c87f10fde0b842ab8da518b62162070c0e100f9351e2928ee69a8b0f741854d4387a22c92665c1fb199534ee0c4853e9a67090c3974d1b840e1afa67cc28d072133b63118b3a99cb13f426d4cdb86463392661c81316c1293e5928b230746293a652c0a9025d2ae65928b2115ca2c8c19683cf1571328602c800f1ec131de0fd831684170d4c1cc81b70415314e02c80110026003c4ed4c0f82f63102570c2b9011701640454add865a3fba56cc879206129f61788a7c8f7f01640a380688f7b1ef404387be8a8b390c2a24ad5806e3dd2568c0351d012b3636b8e6295931e3c7f34ac590fa3ba255ec87d1dc52ae64438ee4919b023c4664a79888e29e251eca3d1d052ad63bd8f5c954b21f47874aa18a6e3872503c6d3140d29c63db8fc494ab1a0c7104a3f8d0e3f3a50dc82d1c19285e33d8e5294170ac475f44998a5a12624a5c6931fc906f60de8f9491ff06c474540e78152039a34ac67f1ecd102e02c8011001e004c4c5424f80b20044007801313d5026e650809a81db02a450d409b80b2003c009801114e1026658d81ff17b1025602c8ca481170044754407b83a61a9202cc0591572357c2d88ad880f30ee463b407788d2161a02ec3dd0609016e4148dce80b3351466d8ac900b234cc6b3405980ba2ad40768ac515aa2b8404a805b15b2016456686d30f2e350c56e8a1713f63484477869480b7025457080ed158a2b542a3805d156a1ba46a380ed158a223c03c807700f6209c4148a1715a22b044fd89fd13fe1e4430f8c8b1ade357440d87d70816197a02cc09519b62b24045846300ba127c076807900f6016445288270f82026a02cc0590132346c42c8d4480b3336c56480950116118c02e849f00f2016c02c807b049e1f0441383ca812b336c564808b08c6026402e849f01da025402d80591a8a33e442b8851114e23fc37986a11416201c0d983c305ea252a505c565141523fe56a8ae1159a1e5c369808b01da017404c8d4519f221444538ac50a8e114c34a847b0946303c4b4486385e6201a127ccdb159201ec04dcc610b3e125a04ccad501322b64374902f15a21d3c0768ac50a8e017455a8ae114aa1e4455e8d3b049d0266817807900f61f045688cdb1592022c3a780ed158a2b542a3849f08c6026202ec49f19b62b240768ac500f201ec6b38ed700ba1d3c815902f15aa2b443e085470133167c55e849714aa31843698acc80bb359c66d8ac90136026402e8705113e1fe202ec08b15c2359c68d845319b6))) (q (ReplayFast.packedGroup 6 0xaec1fa8a990d361a44231846908d601fc864912505e2201c2ee80b30622165c06d86c50c9e011c33282370b5a1c7a864c0bd226922168649117110a2e0a6d6c47b1b5944e62f283f9010e362c0a28a55055a0acc54c869b0bbe1784414846308d601fc091913580d20f14149513197de2f845c98ba517b2318c23d8d2319e9007e00f8a10a1672dc45b78b79140e2df22f2c0851b161792858c39d06e52a660a28567224644c441890ab025a0df41c388572266177c85983e9216244d489c8a98a163191485850b38ace44c44188145215604b489985df06fa215c1c3912321660fec03f9139888e201a89bc7a110cd42ce41883f1216644d631e90b0a167159c8598807088e167c54c51339b1611140405131a246438c4148857215621440a4841b025e12cc00b8da108d9449e8938bec9c1b3834598512f93a244b66928866a2572d541948b3a8ccb199433387f4a23f447c7905123810a448a894c443092d44765f187a117b542e685c8b7d110e2f0260bc1e7182d2fe65fc8b5106462dfa5fccbf317f1446e43a8bc0a2332fac5e3888917dd44162b98575010143ce44c87f490d721ac5f7886d17cd42060529080a1e32fa45c0888f178929562b9857500fd09a68658bf117d221e45e2414584d2448c0088145106243c488d8a54a1e319f434d911894ab051441890f12155293e5f88be910f62e020a2c2692246004415682b3057602542b38019223a19f434d84691b8e07048828d8b05de42ac2ef90f30292051430d8857224a29543a487050e1a16d440e88230b3e16b421b8a4f1a132e545f18bdb174e2fa457f8d0916a5293e4088a4e90ff2f5c58c8b91169e2bec7d98ba290d721ac43f4d09819e3422893c811166d44962ca8496a24705fc0bb8cd50bc220b46c5511da23a1a1c416910ca23b12cc88e5121859e2dda882c7fb220944761348d8b0106006400a846d00ca04bc85585e1223a167c2d6864ea23f399456251159016203459747598eb244545e8511d905242ca88dc6872219446617982b704bb09740e0511790da432288acbe30ea22fa2889cd231ce94446717881aa21f218442f90dd0f2e437a886c2bb05661d12879d0f30bcb05fc0bb85e18bc21ff42f250f38022025487982b3220b1ffc0e050f3802a004404a812f0566179c40281c084d312cc13450e990521d22840c147025d09a604290f3010e0ff41fc8567220a19f434d846b21f209a484086450a5e18f429b90290e9242de38290daa103159c840882d1c2542062b38085010e0ff433e826907f243a485b90810b5a436e86d910b902244265988b29165a2cec59a8b2711b243f2840c2ef0e3e4144840834b0636441e0808046a1d3159c042808707fa19f413483f90b42011c85b859f21030bbc38f9051069607048408236a16f1c143a4c7491a07204485b4881a1d22fbc4408bf084d30bbc0438085002a286c10288070382340c1348063025e178429685311a01441604290f3003200542368065025e3e0441490e2a2072cb44378b3aa2032fc45f188bb17b543fe4098bcca1fb2cc45948b33140e2c9a87dc1b9100d43e641490f798b6215a440c881178d43d642b841b10a143ce41882f30ace30dc4188f8121e30df442b90e2a1df2f2c5ce8bc919ee2e2a874d0ef21d22fb2877c86b10ea2f12871cfcb21c53b6676c8be0a1db2f2c3d08bc8a1d738c440d5093a1262fba874c86f1785439e5f790e5901a2cea86dcb9521b62fa2871cbd110262ce2870cbf1174e188c5e250bba1762e7286fcbbd0c462e7a86ecbeb1746188c5e050579cca415a86dcbf1174e2f8c5e28bdb11b2281a86ccba317d62f5c5ef90d321af1e846bc50d597d62f5c45d8bdea1a72f5c23d8b90a1a30bcc4188806841f083c0e050cf979622ec5e450cd97a6204c59d50cba1962fac4378bc0a19721b44418bc6a1932fac4388b7ca18f159c40347498e922fb2862cba50c462f0a861cbe72183203459a50bf8d06201a859cfcb216542f642b88510772229a85dc623177542e6442888316e942de4048b369eeb3dd45f48bed11122f12859d0b317d942d64e88ba4a167202c5e84c7598ea1e5c3c88695131542c60098c53101e261a857c17b02ea0e623a4c80d16711d1e3a487fb0e8d0f26032806707913d4e4088b3a9c3f20bc70f4401905a15cc2004c2d8aea30b2507c89b1ea6283a856c1e50f4a1ab2843c011210d42ae2b38f811b16179a854c6030ace3b2c428876f18da05240a98f810bce362c2c350958cee07e484a50a78cee1af436286f7041134ee69d8412a14b19dc37b86be9c8f043c72350a391160d1473c50a1856e082284fc0db06cd427617882ef0c9937f60bc82ed073237f41418266a1370f0463641fb83f60c7a84cc7030912302a844c493007d42168429088a12f0d9c18d4bfd8cee2ff284ac6f70d81424e4058bd2a123124c362508f87ce0e4a846cc5b10b121fe43f8beaa1170ab43fa508982fe14dc15d9087801e004c4e350858a6e05fc15d801084eb09d41648226a107038c2b88598a1030b74134507f9706222c5f5507d8fee1fbc14582e4a0f7135c13250798026003c00889ec9d73081c75c859899131bac64490568a27129c28984aaa0ef08fc11e828705d141d614382e6a0e7149c24b4c899912206a75fc63f1d7d41c63d982d90fe532a6654865ca0df) (q (ReplayFast.packedGroup 6 0x20a44288a610de246ac89a8a610dee1bc451d87491052214442b839b10d21a44363889b0ace42ac84e810921ce428c5b48be117ce2d446de83730f224612851d111101a17748514dad9cca3412530ca3b226a1d24414885110ae0e6c4348dad16d22f845ec8bef0f4211ac8558c5b021229845bf4dad947644d43a4882910a2215c1cd886908d642ac62d810921ca20345918b251c1a29861e88e9b1a0928ee89a87490d2236b437886f714c22c6c5f3916317de2da44148857073621444348b7f059e159c84e8a3b16a129866d691350dee1bc43a4882910a21a4453091ab914e458e23590f894c320a442b839b10a221a444d856721ce42744068b3516462c945818b21059e28ee51d8a61129a090c2038dc70f1a36fa84ed09d100d428e4ee89e9080e23046df8b0716ce2d5c59e83d7214536b689a87491052214442b846910d2458c384846b18b6229c2cd91ab16d22e4c5ec8bef17ce2dfc5d283d11b5946ae414885110ae316c453859b10d243948d4880d164a0f447d851a9901a2c8a8d3cf211d6621728b1c82910a2215c234839b10d21a6c34886c70e3e27dc3f08dc704860a0c2b38e25029224ec30d91a716d22fbc5bf83d122c63c828d3c61b21d62774203880d234b2cec8d1cb231e422c928d0cd051649467e1928b36a33b2d641e88b6ea337022c650831ca333204459851978ea61f428c5cd5b23162d928a9cb6922a6445a054c0a900753a067408b34a32b085c4e94ebb9d762db28c9cb69232644c2459c56d1165464e1e88b7ea3232d8c1e88b78a31f0f5c5ab518da18a2fba8c5cd0d16cd00b641684d50059421612f9084a31300ec01e8a2aa30f2d7c3118b5a9d673acc5be51859d2230226bdc1491af542166e38ae1210a1f0a8c1cbbd11de2e228c0cb9f1a262bda8bfcba11a262be28bec7d704f21f3a701c3af16ad29d6178834b14e90d860a48e02820f0d84083517b96820a745a54201900a080418f4e439c862b0a8bccb7d079e2d3a890d121162545de0f680d315a945d642890f9114d028e051803aa2e71d0c15a874aa2e30ca41a08ae6a2df07d40e0516d81061f0a094c12900f945ae4078b48a2d3204459651678a62362a8b2cb5707ae2cf28b1ce9106e1458634382590e95427e18f8317213e00ea8afc5df22ae179a8aecba717b60a745ca515b9b42215a8accba1177e452c656515782f242028aacd2310cd2fce5f98bf91641454e1ee8b50a2a32dac1ee8b52a29f2d841e88b76a29b2dac1e88b80a2972d941e88b7aa2930f3c5bb5147a28e1e5c3c88bd4a28f2f5c3d08bde88db1c14388846c9f4b0fc41768fa4a28b096c3a551439742188c5df423782fe08da8a0c831221a096c6e3874b09aa1f0a88bcbef17c22c6c5ec8be7222e2d4289fcc2307763b2a7d8cb3b166a2cc45938dad165132f65af8b3d160e2db45918b5916c62d6c57481e70c463ec2440c869110232f489dd13b227a2f0443d8b74a27b21e443e8b7ca2772f1c5f5888f170544e688c8a4f17ce21e45e14a4f90ee21cc5be45ff8bfe01a2442c885149d04be2bf812e84ab021412a51238c061d22879cb5b019e2ba2864d0fd1669422e5f18b95174e2f6c5038be8a10b070403f4c539fc2314a644c34719113cce0bd817700fa0bc405943a7874e0e8c5924f2b802e006417b4ee98576422a697c60321c522e645c8bc510fa2e0245cc87110de2dd212ac08707f908de04281771b1617a20a2c2e121e504be0a28237105a04bc12a8691221a34bc231856722463ba4806808111721c1437987c31b8e0e146ba4ee98ace20b466a83871ae934be77783bb077a0dec03484fb0e9509560978237105a159c12a885707760ef41be8f2b00d10956891812f1a5e3ba48068237028a1b1c12a845b192b32544c34255a246403430d8567105a0f3479a82550bce1e3429b90850712004c3a5899b117219fc205886713f63484477859f20f13ba60978237057644e412a4e2b8776438a709c811166934be891812f046e20b40a28401185a335403f898701020df442b8c43901e314a4e3c7110dfe1f0a12ac82d20521d1c40083890bcd04be11b882d04aa1a44886912308d63ccc12a8463028a448c11b882d0d2244340978aa1001e432245cc00f1c5504be2b3882d221a0f3466a85df1c26042409784d512ee018c0a48ee910ae371c4ed878d138e2aa445c893d13f2310c4eb87051a5d3cce87c83f89c2720b42ba8e13001d2a660bb807d0aea178a12ac255046e448c416913b1e66005c007853709662a62799c145046e448c2b384b3105a3cd42f3812f00ca018c6b1826495333ccc54c846ca277159c2ef913989663cd212ac237105a0aec12a84b31e6544d688a8f0f979e204c59b4a9980ce3c3a12ac2bb04aa3c3a11bca99046e20c4348856721560e1c4034e2b9c56276a88bcc1721eb348c63150c99fc2276a85bc831185a44cc2ef500d801e14bc7f5c8310aea3faa788c9c713da26a44cd906913153b36418900c846f08dc766882921e93b3654c84690e921bcc2d6859f216d3a1e7a98bf094ab2d8c7438b0690d7204462946658ac614e22f2c86b17e22fb44398be88bbb3b3459d431196c61e5c5b342378bca2a64348814507ea0fe40438a551b1608dc41488570bce0524788812e856f0dcc5b44237a27217941fc8087028a295415682b3056e) (ReplayFast.packedGroup 6 0x19f433d8803100240244b28c2d10ae178c8d58fe51352262c01e89eb06fa1fac18f8fc292cb367c4008607140a25944ec50098102180c61647eb83ce402473a45d98e1204bc3a486a514ae470c17981cf035e308c42888570fd21f843f583bd00d2143426391c706fa33542ec8c36a1bf277463fc40718fe437c6319142a38f0bcc1cc82bd025600428e1c7090e9204bc8e0c6a503a60a348dfc60310ad307e17a8c1e841b074c146828714ae0e4476e82ed02560832772c57309ae114481485351dc946ce2f185df024a132c0344e3f8ace40dc71f420d841a0af40094487890e02028d6c3cd07ce445a76eca57235a074a2ffc00f1db917ee2fd85fea1070f341ca4cf999f2074a766c3f1001d1266766867b0cfa1264788d08312c927b67b5903693b319ec33e8f1113da188c4ec4965a356166224cc49912ca00fa8d6c28d072946ae33d867d007545265ec8cf517c136f62b98013025617a266ecdbd1d75041e5b28b6d16c62d5c66e8b3c809301240835085a1ba21fa336c66d086504fe09f88c69ee32044599412f8afe04ba2ebc831228a096c2eb84d5210a3dac7b88394997309a465c913aa2372f7458f8be517062d545b68c17126a298288cce1317d1440682683949973225465c50f1a3562f12859d119212721cc88d508585e6095c1cc412f825e005c2b98445088e3ffc41488570bce240c40383811ec541fe29b87c0a07742cc5bd4fff88c6438a665c82d03e9325645c8bf1178e221c5c14c39901e2dda527c7ff1995292e8a48b609477271c5f78a0d97ce21ec5bf49c7949e41fa38cc71917de2dfc43e8bc28e331c6443b887516e91c665e3888d17051a46430825d1a1a46da236cb5107ae2dfa1dac5290a6e1fd212ecb7b18a22d32107cfff174907d62b98903005a45cc009412f947620c42b381f504ba21a44288691185a177c8e3812f096642dc6c58f3505e642fc12b80870d36083a097ca3b04b613ec2368831025e22144e383b51ba51a4651d88310ace097443488510e323a747f58a0d05e643c4871425d83ea159c51d883104ba325452585df0bc642dc8e38c391b160e0c85f83bb051a021c871820f8d221c341074a4b83ea28ec41891ad14953f664098bd29f2323644774a4b947620c42b381f5192a097474e85e70702292c1c190e30c361b1c348869b0de607040ed8d49102244026a4cb3b166222ec599420f9afe083a64ac25d0ace28ec418812f10ae325485b91c705e640ea64ac83114960bcc1c88c53837e201a525ce9d1fd6283212ec1f50ace28ec4188c53149630b42ef85e320c6470461c812b07060a3427d846d09aa28ec4e3868704ba42124e3c4fb08da135403f89c71b8e1a4464a4a4b83ea28ec41891ad0e33292c629812f14763e446a487191a9204bc51d8f9103ea159c418852f0e823cd437f8f71100d35260978a3b1f2207d42b386910de600b47b88d749497314c0fa8567147620c438287111e6a179c1c187470fc200245254c5383ea159c51d8831025e374c7ec885718a630b42ef906300fe020412d8a03138f1f0c4e386f31e69314e0978a3b1062374c62987191062176c1c982f51929314e7ec812f147620c46e981f50ace1a44379802d1a92176c1c9839505ea098403e8c529fb328ec4188857149707d438290e28e333fac64a41f59fb204bc51d81f50e323e442b38a4a9f2320c451f85db0e39292e5258f910e83200c41885db0e81374e1798dd29fb328ec41888570e913dc617a837f00fe3dc2525ce2b09f6292a715c8310bce0e0c3a54a4ba08e1d2238ec2f323651c660fa91c10e9107d651d883103ea21a442891c883eb1c6452591c3035246fc2b38a3b106204bc3638e2b0c363a742f3890323921c74109871510ae319c7b983830fc21fac0fa80110a1e1914849911515262b5c5f08b7f17b244c41ec83db07ae3f6445d41f583ea0af238ed1c9147620c42b38e2b1d3a179c0928a4b237e1c748e68856a39346fc8714e2b9476470c17991bf0ace20c40978e2a8e3346fc51d883121c6215c51d88310ace04bc52591bf2386472474e85e7024a1c6487191cd8776119403451cba28e21728e4c2f3106238ae71591c79062177c2f184fb024a01a28e2cb4d07ae2dea8e1c567147642dc74e8f919fd63e42525ca3b106204bc5258a1b144e470c1798263002204ac1cc51c3949619fc2b38a3b1f2220c417a8806a383159c51d8831237a418a868c2f3217d292e8df8567147620c4855812d21a2292a6efcd0d0f22377a868c68321a138ae12b8e2b07210976341825d040600428dfca3b106242ac235812500d21d248dec3bb10ad46ee4098b32a373204c4c351b7a0322d3a8dacb7907ae2d2a7fbcbdf16f63fdc58b51b384c60e6212ec25d00213c4678889d6a3632d445bf83d7226146be4188a3f01023b9681491730f8528ee51d8ee51052180c8d6c81d10a1192e043864aa357203c5dd5185a1fe2cd2772d0e314763b94414881d2151458e4088b6a9dcb28ec38586f30e0a167c2d682691d0e458c5e28bdb172a2fa47728ba6a2c741544088b27166a2cc47728b2ca24720445914d49905a45cc0168d48a1e31a4440350b999862c8a851cbc910262cc243fc87f1669380e85c90f09477448c51d4d979182397a2a1cbc3174a150c5234a6183ce365a1d3c3a71c062c8a51dd1350e92))))) (q (q (q (ReplayFast.packedGroup 6 0x12643a4898b0d8e17048a38107060204445ec8be716d22f8411783ff1e8a226c5e1851d04261c3c5c9854700b627ec4fc89fd1a4226ec6b7914919d63c1c3eb917d08ea11e414c81cb1242241c1e381ef09860934399405b86963d1444d83ff17c22f9c8a391cb10be186c8c683cd0ada29f4815805b14ea247c3a788490f9e177c31e89ca923f1a940e88c231f2a019487c451d82221d241178f4511362f845ec8ad7149212648a3898b0d8e1c7c58d85670c0616742c385b3218a2e9477a8afd239622ec6bc8cd51f0227ec0f081e50c9e28240ad851c845f04445f0820d16d212645f38bd9020e0c048a386c716fe0f4468289fb13f227f45008d21127a35bc460914919d62cdc56b8a9314921b1c858839d1cbe0dc458d829f035a092438781ef172623947838479206104460838499228e08343a4898b0222248c48f89f91376159c301858722be12ec4068b330e5a1d3c088870f09321d244918f451136083408386c70c0620348848857083608bc30d8d4903b6165c515491f9e8a262c3f491cb079a186c1178c6d1092247a243cbdf177e39c43e7422f9e8a1c3c4c5848710ae0f041df8f95185a08bc82886a5231220046be88aa985b28ac65285e3100a368a243cf450c0e308c42681d105ba1a94149867d1156121c136808719f5248e088870f09321d2461689fb124530b6690880d215243242cd88a6983f34845f9c80d2191248e24c9147041a20348d08b22822312648a3820d0e92262c363871f02221d3c6368609124627e44dd85670b0e457c25d880d0e5a2cca491d1cb0c36247e2b38587028e3352088c11113f6322c2d9881b02cb20344ec8b028223307c8e5861b0c06215c1e083bf0ace247c71f41078932451c10687490d8e041c5ec8be716d2454c5f08b5107ba084c3878c09172627ec4fc89fd1266348449e8d6f22921ab46eb8f0708ea11e40f68b6915ae2a4c5248b3702ca2dfc7a2889b1786151c3eb917d0396248449188d31152306408883a5056d05968588cdb02ca027c61849f790ae3b2c2fe88a6820f12648a3820d0e921b1c4fb870f17e61d3c0838f45113620345918b3516422cb46278b2697e71d2424c820d13ee1c3c8a386c70c062144083889b101a2c8c59a8b31164244241ee85a1123a0cd4572410797e626cc6df810693ef38bc4068b23166a2cc479c8b20841b1d241068c6d077a182409284990ede1e143a786c7185a1c3c4fb82ed072e0e4c15983f31f4a3e0400849f79d96451c4fb8be717262f846378a0f1786151c3e789cb139226ec203872f10be090c8414c6f914e31bc8d849f7a28e20344fb8567166627e431e85e698df15b463749f78fd227dc8e54c2d8e92083463683bd024a12643b791470f0a1e0c3a786c70e3e30b45ec8be11a660bb41cb839304860f343978c631bdf26fc4fe4d3397b22f8458d8be716a2445c60b83cd08da26bc88089bb1a6530b67658c2d090a367e2d588a6985b20342eb8b3116062c8430d81e71a9127de30d83cd1bde24ea24cc74915aa1de410689f70e0e1c244c586c70932307c5ec8b6916fe2cdc5f08bc323260f443d0885f140216844608aa515f9307e718880d16462c9470689b31a0912663bc86790d4a12644288ecb051a308a56ac7790bfa3bb228ec58d01922b5206dc0db0075145628a851d139a348467a4a7585de29d47934a058bae40dc798416b964e0ca45a0416382d6058a4f5c0b715a1276619f834915c9058e0b180fa9353062c60d498b8d2e04ba4b2d04d0bb52206430885d236e1e5c8da47e9a28e217a31ec4bb13761cb22edc2ed211d176681b8f8088db11b45f745d7a06e3352107cb9508f62e9a106c12f0e92083433c86a5041e126477285d718463bbc1de8069099e3fac8d745d78cf20a348a085d71ddd126633c87090fc20bae52b8dc6841f44fc428420da1ce12643a486c7228e0834401867b0cfa17645ec8be717c240ac2ed870f17260bac2fe8851185a21a430d863b041e34322edc12d17c22f642ed8881217a308c1dd8f6b1d9646b445345db966e2c6c2fe8851185a21a444d861b0c7a18fc5bf8f411176003c3f581db16a20fc484f45d989321d24175820d0e9217f442885db090f19f433d8f8c85d7180c85e420d89321d2409786a5090e08340e681d11846214485e8857077a01a42ec85db13ad08362438be117b21d2409786a509321ef4363871f14ae0bac85e8c23051a073c7658c1f114e08344eb42eb9636295c59b85fd10a2215c44d83bd07760bac5bf8f4100d2074c3f58553035e2d4428684c7238e19a61f983f10021121e3a4812f0d4a126424381cd03a2308c42890bd10ae0ef403485d91f1a176e3338c2c8bb315cc8d984cb0cd21a62243c749025e1a9424c871f2382073c61185ab2179083652b81d3051a307c2b98487041a0fac1f480128933439c2ec867d0cf6200c40087491f9227dc38c87070e121b1c2ed902b17c22dfc58d8bd9166e3d043f58b510932186c45d81db213e0f341f983f1226219140074499825a30b424c8c2322620f347b545db8bb219f433d88030e923f244fb87190e0e1c2409786c712ca186c4c5860310a2215c3f483bd077601a428685db1f1a26a44ec83f31d9927661cc8fab213d26a64068b3116063b146a4498b810a021c0408645201a04b46118f6b21d60f3486f49659c62) (q (ReplayFast.packedGroup 6 0x2efc5ef8b8f15f21a3458b4c7785da0fc463b50f5a1ea33d26e1cbd7162a1d446e151f986460cac58151f790262c828fac8570a1a411a8f9c323060d47c60e886a6a3df197c6538dd4a3db074435051eb851a07628f4c2af047d479e01d803d06354796230869ea0db41b40b7510589aa44142f34ff796f63da47fb4fbb992a21723bdc77b08cd1e2603280630f1104be352812f0d4131663698fba8caf17ac20784130736195c62c8856a3c73dac1334ff18a8e0b1c3eb4ecb8c462e0a67dc4810d552ac623d8ab08f9b1c1478b47cb911e0ce40c8865f0f9a105420983ab075a0f6c67d429b9d963fc4823416185361f2c60181610cbd47860c6865a880727ec4e689a30806197a8efc1890cbd100e43284030fad341e1768d06935b1e3c2a38a070da626b28eec037006600d47bd4dbd89ae36f28edc4d70e99082e176831904160c7a8bbc323126628241ea8f83060e45dc2c551d990c221741e6878d120d3fd63428ff4985b30b45ce51d7848208f415582109e2f19e478b51d5819e2a428e9cb09182e2cfa8e8caf51692473e6898d1d19cd19c61ac86709b3334744e847f78fee36643f851b39602344c5aa499b801e004c008899aa32746cc5d4514591221c4c8c9511f9aba3772282c5050abd42f64148a0ea0cb0f445f750598f1a4162315c5550c553a1600a8e8499132224644484f82fe213a0b7c16f1c353c9643d8f248d9b1b344774c178daa305a754c7c720c9332e26b8cca99930bc47544cc59e863312507c89b141e332462d4e7d910639f2338c8a30ce140f6437911e9d0b40f40994dfd905642f2346c88f0d191fae19b87ea909f020c6fe416f909e05ba71fc8791d091d76009875c93db19e471f45d18ba227b26dec8311b792a660bf8a98a0c720bc8314ebf905a3afa251c6df09453d9e00c8f6689eb21bc27a4d5f9146357a004c829001129764168a5c8bab209c2ea50658d524192665c6851995449641791449e23200478841458f020512801c827200534063418d009c4319dc71050238a16408a745c67d1d153f164138fc49ee720ac7b94e1f8d0e387a66ec36919b90cb61ff832c9fcb19f47f24ff190523fc2527c3ed149d2b564148ad49ba720bc6e9471d905e1c72854c53322493d0e41490a8956b19dc55a4d7b91363d0a1c0c3811af53efe2228fbe80b30a4402c51c79832231c60191c711514736047809108293b063b78ec0a39318940c4865aa38f1e6c0f4c1e90d591e663cc8c02a387188c6ea51c197122dbc5938aa515d93a461e88d051d2242c288dcbdd22361b5458f5181a3022d2a3c3c4ff0f0d46d63fc852b0ab546ce5b8887d173546c65968b2510fa2cea8a0d141166946be8d786db0da62c628d7cb910daa2c2a8d6c81115c90cb68a9832d15c946ae47b89d4a34345cc47f874aa3270d744125189954a3994656516d82a20602673c32d19cd19c6171823f048206bc81781d7086e0a3c338515386460c9c57551498a16140c3fc5143977a223c5bc5141964a223c596513f973a204c5945131965e1d4459951179cca2a92876c2cf0ea2377a707c7511c1d437e192833d15cd43168ca84a8a11f2fa43cb8bf0a1072f343cb8bd2a0f702148b65065a28e1e3c5f24f779eee1aaa828c813164540c60d7803c987b11ec61e502b9c1a2cea80dcb8f0f422e5a806d0ed17a54026143828d08653fc63c1860710a1308e06783310611175661185d50eee45824dcc9b913913f963c281cf0d493f0e29884da9f5731b442b86a51f2b0a341e14f8d974230ac57c4f69977e064457c4f459b72215a79cc34715c93bb6777893b051a3b960a480689dbf133c3a14ecd96fa0e7459a4ec58a6a14c422880809d4b0a0460a4e3f8c0a40dc3b88ea50502371a52ec4d514b929b626a8a6c8ebb003c008875d130d36d616e842c94c32f645308b5092472b2c4918ab69b3f3cd42ef49ed8ba627b26cbc01709b536160cf867483eb1a1426b81f49afb01e46da4d49a2be3e9a631c9fb12662b724abc95718c534ce610885486832c8c1a08ae899f70f6429f4cdb899e411a652cb7906762cc2637c329060d313e13181c0985b203c5d34c1d85e60e5a159c2b3072529d6414860319a6400c42880031b0a05248558fa6941b090c39949f780263da24ebc2ef2035248e049808d157611ec254451d85da0f9c826851c924320b400c868520f5247e1ab81a1086d1abe34284d714b908be41686ae8223217462e811080b708bc02d8f0e920f1a1c1798c1c8f571eac24186aa8e3f0fa41f585fe8d5f40dc832463d801e3b7a31dc5550a19147641683930722049412d8068893300dc01a86ae88f3133c286422f80b64452106c3b910b1044641486031f4e215c05a8ff0820f225c42c405ba1d2439c3a4805b10d23d1438c8ad5138e283202dc74913161264106805b0cf21dbc77286a5020e2f645f38b690f2e044438781cd03a22e4c4eb8265184615d42678eef10a243e403488a716fe0524682893b13f6186c31d8a09053a2e92088c76f0cf22c6c0888b6917ce2dfc68283d11402365c59b410793161d2402d876f0cf21a9424c8ee5041a041c0e681d104ca308c77784cf00d2054c6118f8d0aea161a083c98b0e92016c3b786790d4a126438f81070ede19e4088ca570e96133c30190f8820f1dbc4fb828d1846367c428405b841a) (ReplayFast.packedGroup 6 0x2e8a490c7ff0ff637140ff8c0e8e63242434f8087055e1cc43f749098d3e14ac3fc873189623332310cb5516da2cec2c4839d079e1cc44348d8e88fb2e0c3298589105620c46ce8bf1192a38b42f78d5683e307c4484890f115a01d4310847d0b151cc659d924b160224cc4a88e168bfb204459545e583721ffc4028803245a1afc3dd8737120600421f1c62d0c3e2d6c2cd8b5e86173a9449042978cee201a0adc15b0bca0a5c5f78be710f221ec5e185fd16fd0a5e0ad85e5138e17f4859415ba58244d49628b5117de2f9c30d8be11a1a27ec5048bed217a2f0c1ff85670c064b1c6be86c717de2f9c30d8be11a1a27fc6ae89fd1ade27e44dd89fb12662f0c5f688290f222b5c52485c117261b4c2a38bd90cb2197c33b813d12be1f54965864b174a16fc83f80ef02b64b240c982c1052e240460c84e90e61056e0ad83e301aa193c185853303b61b0a965c6450b2a48da964cb931526186c5d285bf01de233428784770c9e148c25d8902a58f2fbc68689ff1aba27f46b789fb14121e4456b8a490b824b1c2a38b931afb16742d98d7d17494b1e9638658a58b430496092c50bfa1d22962c61b21ca20345998b21258a343437489fb164e28242ce85b31652344c57252c58c3617045998a19154e2c8459685dd1a1a27ec4fe89ff191635bc6ae92c9258a206a964c5471a7e4b1e3e7865f027a257a962c329066a05ac4ccc5b315c9257e3aa8757133113ce279895e9afb344c57e45fd913617f46be52c38b423bd2960c749226a3d0c33388a6a57f112424b4ce58256339295ec77d0fe54aee33b86f10d794ae65bc8b8d1f7a2c5295bc1b704113e660d782109ecb2d3c1948b349487232c46380071486034c7b24d3b9f3234ea166c2cd0eae1f4295ac12518d94ace0ff90a4a5631d5c16587d09487234c45480d314854a1e37486eb16154a1634181f924591b8e36e8be7179a1b8c5c846dd8dba4a145c94e538cee394a7cecb5f168e0f3c5ba46dd8dba4a1a5fbcc4d03a201a2312c6251f390cbe1978bf6a55f3c1c7f8439f873e3062829c67720a54ab624b86c4a5571bcc33b9232a55319fc3808aaca54f47dc5a452a5964a4a8e4098b76a5234a445c686e917ad4a860d18432a2e32f345dd8af51626448452c8b7699c32d7c5748ce116ad292e5258b2e97eb2fe45fa8b36a0bf1c3c82f4d69a2e235a4572529f9b9a10b294ec6f50cee4872279c4f309da196294dc48908a1292e5a48a4b24994a66340868300fd4a5e33c921ca52b159c2f18ef51f4d4a4e5cd86cd177546f6301877723794a4636886d717213d8e36b88ee9c0f11ec6d74d1985ba381a0e7c67d039e1a8261fcc6d00d2215c14686a087070e0c61f8856997f34647b18f45197d4a3e7b98854a51b2f145b58b811e1a2ce2945c5470e5a26e43e752898cee48bc6c5869f0f12488a943c6e917154a1636f8bcea5071a04341807ca4df49bc36152818cee118c431880705ea490293fc1fd214949f605382f6a4f7063c208527996ea2ddc5b792778dbe33c293ac449151949ce4dc8fd2a4e3125c35e526f8d02125a936c2ef217d49ae0ff9076a4d30cdc5714a058ace2812933c2ef186d481e00b801905ee2a528f4d20715c247a2932cd510cbd3b8e2da835e9a833cd43a38f3512961d32004c5670c0621540048d4095631b54558494788f6079c19880cf128e3b8a556c7bb155929b641687b914d9498e24b9232a4c307fc1a98c0f1b89448e8918b6aa4bf2d645b386ed160d1d663a7869f0eb100f601f803d00fe4904361867f0f81497644f8408a4b724cc8f94feb98763faa92cc08300fa0bd48f152578a6614dc35e52558c9e422491951e3a3c60e62929c2af05561afa928c2b1056a1afa927cb2f249b2e745a489d115e9492e5d48b3b16aa2744580476d84b61db43a2524997221e445c74e159d622f4a680c0651c2914b6298852d1a01095e12b8396a48f48cc04a8c410d7d491615d87c0a4871e443a88def8e5a37bc42f5241807a00fc3604c078922301a91fc16f247b2254635523b970a2e245c88ad9171d48e644a8078a46f1b0435e82b90f813b0e7618bc6a46b2cb44098bba9c330d4c70c52338d822b8435e52318ae6006420090b6a45f14c429686bca45b1afc29a86c0a08748b4821869ea44b31dc912501ba0362e32912cca1244931de1a98c76a443488457f4c7b8daa3442442c88517b62fc45f48b81163a2d4c5f18c7b1a46305a916c6a31cf6295c91651bba3762f2a338c7130ce216ec023522d85e60e42147c28f03ad48ae0678aeaa453006473d52278cf2096c3b8874aa44b0bb41a98d07012a0c62911d21d0d3e13fc0345221901e2bd290fc6d321e94876351828f0d3d31ee8a38c7a9b7b020c0428dbca4370c9c647521980ca018c3c54a4194822a2c5678c1aa42f28e45418ac71835372e1ac889f1b9505be44a816f00f1466e1fc919aa42b200c18f48638cfa218a159c2b3072d484e3fc87ef055e0b92072c0e519413c0e1798f02a42322447ea520f95ca204457f520d96a6482e4088b20a31f0c1c72e918e957b2af45725201a4022dea904cb591f7a2c1a903c08b20ed48168d78bd7162a1bb45c6520386a6352a672c5e919ca178a900cbbf1ed239c432f51ff96ee2eec5e68bcb15ea2e2c0c8854723dd370e6e18bd4a3fb2de445d8b7aa3f7))) (q (ReplayFast.packedGroup 6 0x93e4478547049d418e826889520d9417e05e807c99c70ee46714ff9880224a403e4c1d905e098c60e4d85914636127f0cdc71dae1d1a7d9d077010647a27c8c56b0ad201f44008f6188d2417a0b8c17102b1097e008820304be1eec15e4e238d06080c71186be9ebf2c043c88af89e4f495c9194f1d96022bc401e8aee9e2b19fc04387b91ff13b7e4e787d49dab2f4c5dd861f17593b161f583909ceb1eec0084e6987d60042704c6bd1d8a48da6f1cbef174a00f45da4ddb8d7e48b43e045758aea15cc03e4d679136066c6b3843081031e445f3407f905a457a03ec07d010201fc0084d4997de2bf45da8b5116d22e943168ddb19191426284858699e7161c2b285be994320b408f85e698fb41341f5843298f71c4c2da8fd5008e3d8411f47b78f6e1ed40084c758c5a2eda614c89b18b610c2536c67f1ebd00b64168f350bbe240c327802d0a1229b22a2c62f13fe357431689f9128a38d44dd893d0f220f741bb85450b8a1cca2a2c5450eae1cba560cd1d13212aa60d78208942b11541288990926b18b450a845482c339d449a816093ef282c3a649dba40621a41a9870d03fe24845fe92b30cee4984916846f0f1a201417882ef1e4e276c844844308921f745b8921d13ee2dcc736862d142927de4fb88490bf622924fbc5df1206199c92a49e3a06e35224edc8031e4e1c344cdc4630d3d265e3068854854f21741538860931b0d5c63e49878e1e1c5a4bdc82b217a31b430983bd10a925de31690d690d71bb4639896f1a2a3824253475d8cf21dbc413863d90a21a7c2ffc507192d128e5ce8b7723a22d8223bd11b17d5115e04383fa88972bdc5eb8bbd19fa2e32205ce5908961b02127c1910cc1064e5c58751171d05861998c2881171e3c63d40898ede19e478a40738dee19dc360406185160ba201ccc6d0f0a1dbc1de8de2803b209c3ba8ede8037303442b4013911222d2008c5ff001f0044009800f0072006c00e908710f218f201fc1e7191d00f64c8862d1cd1007600e863c805f159c30191bd20c50076030859f20f2004400780130072006c00e840b0da6421c3cb8f90803b00440078013007200744bd87010079007684380730082004400780130072006c01f92ab130e1b7c2a3859f20f2022400e802f0c4631d404581611d46115c67989fd13fe35bc6ae917d0fae3c2c32f82c51e39058631186df0a8e25a44b7896d080e26944e688651e1645f474f87d70f9e30640b0408b9fba25a477540738022004c0078039003600fc95589870dbe151c2cf907901120074843862318ea022c0398fdd08ee267c4e4896909463c2c76a8fbd22fa38da045c59f20f2188c0088013001e00fc9558039003631d442e8011001e004c01c801b130e1b7c2a3859f20f2022400e802f13f627f44ff8a091ade35747de917d1d3e1f3c785865903261d744588991132e17da030c5b1133500e601c85b5131900e62cf9079210e00e4127886b13c6004c008800f019e3f844ed889114ea2b043168991239e28244bb89fb1f9240144fb40398116004c008800f0072317c0308aa898bf1c4c62f4c438df23a52030d08700c218f62d689f680c316c44cd85b5131a003c00880130b3e41e431e886b13c600fc3118fb308164b4437c898700c21fec6338c4290d7004c008800f155221ac76d91b890d716b48cd898d049e27dc0c8800f0022004c2cf90791942022c554908710fa21ac311881113b6193418f83cd07f232b47e3911f13fd21ae554889110d5466e1aa919aa3cf1834801519b8026004400791e705da466a7efc62d1a4d17fe7ef85fea0fb244c8e1507580c6096c7e24f998c36496a7b0cf9904810e565d38c9520f90e3e1ca87ff071d3cf63ab8f3c9d1741d42164cc98cee31847b086c081cb2ff424981ff0dee19dc91692b3199249041778c451d160392973c62316a939be73789fea5cb4b0455852e38f2e1b4c7f952e18c5a328a7f9cff311dd4b7e0318618a533402c57a528383222d5a1cfc3a1073d49d676b8742a0fb41f457f527196ea2d1c5798ce716bd41f65c0907d16a540e693a9039245e49c281cc68325064a640409038a5bb2e6c5d385ef17314b6e40085730aea49040fc8e58a0fb2fc4870907ca2cb2d6c62bcc6318ad41f66318c50a0e725b47514ebb892e41cc043907c99bb3aec66e9164a5b32d5c4388b6a95032a045cc52d7968a0f5c5b9507d8f6a41f296acaef173634b45b852d399ba0c12968d2bb0f6a4aaa1d1c3a31075147e4ae896111a6015c28f917ca4b731441eb925b13f54b3e4188cd4a59b1a444fd8a01126623049658c83060a0f745ab52cba5962d1a6dfcdbf22ca217a8c7d2c9231e4b2e5908ae7167e2a9459e52c9965a2dd45a383d723e5095e1798256a58f204c59252c59cca3c32805c0cf01fd1d7e3af900a9c0f282470352c192d2267481a524b8ff600648f0c1af1cb124063bc8d368ec3070c17f42c18be247820c9c5471e16197c0af88cd0326240460c876105821f6285ec82b10a621441dd8da4a1671c044124ea58cfe380638092609b8b12b42cd84969b3b2db45ad8b3d16be2c8c7008ae89afb1124620d22f09b526a62078411058626a225cc67719562ff41f78c4088bb122422e84b888cf01a4636846688a3200c4028450938f42cc5f38caf178507f60fe82d7047d257e5d98bc101fe) (q (ReplayFast.packedGroup 6 0x14ce41480090b6220742da859f1252224c43486032472159c06f90ab024a04b40958efb1e6a177c30d864b0c9e41fc2998a8d239627fc6ae89b4951b4344546807c936b4424225881323fd24a6414800911262f1c301856701be167c2da881d0b6232d45808b97032226d45ee90d1125126d6414800911262f1c2a388690c0626b4503874f0ea226d442b8bd31aba411c1dd865f08d6186c5024f2797be2f945d08bd5171e39c48a386230da63d442014efb88d631b4824492985ea01f43408929088644cc91889031e4d24a603e86810ace3ea470484491df50bd62b3812d05ea24a47c0864b0c9e38748f140098c0621542da90471fd600227c6c35d216510c65d08af908623e328a9c65f1aa2344a0b3c4b11b4e1e140b350458d522c945818b3b1d9e41061eb803ea01b217459d4e0f90221772700cb33164a2cd47078b2e912320144008e008e231c44575926915c91c46388833d06722c22388cb2506862c0a196c32d22a62c92358c61f1ba912c6415904485872de433b868b1d12037c5be8b0900821bb475184a908a611bc35186b11cf508c625f904081bf08c406f86f9214612c444882c30b3e16b471680df1c8208c43888a650df21b1c8fb8813173a403473151f7965240ac73142c38b3e0b0a251c8ed01f50b0e25184b10462422406f86f90462428c11880df0e261be48fb913f112216d425887110d8e433431682c30c1a400c731900d102640aa909c81315c90b0e7fe8a0913f60b0c8a792129ef311ec7bc829ca3ef037c388823114c946c6587862d163d464e4a38b28a26f184462d5089975a204c5954c69973e22ec5d04a7596162c3414e8b1494cb2e2c4098b268963224453a44a3912220ac8448cd281bf08c444884b1105220ac41283210b3e16b42da8e2d14ca31a47ea84a3219a47dc7168cdd0946037c40992ca81bf27ec50089331182463c06f90f296c333745ad8b9b15de464c5948b7116864b146284a65896220a4448859f0b5a38b42da8825105608c4532834f219a41444098b1316c22e745a4930915e941465818b2916422c8c9848ae494cb224425885b50b5a16c42cf8825105620a411890cd06be0c041618b2f229e29947329212858738b44098b03154e298c50c8b2b16522cb45918b2523622b9459391a311f6010437389fb13f227fc16182c912da28244a28d5d1dd618dc71a8e7f18353f1e1ee8c2a9eb32d345b28b1726122be255ec08501061f12258c891104a44dc25880031eb221541e0839b1f8e08c453a859f0b5a16d49858abd229e4b1c1e89050a61b2dcc1e88b5ca61708c48664abd957a4b2c409921397762e749098b76a5972cac59491b108a9484e43e8cac957b0d7c18083211402230455e881314cb2eec5b08a65154a2dda55ecb2d16462af45924cf7962e2c2c67b8b0c816702cc03e51378b5a44da8a2d2cb16a944de258800311223d6442a83c11f8e3f548a2823114ea167c8a48e2d1497204c25140df9496204c5948b2519ce2b9201dc0df00753d6625887811b4d36461ee913692133d645d6466b9606204c58944b19122214442981570c2a01a414487f90cd616c48da423191221c143bc84b112121fec412885110a6055c144842100d2141c2818d910462484a2ffc5ff10a124262d684b10e0a1de4350869f112220941188731084215fc42c44b18ef21c1444884b10b5a24228a4cb3b15ca2c945958b2316522c84876c62d239d12c63bc870511221fe43fd885110a619ac8a48157236a01a4258828d1b211cc648487310d41383e43d8e0e99d31b843a88d11139626ec7e984bb1392101c409868b164643b459588310ace438c686860319d143b640986e110162cdc876862d1f27167c5944f3b8342228c21b491b8ada246a3bdc7070ef5041e30681068037209c00d49cf8f2236c247dc3d11216399479d48bf917e093a47ccf93139e3ef2458c89b10b1091e89290750a623efa08cc37306e23a6408c88f911f6001c12388b09cdf39bc7904ced99da2ca2984c0cf0662344c68e8e5ca60b11bc98248dd904e23727e6cfcd0b954aae37692aaa60f1ab495c53058f1a3182981c47b12ed4c0643d8d049523033c548900aa5ff19f40e947318e620a1c17248e78cee239a97ec75704921cba97dc61f1a194be60ed9030a5ef1b7c3e74fbd8dda3ef297ac46f17f94bce3a7872ea5e32b646a68e3e93d7030c01e40f9867a03ec07c818713d54bbe29b864ea5db18b443352eb9a9a34328f7c8951c09398630f91ee98c7318c42f44319a3a402a173c6790ece3982156c431086e0ab417352e9a08e3bba955cfbd1a9a341292acc3b0a0e0222920c5c924673f3442e4d2391de348c736494386e6173c46d8942a4530bd403e521180321a0c72c51e9a4223db28e8cfbf0a621d128dcc2630cf21a7c88d8fbf147d466e9408e7aa06348b43608e59225248a235cc019002a40c435c86a08f631ec43d980109d7f3afc481511f904e02227c4c01519fe3e2429a87c08adf15bc14b4457810a115a25ac7670ed2438a257c35d0476011c25784b508a1446e3fe880121af1d14298874a9c231ee470845718e8a1d3427f84d88adf15c42b7807ca17b05fc0084fb9905e0fc47dc5089a08e224430a8fc6a10f1f1c3298b8322763ef2605cc0b20cd41e65ca880f17150fee1cb839102ee0fea836c7971cd9) (ReplayFast.packedGroup 6 0x26a61a189a8a413223c9574ff1911e3fc28fbc32d2599195e4478656a31f47dc5984d3b911e34ea201c87d08053fae7f58bf088fb11f45b650b7865a463a84fc88f24114266090909e9e2b162478a48fb90fa23ea737c87d1cdd23e644788f893c7159c4f14f7586024b4a701ce031ee9418e299805a82c31b640b0490b90fa242a7dec56d25b53ee609392589d5b223c7de4d598aea42da2b5cd591c3909662b58258980f418c91c45738ae6301a2eac2ed1f7115ae2ea857485e3426409041339d5a02f2098c56902650486177813080fb048403e411b823601f2093c12700f9038e071807c817702ec03e412d825a01f2057c0af00f9029e053807c816302c403e41338ad601f2052c0a500f904c6178807c815b02b403e409d813a01f200bc0170261005600a8132a547005409840e9802a03a2937c771223549a67b4911aa4632bec5758ae31cbe2ba2914cd4d19e13da68618f68a3ff26746d751cf976e2f1430e8ba69fdb3fb45dc4e0390d238147014fed97662ebc5d58b870f2e3fb2861c59f218546065f88feb17b5430e2d690c2a2f72cac8b7c811176d44ce30e85471f36197c2f78f70a18716c4091876f0ece09a48618bc117562ef45c48b9b25c22f1a861c7670ede048c2d88269218644cc8adcbb317722ebc5c392e3173144ce4088b3516762cc459392e1165143fe4088b26a1872fa45f88bdb176e2e549708ba6862321748d38310a14f16d457d46958d2a2c827b8cbc51702064457f40eb99e234445b740ab815603aa78ad18122f6163414e80cf15d92a265448aeb16120cc459f4ebf96be2d1c5ba8af3239e2e6a4fbc62d16860f5c5b845e58f2e34aa17bcbf116d62d4c5d38b1d26122bfa091c76f0e9219e47a985670ee63c9c7b88f13206e3afc41687710de616c440389f70bca0bdc09185d70b3e3c543274f13905a3c4c782807c93ef20b426a87b913ee48b278ac771023e20b465085e30e6e42a46304aad905a135478a409b955a026a84ad22d1f6541fe40b87489ea71dbc3b38f53223129f653e89d700f93fae3cb8feb17893d4e3b787671d7e1d242d8859f1ea62fc45e28bdb211e3fae5d38b9511b235b27a9d199105a1dcc7938f710ee240dc2d8876f0ece3afc134874f20723fac7a9503996da2d645af92e316b53fae3cb85b11fd627f46b7881122d23fb45934feb8ace2174604861b19aa167c091864d24ce01f275fc5ad1ed117ee2fd882d1d7d3f4e091807c9f2b07348b74f718ace20b426b846313c53c9e3b88125105a1dcc7934f698ede1d22793c567206e179c26b8efb9aea387617992288ec3215c353839b0ec1026e00887b90135382684a90a69b6f200c18d81bb14a5365e30b8c6c9afb16d486142598ad21ff430a8da70eee458412c911b09b1358e4178d7e99cb20ac66f83bb1842369c4284cdf90aa185c6db4cbfa48e48b492b83151d7132f60bf9246951b45a45e247f79ee22f8a389c71306b2227c17185b118f6021c3fb49b5922232b2494c8111b9d0ba61748087055e49bc92942f58e020d4c17a432d865a2b9c5908339167d1a5659283d7167519365a392e7168514ce05e90e288ef20c467242f580be333c14381d6834710dc21781730345097650f9158818318845c140bd9052037c2b386030182363c4348895112609742cf8fa90b6a20742d8915f097611dc42b874f05ea31b43c280bd140a186c325907f207214cc5f28beb178e32d45cb89ad17b914ce8a391cb13f227fc4dd8d5d0e5a480217ac6030ace0304414825d1f52457c23b885709fe16d406f8ef505ea24a223bc25d0b6a03047d48d8f103a225406f884b05861a9c30185671052457c77a89291b420bd67c08d968587054c7ca425d84ba03046c78893112a21a4301882901be42ac2cf81090b6a207441085b101da011c17a846b058614cc425814922120f0c61f828d0512073c401824114a611da299c603105242ac1618463008e04242b38857129631b434e8807024619348849267037208f423bc477197a451c74842f5818216c430188292156159c06f8f351206177c65f86031052159c06085b11e6a177c6c788930b3e240c3278895103a495c4a5915b1ac509760608d8f1126225443486031052037c5be8b7b17062dd4757825d2156167c40e85b116e22dbc56c854713f627f46908d6f20760b0c5bb875125ed0b0e30185671052118c23586771cb230fc40381b90246193212ec0c11b1e225406f8b831d5e224c5ba8b7b16fa180c2b388290b3e3ea42da881d0b622dc48af8aeb16de2b6425d854713f627e44b68d21137640ec5038fd316ee330433b88070586029c0d989db05ed030630185671052037c0049239112609745be8b7b17062dd42cf82f516e22b644fd8d210a663ea42da881d0b623bd406089292076179c03288630cee35f470445338c0648e412e8829164a42ac0928efb254509762da88290012224c2998bbf17ca21a430192390ace037c7b4859f0b620bd45d08e710c46197c793899f0d2a101c6bf825c8a67037c2998b3521fe16d406f8b3510520024449856715f6167c17a8beb10d2167c5d190dd10c601f433d8d7f169e033c92d45339052002444986030ace037c2cf85b50a663ea494a8ef50c963e043278e1d05ea030466f892900c60e3c431826685eb180c414801505e924a60608cdf1e89)))) (q (q (ReplayFast.packedGroup 6 0x1bcc2008b5715d200b42d88b59113b093c41cc7e513491d7e1a890b90cee1bcc2008b570b6a2ba489180df0b3e16b45ad8b5f1aaa2cf42fac5b103fe4acc1a98047212917ce33f8f1288032c8c66185b515d22c8c1a89123112a31ac583833d02662d742d886f30cee16b4204859f16be2cf45ad903121e63e8480543b382f603a2016c5ad005a318c5b3407f8b6a3fa2016cb5f0bd60d445b6807f005a17cc2f68b6b16ba159c41480bd0cfe0ecc3bb85f5167a3c1484e8aad0802135c4818f848beb2d7c5b6807f005a17b45ae85f316d616d4574813316ae315c44e43b386a22d7c5b6807f005a17cc5b585ed16ba20a42b380bd0cfe201c0998b570bd607d409083b3167913ce2d8843b8b3e40c21d9cb6d16be16d42cf916480ff17ac1a881350bea17c45b58b5d026602f433f801b181a2c8c1e1828d025e330a016c5b107662d5c0168b6b112a16d45748b5f02662d7430f85eb1c762d945358b0710f21f1c5108aaf16b2497c2a3804100fe3a8c254843b0b3e2d6c9788ad90ea21d5c4ff8d5d09e501fe3c88b5d0c3e21e44fa8968805b16c42da8ae916be17bc5ae856714d62c1c2f5835116b201045508b3d0662167c5ad90f3190220e45b2878d0cfe00b47d380b500fe23a426b84d503b64ab2016c35116be17bc5ae85670cfe20d43e385eb005a1bcc3af4aa196b2167c5af85ef16ba159c2f5835116b632045b2867f105a3c4c782840109ae2a8477c4c818ea64bc25b1c82d1e26100426b92571df129ae1d98b5706a21c041ac80dd224520e6311898313dd1d7e1a8878d0f222d9433f86bd0d7e11bc0ed8d9c87670ecc893451f835e074a1d9c5b519c232045af8547093e0ffc43c87c706a22ba4023819107661c042cf8b5b0c46315c32f8b3d133e0d4c203926b15b24aa45b243b38a8e127c43c87c714422abc5358b0724be427c6c080410f3e0ecc4d5897316c612a43af851f1be90ece1a18041059e064446f88f7118203f42908a59202e0be441c83b299c32d7c2a3887913a635742da8ae90322197c311889c99032d7c313854710f216d42cf8ae916b606447ee900096c718a48ef475f8dbe151c1638ff10fb21e7c469875e90d70bc475247e58686010433b8c7310d639ac29046358c6a32021a8d0b91ba20d4476d8b670b6216b45af8e0716c51296385871686a316b45ab87e5160e318c5b382cf16460cdc5b185b116b21b6c5af83511ba242e45b68797094a427c5b589d5074e16d44608ce08abf11a4282855f0e2e1a9c03392fe9ba316c42d68b5f16c61f945838b3d18c62d9c5918b6d1ba22d5c703c59f22e937463cb887b1fc5318e4d68b228fcb1f9444ec59f16b51f963f2889d16460d74574835916ae2d8c59e89ad16ce2db466e887b0f2e318a6aacc5716d922763f28b630b622d646aa88690b3e2d6c6e8889f113a2db466e8c3d16bd37462cf8b5b1aaa21a42d88b5916c61f9459e8b671ba22d7c45085bb16da2ba43cb8dbf1c0e27ea6e8c5b10fca2cf42c48b6716c62db48ba8b570b6a315c5744d559a9642e24d6c0df22c51f9685c870d16c60d4c2d892030b6a16b42cf8b5910d22ba40238b5f16b611ec5b686231aaa200c09084630d3e1d3c8618b651baa26b44fd8b671a421f946e88c909aab16b45af859f16b62db43118b6316b211ec85c923716ca430c33c869f0af223744038b6b105a40e45ae8b671aaa3b6c94152379baa27ec5048d210b22284c6484d558bde18746aa903486a3221c4478350a2cb4594574435186a22daa8bacb6d10f22d643298b5b20722dac970813316b9449e2d88b58a0831b4c69144a59ea61294773c5ad16bd12965ae8b6316ce2c1c36a8797094a0ffc77389fd1ade16c484f4f53905202f47a986030ace07d409088dc9fc70cdc8204ee78c3e0c4249dc6030ace3ea433385af1dea24ea741c60322e936ce42c81d11b4936361ed8db29ab71e7c1ec885e8a8b1bdc25c8fe2894b0ffc96c8ee710f60d4606f8b6681eb2fbc3638be70ffe1ff43fd8d8d17261b8c36986ed17b22c6c07a84a51956026496989210a6a39641a8912908921adc39a850f9bb64914741831e894b2e4c5a884a508de4b141ee8ba50a1e20b449a8bb48a1f4b141ee8ba517ce2f843c8885f166e27ec4998a0913a22bf42d7918d0b15129696283dd174a29245498be70ff61b0435e81db0f1a30244fd89ff1266357459b8d4513a23e0c06a8afd25ee2f8491b91270a1e20a42d78bb5178646342a38f0b0a8a197c12588cc81eb2f9c6c68b930dda2c6c3698bd90dc61b1c97b930f258a2d441ee8be717c21e445c987ff0ffa1fec2cd85a117862bf42a38b37224e32c46ad832713f627fc647893312da35740ed8e5d1a52197c03990a51bb617ac07a846f09260ad47ca84a508a61a7c2c3905f18d94c3e5f38b930dda2c6c3698bd90dc61b1c3fd8cab25a6039429a92449b1b3634985cbe125ef209c89352eb904e1d22973c03b0237046c05952db869624826c6c59d174a36342d5918c9b1b2f9c3c886c70ff634344fc8f0f0e2e16cc57e874f137616249628a4915262f9c56b9127105231b45da8de3026a033497e872f1b1a1cb2969cbd90ff61b1c37680990d814b363a987910c3e4b2e9758cf0a58b2da4957c82b0e91388e7118dda8d6b1ad410292598262201a8e3cbc50a8e2fa224cc499238d) (q (ReplayFast.packedGroup 6 0x1e342da8047160206440158b55121e02f43ca490f975238b48a9402b80be289c0ff8353199e200c18b828700551e4e07989a90f260d6406e8795967603cc7b64793935218c42da859f0a9603cc3c6890f0cee318435f846f03b61e4c190834f0f2925c635181af1cf51e565cb8ec316022c7c5d48b550a8e1bb402080cf061225c42544793935218c43c685b5121e3184237859f0a9603cc06e826917e22f9454d8a5115be2e5c7618b01163e1e543c985470dda0104254896f12da26944e68f3d1cfa2044676490f81e6243c59d495f9752308c5aa490f81e63f62482cb7b171e2efc1278af88cab12a432a8d148c63152c07989048a9703cc5f544318c3a355a0d5c0c3021202ca079c9a9228e10c48538e0f17d202f463980f3169e167c5d180cf0c5a16344c489390b5a3b0c62b8eaf01ba0c842ee8e5d13a22d9c1e6923e81e710c47078be9017a31cc64485ad1d86187c07983cd162e2182079c0f30862383c5f490a7017a31cc4d4914711c63abc2d68ec30bba35145b3882b0c3e0644644878d0b3e196c4d189a1141225141768ba312be37c406185cb08de31140848aad23c503ce21890a71c1e2fa405e8c731352451c4718eaf0b5a3b0c2ee8d4516ce0ce430f819119120c045ef87a70f522b4c5228a8f0d5217c42f68b170c6218cc430897d118e01d41e683ab121e386458c82c9038e29644a88955115e24ac5048d5d05fe167c5d18df11322197c079854b094206aa58bc9fb141217742188e0f17d202f463991470f1a167c5d18df108de318458b4d45a22e242a644c9a910d210242d6913a936336341288636907320c401644318f2210c47078be288631e448a3878d08623abc2d68ec30b6a3d7c4d888390b62289c95980470d060bd241cc9a9017a10c42d68ec30b6a31cc30f85b110712c5e4098e1490731e4458b8f5f1d5e21ec8a3924923f63ac441c920093632d3462b859f174110c63c889a9112a10245a6914701ba0d6c1908c6b017a31cc2d6859f1d8638b45d08431079a05bc7ac48b7916e26424d4c9b11352451a639cbb30f222ec25b1d0a717662f045b18ba2985f429c5d98bc117462cd45b1cb4f1b32402a54ccda700b20a2c0d149b197d624144d4c6f31c2a204c2ee491b8c3a3c2c78f49059d522f723a0c82d05da3fd43a0479fa11e2f6a3a0c567105a358c7828ff9025a17542f38f8100222a643a0479d968e2f1c7618c088e431bcc72846fb86a62484448926d216607fc45281fd05ea19dc5b18dda8c7318e415985e30bce14bc0084639825630ba318c63311a63eb431845a39022008a2a0c80d1649145e4d8906c89db20c4863448d88aa18b466e91d90d210e7e23d8e2885d7033c2378fdb1a8909d623186a482c72c145a08ead167d01ee033878300f504fe418839880472cec13a8b2b027e2ce40118d81166e2c8459291f9160635540b18ecf1c1a27d45964275827e2ce40118d81166e2c8459291f91606016c59d8d551d9e38343c68769222a3b0433c82ea827f360468140239b021d2409f8d81166e2b945928b2100462ca40678b3b0d2a21dc50a4023964a360459b84ed166a222c58186eb073e04fc5728b2123f22a9c5318b3b0d2a355481f81630f1a17743cf879d165a19fc24689e513ba27a46398407118218cc03a89050b462c9c020852104ea345401181db0d161c8435f44ed873e04fc6c08b3716422c948fc8b03167635540b18b210f1a2cb488a88971ca625ec0ed8f75164512366a98dd082c72c9443b8b03200a27ec64590eb1016058c597439f9b022cdc592839f10ee2cea1cfcd81166e24e44f48b0310162cbc3a482a5a1d6058e37586e50ef22cd209fcd81166e2b945908b2523f22c0c59d8877027e315c5968163127227a46a985ab164d058e5908ae516762b74592413f9652360459b8b0316422c948fc8b2b167635543c6869515ca04fc33f891b02c62c9c37d85a3166a322459641638f1a21dc5538a1914c60104377881b13ca27744f48c7312de30444608c83054a032c13a81db0d8a11bc24984a9094e387428b84ed1646300c1cf89a8827f2ca43c68b37167621dc3548b2123f22c0c5538a1914c62ccc3d487a7091a2c9c02086ef103627944ee89e713d231cc4b7840711e22304430827502c63eb43d6863912ce064472280fd0822150409f448d891a2cda6e8cb27091b123488a4d819b022cea6cecc57167536065728b21164a16b45968c571f2535565728695164a2c8443b885f13f624cc6458c2b165216746a98b268f372c9459a887b0f3533860a9838e99870a141c7479b964a2cc459091f920891e663cd879898c72c845938ae523262c0a5b2c19b0021022e3a9808a96bb437c572833116412d662218e7a96af076c6b94a278e0232aa334c67f05da358c4178a27026228fc131852d0cd200448578c44967b3444583cd4d1cd92ba605c81428ce30f6c6f946438b6e19c209ec13d01f91906320864300212ab610392151ded02563db80950d852a86093838e94d71fc429587c49443349464c43ef8a06156a0bac3ed07de0042054c0a902ea4a8a054c0a902ea005a4fac89723cd26b64138c66931b303c18b48e98dee016a3afcb23005a20345b446338c660f6c43045f38e9e2162200c1a1114626321a8c1230be60c2c350402d964626b47738b670b6a1d7c58383512172) (ReplayFast.packedGroup 6 0x134037804f00da012c03586f31daf204c90b4ec997a62b6c06f8ad30f762a9c43889cd12da204c56386f3198211a422980df15a62adc3768f5a90e30134037804f00da012c0358a410f8e26a404880930faa3d343a787510d8e3b2456346e788a63d6a2ddc3430b762a7a1b0c361015108764388ade83930724048808d043a088419f833d0dce2b5c54f85bd156d3b0e4088ada8f771eec74acadb17a720445534bc78ece3c5c554c67f0f5e371c3a384fb1dae3a523ddc21317a632d45638bc708771dbc76088270cfe2ac452b8745182a1eec21d81af155215d4722443b8cfe1dbc34f86c1095a10ea6cfc87b15bd363e4398ade9a2b21e456f4cd590f200ba5e9c04d009e01ac036806f00962f4c90b8cb590262a9a62fc80f15b52f764058ad697a71bcc5e3cb9715ad2ee64068ad6972f20345534b5990122b6a49bcb591ecd072e7a581ca921f2ecc6f88ba2916b19e40918cd50e2d188681b8842838b0b7403440fd91262092017c5ad1676345459d8bc70b6a2c0445a8b83032236342d88b970b3e03f45f581c50a8e00bc410835316aa243c7b6847d99ca363a017c02f01fa071495485b1172e2f1c5f585470b6a2c0445a8b8316760ce40c88d8d0e02011c65a859f216649ac83b88a516aa076c41380cf121e0c243108937237a08bc6ae847c916b2cec01780fd06b21c0406e8f6c805f16c42da804701fa00bc1ac88b5113e0b8c62f8713057231ea45acb3b1dee00be2da80fd167600bc8f488b517e22294407920317a522d607e85b516022cec01791e90b3e32d42d88b9717ba2f1c5c18191116a3d4c7ec4a238c36367c94a48b5978e2ee471690351aa222d223ec61b116900be5ee8b0116aa2f1c2cf85b1196a2e5c761899f129a3b9c5c18d8d032220445118bf116da11f406f81c5116a186c0178e2c9def071482e8f6c9ddb135c70e4ee790222fc406f905d03893b0e23d91fe8d6f11243ee84430d6d38ae36d8e2a9d6719e40974c05952629246024eafa0be161a754c46b236932f692b8cbc9d0f118c2bc84a49cfb2d74582832715c539ae23d92369ca32dcc76d8b449ac30c9c6b04e458cf23c4a71dc86d15bd38ae23d87a11eed3866561886f15bd385607e82ed0ace35d459d91e9038935662ba88311ab23a742f34d338de2016a24cc2c10192126266ac6f500b532864178d3310a11dd626787750c0e38aa0abc57502ae054c65084d7016518fe41885f9025618fc66a4e0f80321a1c6114e07905246fa65cc28d02a601a22d1c2c310ad030633c882d025e0c2c2b380c1094b048440340c18b3e03046c78679094a20b409791a109aa0c2c24b85b5099e0e5465c85a31be707340e880691fa6175a65cc679105a04bc8d084d50c9623fc6e387c30de63fec360822b06bd030633c84a50b6a011c65c882d025e468426784d50616159c4528821103a180c7768807187e215c30d864b024206cc0de80631b8e074c3c68fb303b637cc65a80c1178d37ce1968cdd10ca280464788c12289336e4148fd320be42ac7d44c43905215d409685e719b618e24fbc85d13ee217a60dcafb16fa2d3c6738ba293ef27dc96b403f96122cfc5bc8eb3007d2c7e36a89fb13fa34846b790ad2562306a558c6791d821dbc52b869f23a21d2a08dcb1915f62d3c9848ba281c3038408d40fd8b6203f2556c82f1c3a201a07ecb3b01fa34540e242f98cee4be207ecb1f0b6a2c0419e8b97008216b45e38fd910222fc406f905d0ede2fac5c1913b155a06444b988df11ee230407e852105f239da556c5b5160216b45e38b970b3e2ea458f8c4317d61bb42a38ab1155a3a8a621c679163e2e5c2da8b010082167c5d48c430e0a0b9c3e68a5708a611ac25386db17ba1ebc7f08e94955b2ab45ee4c4388de11ec6218bdc9ba3118c77d4d8d9b1a32526ccc9712061363606f913a916b2f1c5f5913b116903ee0c8834301f5355606f8e869a2b037c7b64ccf8f1a35ca58bc82f1ac60bb454a813104c6308c88d8b169913224c6624c7382ee4a8a622c2ed09d9308e3a2874b0a62136258bcd0114a103ce3c680f324ea1af2583cb070fad29461c883f307e200424afd0c321c523e64508e04838b16b474381c517ba26a45f580bd0b62167c5cb8ba91c5a3f9a157c0cd019230120e2c1c50de643320e2c0bd1352257c89d8b83178e2fac0e285b10b3e16d45cb8047175238b458085470322454c5aa8353005700ac66782af24d507165e38beb163e07142cf88f9100215a40988205148716c472c48f98b6a2c0447c85b1172d23e65c186ed210e0f5632a89d2838b2fac2cf81c4843f19544aa41c596aa2ee45e38e2d1676204c5e985b10cee2cec5d48b83163e0cac1678adf14a22a6c5cb90310dda421c47c81db139a17c42f688af1266282410f83d51e5e07140e38a4292bf02f444a84090b6a31ac2d8859f16022c7c5d48e2d236643344c48677127240c40ed895e955b114c39049a98b5a152a497c0bd17e1152e2d8854a8f2b36245788b73111e33f232ac34300821bb40c8854711e2085c6ae80fd1d46093c05a892e8c631bb435e86550d7d152e3c980f317062e5c7618795163e16d458080410686152c0798b97163e1bb42cf85470c6226a43c685dd10262f4c33b8c612062195623781db0ca91e560798b971d86167c2a585470f2644ec5c186311352))) (q (ReplayFast.packedGroup 6 0x26144b781d5093e0724543887900621b7c3768a8314be34d4959427b94ae1d1a07ec0fd1525072653181c9101a2a4a0e4c1c90b3e29da0e4c1c91535087676881d11b4d07268ee81c914f600d401980370c5a164c4c28c3319222a2c10e8a930da21b5c3658a8f14e62a0c33c87671a6d08760e48a7b006600dc3168593130a30cc10e81d5951e037c0ea8a96839347740e48a9304f629fc54d80370066188c2c8880b150600d44c28c3319222a2c36b88b514e509ee0e48a9304f62a5c8ee86d10d962a3c56a8a8284f707244048a92839316b40e441d59022298a0e4ca9b039200d401b8a7f0c4607544c28a091866268c4fd8c911516087454780df152e16d44378a5b04f6299c92e8a6f1e420644016865b0bd61d0213dc035006e37b4531421d806a00dc46a41d5953629fc3118033006e164a0e4c1d50392298a10bc87910b9075607e8a930d8e00d401b87050e162a3c10b8a7f03aa00c210bc0fd0b5a2a4a0e4c813150503f64068a62812333b4596408f8106021452883fa811b1c547eb406f9766037c5da406d98ea2e9a035cc090c9a2172027c2ed1d4901365ba8dcb1781012e5538ec3172e2b5c07e81c915762e5c56b8217157e02f423e8893158609ec0998ab315be037c569809100d601b4026806f0096013c0478a3d18ae390c55589a5011a16c43698ab6842f2b7c5cb8ad701be2b4c0e48abb012201ac036804d00de012c027808f147a4b8419f41c9972e167c56b4091972e2b5c0488adb01be2b4c56f8879158607242d28aba839301ac036804d00de012c027808f147a2e5c56b809115b6037c5698d9f15662b7c43c8ac3146e29042db8ab702662afc3168ac881fb16d454f40919c322e5c56b81c9042e2a8a047cb9715ae0724551808f012203f456d8217843a38ec5598ad311f2190a07ec08f10d22b7c5cb8ad703922a8c06f8c6b15a621ec5594091811e2b7c0e48aa3172e2b5c3808ac31b1a21bc1ac80dd15b5023e74a8b9715ae037c04781c915461c0407e80dd15662b0c56f81c915462e5c56b87010b6a167c2d88a9f1576011c62b802b1555023e56f81c915462e5c56b8091011e0c841ae835906a62a7c5598aab07ae104c4a8893315ba085a205c77918b6041a1a2c2e3141e1de41b587fb18b636cc35043339002102a13dc62315bd02366b7896f011a3d32049c70906d502363c681c91546023404987910f2e2b3c56581ff0cfe1b14655846f0e0612a455b421985da09ea0e4caa717723b242d88ab717a62b6c06f8ad300d601b4026806f0096013c0e48a3d04322afc56f8133017a159c301879710f232d455992ab158e2abc77786790eea411a10cc2190b622adc035806d009a01bc025804f039228f45e98adb01be2b4c36a85a115764b0449142198b622adc035806d009a01bc025804f039228f45e98adb01be2b4c54f92e5042f167c55d41d5918625a20e4caa7172e2b5c1a287bb172e2b5c10b8ab3154e07243ff88030426023c0498ad31352367c40981d5158e06cc3798e7b03a61a74033806317a62b6c05e85ff187e2afc44985eb15be2b0c30f8ca883ab2e5c56b87bb15a6085c5598aa703aa07243ff88051006084c4098871158e275437988c1239a0e7455790d11afe24dc70e4217954e2ee455381d503921ffc401804d00de013c036804b00d61eec520809101260ccc54f85a90d7a2b4c4d48ed70de6086455d85a7042e3adc0e18cc10d42114c3a78f5b232a1f4a10cc091043222544508adf15b62b0c3a98de084331bcc048808d011e024c10c84090fa62aac4e680cf094516a635e8ad30dda0cfe2d88ab686671eec1ad85bd156e088456989a90dda2a9c0ea81c91006084c048808d1dae1bcc10b85a925f20892110c89f1c9108663a787510ea62b1c56d86f30c790756553833f15ae0cdc55981d5112a3b0a0eac33f15ae0c84773882483930134027806b00da01bc0258333242e2f743dd804d009e01ac036806f00960ccc90b8d15038607240ea86e115a6037c62f41d5809a01bc027806d009601ac520809101263adc45789cd101e2b6c06f8ad313521d443e941c983923b9c55341c986420134027806b00da01bc0258333242e1eec41288690b762b0c0e489191aba390c4078adb017a2afc30f8ade83930134027806b00da01bc0258333242e075410c81c9154d07561998d150386084c048808d0442076c373868303a91b9e190882510d20134027806b00da01bc0258333242e023404986c10d7e11bc3c686e709522adc2de8a9f067a2a9a373c091012625b44e6880f0fae2b6c06f8ad2866734540e187bb01220234049867706662adc5cb8ad70de61f6456989a90dda085c75b82210642076c7fd86c110d211bc8628f4c8b7716ec4508ab2842f1bcc33b8091012624644578217139a1f4c3a786e70d3d1f665cb8ad70d7b2a9c1a2c0df1d850cfe19f8aa686670ccc68a8b590689122e80481d2868b070c77b8ad30dea19dc3758d8f0122023436086bd03b61e3411091ab1e990cce77b8ee10e9e2d64569848b1a2a070c04880930dd60ccc45789cd1b1e1f62199c091011a3adc110832106660d140ed8aab156605d418b4b5996b23bde2d88ad696b319dc4808b589a2b2a9c68a8bb89daf01bc036806b009e012c0268ed69a2b3454764c5ad158534565e98adb01be2b4c68a8ec89dcf) (q (ReplayFast.packedGroup 6 0x1504374854912fa0f1c26185c10c5e0f8c28a85811056283c716859d1711010e3c8874f0e5e26ec4e589c111e6203440588091a1a146c50f816d0fb21eb445a863f12ba25f44b38979004a130c2e0862f0b8e14542c085d108b231b409a871300861ba42a487d5058e09dc2a0837507c620ac5078b2c808701d44a487d912fa231439789bb1396270447989bd191625b440d87d10f9e4ac416682770a920dd425383e5066a010a31fc80d143e34340b6874f0da211dc2ebc7ad12f2130c3178b290b362cb22e8ca350b3628b22c0ced50b362e7228acba70b362f12012c4e7004911de3cb851510ba27ec4fc8d2113761aac28c8cc6825f19dc0974081935202021f5c78d2566451a1e5c70f043a01de7c88076846f0bb411b801082af0fac0ab80190256159c4188477106a180c05e8903259e3564265884f02b60f2c823878110ad11de0bd90e287d7055c2b388311b7a135c3428903206e096c89282911c6508de1f991e282fb2f8459983291699055e0bd812b02ae34bc9674157846e38742b3883102fe05f42e88157120508de2b388311c3a021423b817f025604fc6298fb8810302045f0417b8ace20c411b817b07d618fa0abc83102560e4c7b584cf0e3a055c03443eb90620fac7938c1503ea096c81b43eb88c619ec00c823702f604ac41883eb0796175a1f5c831243a23a42c043cb8032020c2b38831206e099c48185871c66132c8238153209a0f2a11bc12b0106159c4188863046e40dc2eb890302fe0fac2c3863f0996135c034826702a638ca31fc8631df63ee21f5c5671062118c77d90aa846f04ac2b3883107d6118c70e8efb046e3daa1f5c5671062218c09583eb1ed6200c90e870d0b033b74352829119850fae31f812b0ace05fc1f983eb0b3e4b3c55186030de61c2c382870d20f627b4885888482f720c4095817f0bae159c2c08aab1546016c2b3817f106204ac2eb858115562a8c47483f307d64b3c0bd81730c7e22cc94e8049154d2aae418812b02fe175c0bd8567131608dc2318f271c3a073c0594aa78afe4a742df48b3906222cc14b84931c391606095817f0b024b3a551c085243a4a5c33d847694830c6c18c81db14810a6e5f78b3716a22bf48a383dd2435044614d8aa310962cdc0888a048eeb15d414d884b109a411c3ba869f1ab2118409641b5906215d409685e6822334cc1dc8b7f0536212c4269047038621a45f7846b156a3ea434f8f1717b219ec0da8be10f4204b405d92cf15fa186c19c811095470a6c426884b025e19e433b867b0cfa016c0968d590d4d28164188749153e180c14d8dfd208e0eec23586670b5e281254fce070e9103863ff87fd01c10ebe5f7882b16d2194c6588bb5149224f44dd83af0e5e3a9c3998b930eae12fc42e89ff1aba34a42f885c5118e0dda46ac8d5126d04ee1ba83770276231a1d7c9bb18922f3c3298cb117de0ebc5ec92f31dc10ebe3e38bc3195e03d46ea89fb1402230450488bb03b61e445da87ff0b3a2e9454f8b1b0b662bf48058de316a2030c18d831f06420d2c1e68b3716fe06441d74a9f978632bc6ea89fb1a421e443e380f5174a33ec3d58f37215a2a6e2d98a97974a292457e82af1bc50ebe4ab83af154a2fb44158b68855b053405f836505592a4e7178b1b233e2d42547cbe717c22cdc50f8a8b98ba0bfa31cc8310ace18e2543c0cf16ea0f5c50a4a8396ee315c5dd4a7f8f2e3e3a2d4c5a9170929ee14e8b2694ef0eb493d4a41879a290251ecb29164e251c572487f8426481443f8797147929ce454870294df2f3406f8bd0873f2c348d88b0315c62c2c4e88d1d073d299e52f8b1c94c72ca45958ffd164d297e5d38b95128e2bfa4eacb0d13aa2c3c58a8b1925c22c2a52dcb9f175e2bdc067803c80db01b46844a41a2aa1ab251ec1e71eb9275658c886d1639012e0258c048933012c24c4937809638da018c03100962c7a157c03100960aba48dc0310096246a3ccc03100961e62118c04b006208c207cc04b01f10466018804b0231248e0258031182507c6018804b03e1235e0188d3a91ab00c4025920891a7012c8bb48cf8062012c7f848c9809623223e5c0310f950b1e018804b058d0ec602583b0919b00c40258e46919700c40258fac822f00c40258116918f012c0188e4c918700c4466453f806214fa456c0311159001e0188006915300c445448b58062012c60148718062012c46b47d9809600c446947ad8062012c3d640758062012c03a47d38096233a02bc04b00ad1eee02588ca8e27012c60c47038096231a373c04b15a11b36018804b19ad1b2e0258c348d7b012c6184643850e46d231ecc5715c916ee5ba8ecb16e116de2438bd50da62e3a2d2c5a513f516a65b78c5715d916966908a09073e1b3457a4593913e1c4c1ac82e30f6616c463d45918db623ba251c8111605104e06f90e287f72c9c4088b94876720bc51f84fd1c1d0d7618d83b3062d0cfe6c6871882f305e49774303968e2cfc4478887169e037c5a9409b8e0619fc04d41d5810e095474541c9886e0a2c15640fd93220c0c22a4037a36a21641708da6806b1ba46784031806203f2019c2e11b4900c601885b114e500c601885b514b500c654d859f14ee00c431180328063298c01b859f14ee00d46f68a67006200ce2d68a7e806300dc2cf8a77153600cc2c88a0913f6) (ReplayFast.packedGroup 6 0x445455a8ea10cee1c2464d869f03a207340348a7108c6369c82f8011110a038442b45558dae26cc6ea4527901a146e59283470b422b921bac80d02da44543a7876f0ef20dd2152c80d006a05b488a8b29198a0a943a787790b3a2c9c1bac375080b187c59d4375901a0d2659a888916662cec2ee851b1a190a960b69115101a331459984bd14320a9442c88530bd618546d387fb105609bc5918b3b10ea187c1ba83ff080a149c2aa885d13f627fc1a48c8b1aba2c0c40d865b05ba0c8475e4555967617743788e0c869327ec4fc89ff191625146ae881b1c6a172c32d8349022624da293c8750ca6203438b86a1164e0a1c8da8b351a1a329c69f4405901a1b1c37286a103a22c0a1bac61f10ea20345918a191016202459291a307a239bc4fd89f913fe322c49e89451376357471a85cb0d9a196c381805702260dc446589c5080a1cbc40d87c90ec90a964068035097605b488a8b29209e0a94235846318b62c944468b3b0c3e2212152c39b0ca620340af8c5b208e2c94591888d0312369c14686a70d8e168457282a107a22cea0c4c8510b0e1fec0b4c2c30d49057e03286150b3a143442885870ff6168434f902d1eae01ec38485611b36149c2cc40f799361edc68d8010806b12ec88a816d0c3a0624504858b08de285c21f85190b1a322c690880d143200d459d8875054a2cd431f83ff0aaa19dc7708375164e13a42f886e9103603dc3c681690bb903de2a386e910ea21744fe89ff1ade35748be801302be03dc49b4555901a28640618b3117f63b3c40d86ad0642076c3658b2102420c6a1bac61d0cee3b845938f9b133e101c686885d16661e340b442a5901a44540b6861d0312282401a8b3b0ca612ec2aa82a518b6319c44c89ad0ff621645998d371b4e2c9c17090691caa46d2152c80d222a05b430e81891412322c01a8b3b10ea12ec2c5846f142e213c4598da706ea2cc414e8b270e0e08741528b0286eb2034750837503a21b9458148b3901a2c9442b8eef0ff620ac5998d3716462c9c1e8906916621bc495d83750d821e3440c86e503b62c0c6478bfd1641155623586150aa9213e4068b3b10ea05b430e91150976213c442846b0aab143455a855514f62cc2442c39b101a2c9459d8a19222a05b42e09047164646941e889f9127a25141b983710b8a090c3668b330cf2209c611484f87362c9459d8a190bd618544269047198a2c8c8d28b3307a227e43e8c93d128a1cae36683708e171c1c76846d18c2a316a31fc8890b1611bc406863f1dc20dd4327c6e9164d18fe4068b2511121f1c5988bfb053a40cc4cc8b26806b44540b6861d031228242c5858d087e14644068c6d0f061dbc3bc8135166a222401a839b18b60ef44068b23164a2cd45998a1902da2cec2ee91a507a227e449e8945137616041b84035901a44543bc8b3511121dbc5998c6d0c2e04d43a78a19097605b430e81891412162c2378a17087e14642c68653102e2cec2ee862f13f227f449e8945137635bc397803504862c9c2c08b23105612c470e8391114e0f9c59080cf1331160625e92fd0d9a15262e280d086eb205c875881b17fa2fd20c4c16d0c3a445440689fb03121dbc3bc8b33166a22246868b3a831312ec88a816d0c3a27ec0c48541134624fc406854907360ee462d8b2308d61854286853b167621d4523885d0b8a1e341ba82430e561d1c5994549a22a05b430e89fb031215044d1898f101a160459a8549111218fa2c0c80d143205b46338899135a20ac42c8b3b16662c8c2f58da710ea218445e84bd1c6a09bc46345498c3a203459a88891f3617ac7778b3b0bba21720c4c54902da22341ff89fb0c3a445440684bb0b0206248d28b3b1056411c42e8ab50f1a40ac0c7c6790e8506260c784e902da17c42a48581111a27ec88a880d166a062431fcb271dc22cc48368b3a898711a433c8987011106264fd816d0c3a44544068189204e2cea0c4c9a3002606243748a19139a12ec26188cf0f1a1c94599867902d11606406888d07fe27ec0b6861d0b0244522a4c16d031e17ac44689fb0c3a44544068eef0a921de42ebcb33166a17463178b3a898727344d186e90026130c677454987fe203442b882b2349063e44689a302da187488a880d0976196c32c819109ca14440c78ae4854f11ac3c1850c831f22344d1861d0cb214ec4c785cb02120ffc4fd880d031e0a9c2a4858198da0ef48d245499b4e0ffc4fd8b3b234620ac823846b23e90a9e1ff89fb077646920c7c80d1346223432d81831432196429d818f239227ec2a4826f0e2622d41538b3a8a93369c2948c6d00d211ac2864529817e056228dc9fd1ade00d228ac78d21063ac46258bc90cfe04c46bf44c383120b1a1bbc24b049a0aba068c703118e0ddc125824d0fb2034445443e586e60f8e1b885c50d990a860c883471f46206a0b6c80d097641fc150816d222a159c30188290bce04242ef861b120621441f1846b0a1a3ea433385291dea168432743e39676180c414885110d2381c1cd90f9208e2c948d18b2307a23a6a150d07f101a0a8459543358d3a161a150c809102e12ec2b388290c06177c2f3911518da048c3bc814702b63e9c3498463213905b64068b2a80872034686851b143e05b402182a10bad010e3a7880b1012343428d87910e5e26ec4e5804307be3d2c6ad87d10faa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f4372830d1ff6167c4349031005e38b44b8885d0af22804460863f062700b41e88aa524610c3606f843b135219dc2d685b106be0c1c2cf903112e20814186831308c6160c83080b3005a00bc6c681091d211b963728b08916716c45a0440d80be00d478780df081a222e2d88cb2881b1b1c2d6888b106a29bc2cf913f0b622e2c3698bc90b6a143457a804705ea2d2491e840c9117037c4098b350dbe1b862d88b268c7718543bf84650c75046601a8afd16fe0f445d28a4917861c648c68191195a26c44fd89f913fe282449e8d5d0b160dcc32d843f0b8a04e408c46cf9786186c30f8cb11a162ed22c6c58d0dc229a22c6cb190d9e2f5a02fc05f21c5124e4ac88b4881b2a0c017405f80be1034681430782621594102833283c7124c50b41ab9346268450489450b1a06ac2e541df860a0c1c0ef81e31113034c06a804a906f143409844a188f60fda206c4bb00be103444485b510222c94572888b0b5a2cb444381910b62167c5938b2919da36745908d55106e196c32f85eb0bde1284595858b141227ec4f791a30f1a1d049598e0c906f268c4cf8a09080e0a744f78b310f1a4aca1d3c81119da2ca42da8ae5164a06444438837074e355c218865b16422cac4cf82ed0ace385441884071aea35fc4f786771c19222e206805f097622242d6881111162cea218c5b515ca06445948ced0862196c59089a30b62282459390350b164bd4598488b965a16d45728b250b3e2294594920318ae2c82444c5b510221b1c6e588f90b62167c701802f164e2cd457286d3166219dc3f188859642213e5968b29166a33b42a38d131412268c4fd84f513de2cac3c6854b024640a23f1c67706b2167c594802f0b6a16c40238d0f124207fc9598a2f09720b7474389e314561e344f58b2a881b017c40886c70b6216b42cf85b5081a1cc42c847c9970a1bb45d14731a4ba2c0c5968b2915ca2c845ae8c6319da033c6898b31131219dc81889391bb110362d6805f10221034592888716591036017805f10221cc459288110b6216b42cf85b516061b1c5968b2716522b940118ced0db6064481e8b31005a19dc81882ed09da25c41028b2b08c6160c2bc840d0bde11bc32d8d511be11ae635c8b888e6316c436646e596de1bb45be46cd90221642365cb8916221bb45e046b98db62ef2319d0051a4a320a2e8c6db166116465818b270dda2cd202fc03517da017c5ed90e30b6216b42cf85b5172a083c36d86d3163a2fa46e5839501f7372c5d38bc506a62fc464a90e1187a0f348a689d705da04c46ba923717c5017e871803517da1b1c25d8b3900be03ea2aac4bb006a2fb459c805f8b6a2bfc2d885ad0b3e1444701805f16a6149e5d380cf064e19dc5f890e11a262624504893913f60c2442e81db199d017e2d685b50b62167c2888e030a1a04c45d380470cee0d4c513892103fe2ff402f878d0a6a35fc7438fb303a205d44f18a2b17e227ac5db4511808e19dc6e583951a1e289c3f18fd48a1b07e490840fb967219dc3638b1d0b6216b42cf85b5172a40c4376897117d211ac23185830af203ec63092d121c2103410281af0d720e5417b8c4d0fba1f7c0cb8c7c881b4b4433b8cc91e66048401d8edb25ce0c6448a88210e6103ee58e85b1172a16d457f80410b3e2e9c2d68bc508de125c043840d0412048476d8b811d7621a44108bf121c2162c4c48a0911be27ec4da80fa881b076c5d38bc5040a06bc5a982e71bda188c49791ce880b048418980b2854b018c95e8287189900d640b80350e91062628c8511095105b65ca8ba7041e16442068efc81c31a9479686a6808711ac2318069013a04d45394035901a00d402185ab1659010e01a9115101a2c9c596860d054a2b940708eef1676010c42b8859020e20ac434889b166a17745918b250dd234141a389b2808705b44069115006a2cb430680e11dde2ccc25e84bf09822cec1528ae5164e28643a78c6d0ef204d459a85dd0dd221cc0c48541141e20ac2cd804316462ca44fc862d007a0dd649e894513761604397418990e605b41a3881b13ca27746b78407059a356c319823081c320341528ae5006a2cb4593911502da0384636876f0ef20f045998b35164a166c374888b068e2ca440d89dd080e1742070c80d006a2cb488a816d167603843fd87fd104e20ac4208375080a2c9443b8188880b183462d83c108d61a7c2c3859b0d8e40b48c786f700f506264068035165a183488a8da10312118c44243758c5a166c59440e1901a00d45968b3b15ca183488a816d102e12ec5078f4710a22c9459a8a3b068e1ba440d89df13ba24f42038349208e2c8c07091a2869311ac337850c81c3171c07042a5901a00d42d78b2c81c30e6c62d8d4306e500d6406803516521674406816d080a203425d816d222a00d45938375054a21a459480e1166619e441387430f1a0d2459a88990a4e1ebc59d8b3110ba1b5c4d94349901a2c9c4348a1910162024806813b8a8e1ba44fe89ff1ade35743e7917d1a7e39fc3b185f100ae2712070c80d02da00d45938375054a21a45948a19209e194c40b8723097e12f459d80e111322cd41a48d0d0eae1ca44fc89ff127a357469f80130bd617146fe813b164503864068b3b164e21a488a8817114e149c2aa8b310cee0384378869f1606354c4ee8407234618fe415928081c3) (ReplayFast.packedGroup 6 0x6ae3ff8e22823300d4010840d00be02ec636861709622da408d877917ce2cdc36384bb0d4604640a980bf10aa2bf407a8bef138e28ec2d5859b17262e9436986ed17b22c6c92592db20be2d4450b832707ba11bc1fb4119881a02ec02f8c6d0c2e046c36386a3006a00843b78be11e862ed425e84b116d21de45f387830b0e1ff4098856510aa07341cd8c5b16361bb45c985ab0b6604645f7411b900219ec33e86931d5d02ee010840d00be1b1c01a80bb0356046c3fd8cd310a23d1c30a8da7051a0a2476891b4823700d402f840d004202ec0d586c70e2e1a8434f846b0236369c30686428237008401a805f0d8e103405d869f0bfe2fbc4158b6908c611ac38b8b930d4233145f08f43176a21641cd828d18b62dfc08d83d1178616bc2cd8afd174a18b44f08b5105362f643d082d305390a6e9258e5903fe074a0d5c6c717ce06ac34f846b0bfe03d44e38a3b0c1a42320d5c6c70ff619dc428885317b2369c369828d1da22e4a05dc021081a017c363803501760d2433b8bd903562f9c36986d51726087458d41ab806a008420683490cf22f840d58b6900be02ec3068bc30c062ed441f829b166d0d2601a802103562da402f80bb0c1a2f0c3018bb5107e369c59b840d0d8e12ec38b86a1172646840e88be116361bb45f3829b98ce2dfc5f7839d023506ae363840d00be02ec6d381cf026200d4010883f109a21a4440860d0d8e369c0e78603176a17ac0d5857f0d4d06ae33b8bd90cf6200c0988bc303a20a0458d83970db61b540528b9317ce16742d98c67174a463457e8b7f035634b205dc869006a008459b840d00be1b1c25d829b1056215c1cd90470772044423582a716fe2ed434f86a70a76200433d867d0386161c05a80bb0cde2bf45e1833903220bfc4968d5d0cbe170c330429b881a017c36384bb053619e441391a11d810a6e01a802116d221a459b840d00be12ec5f083e310ae195c400867717b20a6c5da85e722be2fbc0848fa70f4211ac7488c5b16fd0a6e01a8021081a195c33b8bd90cf619f404e880100be2f841f1885716d221a452486c70976130425f86cb0b0e1a9c05d80a319720b0c1468afd054e0d2444c841b03a614ec5e18bef115639845a8829b030e1af2365c0350042103432b867717b2017c5f083e310ae0e6c234846b1726316c3698b7f17ce225c5f7811b1785195e02f803500422f841f1885707362da44348b3714921034363869f08d630fc62d814916fe42ac5da86571786166c44b8bef174a2f9c04083d10c5a18bc74889f90b8a1f4232bc03500422dfc08d8bee808709241268042823700d40108b6914920f44485861f02350f8e01a802116d221a459b8a4900be20a442080f5176a2fbc44c810716fe2f0c65883d1073a242c08dc9f9127a25141f182b6804316c402f86c70b5a00bc010802d081a046c8f785b51b1a1b2c06f89490ede26a46828a01118247044ff8d5d13f224f44fd8a091266167c05e8e2d008e23cc32b8353089619dc687925324d52526010802d1292017c36385ad081a046c8f78d8d005e1b2c2da859f01be259c4138829135238b442e89fb13f227fc5008933141224f46ae88c12382208447986571242112a4b3c021005a017c2d6840d023647bc6c6802f0d9616d42cf80df09760e047168f2113f627e44ff8a011266282449e8d5d1182470447985b50cae112c33b8e870e41195e369829d174500864a4805f0d8e16b4206811b23de363401786cb0b6a011c2cf80df097620ac1c08e2d0f9626a432b885d18ee0d4c17689fb13fe49ac83b892b141234846ae90c903ee112c09892590cf600e44748857208e11ac2c380b50ec20ce45798aed004240d4578403985da20ac6368785109600e403e8fa48caf017c25d840d10560e0432b48818d3e201c2318e1c8f9719e43b7869f147e118c0988aac8703159c30180bd1206179c46e83811ddd195e02f86c70b5a103408d91ef1b1a00bc2da859f1c5a1f2c4fd8657126625e232bc6c700be103408d802f0b5a47bc6c6859f1c5a1f2c50088c113fe35744fd85b5065a1b2c32b863c8f9720ac8f7859f01be22043488677106e1dbc940869e8caf10342da88ed003e282402f80df0d8e16b42cf91ef12ce38b4415802f0cae1f2c33c876f00421a7c78a89b18af24a0231ecb210c7a2ca232bc05f0b5a167c716840d23de363401780df0cae259a4bccaf317362d1c06792c892cf46dc5b1465780be10348f780df0d2227f46b785ad0b6a48044d488ed003e282401a87950f9612fc25e8aed00422b9c7858d290c4a0f5c16386569293017c2d6840d023647bc6c6802f0d9616d42cf80df1e8633149018e2d0d2227ec4fc89ff140224cc49e8d5d118223cc497c82b02cd23ce7168d8d005e00b466e8b6122923afc85b88cf238242c454085c51f3523a66d3857f23e1233e59a917916c5231676f865e8d9747bc2cf86c70b5a037c5ba8b7d16e216ec5b786d316f21b2c01748bd819e3e8468946cb96fa16d4575913d13b60cb459f80cf1a262624504893913f60c2442e81db1e45046e02f86c70b5a037c20688bd07fe04cc47188950b6a417406e85b10b3e26a419092050d9619dc81881db12e215fc258802d005e38b408d887900d627ec499805d1ce61bb458248bd80be1b1c2d680df081a16d42d892050d96164433b843b1352)) (q (ReplayFast.packedGroup 6 0x19dc2d680df00421a7c90e86a30e9e31b43c1876f1b4e26a42cf805f015e16c44038587017632e405f8a171e562154237923910d200bc716885d13f627f44998a091ade25e42c5890f19e22e12057c677026215a40d78a4280bf017c050c5b1060d017e47185b50cee037c2d8909d24ce011c50b8e7b035612441a981ff1f65001601a87491e1e2cdc33b80a116fe001434f921d0d4631b43c1876f0ef2369c0e1805f015e161c6bf80b5197202fc5b4885515fa0e74434833917de0f4454740af80be00d47878677000a1a8c050880502620c1c0e682050b660d9c4c6405f806a3c3c3a48677000a1a7c3bc8be70e9e1a8c0508b7f00422d4402f81310ad2159c2b281cd035e2ed45d28b1b0d7e39643c685b30b562bf45e19139201634446b7898480bf1d2401a8f0f0cee001490e8da70d3e1de463680a10976201c2c380bb017e078c57e805f1749001601a8f0f0cee1d242348463000a010e183909c800b00d4787874908d202845bf8b3716a22fe400281310ace15941998bb5174a076c0d78f0117ce3f7c5f74005806a2d442bf8f0f08d22e4c23180a116fe19dc59b87490042201c9408b69079e00140dc81b30d7e48b43608e591e021a843c68dc50b422f9c3a78bc322722bf467889531e19001601a8b5101422dfc787928116d20f3c59b839d0cee201c5fc846b0e9230fc0318463149212ec05785e7176a03c476086a117c203143a784bd00860dc449f8941126626fc6ca80050e5d03c601a8b5101422dfc5b483cf166e0e745fc8f0f08d619dc3a48c3f00c6118c2348a490976070c34e885104ca21a45f080c5097a010c1b8893f127a24ac499894f05fe47cc6ca841101e2076c57e85a11cb1028601a8f0f0cee1d2425d8c67141e2f9c5e180a10aca167414b8b930a8e078c84e8e1d16a22da405d846b18b615fc082c03518ce2f9c0108eef10ae21545f0874f10d2273c5f740bb8d3e48743518c6d1b4e06cc75740a1806a3c3c33b8749014202ec2318105213902ee05d803501421d247878c670cee1a7c90e86a31f5231b43b78da7176a0f045f08587098212fc42a8131060e21a40d481af0b6638847c4878d052a2a5a05dc03501421d247878a0f231a2e946338be70cee292425d80bb0d3e48743a78c6d0f061dbc6d387bf026a0f045f0896510aa2da44f18869176a2fbc26084bf010218bc6f1837513f102ee33b84630afa4272050cf0f0cee2cdc3a48b5101760284234846b08c615f42c28e59187e43ec82f40a1941e4634633869f243a31b46d380bf0782028442a40bb96a21d247878a0f231a319c33b8b37017604c4082869f243a1a8c6368da7039a06bc1e0903110aa16cc050c869014104165d28a0f1786319c5f3846908d615ec5c9883718b63bbc42b8b1b17c21d3c9788bee81772d447878677166e1d244038105017606e40d98c931cb104162318f2b0d3e161c4248166817719dc4038e1d015e2da4082858708d6316c08280bb10ae31b40ce8158820b283c5e18c6717ce19dc2f586150c2e31b47708c97172621a45f7854707ba150a05dca0f231a2e9457e83271a26262449c8fc717dd02865e18be7174a2fbc57e80cf1a2635845048b6913f637f456c8f0880bf00d45a88bef09762dfc2368add126627ec51d8c5108aa186c2ef8bb4804300d4363805f081a008405d8c6d0ede1de430b8be70236046441e80a105a62f641a484690d3a2e4c3768b1b03f2143494286bf0aca0a5c3e0925320de08e40828046869300d4010840d00be02ec3bc8be718da185c08d80a105a62f6408c883d10961b1c35181cd036606bc0d8834920860e5c08e922d248d0d2601a840d00be02ec3b78779004231b430b811b0d8e1a8c5f7808117ce02840e68b1b0dda2e4c2ce8ba50352046441e886917c21e143a784bb16d2278c5da84c1097e39b44fc89bb0e5e092c54d42d38da61b545c98f61163506ae09892b31f3e4272050c03500be008420680bb18da1dbc0628131023220f4434877917ce2f8430b8b37149212ec5f7808101422dfc0d58b69073a0f447489301021227e42f3893d13762ed41b892fd097a093446641ab806a0084206805f01761de45f38119114e16ac5c986ed16361b4c5ec8b3716fe1b1c2d78afd0672011c3b78bef010220f44348c6d0c2e046c6bf8b5108da0d8c64781db212a4292050c035081a017c05d876f0ef202040988119107a212c434802117ce2f8463686170e9e2cdc25d889b17861b3c68689fb13f227fc49989bb1aba1cbc12180a116d206ac2ed838f072e2d441e6841f0e3e38742948a1715fa123c85a41ab8262051c812807c814300d4010840d00be02ec3b78be10e9e1cbc63680c5023221a43bc8be725fa028427484e50cb103165f086170872130466d8bb48143103402f80bb18da04d401a802114921eec3b78be1049a092c1b48131023220f430b87850976010c00389e30b0e2ed405a80bf0462233405080c515f9046620680bb00be31b430b811b006a00843bc8be70ede2f843c287830e9e29243638f4309622ed45b484c1097a0464234869d17261b4c3768bd9163606ac0218bef01021cbc4df89fd26022dfc62d885501ea4b6c4e38b510b360f749768ba4835712c45b48f43176a2cdc0d481f90356215462d829b96fe2f9c5f08a4917de28ec0408d051d2227e446689bb25f9) (q (ReplayFast.packedGroup 6 0x1bdc58d8b3703be27ec2468bee83bf2d447a08ba5126611b40ef41bd806a017c78787491b4e06f4098857b1fc906f602f80351e1e001437a86f117ce17ac3a4860d0dee06f44348b931786151c6d3826f030e2c6c5f7815d806a2f0c5f08be71492008425d80810d9e32a442e89f913fa25146b785cb1c9e057409b8230837b1d24787861718da369c429828d0afe03820c3c03500be001478786f70cee1d2425d876f01121d2c8b981868327316c8238b7f16d20f446d68e5e830f15fc2bc8857037a201a02fc0050de61bfc38086f921c6061c40e85ad0b3e16d491a913f0476422402f861d032633945258022847711f405e4193800a1bcc7e586f905161bfc53285ad246a151c35481870326223c2cf913f0b6a1c0433585c1005e031440982cf004212ec5838515005a453c72f8e651215064e9638e8880bf19ac7e5828b21c626a48dd805f0e9e064c3a8885315ea2ddc1cd888f1d5a254c73b405f8cd6008402f881317162bd45bb91210a8e064444788bf0b86231202fcb2f164e2b9402f8b24830f08ec00286f321c616b491a813321123f2c37c828b1046167c0c3913f0d6a0c5c18d83cd018600bc43c8a148477001437986f921c6417444a82251b7216d42d68803100a208c0c3909d1fd22a642c3885508be316a112c8530da221420dcd02d014d061e91a90e320ba26a47e5828b0b3e44fc87181330b6a08ec50489fb2112187410b802e80bf1a342e181b8800b017c0028187043716b45464187800a167c02f90e30cee061c8bd8567100e194c00284bb043616c401782250b6a07fc169855510222b944428b26844b16c433b897108c6078c112901e85a7438c2d886530b6a372c0ff8511005e09de40880ae8437017c87186770d8248b40c38653000a12ec0e3855510222cac2b388430b6240dc894921c838f19dc174418780be438c33b8005030e071c17481c7000a017c0c390e30cee16c44b8846303c6089480f821b041108ae3dc874c844b0c1c252421b8af242fa0f1c0870106498a0e3c59f000906362d88653102217bc0e38b2519da2ca4443858b08de31843c6802f10ba27fc6ae865b032216d45724187830e2824329805f21c6001425d85b503c616c46e5859f0a22325440885ef031a2b920f1d0e30b6a194c25d85551c0620442f78ae50b3e0636594900b08622c843f18b24830f194c02f90e30cee00144d189f103c616c40c3859f031a16d441b888125021d3c351822b1ff621a410d8dcb0a220e9c2f7883a8437438c2aa9119102217bc5938f9b1651063602f90e30cee26c44b8418780be438c00281e30b6227ec4d189510ca600b413b81871022063488c81c705a62c920e3c5b50b3e1cc20c6c5b110222c9c2f788831f363e4a0c3c05f21c619dc00281e312a209dc4b88453051e27ec4e68b3905ee44640c385b515fd061e02f8653000a16c45ca91c7149a076c33b802109760cf40208ea312e6237c47b8223044a070c17e81c7058a1a8465b874f030e06341188be30ee6282c3a6878d04d2086a17bd0e3005a170432982fb0b6a3b6c2cf91cf05ed0bee5c082d3921600ba13bd0e30b6219dc25d81ff0aaa16d4329881115722b945938b211b96167c427802e83c7017c00282d304ee078c147c4a31639078e01689fb21c619dc6b981e30f1a27c44e689bd0ca6008414785551c06446440885ef14322ccc74083a3107612f497e872f232e0ea412588c8851f194c6e58c95202200ba13bc05f21c6001433b8d730f1a27ec2e0865306d2167c14782770b62372c41b8c95005e35fc4fb4277a1c616d44fd86771ae6078c3c689f1139a268c32980210aaa380c88c88110bde28645728ced16663a0441d82c1097a465c13b84310761078e3c6865314da078a174c5b120610b4e109805f21c60014147c67709e5078e017861f014300bc134885c80bf0014010883501be16b402f80a1246a078c2cf913f04ca20942d8804705a61d3c08c813320ba1e4c532823b130a35bc1458cd519e10a2e59a881314dd08ee84492a70176402c90941198b5a48d42cf913f04ca20942d8804705a60c8495380df06be1434147828b10aa0a4411d81db023211f4299423b85d208ea145d2a70c06369c08c828b1a610b4e19092a710a2214c30a86031b4e316c08c828d051234c41af4265a27e48d49538895005e02bc4098a8315e9078e2da800483730b3c45f41ab810e201c80f922c833b2bbc5b88cfd17090286002859f014103165978b35164a2b945818b271656187c34640a1800a017c2da80a124da03742d6923511c6037c0628b2f166a2c946768ae516061a3437040dd85ea16c402340c58b5a48d441a881314de238c5bb888f0b6a2bd406f8b130b622e2c32a891912aa148417d91708143001405085650ace017c00285ad0b6216d419981db018a0374190913f254e48d408cc11910262cac5488ae482332bd48ea80ba81e321e46d840c58aca00142d8833303b620dc2da856700be16b441a8a891b02204c5378c5516922ddc693802e81772eb494c8b48815f18f4592405f80be15e400285b500be15fc02f846b0cee001461f80af112a32ea057c0050b3e12ec33b805f08d2118c02180052502201c1c085ad1cb2076c0dc80bb0ede363406f80ae817711ac61f80630702037c428826510d202be0178e2d23ed017e25d80050702) (ReplayFast.packedGroup 6 0x38b40178005004200d44d490d9239627ec4fe89ff141234846b78d5d207609c43ca844b033a480426084bf097a26447fe82cd18ca2bb4005849885a7225416942998b6216b401780df0e1a20740b38cc5005a442486c829905a7426c1124299a2760c444fd8a01141234844608a751e4a40ea138d183173507a633c91730e963b043e588fe8327167c018418f90a6365c42a410d897a13040108113119a043c11887a503d100c601a8f0f0e9200c4434805f18da1e0c3bc86171476040e62d885480bf21a442882250c1a1c62018c03517de3c3c3a4805f176a00145ec80210976040c0188b93021a063c6918ba50aca064c1388c3313fa21742cd86ce84e3159401a8b1b1e1e00145ec8021097634ac35586ad16a211bc0ed8a170b42499c09080e314a60c7c20b8366832700d40028bd900622e4c5f7802100be2ed425d8f0f02062c6c086818f1a462e942b28b370e92215c2f5860d17860bdc30f8c6710ba2dfc7a089fb030e34845a886ab0d5a11bc0ed9267142e16840718121212d043601a8f0f0e92017c5da800517b200843a7876f05a501c62cd8ba4806300d40818b1b17de3c3c3a4805f176a00145ec8a49004212ec234808917c2130425f84bd0f42064c08688570b3a31b43bc8ba5026a2f9c316906d006222ec03881e1153504363d084bd097e130401a8a49004212ec2f58da70c1a09bc7f28bc30c3e1ac445d89fb13f2078469089450d56172c2378a17013a1b9c454810d0e05064e081803517de2cdc787874900be2ed400280210532064c48087070cfa3a5c7684193806a00143a48f0f166e2fbc5ec84bb020611a40448be10f422c6c5f381930c2a0a9c2a78553096e157a081c03517de2cdc787874900be2ed40028bd91492008425d82710532063c0818f910e1e167410e83cb098616ac3678ed1174a2f842d98bc310ba32e426084bf097a378c57e89fb13fa27fc153863b019a34846b78d5d0a762f9c8be8498853329243a78c6d0ede1de409a83bd07822f848a38be716d22dfc25f84bd1d22044c16385c71bbd040e01a8b9317de3c3c02f8bb5000a2f6401084bb031e348c5d2859b097600d40028bd91e1e2fbc0c7827107361d2402f8bb514922f0c30f885d13f224f44a281030bd618544268c5b208e33145bf8b6917c20f443954103897600d40028bd91e1e2fbc0c7802100be2ed45e1861f10ba27ec69086ad13fa35bc5c9827104261d24524885102061c245f388a705ee151c62c83ff09d217c48be82991191040e0108035000a2f6402f8bb50c3e21744fd8d210d5a076c5c98d23174a1594787874905d22dfc62d8425085211ac11f85870206011a0c7c78d0f42063c5f042e9806a017c5da861f17262cdc7878749000a2f6401084bb1a4621745d289ff1aba0ba4153853b0b42197c0c88afc85d3411c5b48d450b422bf2138c0351e1e1d2402f8bb5000a2f641388b9305d217ac30b860d18da0bdc38488e885ef00d45f78bc30c3e29fc5f342e9806a09c45c98bef1e1e1d2402f8bb5000a2f6401088571dde1d3c169c77917c2451c5f38d23174a0a6c2cd8bc2853748a43584271842600d45f78f0f0e92017c5da800517b2292401084bb1f2216ac367821d10ae3bbc42a874f18da1de45f091472396229c09a8be7097a22ec6ef89f907fe0a644dd88c904e21cba10ec70f0c2e31b410e41df8742043c7788410837b04c42c341a98f2e2cf20c3c1e70c65057603392de80bf017c3a4410582463aca02fc0351e1e12ec2b386030bbe186c2f3803517de001402d8bd900423d0c43481050b0e199c234846b17862e4c02f8b6902ba1d3c3b78779239602049148be682bb3d0c4348b370212180c5f78a9f21f205245bf8c3f1d2219e43d08be080bf180c2b38f6f00bd04162b386030bce457c0a3805f822231b47034005806a12ec002805f0e92340c78786770dee1bc40828bb50ace180c4c589030bce177c0448fa7210235fc0ad4105837a061c01a805f000a3c3c3788be70dee2c6c59b8749004212ec5f78081020a283c1748b7f059e166c5d28b07167a14ec3a782a70326215a082c035000a017c78786f1030e2fbc0408105026206f45f084bd097e2f9c37b8b1b0dea2e4c3a48a49004212ec5e186cf0a8e21e468689f913fa24f46b78e3f22fa1d3c0ae88571bfa17c42e2839b16d2231c15b4105806a017c78782d310c62da414b81b3000a1bc45f386f51726077c5e18547003219dc3a4909d16a206a40de818717c212f426086f716362cdc0108bef053621e40408db1020a064c3a7846b01c1077e00c803500be3c3c33b874905a6427400286f1141e0ba42cd81de85d3283c51d42d3837a001401a805f1e1e1bc43a482d310d2214442a8c6d078228ea169c05f006a15945d281a9030e2f8425f84c1000a3c3c3788be70dee2c6c37a8b930e9200841698a0f1786151c1748b5117de2f9c0408b07007a0b1444442e9806a017c0028f0f0de22f9c37a8b930e920b4c5078bc30a8e15945d28805035217040c38be1097e130437b8b1b00421ad45f78081160e00f416280c3152e0d3418d42d380be00d42b28ba5035200d402f80051e1e1bc45f386f716362dfc16781bd030e2f8425e84c1166e1d2401084bb17de0a6c0408b0716d22cf429d874f054e41220efc03500be2e940c38be1097e13040028f0f0de2)))) (q (q (ReplayFast.packedGroup 6 0x45ec562883880db01b41fd859f004203ec5d38bdb1cc605c62d690e081f701b41fd859f004220445948b311fe6086a036c0250b3e001425d80fb102240ac2d6882d220601b48bd40fb8f1a438c3cf911d0ece0b9c07d827a80db1e3487188111d9e40ac2d6876705ce3b6c3a38a8d07ee295a012c5b5004a167c03685ad1735052e2d68b8880db052c012859f00da05c42d68af282e30014415802d07ba037c41389a9105216b45968e2d225d052e012809d8b5a2d1a012c025013a2d049068a1d0c46001406f8827105220ac5a78b4d13522d140168879180212f42608ad9007a27e44ff893d128a26ec6ae8e3525fa1524694409d804a188c329859f000a02745768d13141227ec03680df104e48ea04ec0250b3e01b431180050042037c4138829105626a401683dd10ce27ec4fc89fd13fe28244dd8d6f1aba344c7c3862522fe28448538af1097a151c43c92fd1e16235432f40258ca6167c0028aef16862e14036913f01be209c414882b0d162e8c5d08e2d0a8e21e46868b6113f647bc586804106620084499896d1a42032c75184a9031210f4273802512ba258c1e387d908b242b4262406d8b3e00143fd90e300da1bcc2da920f013a21a47fd85ad06422a341348d8d10de372c5d390e1117a40c204ec5b5241e438c036859f013a2ce42d68526813b16d490790e300da1bcc1fd859f000a1fec25d88110b5a2a3442783811b961cc2036c06d0b6a438c2d68a8d0b3e0014010809d02360a3c416859322f60e546c683f680db0fec2cf80052232052c2da920f00da00b41ee8171167221b47d8417190220c9c5ed84a1174d01b687185b5223220c4417806d21b6204443688f90d2a3ec20a5c59f051e16d404ec3751022297c5ed4031804200c45128aeb16de2dec5b98b750082187c25e85471a1a27ec4fc896d128a26ec6fa8e3525fa015c4b04031804200d498082cf13fa28046b788c11a221f5c792881511a200c47388bbe806313ac98089f9137624f41e882cf25fa1ca41b883a100ae3e2c51a88fb1461002e06f8005227600bc415802d1052209c41a8035148a429c0378b1916fa2f7c5e088fb097a06441a183d11a8a0b240ef80571029001600590e30326002c9068225001600c400284bb013a19f493382ef0aca052c8618a3f22c21d0c8b9874b234206dc17386a508d615f42bd806902da0d3c1e282fb063e03b40b880e882db0bbc1ae414b806216b404e92670aca0a6400580050042046e546802f074620445ed8b95174e44748708e62813b00c411283a707f212ec00282990262167c1d4800b06a60a3c1a780210b5a208c4108a8d005e363404e840d08a60e8c4088aff17b644740b6409d800a002c01885ad0532436c017867b013a200c0988021006a245408d905f0c0a052c0598e2d06be030c408918f07610d7e005917b006216b45468299044a00140108a4d15fe2f6c5f18ba706be0f8c25f84c1019a1b9a206c6a703a6019c14391b521b50fe61a98131094a118c4118e7a875319e486184a50e86285c29a849c874f001401882990b3e002c01083a90e1a0e9c33c90c31d0e1a7a1d3c5ad151a436c1d380fb8b5a2f6c5ca820f01f50fde40885ef08622c921f1cbdb172a2e9c8e78f788753001401882990b3e04c400584bb0b5a0ea433d8a1708c6201c6bf849d1cf6021c29a87051bfe436a1d4c0050062167c0908a53018604c4252867907510ec65c2901b007a36221d4c0310b5a0a64005800500420a3c546835f074f20441d1cb2719da463a1afc299044a002c0028021149a2bfc5ed8b95174e083c59c80410b1e3dec4c2898912de237c2538eeb087a03e20c9c0310b62002c1af911921c608940188005004212ec1d3881116622b945938193165211ec6d7898518660e8c87e43a78062167c0058b95000a2f6c1128aff21c60d7c018802109762e9c1078daf130a30cc84583a391de19e48618d7686bf0d7c00580310746372c14743a3860208940058031032616b45468395070320445928ae51b3a2ca21afc225001600c4002835f102216c42cf8375947a2cc21afcaff17b616c45ca89470b3e2e9a1a4c59f170908962da803080ab2c9459e8b28801700c400580df106a0a2c01885ad0016015491a802f001600c4112905d254a0f3439180df000a008443c823b19ca0f6c1ec83d7254e0bb46fb8da70e82422430f83491792420c42e89fb1a421ab40ed8821062d0d2643c802110262cc4767885d13f627f46908d6f0d563a7c28c843f0926131211dc02d229e0f449634055806216b40058005214600c41af82250e46002c91a83490476339466f9089005a0e6c02a802f10f2217a02ac02113f627e4690893d0d5a1aac1b883730a3210fc14f81ad022a044c45a8959115a0154262435f8f2e00ba1a4c00b246a00c4434802f0b3e44fc61e85b114c90bee83d83f885ef2f245ce8c551cc62e2a166c9451c69089601885ad0b3e089414cc5b10061089601880bd1c5a00bc06f89a9001620d40108299112a08943a7828b237648d4532887925950a6601880bd1c5a00bc06f800b000a008489d91cb13f6348487788132191002e01880df09760e040c985ad0532063c44a82cd00150ba61598236859b063c3b7881d03d10a660c984bb00620e042d68e2d01be0014010829905a6002c3b781e8801744ec01885b10b6a) (q (ReplayFast.packedGroup 6 0x378a010d2eb0b8203bc6818bed0ede331402f8ee100422014098856504b23bbc0388d49040a0c1c0b68da30dee0d9a038c13104b23bbc3b78ee11726412c8dc91d90772070c0e686f113f62dfc58d8be7115e1482010c5c125d6340c5f6876f00be19dc0028021012e2f0c05085eb0c2e369c2e49227048e251491189a100e102863b78dfd1dde2ad482340978ede19dc3068eef052e0dfc8238f971c3900869758d0317da1dbc02f8021006b1dbc33b800524ce4274231869f0d4a1bdc0e98a5700c60a343a2801b0f1a17ac920402196d2170497580ef1a062fb459b876f00be19dc0028b511a920c9c1ee8c8d052e27ec4fc9207126624f44a2805d0b92076c2f58e111dde0e6c1b882430e96308c7df80650372161a005c6f1178d001601a80050016008498540718de21bd45f38d29172500860af85af001600d404b8ba500e21f1c39180050ffe1fec0108afd014220a44158bb516d22fbc316879101922c6c0ee8b9326062f647878b370dee06345a892b301322ff429a850e831b0c9c0c641dd8b56057a064c00b006a057c06480d18b562e4a064c21300e2002c01a800501422fbc3c88097174a20a45da862d097a12fc4158b6902be18343e38a491e1e034451d8193021a31b409a80c91322260450489bb13f64bf44638866819300d40058f0f0142057c30680710f8e00140688a3b0426064c0868c6d026a1d3c57e8b37067a01045f78791012e2e944148bb50c5a12f426084bf10562da4524802101920ddc39789bd137e248c45789fd044e219c16588c683271ff43fd814180ca11ac03d813da05a161a068c03500162bf459b833d008201c400280a117de1e4404b8ba510522ed431684bd098212fc4158b6914920084317803d13f627e406688ed115e24f44a289bb25fa064c2e580d1028204f20c9c4bd0982043c46681dd046106361ee912d1f8d062671a88fd0581057e005874900e2002c0028035178632bc04b918d174a2924414882b176a2da45f784bf098212f43c8862f13f224f44a289bb075e38d497e88c70b02285204bc0710016001401080350b3a2e4c2cd8bc3195e02844148cb102be2fbc6868725012d057e5f787910f8e2f0c4e38cb12595043662d88b0812f27e439483ae80e3025c2ce803500163c3c00280a1105200d403784bd097e002c5f7882b16d22f9c0388b7f1132025c52480210ef200dc5ec8b370f42057c62d840b10b22f0c65885eb1b4e09bc17091b50e122c6c0b88b51021a219c1e688c7085e0e9471a810f069a10cc4c98afd03062ba2086c035001629244fd89f91a42251408685ca82e3444c6c8415f8ef200143fe84bb0c2a0a9c235855702bd02860058748812f002c3a48035001601c45bf809701422e4c5d28be7000a0084414806f17de00dc9818bd8806f1de444c8ab50de2316c20580368143002c01a8f0e812f002c01a8f0f006a002c5f380050ff624043a44071806a002c0388b6900164abc0024071806a002c832803500162fbc005800521d2025c01a800b176a02840b8893f127a22bc499896d141227e403888670b5e00d40058be7000a062458d87a117b21e345da84bd0ca61fec0108afd0686166c5d285ab1726010431b8df1119611bc4be92bb0d8a144c5e781db0d1e088a038c62d00e1062600580050ff600d43c687a117b21bf401386bf16a2076c8108b3682e300d40058a4906e60dc4087811301f7092c12482308143002c01a80fa812f00d40058bc3012e2ed430f890b13f224f44a280a101f70e7459b40a1806a002c52483e4812f002c8748004801716c4005802e80db1c14398403188a641ca012c61b0bc238b2005c0250b3e00143ff80210b6a01b406f8827105220ac4d4800b006216b471691090142025c5c28b89171e2e1c5c88b8d069e21e445d8a1300790286018800b00da037c0028827135220ac41485b5004a167c0108e2d2212204c04b82f721b202845cd8e631779028644a834f01be001441389a90ff6008410b88790a8e27f44ff8d6f1aba33c43eb865f0e9e0afc0c1843718b60efc2358c250d4a06bc0b64097902600b44d48d8d234e27ec5008d21118209c481d90ef0e1a0c4a018c00b000a01b4415802d01be209c4d488290b6a00942cf80210b5a238c71691091b1a469c4fd89ff140234846ae88c104e240ec8e090d91efa2a9474885c515e1002e002806d105600b441485b5004a16b4018800b15da2e245c38b2714ca351437988e316dd00c61a987011241002e002802500da20a441585ad005a16d40058ae30cd62c0c5888b0f0de635144718b0880170014012806d104e20a441585ad005a037c4d488350b6a167c04b868b0de6238c0058d8d0061025e71689a9004200d491a828b227e46ec844821710f2151c97884bf007a27fc583875104f231946ae82c512362bd2036c5b5004a167c00287ff0ff6008490783fb21c601b43799261051e40c40ed897108a6025c3c68c6108de02844088b291dfa25a44ce858b0c46086a050c021174e3bf44b4899d02e2162a04bc453000a1ffc3fd90e30de64984147920f004203ec59c85ad21c2062476d91c7012e02820c4c33d00823dc46c6885d13f623b44578cb705fa088a07dc453000a1ffc3fd90e30de64984147920f0042204459485ad151a27bc4fd8a0112da28244608ea30a8e446476d818d164a) (ReplayFast.packedGroup 6 0xd42018cbe90dda2f8c56c92f113f600c43ac4279869e16b468c90370df5097e5a9817b04622f6c2d685b515fe09a42cf8527167105ee1188bdb0cee16b412385b515fe167c5d385b121c22fc476d8dcb04422d4c59c90310642033c0ed8ded061211bc4998c6125a227ec3c6817b22a2219a118c5ad0b6a167c2d882571db6372c11842579fd62fa2123c59f0b621c14379918117d108fe26c8746847b0ac495b423194ce2d4a113c67b088a1a7a112d0d10cee1bcc8cd4223829202a20f7c811012107a641a83811519077e1e881dd800a37ba060c123018106e68b490550363188c01740eb81d633c4585418f8a8e33c48ca84aa831b2e249498bbc8277209c2b38603003604947b78eed0c71016e0c78e4110d241740c68a37135a20d4391805b036206e459a880b027506e639189ad20ba390451b818d031e016c40681b190d220d45248bc317ce2e4c59b8bd9176a187c2a3879714fe21742f885ed13fa35bc678917d0fa6270c409876280b741744d6805b02be44d20c7d05d21cd04ee4068a19165a2c9c5958ecf0c3e04ec42e418da0ba26b436386e302bf28dc82e88270cf21dbc760869f08d6118c62d8e8318463bbc1408da682b73b3c736412f8c2a369c301882b208e3a1412b40f7847a0a1c11f40f3869e01441f383610bb50376176882b0cfe19a492c8777040a098c80940d18e020d4c448892124da037202fc05f211101be7278d4d07bd017e02f806f16e622548bd406f80de00ba005c6770e0a16c418384a51d42295c005883301a203862cf807081a33a8452b81d3051a0a1c06883f31541034633b870525a203dc6d540c994ae33e2037cb2b22de167c06f80c9175e19dc379806f0f1a26a47f7876f104e03ca037c0c9175e2e6403785b50de619dc02f88931756037c1ff8af118ae17d45a2406f80be224c7168bab102e01bc4348b0f10ba27f46b78ead1b0d032640b806f0f2e2e6402f88931c5a2eac06489fb042d03266c480a19a4235b202fc5b515e20284017805f16e6167c5cc8c570b5a2eaa050c5b5168a480c2fe8bb700be2dcc0508baf0de63fec1868b2a814300bc2cf8b99168a480c58788170bfa2edc03785b1170e1bb402f8b7310f611ec3cb80a1005a4c3495590f5175632245d840a18bfa24bc5db405f8b6202845d98705104a0d6c57883ff1ca2017c5d78e05161e2e1c4a380c8814316b440b802f0f8e2eac0508bb700be16c42cf915a81432eac59580d10141017e0178e05102e1bcc2048b2b0b5a2eac8bd806f0eba21e402f40d180de21e45da8827176247bc58785b50b622e1c2a380d1175e1bcc471805e81a316c45c38af1008238ac064c59f173102865da82d3031d017e5878b45064a2ed40178bb50ca6017c0168b4501be26a460489fb126639742da859f1501017e5da80df00de2eac70d9239165600bc3a7850b10f2301c1e683e7168a41745d88a1f13f627f44998d6f00be2e1c7f68e3f18d62c3a02fcbb50b7a2bc44e885a7173100d62a39265053900862288e1c803b21c447281ee802b00546bd8020802b017c66288690ede3b844138021112a0054406801d16762cac596861f006a201409883070d6a368c12c8eee802b2fbc5e18bb50c3e005202fc76f1dc2180c50d8021006e43e42b0846b08f100863b78ee1104e19dc02f80210de61c8406f81e9245e10ec2cf8fbf0a1a381c3ba80c080bf1dbc41386770c1a3bbc02f806700c60eec14682831f5604bc2318c2280bf27d441385ad198a1dbc33b80c90dee0284760869f101a11ac231805f0cce37ca064c60d1dde27d42d68cc510d21dbc770867701921b1c0ad80e1025e11ac2cd904700be20342a08b3b16562ca4591862d01a23c820adc6c713ea209c2d68cc510d21dbc34d8a5712761d142cd878d02b6203402fcbb517ce017c5f7415b966e2cec5958b291cda034648990ea81931dbc41386771d822ac452b85671b8e286c2fd8e7481431834777876f1dc2331441386770dee3b0434f846b08c6411c02185af0b36199c6f9914880431d243b78ee1198a209c33b88a70de23c043d7800b0e8606c452b82811a8e04c46d39071004223fa00ec80d102e1d243b78ee1164e2c8433b8037166a1ba400e89fb1916444437b8ec10d3e07442358da7012f316c777401d901a205c3a48a37165a2cd459d876f003a2c8c6fe8a051b4e2cac83a861f0f1a3f4200eca37165a0f74604890d0f1a2cac301801d21f1022640685dd16762ccc404881708d23b8494e808920462cac414815b252902260028ee10e9e16743968b29137e27f473640378cee240401b40718cee4784350405f904e1dbc02f859b174a18b400a8bd925c20342010c67710ae411c1dd83bd08d62ad434f86a50b0e37f437b81d30b5e40b200ac6770b820014975801500422da43a4876f00be00d45a883dd191a27ec4fc892b127a25142e485eb1dde0e6c1b882430e8a1d2c2988fbf0d3e1a942c38b370dee070c05a8a9305fd00860108afd25d61d2433b80050ede017c03885eb1b4e172483a89450f1a396a00ac02115fa4bac2e08131002a1d2412c80718b5e028200ac7490aca1dbc7708015106e2ac200ac13104b23bbc59b876f00be33145b485650cee1bc437b8be716363cfc5bf8a0f0782316c215841b0852192400a846b0d4a02240d884c91b92097c3c681810186))) (q (ReplayFast.packedGroup 6 0x4a7438b830d204601dc0818234827b01141c7410383aa1bd433b81030b6611a40128717253a0c3481180771dea058c94d8fe9045a04f46d48531248a0e3a0eac0250dea19dc38b8469253a0c34811807702c6040c15381d50cee08cc37a82a7197a16cc23480250e2e4a74186902300ee3bd491184670bc220ca153c02508d2058c37a86770e2e4a74186902300ee0ab40818806846b417c11a422d804a1bd42348cc109120bec11686c284670a9c11942ad85e249f2153c0250dea19dc38b8469253a0c34811807702c6040c15381d580ca1e2482f882903aa4a6a153c6f50cee11a494e85b1046908ce37a867708d24a742d88233046b119c3a44233804a1bd433b871708d24a74186902300ee058c2d885ab19821e2409e905f029a215417d88a7046a08cc21642678c9206020ead22f09b904f60a9805900ed009637a86770b621c5c01287790e9102260a78180808b494413340258dea19dc08185b3008a16c4234929d19821c5c17d813d0f061dbc6368da70b0e417c65c814d0366009415392671f120d9c41e925307da10ca012c6f50cee040c2ce85b10e2e04f46368469253a369c2c3876f0f0616cc02282fb0b5633044e38025114e12c47a180891a9100961b2905f0366295c0a68cb91dea369c156883d072e075487389c709b6210c0129051101a352217dc1030b5611a437a86770e2e117494d85250a0904f637a8677020616cc234929d19821c5c28f8e7b03660bec811878902790bee37a867702061c5c35f8735100d040e18682fb1f2211a494e86f51982147c710878d0cee15942b387fd0e2e16c42d585b30aee0bf43c1810306622d445d28afd019e378a198c7fd061a16c42d585770dea19dc38b82fb05fa1e0c081876f0b660222081c869020644e2186c6f50cee0c3438b42fb8dea19dc38b82fb061b1de417ec5b10e910bee40282a70dea19dc7c88469253a330428f89a70aca04c438b85b30b620d9c0ba831f01d2020c3a4876f1f110a9e37a8677131a11a494e86f5198207fc28f41f5862a303a0c7c74b0e8a41ec2988ae082c719f47b0413b905e055c0fa8e1d025a04fc7c08261002102766728603061a38746214035a41a16c42d68b471682037c5a78b5510f200d45a5859f16861934651403585f62d3c01a85ad05fa2d1a01ac5b1013a0bec590881116422d3c01a8b0516821bb42da8ae700822d4c2d688951c822d1c4d4881316921bcc33b859f206225c4229857f08d6063c62d85f2813b16b495382fb0de600d404e8b53087626a45a785b10de62cfc2da8ae7168e064401a8b051682058c2a387e513a6269432a865f0aca193204ecb47006a16d45448b3f169e2c14573916b0de619dc2d88b410082151c44e86310bde1e3402f81630ace0f5201ac09d116616b42cf864d0b6a2b9c5a38b43054e151c01a920b16a648f459f81910cbe26ac460899f080e1c0424f850d254e19dc5aa914504be2b6402f8b4d0eea04ea186c6030276212c6654303a50215cc70e42a78b5a00d44348c6b0605027617d8b4e806b02745a58653006a372c2cf85b1169e19345a18b41061a0a9c5a9430da5c62d5201ac5b10b6a2b9c2cf8b430ca6193459f8191061a2d2c5a0920d01be00d45a742a78b3e2d0c06f8b4f112a39042d882a6861b16b418142fd90f22d5217dc0df24190bde00285c883db07b41e9830485df0014396407580ea2492173c587016a1d820a2c1451b4909ee17681571062159c78187b10e822a54302827b206d0b4e91792be859731cc1cb420b864a2c2205dc0bb173902c6176886110ba0f343c68e0d120e1d9c3e686791aea20bc3a28bff01620984056820a8593227c75540f3829a069a004c82b00120ee407942c59f8e033c56042a7969a2d045648b4a85331e3463c89a884f71dac12d812d0e8e175426a801084af288472e424788ae15c2107c8c30cbd00c687185ad0062167c5d385b1172a2fc45e290e1192a16d41ca82470ace09ec5ed820f04ae0bb46ba8be3223a48dc8e1835313f62c7436d8f5084af167c01885b515fe32548708b8104ae2fc213dc247006216d42cf839515fe32548708b8117e219dc6228257805a45347908a0111824a32123c05f006216d47b8859f072a2bfc5d385b1172a2f1464a824717022fc459c83391a8a2dac17682570cee0c1c12f9261206244cc58e820512e22fa4020858308c622dc00580c3122a01f4059425780be2fc42cf8ba700622e045e285b515fe2ce46a28b6b072a16c464a90e117b6457450489fb23862f8c33c8f69162d05ee33b926119562ff444886b7024100c62cf85b100622f6c2d6824704ae3b6c6e5889f16a62c74412835b14bd00c62d6827b163a05ec5a986770de600c402f859f174e16c45e285b520622d7457f81db152109ee0bd8b530cee00c402f8bf10b3e2e9c6e588f904d22f142da8aff1672402c19380cf131200f449c878d16ae0c2212fc9a3133e28242038df1260a39b20bdc6770de600c402f859f174e2fc41a784091db621a4450817b097232ac0ff82318f1a27ac18e417b80be16d45f485b1172a2c743768bc5238e19dc5f8859f174e2bfc020817b08a63a1c25587ff12d2101c4ce8455122203fa0bdc6770de63662018c59f174e16c45ca8bf10ace16b45e282470b6a011c57f823117b619dc0bd91c704be09e458e80311ac6) (q (ReplayFast.packedGroup 6 0x33dc1aa8ead066e0b3c0f28317171e28a43eb83cd2562235a075d2b901d633dc3a78ead059e215c576839b14b1046e01286f30085005e02882ed001600c4097801906be002441580df0b5a017c0178017009e1a0c86889a91e5215944489235027a010c08d8b7d0b6a429c42e816d032227fc40f8d5d06c2196a08dc0df19660dd408d8e38827b002c018882b002e4344341804f00a2037c37f8f89245a0fc492882230401046e89f802f0086207c4f5831a802f014400b859f02070d4c2da816c802f16b4017805f246a187c00b40a9820647ac0ec80630035005e005803100124a94028800b00620d7c01780df027a046c05480170cd5040e3438102823727f46b789f913760bb4097882b10ae046c3bb868703b2040a054c2ed077a0df4054831e827b47648e5401780a2005c3438c1d23d6040a00bc00b00620d7c004882b01be16b401782ed239648d44fc89fd140226ec6b788c102360e6c1de801707320f347008e17066e39e4853401785da06fc00b856520c1046e176812f1056037c42b8db905950146005803106be002441580df0b5a017c01782ed03b608140dd81b703ee4184794856500a2046c09e91d9031e27e461089451ba6307418a830f0212173c25d874d0f1a2904851413d823600c406f802f1352472c8fe90cf21aa31a44fe85171ade370a08dc03101be16345378bc90daa2c4a045d205260e4352028c00b0b5a0bb401881bb20c2159432481b7035e081409780191056037c258811b0b62412c3de849b10961e0c528856309be14e2005c08b069e3f2c00582c90b5a014406182190236152c86585b1106a017c017859f007a06e45cd8b9f17464b7453f8b8482370bb441790c30cf24964131818e816325142f782f681173f2c00588350116430c33c8b16811720d42d6802f1172002c02f80b10b62229490192050236022c5eb8bd5259a2e32045c02f00be481408d861f0bde20d42da88b9239627fc6ae808b120a2f7a045c59f106a00bc45c805f240a046c30f91cb13f6348467a89fd1ade275481d808b01b9046e41a88b917822dd45df8bbd16221d4c0d4859f173502c62d685b122d2167c005802f00be187c41a85ad1172204459880b104a2298a02ac8351022046c14785d107f5002e2d6883500be00bc1768fcb004a1bcc33b85b5060e49846ba83a1117201542cf81b9206208144b8846300161d3c3be891520be01f48b48405016617bc06181f5027a0e6c41d89f113e628246ae899125a9015641a802f1172017c2a5859f00a90e8617680250de60c1c6ba867724c200bc1a7822100a21e4c2cf90cb018600f45cd8ba3161a2e845c287c925990dd62a583a306e90e5602f8f1d007a2e6c5b88b9d161a2e143468ba280ab446436684a3106a01543a987f680ab204402a41d58f860fc40ea437b87763ebc8034009912a00221afc5ad10d200246c64017802e21a444a80bd0b5a38b406f881706b6472c4fc89bb13fa35bc0de882b05da0acc1af82cb0736280446089a9048606dc1bd831706420d4c1aa91711fee31241d342cb81be26a405e82ed105616b442b874f0596090c3978bdf0b6216da165c2cb07210ace00c856924b2111c142c07f0b0d06f605e85ad1c5a037c40b835b002e21a48e589f9128a19243de82ed105617ac4268615025e4964344844d089e06f415982370a7216c42b141bd9a7a017a00bc0bd05da20ac00481bd1b4e185c09783bb24b2214c3448285072e023c00b41bd817a16b471680df102e0d6c004913b23960e842da89a905da20ac428928f0e9e36e42d883a707460e541e681bc874f037c8c240dda1a6167c5d1404f809e03721d2c0df106a0a2c06f89a9102e0d6c2d692392276167c1ba89fb074634842da80d121de204c88443759352205c1ad913b1cda44fa1b0c81706b6037c2d685eb247244ec2e0882b1942214494789a90e9e36e42cf8e2d06ea00d417685b5074216c41d283cd230a06f489f83a31cd906f6068835306c2275c0de43a59352205c1ad913b10ca0e564fe8d6f135244ec40b839506b50e8e4fe8d6f01d648d21d0c6c7104a0d4c44543758b8226a440b835b22760c044fb89fb13fa24cc6b783750b620e04617839519663e3492789790dbe16a21cac1dd090d0e0689d83d724f240621bac81706b60dd41eb92a486eb17041808c2f246a205c1ad89a9227627dc4fe8d6f13f624cc2d885b50b6e442452d85a9249a1b2414d4361a05a3fa41afc68924b1044630d865306b6187c02f8111017a3ca42b588dc822320ac30d918d022215b442b92b50bc50d760168b6886b700bc5f74351898212f453943438e121a7a149c2df05250cc6343901c861b0bb46bf8c270d061a047dc80e31d720c7a17ec74f0bd6215a13ac67b04e90bee42b8a0304b6369a178c53f126e197a097c617025d0ab633b8d7f0dee0c1a111c2ed14a2088c1cc42a7800a321a02fc05f165505fe15d817f0a6e004211ac8a31bf60432049c2e301250516451814518b618442ab877f0cea109c3fa41459146051411a80030fce37aa11ac5571146357c08687ed0cd90516451814510b2361400141c59136316c614842f033e0712119c3e91cd108b61718f3a83ab0bb415a82b90baa0e44111831e80bf017c4068bb482070bcc62740258dea19dc38b80250ede0bf2012c02502c611a437a86770b62) (ReplayFast.packedGroup 6 0x154401882f0016241c098803904b600ec70e85ad0b6a02ac324838b04c202a42c380eb0e861334269806922da003a075c00b120e04c4054858700120154401882f0072096c01d8e1d0b5a16d4055864920ba0e2c130873b0a16008403481510302004406ec49112bd02a602a8e1d20ba3ffa02ac00b120e16d400481311aea167c2d6805504ca339202ac00b120e015204ec0cf2359022e6d390e280ab00c40988d75125100ee130825b105e055c1179037002214bc7c081b507163fd201cc00b120e20bc01c803b1006476c70e403b905e2a54096813e8073002c483882f007200ec54a80a5073100ee01c800b1c3a16d47f48ef519c100e601d80390a1613f43a34039801620bc01d8f49007100ee0058907026220bc2c385b11ba2350201cc00b120e04c4417806900722ab47e2876d14f2161c2d686188073002c03488030cf237dc00b400b905e00240058387071205dc54a8039026204b4052807d1aea00ec7db808b00aa303430a8457047d022e2c385b11a8101560058387007204c46ba90e28077002c1c38039026235d482e90e2807320bc0058387152a0e2478186870ace31cc0328c2300724174119803b096a1ee48619218807720bc7818565001200e42b3905d005e00c400583ff00be04241e68035189612ec2d68e2d0b9e263c4a2893313f24764436886f220616d40268af3173639f4615403980160e244178f030ace0e1c54a868702ee00247db824680170f344178009006a002c01c8f030d0e098c60e8565007601547078a3f0662443488d84fb09f21e341198d01005e16b406f8e2d185e1f0c433872113f627f44998d6f0116027405481db0d763f3c06e902104160c1206ecb25164e3ab4581409d905e3c0c2b28019188e16c424b408b905e3c0c2b280090b6a25e202ac039183a098c4178f031842015411983b724de438a02ac039183a30844178f030aca002c02f85ad006207bc0178c9523b227e40588a8c8077098c02c83b28073167c4178039152a0e141bc86850076002c02f83cd00aa037c2d68ce5227638b4017886113f22514045809d0bd621243a580c58976172204ec5ad0012339400d8eef0a520992045c1730b6a069202ac03b00a3002401880350b5a16d40f440398b3e00e40988efb0012013e2d68ce50b6a099201dc03b20ba00c4119882f152a1a1426983850e9608ac8618fca8077417401cc1311df6005a005c82f0ace3c0c0058567105e08cc88284d50c0240dc2f4904d04b605fc1cb880314b9002e41785671e060274018815700123edc00585e709ae3bec494400b905e159c781809d006240dc3578efb1f95002617680091062159c0ab802f00162a543a08f051aea180c2fc8601206e09ec09680310a3a096c8658c3921e23dac2ea83970b6a0f34008839b244231c46e78e671859002e00480bd00623f2c00480bd006216b417688310ace201c33b800b0b62167c02a40179f9600c2005c009017a00c4017815710620bb42d88353244a002c1e683e7002e16d42cf8825008e16b40dc8869114a00e48338c7f133e013c2f5903725aa0b7c120880f03a200ec5c5404f801616c41a98009002e167c176883102ae48942da80470072159c4038d0703763e0409282b3025900ee5e48e6b179500e618a80ed01ee176200bc70d0e02418a005cc7706a6002417688310ace201c4eb91e3025a19ec2994009801600c400b882b05da496401d868100720344028805f01be013c4d4802f06be00242cf913f0b6a00f406180dd016a0da40458e6d140223044fd892b0b5a48d42d88cb3018a03ac41088510e9e0dd48c240eb81a2037c65980090e22013c1af882b005e0bb418c83cd074a1d3c42b839b22e2399c68b8b0881bb20ac17692590262161c05985b1251e252c410885706fa0c62068c5b501a101462da800b0062037c004835f007200ec02789a90b3e44fc2d692351b4e09bc2f5802f00be0da4388805081172bac57190a715f233a457a40518c3e39b44ff88db0b92172c6ae89fb11da00f400f865b0cb204dc71e84e511ea1c0a01dc039002e002c018835f1056037c2d6805f005e0bb42cf8e2d00a2339401d85eb109a369c12d8df7072e0f340848fcd221d00ee005803110560bb400b80390b3e014454a85b124b204c401d801b10ae417c4a585868077167c00580310b5a005c01c85b110560bb40288a950936339440e88210b6a011c3248e2d02620d7c00480df005e411c0458a53018603b401d80a3072a175400885870f1a132428085388117002406f8c7706f5014641582ed24b2037c34481bd05660ef47a240398b62002c01880df05da005c0988d75135220ac92c867b0cee059c1af80090b5a00bc2cf8e2d221201448e5835318ee16d438689fb13fe00e402388e9125634846ae885720ee480481d904703b6112c2358ceb0d660b9c06e83390da62bb2028c00b006220ac176801724b219dc06f9205026235d43de89a90cf6059c1af80090b5a017c0178e2d0c92126c8e589fb13f227f469089451ade09c404581db01d617ac42686150b96137c2b181090a720ba200bc00b00620d7c004882b01be16b41768019025e014400b867d186e3ca42b2811b0b62040c075826324d207546e440eb8062037c2d689a92212037c01791cb13f6348481d8a01118227f46b7920521b209c404592b901d6))))) (q (q (q (ReplayFast.packedGroup 6 0xf5c01880df221e280446089fb126602f46178e2d00be26a4415881700fe3e0c8f98c65064601b45cf8ba1173607b40f58a770b6a2bbc70b80cb0322031c1cd83ab06a214fc6f782fd195101b60048035007600c42d6807f0b3e00841eb80df221e27ec49989d100da00842da8af680db00ec01885ad00d901fe00580df0b3e008403e406d8016037c2cf802100da01f62d8910880db002c05e859f0042002401a83d701be443c4fd89331c5a205c7c191f303d63194469403b902200241ff80398b3e16b459685b5015d0086004802100761d3c01c80250de61c84231859f0cee01c481881e3041100e601c803b0e9e002c7e580310b5a037c05e882b10ae214c4d4805f0bd621a491a802f0c3e018e42e805593f201464a282f6807300ec0288fcb006220ac3a790470c2a21442d6859f0b6a00e2028c03b0e9e008433b80250de61c843508463051a03840e9403b801616b402a806300be01444d4806d105600c401790cb00762a32036c0550de6009433b8021044a1594199857912e1018e01088310ace0892028c59f00c6037c028406381be00c402a80250b5a00842da859f00b3204403640558826002c87180bd0b3e01544d485ad004200bc716885d13fa35bc2d88cb314ca4614678923480ab16b400580590b3e015202cc0bd04d101562d6881706b6002489d8269247e0f3461788792469013e4848b9d1a262bd201dc61f0162396a010c7010b6a002c01085ad247a31ac1ac8dcb10d2167c2d8802f008e20dc01d867725123464027883109da0c0c310404f801600c44d4805f20aa002404e80348077008400bd23d002d00862cf85ad001200d42da802103d200c2010c5b500120cb4380800b006a037c05e85ad0b3e26a40108869005e27dc4fd893301d6076c01c8677004a4294916804710423eca01cc00904c9008641585b500121c040b38118801f08f4850838e8017002400580390f1a167c007856700be04c46e9871d029204242d6802119ca41746068869005e3ca451f89f709763bfc4fc40218b5a002c00781310e3a159c6e9814925460214084805f0b3e00e4018803b004228fa01dc7711f95008601781ef0f1a12ec7df85cf131e25142d88d2113f22174865886f0f5e1f340c6400f8072002c4178f03001e008470e8efb155a01f4096873d072200ec2d6804f0c2a438a027d0470c3100ee4178f03004216d400780a5155a16c4023859f025a00e409385ad1c5a161c229802f0016387439e8391001219fc3d88efb0f1a00d481790e319ca41744348821103a27dc52d91d713f621fc8d7908512da2c445868d6b16150086007800b105e2a54342838b00421d2c222803b1e923bca01dc00f105e2a541c5868500421d2c22284cd09763c0c01d81090b5a0a1402f859f00721e342f5861919ca21a40178e2d24661732010c00f105e2a541c5800b00423d24606877121c5008600780210b0e051c03f402188be116c2318021181a438a010c0390e6e1d3c007859f0f1a20bc004803500c63dbc08e85ad0b6a1ec40178e2d0f16339482e886910ba27ec4fe8933141235bc4bc8381017616a493b8c2e801f20bc78180390016002402a8a95001e1ce439b838f05220164610802108be118c880878b03ae0b543d987dd0fbe1f6c1088825095e3b8a010c58702a601fa007c82f001600e402a8a951e0602a407980210b0e013c2d685b5001d013e0768ce48043117c0278068801f16c401d805f0062167c0f780090d0a20bc0558a9500721e3400585eb0afe18640ae8c25099a45cc010846f0a6a12743d7802f001e432c0c1885d13f627fc5048d5d1be2196c5cd40f3801600e402a80a900fd00ee01d8c1481db21346d3825b071d03764088030815320bc005803900aa1a14781859f001202a40a98155017e05341c7813b0156098439f858301b903ae641830924562dc2007c03103de1e3401a802f0c9206043d8800f21961ee442e8a5b185a169483c40dd905e002c01c8055152a167c01085350b5a099c00840a9801600e402a882f0152111439f8f490b0d02a62cf8009001600e402a8685105e16d405585ad1e061d2c01d805f152a0dfc8b9878d006a00bc3248e2d0152215c0ac85870062060c23180eb032e3eec6c689fb01ba27fa075c031005e16d42d6878d0f62432c616809d813a00f2054c57f02a200840c08535001d01564178e1d1a722ab2027c8031c3a111489240398b3e00e402a838b1c3a200c00589070076098412d8131105e0024027874317fe13342698069001e16b42da80ab0c9206040a8814d0b0d022e41782fa809f015470e804f088600e4130808b001e02a41c588030016241c01d8131105e002407585870b5a16d405580f304cd03ae02a803904c2022c007838b1006002c483803b04b620bc004860f0a1601a42da815101d5013e01c873b00aa387450b804e81d702ac13340dd9266357464f8978809f002402790e2811700e439d80551c3a002c483803b04b604c406e808b142e11447e5845b08be03aa045c4430922161c861808a81d700c42d680df0c92199206ec00901ba16b4672876f181a02fc13240dd80721cec02a8e1d105e03ac53c80dc81d71d9c87140a9807201541c58e1d1006002c483803b04c220bc004905d0b5a19242da80ab0152160c7f4814d03020044269874301bb037401040a98012) (q (ReplayFast.packedGroup 6 0x13416490e2809b00e401591991c264b8c82a40398b3e16b402f80390056205c5de8b9b177e11ec026897706b501365de802b093e002c1ff86b90da6013458840398b5a002c596905d01b900ae2d88349005616c40a5402b8b62002c015834f0362194c2c48009005a28a401c80df0266417444a85b51cae238c2a58b9100be2bb4363809d171a35e40178483090221e491d803d13f20ddc153409d964e002c44a8ffb10262e2a01fc02f00160d3c11085890b6a1c0485981ff0a1a011c66882f504f21074959823100bd00e687f8030805716d42d880350056002401681b1102e2c2c576930906b500ae004802d0362194c0058dcb0b622bb4067802b00be04cc017826907ba260c430402b8016372c2d88b91001200b407f8a0913f600bc43c8c98801716b46c6800b0b3e2dc42da8aeb005600d406785ad0b762c94004802d102e35841ad400b902e0d6c01c8813013e00ac01a800b013a44f401c8323001200b41ce83cf007e084c2cf85ad173a2f3485d8a391506326412b8d2715ea27ec4fc8a0101aa034c504893d11820dc415181ad0b7a2e2c0f880a18f2e028204fc09f0b3e16b40dc8e2d015e00c204fc02b0012027c2cf85ad0b6a2d8204fc02b006a002c04e913d00720c8c004802d073a0f3c01f8213102e06c404d8c9904ae429c4fd89f91402319406a80d30156349a036ca0900d900e640b835b005600e201fc59f014a0024016802f0056167c66e85ad1b1a00d404e800b013e2c945b88b0919320c944fd803f12661bcc02e81db038d027e017859f005600d404e85ad23f2027c59a80910f36349c01286f305f1027e2cf802b013a16b4004802d102200c4057805f013e233a057c09d0b5a002406080bc813f0024016839d005600d48fc8005005e167c66e85ad1b1a002c40b861f121618cc92d8f3f128627ec4fc8a0118ca027c58681130157282449e88c106e20a8c0d6806d91a607c201dce6512e900ae2cf809d001616b401d85b1005602ac0368b2516522cd40488b270da6151c0178ecf0142100a036c5ad1b1a02740058009005a205c0368b7d214e3b345d1835b01370f44733406d8b6a02ac01d802b0b62027400585ad001200bc04d80af00be02f441486030ace03040588a2300d902c6004802d00162bb45b78b85233a4622057c009005a00bc04e800b0c3e01b45768d4516dd02ae01d802b013a16b45eb8b31228602aa015c5b10b6a011c01540ab807616c440b85b5008e00ac055835a80570d4c04e8701005502ae004802d00162de45cf8af72322462201dc5b5007502a646685ce807702a401d80ab013a2df45bc800b036200bc3cb85b11fce2dba055c0a9013a16b4004802d0156450401783d10b623ec2055c00b007606c4054809d001616b4004802d005e36348d38e65062500ee054809d001200b440b8b9f16522dc4586803b174502a604e800b0b5a00240178d8d0b62029437986770b6a0c1c818897108a6118c25280a916522bbc5c28b71161a2e8c10f83128153002c3798009005e16b46c6809d01522c945758b6f16121b945be88110a8e3a8c0188969087620a420391590c5e017a054c00b036202742d68009005a3c844fd8a0112da230418991c1160616445728f1b166902962da90e3106a44fc004802d005e16b46c6809d001606c4335823b05164a9479f886120ae2b9204ec0df006216b4004802d013a2044592828f005e002c2cf85b5037240f4907409d814a1be404e80d102f63f5204ec5b5005e037c04e8030814b037c04d409d8b3e09dc005409b8b5a36340178009006200b400585b10b3e20445928b31164e2ca41e88c3c80ff49cc678406d8f2e0c444fd89ff014235740ce40218e5e03ec396400b8b5a167c0368bc100162c445ba8009005a2cb40178d8d00422a3479f8bbd246a005405e8e2c8017167c005806d81be086a005c00b06a616b403690f1114a352a036c06d001200b401785ad16ea0f446c6910f13f63484747807f00be02f406085b1031901fe036802f0b5a36345e08bbd17364b842d88b88801701b42d68b9b001603bc0048f9d24e224cc4fd802f1b1a443a036c5ad00da01f68b4803080db16b45cd802f001200b45ba83d11b1a1c0400580ef01be2f0403680bd04ba017c4fd893324e20d4c50a8935018611bc605406d81be16b45cd802f001200b45ba83d11b1a1c0400580ef0cfe209c036886b01360fd493880ab126627ec22a8d051e42017c3c682990c361afc24481f9025215d40c085e302a2069a036c827255219fc06f85ad173600bc6c68701001603bc5ba8009005a011c286807d006a49c4543893300be27ec7de8d0500da201a03ec70106a649aa036c67f01be00243c6829905a637fa01dc35b00433c943cb8e652601002e2d685b515e50026004807d00610026004807f0b5a167c00580df017a48e40b789a900be17ac0178e2d079a0154433400980fe16b4004806d0076167c010800b16e22dec5bc881116ea00c406f8b7d23a630cc4fe8ad9005d01fe03680dd0b6216d42d6803b0b3e008400580df00fe0d6444a92391532386a03fcb710b762dec5bc8b7d15922dba03ec81100db16b403680210012167c01a807d1b962cc458185b10b6a28f203ec03b164901b62cf8021001601f201dc03b07fe16b46c6403b902e0d6c2cf8021001600ec2d68009006a) (ReplayFast.packedGroup 6 0xfc1ae8aa507a208844a7426180fa009401a425f87560eb402b425d804a094212dc74f09c613c427b84eb0eb601fc415904710ae075c30f865d11fa172212cc27d04fe405c64e82fe84af405c02b420d83d208320d7d04719b102b6098904b003206bc0e680cb0159094633b892f105602c437883071afd091e8e18251053908fe0d48296847b090c823839084771d5c3aa870280af015c4e28764846f06941124231834e3bd42c38463025a19f46bf420d838e01a20dfc899041906ee0df81bb002108be0d2885310a2071c62d422b8ffe2142112c1f122ae017a110c93d01e5038e0eb81a7034a02bc112859d01c600d41108dd4844b0bb406080af009e470c01a8d7f0d061a040968223a3c6192c0f740e39afe0c3434180e30d0206ec09682368443186c08d81ef09f63bd4082421f87a21f444fc890a84371a2c0914219a50e2c643778b90842f02bc04e8751006102b60b680ad063508460578753013906563d18194839f1c2416f81cf0fe208440e8829284230ad4136420b8d3e1a943878a5684130d2c1718a4f16ca10d20e5c32f013e0cac063411983960b42066c0cd0231064e43c8192831b06340914167a4fe059a103c82719bd08062e0865083f3170426c41f58b82138202fc5e700bd07c62ef805e83df178c02f412d825a017a0f6cfd300bd07ae268805e83d3182402f411f823e017a0ecc5d300bd0496092805e825704ac02f41d78c06017a0eac4cb00bd071e303805e837f191c02f41bd89aa017a0ddc64500bd06e6263805e836f135c02f41b5899e017a0d8c57500bd06a62b6805e834f159c02f41a59052017a0cec83100bd065e416805e823320a408c41938f1e0a6a038c01900e1063e43e8e66831b064c06f41878656061a0c4c87b1e7d060e44682a082ff03b43ce417d871a0e0a0bdc82b23e905ce3848bf682df0484973408f9d8a023a000c001055d05ae43e867082cf4acc704415d8aca20da0acc6812121055e33e8f9482ab1bdc25c412f85e604ba0a8c259026105361a0835c829705ac03e413fa2560d6a09ecbfb007d00ae4068b25068e2b9401585b3164d00ae28d8b29027a0244596911501be2cec592834715ca22347188129064204fc3c692b3194a3b3c7068c3d0e120f3478b8ec1063a118c015413f959a217459889fb17fa28246b8413d8b120244718812903b607fc652813d164e1b5c7bc413d964a0d1c4cc413b8bd2017a071c8030d06081c34080e3063d04de408803e8013002476c4133801205f2094c00917e9049e0048a928247002489a411d8012463208dc0090d9d046600483ae820b0024679404b8012012a081c009147503d600480f481ff002436e40fb80122982024c009009103de004846c81e7002415b40ed8012271a075c0091a050386004909881bf00243a440dd801237f204cc0090131036e0048ed281a3002465840cd801232ba065c00906cd031e0048b1a818300245e140bd8012292205dc00916fd02c600488a6815f00245f040ab80120d8a052c00906c9027e0048b50813b00245f3407f80122fb203ec0091725016600485be809f00245d2403f80122cda01cc00915f900d60048bd8806300245e7402f8b0e16744ad402d801215045bf402b839a036a00bc80d1e722c92005d0e506b500260048031102e438c7e580df0b5a0a2c91a887906b5002601880390016005c01884130062461401890e3006a16d42d680310056127c659859f00160024016813320ba017c4d48005246a44fc8dd8547036200fc4098af50312013c3ab8755005e00f4600806f019a485a027d28b005501364dc872c807f00ac597913100fd00d633580318b3e002c02688950b5a2a34005804d112a00c482a803900161bcc33b802b093e16b42da804d10d22254018802f00b200d444f803f0946204488c8c810a8e2ccc027805f04be13d202cc1b9007200240168c8d13f624cc504881116522b941758e28809b00ac24f8039001616b437985b50b3e3fec1908409006a381433b903103b6013402c809d1c5a01f204ec02b093e00e400586f30b3e3fec1908409006a002470286772062076c016881700ba0d6a03ec00b001200b4499881113f600c406f905d1352347c01740599652024457291d51a25013600580390de61024702802b093e167c33b903103b600d47fd83210b5a00240168133005e00c41ee805d037224cc40889fb2206218201cc02b093e002c01c8133006201346e585b50b3e01f42d68058809b16b42cf804c80fb00e4005813321c5013601c800b026600c4017802b009a01f45948b3125c62cd203ec00b02660372027c56700120414091830b1c89013601c800b026601f201cc81706b6167c01c802b001200b4026803507ba013c018881110de2ca461e8b30809f0024016804d006a0f742cf805f0072187c329802b093e002c06f905d0b6a30bc4d4854710f2085c52d887f13f64b84369839f14122e8407891ef0ea2013a026c05f0072187c2cf802b093e002c02680df20ba238c363809d10f2436204ec00b009a238c363802b093e00e432980df0b3e4174884805f0c3e472c4fd8d21013a47bc40990ee813b002c026905d01be167c02f80390c3e472c4fe8d6f13f2251447186c7135222542da802b093e1c6c00290d90b9233c42f5874f10b221440c98c5a809b002c1a7859f0062))) (q (ReplayFast.packedGroup 6 0x43b401c40d18b5600c2066c2c30b0d02e669b870905c63aa434f403180620d6a05ac2a50fe608a428f40a988c201ea053c1ff1bb501be0d4806f01621c2402080a70c3606ec6ea82d913f226ec05480b503d2071c426806903a2094c14940b5833a336402f90470976089c27c87331c3a1fcc12182bb073102a60ec812d19b219ec8f29046814f1c24020819d014e0494096867b044e1a7c0b9850703e1029e38481ef027607a40e3822709b63f0c034852505be4af2031c0c7013e03dc0f3806280df06742588853038e411a031c09f01760cfc0e58c8e806300c4021c0eb00fd010633e8d92807719ec4cd40318076086c018874f00820ee44978cd9113217ac0eb80810182187c497886900c5010601d80af043600c4060874f06ba01040218035006e027407680810eaa015c30f806b00de396c3aa8757019a1ca4053406f843600c43a780af007601040218035006e020404e87570eaa02a4235845301da0d7402b806b01ea1ffc060861f004a01f405e84c100de031c2a2806d231601a44fd89f9026a11044a280cd047611c42e7824b02261f62037c0c1004a01f405e84c10c3e151c42e806f13f627e4220894508e2173c71a81130fb208ea054c031006e03b406080570c3e0d7403580f50ffa0274012807d0a8e19dc1ff80bd0d3e1a942c386f7038602d4063803f10ba01bc00289fb13f227fc4958945019a35742e78e3506da044c17f833d05e1029e05e894501720332035c0c10c3e00c401b809d004a01f42a380ed0cee02f442b885107360efc62d803f08d61a7c35286c70dee070c06381d30a3e00640d980a70aca368c027806b013e049c01e8c01160e035403789fb07ba323c3d6821512da25846fa40a78b0e427405a885d024e2a2a02bc037013a19dc1ae81a7034a215c1cd8c5b007e11ac2c3869f0d4a02d411286f70386075484e809f024e2a2c7494049809e1b1c9814043815e1e84020835d106a00ec10d80c1017a1d3c02480570c3e010c028898113f221a44338d9110a216cc1e6809f0ffe01f40f9829d009d015e060822f10d216cc2d0807d00ab013c08e8246809302bc3d086a900820d7441a803b043600c406080bd0e9e00e40248051034e08bc0d2889910ae1ef41df8c5b0782106c2128429007e11ac2c38ef51fd23d5c81680a703de09ac30d8dd513f624cc02a809f1c96201a02ac3dd064e323c61581db009e0af40dd4051808627e4358404990d203b442c885118b61fec23583430319010e30f80050f4225144dd82f70b9e38d439984f70226092c139824d06de015c389853f0152219c45a89ff08fe148a020c35d0076086c01880af018202f43a785eb1b4e075c01f83bf0c3e010c01c8049006a002402a886901da334c0e782e10ff61ffc06381a31a6e029403e8051001b1b6c02088eb12d626bc4fc853d0d5633ac433847503b603e41e6800c80ab03040eb861f0bd601546ea40498182075c30f85eb006e009404e80ed00fa34a402889a0808703040eb861f0bd6010c01a8037009101b633b86f723d9010e06081d70c3e17ac0218c670093027407680551a19010e6d383bf03ae20fc024804313f101263d080c10c3e1ac44338d9101da0f3404f82e11d69010e06081d70c3e17ac028403b815e00ec021803501820cfc01c80db0b6601f42d08247009d010e01d803901d601fc10d8031015e1d3c33b8043125e20ac0588ab50de2411c34f8cd90af64a02021c03f0176030405e835d073a010c2f581d70c3e087a021c0bb06ba00fc1ce83d1004a19dc19f80c1017a1d3c068885110ae02c46d08f010de232e434f8c3f0b42118c0a7804f023a010c656809f025227ec4fc8a0124b603540698933127a23040618f8306e20124151824d042601b2068c0bb06ba00fc1ce83d1004a01f419f80c1017a03440d285a1009e115449a89f913fe11cc49e89451aba0dc473f872904e602e612680a8816f01f406080bd009e3cbc73f88cc807700fc01d80bb0182064407780eb00fe0cfc057821b006202f43a78339016e03841ae882b022e405c08d8e17079a03dc07182ed04ba27e45008009137604e402b80b9028604240028a0d073104e641584e3047a3a9a08dc0eb00fe03841ae80af043600c401d80b7017603040c8833f017a096c12f411781c20d74057821b006203ac03f803b016e027405d80c1032203bc19f80bd0e9e25344aa84071aba038c08b901504bd038e19f80c1015e0f3407b825d006a1ac40eb80e3035d045e41583390322063c4ab804f006a159433b86f111010386057821b006203ac03f803b016e027405d83390182064419f874f154a0f441ce809b129e25344ab804f127a101c01a856506e219dc55a86f10e4e1a7c64d886508c6136c08d40b781760ce40608191067e1f1c058892f06ba2a941e8839d12aa255c6ae8035049e009403e403b81d601fc05d80c10e9e17ac01f80b7013a02c404080dd10a20d74068803b154902de05d821b015e03ac01f833909ee03040c8807f067e00c405e874f0f8e097c070805704e6405c12c894f129a02dc4a289bb080e00140b587330f521e9c46589950bee187c485811710c1038605d803f067217ac060819101de0cfc0578135027217c40d381a510ae0884823846b156a161c01a8ef51fd23d5c81680a712ae0f3407b839923c60ac40fd80e08443) (q (ReplayFast.packedGroup 6 0x2a41948b3b1eca21cc50c806501de04a41ff8b29024616bc59680910a8e3f9c42e8b3113f627f44ff8015141235bc6ae81330c4a45f432f8f0b1e0e24da026c04d024501960548d6901b600fa026c117009a02a4032832901f21772026c0651ad201342d9814a809b03e405480650652045c0998b3b1ad21d3c7b288730dd216bc596804d19e1019607c80df015200fc193803900ca049c094832118da1e0c1e081391136184c48f82d70022359c2dc855c82731dbc09f81330152020404e80ed02320302088ce9310ba04441ae406580ca045e3b780de80cb019407c8117013a02a432980ed027e04cc04081188237013c312820e82331d3c00280df03ba1cb43c283dd137e369c1ae89fd0222343208bc0f900ca194c076874f01520ca47b2808502961ba42a380df0ede04cc2ee87cf009b001402640858b6635a2032c0a9024e04a4190806506522cb406f8783010901960328c6d01bd01960608129024e0c8403280df010b021c0428a0f1b06071207cc77901bd03ae0cb8eef03e206d462d40758c52189c42d87d722fa3d2c03a811881d3228c62d83c10772000c89b855704aa3ba485e82348153027c4068b208147049402f4001901a009402180bd015e006401a809d0072013c063835b0f1e1b542d580ed0182047423b91c31176377c4fd81e103ca08544768d2119f6000407c404981da0122021c0250b3a010c4c3874f0b5602a4076880d20562cc45998b3b1652028c59640a9804a167402189870e9e16ac0578035013a013c060878f01da0d6c051d1c3012727e403bc9bb05dd010e06f821d00ee16ac2d981630ff6200c33d905f014631b442888570086024c01f803906720c9c05d809f083622aa049c3211ad200ac20d83188087037c3fd821d02c601dc33d905f18da214443480250b3a16ac021880d009304f45988b3316762ca4596907d1035010e3fd80df043a058c03b867b20be31b442888691f2216742d5870f08d202bc04e803f023a0b9c49384071a1a0d6a018c80d05ee187c59640198e9e00c40498043042e084403f860d06b60124507885702060064054859b006a283c05d8081015e183404e804f01d216ac03e86d311de11ec619921f13fa0f448e58e6d06ba186c1769047077a07c40f781b903aa04ac0be812d02ae0042074cf91034e410403e40a98e9e00c40498043042e084403f80af0092006430688570736283c08180bb06b602042cd804f013a031c16780350daa0d6c05e85ab00fa23bc23d85af136e30cc90f8039118227f41ec83db0152105431a87d9031608ea00cca0f020602ec306835b010202742cd80250cee1aa41ad804f0032031c04c86f7245a020a00cc02500fa215c10986ed059e019c09881a7060e006401f862d160e062429d835d2096411c34c852d03e9019e33b909d24ce3a5c13a404986b602743fd87fd105606941ae80e90b36013c3168049010e03ac063835b0c1a16bc01f81890176050408640498b3616ac1ad860d013a020c063803f031202ec086806708d6012435240e98b5601f40d2835b015e027401a86d301c3166c070407b8cee01ea041c67717fa1bdc894869e809319dc44d8175009208ac28f81d320a60c5c18f87c1069a020c07440eb8cee1bdc05340a9867a00fa038c1a503e1012600c80a90219010e038874f006200cc024812301a2010a071c19d025a07ba068c89706b6214400481a506b602ec44b897b06ba0f4401a85ab0b3601f4027862d10ce27ec5048ffc80e301c406f40698de219dc2d58ab500760c1c7508121051a32e440380690b36492c72c81e302de07fc17280110f6e15443f9407180621d3c04980330092225c42c80d10b36048c3788f010b5601c447340d1810e15443da87f50fde0a2437e82e4809300c43068042806700c4019860d01bd00ce018874f01a200cc20c8116806700c4068819b114600cc2d5807d015e1d3c021810d10b205141ad822f0aae109c3db87f9006a166c02440e1a606013a068c0330062228c3a786750aa2045c018803f01c2183406840e1807e038c3a78031012600cc070810d01a101c60389129051a2ff40e940e182ea228c2ab83c90cea0514070819b0f6d038e018904d0c1603aa070c1751146051462d860d1e8e1f142ab82350ffe038c211831681a3204403f4033824600c4049874f01be00cc0688a0f0ffe228c32083ed05b6046c08688590b2e038208dc663108e10ca019ca0f0ff6228c2ac87070ef61fe4019810c81a3228c117804f141e1fec068861b0236357c09c869f0d4205d410482012252066c55e8cff091504e62a885370fdd04d60ff8a2a82371b1c3788707006a398c03e41179146216402140e18aae228c18c831f0842108c07180e10ce903ae3a781bf01bd038e16d82b90fe903862ab836b0fea0ed437887c481b70c9c01c40d588923c62068c35b0f1a00243788d5e81271d3c018809f0126034402180d381763d1c7e4835b034a034c1ae40d1812600c4057835b013a03dc0818a1f13f6027c499859b0b5e013c01c89d1007d024e09180d100fa00c4057874f0126084403f860d141e226c0868859045e0f041ad87fb0ffa11ac34f85870d8e166c2d7804f205a4c0c03d86f70069024e09180d100fa027c01885af0072166c02788a301aa2ad401a89470126031a06ac40b0085034e2cd85af009e) (ReplayFast.packedGroup 6 0x7a03fc75f16062cc45998161164101ae48980aa80472034593401f8b56183400f88971f92166c03580bb013e0d6c01c803f009e05140678f99004501ae4068123005a2cec5908ae516521de44f0862d034a2142011c1a700d5007e00f80f706b6166c01f809f013a00e405d860d009e274406789311266285449e89fb034a287c05781231dde19e43b7839b02960d741b890591a09007e2cd807f004618340918eef21ca0e6c3b78679000e02ac4ee840713be24f4413801f19ba36fc22a878d20b62d6a00fc39b000e02ac4f388f1003e27a446089dd080e411c271880d0d2a050c22a813f190a03d45b8407f8046166c03f4085800a203459985dd0e5901fe00380ab13ba101c094800a8047001c30681a5034e166c05589dd080e3044011807f1dde19e43b7814b027a2a146df861b0f1a07bc3a2814905060f0a03fc0070b3602ac4ee8c11080e069c0d2860d00fe052c09e8a850c3607bc0f88ef5010901fe01180070b3602ac4ee8c11080e069c0d2860d10aa006c03f813d150a186c0f780a903e101fe0d3812501e1008e003859b0156277c49e89dd034a183409180230736052c66e806118da21440a78109010e01fa055c80d1036193c59a408799ba101c608813d0266287c0a34061834e054c0a4812d0b0d008e09181a7034a011c055860d10aa215c074814f1dea161c33384630d2e1a740f884db010e0184120880d0045053e0d380f08297069c0d2860d208e03a461d8f731e62017a0a3cb3315f22d345f280cf238a31ba0a2c09f06b600e41ae90ed009d03d620780f50821050e5778455160103d60c280f4827f2fac22a8ba2827b2e0c5808b5516da339c5d4413b9cda217430f8b9a825b017c74e81ee81ff215407f8856825304b40948b70827300bc00540c5928a031209bc13716f62dc43178b7c826f04dc5d08ba31aca2d6a09bc62d08aa3c848a5862f16cd04ce60d8b66825b18b4348412997422d0c5d183d7143d049e0b48586823f077c1ae4117815e0064087c08103b903fe00180b081fb00240ee40f9855a04c4065820502d903d60c582c681d3069c0748ef501e3199c0f740e9834e161c33384fb03e1038e406801881ab036c036846b1b4e43da05cc6d3032501fe1b98b5a805f424c48681a7034a075c03f802f18b62184656861b03e207bc27d81b50b0e4b0c05c402fa126218448681d7034a215c0d390930c36188c0f881ef005e13fc05480d50172038c63681470b0e1fa4222894b1b16459c34b8167213a06aa071c1a503ae069c0f781f11e6a4b0c2c340b9a1ba287c5d040a983ae069c00d8eef028e021679a8586805f075c0d28857034e07bc0f89093010a006c77781bd036e1cdc08f814703da00442c3802f095a12cc88782030d85021625d90930fd200942ce90bb21ba490c5d0407f83ae069c84980b1122e01ae0d2885110aa0a440f881ef18763b92032c1d7034a069c1e6909300ca218430d81f103de05dc840858709f63cd402c8c5b1dde215c3f48d8b12961a5c65f825480cb075c06e823307d201640eb81a5034e06ec0f881ef03d604940718c6d205a00ba02bc1bd03e101360cb81b50e95008609280a91c3e04b2003c1270252001c04280650642015c03f85b300420684035822c804302140948127000e015c03f89ad05c60c840268a33004101360428129024e0134003805700fe226417186fd20d646d428088e7024502a60cb81b70d0a1d0a010c007010a01340328127025201fc01081a1017201ae07484008043001c094808500fe22641ae812705c601340328321004210dc217819900d5008604280c1000e04a403f8899026600d409f8009006602a405e804d073608bc30f8d9113f224f44dd82cd1b82044c010406b9132106412a83fd10b20fbc7744057810a04da003c0650b66021403280070b5e0302003c007027e037c042807d013a013403280a90252194c43c854701e2037403581a5034e215c62d8057015e168433f81b50e86017c0bc81f080af0d74391879100ae006407f8db080d704fc042865301be013407880dd06ba027403e854710f2001c05480650252187c64689ff1aba03e409980190102273c07a86df1cfe01aa07cc09d10f2187c64689ff1aba27e449e89fb14120f7403e8547017a03bc1ff88270b42215c027839b1e1618947c3865f1cfe0dc408d8245126d03c606f8085013a01f42a3813f10f2019405485eb03ae16840278a471346267c504840701f9001e09f80df010a0274094800711360304078835d10560ee4042807d006a1b4c026812900b6215c09980190326075a078c08500fa151c01a87970da602a409480f100b60062003c085006a04fc06f807d01520134032812901f20e6c62d83b906ba16bc271809d0f2e1b4c05e80c101da151c74689fb13f227f4690893d1ade37048be8007045d03e609f8085013a00d43cb807d0da6037c02680650152049c09480b90182151c07c835d01e2081c00c40f9809a353c06f40db8cee25fa003c6d30226043c08a87130f761e646eb800708ea1aaa05cc89b123e216416e8da4810b048c042812701520ca459d80b90e121bdc76740b9810a02a41948129017217740af80de8173013409380850f1a04a417187f11132037a042c81901be049c0268065025202142d7889918ce1fec05c8122810b01942d080850296)))) (q (q (ReplayFast.packedGroup 6 0x5c069809f00d2034200bc02d001621dc872401180ce215a005c123002e0044005876f198a19e469b80b08017002c0918011004a0d6c05d8019015e002408f800b02460044012803508d20d6c00b80c1007e02ec415892f01621de448087070b66200401c859d06720644027811d238627ec4ff892b1aba3774173401180160d6c00b80c1007e02ec0918011104e1dbc6628679016200841ae839d07a2009c48589f9127a0dc4121874b0e8a435c3f0803b0d3e11ac0fc4027801600fc05d802106ba0e7400b81230022331405886790ede209c1ad81d7034e018477780351b42049c231802700561294063803501760f4407d806312621e3449e905a805719e43b788270e1205cc760804103da46840f78d4720e206ea013c35b06ba0f4403e80c1187a013a010c0170246004466280b10cf21dbc005835b018202ec0138035004200ac2b2900f013e061c06387091d821a7c0e8846b1b4e4ba2015c017001603041ad80110042187c0918cc50162009c01a86790ede209c03e804f08f640d449a8a09079a03dc4fd82ed0276022c8ec8df70f1a411c1de8e2503a61c246dd4021834e0082008c00b06b602ec00c80af00220d741e880fd001600441ae835b0176048c00b8677005619dc1e880af0032015408b8ab51e021bc464d855b03ba1e3405a8e5280ab0f4405780190ef2043a015c00b06b602ec008835d07a200fc1ce80af002e0304091804f023a32b404d89fb13f227fc01c8a09127a357407983710212092412680b7034a075c0d3812d0b0e02fc7d5401180160d6c00b8123125e02c40138009003202bc01a80c100fa1de400880930d61004600b8123001600d400480110aca20ac057803f0176075c0378cd9018e411c1de86db08d61fac2c385a1013e3d5c0658db71afd004605780550181002e016880d0246002c3bc8011002e00ac59d8b2d1662017c591806d121627ec4fc8c8b128a206c01886d70db217ac5938b031a6e1c2c1e587fb0b4501b602f80170246002c3bc8011034a075c0d38857073601b423480cd0e1501b659d8b2307a22cc4596802b164e1b5c40d818313ba2b9420391a50b42024202fc0170246002c3bc8b2d167628643e3801100561a2c41a882b00da187c0398b271a6e16cc33c8ae500be40ac599885d13f227fc50089bb1aba230416084ef000a095c39640739676187c59886d710362774203899d200a217481a8b212056413c33c8d7e80db20ac00b812300161de40088b31165a2cec01581d7034e008466c902b16660e6c0368b271a6e16cc2ce880300be02841e6895680db2cec36b881b13ca277461984071ec61aac42f885d165211bc34a861b1e2235fa005c011002e048c00580b1125e20340158b3516622c8c1e8891c80232034008402782461bc43bc803b1e022ad40128017105609448238e1d10ae369c097806d050e0a042b780c9011e36ac22b80948023048c01280a90de21de401d88e7156a19dc00b802b16762c9c59680ad16460f44030861f121a27ec4fc8933191625146a9800500622c0c2e785eb008205cc0ae810920be0044013816f0f6d0046378802502ba1de4020803b0cee2ad40b9905f16462cec1fa8b211cba017406181db01661ffc72c922d14e201cc42b80110b2a0222030c6f10ef200ec4738f01156a19dc01281a503ae069c42b8c3f051a01840a48aa90f5e07bc8548a0b0d8502b641590470afe215a054c0170246002c058892f23520f44406801700562cb403581388117218442e83cd0f1a022a050c02103ae20ac0509047077a11942d985871dea40b411140a183ae20ac07f8125072500860eb882b19ca02c43b48cd90042411a02fcec7164900860da805f004204ac3d8401f824a04b42c380bf00b1005e2cd801713ea007c30685ab02461de40838f4700d206940688083a1ca015e4068b33164e2ca4598862d20d1005e2cd85ab003e005c05d835b013a00fc0278057100220140d381310c5a020c1ae839d07a23c840c489f9018e24f40fb8371048607040e681228107027409185af0ffa013c03e801f01f202a401a4057802e0d6c05d801f0c1a02b4091835d07a2013c01f809d00fa015c31692e1126a062401a846f17fa031a02bc35d07a200fc1ce804f013a01f40d2805713f627e4500893d118203cc7928109018e017c7aa8bfd014200d202bc1a507a20274980886101021e5c30d876f1dde00d402b808300cd02b6027809d06b601f44158123027a00d42d780a9a5c204ca00bc5af0152069c091801f002e069c40287fd01f202b43b78142815316bc07480f1002f439400b89dd080e048c306813701ea209c3b78eef0cf21e343a187451eaa0a0c5058e0b101a02a200bc017015503c60d2801f0246051433c860d198a03c40db909c828b03a4091801f028a43940a389fb1a42322c81d90c9067602aa0a3d147028e02ac4f28c3317e5051e0168d05029905160d2860d0cee42742318fab0b0e018477a814f10a903a62d7801f024620ac09e860d0266050c3b78eef208e11ac0748586828704fc60f89fa827f2034043413d8cee35fa099c92f105618340a58857029e04a60928c6c81eb39b442f8b7107a22d6a078c66703e103a6672860d0ce619bc333882710ae0ef48238ef50b063d5c2ea817b099200441f9818081532cec0ad8b28810f175c594401f8b5e) (q (ReplayFast.packedGroup 6 0x236406080e100590046005801111320b8c09187790e121d747e08021004a16cc011801c804b002c44c87790a5646d466685030ff60362011c011024600dc0054021801622643848344803b002c1718715113218ac62d808d14d6216455e82bb2541000e11787810006083465d40118b360044000812300c6008401a835b010202bc00c80ed01820274007807d0da602e467889c90b42101c022861b1ba90046000809f02460d6c0318081015e006407680c1013a003c03e8011006a1b4c05c8cf103ae2724203811080231594000809f0246018c076835b01821bdc0008081015e006404e811903ba036c1ee863f06b9003e0348042800343940008d7d0002048c00781a703ae16cc00e85a10076004c0d2802300be20345818b33164e442459492f10e9e0042011c123001e004c000803b0016010c2d0801d00462034884402382aa01040808134803b003c09180130076000400e80ed000e01ac013401d83ae069c0d280dd18da168400f401383ae002c0348eef18b611ac0da911e801f430400080ef007603b4005800f0602004c02f861f000a203450c8b330bba00ac4fd89f9141225144dd80310b9e02142f881090476168424288e116522c8c01e8e990226035a009c1230016000400a85b300b5003e007803b01da004c4068b0300561bac4fd8c8b2221004e0078001024600ec076800b104e1dbc33c85a102be1b1c88889dd080e04ec3c6874514ae1534234801500b5003e00080ef024600ec076800b07fe01a4021800f07d600744fc89ff128a26ec6ae805f0c3e008c002880d006202142e78a1916662c9c59185f10bda1d5c08989370025008e0348043001620ac156802900ad00762d0813a801f001c091806900860122000d0c10046003c091803b01da00bc00e8165004a451c022861b10ba27ec6458001015501160eb81a7034a07bc77a858708c601140908693100d009600e81650076048c007802f03ae069c0d2802301da002c33b8025213a499c055846300f6277c62d89bb10ae1d3c042401d8076048c007802f00aa075c0d28023060203b400583ff0426010c1f5804700824a4402f804d13f627e44fe8d21191624f44dd8d6f01560534002880d010a28645998b2716621d3c3aa87570e66065462c86ad10ae0a7c0d688c90736007408583e080ab075c0d2800b04621212026c02f0076002c011812300860194007804700820d2c0eb81a7034a03b47a780590c3629f40f784631e6100be0118123007600bc0b2804d00031674000404d805e05940118049807603b405589dd080e01b2017c0610c3e008c00781230d1600ec076800b106a010c1f5804710ba27ec4fc89fd191626ec6b780ab005e0534020880d010a28645998051166101061a586770dee07f4053402f8046048c021800f0076002c4158485055a373494880548047003c091800b0ede19e4034801714ae008c02681d7012d008e41381230ede19e4034800f002e295c3a2878d0016057c3638165007603b4030861f1366217200bc76f0016153413a846b08d2048462d805b1f6a0544777400fa182008c7138123007601bc0078017000300940008048802f003c01d8058801f01bc0118e27024600ec0768565001e451c00b81d70b3a086405589e513ba35bc619840700ce343430d802f14aa2034020401780de008c713803b01da01b44fd8c8b0b3a02aa007c56500de008c0528e27024600ec076800b004a086405589e513ba35bc2038071034a075c032800f2316186c0f781f11dea039c0828599092a362a007c017034a03b400583b910c600bc70e80dd001e186c3a781591a1a1e342434071807603b40118e270246009405589dd080e01b4037c023024600ec076800b104e1dbc33c815f0d8e018c88889dd080e01bc02d846904161d143c68a9d0276069c0eb80ea80df0054091402380de00ec011812300860162037c12300d319e43b788270016261c06a805a808b069400581f110ae13ec62d402f80160ee40d281ef02523362011c063008a451c0308007042600ec076800b07fe167494880ab13ca27746b78407005e019c68680750a8e008a033cb3301c6121a022c1230dee19dc0308063000e00ec07685650b3a02ac4ee8407005e0f3403381cd03a20114034806d901a00aa034c1d11b4e07342b2800b034a005c06a8c6d0d3a0f042c38ef520be0e3c79540678cee1a8466087850f06408c2318c410c7e462c30d861f00e1018e09180150016167402d40618076017e4068b2c80ab002c1f383b901da0d2c5178db5085a451c6d382bf1bf20372013c5a100a9003e6f282ab253e003a00dc1d700160ee402f801b004e06c202fc00b0772209c42b801b014606dc0de873b1c3a08cc6714055807603b48c580550c9a461c1ee802e80ab05fc5af40419d262c8201dc59b0016048c50787ff0b5600ec0168a37008215140414041801616bc2d5802d146e086486090e510e62034581808713b226ca01dc59b005a002c51b889b0c1a01e42d580070b5e00ec020887321c9010600380ab13ba101c09f403b97d62d3c5b38ba3058a2bea016c00b1136183403c8a37034a069c1178a0f132e0a443c38c5b046e1422015cb3325f62cb2013c1251839008633b86f72566039415d80a6802f069411f400b802e002c08189f5067d005e0058103067e18340918779020e) (ReplayFast.packedGroup 4 0x5e00580051132048c3bc800f0022000c345883500be203459d8a1916662c8c43a861f006e40ac598885d00a2024a008c00b1132001c41380532006495462d400f9bce002a002c00101820014007804f00020d6c05780190102001c063809d05de26ec2ce89cb1c7e01f2007c00106b6001405780190102030404e809315b10016000835b01da048c00380c7013a002c413876f0cf2018c027811d0026003c1ae8005002a057c00b80350d8e295c3cb906d0e8a435c4fd89f90f8634844a282951e6e33ec3d585cf022a044c025400f82461dbc00583b907ce0bb46fb8da719b1001e00381230042002c00381230ef21c247e0889905c600943158c5b043a2162001c1a500162264001400780020d6c09180110002013c00583ff00d2003c00c80af010201f400e8023013e001c00f862d004e226c4bd85af06ba00e41ee8f7e804f013c316807d013a03040768ad90a8e00f460089fb13fa27fc0678933141235bc6ae87d51e1637a408d401f82460044000804f00d202bc007807d003a008c01a8007013e1bdc0ae80810032027400581a5005a075c06a80c101da0444636854713f627f400f89331ade0d7402e87d500b2076c15f8357017e0cd411c4023800200d400780690426002c1a5809900820554883831c803b000404e8a070da6))) (q (ReplayFast.packedGroup 3 0x27ec01a8d210bc9000e091800906b6030400380c7000a027c00c80af000602740768081001a3434088861f03ad00364fd89fd1a4235bc60b8e3f04c1000e00380c7001600340018c67006e0d7430f87fb006a24040b886db00f9003e00d800b0772209c42b808b0bd6369c4fc80c52249003600588990ef2003a004c005000e002c000889902461de4008800f006e203403f8b3a800b0014003800b0246000c0088017015e031c004804f18ce00dc3fd835b006a240403e86db2605002600580050246005c01f80c1000e031c05e8011015e00cc001835b0c3e319c01b87fb0ffe00d4004890100fa168401c80770019) (q (ReplayFast.packedGroup 2 0x13c0cf80810c5a002405282ef137a26fc50489fd0009003600181230b5e18340058a0f0ffa1fec00381408013002c0018123141e226c0038845039100164338991079a030c18f82a90865000e00480c1000e031c002809f00160d6c0918003135a1dbc33c815f0026027407686c70c3e003c1ae8c8d002a) (ReplayFast.packedGroup 1 0x6f800b0006048c50781a50ffe226c6bd80070c1a16bc0068c5b08160434000859b0e9e1e1463680af06b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223158 : (runProg 6 (evenMask 217) (s2223158,get4 s2223158 0) p2223158).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1474 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  intro h58 h90 h106 h108 h123 h127
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u44 := (R u108 Z2223 108)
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
  have good : Claims4 f s2223158 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z2942 121),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z935,Z3886,Z935,Z935⟩,Z1593,(R u106 Z2360 106)⟩,⟨⟨(R u71 Z310 71),Z3276,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1089 70),Z3964,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1760,(R u121 Z2528 121)⟩,⟨⟨(R u108 Z562 108),Z3470,(R u108 Z562 108),(R u108 Z562 108)⟩,⟨Z1322,(R Z4031 u127 127),Z1322,Z1322⟩,(R u70 Z1944 70),Z2682⟩,⟨⟨Z735,Z3718,Z735,Z735⟩,⟨Z1460,Z4100,Z1460,Z1460⟩,(R u108 (R u106 Z2156 106) 108),Z2794⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u108 Z3097 108),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z974,Z3911,Z974,Z974⟩,Z1624,Z2387⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3309,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u7 Z1124 7),Z3980,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1805,(R Z2589 u122 122)⟩,⟨⟨Z612,Z3545,Z612,Z612⟩,⟨Z1375,(R Z4048 u90 90),Z1375,Z1375⟩,(R u7 Z1978 7),Z2699⟩,⟨⟨Z784,Z3759,Z784,Z784⟩,⟨Z1484,Z4127,Z1484,Z1484⟩,(R u108 (R u106 Z2253 106) 108),Z2817⟩⟩,⟨⟨⟨Z161,Z3188,Z161,Z161⟩,⟨Z1003,Z3929,Z1003,Z1003⟩,(R (R Z1661 u41 41) u49 49),Z2413⟩,⟨⟨(R Z468 u90 90),Z3339,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨Z1167,Z3998,Z1167,Z1167⟩,Z1869,(R Z2644 u123 123)⟩,⟨⟨(R u6 Z651 6),Z3594,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1391,Z4065,Z1391,Z1391⟩,Z2022,Z2745⟩,⟨⟨Z840,Z3809,Z840,Z840⟩,⟨Z1523,Z4143,Z1523,Z1523⟩,Z2276,(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3234 u59 59) u61 61),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1045,Z3946,Z1045,Z1045⟩,Z1725,(R Z2461 u44 44)⟩,⟨⟨Z513,Z3422,Z513,Z513⟩,⟨Z1204,(R Z4014 u127 127),Z1204,Z1204⟩,(R Z1904 u69 69),Z2660⟩,⟨⟨(R u7 Z694 7),Z3641,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1423 u90 90),Z4083,(R Z1423 u90 90),(R Z1423 u90 90)⟩,Z2062,Z2766⟩,⟨⟨Z902,Z3860,Z902,Z902⟩,⟨Z1550,Z4159,Z1550,Z1550⟩,Z2324,Z2890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u58 (R u57 Z2947 57) 58),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z945,Z3899,Z945,Z945⟩,Z1603,Z2365⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3281,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1097 70),Z3968,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1775,Z2537⟩,⟨⟨Z580,Z3500,Z580,Z580⟩,⟨(R (R Z1346 u25 25) u59 59),Z4035,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u70 Z1950 70),Z2686⟩,⟨⟨Z749,Z3724,Z749,Z749⟩,⟨Z1468,Z4105,Z1468,Z1468⟩,Z2170,Z2803⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u121 Z3137 121),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z978,Z3915,Z978,Z978⟩,Z1628,Z2392⟩,⟨⟨(R u65 Z405 65),Z3317,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1139 71),(R Z3984 u90 90),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1824 u44 44),Z2594⟩,⟨⟨Z619,Z3564,Z619,Z619⟩,⟨Z1379,(R Z4053 u90 90),Z1379,Z1379⟩,(R u71 Z1993 71),Z2710⟩,⟨⟨Z792,Z3763,Z792,Z792⟩,⟨Z1491,(R Z4131 u127 127),Z1491,Z1491⟩,(R u108 Z2259 108),Z2821⟩⟩,⟨⟨⟨Z190,Z3198,Z190,Z190⟩,⟨Z1013,Z3933,Z1013,Z1013⟩,(R u65 Z1679 65),(R Z2429 u127 127)⟩,⟨⟨Z478,Z3373,Z478,Z478⟩,⟨Z1174,Z4002,Z1174,Z1174⟩,Z1881,Z2648⟩,⟨⟨(R u70 Z667 70),Z3611,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1395,Z4070,Z1395,Z1395⟩,Z2033,Z2750⟩,⟨⟨Z860,Z3826,Z860,Z860⟩,⟨(R Z1532 u90 90),Z4147,(R Z1532 u90 90),(R Z1532 u90 90)⟩,(R (R Z2297 u41 41) u61 61),Z2871⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3264,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1054 u69 69),Z3950,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u106 Z1733 106),Z2469⟩,⟨⟨Z522,Z3432,Z522,Z522⟩,⟨Z1213,Z4018,Z1213,Z1213⟩,(R u6 Z1914 6),Z2664⟩,⟨⟨(R u7 Z703 7),Z3652,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1428,Z4087,Z1428,Z1428⟩,(R u121 (R u106 Z2098 106) 121),Z2781⟩,⟨⟨Z911,Z3864,Z911,Z911⟩,⟨Z1562,Z4163,Z1562,Z1562⟩,Z2328,Z2902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u58 (R u57 Z2953 57) 58),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z950,Z3903,Z950,Z950⟩,Z1610,Z2369⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3301,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1103 70),Z3972,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1784,Z2570⟩,⟨⟨Z592,Z3508,Z592,Z592⟩,⟨Z1354,Z4040,Z1354,Z1354⟩,(R u7 Z1962 7),Z2690⟩,⟨⟨Z758,Z3739,Z758,Z758⟩,⟨Z1476,Z4109,Z1476,Z1476⟩,(R (R Z2195 u44 44) u59 59),Z2808⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z3150 121),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z988,Z3921,Z988,Z988⟩,Z1636,Z2396⟩,⟨⟨(R u65 Z412 65),Z3321,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1148 71),Z3988,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u108 Z1836 108),(R Z2619 u59 59)⟩,⟨⟨(R Z628 u69 69),Z3574,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1383,(R Z4057 u90 90),Z1383,Z1383⟩,(R u71 Z2000 71),(R Z2724 u61 61)⟩,⟨⟨(R u65 Z824 65),Z3787,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1502,Z4135,Z1502,Z1502⟩,(R u108 (R u106 Z2263 106) 108),Z2835⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z3205 u122 122),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z1027 u5 5),(R Z3937 u127 127),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1687,(R Z2434 u127 127)⟩,⟨⟨Z487,Z3380,Z487,Z487⟩,⟨Z1184,Z4006,Z1184,Z1184⟩,Z1889,Z2652⟩,⟨⟨(R u70 Z674 70),Z3616,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1409,Z4074,Z1409,Z1409⟩,Z2045,Z2754⟩,⟨⟨Z884,Z3830,Z884,Z884⟩,⟨Z1538,Z4151,Z1538,Z1538⟩,Z2305,Z2881⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3268,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1060 6),Z3954,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1747,(R u108 Z2479 108)⟩,⟨⟨Z528,Z3437,Z528,Z528⟩,⟨(R u121 Z1258 121),Z4023,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u6 Z1921 6),Z2674⟩,⟨⟨(R u71 Z717 71),Z3658,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R (R Z1450 u25 25) u61 61),Z4092,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,(R u121 Z2106 121),Z2785⟩,⟨⟨Z921,Z3876,Z921,Z921⟩,⟨Z1571,(R Z4167 u127 127),Z1571,Z1571⟩,Z2333,Z2907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u58 Z3067 58),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z960,(R Z3907 u90 90),Z960,Z960⟩,Z1616,Z2379⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3305,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1116 7),Z3976,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1795,Z2580⟩,⟨⟨(R Z602 u5 5),Z3514,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1371 u123 123),Z4044,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u7 Z1971 7),Z2694⟩,⟨⟨Z771,Z3749,Z771,Z771⟩,⟨Z1480,Z4123,Z1480,Z1480⟩,(R Z2222 u123 123),Z2812⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3178,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z999,Z3925,Z999,Z999⟩,Z1640,Z2404⟩,⟨⟨Z433,Z3331,Z433,Z433⟩,⟨(R u71 Z1155 71),Z3992,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1848,Z2627⟩,⟨⟨(R u6 Z642 6),Z3579,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1387,(R Z4061 u90 90),Z1387,Z1387⟩,Z2005,Z2730⟩,⟨⟨(R u65 Z832 65),Z3801,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1511,(R Z4139 u127 127),Z1511,Z1511⟩,(R u108 Z2267 108),Z2844⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3210 u122 122),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1037,Z3942,Z1037,Z1037⟩,(R Z1718 u42 42),(R Z2456 u44 44)⟩,⟨⟨Z500,Z3386,Z500,Z500⟩,⟨Z1196,Z4010,Z1196,Z1196⟩,(R Z1900 u69 69),Z2656⟩,⟨⟨Z682,Z3620,Z682,Z682⟩,⟨Z1419,Z4078,Z1419,Z1419⟩,Z2054,Z2758⟩,⟨⟨(R Z897 u90 90),Z3849,(R Z897 u90 90),(R Z897 u90 90)⟩,⟨Z1543,Z4155,Z1543,Z1543⟩,Z2313,Z2885⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3272,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1073 6),Z3960,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1752,(R u121 Z2519 121)⟩,⟨⟨(R Z551 u44 44),Z3445,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1286,Z4027,Z1286,Z1286⟩,(R u70 Z1935 70),Z2678⟩,⟨⟨(R u71 Z727 71),Z3670,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1455,Z4096,Z1455,Z1455⟩,(R u108 (R u106 Z2145 106) 108),Z2790⟩,⟨⟨Z928,Z3882,Z928,Z928⟩,(R Z1584 u127 127),(R u106 Z2356 106),Z2911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z2943 121),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z937,Z3895,Z937,Z937⟩,Z1595,(R u106 Z2361 106)⟩,⟨⟨(R u71 Z311 71),Z3278,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1091 70),Z3965,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1763,(R u121 Z2529 121)⟩,⟨⟨(R u108 Z568 108),Z3472,(R u108 Z568 108),(R u108 Z568 108)⟩,⟨Z1328,(R Z4032 u90 90),Z1328,Z1328⟩,(R u70 Z1946 70),Z2683⟩,⟨⟨Z739,Z3719,Z739,Z739⟩,⟨Z1462,(R Z4101 u127 127),Z1462,Z1462⟩,(R u108 (R u106 Z2158 106) 108),Z2796⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u108 Z3098 108),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z975,Z3912,Z975,Z975⟩,Z1625,Z2388⟩,⟨⟨(R u65 Z396 65),Z3310,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1127 7),Z3981,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1820 u44 44),(R Z2591 u122 122)⟩,⟨⟨Z613,Z3546,Z613,Z613⟩,⟨Z1376,(R Z4049 u90 90),Z1376,Z1376⟩,Z1979,Z2700⟩,⟨⟨Z787,Z3760,Z787,Z787⟩,⟨Z1485,Z4128,Z1485,Z1485⟩,(R u108 Z2254 108),Z2818⟩⟩,⟨⟨⟨Z162,Z3192,Z162,Z162⟩,⟨Z1004,Z3930,Z1004,Z1004⟩,(R u65 Z1670 65),Z2415⟩,⟨⟨Z474,Z3341,Z474,Z474⟩,⟨Z1168,Z3999,Z1168,Z1168⟩,(R Z1874 u5 5),(R Z2645 u123 123)⟩,⟨⟨Z656,Z3595,Z656,Z656⟩,⟨Z1392,Z4067,Z1392,Z1392⟩,Z2023,Z2747⟩,⟨⟨Z845,Z3816,Z845,Z845⟩,⟨(R Z1528 u90 90),Z4144,(R Z1528 u90 90),(R Z1528 u90 90)⟩,Z2278,(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3235 u61 61),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1048,(R Z3947 u90 90),Z1048,Z1048⟩,(R u106 Z1727 106),Z2465⟩,⟨⟨Z516,Z3424,Z516,Z516⟩,⟨Z1207,Z4015,Z1207,Z1207⟩,Z1905,Z2661⟩,⟨⟨(R u7 Z695 7),Z3642,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1424 u90 90),Z4084,(R Z1424 u90 90),(R Z1424 u90 90)⟩,Z2063,Z2778⟩,⟨⟨Z903,Z3861,Z903,Z903⟩,⟨Z1553,Z4160,Z1553,Z1553⟩,Z2325,Z2894⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u58 (R u57 Z2948 57) 58),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z947,Z3900,Z947,Z947⟩,Z1604,(R u106 Z2366 106)⟩,⟨⟨Z315,Z3282,Z315,Z315⟩,⟨(R u70 Z1099 70),Z3969,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1778,Z2541⟩,⟨⟨Z583,Z3501,Z583,Z583⟩,⟨(R (R Z1348 u25 25) u59 59),Z4036,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u70 Z1951 70),Z2687⟩,⟨⟨Z751,Z3733,Z751,Z751⟩,⟨Z1471,Z4106,Z1471,Z1471⟩,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2805⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u121 Z3138 121),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z979,Z3916,Z979,Z979⟩,Z1629,Z2393⟩,⟨⟨(R u65 Z408 65),Z3318,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1142 71),Z3985,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1825 u44 44),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z622,Z3566,Z622,Z622⟩,⟨Z1380,(R Z4054 u90 90),Z1380,Z1380⟩,(R u71 Z1994 71),Z2716⟩,⟨⟨(R u1 Z795 1),Z3764,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1492,Z4132,Z1492,Z1492⟩,(R u108 (R u106 Z2260 106) 108),Z2823⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3199,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1019,Z3934,Z1019,Z1019⟩,(R u65 Z1681 65),(R Z2431 u127 127)⟩,⟨⟨Z480,Z3375,Z480,Z480⟩,⟨Z1176,Z4003,Z1176,Z1176⟩,Z1883,Z2649⟩,⟨⟨(R u70 Z668 70),Z3613,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1406,Z4071,Z1406,Z1406⟩,Z2034,Z2751⟩,⟨⟨Z870,Z3827,Z870,Z870⟩,⟨(R Z1533 u90 90),Z4148,(R Z1533 u90 90),(R Z1533 u90 90)⟩,(R (R Z2299 u41 41) u61 61),Z2875⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3265,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1055 u69 69),Z3951,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u106 Z1736 106),(R u108 Z2472 108)⟩,⟨⟨Z524,Z3433,Z524,Z524⟩,⟨Z1215,Z4019,Z1215,Z1215⟩,(R u6 Z1915 6),Z2665⟩,⟨⟨(R u7 Z704 7),Z3653,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1431,Z4088,Z1431,Z1431⟩,(R u121 (R u106 Z2100 106) 121),Z2782⟩,⟨⟨Z913,Z3866,Z913,Z913⟩,⟨Z1563,(R Z4164 u127 127),Z1563,Z1563⟩,Z2329,Z2903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u58 (R u57 Z2955 57) 58),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z951,Z3904,Z951,Z951⟩,Z1612,Z2371⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3302,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1105,Z3973,Z1105,Z1105⟩,Z1786,Z2573⟩,⟨⟨Z596,Z3509,Z596,Z596⟩,⟨Z1356,Z4041,Z1356,Z1356⟩,(R u7 Z1965 7),Z2691⟩,⟨⟨Z760,Z3741,Z760,Z760⟩,⟨Z1477,Z4110,Z1477,Z1477⟩,(R (R Z2196 u41 41) u59 59),Z2809⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3155 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z989,Z3922,Z989,Z989⟩,Z1637,Z2398⟩,⟨⟨Z417,Z3322,Z417,Z417⟩,⟨(R u71 Z1150 71),Z3989,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u108 Z1839 108),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R Z631 u69 69),Z3575,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1384,(R Z4058 u90 90),Z1384,Z1384⟩,(R u71 Z2002 71),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u65 Z826 65),Z3789,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1506,Z4136,Z1506,Z1506⟩,(R u108 (R u106 Z2264 106) 108),Z2836⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z3206 u122 122),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1032,(R Z3938 u127 127),Z1032,Z1032⟩,Z1693,Z2435⟩,⟨⟨Z490,Z3382,Z490,Z490⟩,⟨Z1187,Z4007,Z1187,Z1187⟩,Z1890,Z2653⟩,⟨⟨(R u70 Z676 70),Z3617,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1410,Z4075,Z1410,Z1410⟩,Z2048,Z2755⟩,⟨⟨(R Z892 u90 90),Z3831,(R Z892 u90 90),(R Z892 u90 90)⟩,⟨Z1539,(R Z4152 u127 127),Z1539,Z1539⟩,Z2306,Z2882⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3269,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1067 6),Z3955,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1748,(R u108 Z2480 108)⟩,⟨⟨Z529,Z3439,Z529,Z529⟩,⟨(R u121 Z1260 121),Z4024,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1923 6),Z2675⟩,⟨⟨(R u71 Z720 71),Z3660,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R (R Z1451 u25 25) u61 61),Z4093,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,(R u121 Z2107 121),Z2786⟩,⟨⟨Z924,Z3878,Z924,Z924⟩,Z1572,Z2343,Z2908⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3077 u44 44) u59 59),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z964,(R Z3908 u90 90),Z964,Z964⟩,Z1617,Z2382⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3306,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1118 7),(R Z3977 u127 127),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1796,Z2583⟩,⟨⟨Z607,Z3515,Z607,Z607⟩,⟨(R Z1372 u123 123),Z4045,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u7 Z1973 7),Z2696⟩,⟨⟨Z775,Z3756,Z775,Z775⟩,⟨Z1481,Z4124,Z1481,Z1481⟩,(R u108 (R u106 Z2250 106) 108),Z2813⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3182 u61 61),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1000,Z3926,Z1000,Z1000⟩,(R u1 Z1644 1),Z2409⟩,⟨⟨(R u106 Z451 106),Z3333,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u71 Z1156 71),Z3995,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1852,Z2639⟩,⟨⟨(R u6 Z647 6),Z3589,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1388,(R (R Z4062 u90 90) u127 127),Z1388,Z1388⟩,Z2011,Z2736⟩,⟨⟨(R u65 Z834 65),Z3803,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1516,Z4140,Z1516,Z1516⟩,(R u108 Z2268 108),Z2845⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3231,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1039,Z3943,Z1039,Z1039⟩,(R u106 Z1721 106),(R Z2458 u44 44)⟩,⟨⟨Z503,Z3388,Z503,Z503⟩,⟨Z1198,Z4011,Z1198,Z1198⟩,(R Z1901 u69 69),Z2657⟩,⟨⟨Z686,Z3625,Z686,Z686⟩,⟨Z1420,Z4080,Z1420,Z1420⟩,Z2059,Z2761⟩,⟨⟨Z898,Z3854,Z898,Z898⟩,⟨Z1544,Z4156,Z1544,Z1544⟩,Z2317,Z2886⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3273,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1074 6),Z3961,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1754,(R u121 Z2522 121)⟩,⟨⟨(R Z552 u44 44),Z3446,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u58 Z1287 58),Z4028,(R u58 Z1287 58),(R u58 Z1287 58)⟩,(R u70 Z1938 70),Z2679⟩,⟨⟨(R u71 Z729 71),Z3686,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1456,Z4097,Z1456,Z1456⟩,(R u106 Z2148 106),Z2791⟩,⟨⟨Z929,Z3883,Z929,Z929⟩,(R Z1585 u127 127),Z2357,(R u121 Z2939 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u121 Z2944 121),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z939,Z3896,Z939,Z939⟩,Z1599,(R u106 Z2362 106)⟩,⟨⟨(R u71 Z312 71),Z3279,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1093 70),Z3966,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1772,(R u121 Z2531 121)⟩,⟨⟨(R u108 Z573 108),Z3495,(R u108 Z573 108),(R u108 Z573 108)⟩,⟨(R (R Z1344 u25 25) u59 59),Z4033,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u70 Z1947 70),Z2684⟩,⟨⟨Z745,Z3721,Z745,Z745⟩,⟨Z1465,Z4103,Z1465,Z1465⟩,(R u106 Z2161 106),Z2797⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3100 u122 122) u123 123),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z976,Z3913,Z976,Z976⟩,Z1626,Z2389⟩,⟨⟨(R u65 Z399 65),(R Z3314 u127 127),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1129 7),Z3982,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1821 u44 44),(R Z2592 u122 122)⟩,⟨⟨Z616,Z3550,Z616,Z616⟩,⟨Z1377,(R Z4050 u90 90),Z1377,Z1377⟩,(R u71 Z1988 71),Z2703⟩,⟨⟨Z790,Z3761,Z790,Z790⟩,⟨Z1487,Z4129,Z1487,Z1487⟩,(R u108 Z2255 108),Z2819⟩⟩,⟨⟨⟨Z188,Z3193,Z188,Z188⟩,⟨Z1006,Z3931,Z1006,Z1006⟩,(R u65 Z1673 65),Z2419⟩,⟨⟨Z475,Z3351,Z475,Z475⟩,⟨Z1170,Z4000,Z1170,Z1170⟩,(R Z1875 u5 5),(R Z2646 u123 123)⟩,⟨⟨(R u70 Z661 70),Z3596,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1393,Z4068,Z1393,Z1393⟩,Z2025,Z2748⟩,⟨⟨Z847,Z3817,Z847,Z847⟩,⟨(R Z1529 u90 90),Z4145,(R Z1529 u90 90),(R Z1529 u90 90)⟩,Z2285,(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3236 u59 59),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1051 u69 69),(R Z3948 u90 90),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u106 Z1730 106),(R u108 Z2466 108)⟩,⟨⟨Z519,Z3425,Z519,Z519⟩,⟨Z1210,(R Z4016 u90 90),Z1210,Z1210⟩,(R u6 Z1909 6),Z2662⟩,⟨⟨(R u7 Z697 7),Z3645,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1425 u90 90),Z4085,(R Z1425 u90 90),(R Z1425 u90 90)⟩,(R u121 (R u106 Z2093 106) 121),Z2779⟩,⟨⟨Z905,Z3862,Z905,Z905⟩,⟨Z1555,(R Z4161 u127 127),Z1555,Z1555⟩,Z2326,Z2900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u58 (R u57 Z2950 57) 58),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z948,Z3901,Z948,Z948⟩,Z1607,(R u106 Z2367 106)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3283,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1100 70),Z3970,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1780,Z2560⟩,⟨⟨Z584,Z3503,Z584,Z584⟩,⟨Z1350,Z4038,Z1350,Z1350⟩,Z1952,Z2688⟩,⟨⟨Z752,Z3735,Z752,Z752⟩,⟨Z1474,Z4107,Z1474,Z1474⟩,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2806⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u121 Z3148 121),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z980,Z3919,Z980,Z980⟩,Z1634,Z2394⟩,⟨⟨(R u65 Z409 65),Z3319,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1144 71),Z3986,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u108 Z1827 108),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z625,Z3569,Z625,Z625⟩,⟨Z1381,(R Z4055 u90 90),Z1381,Z1381⟩,(R u71 Z1997 71),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R u1 Z804 1),Z3784,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1493,Z4133,Z1493,Z1493⟩,(R u108 (R u106 Z2261 106) 108),Z2824⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3200,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1022,Z3935,Z1022,Z1022⟩,(R u65 Z1682 65),(R Z2432 u127 127)⟩,⟨⟨Z481,Z3376,Z481,Z481⟩,⟨Z1178,Z4004,Z1178,Z1178⟩,Z1884,Z2650⟩,⟨⟨(R u70 Z670 70),Z3614,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1407,Z4072,Z1407,Z1407⟩,Z2035,Z2752⟩,⟨⟨Z875,Z3828,Z875,Z875⟩,⟨Z1534,Z4149,Z1534,Z1534⟩,(R Z2300 u61 61),Z2878⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3266,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1056 u69 69),Z3952,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1742,Z2476⟩,⟨⟨Z525,Z3434,Z525,Z525⟩,⟨(R u121 Z1255 121),Z4020,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u6 Z1918 6),Z2666⟩,⟨⟨(R u7 Z706 7),Z3654,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1436,(R Z4089 u127 127),Z1436,Z1436⟩,(R u121 Z2102 121),Z2783⟩,⟨⟨Z916,Z3868,Z916,Z916⟩,⟨Z1565,Z4165,Z1565,Z1565⟩,Z2331,Z2904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u58 (R Z2972 u42 42) 58),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z957,Z3905,Z957,Z957⟩,Z1613,(R u106 Z2372 106)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3303,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1110,Z3974,Z1110,Z1110⟩,Z1789,Z2574⟩,⟨⟨Z599,Z3510,Z599,Z599⟩,⟨Z1365,Z4042,Z1365,Z1365⟩,(R u7 Z1967 7),Z2692⟩,⟨⟨Z763,Z3742,Z763,Z763⟩,⟨Z1478,Z4111,Z1478,Z1478⟩,(R u108 Z2201 108),Z2810⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3158,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z991,Z3923,Z991,Z991⟩,Z1638,Z2399⟩,⟨⟨Z421,Z3324,Z421,Z421⟩,⟨(R u71 Z1152 71),Z3990,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u108 Z1840 108),Z2624⟩,⟨⟨Z633,Z3577,Z633,Z633⟩,⟨Z1385,(R Z4059 u90 90),Z1385,Z1385⟩,(R u71 Z2003 71),Z2728⟩,⟨⟨(R u65 Z828 65),Z3791,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1509,Z4137,Z1509,Z1509⟩,(R u108 (R u106 Z2265 106) 108),Z2838⟩⟩,⟨⟨⟨(R u6 Z260 6),(R Z3207 u122 122),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1034,Z3940,Z1034,Z1034⟩,Z1696,Z2445⟩,⟨⟨Z493,Z3384,Z493,Z493⟩,⟨Z1189,Z4008,Z1189,Z1189⟩,Z1892,Z2654⟩,⟨⟨(R u70 Z677 70),Z3618,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1411,(R Z4076 u127 127),Z1411,Z1411⟩,Z2049,Z2756⟩,⟨⟨(R Z895 u90 90),Z3832,(R Z895 u90 90),(R Z895 u90 90)⟩,⟨Z1540,Z4153,Z1540,Z1540⟩,Z2307,Z2883⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3270,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1069 6),Z3956,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1749,Z2485⟩,⟨⟨Z532,Z3441,Z532,Z532⟩,⟨(R u121 Z1261 121),Z4025,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1924 6),Z2676⟩,⟨⟨(R u71 Z723 71),Z3661,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R (R Z1453 u25 25) u61 61),Z4094,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,(R u121 Z2109 121),Z2787⟩,⟨⟨Z925,Z3880,Z925,Z925⟩,(R Z1582 u127 127),Z2345,Z2909⟩⟩⟩,⟨⟨⟨⟨Z35,(R u108 Z3095 108),Z35,Z35⟩,⟨Z972,Z3909,Z972,Z972⟩,Z1622,Z2383⟩,⟨⟨Z368,Z3307,Z368,Z368⟩,⟨(R u7 Z1120 7),(R Z3978 u127 127),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1797,Z2586⟩,⟨⟨Z609,Z3519,Z609,Z609⟩,⟨(R Z1373 u123 123),Z4046,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1976 7),Z2697⟩,⟨⟨Z777,Z3757,Z777,Z777⟩,⟨Z1482,Z4125,Z1482,Z1482⟩,(R u108 (R u106 Z2251 106) 108),Z2814⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3186,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1001,Z3927,Z1001,Z1001⟩,(R u1 Z1647 1),Z2410⟩,⟨⟨(R u106 Z454 106),Z3335,(R u106 Z454 106),(R u106 Z454 106)⟩,⟨Z1158,Z3996,Z1158,Z1158⟩,Z1860,(R Z2641 u123 123)⟩,⟨⟨(R u6 Z648 6),Z3591,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1389,Z4063,Z1389,Z1389⟩,Z2016,Z2739⟩,⟨⟨(R u65 Z835 65),Z3805,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1517,Z4141,Z1517,Z1517⟩,(R u108 Z2269 108),(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3232 u59 59) u61 61),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1041,Z3944,Z1041,Z1041⟩,Z1722,Z2459⟩,⟨⟨Z510,Z3390,Z510,Z510⟩,⟨Z1200,Z4012,Z1200,Z1200⟩,(R Z1902 u69 69),Z2658⟩,⟨⟨(R u7 Z688 7),Z3632,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1421,Z4081,Z1421,Z1421⟩,Z2060,Z2764⟩,⟨⟨Z899,Z3858,Z899,Z899⟩,⟨Z1547,(R Z4157 u127 127),Z1547,Z1547⟩,Z2318,Z2887⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3274,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1076 6),Z3962,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1757,(R u121 Z2523 121)⟩,⟨⟨(R Z553 u44 44),Z3458,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u58 Z1289 58),Z4029,(R u58 Z1289 58),(R u58 Z1289 58)⟩,(R u70 Z1940 70),Z2680⟩,⟨⟨(R u71 Z730 71),Z3689,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1457,Z4098,Z1457,Z1457⟩,(R u106 Z2152 106),Z2792⟩,⟨⟨Z931,Z3884,Z931,Z931⟩,(R Z1586 u127 127),Z2358,(R u121 Z2940 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z942,Z3897,Z942,Z942⟩,Z1601,Z2363⟩,⟨⟨(R u71 Z313 71),Z3280,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1095 70),Z3967,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1773,(R u121 Z2532 121)⟩,⟨⟨Z574,Z3498,Z574,Z574⟩,⟨(R (R Z1345 u25 25) u59 59),Z4034,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u70 Z1949 70),Z2685⟩,⟨⟨Z746,Z3722,Z746,Z746⟩,⟨Z1466,Z4104,Z1466,Z1466⟩,(R (R u106 Z2168 106) u122 122),Z2802⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u121 Z3136 121),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z977,Z3914,Z977,Z977⟩,Z1627,Z2390⟩,⟨⟨(R u65 Z402 65),(R Z3315 u127 127),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1130 7),(R Z3983 u90 90),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1823 u44 44),(R Z2593 u122 122)⟩,⟨⟨Z618,Z3563,Z618,Z618⟩,⟨Z1378,(R Z4051 u90 90),Z1378,Z1378⟩,(R u71 Z1991 71),Z2704⟩,⟨⟨Z791,Z3762,Z791,Z791⟩,⟨Z1488,Z4130,Z1488,Z1488⟩,(R u108 Z2257 108),Z2820⟩⟩,⟨⟨⟨Z189,Z3194,Z189,Z189⟩,⟨Z1009,Z3932,Z1009,Z1009⟩,(R u65 Z1676 65),Z2421⟩,⟨⟨Z477,Z3372,Z477,Z477⟩,⟨Z1172,Z4001,Z1172,Z1172⟩,Z1880,Z2647⟩,⟨⟨(R u70 Z664 70),Z3602,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1394,Z4069,Z1394,Z1394⟩,Z2028,Z2749⟩,⟨⟨Z856,Z3823,Z856,Z856⟩,⟨(R Z1530 u90 90),(R Z4146 u127 127),(R Z1530 u90 90),(R Z1530 u90 90)⟩,Z2291,Z2859⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3237 u59 59) u61 61),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1053 u69 69),Z3949,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1731,(R u108 Z2467 108)⟩,⟨⟨Z521,Z3427,Z521,Z521⟩,⟨Z1212,Z4017,Z1212,Z1212⟩,(R u6 Z1912 6),Z2663⟩,⟨⟨(R u7 Z700 7),Z3651,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1427 u90 90),Z4086,(R Z1427 u90 90),(R Z1427 u90 90)⟩,(R u121 (R u106 Z2096 106) 121),Z2780⟩,⟨⟨Z907,Z3863,Z907,Z907⟩,⟨Z1561,Z4162,Z1561,Z1561⟩,Z2327,Z2901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u58 (R u57 Z2951 57) 58),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z949,Z3902,Z949,Z949⟩,Z1609,(R u106 Z2368 106)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3284,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1102 70),Z3971,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1783,(R u58 Z2561 58)⟩,⟨⟨Z590,Z3505,Z590,Z590⟩,⟨Z1353,Z4039,Z1353,Z1353⟩,Z1958,Z2689⟩,⟨⟨Z755,Z3737,Z755,Z755⟩,⟨Z1475,Z4108,Z1475,Z1475⟩,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2807⟩⟩,⟨⟨⟨Z88,(R u121 Z3149 121),Z88,Z88⟩,⟨Z981,Z3920,Z981,Z981⟩,Z1635,Z2395⟩,⟨⟨(R u65 Z411 65),Z3320,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1146 71),Z3987,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u108 Z1834 108),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R Z627 u69 69),Z3572,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1382,(R Z4056 u90 90),Z1382,Z1382⟩,(R u71 Z1999 71),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u65 Z821 65),Z3786,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1494,Z4134,Z1494,Z1494⟩,(R u108 (R u106 Z2262 106) 108),Z2833⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3204,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1025 u5 5),Z3936,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1685 65),(R Z2433 u127 127)⟩,⟨⟨Z484,Z3378,Z484,Z484⟩,⟨Z1181,Z4005,Z1181,Z1181⟩,Z1886,Z2651⟩,⟨⟨(R u70 Z673 70),Z3615,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1408,Z4073,Z1408,Z1408⟩,Z2038,Z2753⟩,⟨⟨Z878,Z3829,Z878,Z878⟩,⟨Z1535,Z4150,Z1535,Z1535⟩,(R (R Z2302 u41 41) u61 61),Z2880⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3267,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1057,Z3953,Z1057,Z1057⟩,Z1746,(R u108 Z2478 108)⟩,⟨⟨Z527,Z3436,Z527,Z527⟩,⟨(R u121 Z1257 121),Z4022,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u6 Z1920 6),Z2667⟩,⟨⟨(R u71 Z714 71),Z3656,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1442,Z4090,Z1442,Z1442⟩,(R u121 Z2104 121),Z2784⟩,⟨⟨Z919,Z3875,Z919,Z919⟩,⟨Z1566,(R Z4166 u127 127),Z1566,Z1566⟩,Z2332,Z2906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3052,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z958,Z3906,Z958,Z958⟩,Z1614,(R u106 Z2374 106)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3304,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1113 7),Z3975,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1794,Z2579⟩,⟨⟨(R Z601 u5 5),Z3512,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1370 u123 123),Z4043,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u7 Z1968 7),Z2693⟩,⟨⟨Z768,Z3746,Z768,Z768⟩,⟨Z1479,(R Z4112 u127 127),Z1479,Z1479⟩,(R u108 Z2203 108),Z2811⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u58 Z3177 58),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z998,Z3924,Z998,Z998⟩,Z1639,Z2401⟩,⟨⟨Z424,Z3328,Z424,Z424⟩,⟨(R u71 Z1153 71),Z3991,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u108 Z1842 108),Z2626⟩,⟨⟨(R u6 Z635 6),Z3578,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1386,(R Z4060 u90 90),Z1386,Z1386⟩,(R u71 Z2004 71),Z2729⟩,⟨⟨(R u65 Z830 65),Z3792,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1510,Z4138,Z1510,Z1510⟩,(R u108 Z2266 108),Z2839⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3209 u122 122),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1035,Z3941,Z1035,Z1035⟩,Z1705,Z2450⟩,⟨⟨Z495,Z3385,Z495,Z495⟩,⟨Z1194,Z4009,Z1194,Z1194⟩,Z1895,Z2655⟩,⟨⟨(R u70 Z679 70),Z3619,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1418,Z4077,Z1418,Z1418⟩,Z2051,Z2757⟩,⟨⟨(R Z896 u90 90),Z3848,(R Z896 u90 90),(R Z896 u90 90)⟩,⟨Z1541,Z4154,Z1541,Z1541⟩,Z2311,Z2884⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3271,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1071 6),Z3959,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1751,(R u121 Z2516 121)⟩,⟨⟨Z533,Z3443,Z533,Z533⟩,⟨(R Z1263 u90 90),Z4026,(R Z1263 u90 90),(R Z1263 u90 90)⟩,(R u6 Z1925 6),Z2677⟩,⟨⟨(R u71 Z726 71),Z3663,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R (R Z1454 u25 25) u61 61),Z4095,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,(R u108 (R u106 Z2144 106) 108),Z2788⟩,⟨⟨Z926,Z3881,Z926,Z926⟩,(R Z1583 u127 127),(R Z2354 u42 42),Z2910⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3096,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z973,Z3910,Z973,Z973⟩,Z1623,Z2385⟩,⟨⟨(R u1 Z379 1),Z3308,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1122 7),Z3979,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1799,(R Z2588 u122 122)⟩,⟨⟨Z610,Z3522,Z610,Z610⟩,⟨(R Z1374 u123 123),(R Z4047 u127 127),(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u7 Z1977 7),Z2698⟩,⟨⟨Z781,Z3758,Z781,Z781⟩,⟨Z1483,Z4126,Z1483,Z1483⟩,(R u108 (R u106 Z2252 106) 108),Z2815⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3187,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1002,Z3928,Z1002,Z1002⟩,(R u1 Z1653 1),Z2412⟩,⟨⟨(R u106 Z460 106),Z3337,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨Z1163,Z3997,Z1163,Z1163⟩,Z1866,(R Z2642 u123 123)⟩,⟨⟨(R u6 Z650 6),Z3593,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1390,Z4064,Z1390,Z1390⟩,Z2019,Z2742⟩,⟨⟨(R u65 Z837 65),Z3806,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1522,Z4142,Z1522,Z1522⟩,(R u108 Z2274 108),(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3233 u59 59) u61 61),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1043,Z3945,Z1043,Z1043⟩,(R u106 Z1724 106),(R Z2460 u44 44)⟩,⟨⟨Z512,Z3405,Z512,Z512⟩,⟨Z1202,(R Z4013 u127 127),Z1202,Z1202⟩,(R Z1903 u69 69),Z2659⟩,⟨⟨(R u7 Z691 7),Z3635,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1422 u90 90),Z4082,(R Z1422 u90 90),(R Z1422 u90 90)⟩,Z2061,Z2765⟩,⟨⟨Z900,Z3859,Z900,Z900⟩,⟨Z1549,Z4158,Z1549,Z1549⟩,Z2323,Z2889⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3275,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1077 6),Z3963,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1758,(R u121 Z2525 121)⟩,⟨⟨(R u108 Z560 108),Z3469,(R u108 Z560 108),(R u108 Z560 108)⟩,⟨(R Z1290 u25 25),Z4030,(R Z1290 u25 25),(R Z1290 u25 25)⟩,(R u70 Z1941 70),Z2681⟩,⟨⟨(R u71 Z732 71),Z3716,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1459,Z4099,Z1459,Z1459⟩,(R u108 (R u106 Z2154 106) 108),Z2793⟩,⟨⟨Z933,Z3885,Z933,Z933⟩,Z1587,Z2359,(R u121 Z2941 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223158 ok2223158)
