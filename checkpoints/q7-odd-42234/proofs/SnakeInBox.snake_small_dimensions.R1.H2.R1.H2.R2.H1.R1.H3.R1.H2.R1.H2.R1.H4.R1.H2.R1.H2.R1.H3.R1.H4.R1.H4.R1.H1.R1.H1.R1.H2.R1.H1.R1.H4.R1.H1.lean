import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2223197 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 139104396091597) (lf 548899) (lf 548899)) (node (lf 11611185315) (lf 3342661) (lf 11611185315) (lf 11611185315)) (node (lf 12953559227) (lf 123158187999296) (lf 12953559227) (lf 12953559227)) (lf 12617996333166656798742)) (node (node (lf 1302663) (lf 8892402629997261095088) (lf 1302663) (lf 1302663)) (node (lf 96218878664867) (lf 3482023) (lf 96218878664867) (lf 96218878664867)) (lf 141300197744801) (lf 53332555817037)) (node (node (lf 31338296188951) (lf 70927023841393) (lf 31338296188951) (lf 31338296188951)) (node (lf 62126769446953) (lf 16912523388) (lf 62126769446953) (lf 62126769446953)) (lf 40136939708425) (lf 106390194929469984315408416)) (node (node (lf 1302559) (lf 3162391) (lf 1302559) (lf 1302559)) (node (lf 35737953558569) (lf 16107315312) (lf 35737953558569) (lf 35737953558569)) (lf 15906513101) (lf 66527500738601))) (node (node (node (lf 565253) (lf 69826572574767) (lf 565253) (lf 565253)) (node (lf 100616656707747) (lf 3342673) (lf 100616656707747) (lf 100616656707747)) (node (lf 9298023808194401632412) (lf 138551887888456) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 48934106505241)) (node (node (lf 1204243) (lf 13872528070709319761976) (lf 1204243) (lf 1204243)) (node (lf 3288703019) (lf 3187075) (lf 3288703019) (lf 3288703019)) (lf 4765294659) (lf 16980386013)) (node (node (lf 6789122479188201341064) (lf 70926621089857) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8855234388183685070992) (lf 12886007872) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128107132035269) (lf 9445746397715736690848)) (node (node (lf 12819095703) (lf 3277089) (lf 12819095703) (lf 12819095703)) (node (lf 106115288719513) (lf 126454038577176) (lf 106115288719513) (lf 106115288719513)) (lf 14027448519) (lf 1117024664621465800))) (node (node (node (lf 79790579942186610048679940) (lf 1080995317913796814) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727649128457) (lf 3318163) (lf 57727649128457) (lf 57727649128457)) (node (lf 96111964126363120197550110) (lf 136354072559706) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 15101272265)) (node (node (lf 10537345173) (lf 1135045110511911098) (lf 10537345173) (lf 10537345173)) (node (lf 12684992677) (lf 1187845) (lf 12684992677) (lf 12684992677)) (lf 13490495683) (lf 69825498701855)) (node (node (lf 102814874558611) (lf 3162371) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685041829) (lf 16107233392) (lf 12685041829) (lf 12685041829)) (lf 12175328519692063694914) (lf 1612349146718330918)) (node (node (lf 123708011454623) (lf 3326251) (lf 123708011454623) (lf 123708011454623)) (node (lf 1531963) (lf 131952670539816) (lf 1531963) (lf 1531963)) (lf 62128917192777) (lf 131407546245291))) (node (node (node (lf 1679505) (lf 141303419363565) (lf 1679505) (lf 1679505)) (node (lf 128104447385737) (lf 3457383) (lf 128104447385737) (lf 128104447385737)) (node (lf 35738221944865) (lf 128658296356966) (lf 35738221944865) (lf 35738221944865)) (lf 1558297154291458074)) (node (node (lf 87421443301523) (lf 139104127525053) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040468655) (lf 14362386518) (lf 16040468655) (lf 16040468655)) (lf 118210990497987) (lf 122610245099679)) (node (node (lf 4093911069) (lf 3195149) (lf 4093911069) (lf 4093911069)) (node (lf 1396149973103861782) (lf 12886089792) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 1679437) (lf 1071983720075411622)) (node (node (lf 12013838499) (lf 3522875) (lf 12013838499) (lf 12013838499)) (node (lf 105015911211163) (lf 12214845494) (lf 105015911211163) (lf 105015911211163)) (lf 8855446076609772716176) (lf 62129722712141)))) (node (node (node (node (lf 1597573) (lf 1080994218401956012) (lf 1597573) (lf 1597573)) (node (lf 25841275035683) (lf 3342663) (lf 25841275035683) (lf 25841275035683)) (node (lf 12685107373) (lf 131954281152576) (lf 12685107373) (lf 12685107373)) (lf 119311441649815)) (node (node (lf 1695903) (lf 2056419) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 3228021) (lf 129204227498147) (lf 129204227498147)) (lf 106115557105825) (lf 68725987057693)) (node (node (lf 84628054144109948558278664) (lf 70927023808609) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 91882494649641645356941328) (lf 1187847) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 57729259986953) (lf 123710025179345)) (node (node (lf 6375612447) (lf 3408153) (lf 6375612447) (lf 6375612447)) (node (lf 66524279136297) (lf 16912621692) (lf 66524279136297) (lf 66524279136297)) (lf 8707854109071898132676) (lf 62129453998121))) (node (node (node (lf 1613957) (lf 69826438324303) (lf 1613957) (lf 1613957)) (node (lf 127005875314855) (lf 3473751) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738356244511) (lf 14362116182) (lf 35738356244511) (lf 35738356244511)) (lf 66526963769369)) (node (node (lf 10134659219) (lf 136904835801273) (lf 10134659219) (lf 10134659219)) (node (lf 4094042157) (lf 3416479) (lf 4094042157) (lf 4094042157)) (lf 13356277955) (lf 16980353229)) (node (node (lf 7969822190145161560200) (lf 141304224751841) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1499315) (lf 14362402902) (lf 1499315) (lf 1499315)) (lf 8560262142083443769540) (lf 15504007331)) (node (node (lf 1318945) (lf 3227941) (lf 1318945) (lf 1318945)) (node (lf 136901614297241) (lf 138548666662936) (lf 136901614297241) (lf 136901614297241)) (lf 14966972619) (lf 1117024664621220008))) (node (node (node (lf 6198790635083801870468) (lf 1076488969238724782) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347826477860678582280) (lf 3440993) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 106115691372719) (lf 126458870415456) (lf 106115691372719) (lf 106115691372719)) (lf 14564270233)) (node (node (lf 1237015) (lf 8389500989) (lf 1237015) (lf 1237015)) (node (lf 1433647) (lf 10201636888) (lf 1433647) (lf 1433647)) (lf 1630279) (lf 69825364451407)) (node (node (lf 120407194820755) (lf 3227907) (lf 120407194820755) (lf 120407194820755)) (node (lf 12685090965) (lf 16912539772) (lf 12685090965) (lf 12685090965)) (lf 120410282221763) (lf 128108608643271)) (node (node (lf 123708011454617) (lf 3211569) (lf 123708011454617) (lf 123708011454617)) (node (lf 11584834534455803985946) (lf 102266795671606) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 132505178595533) (lf 131407411962027))) (node (node (node (lf 1417373) (lf 141303419363505) (lf 1417373) (lf 1417373)) (node (lf 8560081976655523119240) (lf 3391851) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 96718788228421268288241696) (lf 15436071014) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 138003676373211)) (node (node (lf 118208171548823) (lf 1139548160517701820) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819226791) (lf 15033475168) (lf 12819226791) (lf 12819226791)) (lf 127008023060679) (lf 1008928926440472734)) (node (node (lf 6241624093) (lf 3326221) (lf 6241624093) (lf 6241624093)) (node (lf 101717107957911) (lf 14362484822) (lf 101717107957911) (lf 101717107957911)) (lf 7315497035) (lf 57731273498697)) (node (node (lf 15235080355) (lf 3350935) (lf 15235080355) (lf 15235080355)) (node (lf 9224227824150620029098) (lf 119859250413626) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 14832672917) (lf 59930565189677)))) (node (node (node (node (lf 1335443) (lf 62129856929895) (lf 1335443) (lf 1335443)) (node (lf 56628003282983) (lf 3490121) (lf 56628003282983) (lf 56628003282983)) (node (lf 139100906021021) (lf 117661166649416) (lf 139100906021021) (lf 139100906021021)) (lf 118761685827734)) (node (node (lf 139273) (lf 1024121) (lf 139273) (lf 139273)) (node (lf 129205167055019) (lf 3252619) (lf 129205167055019) (lf 129205167055019)) (lf 141300197630113) (lf 123709890977997)) (node (node (lf 84628054252200188107194376) (lf 70927023611969) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 106114751783081) (lf 10201653272) (lf 106114751783081) (lf 106114751783081)) (lf 99135754527523827993837576) (lf 141302345474209)) (node (node (lf 86441664369572614550798358) (lf 3522841) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 66524816023577) (lf 100065759117336) (lf 66524816023577) (lf 66524816023577)) (lf 6376005711) (lf 132506789404841))) (node (node (node (lf 319495) (lf 110620845065368920025317422) (lf 319495) (lf 319495)) (node (lf 127005875364007) (lf 3391835) (lf 127005875364007) (lf 127005875364007)) (node (lf 69823350956087) (lf 136353804124246) (lf 69823350956087) (lf 69823350956087)) (lf 16711885015)) (node (node (lf 12013756563) (lf 136904768684216) (lf 12013756563) (lf 12013756563)) (node (lf 90673421238059478307651620) (lf 3408255) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 15235342531) (lf 53332690034775)) (node (node (lf 50031738724379) (lf 141304224555201) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550856883) (lf 15033491552) (lf 12550856883) (lf 12550856883)) (lf 8560262142083443753096) (lf 7315726437)) (node (node (lf 35736342732825) (lf 3424553) (lf 35736342732825) (lf 35736342732825)) (node (lf 12416524441) (lf 105564391079976) (lf 12416524441) (lf 12416524441)) (lf 16040845519) (lf 59930564976683))) (node (node (node (lf 368657) (lf 62129722499121) (lf 368657) (lf 368657)) (node (lf 92919941079177) (lf 3539297) (lf 92919941079177) (lf 92919941079177)) (node (lf 864796144299327662) (lf 138553498501216) (lf 864796144299327662) (lf 864796144299327662)) (lf 136904298930329)) (node (node (lf 30238650343447) (lf 141304224768221) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449485359) (lf 12214902838) (lf 7449485359) (lf 7449485359)) (lf 56630151028807) (lf 105784551419033653416149022)) (node (node (lf 981871590655615122) (lf 3449251) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103366442500244) (lf 10201735192) (lf 103366442500244) (lf 103366442500244)) (lf 129206509461699) (lf 128108608413863)) (node (node (lf 8265006124671490523280) (lf 3408183) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1414163272302936090) (lf 119858981978166) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 123709085556937) (lf 9224444023324234498218))) (node (node (node (lf 253969) (lf 141303419347121) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 3539307) (lf 1400875) (lf 1400875)) (node (lf 106115691421881) (lf 15704506474) (lf 106115691421881) (lf 106115691421881)) (lf 138003676356811)) (node (node (lf 118209782145171) (lf 1720445434923434078) (lf 118209782145171) (lf 118209782145171)) (node (lf 1450033) (lf 15436128358) (lf 1450033) (lf 1450033)) (lf 127008023109831) (lf 53332689952801)) (node (node (lf 14832345243) (lf 3260687) (lf 14832345243) (lf 14832345243)) (node (lf 105015642841239) (lf 15033573472) (lf 105015642841239) (lf 105015642841239)) (lf 6241755205) (lf 62129454243881)) (node (node (lf 1351717) (lf 3473729) (lf 1351717) (lf 1351717)) (node (lf 9224227823600260169882) (lf 128655343566906) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 14765555860) (lf 68727060930605)))) (node (node (node (node (lf 1089541) (lf 69826572574823) (lf 1089541) (lf 1089541)) (node (lf 56628540137507) (lf 3293515) (lf 56628540137507) (lf 56628540137507)) (node (lf 139101174472877) (lf 126457259802696) (lf 139101174472877) (lf 139101174472877)) (lf 53332287348809)) (node (node (lf 1187977) (lf 2039929) (lf 1187977) (lf 1187977)) (node (lf 1053944579064430763) (lf 3449251) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9445602264933595480224) (lf 14832853149)) (node (node (lf 119307817394327) (lf 70926889525345) (lf 119307817394327) (lf 119307817394327)) (node (lf 132503030833321) (lf 12214919222) (lf 132503030833321) (lf 132503030833321)) (lf 119310502125765) (lf 9445746397716005191888)) (node (node (lf 14966595743) (lf 3277083) (lf 14966595743) (lf 14966595743)) (node (lf 12416639145) (lf 117657945423896) (lf 12416639145) (lf 12416639145)) (lf 7449731147) (lf 136905372803273))) (node (node (node (lf 1368199) (lf 132507192058063) (lf 1368199) (lf 1368199)) (node (lf 8486322024707295297670) (lf 3178845) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 69823216705583) (lf 14630551642) (lf 69823216705583) (lf 69823216705583)) (lf 123709622509721)) (node (node (lf 1243008891927830532) (lf 16980598971) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 15906218155) (lf 3539327) (lf 15906218155) (lf 15906218155)) (lf 55530236715075) (lf 53332690001999)) (node (node (lf 10404224882845128286226) (lf 141303419248833) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12550824083) (lf 15436144742) (lf 12550824083) (lf 12550824083)) (lf 58829979607107) (lf 13134568226422339960868)) (node (node (lf 87045020344130017658339344) (lf 3162411) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 136902151184553) (lf 123156577386536) (lf 136902151184553) (lf 136902151184553)) (lf 62128917192783) (lf 1630362445917274154))) (node (node (node (lf 630829) (lf 111225344864161882050265136) (lf 630829) (lf 630829)) (node (lf 128104447402121) (lf 3539301) (lf 128104447402121) (lf 128104447402121)) (node (lf 860289795624386718) (lf 16107044964) (lf 860289795624386718) (lf 860289795624386718)) (lf 52233044189259)) (node (node (lf 47832446984211) (lf 139105067049149) (lf 47832446984211) (lf 47832446984211)) (node (lf 91277957943850287122169894) (lf 12885991488) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 98530627489893313900199942) (lf 123710025195679)) (node (node (lf 1286173) (lf 3383707) (lf 1286173) (lf 1286173)) (node (lf 1499191) (lf 12215001142) (lf 1499191) (lf 1499191)) (lf 1053955576194228418) (lf 1071984270166999238)) (node (node (lf 2886000675) (lf 3522871) (lf 2886000675) (lf 2886000675)) (node (lf 103916399648939) (lf 128655075131446) (lf 103916399648939) (lf 103916399648939)) (lf 8265082710607389065360) (lf 9224444022773874507946))) (node (node (node (lf 9961593105864873607174) (lf 132506789224625) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831894059) (lf 3375473) (lf 58827831894059) (lf 58827831894059)) (node (lf 106115691389105) (lf 138555109113976) (lf 106115691389105) (lf 106115691389105)) (lf 1126021967399051418)) (node (node (lf 7896026202252887867526) (lf 14093889002892771967038) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 62126769446959) (lf 16107217008) (lf 62126769446959) (lf 62126769446959)) (lf 8486466157489772093574) (lf 106389051217826615441096736)) (node (node (lf 12684861589) (lf 3490067) (lf 12684861589) (lf 12684861589)) (node (lf 828762948696850582) (lf 15436226662) (lf 828762948696850582) (lf 828762948696850582)) (lf 14832738507) (lf 66528037642341)) (node (node (lf 10773096719422698307588) (lf 3424579) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 68723839311931) (lf 12483280954) (lf 68723839311931) (lf 68723839311931)) (lf 52232641372183) (lf 132507057873101))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139104396091565) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11611218085) (lf 3162439) (lf 11611218085) (lf 11611218085)) (node (lf 106115557187757) (lf 12885721152) (lf 106115557187757) (lf 106115557187757)) (lf 1540282755446259734)) (node (node (lf 1433735) (lf 9445818464107209818288) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 3506545) (lf 102816082665643) (lf 102816082665643)) (lf 106115557171377) (lf 68725987057755)) (node (node (lf 48930482233367) (lf 70927023841377) (lf 48930482233367) (lf 48930482233367)) (node (lf 91880723694654925561987088) (lf 1032197) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 48933703852103) (lf 123710025212121)) (node (node (lf 2214846491) (lf 3227927) (lf 2214846491) (lf 2214846491)) (node (lf 35737953558553) (lf 16643981329) (lf 35737953558553) (lf 35737953558553)) (lf 14832738501) (lf 57731139051561))) (node (node (node (lf 1122437) (lf 69826438324327) (lf 1122437) (lf 1122437)) (node (lf 127004935774371) (lf 3359063) (lf 127004935774371) (lf 127004935774371)) (node (lf 1564735) (lf 13422805064) (lf 1564735) (lf 1564735)) (lf 66526426882073)) (node (node (lf 1543675923) (lf 141303956185305) (lf 1543675923) (lf 1543675923)) (node (lf 3020251173) (lf 3219847) (lf 3020251173) (lf 3020251173)) (lf 5033730115) (lf 15101304989)) (node (node (lf 7969714099905612644488) (lf 70926620958785) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8855301943827497320592) (lf 13422362631) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 114912455598217) (lf 9445746396616225063072)) (node (node (lf 14966579351) (lf 3457315) (lf 14966579351) (lf 14966579351)) (node (lf 136902151184567) (lf 128653061865496) (lf 136902151184567) (lf 136902151184567)) (lf 14966989007) (lf 1117024664621465768))) (node (node (node (lf 79791760533807327459983364) (lf 1080995317913796782) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 89464347826477860678582308) (lf 3342687) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 106115691405495) (lf 138553095848026) (lf 106115691405495) (lf 106115691405495)) (lf 16711950553)) (node (node (lf 10537345173) (lf 2072701) (lf 10537345173) (lf 10537345173)) (node (lf 15906218149) (lf 1089553) (lf 15906218149) (lf 15906218149)) (lf 13758931139) (lf 52232909938767)) (node (node (lf 120407060603027) (lf 3187075) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685041813) (lf 16643981319) (lf 12685041813) (lf 12685041813)) (lf 113813212455107) (lf 1612345848116068390)) (node (node (lf 106113677893785) (lf 3457325) (lf 106113677893785) (lf 106113677893785)) (node (lf 34638710399019) (lf 136350717116456) (lf 34638710399019) (lf 34638710399019)) (lf 101553310987325458780586000) (lf 130307900334283))) (node (node (node (lf 1286277) (lf 141303419363561) (lf 1286277) (lf 1286277)) (node (lf 128105521225897) (lf 3506535) (lf 128105521225897) (lf 128105521225897)) (node (lf 70922862469153) (lf 131956831289446) (lf 70922862469153) (lf 70922862469153)) (lf 12765570287955624935450)) (node (node (lf 100615582834835) (lf 1153060609606910172) (lf 100615582834835) (lf 100615582834835)) (node (lf 11745452199) (lf 14630469637) (lf 11745452199) (lf 11745452199)) (lf 127007083520195) (lf 1008928926708973774)) (node (node (lf 6241394717) (lf 3244301) (lf 6241394717) (lf 6241394717)) (node (lf 1396146674501730326) (lf 13422362641) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 5436448843) (lf 1908841)) (node (node (lf 15235063971) (lf 3277117) (lf 15235063971) (lf 15235063971)) (node (lf 102816351084699) (lf 105565599039546) (lf 102816351084699) (lf 102816351084699)) (lf 14832836805) (lf 62129722712109)))) (node (node (node (node (lf 1204359) (lf 1135037413930401964) (lf 1204359) (lf 1204359)) (node (lf 30239321546787) (lf 3375433) (lf 30239321546787) (lf 30239321546787)) (node (lf 12685107357) (lf 136352327729216) (lf 12685107357) (lf 12685107357)) (lf 122609976533143)) (node (node (lf 1695919) (lf 2056371) (lf 1695919) (lf 1695919)) (node (lf 129205167038635) (lf 3277173) (lf 129205167038635) (lf 129205167038635)) (lf 141300197728433) (lf 12839492372788972978204)) (node (node (lf 84628054252200188107210772) (lf 70927023808577) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 97318524526761) (lf 1105937) (lf 97318524526761) (lf 97318524526761)) (lf 99135754527527676485877828) (lf 141302345490649)) (node (node (lf 2080595991) (lf 3424537) (lf 2080595991) (lf 2080595991)) (node (lf 66524279136281) (lf 1032209) (lf 66524279136281) (lf 66524279136281)) (lf 1695823) (lf 66527500509225))) (node (node (node (lf 1105927) (lf 69826438324271) (lf 1105927) (lf 1105927)) (node (lf 100617059360931) (lf 3490135) (lf 100617059360931) (lf 100617059360931)) (node (lf 69823350956091) (lf 126458199326806) (lf 69823350956091) (lf 69823350956091)) (lf 66526426767385)) (node (node (lf 10403094675) (lf 140754200363224) (lf 10403094675) (lf 10403094675)) (node (lf 7315267629) (lf 3441021) (lf 7315267629) (lf 7315267629)) (lf 13624713411) (lf 16980353181)) (node (node (lf 1269787) (lf 141304224751809) (lf 1269787) (lf 1269787)) (node (lf 1532083) (lf 14630469639) (lf 1532083) (lf 1532083)) (lf 7969930299079227113608) (lf 15772442819)) (node (node (lf 35736342749209) (lf 3227943) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953526441) (lf 10201579544) (lf 12953526441) (lf 12953526441)) (lf 16040714443) (lf 1925227))) (node (node (node (lf 7379382255801213173892) (lf 1974385) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 89464347826477860678565896) (lf 3473761) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 106115691372703) (lf 128657893703776) (lf 106115691372703) (lf 106115691372703)) (lf 16711884953)) (node (node (lf 17044108140563) (lf 68726792364093) (lf 17044108140563) (lf 17044108140563)) (node (lf 3288719403) (lf 11274616837) (lf 3288719403) (lf 3288719403)) (lf 43435608825923) (lf 69825364451359)) (node (node (lf 120409073901723) (lf 3260675) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416491669) (lf 1032199) (lf 12416491669) (lf 12416491669)) (lf 129206375243971) (lf 128108608643239)) (node (node (lf 7084274890716363292816) (lf 3244337) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1414164371881812010) (lf 105565330604086) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 123709085573321) (lf 131407411765419))) (node (node (node (lf 1679517) (lf 141303419347177) (lf 1679517) (lf 1679517)) (node (lf 8560118005452542083208) (lf 3441003) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 96718788228421268288176160) (lf 131957099724906) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 122610379350171)) (node (node (lf 118209782161559) (lf 1153060608667254972) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040452263) (lf 819205) (lf 16040452263) (lf 16040452263)) (lf 118211393151171) (lf 1004422578034032798)) (node (node (lf 10805813403) (lf 3162383) (lf 10805813403) (lf 10805813403)) (node (lf 105015777091751) (lf 14630469649) (lf 105015777091751) (lf 105015777091751)) (lf 5436448837) (lf 57731273498665)) (node (node (lf 12013887651) (lf 3375425) (lf 12013887651) (lf 12013887651)) (node (lf 9224227824150620029082) (lf 123157785346106) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 14765719748) (lf 68727060930661)))) (node (node (node (node (lf 1597587) (lf 69826572574827) (lf 1597587) (lf 1597587)) (node (lf 56628540153895) (lf 3539273) (lf 56628540153895) (lf 56628540153895)) (node (lf 12953559213) (lf 119860189937736) (lf 12953559213) (lf 12953559213)) (lf 999917878962077846)) (node (node (lf 270353) (lf 991333) (lf 270353) (lf 270353)) (node (lf 129205167022243) (lf 3375481) (lf 129205167022243) (lf 129205167022243)) (lf 7121298999747529801888) (lf 139103322218715)) (node (node (lf 88520954929301) (lf 70926889590897) (lf 88520954929301) (lf 88520954929301)) (node (lf 132503030849705) (lf 11274616839) (lf 132503030849705) (lf 132503030849705)) (lf 99135754527527676485877768) (lf 141302345441489)) (node (node (lf 10805829787) (lf 3162395) (lf 10805829787) (lf 10805829787)) (node (lf 66524279021593) (lf 102264782405656) (lf 66524279021593) (lf 66524279021593)) (lf 7449747535) (lf 136904835915977))) (node (node (node (lf 581639) (lf 132507192090855) (lf 581639) (lf 581639)) (node (lf 6715398561535624495238) (lf 3440987) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 69823350956079) (lf 138552827412566) (lf 69823350956079) (lf 69823350956079)) (lf 14564384921)) (node (node (lf 801725406134829203) (lf 1153058409375531192) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11879686315) (lf 3441023) (lf 11879686315) (lf 11879686315)) (lf 15235375299) (lf 53332690034767)) (node (node (lf 50029859659795) (lf 141303956250849) (lf 50029859659795) (lf 50029859659795)) (node (lf 12282388643) (lf 819207) (lf 12282388643) (lf 12282388643)) (lf 1663051) (lf 7315693605)) (node (node (lf 53328528777241) (lf 3457321) (lf 53328528777241) (lf 53328528777241)) (node (lf 16711622825) (lf 109962437656616) (lf 16711622825) (lf 16711622825)) (lf 8781650092566125297862) (lf 61030076604459))) (node (node (node (lf 630801) (lf 62129454063665) (lf 630801) (lf 630801)) (node (lf 128104447402149) (lf 3375461) (lf 128104447402149) (lf 128104447402149)) (node (lf 864796144299327646) (lf 15033417824) (lf 864796144299327646) (lf 864796144299327646)) (lf 136903761928345)) (node (node (lf 47830836387863) (lf 141304224768189) (lf 47830836387863) (lf 47830836387863)) (node (lf 3154468903) (lf 12482723845) (lf 3154468903) (lf 3154468903)) (lf 56630687899719) (lf 105785658223678075989245982)) (node (node (lf 981886983952629915) (lf 3482023) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 101167016476820) (lf 11274616849) (lf 101167016476820) (lf 101167016476820)) (lf 129207314800843) (lf 131407143526567)) (node (node (lf 1335331) (lf 3424567) (lf 1335331) (lf 1335331)) (node (lf 1414164371814563866) (lf 123157516910646) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 132505178579145) (lf 8781713157805590528170))) (node (node (node (lf 385041) (lf 132507057660081) (lf 385041) (lf 385041)) (node (lf 32438613270563) (lf 3342701) (lf 32438613270563) (lf 32438613270563)) (node (lf 106115691421873) (lf 136355548954736) (lf 106115691421873) (lf 106115691421873)) (lf 122610245001371)) (node (node (lf 118209782210711) (lf 1720445434923434046) (lf 118209782210711) (lf 118209782210711)) (node (lf 62125695688749) (lf 15704342533) (lf 62125695688749) (lf 62125695688749)) (lf 7896134315035445444742) (lf 53332555800657)) (node (node (lf 10805813397) (lf 3293455) (lf 10805813397) (lf 10805813397)) (node (lf 105015642742935) (lf 819217) (lf 105015642742935) (lf 105015642742935)) (lf 7315628109) (lf 66527500755017)) (node (node (lf 24741763391523) (lf 3506497) (lf 24741763391523) (lf 24741763391523)) (node (lf 1548349) (lf 131953878499386) (lf 1548349) (lf 1548349)) (lf 120960776175764) (lf 110016824868412175078228012)))) (node (node (node (node (lf 73733) (lf 62129856897103) (lf 73733) (lf 73733)) (node (lf 56628540203047) (lf 3342667) (lf 56628540203047) (lf 56628540203047)) (node (lf 139101174472861) (lf 128656283091016) (lf 139101174472861) (lf 139101174472861)) (lf 66526963769431)) (node (node (lf 1319057) (lf 8658034777) (lf 1319057) (lf 1319057)) (node (lf 1053944578930204834) (lf 3473785) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 9445602264933327044768) (lf 139103053766861)) (node (node (lf 119309428007063) (lf 70926889525313) (lf 119309428007063) (lf 119309428007063)) (node (lf 132504104607917) (lf 12482723847) (lf 132504104607917) (lf 132504104607917)) (lf 128106595147973) (lf 8302034753247350751392)) (node (node (lf 10671579287) (lf 3490079) (lf 10671579287) (lf 10671579287)) (node (lf 12416639129) (lf 119856968712216) (lf 12416639129) (lf 12416639129)) (lf 7449731143) (lf 136905372803241))) (node (node (node (lf 1630343) (lf 132507192058031) (lf 1630343) (lf 1630343)) (node (lf 1384489) (lf 3277149) (lf 1384489) (lf 1384489)) (node (lf 69823216705567) (lf 126458467762266) (lf 69823216705567) (lf 69823216705567)) (lf 136903762043081)) (node (node (lf 10268876947) (lf 16846250203) (lf 10268876947) (lf 10268876947)) (node (lf 11879686309) (lf 1105925) (lf 11879686309) (lf 11879686309)) (lf 55530505183301) (lf 69825498701911)) (node (node (lf 10404368998033204142098) (lf 1157563659344150720) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12685090995) (lf 15704342535) (lf 12685090995) (lf 12685090995)) (lf 12175256455500821782594) (lf 1892455)) (node (node (lf 106113677910173) (lf 3195179) (lf 106113677910173) (lf 106113677910173)) (node (lf 136902151184537) (lf 11275108392) (lf 136902151184537) (lf 136902151184537)) (lf 53331750395977) (lf 1630363545428901930))) (node (node (node (lf 9887797121271134814212) (lf 111225898279995991998988336) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 97318121808009) (lf 3359079) (lf 97318121808009) (lf 97318121808009)) (node (lf 1581121) (lf 16643981412) (lf 1581121) (lf 1581121)) (lf 51133398212635)) (node (node (lf 47832447049751) (lf 141304224653533) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879702699) (lf 13422362629) (lf 11879702699) (lf 11879702699)) (lf 98531217785703672605851654) (lf 123710025162959)) (node (node (lf 2214830107) (lf 3227913) (lf 2214830107) (lf 2214830107)) (node (lf 31339772698647) (lf 12482723857) (lf 31339772698647) (lf 31339772698647)) (lf 1053962173398221003) (lf 1071984270166999206)) (node (node (lf 1306066984232058915) (lf 3178809) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 103916399648923) (lf 131953610063926) (lf 103916399648923) (lf 103916399648923)) (lf 8855378520966094717072) (lf 1941613))) (node (node (node (lf 1302673) (lf 141303419117745) (lf 1302673) (lf 1302673)) (node (lf 58827831861283) (lf 3408241) (lf 58827831861283) (lf 58827831861283)) (node (lf 106115691389089) (lf 16644030584) (lf 106115691389089) (lf 106115691389089)) (lf 1126020867820175514)) (node (node (lf 7896026205551489900678) (lf 1720444884026638398) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35737416605737) (lf 16643981317) (lf 35737416605737) (lf 35737416605737)) (lf 8486466157489704943750) (lf 106390194929471084095537184)) (node (node (lf 14832345237) (lf 3178773) (lf 14832345237) (lf 14832345237)) (node (lf 855785096552431766) (lf 15704342545) (lf 855785096552431766) (lf 855785096552431766)) (lf 15906480331) (lf 62129454227529)) (node (node (lf 10773348923200854310916) (lf 3457347) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 68723839311917) (lf 109964048269376) (lf 68723839311917) (lf 68723839311917)) (lf 1540282755513507910) (lf 132507057873069))))) (node (node (node (node (node (lf 1204357) (lf 1135039063399416012) (lf 1204357) (lf 1204357)) (node (lf 774711505958748292) (lf 3211591) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 106115557187741) (lf 126456722931776) (lf 106115557187741) (lf 106115557187741)) (lf 122610110881991)) (node (node (lf 1695879) (lf 9445818464106941382832) (lf 1695879) (lf 1695879)) (node (lf 129204361732267) (lf 3539313) (lf 129204361732267) (lf 129204361732267)) (lf 106115557171361) (lf 53332555816989)) (node (node (lf 48932092846103) (lf 70927023841345) (lf 48932092846103) (lf 48932092846103)) (node (lf 91882494582086001678942224) (lf 1089662) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 57729796874311) (lf 141302345490653)) (node (node (lf 2214846487) (lf 3277079) (lf 2214846487) (lf 2214846487)) (node (lf 66524816023607) (lf 16644186232) (lf 66524816023607) (lf 66524816023607)) (lf 15906480325) (lf 66528037642313))) (node (node (node (lf 1220741) (lf 61030076833871) (lf 1220741) (lf 1220741)) (node (lf 100617059377319) (lf 3408215) (lf 100617059377319) (lf 100617059377319)) (node (lf 35738356244535) (lf 119861129461846) (lf 35738356244535) (lf 35738356244535)) (lf 66526963769417)) (node (node (lf 1812127763) (lf 141303956185273) (lf 1812127763) (lf 1812127763)) (node (lf 4094009387) (lf 3375485) (lf 4094009387) (lf 4094009387)) (lf 5033746499) (lf 139103322218701)) (node (node (lf 7969822186296669536392) (lf 70926084087873) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8855301943827497287824) (lf 13422878792) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 128107668906181) (lf 15772475619)) (node (node (lf 14966841503) (lf 3522851) (lf 14966841503) (lf 14966841503)) (node (lf 101717107875993) (lf 131951596797976) (lf 101717107875993) (lf 101717107875993)) (lf 16040730831) (lf 1080992019110232232))) (node (node (node (lf 79791760605864921497911300) (lf 1080995317913600174) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 89464347790445215167578120) (lf 3375457) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 106115691405487) (lf 14630764634) (lf 106115691405487) (lf 106115691405487)) (lf 15101272217)) (node (node (lf 1253525) (lf 8658067565) (lf 1253525) (lf 1253525)) (node (lf 15906349229) (lf 1187973) (lf 15906349229) (lf 15906349229)) (lf 13758963909) (lf 69825364451415)) (node (node (lf 120409073885339) (lf 3195139) (lf 120409073885339) (lf 120409073885339)) (node (lf 12013838485) (lf 16644104312) (lf 12013838485) (lf 12013838485)) (lf 120410416455883) (lf 13208364209916567142438)) (node (node (lf 123705863938201) (lf 3522863) (lf 123705863938201) (lf 123705863938201)) (node (lf 33539064422427) (lf 138549740404776) (lf 33539064422427) (lf 33539064422427)) (lf 101553901283135817486237712) (lf 130307900334251))) (node (node (node (lf 1417349) (lf 132507192074417) (lf 1417349) (lf 1417349)) (node (lf 6789194545579406164104) (lf 3539303) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 96716463925156082222497824) (lf 136354877866086) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 1558297154224209946)) (node (node (lf 118207768879251) (lf 1153060609606910140) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226795) (lf 14630821978) (lf 12819226795) (lf 12819226795)) (lf 118211393167559) (lf 1008928926708973726)) (node (node (lf 4093878293) (lf 3260685) (lf 4093878293) (lf 4093878293)) (node (lf 11437260579666835849238) (lf 13422960712) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 5167996997) (lf 62129454243941)) (node (node (lf 11476983971) (lf 3309885) (lf 11476983971) (lf 11476983971)) (node (lf 138001260044443) (lf 109963645616186) (lf 138001260044443) (lf 138001260044443)) (lf 14832836757) (lf 68726792478821)))) (node (node (node (node (lf 1335431) (lf 1135039063399170220) (lf 1335431) (lf 1335431)) (node (lf 56627600613411) (lf 3424585) (lf 56627600613411) (lf 56627600613411)) (node (lf 16980091067) (lf 138551351017536) (lf 16980091067) (lf 16980091067)) (lf 122060287959238)) (node (node (lf 927837191354318982) (lf 1859763) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082649251) (lf 3309941) (lf 102816082649251) (lf 102816082649251)) (lf 141300197728417) (lf 12839492374438441746460)) (node (node (lf 84628054252196339615170568) (lf 70927023743073) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106114751783085) (lf 1187975) (lf 106114751783085) (lf 106114751783085)) (lf 99135164195684672269221896) (lf 141302345490641)) (node (node (lf 4228112411) (lf 3473689) (lf 4228112411) (lf 4228112411)) (node (lf 35737953443865) (lf 1187966) (lf 35737953443865) (lf 35737953443865)) (lf 5436465227) (lf 136905372803303))) (node (node (node (lf 73735) (lf 69826438291535) (lf 73735) (lf 73735)) (node (lf 127005338427555) (lf 3539287) (lf 127005338427555) (lf 127005338427555)) (node (lf 35738356211759) (lf 128657222615126) (lf 35738356211759) (lf 35738356211759)) (lf 15101272279)) (node (node (lf 10403111059) (lf 140754200363192) (lf 10403111059) (lf 10403111059)) (node (lf 4094009381) (lf 3359103) (lf 4094009381) (lf 4094009381)) (lf 15235326147) (lf 9298167940976811278492)) (node (node (lf 32437673631771) (lf 141304224686305) (lf 32437673631771) (lf 32437673631771)) (node (lf 1466531) (lf 14630838362) (lf 1466531) (lf 1466531)) (lf 8560262138234951729288) (lf 15772442787)) (node (node (lf 53328528793625) (lf 3309863) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953526425) (lf 100066832859176) (lf 12953526425) (lf 12953526425)) (lf 14966972615) (lf 61030211084363))) (node (node (node (lf 7379454313395251101828) (lf 62129856913489) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318121824421) (lf 3490145) (lf 97318121824421) (lf 97318121824421)) (node (lf 105015911309487) (lf 131956428636256) (lf 105015911309487) (lf 105015911309487)) (lf 136904298930377)) (node (node (lf 30238247673875) (lf 14020102025498287898684) (lf 30238247673875) (lf 30238247673875)) (node (lf 3288719399) (lf 11275378728) (lf 3288719399) (lf 3288719399)) (lf 47833655337027) (lf 69825364418639)) (node (node (lf 120409073868947) (lf 3326211) (lf 120409073868947) (lf 120409073868947)) (node (lf 12684927125) (lf 1106046) (lf 12684927125) (lf 12684927125)) (lf 129207314784459) (lf 131407277777095)) (node (node (lf 8264866511433774596240) (lf 3309873) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1414164371881811994) (lf 109963377180726) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 132505178595529) (lf 129207851638955))) (node (node (node (lf 1679533) (lf 132507057856721) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123400) (lf 3457387) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 96718788228421268019740704) (lf 136355146301546) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 138003542139083)) (node (node (lf 100615985488019) (lf 70927023726655) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040583343) (lf 1089636) (lf 16040583343) (lf 16040583343)) (lf 127007486173379) (lf 1843297)) (node (node (lf 10537361557) (lf 3211535) (lf 10537361557) (lf 10537361557)) (node (lf 105015777091735) (lf 14630920282) (lf 105015777091735) (lf 105015777091735)) (lf 6241787981) (lf 66528037642343)) (node (node (lf 15235113123) (lf 3408193) (lf 15235113123) (lf 15235113123)) (node (lf 9224227824150619963546) (lf 12483067962) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 14765719700) (lf 62129722662989)))) (node (node (node (node (lf 1597603) (lf 62129856929871) (lf 1597603) (lf 1597603)) (node (lf 30239724199971) (lf 3162443) (lf 30239724199971) (lf 30239724199971)) (node (lf 12953559197) (lf 123158724870216) (lf 12953559197) (lf 12953559197)) (lf 122060220711062)) (node (node (lf 401425) (lf 1024101) (lf 401425) (lf 401425)) (node (lf 837765199746654370) (lf 3408249) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602264933595545776) (lf 14832853197)) (node (node (lf 101715094462613) (lf 70926889590881) (lf 101715094462613) (lf 101715094462613)) (node (lf 132504104607919) (lf 11275395112) (lf 132504104607919) (lf 132504104607919)) (lf 99135754527527676485861384) (lf 123709622460577)) (node (node (lf 10805829783) (lf 3195163) (lf 10805829783) (lf 10805829783)) (node (lf 11511308765289750265880) (lf 105563317338136) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 5302214727) (lf 136904835915945))) (node (node (node (lf 1122439) (lf 132507192090831) (lf 1122439) (lf 1122439)) (node (lf 8486285992611741450374) (lf 3473755) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 69823350956063) (lf 14362329174) (lf 69823350956063) (lf 69823350956063)) (lf 123709622509769)) (node (node (lf 1220629) (lf 16980599019) (lf 1220629) (lf 1220629)) (node (lf 11611234469) (lf 3473791) (lf 11611234469) (lf 11611234469)) (lf 1017924579749298371) (lf 69825498701915)) (node (node (lf 50031738740763) (lf 141303956250817) (lf 50031738740763) (lf 50031738740763)) (node (lf 12282388627) (lf 1106020) (lf 12282388627) (lf 12282388627)) (lf 58829979623499) (lf 59930162274341)) (node (node (lf 53330676293661) (lf 3506473) (lf 53330676293661) (lf 53330676293661)) (node (lf 16711622809) (lf 117659019165736) (lf 16711622809) (lf 16711622809)) (lf 1712209) (lf 1630363545496281162))) (node (node (node (lf 630789) (lf 111225898279995991999184976) (lf 630789) (lf 630789)) (node (lf 128104984289447) (lf 3391845) (lf 128104984289447) (lf 128104984289447)) (node (lf 864796144299262110) (lf 15435874404) (lf 864796144299262110) (lf 864796144299262110)) (lf 9150593986187843141784)) (node (node (lf 47832447000599) (lf 139105067180253) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449468967) (lf 12483338298) (lf 7449468967) (lf 7449468967)) (lf 56630687883331) (lf 123710025195735)) (node (node (lf 981886983818403986) (lf 3514795) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103366039732372) (lf 11275477032) (lf 103366039732372) (lf 103366039732372)) (lf 129207314768067) (lf 127008828350631)) (node (node (lf 2617548835) (lf 3473719) (lf 2617548835) (lf 2617548835)) (node (lf 105016045559979) (lf 12214632502) (lf 105016045559979) (lf 105016045559979)) (lf 132506252353741) (lf 9224444023324234301610))) (node (node (node (lf 647185) (lf 141303419314385) (lf 647185) (lf 647185)) (node (lf 58826892337187) (lf 3285391) (lf 58826892337187) (lf 58826892337187)) (node (lf 106115691421857) (lf 138554572243056) (lf 106115691421857) (lf 106115691421857)) (lf 1126021967399051466)) (node (node (lf 6715326495144419672198) (lf 1720445434923302974) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737416622121) (lf 15704563818) (lf 35737416622121) (lf 35737416622121)) (lf 8486430125394151096454) (lf 70925010313249)) (node (node (lf 12684894365) (lf 3326223) (lf 12684894365) (lf 12684894365)) (node (lf 855785096552530086) (lf 1187940) (lf 855785096552530086) (lf 855785096552530086)) (lf 14027432139) (lf 66527500754985)) (node (node (lf 55528088969251) (lf 3522881) (lf 55528088969251) (lf 55528088969251)) (node (lf 35738222026797) (lf 136351925076026) (lf 35738222026797) (lf 35738222026797)) (lf 1761367) (lf 110016824881924623227781164)))) (node (node (node (node (lf 172037) (lf 62129856897071) (lf 172037) (lf 172037)) (node (lf 88858040197222780681601030) (lf 3178833) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16980091053) (lf 131954818023496) (lf 16980091053) (lf 16980091053)) (lf 53332287348761)) (node (node (lf 1450129) (lf 8121032793) (lf 1450129) (lf 1450129)) (node (lf 1053944579064422562) (lf 3506553) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 9445602263833815416992) (lf 139103053766813)) (node (node (lf 101715631349909) (lf 70926889394241) (lf 101715631349909) (lf 101715631349909)) (node (lf 132504104607913) (lf 12483354682) (lf 132504104607913) (lf 132504104607913)) (lf 110514274869385) (lf 9445746397716005191840)) (node (node (lf 12819095707) (lf 3522847) (lf 12819095707) (lf 12819095707)) (node (lf 16711622839) (lf 123155503644696) (lf 16711622839) (lf 16711622839)) (lf 7449862223) (lf 132506789159081))) (node (node (node (lf 1122313) (lf 131407411994831) (lf 1122313) (lf 1122313)) (node (lf 26940786663461) (lf 3342685) (lf 26940786663461) (lf 26940786663461)) (node (lf 69823216672815) (lf 128657491050586) (lf 69823216672815) (lf 69823216672815)) (lf 119311441666201)) (node (node (lf 10537312403) (lf 16846250171) (lf 10537312403) (lf 10537312403)) (node (lf 12685025453) (lf 1089543) (lf 12685025453) (lf 12685025453)) (lf 11953832472922519257092) (lf 53332690001951)) (node (node (lf 102815008792731) (lf 1157563658807279808) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416606373) (lf 15704580202) (lf 12416606373) (lf 12416606373)) (lf 12175328513094859710530) (lf 61029808136231)) (node (node (lf 106113677910169) (lf 3260715) (lf 106113677910169) (lf 106113677910169)) (node (lf 136901614182553) (lf 126455112319016) (lf 136901614182553) (lf 136901614182553)) (lf 62127843418185) (lf 131407546245347))) (node (node (node (lf 1286289) (lf 111225898279995991730552880) (lf 1286289) (lf 1286289)) (node (lf 128104984289445) (lf 3408231) (lf 128104984289445) (lf 128104984289445)) (node (lf 35738356228129) (lf 16912449636) (lf 35738356228129) (lf 35738356228129)) (lf 52232909840411)) (node (node (lf 84022336846697872777953286) (lf 141304224653501) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879702695) (lf 13422862408) (lf 11879702695) (lf 11879702695)) (lf 98531217821735768159698950) (lf 123710025162911)) (node (node (lf 4093878299) (lf 3326217) (lf 4093878299) (lf 4093878299)) (node (lf 34638307581975) (lf 12483436602) (lf 34638307581975) (lf 34638307581975)) (lf 1053962173263995074) (lf 1044962122311188646)) (node (node (lf 11208532131) (lf 3391803) (lf 11208532131) (lf 11208532131)) (node (lf 103916399583387) (lf 136351656640566) (lf 103916399583387) (lf 103916399583387)) (lf 8855446076609906966672) (lf 62129722712165))) (node (node (node (lf 1433745) (lf 9445818464107210014928) (lf 1433745) (lf 1433745)) (node (lf 10994520702001000833058) (lf 3441009) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 141300197744825) (lf 16912466044) (lf 141300197744825) (lf 141300197744825)) (lf 1126021967331803290)) (node (node (lf 7896026205551422750854) (lf 2105473) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 62125695672361) (lf 16644087928) (lf 62125695672361) (lf 62125695672361)) (lf 1646665) (lf 106390194929471084095471648)) (node (node (lf 14832607389) (lf 3227925) (lf 14832607389) (lf 14832607389)) (node (lf 855784546461073558) (lf 15704662122) (lf 855784546461073558) (lf 855784546461073558)) (lf 14027432133) (lf 62129454227497)) (node (node (lf 95119098552483) (lf 3178821) (lf 95119098552483) (lf 95119098552483)) (node (lf 11658900734477227884572) (lf 117660629778496) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 1540282755513507862) (lf 139104127639757))))) (node (node (node (node (node (lf 1335429) (lf 1135039063399415980) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 3227975) (lf 1368103) (lf 1368103)) (node (lf 139101174472891) (lf 128655746220096) (lf 139101174472891) (lf 139101174472891)) (lf 122610110881943)) (node (node (lf 1433759) (lf 9445818463007429755056) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 3195253) (lf 102815948431523) (lf 102815948431523)) (lf 141300197728441) (lf 68725987057741)) (node (node (lf 84626873552489231146975240) (lf 70927023808625) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 91882494649641645491191824) (lf 139271) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 44535120453641) (lf 123710025212065)) (node (node (lf 4228128799) (lf 3375385) (lf 4228128799) (lf 4228128799)) (node (lf 31339772715033) (lf 16912449553) (lf 31339772715033) (lf 31339772715033)) (lf 15906611405) (lf 66528037642281))) (node (node (node (lf 1351813) (lf 61030076833839) (lf 1351813) (lf 1351813)) (node (lf 127005338443943) (lf 3424599) (lf 127005338443943) (lf 127005338443943)) (node (lf 35738356244527) (lf 123159664394326) (lf 35738356244527) (lf 35738356244527)) (lf 53332287234073)) (node (node (lf 1234000593027235859) (lf 141303956054201) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 3288703013) (lf 3391869) (lf 3288703013) (lf 3288703013)) (lf 1450199766641705027) (lf 139103322218653)) (node (node (lf 7969822190145161576584) (lf 141304224751857) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8855301943827363070096) (lf 14362001415) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 128106595131529) (lf 15504007363)) (node (node (lf 8191210140627843104918) (lf 3195173) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136901614297257) (lf 136349643374616) (lf 136901614297257) (lf 136901614297257)) (lf 13893198023) (lf 1117020816129196200))) (node (node (node (lf 110512261243017) (lf 1080995317645164718) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347826474012186542088) (lf 3408225) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 106115691405471) (lf 15033204832) (lf 106115691405471) (lf 106115691405471)) (lf 16711885001)) (node (node (lf 1286293) (lf 8389501021) (lf 1286293) (lf 1286293)) (node (lf 8707709976289488486564) (lf 10200743941) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 918844288368394372) (lf 52232909938719)) (node (node (lf 102815008776339) (lf 3219847) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685090981) (lf 16912449543) (lf 12685090981) (lf 12685090981)) (lf 129206509478091) (lf 1612349146650951718)) (node (node (lf 123708011454621) (lf 3178801) (lf 123708011454621) (lf 123708011454621)) (node (lf 34638576050203) (lf 11275321384) (lf 34638576050203) (lf 34638576050203)) (lf 101553901350691461298487312) (lf 130307900137643))) (node (node (node (lf 1679493) (lf 141303419363537) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034123428) (lf 3359083) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 96718788228421268288241712) (lf 138553901154406) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 122610379350219)) (node (node (lf 100615985504407) (lf 1153060609606779068) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040452267) (lf 15033171973) (lf 16040452267) (lf 16040452267)) (lf 127007486189767) (lf 1008928926708908190)) (node (node (lf 6241361941) (lf 3293453) (lf 6241361941) (lf 6241361941)) (node (lf 1396149973036613654) (lf 14362001425) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 6241755211) (lf 66527500755045)) (node (node (lf 12013854883) (lf 3277119) (lf 12013854883) (lf 12013854883)) (node (lf 7010609527555859234970) (lf 117660227125306) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 14564237461) (lf 59930565189709)))) (node (node (node (node (lf 1597575) (lf 1957999) (lf 1597575) (lf 1597575)) (node (lf 30239724216359) (lf 3457353) (lf 30239724216359) (lf 30239724216359)) (node (lf 139100906021037) (lf 12885934144) (lf 139100906021037) (lf 139100906021037)) (lf 122060287959190)) (node (node (lf 1187857) (lf 16779067570) (lf 1187857) (lf 1187857)) (node (lf 129204361715875) (lf 3342709) (lf 129204361715875) (lf 129204361715875)) (lf 141300197695649) (lf 15101305051)) (node (node (lf 84628054252200188107210760) (lf 70927023743041) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 132503030849709) (lf 10200743943) (lf 132503030849709) (lf 132503030849709)) (lf 99135754491495030974873608) (lf 123709890896033)) (node (node (lf 4228112407) (lf 3490073) (lf 4228112407) (lf 4228112407)) (node (lf 66524816023593) (lf 92369177608216) (lf 66524816023593) (lf 66524816023593)) (lf 5436465223) (lf 132506789404873))) (node (node (node (lf 188423) (lf 69826438291503) (lf 188423) (lf 188423)) (node (lf 127005875298467) (lf 3359067) (lf 127005875298467) (lf 127005875298467)) (node (lf 35738356211743) (lf 131955757547606) (lf 35738356211743) (lf 35738356211743)) (lf 14564384969)) (node (node (lf 12013723795) (lf 140754200232120) (lf 12013723795) (lf 12013723795)) (node (lf 7315365933) (lf 3383707) (lf 7315365933) (lf 7315365933)) (lf 13624729795) (lf 1826911)) (node (node (lf 50029859676187) (lf 141304224686273) (lf 50029859676187) (lf 50029859676187)) (node (lf 1466515) (lf 15033171975) (lf 1466515) (lf 1466515)) (lf 8560262142083443769480) (lf 1053968771877191842)) (node (node (lf 53330676293663) (lf 3375401) (lf 53330676293663) (lf 53330676293663)) (node (lf 16711688377) (lf 102265856147496) (lf 16711688377) (lf 16711688377)) (lf 16040714439) (lf 61030211084331))) (node (node (node (lf 237585) (lf 70926084202545) (lf 237585) (lf 237585)) (node (lf 101716168335525) (lf 3514795) (lf 101716168335525) (lf 101716168335525)) (node (lf 105015911309471) (lf 136354475212896) (lf 105015911309471) (lf 105015911309471)) (lf 123709622395033)) (node (node (lf 47830433718291) (lf 141304224768237) (lf 47830433718291) (lf 47830433718291)) (node (lf 4228259887) (lf 12214255621) (lf 4228259887) (lf 4228259887)) (lf 47834058006599) (lf 69825364418591)) (node (node (lf 837756402579759250) (lf 3350935) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103366442500260) (lf 10200743953) (lf 103366442500260) (lf 103366442500260)) (lf 120410416439491) (lf 131407277777063)) (node (node (lf 8265006124671624773776) (lf 3359031) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 11584834534455803985946) (lf 117659958689846) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 132506252353743) (lf 9224444023324234498250))) (node (node (node (lf 918828892453732484) (lf 141303419347153) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034107016) (lf 3506539) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 96718788228420168508112928) (lf 138554169589866) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 121510733373595)) (node (node (lf 118208171532435) (lf 69826438225983) (lf 118208171532435) (lf 118208171532435)) (node (lf 8781505959783715651750) (lf 15435874309) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127008023044291) (lf 53332690051105)) (node (node (lf 12684861595) (lf 3244303) (lf 12684861595) (lf 12684861595)) (node (lf 101717107859607) (lf 15033171985) (lf 101717107859607) (lf 101717107859607)) (lf 7315529805) (lf 62129454243913)) (node (node (lf 8338730055520019054755) (lf 3440961) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9224218816401005428890) (lf 126456320278586) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 14497120404) (lf 62129722662957)))) (node (node (node (node (lf 873787397950718084) (lf 62129856929839) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628003266595) (lf 3195211) (lf 56628003266595) (lf 56628003266595)) (node (lf 16980123837) (lf 13422592072) (lf 16980123837) (lf 16980123837)) (lf 1777753)) (node (node (lf 663569) (lf 204517485248612) (lf 663569) (lf 663569)) (node (lf 1053937981860438178) (lf 3424633) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602264933595545760) (lf 16980353243)) (node (node (lf 119307280507029) (lf 70926889590849) (lf 119307280507029) (lf 119307280507029)) (node (lf 106114751766697) (lf 12214255623) (lf 106114751766697) (lf 106114751766697)) (lf 114912455614661) (lf 141302345441441)) (node (node (lf 12819112095) (lf 3244315) (lf 12819112095) (lf 12819112095)) (node (lf 12953526455) (lf 109961363914776) (lf 12953526455) (lf 12953526455)) (lf 6375989323) (lf 128108608430249))) (node (node (node (lf 1237127) (lf 132507192090799) (lf 1237127) (lf 1237127)) (node (lf 8486322024707362447494) (lf 3490139) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 69823216705591) (lf 123159932829786) (lf 69823216705591) (lf 69823216705591)) (lf 136904298930391)) (node (node (lf 1243008891726479364) (lf 16980599003) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12684992683) (lf 3506559) (lf 12684992683) (lf 12684992683)) (lf 1613893) (lf 53332690034719)) (node (node (lf 50031738707987) (lf 141303956119745) (lf 50031738707987) (lf 50031738707987)) (node (lf 12550824099) (lf 15435874311) (lf 12550824099) (lf 12550824099)) (lf 58829979639883) (lf 6778560549)) (node (node (lf 53330676293657) (lf 3522857) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115288604825) (lf 119858042454056) (lf 106115288604825) (lf 106115288604825)) (lf 53331750412361) (lf 1630363545496281130))) (node (node (node (lf 368669) (lf 111225898279995991999184944) (lf 368669) (lf 368669)) (node (lf 128105521160359) (lf 3424613) (lf 128105521160359) (lf 128105521160359)) (node (lf 864796144030826654) (lf 15704342628) (lf 864796144030826654) (lf 864796144030826654)) (lf 1794139)) (node (node (lf 47830836371475) (lf 139105067180221) (lf 47830836371475) (lf 47830836371475)) (node (lf 7449600047) (lf 12885426181) (lf 7449600047) (lf 7449600047)) (lf 56630687948871) (lf 123710025195727)) (node (node (lf 981886983952621714) (lf 3547567) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 103366442385556) (lf 12214255633) (lf 103366442385556) (lf 103366442385556)) (lf 981897982156300482) (lf 131407143297191)) (node (node (lf 2885984291) (lf 3506487) (lf 2885984291) (lf 2885984291)) (node (lf 105016045559963) (lf 126456051843126) (lf 105016045559963) (lf 105016045559963)) (lf 132506252353737) (lf 9224435015574619766954))) (node (node (node (lf 647199) (lf 141303419314353) (lf 647199) (lf 647199)) (node (lf 58827831877675) (lf 3309935) (lf 58827831877675) (lf 58827831877675)) (node (lf 141300197744829) (lf 16107159664) (lf 141300197744829) (lf 141300197744829)) (lf 999920078253801626)) (node (node (lf 7895918115861830975622) (lf 14093889002892771967038) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 62125695688745) (lf 16107044869) (lf 62125695688745) (lf 62125695688745)) (lf 8486466154191170060422) (lf 106390194929471084095537232)) (node (node (lf 14832378013) (lf 3424531) (lf 14832378013) (lf 14832378013)) (node (lf 855785096552530070) (lf 15435874321) (lf 855785096552530070) (lf 855785096552530070)) (lf 13758980293) (lf 57731273269289)) (node (node (lf 55528357437477) (lf 3547567) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738222026781) (lf 138550948364346) (lf 35738222026781) (lf 35738222026781)) (lf 52232775720983) (lf 139104396091627)))) (node (node (node (node (lf 303109) (lf 69826572574799) (lf 303109) (lf 303109)) (node (lf 88859811120685952352403462) (lf 3211601) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16980091037) (lf 136352864600136) (lf 16980091037) (lf 16980091037)) (lf 66526426882121)) (node (node (lf 1712273) (lf 8120901689) (lf 1712273) (lf 1712273)) (node (lf 1417261) (lf 3539321) (lf 1417261) (lf 1417261)) (lf 1597507) (lf 15101305037)) (node (node (lf 119307817394325) (lf 70926621089889) (lf 119307817394325) (lf 119307817394325)) (node (lf 7084346957107568115856) (lf 12885426183) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128106595147913) (lf 9445746397716005126304)) (node (node (lf 14966579355) (lf 3211553) (lf 14966579355) (lf 14966579355)) (node (lf 106115288719529) (lf 10201366552) (lf 106115288719529) (lf 106115288719529)) (lf 14027448523) (lf 136904835670185))) (node (node (node (lf 40134926082057) (lf 131407411994799) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663433) (lf 3277151) (lf 26940786663433) (lf 26940786663433)) (node (lf 69823216672799) (lf 131956025983066) (lf 69823216672799) (lf 69823216672799)) (lf 136903762043033)) (node (node (lf 1220755) (lf 16846119099) (lf 1220755) (lf 1220755)) (node (lf 15906250925) (lf 139269) (lf 15906250925) (lf 15906250925)) (lf 11953940561512599404548) (lf 69825498701903)) (node (node (lf 120407194837147) (lf 1157561459784024256) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416606357) (lf 16107044871) (lf 12416606357) (lf 12416606357)) (lf 12175328519692063703115) (lf 1612349146718330950)) (node (node (lf 123705863954585) (lf 3309867) (lf 123705863954585) (lf 123705863954585)) (node (lf 9150449853405433495704) (lf 128654135607336) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 62128917192781) (lf 131407546245323))) (node (node (node (lf 1417361) (lf 111225898279994892218925104) (lf 1417361) (lf 1417361)) (node (lf 128105521160357) (lf 3424615) (lf 128105521160357) (lf 128105521160357)) (node (lf 35738356162593) (lf 1032292) (lf 35738356162593) (lf 35738356162593)) (lf 1558297154291458122)) (node (node (lf 84023517546408279781031942) (lf 141304224522429) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819243183) (lf 14362001413) (lf 12819243183) (lf 12819243183)) (lf 113812943986883) (lf 122610245099727)) (node (node (lf 6241361947) (lf 3178765) (lf 6241361947) (lf 6241361947)) (node (lf 1396149973103861798) (lf 12885426193) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 1053962173398212802) (lf 1071984270166769830)) (node (node (lf 11476967587) (lf 3440955) (lf 11476967587) (lf 11476967587)) (node (lf 105015911276699) (lf 138550679928886) (lf 105015911276699) (lf 105015911276699)) (lf 8855446076609906933904) (lf 68727060930667))) (node (node (node (lf 1695889) (lf 9445818464107210014896) (lf 1695889) (lf 1695889)) (node (lf 10994736874783114616866) (lf 3457393) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197744817) (lf 1810525)) (node (node (lf 1253401) (lf 70927023841401) (lf 1253401) (lf 1253401)) (node (lf 62126769446957) (lf 16912449541) (lf 62126769446957) (lf 62126769446957)) (lf 44535120453701) (lf 106390194929471083827036192)) (node (node (lf 8117414157133615939732) (lf 3277077) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1515577) (lf 16107044881) (lf 1515577) (lf 1515577)) (lf 14832771277) (lf 66527500738633)) (node (node (lf 11342749859) (lf 3227973) (lf 11342749859) (lf 11342749859)) (node (lf 11658900736126696652828) (lf 119859653066816) (lf 11658900736126696652828) (lf 11658900736126696652828)) (lf 1540279456911376406) (lf 139104127639725))))))
set_option maxRecDepth 524288 in
private def p2223197 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x22c43b1820711fa007c00d8dfd1596091c4d78959155a353c47a4d5795be355c6af8b03020a185c06488ab1b2e243c57b8d9f1b65365e08286170192365c30b8db29aaf2b7c08281030192357c58188fd0c2e007c00d8dfd159636b45778d0715ce24cc57b830108da27ac4f7895912a22ab44d88d5704961e2456d4dad9bfa2b2c47e82131b5937f630b8d9b15b62bac3138ae71252225457f4dfb9002221a6fcc8011b8137c61bf802100360e345658cfd045222b457787630f3e2b6c68bcdf109a6345c5314df7915a359c3b1879f0f362bbc56d8af709a637d640c873e9be7190c5734df18ec6081c114879f15de2b6c6f7c4d30e8537b61bf8deb94a6282c4d78021003e006c67e8d7f040e22b43b18deb159609146868aef0f261e3456d8aeb15ee145442887389a1b008400d86471a1937ae3b180210036359c3cf8d0d15dd34d669a88f29aef2b5c4958d769bd3190c6994de790321d943a04de589a617ea6c0c4431b01378e114875a9ae3008400f801b19fa0e7410388ad0ec635cc1238d7115b537865818d9d8d7623d22fbc0d5159e032430b86230c3a18842fb810515f62b9c56d8d7f1bba23f449b893315ae2bdc58188f5155a25644f58d9d08d9377e27487589bbb108c6b74ddb91e237666968a449baf0ba40464dd592a229226e9c6311afd37463c688aa9b9f1b2441488fa9b9b06946744dcb92121afc37f85938b2623c26b9c01f00361d8c3cf8d729b931b543074dc78c6237161d788ae9b872aa452a4dc1900601ba6dfcca7135d33de68184e915de084c5658cf7077222c24c7ca4f131d36f647a8adb1a2e2ada6ddc6270c562b9c49b8afa9b7333d45224db791561e643c98dab15ee2bbc40c88f29b6b1e644554db3957633a445586af0c2216b46d588f51b632414487891115fe2bdc57387990f1a1a8427a84a90bd5341e3138d069aaf23f46ab88f515de1abc27486129b5f208c3a34dad99d21abc47a8dab956625444e9835e9b5313142f54da1939e2abc4f54d9799d222bc45586af1b12365a67bccf71b41369e4a88a969b3b0c046ce49939542264a6d2ca97153227ba6d1c9eb0d5e36226cfc78d0f36367c5774d97935e365a6d0caef0f3e367e1098aca9b3b2b2c6cdc79f1a65167647a859d11e53666218835e932b2a8c4ca4d979b2e0ecc5654d978ec6007c00d821304962bbc180878d15ed3656198840707d5364e2618d8e9b230e8c49588ad0032105c1948cfd069e12740ee8253057608126c7c543096935ee1d189371af5363669788f49b1717ec2cd88f09b13256455688f49b0f105c1cb84969b0b0c7424d4d83881a0faa6c0c33106ed35fe1ce88ae9afb0e746bdc643115d35e64948d7795fe35d644a8aea9ae7091c5654d718a222b2c269822915dd35be194839d06ed35b64a989b29ad71b7c2a9867c9ad3130c2f54d678f2a35961dc88ac9ac7077c14b4d618d52238a553caa9154d357e2188b029abb18c44584d5b87462aec1948cfd1a9a0ba411a81dd069e11dc6acc631115d335666a8aac9aaf23f449988f310322bda6aac8b70cf1354e4848d518d6a23d26a7c6af0c1d3536194839706ed352e18e849c9a93203c3ad4d47819234f26a2c68f0cf1350e1dc831d04d9350631b8cf89a7f10640374d3d86520e641bc4d3b925622ba69cc929115d34de26486109a6b34b45054d33876622c2698c907103222844798d2f952634b65578aac9a572a6453e4d2989a21cfa693c20719f926ae54889aa9a4b24ac691c3a3115934861d788ac9a3f2b0455d83a306f6112c224808c9a3b0e5c1bc4d1b925634661d188ae9a2f144468ac9551421344e5138a99156534461d789351159343e274875c940f2a445034d0d95b6134c2884d0b904623ca361c6c309ae17ea684c67f0cbd34066808afa9a0f2b6c682c4e91a0718bc3084d0191262baa67fc417093933f6194839d06f133ee3c68cf9926622aa67bc4e90c7618424dec99914ea26f267acaaf14b533ce2c1806e99e303141da892b1252237c35586a906a20d5c037832f065a080c2f78017098201340928129032a073a677c17d0d5a15e42c387d699db02fc2f64ceb882601ba669c57919a533a6318860e99cf0b2c13e4ce5942a2a844fe4cdb8b5e336a671c2930fb133863ee87b699bf20cc3ec4cdd8fca1ed2533caaf14cd336e176808c99b31ca400b4cd78af60ae40374cd5955e26ba669c57b11c533461ed8678999f036c06c8cc6999b0d7c3a08ccb93aa33265408a60998f086410d8c9b9936000a662c3eb034a19e2661c14d0cf1330626485b2997f03541b04cbd84260d7a65dc7c5111d32e6392888e996f1a6c0374cb588223292659c3370672005a658c7d10fb20b142bd806e92db25b44b0c05b128f251c4b04caf844e0bba656c8110e8125064a0800299571cac2aa87d69953000c02d89411542257a653caaf139d32963ff87fd00dd328e195840107d532464468c90994310dc4794c9f89d2183264ec54f0969326e03c8945154625b264cc96d00f1325e5578a92992b12b425587ce992703ac3084c9184521d72647c75506f9323606285ee99172f2c644c38f1759321e06380c500de2d445ac838316c132166428c270c4a3042642c61b0c3e3052641cc8118b631943b28c729903320462a876d18b132063b3877918c531fe614861b188d) (ReplayFast.packedGroup 6 0x1e547254e5f91720fa272ec80f0eb1251655189449cb706dc2374e59836a25b64b680789caf17f435d8b8c9cab03542ff4e5190162202726cb7d1c9a2e044088e509ca7389c5b84e518eca07c430b809d0132224c39b8b850766191c318864304ca2d945b48b71040e134c2e087411366142a726c1f11c99393e3dd87b70ad214ea217c1af085e11b2726c09d0132224c5c2879b1c970ecc1374e498f2e1d624afc95f00b5250e35786b50cea2db24a0c943128135ae424888294ef22ec6b5483180f220c44b98a4114ed391e13b827b0cc2197c09881370a7214d46544e45921e10ac47b4a1595422852721c1dd06de0d4a6b0c92f1c8234fc4008d609c83239c47286ab1bf138fe05780f49c7b08a41364d3f883634fa71dc22d0eb938e641d822d0eb538de1cf83749c6b316c425877b190613a460f4e3399a6155a701c4f11c0538c62c3806f0d4e202a717c01509de1d643ae883b0465386e70d8e2d17661df460b4e2d8f121dec5dd4e2b98521d946154e2998461e0c62f4e1b9c363162713cb81121a2e32712ce211006200465b806f1c47106c4734e2191c6239420c8cb69c3f00fc0884e1d8c6230d270dcc1d0f062f0270cce1918321e0c5de4e198ed21dac5d94e17916e31ec35a8c409c2b06540d08498996f1a7465b4e13921a31ea708c41706a1139e27387589c1f18cc3084e0d884a11a26e0c1770b0e3702705c31d092938262f485309c0f0c5c1374e059502283a701c8390eb1380610387609bff10dc6ce4dfd876a22b26fbc7250eb137ce32588ae9be3081c1bc4ded92b2288c2fd4deb8c9622c26f0cd2d154933c66788afa9bbb1aec6dec43111e933c60818ac719e236ee3258d749b6f1aec6ce8d919a2617ea6bbca99144d35d61da88ae99e3040c563864b02062b1c5608abb003203145758cf10bd935c61da88b099e322546788afe9a972abc5114d3585820d4a4f3c3010495110603c844112e229d44f34d17900610744724a43883e10745214d0d89a61cfa2c9c0bf029a02ca2c8c5910b2534062f4835499ef0eac6a54a43900201ba4bac3110925253e1958401069d040e0818d008bf30d7423645f79486143603c894f12e9040e064850d01aa2b3c2fc837f020604042fb8df115ae37b44ac88af01fe2ab46f98d6f1606112c211832915821bb46ce890315fe105c6c8835102e60732508c5c10dfd17de50888fd1ade33f421185f715ae24dc49a8ae716062bdc35d8d9d155a256452286ff0b8233da2fbc38d159608a457785f7084623f46ba8aff124e2bdc5818d3519ef191c56d4a1186fe22c43b188fd1576008400d8d6f19fa0ca421182e914222b2c1c68ad7126e24d423b8ae716062bdc1a78d9d03ba2ab411a89590f26282c6dd4a118ec6008400d8d9b0f2a2b6c68b8aee9367296c5578a0a8bf3143406a8acf0192040c6bb8cf71ae22b5c1d188ad0ec6006c00e89b3022206a400f8d4d19fa37ac211820712b22c0c6c88a5b1bee2bfc5658247136a25545088d0d15de1e343c98af715b624042fc4d719ae206dc6f94d71803a006c08889b3931a254c4d98a0f1ae117e6010801b135e26d44ac8955155a284447a85f90a2135de2fb8acf1b6e06dc6bb4db780360074088898712b22ab46b788fd084637826d8c88d0fa11d160a6867c8a1b2b7c08180c90a1a04043a286311ab70dfc45747458c621d1269ac021003617043b788191a6a14523a2c8fd0e8a2b5c49b893515ce2bdc3a28ad706fe008400d8ce90c221abc45884c90ec6356c56d85c10a221bfc6cfcdd51419356e3c9879f15960e1c6ad8ace8e8b2b0455d8383071a2b3c5658d6f19fa0894308860f0b5a0694046450d95be18c428687451b8a2b5a3a2c0c902062b7c286874499ef35fc567474599d2184435788af0b5a2c0c3a2843119ed1d1626488ab157636c43a24d1f895213d23a2c8ab0ec6008400d87451b7933de1ce8ace8e8b22ac3c9879f1afe2bbc5658acf042636da286cadf0c6233dc56f81030192367c56b893515ee2c0c4958aff126e2b9c47e8ac11576008400d8ce90c221abc26485ad0e8a2b6c2e0850d141628344ac8951155a292437b867f0d0617ac57184a90dc213d40468ddd159e08c468f4ddd91fa2aec00c843711e22b4c4098cb3117e32e4579474599d218442d684c90d5e13a43a28aee9b3f2c0c67b8423019210c46b78ace9abf20b44784cf791fa2b7c08180c919ee2b5c49b893515ce2c0c57b86311abe2b6c2e08021003633a430886af099214346c48a0a9abf33a468186af0b5a23d45568ab312b225444d789d31b3e357c5674cf799ee2c0a6ddcadb0b8214526d9c39d116135e635788f499ef2b7c08180c919ee33a26b9cd89130d33de35788fd003a006c47a8aad12b2261c08881b70bef35e45734103820617dc67b4d57882e239a683cd07153d33de67b8d009a0f091c4dbc957136d33de56f81050c2e03246ab8ad719ee37123a3c8190e8d33de30b88fd126e24d46dd8ae716062bdc56d8d071a0613946748aef09921abc3a2c81911e22ab4559895912a226bc52f8d9f159e33dc3a28d730ee222c41dc8aca9b3f0e8c68f88b1040e35ca6afccf706bd355e6ab8acf1abe367a4d8ca99136136b647a8d2d14a5367e30b8d7e9abf355c5678adf020a03246ee8d5f1605365e0d282e908a9357e67e839d0c2e)) (q (ReplayFast.packedGroup 6 0x4841bf8b8d0c962e143198b690d6219245b280ff0c2e19fc22e890909fe2e043c28f151dc913fe484867f0c2e1ac42828d9d031e23c416b880f1612023c76a876311422a545498aa9155e28c4511865f0cc217ec2ca80a500f225c427f8a75125e26145b08dbd01b914165598aad15322abc5138a97148a17ec45085050ded13fe4848617013e027464b876311422dd454a8a9715262aa454c8aaf14aa29245598a230dee23c42fd84ff101e220c3ed87f7141e1ce264bc09f013a22144078b7511e21dfc530caad192e22821e3cb710c2e027c04e867f16a23c645c286470c622d945b486b1171a32cc4938a610f1a221c46a83c694c3249c5c68617013e02745bc84d30bf628a45158a81149e298455b8ecf1daa220c3fb8ea516f93b3e4938b8d013e027404d807d00fe203c42488f111f61fdc4888423110e2d84454849a878f249c3588617013e027433f8ed30f1a203c41988ad110e2df43ed88e1073a2d647568a2514562aa45278a3114d22adc33087b711f604ac13883c708460fb45ae4cb3971a1ac403e805f158a2c345c08e270b821bdc5248a47149a2a645548a4f144e28c455b8ead0bf6197c4788ea316b2134c299880f16fa2de445a87251da2223c3ec8cb31d9d3c7e3c588a09e1703245c68f0b08bb1ad430b8b09011e19fc07f86330c92192c5b48b65170a24242fe8a25144628ac5548aaf149e28c45228a93156e198477286fb0dee36744788b8102b6060c2c8880f05ae3b5403c876312e2228453a845d134206e2785cb8d0d6a032430b809f013a026c03d8b0d0cfe2d4478f8b6901f617f45118a2b155e293c5228ab71e422e1478588fd1222389c5b083a30936127421188e111f63c8e40788829e17027404d8d9d0df6108c0db8b6112563c2a790c09d013624246ce86fb084606dc5b08417072e124a78fc6311e3b3c645c24f1b9bb21bea78cc89316e93c5e0db89230df63c566ea88a09e27293c5264f0380f62c340628f029e23026c04c83b50c963bda787c1b71d5a3c3678486fa9e170e8c24d4f099a962912783c8fd120623fc4828b71170a2d843218dc49e0b01ec58681151e0702a407a4f0190aa3bfe5568efd955e29e277dc32b07d53be64488b889def03140944ee99dd23bd65c48ef3912a2dd2778cea310322df45bc88bd19713bbe45588b1074624f2776c09b013203ac775c3a9024d3ba603f807b0d2e1a843734ee790221cfa772c91f0b82189437b4d37819234da4aac95514993b8e05f83549dc303ac7074edf818a0efa76ec1b716a13b6e759888e8f931f241f84ed98c7e35d276bcb5d16b20cc41f54ed5813e027444288db11013b4e04f809d124e1e34442495194be254455988f09da301f402f80150e561f64447833105293b3e19982949d9b027c04c8ecb89d21e4c31d852e9d9306dc37d4ec78ec61e7c762cb551d87084c3a04ec18b821bda75fc90f086236ac6de4ebd9566274e54c89d29d772acc75cca9914bd3ade3fb884892ab39ec4aa8a829d6b28ac52789d69d670044009872e99b32c34562872719b137566ea8a969d630c041244eaf876a04a2756c0d50bf93aae18088569d53078c4474ea7813a02641d38e3c9d47204c4784e9b92223772749c6970ce93a461d3837892a7254c5a8864b1ce5254e4a98e82990f0ecc4564959835a1bfa4a9cc8701fe2df430b809f013a01fc03d8b0d00c22e344ac8e911d262dc474d8b6d0ab61ad42f288e71112179c4498b850c8e18c405f8b6516d203dc7518a27145225444a98ab314c23a9444288ad101e0ebc478891116c13a963b1878d1d162de2751cb0d158a17ec2fe84c909a6035425a8b7916b2005c1178cfc9d43222474fc22f0ec13a76117875c9d37321c4ac88b70bca239a74cc8b70d26239a749c6431ce53a464ac8c8700c2017c40485e511d525665be8b8d1d2622dc5b6895916e224a473949598d6a3a445c088131d2a2ab44ac8a451ce623f430b892b0c8e2d845b28e97836e284274ac8fd11e13a4e643806100be224c5c28927101217944744e91924e39ca747c5590cf9398645c88b716ba2db46a8c42b1aa1321e7398c871cc13a36397888e990f321c3218b70990f03fc1f98e830bea01f403d8b0d00c2017c5628349068602fc206841701ee2d745b081b7171a1154488842b06ee367464389f5957211a44abc95713e93a2e2698e8990461cfa743c6bb11e13a160db803f071a0442741c89517113a062e0891910bd39fe1ce8329069d39f62e088549cf724942e0885e9cf3208c3a04e77872e127273ac3931141283e5078e7391262e12738c4b9099a1442737c6af0ce939b606a8e6b884a0d82734c09b013201ec58680c506a60484197832901f939963a7837c9cc719fc72bc4b70be1392e1098742941f392c5aa81f10e6e395c73086170c8e190c3258b6516e22d443c1803f112a2e2473180b50bca39941a7841716c20e340db8111131a254c50785110a2a134c2e08b791702399e3c6892711593996030805f11160d0c47488e7124e2022731c35706a6105c206832916c22d745ac838d036e109406a8361021e273e4e78aaf130d395e72b8e618c622da272bc3b516a20ebc5b0839d16b20dfc30b80d50c8e190c5b28b71007e06dc087898712b2288c72b4e4d881a1152695cd2b1315392e0f8809d013239345bc8893170a) (ReplayFast.packedGroup 6 0x3df27eac5530fad3f4e27887609fa33bfc4794fcf9172101c6e0849c9f9b21fc2d288869f97108c4794fc98aa61c9441e87ce9f8f154c2d94fc59bb21bfa536ca8114d93f0e02381289f831f1c33d4a69955229a27dfc16b092d3ef60cf83ea9f77175438f4dc191ca37044734fb98ff21fec0374fb785160fa24b5c96b00f13ed615c82969f67144c28a84a1097d0b5616b82d506bd3ec636088f492cf016c52089669f5f1b142fd4fad90fe16044424fab920217047808e8694ff29fc5408a4a9f53071c24c4945928a000a7d3c6af0c29251e181805b128e27226d8cdb107d127fe54889fe9f4b0b3c166835e9f471e7c32988b29f431e7c4564f9f8b6a13242974f9d9dfe215a7cdc67f0df53e666898eac9f2f194c4584f95856a0fa210cc2190e813e4e41188f09f230a4c1f44f8f89c218327c6c987021d3e262648f889f17064c0b581cc9f1316d42954f878f3622b2513ca99144e17f277ec85514b73bf452d4a5f956620643b28a5e9f0b1e7c4584f838aa212d27c0c9390bae2212403c3f107d205bc6584805900a01b44034a039542280a7bfc8bb0fa13df6114837494bf2a6452f87409ef71df47554f79886e0f327bbcca111e63dd62158bca9ee708bc1be4f7180d601a44044f6f8d2e239c6e6c6790cea0b140b78cd300dd25be06a896f1ed1114e0d08dcc88a3114c04384509edb1b3c47a4f6b9e02328274ec7291d393da606a86210bfd3d9e79488f29ecb297c54c8ab311e53d8e086810b036e2ee401f8c149ec313cc2d085af11013d7e35586a900dd3d7635286a700dd3d6e35c86ff0b1e17ea243c48708ee0dd27acc1a508a93d5e45f8bf89eab16042ec4f5387023d46212835e9e9f1e6c6434dd78072375a7a6c025005217ba7a5c63b1b693d2631885ec9e8f068430a4f4582de19ea4b5caa112d53d0e25585589e8331043238c129e7f00940bc8df894872bb45214f3d804a00a42f84f3b8a0a2d82584c79916113ce6180885e9e6f0cc44474f35849e1d7252bca9914ad3b761958edc9deb2acc4c5ca991315023e04786971de93ca67948ab48a0b24ac2824f33926a3742798c9351b893cbe3e6867c941b2a645064f2d8c5e327a795c0bf06a127664fb89d89e53332439f4f278992032430a4f058f9a0fc2778c81910262de43928b7c9dbb01ec02e8ed58162053a768c01309de03d430a4ecf8652223a762ccd91bea2de2047cb75011e39ca6b5c5fb0e7e32ee6648a289613027c04c8b0d00fe14bc29884c109f52b0669788f0949b027c04e880f1046220c3fb8b7c811f023c5c643c7996627c2047ca4d1dea1a845b88b75078e2db433f86b5197622e445a88d516ba2df46b58b811c4e023a556caaf155a23c2047c8130fba2c240478ac11d462ac45548a3114d23ade72387b69ad7027c04e807d00fe37446b54cbb9dea1a845b88b6d0d6a29341e3867f19762e047048dd116f23b3c5b0891111e22acc5568a99155e297c5228eb71d8a2d6476888ae9d6f027c04e807d00fe3b5475b88869d8b1d8c3cd8ec49da30ea44558b510f3206dc5b286270df53b3e52685051de9382604f809d101e220c76987f716f2208c5be4cbb997614145b04cbb921a2db435a8cbb07e635fc5ac84311b7a2ab455789eb115e0dfc2348467036e0c045a883bd16a932ee4258b6d0d6a2dd402f806111ca1f6c4048e09084610c42158b5916ba0cc465d83e89c13243404f80991c122de43b288191bba23d42648ab5150229fc42a88570b820c045b28e6996aa1e7c2974e09921a22bc455837f0ec61e4c3ca8b6516aa0c0473d8a7914fe2abc5408aad13e236746de846d16d22d640db8eed16a1293677a86a116e22dd41e38b6d1dd22b1403088fd11be234446d892712562e345c08b610d6a29345b48ce91d9e3c9c30684c91bba2de476684ef098e17bc1ce8f049bbb1d946fa8ebb11e929367348ef50d422dc45b68b8d0d6a24ac5b089271702234446f88fd078e027c04d80990cfe29346ee8ab315622ab454c8aa9155e289c51889eb0cc204ac7688ec116ca3b7426486030bf6032430e8b51024e048c4528e089dbb23f404f809b013214ac29785e90f3e2d54180846d114a04a476e4ec18c323b026eecb6d0d6a36746ee88f108562d645ae83311de1293635a8a4c9cd33bd43508b7116da2e3435a892b16c2249c5c088db11a2237c47e8b75078e3ba433f837f1e4e2da47348f2916ca18642e086f7149b291c5268aa9149e28c455b86611b3a04ac7684f2986fe027c04d80990a5614bc2f4879f02522d541c68b509cd32dd42648e6916f21d9440c89511be939a61bf805f158a2c3403f88b10f261e542798b55002a0e341028e6916a13c9e767860d11621d8c2648b6d0d6a01fc03088f515662ad454c8a8114be29fc6fa8b791d9a13bc3a687490f2a2d942ab87cf16aa2df418087dd1cf53c9640787ce9e4322f44474f0b8c56228276bc81917013b46211843108563b5a767c42300f60174218842b16b22d7419883eb02a202b43074cff90263c047514cb3950229fa64bc76f1a192a5e195888e94ab0cbc447445d885623ca1e3c3c708ba190c5c24a239032134c507cd9111e1261606a83831d5a10c44b7ceb506c1141604e809b075e33fa27fc96f00f111761e388910d422e221e3cb6d0136026402e806116e21ab42f28f0b078e))) (q (q (ReplayFast.packedGroup 6 0x31c20a8350a04f03543005025a04a2eb41c98b90a04b0e2c1c48b8ea0472f643f28bd4a043314c3418c44a03f06640e6501d85ce0bac0f7501b845a1d8280ccfb90f9d405e04585a9202b1f6457a8294a0271e3c3ac50118f023c5a807c5ad0b5212d2806c03b006e1842805c1a301f540262d185dea00f18847565005836e1bf27fccf751ff1400e215843717953dd647a8ff71ee9400663887e518bd3ffe7fb8bdb1d462f627fec8110f693fee0cf814e92a7254c5ba4ff997c636f45e44d959b2a31ac3f28c589fef10dc47a4ff58b8200fc2894e4b978e31a47258be09fe71b8c2d886e7010e068c423874d0c213fc62d888471fdf021c3744fed804e00941a946e58e5a0cb444746e38dca02243714feb810a02043744fe990c621ac3e74fe78e56223a7f2c1a301ed3f8e7f18fe50c4a18ac5ce4fe5982a18a45cb4fe3989e2e9c3138c1e9fb313142954b3d898214aa598cb3d16613f3e0d180fc9cc31c9c3ac47878efa1e1c62d4e2f865a223c0f1834e9c4b0d441ab832d0409013604c804c83b7082c0fa827b06c6076c4ea4e0d9bea2eb41c18b8e9beb0e341c08b909b2b1f7c3f58c569b07311c3148b9e9a63311c3418c38969b2e6c06a8bd0967b2cf4613862317392d262f7817b0bd52d16078837696830c8415f82b30fa12cf630d862917312ce6545861b15312cd6515868315152ca625584c316512c76008832f16392cc66278c310c3a2e9a596c03b00721d82594c7cf15ea2032592c37f076a0e745d28bdb036e3832590c76517792c7605f8b1986a60d4458ac2c104092c463238b0d8f2622c2585c4250702119a580c55509692bd63e782b90fb12bc60db838d08dd2b96212838104260d7c6d08466959b1bf453f885e959324bc7e74ac59222398255dc7271c5d2abe3b68d30955322dc7124aa392063a1a550c7651be9005e57c801695332b8454c4a9195b22a42547cad1151d2a365808a8c95172ba45454a8995fa2a22543cb05150d2a0657a8a8094eb2b7453a4a4f9592293a520caf1148128de5768a3694632b345184a2f95aa28ba515cae51455286645c8d82942f110c6ca49e9958a286201acac3142d008e011803480572af40154019803227a2046c2db1fb10136011804c8093008c024404b8046012a021c091008501060488040808b02440224043805a010a020c02d008101160168044801f003c046400d801a0232005c00b0119005e5a0801695332ca400b4a919642005a547cb19002d2a365a4801695172cc400b4a89968a005a543cb4d002d2a0659e801694eb2c9400b4a4f9622005a520cb39002d28de59a801694632c5400b4a2f963a005a515cb2d002d28665868016942f2c2c00b40838106005a040c081002d00ee01d8016807300e400b4035806a005a015c02b002d27a655d8016810b021400b4037806e005a02dc9e900b5000e4f48002938327a44e0495d93d2257203cca4100f127ee5208a1892cb29d44b2494d94ea25324a5ca751295266e548899a92932a444a449a9952226a24c1ca91130525f6548897c92b72a444ad49a39546268a4fccaa3142d26ee55189ba934f2a8c4d349b9954226e24c0caa1130125de54c8976814f2a6405349f7955228c24eecaa913b927865578a2e85b327dc16c497393ee25ca0c8c9f7032127164fb89e0932327dc4c84971949e25c24b4ca4f12d1270e5278a36934b293c51544a79502129a158ca810561076e54081da912f2a2c44b49a3950e225a4ceca8f112d266e544889692f32a3444b44a793f6129a4bbc9f9094d0b664e282d88563270c15841db9346076a4b9c9a503b506464ce819092e3266c0c840a792ee029a4b4c979014d01e64b9807892cb25c403c405b92d2016a4b1c96300b525364b2805a80072534001494b9296000a4a4c9490005338e39688bd19c5201e45e88069c5f003c7174ccf805e333a663c031198d370604d8dc09ec300ec7b04edb81623b6a768c00f1da138964978e249b6322f46d84b098c8e2c22721c3331c853f8645c88e69f470ef47d14f7386663dca6c1c32b1b0538e63948e389c771ca471d4d9591723652183c095060d337e3928cde860b02541824309812a0c220dcc093037102de00e80b68607025418141fb803e07ea0fcc01f03f1037e01780de81bb00bc06e421d8062087210fc031043d136601984d889bb00cc26e44db8066136a25ec021097912fe01084be8b87025c2e140438036010a020c01b008102e600e80b88b8f025c2e345c5812e1712022c01b008933464458cd09fbf0ebc4a74fd9813a3f627aac09f1ea93bb631f8eec9a3f00ec68f4ea78f2a3a9a709c91f1c2538fe01b8e3e8bbf027c2ef44fb807613ea279c03b09e513de01d84f689f300ec27c44f5807613d2026c0350099178604f85e08bb3027c2ec45dd813e17722edc09f0bb50c8604e8320863f027418f4325813a0c92193c09d064d072e04d81ca809300d402441d181360742025c0350095339e1508ce6839b026c0e64cdb8076336a07ac03701e903de01b80f681f700dc07d40f9806e03e211bc039046d08ce01c823281fb00dc07e4323813a0c8a0e7c09b039d08e601c8238846b00e411a4cab917632aa263c029098d081601382049f17026c7c54f438aee3d0a7abcf5718893f760ff8203052d3f6e3118eac9fb30acc1914fd78662) (ReplayFast.packedGroup 6 0x447e88f8512a367107420f806e99e72394471841d083e33ca8d8c40f08223d7c037858511c546be7a2869711ce238c20784110b0a01ba8d6c1450cf546ae2eb852ea35312a427d51a781aa2eaa8d2c3eb056e0fc28d1c3f915c946860c9871a84fb0b4c0ec827ca33f3bec1f782e51f6946764878e451dfe3dea8b3c6a111c6239c162916700de160438c8723090a466e0cc81caa2cf05d40bc9166a3330e7467e83750152113c07b5197873a0e6c59844bd8aca12f28cacb71001a002c545509f8e4a427a8c9c39d06e94646318860ca31f296c42b518d833603d28c5c7270e522a028c4c229074e09aa675d02919d54056445888d2029461e262912aa30b003400780369abf1b246af518390661d6a8c0c6110b5a347a8bfc62b0c4230c28bec097012214545b1517b8d9223c28bcc4b7225945de3628c28a2eb16c442451738636220a151c92d11cd09fe350868f1885075e0eb82a304fd283e40f84cf141d45c63bc8bbaa2df24dc81f516d821e45ae4c88a2ca2d324dc68c516792521a842f987230e3a168c2be88ab0a42176a8b2c51b22c712a426350978d1e17b2368d097215517de2fb86d0a2c312bc2d384f2a2bf3ae4686515d91e23a8c40c8c60a2b735dc7565159943a170a8a5d0490d4e452a8abccb310a9455604b809510b9454e21c9151904223ca8a4c1730e453ba67749148a29f009401486a10be53ba604d809f1dd21c8a8a6c6a10bd9452e82490a508323d728a4c09b013e1c82852c8b52149451e2da8722a28b30147968bfc993f18d464f51438f1a22c28a0c38d21dd137631384dca1ef0ccc87b49ff8b82189c84a907f0dfe1a2488a44bf897e27fc4b1513f85fa217a89ec38d036e11b289dc20d0e8144e62f59137895644d62bb84c6a26710ac8755131899a17ea897c1b502ce1bea896c0b50be144ae31785eaa25318cc2f651278d2e17b2794c5770cf5134641684d11e52357a892c7631161448e04b902ca243180488fcd4b14152c363298b0c9dd703ac31f8eeaa23b18ec64f511b93c2291288cc42b11e9445e37f9081222b06b44b651138b42177287ed0fd0ce9444619a888ea20f1a14883510f8c32170476081630dfd44362de87e110a9442e19991098e5a223a883c1310cc1441633085670cc9440e39288b50d2e223c33a8335066615545965101807e144287fc6e921fb067c33d49a1837225944d0456d8dfe15b437d50fb84621d8287cc4b7215543de1158374a1eb0f344ee89ec89bb00fc28984dd0a294156019802d20aa2c8a020c0410a25417e410905ea1e710ec21c8c98a1e316dc2678512a1df10ac876c3f921d706dc23450e982ee04a20c5c18b014a04ea873c00d146143960068a88a0ff1a1c83f50e3814617f2870c82318c9437e2db86fea1bb02d47a4401d8c62192c5cc401b803a006c081810ca1b702942fe4d8b8d9a362a86cc6cd1b22357a861c6bf2185428645b869711c6239c8508dcca1af1e3c6ef50d59892434e4118c4aa1a331344098c4a9b5736ac47950b783ca0a526a7c9d115620d8447a80c91a9d388685b8ca51c41433e607842517c14336864822f0c2a1b7c85650cb8c7a13a430850c9845e13c485650c78122025412550c59b4e277a861c5910ded388645b8e209ddb2d645a88eed16d143063928f7ea17f18ec82950bd903230124dec13b137a09fa85dcc591026315a85ccc071026302285bc8b70d3a388a84dc3bb213542d642b885505ee40b2859c72d05123dfa858c0d5171d42be0cc8498a15b003c0058038a15700fc28a50a98fda16fc42a50a1883634fc66985850cf642842f850a780b628f43454dcd916e239c6e688e2a14b329447250a38b523d0a7b7c9c507993d1645b869711ce238c1628f3d1ede3d140bc806f19a619ec850c0ab1ff53d1616286971e7a22dc2f685f10c8e1614263806f09563d1284fc8330eb142764098ca0938b271455c509b8c7e22ba84ccc491032313284bce05131942562e086270ded424e35780c919d1137625084dc99ff1f742e08cfea12317044098854a11f18c4455508d96ee2cdc4b6508b8f16305a844c03f036e043a843c633210b03ac307508392be4206340907f8b761bda83ec1a30dcd41ee1808466843f03ac1bb41d5849609240ea821ea0f3084c73c507798d6170460d50759e261bda519c9df1466391c1e550739a2623c2838c957157141be2698d6aa0db10dc65e506b877622ca834c43706c1419e55888f0a0cb16bc2795063860239ea830c5a10bb1417e17b885ca0bb10ec21c896c95fb2bf45c2904f18d925fe4a5897ea0b71e3445642b183ee0fd417d8277056141663259057875222ba654c137195140fe325903ea0ab170428950538f2622aa828c09701261bfa827c8b520921aac3548ca5209b34fc472504b988e30a43588c3896db2db4007800b001a28aa572c30115c940fe1dd88ae9d6f27845338eb6827340fc09c42b18fd20ac2824c8b511c6239c20d8ca4a08f334c25a90458b0a160c4715043837225344d050418066165426d80038006282281fc995193140f664c89f90a7940e681c903b186e1b14613503b8d6a1aec612503998a630d43588c449c2f385c6275037850a1f5281ac5ef09521842819c5a30b5a14ba818c42507f2119a817cbb10efa3022403c293100d40b62df85b912d940ae4488a88a053)) (q (ReplayFast.packedGroup 6 0x347492484171aca471c44588e51c660afc926c5871011471e00289e9069e0aec7af4d65800a347492484170106239c8e3888b06420d3c12e8d65248d34760028417010200e401b808324aa4934473888b1a3a4942926c005007200dc926925306520de2929c005082e493424e89e924b6429492a92490102020c92888e50b0e20241618357018a494a92dd255082e4964926849ca4b3105c23d817702e6239c92bc88b06a1495620b924d0929494e35081cca4a322e422c524f82ee0732924d249249b0ebc923524b82e20542924c00513d224bc20b8081007200dc0419249063a0c6c9258f5f11d5492e0028df9040a38941a7817b1116239a924c005125e105c5648495093a49246e08df9111605cc1a8524991ca222c1bc84589c6738cc923d23f1511490e4078819165a2902920c35106aa0ecc1024e33800a00dc01c8cfd151e27a4652841f0fee005c3ff88b50fb602040418023150e490422b8a910646243c719924306a20d3c0bd816d040a239c50c826d125228bc3b187950f3e2a2c5208a75103249162e08f6aa487107c1d98205018e0d52719c0050fb61fdc00b87ff13d232949208a91150e107c51b88b5010602141959243145e0cfc1d98a31248a239c7ae8cb7151628ac71986b5202a203c8ce524591b6229c2f65243800a1fdc3ff808308b60c8c4f48ca5083e22d492188db018e001401c80231c4a09b445185eca487107c35588e6a483001420f88b5010200e401b8083247e2a2467e83af1256239c0bb817b092e0d441958458a47f224c51b523d8c2e403459c514b800a452a91dc399040948e635d86f6a46f17442c4514b9262452a7ebc39f08863f5a91ac39f06f548ce06a810aa4631e6432688aaa45f1934829522d8c9a4822915c79b1165478645e8725107e4782913c19b01ed47ce3628ea295db1e446f146c78d6217ea012c0d3004900a609a84290321009636385fc80130bec0fb8242800f32cc7bd4005800a0024003802915da00941ce91e49be303246f851cf8d8a17f28c4c6c511e9453e35885fc9fdb24ac456402980523fb27a6c79523112c1633a8ae98b621f3a0c4c187031223d2570c2df06452b6611a808701ed2b56174823495a3134c8dd402595da00240038005004a47924e5c9ab1395009e2c785c6804b00240028007005200940138353076a293c1aa922715a22c1456c8a8d081a473c5708ad5229e2ba256cc009000a001c56c91cf15312b6656c8f4d0d76190c5744ad9a3e62b644828ad1086200240028007005200940138353076a293c1aa83f31e9a185c9138dbd15662ae46bb895708d206dc57486371d5a2b82914c40d06a9489e014837f1fd948964938dd0a4470c04910c5c110b9487e1538466a43b18cc2f7521b85220fc290cc749111d485e1768456a42b22d465c4da59b4a11a2366c6cd099e17ea909c8b911d1484640988f2a41f065407e520d8f2a22c2905c10d139e0d8a904c9350f3222ca903c2330ec110fe414896a81a310fc0688360a40b1a5c2f851ff8d6a23d4330842302560faa8fbc94d13c5382e4978e0aa3e70014003800923e647dc5464ad595aa10dc35d91fea29f190c8a751f38012001c00291f3205511c61a9847106a9480e251853aa40327641b151ff8c3a47328fec0db0bf947ee6538362a3f3185431784f4a3e700a4012802723e547de0148025004e47d620b8354a3e70ebc1a951f188020fa259ac675166947be21d8fb0a3db1ac476051eb88da058423343d987b20a52507c6cd141d47a635891c4a3cf24c447351e591262a228f1ca8f08560cc451751e185221f42014c009000e00140148a8911262bb28efc1a5033e0fb28eec63723b724dc6e2503d911a3cf63ac875d107608ca014d1cf005139c607481ce968318fc585c3bd115d2af6180824280532af40144af98e3e228c38d4add912a2a32561c30116152af63218f4c80c7134c77340298052009403185ee80cb04a40928195039d018e30b91df160a2b845748005000e00248ee8a8d23b63cf433f86970c8e192c5158add149e018c0328a4109a637945128a291aee27dc6648a491566197c2998ac3121a2be455e88fd11592af6445888d0012001c00287631ad63a244078abc9587222c4468009000e001476088f115f2203c4118abd9502019e3fb87ce80cb476c5618abd0012001c00280650ec61e343ca8aed002e28c448685c11d82283c01f8a49148e29145068d7713ee34b48558e710bfa197c6ce88f11d4612ec06982d7207901968ed888d0012001c00288ad0eb223f4493880f002e23c46ec8ec080c72b840028009000e47745468b05149e477c57491db00c613cc27b8089011616bc0e68329111622340328009000e019c0028ad1130a2a444958d67082e22b4472849d0f1a2d0440451df95c22c145748005000e00248ed8f4d0c96185c8ef8a4ea22714b48898530a3bf0ca41d78ad1130a2b628eec89515d9476e35d8b04a3b31fac00b51d783521bea8eac83d2029474e2d4867aa3a30cac51751cf8c623d328e6c0d506c2275c4d28eaca39706640e751c992221aec7fc51c7883a239c475888b05860d3a8e2c9251d81470e31685eca3830ed48dfc0c506a146f60358069101546ee2ff91b999761d0a8dbc9b30a2546d610980d509a61ddc01f8f69145228b46b6899113b20924087845f06c9) (ReplayFast.packedGroup 6 0x41e45f852979572255c233529586f22b541bb5031923640c2949c8bd05261f5a946c353069e05e4946529186560d3c947c409081601ba946c2c500dd45461679150a5171e54699528987660ed4024528793862ada942c2ed08b2022442252838c4241ba940c6310bd549fe2c3817d00dd49f619591bea4f713a468290d70ebe39840728729007149e633a8677117e064c0b5814ea4ef20e436d85b2831b49d445c86a71b7232dc20788e48273199432f818d02be04e293ac8b911ce238c2088cb6a4e722d4517841f11cd49c62eb86410e3149be3c8926d844e1d6a935c93524d2125c0dd806ea4d324d418d8494a4cf2d64006800b001e2a3a932cf2d1a0a497e0d180f4a4b70cb41978e0ea4a723cc2ce818905a2326291ec917181a242c63e491791fe245c60751e5865e1c941968b2d06520cac80a857b095e1d643b0823323c71e4440640218bae24e4391401f8042007c39c51d3958e2d3c4b351d1901e38028d9c0bf018e05428d8d1d30cf146be5a8800d001e002c5275185834203da8b3d10306be0d8410980d51741440e65e8c2a99e70bfc4b64005800a33ca866c005235d432600291b099d7001467550ad800a46ca852c0052309428600290a4a09f0014827504d800a459a6e6c0051b9938860028e20a09300148645019800a42b2806c00521993fae00290a09f7300148814f5f800a4122403c005100d020e00280829ebb00147f54e41800a4062040c005010100de0028036810b00140424039800a00e2718c005201900ee002803a965b00145964dc1800a3702564c005159137e60028f5e9b7300147ae4d61800a3ee269fc0051c81335e0028e30996f00146fc4cb5800a3582658c0051a7d2aa60028aa8994b001465b4a8b800a335a037c00500dd2a260028cb0945f001465248f7800a32d2470c17d02e20fb2003ca37145e001c32391e4800f001401c803b111a41343ae8a41145e185c51b8007111629d447088e711fa48fc5448e0f0c96190c493892b1532293c545801715222a1c26985c1036e1aec5508db90dfd238600388f7205a2382826ca2f000e23dc44592470c8e228c81688e111cd40b62c284c69b47131c2f84a2f800a28dc00388f70fb6222c01d802313d217ac2c284c7205a37e46528017145e239c6d1852f23ca00148068a99111a24ac494879f15222a1c5458a31238e1aec8ce91d0a05b001c6eac0c70bd9368e0028a3711ee021443785dd125247926b2c0c70be1334636288f0945f0b1440484c511c30d0c2f84007946e479400286a1151623dc46d888b13d2238472080170d2e00dc01d8a2f14ea340c6b28a2b15321ac435590a5150228dc3ed86471156414c3cf8a4114622044543915d1a3a2ad40038a90945f001447b89e9146e236c44588e11c82005c3508a8b0d2e28ac33f87db0ef628bc54c86b119a235964868a8699a3001430c85c1111a00e401d86f71492292c6bb8cb31bca497c42a4a2f800a00dc01d8615201a383c35786171512247c7728dd524a523de00280370076368c00b88f70cfe1a845458cd11512247c6b2923d24a62a747898a2f1532185468186af1dca29d2517c00519a22a246d180171aca23dc3508a8b123e48f49298a9d1e262a4c6a58d2d010a1aa42ee8697145627a47af829f0cfe00dc01d8023005600d400c86b1229e3b9437d86f714ea06a40c29249207a293c0d98ead205a2a3c1988a2f22a62a1a81ec6490245334647b86a115161aa46d1801713d240f45488e0f124a334454c4e0f800a383a668c00511ee1aac04086a113d21aa481e81cf15222a2c0428da30bba1a5c515867f002e00dc01d80230d62334453a92490c8e14bc3cf8a310602048c52781b70c3a1bec5288957227a478c543503d800a222c495904c99a3001447b869714561a8454586b10cfe368c00b888d007200ec4f486190b823b045248a4b1aee32cc6f28a410eba1d843b18795101e217442a8a3714621f741808a81152224ac82748f7800a368c00b888b111a00dc01d88e311d223f420b8a9119a228ac9238929150e40f454591c723c6185435a88f715322acc55b8d771e26496c53a861924ca17ea92dc64724b5499600288fd111a00e401b803b0046134c2e08a410dfe1d740d481b7114622940938a4ea4c715dc2ab43d9856e0f6292ec2bd06453596002888d007200ec3b1876d1ac9496e1a185ec99a3001444588e311d20204668925b0e160d0c84b525b800a020444588e919a2238c20b8da3207b00140408085127e1ba4707c6312019368e002888b010200dc01d808513d2358492d8a911516497447188e911fa249c1f98a871512478c81e8cd10dd2383c5278391036e368c2344cd1911619e4668926182de053a81ec00513d2222c6b08a91150e478c91e8a8b007200ec0118a2b0d6a23d45598da724a61d8c1948341067609ac81e8a370ece29028f1c43123c5497692e8a36a4bf29044078760a4bb00144f48f5f11161074720892723c9496e44592558d4224b44715253914222445468d1d06522a441c28a8ea47b001491e52498bd217942955243856a0a528e3c005248535963ae8a409a3b347449592469a3b00149248017082e020c04289e91a3a35941bf83af07560eb41cb8a890642293c5478069057e429447588e5111222e45438845145e10dc59686a114822a2c3148aae9acb)))) (q (q (q (ReplayFast.packedGroup 6 0x2e22030cd19213603d202fcebb11f10176030805f1ce601f4739806100f62da402f845b1286026c3188329073a35fc447805d16f2450c5c0893d102622d45be405d873a0ca44118a4d16fa22f402e407b80f639cc02f806100fb3a9c5bc8a4d1d0501ee7398b0916ca250c5b88eed16a206dc35d85f500c2017c766808f101e244422d8b5506520e3401f87831cf62e0403d8b7909a637b44c38a0b022245e4288407b811e026c04f809d00fa01ec03f878d110a33643ac84f30952004c95b80f70bd6115445383769cf71e0c01f838d036e0c042e086ff1492292c4d88a0d1966092c85587351cf52c262fa8e7300be01845ae8b089e2303dc94a4eed9e2239ca76bc64b22853b364a18b711d9a17d430c861d16ca2d441d48b1116132de45848ed69d9b185c1ac894316e22da4776862716ca3b345bc881917022e163cc8db2855f0aac157846e8ae715cc2b7870081331afc86f405f9ce6018402f80991d4e2d543c18b6516bb0e74588409980c2017c04c8b790eca1da45c08b0916c902663b1809d01322d745c287810ece2d545bc83991c792d763b1839d116218ec5b287690f062de47538b54958b08141a7405f80be10ac5628b5c9e3b1ad44784ac5a5ca018202fc893170a017c5bc8061158a2acc75c8741040e3c74972c09b12a63a0a78ec45b00fa01ec22a8b6d8652464a4a9c8b91e6d017e030805f16aa3a9c739405f92a63a0a02ec07d00f6017c02e842108aa0d3c1ba8b5983ba08124a9c0610476224c5c2832908b601f403d805f16b222d445c8455073a0dd4117820516320d3c4a988d3115d2d6603083290136223a562c94316e22444479406196b201845aa8ac51da62de45b68e729dbb1fbc4af4ed387021dac109874114ca27646cc4b6d9d062b145ac806116aa0e04218894316e2244478888f316a22acc55c81b713a6255c65f846d16d20c0431892251701289e5138ab2958b3a0c5ac806116aa10c44a18b711222203c5628ab912ae224c5c28a4d16f23b4c5c08301227a3c72526c8191702249c5264ac592862dc45ac8e83158a023c03d807d00fe250c5b892e116da24446de86af1db94a7e45f929ea5c7204c7e88f7aa5c3244435a8dbca57312bc27a406180c239ca783c7f711c501860308b811e0e3d3a030ce7316b2250c5b892dd16ca17040308b690c324b845a8864b077a4ae2970c6bb0862244496fc1b71b123ba652286fe80c3023c03092810c623ba47a452dd8c8e366a781c6bb0c3a32fc75a90269df3457c55949439df2250c5c24ee99e06458c308494392863ba278ecf1116a13be678e8ef8a5b71b146f252d98022053a96bc03f1d614b5645e8efa99e70be467952d389a637b450552d1819235ba967ccfd08ad1b3e06986cf0bf94b361cf8f7c9b17352c6968d8aa5970534964c8bf0cf14b1e21a81909287250c5ba52c58f12279e01f838d13cd3b7604d86791dba223a1fdc3fb08cd4b0e1958354a583204c22e4f1d9dd224a478e52bf8aaa19d2774cee91e394af614a87d89dd3190c77452bb8ec21d6412b87a8a55b10c465f4ec5886610d421f4eb3835a1bea734c4b109e939461be825706ed026e5ba809b1ce5389e0a683ee93d3287c2e2480b8c3e41ba04dc09b011e01844f489530e5a1cac4054da399922ad45514cd9813e027402f80611da639424f4c6471ca617c204dc08f0bda336404785eb095a17b404d872d101702fc4f4409b96f22df47598b8d10162e044088b750fba1d94030808f0bd612b42638e271b46027c04c809b112a3a8c5c48ab3156a24ac75c8cb316c23b147bd84c91cd1202e04785ed1016336605f8cd89017018404785eb095a131c3cc8e27124e17b404f809d00fa017c03f80bf13d21cb44058f3b9092220278cc6e70c1d3c1e4938e829de706dc78d494392523a0a04dc889013e026c03e807b00fe018435792ad0e362da45b8860d0c1e1ad44a184b116da156433c872d015a27a2778c76f1cf9250e44489429d8f053433d4e27971a22bc455808f1b46222402f80611d8e2e047788ef31712238c3ed88090e4a389a763c8ab011e01843cc85eb1ca712b42634e2796ea2de442583af07660e745b08b550f4a2d647bd8a5b1d8d368e44488fd1e0e2e2404788e31b461fdc7138ee91ca5389e6d18b7511fa3c1c5c488891e322e1404788e30fee2e043928b790eca2e0404788fd013e026c5c68e2710322dc431b864d0ca21c7c5b48b6516a21abc9414da391fa3c1c5c48889011e238c02f80611b462022752c76f2505368e6d18b8c9c1312b48164da39e322e1447e808f00c238243938dd112a6191c6d14e0991fa3c1c5c48f19170a38245be8889011e238c3ed88e7013e027403e807b00ba01fc5bc8eb3109222143b1879916ca3cec5b48ea514ba29a43da8533081a3c440a78b510cf64a0c3628b6c9e7723f495d8b7112223cea95dc6371dd13c1e7838b8c815f02bc44752b98136026403d92b0a56f0cc4790443d887a208447c52b59a961b32959c2070eb94ac60948127015203f2957c42311e94ab604f809b0d5e1aec38d8b70a55703142f64d638a5e46a429842db88860e5c03492a902da05cc65183e7092622f416d8d63069d4aa61cb8350a54f106c51752a58f364a8e1d388aca543103494fc32b07d14a763ee87b4a537241c4785135992a44d294ccbc917f2) (ReplayFast.packedGroup 6 0x4ece20a841300dd4ec67a4928102f2161403753af8cf219d40a2854d00dd4eb66fe8d750ca61e929d5c6b50c3a26127dbc8bd081e3eda9d4c79f0c8e0e9c45853a787320ca494653a5a74a2e541c28b90a74b0e441c58bcaa3371c8c8cd8718a74734fc9c893a191ca238c35490aca73f22e4447539d856e0a62715cc2b075e30a47158819112a30cc495904f185a22bc3238c11273a190c613539d8fba1bb448685c110aa29ec53c8a691a5a338447988f104e2108c81c918d1fd54e6e3c98feca72f24949cb5331a66223c24a8c82312a239e29ccc92b209d4e5e180913ca72b07fc1a7539391ce238c9c8c80121594e3e32191daa71b225461450658eb641943ae428f851e00329c5c8750e394e261f7819d02a14e1e0e5871a880b1014201806ea70b10449c1c40f00dd4e0629a896c9dbf0d3c76f8354831b24b40c6521f88860dd2156c2ad243d4dfe1c0820b1b314df655889dd1ef14dee0a8806f033a103c14383e8a6f320d441b800aa54f4a9c5dd877518a94a9e3b387811779017602e92a6a4d70174935527f80ba49fa944c05d25114a3602e928ca5230174948418d80ba063293ac05d24e9452e02e914a800b017400250cd80ba4332864c05d219133ae02e8ceaa15b017485650a180ba4282827c05d209d413602e904c9b9b01746e64f4580ba3d12824c05d2091403602e900c9fd701747f54f5f80ba3d7a403c05d100d390602e8e40801b0174006400b80ba002a007c05d001d2b2602e8ac89bf301746fc4db980ba36e26b0c05d1ac1290e02e8a429e7f017479f4d3f80ba34fa66bc05d19ad32de02e8cb6996b017465a4cb180ba32c2554c05d1551329602e8ca495170174545404980ba0122025c05d0095336e02e8cda80df01740374a8980ba2a22517c05d145d23de02e88f6a4970fbc1f4819d24954dde621918918f94dd602e8eed0016003c006803b0ebd4dce45a87f70fa94dc602e86990d2a01ba9b7c6b11bc94db6062936b82ee17b29b4c3910c4622829a9c0c526a54d9e02e90ad11ca4d961618354a1cb017400790e49d4316b42d88ea0a6c722ec3e753618b0a161c2f8535f98ee10c4604535d8c16402a9adcbd3042631229acc43106c13d9e40c876f1ecd1c8638e87210afe176a9abcee719960d829aac9331e954a3e02e928ea6a701748df835319d64d46160934f82fa10829a6c2c505860d5a9a5c0c1075a38929a4c7270e5228c29a3c05d145e1f42873c05d001e439a937c05d06f21d74937875aa68b05c497453438c1e4d0605480f49f7b06947de533f886210dc6068fdf17ed4cf6446875d1cc24cee1758232a67317b42f88641098d4cde02e869f0d4601ba99ac6191bc94cce47c93319d761d0202fc81900be379a997c6950cf54cb6487932b886223e2994c7d70f9e0b9c14a53278f9e1f54396932585ca0a52991c05d0d361a7485690a0a4e7017493988e2a64348f463c531f97c6242c5fa4e2180ba24ac710531d94c6269430c86bb1bc94c6e10987770e8548ae1dc893524554c66269862100c632ee65d8600a62f169c2578556a62b00542a88296a6271e543ad4d0f8f2e343a988c01301ed4ba60cd92e8a4ef13c42e79276a61f05cc0e5530d828a0fba985c4e50c194c266ec8d9ca60f16f425d850aa60b1e744435303834a1c7a980c05d10fe21f418d85d51b7232c447540ef81de020297fc43706cd03860708080a5fb068c0d28376a5f7089471b52f9835e448a97bc2710f6d4bd6111826aa5e718dc30652f18b5a375a4f0c8231da520c669689e111ea23c432f82d70b3220c2977c0d523754bb62bc8558a5d72fcc3f58beca5d302b40a752e78706109484652e58ed21d9460e50a580ba002c85252b98e7e1dac3b28bc0a55b081c17882668aeb167c2ba85dca54308941ba529380ba0034007800b151949be0d08cdaa4870bac776522781e6183a776c05d1dd946d631091b4a393116c8e45011871e4042900c38325593c5e3148f16971324345c44b45866a2d12421c05d02da01ba420c8410116210a8dac38123694046314901090171dcc405519990223a928a0c331233144ce4889140a1df244489950ed923a43ba846c91d21d9268604989a0965312b45944aef95de423278bc3911e2d2d9648d8b64a1e318648785041894a410280bc5b1202d018e3b78062a3ef20ec937501b8e52406a8c6c8b92541462e39692929f9322ec7e444bd8c5a4532251c4a3097942de17190b687b3169c95c41eb83d60f628bcc1df248543e6056918ca1bf1c948c5509180ba0034005800f148141ae02e800d0016003c54844e789ce3f8280cc0ad244d3f8602e800b001e00345964fc3978608a46324dd780ba375a776c00d20313b362038fe09d4f10dc1af4e8389921d0a5bac8b7111d017602e8b749ce7262c4d8810f1be2091a72cc8d3127935c60d78e589a931ad434186f699b318fc6b84b8d807e0e341254b898d763a8a5c0c6bb16fb18046898d9c96f30ca4075839b06f12dc6009814e96d31e248484b6587f22b0a5b0c0c516ab0ec41a94b5187560d3a0f3c1e704652c261038d48949b0e744564943a4022992282ca0d21f24a021fec93520d5017602e8b8c813f186c8a7409d83be081204dc40d11d1023e8fb83fc80ff03141aa407d84420dd203dc3b10c9203147e1405d9ce601745b088950a0a)) (q (ReplayFast.packedGroup 6 0x3d4a65889517da31546018c57188e2eec5cf94cf9a1653368389132a99730846378c67178a30346288ba91a16189c1c681b7007e39cc55954c9916e5242a63c1ff0f4d36361768d8d0a36406aa62c5ed2902508a6c6c7291d423d0c17482ed010e00540088423096e1d8c263806b0afa3aa40a781f1284619dc45b86af203613cc36a860b0c0a17b46c6878d19fa0d2c45788fd29225304a61cd9529663172a60cdad0e7252fe5f68c5917aa315c6238c17297b204c92254bb912a31f26c6c8b703c236340ff87a89b1b0b7c17684230ec61e4444188fd127611dc99084491fc63634a3e54b98e5a52aaa5bc28d03dd52d64809454a96731bc3ee8c74a9632eec62a8c5717aa342ca57cebb20f152b647a88f328da2064a3754ab85da0b943e854a99272220aa53d39717213aa675494a5834a067433b4ea9801a375c75482e52943222c0f74ea98022053c33d4ea19d523a8429284c50112022c22c94a108a9528ea4085eca94317b4a4fc333292e031c100806ea90305b40a7546b8b56220a642cc85183e30c430c8c4e922b51ac63d891518f9512e6968d0a9d430224754808b08b20ccc22a80150022108c263806b00da15dc2be814f236219dc44488bb116e1abc36f86d70b623a8414c9481293e1e94110944aa93f11e449a8883115e11cc2f383509bdf30d46348def1845527663e8c6f12a2319aa40c763290251ac47a943915663ae4449948aa9371c64240871aa6b74d6c5dc5499916e32c44745497a766523e1cb834ea9131494a26c51b0c19245648a8c529d5322fca268337002a52243cc84c700da15dc2be8ea9291d5256269838712dd435686a94939d722254a455491a8f231f2a47c8bf0cea16c48d883d7066e3f7ca4750d5956623d447d890321a9523e3cd808b063e220c452834ea91b30846198c6f1d16319aa45cc57185231547458c16a91322fc8d8948787ae23a4a42d439284f2244a13447988fa11e4441546ba90a51ac63c548591fe24246284d8d9b1a50e2990c3ad237d36368128d8d1141245e48b9320a1c34384636548398ae208c62a548198f6224463e547da7ea31eaa35c903189d513645f8337289a513c8d883d7028a0f84a3e879f098a51ac037547f84262542a3ec7a528f70ecc9ca54659842519463a5479912a317aa3bc89518b151ae754946aa8eb204c3da547398fa30cc35d8c50a8e32254a22d445185151be62486bb185551b663b8c2f0d763132a35c08b058e3f7c192545ba8b630d2a34cc69180a31246158bbd18c22e845c49467a0e24e5aa32cc7d186631bc6288c67263a018aa31cc2f18ee318c635945d28c3208c6b5545f98ee318c4a88c6aa8bb318c2698c1ca8b7308c63b8c7118d246645d5545998ae254462a5457a8ae31dc4818c4ca8af240448c8c52a8ab31dc4828c08a8a730c435d8c4ea89b22fc8d883d7028a0f8419b944d098a01bc19b944f0f4607f416382632521514663f8c5aa89f1ca4447544d8f421ea43948223289707fc0f7544990263eaaa23c8e911c6101c49f54458d76311aa21cc59112631caa20cc471126313aa1fcc31287b224c614543b92362464600543998b6225463c51c7a38e206440990df148150de44890e4a86b4c3c38d5433998e0d7aa18c891252550be0079293285b225451b542b865622fc3e887f91ac24c36947930ca853066c05680fca84f224c62e47d58d323d223e9c7d511121f4a95fc8bb257d4f9e00693e6a84b15f42c187228743125424c83a1039948a61959228a84746c47a1867aa84346c433d8f430be1507e41a88372149245e48b8c0b120a31ea9dcc06f27664ee297ac1ff25e950762c193b2a8371ac430d85faa83322341a95417865e0cb49fc54158c664aaaa09c633281e03142f685831bf242b4a08c20306ad503e062921ca5f34be4236540d8f521d7a654c131195141ee490838f20f5502e1748232a4f71e3c93d54098e521c9c5475407866a0ccc0035405833e0cc41f88fbd056e0a5aa01cba918ea3fd4628530b8c5e4c2aa00cda71e154fee38593faa7ff19fc2f553fd8f2e138c64853fb8e0a17aa9fcc4ef00754fa60db8c52a7cb4f949f453f78e521d8441c883b00194f86278844b08924f829fac89318bd4fce2778760a7e30e7c9db53ef88860faa9f6cd0527d703c49e45391a4de4b32489c91318ed48f616f888282cf303c30b8bc718be1d8c3578b8b16062eac44c8c230f5200fc91e8f0b15362a7454f82b1131e3c4c4ab862d18a61b9c0db908d1e2e195c088856d02ce429a91ecc0f11fa48f44918c530e060a8e471939105454fa60d285b105da4f9e005800f150d4f962d881a505da0032156c2ad05f6092a9f1c44b1bae0ca41cb8449214a0de29f0c00d27a94f7e41f883d21494f7641c883b21494f6e607892118ed4f66442887d057e0c7a4d4c9a912c54bde97b83e8a7af0ca41cc8f7ca7ab13bc278800b00754f4e007800b001a2a629e8c329279f0e649db40df8146037a2a1c5430b6615f425a40278a22009c28a53cd84da09ac15d8322a7970ca41cc92a0a7931ca439380369a0f0e4c01f8d0711414f1e15d8320a78b191499b85eca787139430953c1906e0c4c44053bf9bb61bf29dec67b0cea067c37453bb916a1f543e781ed052910fe415843e9017208c40553b981820d429dbc22906f14ed643b886b058d) (ReplayFast.packedGroup 6 0x11e67a184ab0109059e75484230ec611e445b88e92846238c1f9948102de23f423b9127029e4ba430b8525114602c489b86750d5e1c2c22a845101160ba437486331a7a0de41bf816711ea2acc55c8da712ae22846058c4f21d62e9a0b3cbf918e2059c63d44799d523634a06847921aa1164942808b05d21c54a7086d52a06521432189370bda5204a1188890ec222bc1dc847b0a421e92a70cea921aa116404586e9290a3d24a4094231116542422c808b0dd218c47a494e10f4a347c1dc8611115e4d0423b91c0a9c318c4a4dd2ab0bda4d0405f93f90c2143567548449293643546bd94e0a1ab526c3578ea9084612dc3b194f52a2614942f39485074654143ca946521aa51e2a82d4b92986524447a8ab3156a295c65995052a3307c4a8ac32906a5544ea4d8ea929ea1abc25b9485074617b468c948108ee508c44595132a3213043cf95151eb954663d2950b04a60d3aa89d4b92986108c3b187930f2a524447a8ab3156a295c659950503e20d3aa82c73929ef305c62b8bbb188e2da462c54f58892544ca86549b88923aa4a7b8d7b2a02526c29286450f5244dc33a8677111653d49f887a0a9373aa4a788f430b3e526aa80c62d2a0153de7549505290a0e8ca8c85250bce1e9489b86750cee222ca7b825306a55466a7885ed1e8612ac89b80850f3e0cd4a8ac0a9252954162248ea9290a1e4c89b86750cee53c4445948129ee3bb43a8874f0b6615f42f054f1aa0a19da23cd40d1d5211e4a8a845905da0b7c38a94f123b65212a8bcebd11f55456a0684791af65212a88c397163111e6a068ea908f2116404582ed05be539c44189352909542628d84c11a0602a40414479a81a3aa46c695092a22179ca8986e90b62168c23c94850f3624d4441831b08e6389277cc8231df223eaa89c4490dbe18c40059437a86e4a4aa88d4852a1f24d468c550d8dbe003c0058e30aa133aa4a4287990f361e3449a913715aa346433a86770bce222ca7b55018c1e183485280f109d600eaa06cea91b1a115422882ed05d21c54a80940d0daa5424321950b8bda33f495580bf01ed542604595032a121e8429284c10bda02fc04155098ec22224393942301065204056909727a214943d455038a3653e2a06c08b127a1ba4a0695030f421e943189507874e22baa81c51b0982340c0788082a81b24f46e995030a4a181430393d12819540ea8194232a0b52042f6550391121d842f684a9017e00eaa80cea908aa1c5416f82ed01161144211893b29e252144998d7ea9e31c24385888292771abca7386e929e2220c47e893b1e921e643cd878d016a347c30880c901d653fc6378c0d18fa319c5e28c5117523084685838d0c4e3bd47b154ff912a53365f68c0318be2eec6238b9f290f533488c4ea981123aa238acd8d0846022c04382ed05d20b7c7a186750cee222444594810bda149438a948729fe190c31687a129f21d82a7fcf430cee520433a85ed0a4a22243b194b9290a3d2432588a311523e2c24e816f029e004c279876129fb5194a3c94ad29f7524c55954878a4a520422894f7290d53e625484f2a9ef3d2432588a906f253d605680f6a90f1e843d48761095200ec05693d08e2b021ca4085ed0a4a222c44482df05d20bb4045948729ea190ca5489390afa1c5426380130952053c3b0816f19ee1e9aa7ad4e7110611e423b8350a90f021ca4085ed05be0ba4176808b1b1a1144a4394f0a9e731bc4118c66a90f021ca4085ed0c8a18b432185251112521c00984a901ee1d8469e87a6a90f021ca4080832672050c0368421290d53c6a738883114624eaa1dd43b1812247462654efa8ee53b644a8c1717aa315c62a8c2926322e7aa75cbed11262fd2a74c3b106a1539e290857d0bb1538636b94e0a9cb38c47ae52078f2a481aa71c00b002d5386007800b247e4392a6fc213195953764848c4ca9b70ca470854d998ee314c48f8c7aa9af24bc44154d5a4c223a247fc8ff18f62404639447b88fa11eaa40c0ab2901534e63a8c0d124a314223dc47b0e4552e6a2b8c7d18ea243462854a3810e022ca6586070dd1521e445814f25d202ac69e820506a93a8693c871a884301ac03684209b1b3a84754800d1b1a22fca5c8d8d1d423aa400688bf28460f5c0a2833705be0b9417694a3290d52ce63e8c75121e3032a51d44f002a528ca59947b0f4a131403794c584020b1aa59c799110615f426354a3914a38baa43cd8d117e521ca114d8d9d423aa46c6800c922730846378c67186631d45d4931917bd23fe47f8912a633035498c548d8c0a13ca754c1a5033a19e433b88bb1e8536366c6872d117652aa6c6c2e505d2021c7508011096e1d8c7a18d8d1d521494a4694a303e253143cf87990bda5204a1188b7296623f41a588aea9675244357842311ea2acc55a8a57196652cc62e948318b22eeca588d9510ae1124a68c301180552ce39c88952965532e224836d299324f445754c5810e3aa42928011298a531e45b9484a9470044a6294a191125282a46d4a30ced3aa66c68ea11e860b7c1768087002a004426384f500d615f40a794230cee222475494c7291a23f444187a504be22bc31886430dd15236a6386af116e0b7c176808708461d8ca6494cb11ea2acc75c94932919532e00886d50c623d2430881ff03e222dc44587630f4a220c062834b126a))) (q (q (ReplayFast.packedGroup 6 0x10946015547aa6e23cc75d9546aa6f54dc40c881318c1551e4798ab5196621746318c1d1a1a30baa9bcc63104631aa1b8c3af06a1059e1b881672a6312b4a6bc8bf152d1d1636b85b282cf556c0b3858329ae55641b888bf098e4dc43c9828b2a8e223439687450cde54da3a2c8bf0fa60bb4a9885b10e8a0212aa6d1912a9a1842aadc1670b06535c1b888bf098e17a49b88793065610441008e8caab31e64263555785ca0b7c163555585161f5aaa9c79d098d554661686bb1895553e7968d052a9b1b7c852502b88ae0694815554b911e0ce419b8e30aa93020c22b441186561042aa3c8bf29560a2c7bf87d70aa6211aaa2c1a12149550e2d88846aa832a8c5f3553f911e1b941978080a13722ec0098555213554e6a9c953d189a243c600553d921a2444604553998a631dc4928c0eaa4b5364a658c73121a313aa65c90b120e3022a59c32d065e38c2994c91b29654ac616f8264a50b02249945135873254527eacbe701aa2e4a7e3ced50cf9330e19483548e2b0e6ca8a437182ce0dc445d8cc3034a199ca968715192a16c4007471586e222ec0b38cc30cce54b40d293711faa1a3c38a85830dd211547ae85b10fa645e4a924cc38e2a0dc445d81670b06459466185250a4e148434786990bd21a5c9b884c12a7a3f1ca1b91350112021c0d0819d2a6242cc040832f016544d6228937108b20bb48599539077640fc24092b09f8f22eca9f94850f3e1e4c7e382ed2a6211547ea8553226a0e8c56a867d25d20de27e3cfc721664a149f18454a50b22eca55952d0106532c942553f9176442ca9d4fd591760a24006872d1fa954f634b8799290954e645d953908b154461949510aa7706840ce8081066a02caa9cd4ab2a5a020c07d9285911a19bc0594cc38b0644dc26386990cfa004c661471586e222ec0b3858322ca1c540d286670dbe54b400790a51a06131a38ac1670b0645942f1860c86e3059c2c1868f0bd2178c38a8669034a535c1b886e90116115422c83a31a3211dc94284c1226a0d42942ce531d9d0dc6a6b8715034a059c9b886970bc617a4347858322ca1b7c6eb8611214a0bb41b894a308a24a14260925b075e53f69d98350a50b459472987610f4a0ee491ec20327660d5a1b8c7150dbe06940b3858322ca178ca6b8611214a0bb434794e70cd24dc43cc8f111ca6223c1b8845094830bb491e471582ce4dc434b85e30bd21a3c2c184230ec6535c38a84c10f321e7c3c99285075e4ecc58e835706a208041948a40a50b4f942284715a9ae1c540b3858322ca178c30686970bd21a3c2118763226e394c2638013002a363433e888b2a7252e4a9d94fd0f2a54449429206aa771154228893d011222bc422836b074e1d843d255398f361e3456a8f3108aa11440d08cfcaa0f541c62889111819541e48289031801535e0b394378d2e521238ac1670b06459434c85e30c1a1a5c9b885e90d1e022c04382ed05d20b7c7a194e7286e004c00a84c1095a363433e888b0ec2521438a8f110f4a080c2384f11926a45ca38ac451039e1c543d2893d2a0d1c563cd8883009a229438a8f10a86f059c34785830bc64dc434b84c7290a1e643cf943708a2371422882df05ca11dc23e82c704022c74041543788924f9649e8d7ea653022c22c513586660cd4042509b9b1a19f2815c089033a3d0c33e4f299256426a754c31b29ad36360b88cc3833a053a208d28f06a9059e89a81671176330c474840f08220f5c794806e99873aa489a8cc32652549c0b38d8d0ec640ac2608add95ba28da815cea92a4e1abc45d8423226e50dc33d880f0b624f941f0800f0fae29d48158725212223ec5598eb91a1a383c9e95329a26a059c45d8d8d05da0b94a559329286e22340a6854d2a6f4a3c1f74cc39d5244d40b388bb1b1a4afc6618679010628dc04283d711d2225494955318f321e4c423543791761f4c1f0867aa6530bb464a8082a057002c8155327833a19e289ac16711763aa4a98913511d2238c23b8454a26b54c40b38ea9117654d49938013001646c42d894812a6644d2993d5311b1a059c754845908aa4c9c29284c12a1a02147ae8d7b286d4c9e45d91370cf6053c03580691ca64ca289ad135264e131aa9ac6750cf244dca4095338a4a17b2a98cd8d02ce22ec176952d192a44d4041852519d954be5ea838b173d4c9e0369326aa5b0bb481b9326a05740ac5464a41951e2a345438a81002e28c4520890129be54ae75d8d0aaa5322fc66184790ce9549e00585a91d8f22fc7635525a7663b8e1978ee2a92f0ca4a4b550598362efc6308c2d2a0a2e8aa91cc6f17be319c83c8bc4aa430d3c1ab888b290219ea94ccbef25322ebaa8fc5e10b653f864228fe091ff23fc63e8c79120e31d2a8ecbef10322fcaa8dd2e90ced544ea408676a2072f3c8818bb4aa1331346248c4b17a6537c5dc54b5a7660d52a2ac3cd17e9246ea2a94b51236303aa82c4d3220153d663d8c6d183e30c46328d0b09a6538675d8e888037006c563542f98e21f7c63b540d97fa2fec602806318111c56091836d025111ee6038d0b1809059e6c68ea902ce22fca11814d07ae0f7c47484790cea1c54222847a8e2b059c45f8d8d2846053423c867507ae23a41ef8ea90e2a115c04184ad111d435641188fa8e2b22fc226847b88f61b5ca17447ba90a223c2568e0f1eb9) (ReplayFast.packedGroup 6 0x53140e651a38b3e02c4a5c879f0a4a24f46bf87452be256348d19502abe3319c62e8c75178a30345ef958f90323b4aa81d4b90e8a540cac6d4b9127a4eb4a7f5503a8de57c4a44c89517d9468e3579488a167131429285ed018e01bc05f851b0b3e22ecac790b30dca5672859cf5d1fe242ca3a2d1a318f9167e0588167096e1d8c34786430b3e1e4c3c68795226e131c2be956b2bfa1b5ca818744a34357cc750c23106e91d1632190972b2a22ec444956b0dae1b647f086af2986222cb0080bf23b63a840419329101e40740f894911ff22acc55a8a5719661ce48d08c588b3f02c432190970d1e167caac893300d615f439188af023a0ebc8cd459f8162190c84b868f0b3e44dc26387a52b2a15f4445956b0dae1b64ad58643017e476c041842128f5167e058864323b602c43219097017e031c34792ab098a1e7c290851b02ce1d8c994919b114a5244ac68841286a54dc2cf8745111655ac35786d911e2561cadecab32a463ae494c88952c05563645d958d2b7a1b9404195aaac072f5421b94b0ac0301b4194839d2326476c5ac8421069d57fea2e8c2e95cb2fe46348c77178e303c5728be0abfb1b54ab555fbaa4631f2a1ad59528463d0c338c0892901167e7a186710112167ca1a55f9886e3c0e1c38f02abef546c37086df268213d430855f58bb602242d194f0a3472fe46348c77178e303c8d18be0abe722941d4919aaa37546c30755f1a8ee22545dd8c0323462f52af7c329073a5454af6c88f03c62c6298ccbe517de2fcc5f38b9317924c645f854d3980a10945eb543ba876534aaf5c67b21fa3b52984cc4f190a30c49849238abd3313c60f8c7b190a30c4a298d9d1a263792af3c81908b93d4e1098f52abcb039c85255e3a0e21172af0c6d50ce9501ea03888eabbf42b4474556da23242f44785523aa463aecab6556398922facab18c00abbb2fc46378c4b180e2efc8998ba2aaeb55d48bf86231821576e5f2842b17f5576632292aaabaf23d4aead56110465732accc7df10ad2d469d98b509fff3ffcacc8bf0aba74c3c38e55d1815a00daae7cd151505433e8678bf8a9eb2fd4a7a842b181557365f7842b180957260d195c8ab9710c45f15453a8a631eaae4c19b0ced571ead688f0ab333a8c5f95541ab3211745fb954117d52c1645d8b04ab8b030c2f64b058aa62c12186c285061a0b1a574c8bb0aa62ba2ae1c42b2b832fac35d8be6a17b42f460455bf86520e641a7558dab7a22ec36c958d0cf156f645d85530dae19d2addcc491a1a3052abdcc2b1d5a2e82a9acc2d1d5a2e8a1e4cbeb18022f4c21283c88557217415588549f7f05bc7df54d197ce2f3c5fe842522054df65e68de517ad26a68288b6e83f326a40fc51a18e72215c6aad4d1177502c6a428697116e02c49be808921fa3d0c2a6913711d232c4292852111c624fc36c91a11aa94df6a428697116e4df4abd88e911c654d438590972b2a153485655b9aafa4fd2abdd4850d2e22dc058957b0f4213144719499127d564e0548036aaf74df4a428697116e02c47e495930f5254d4292851b2af61ba29bed4850d2e55e49be88b72b021c2c4715585877e2c629bed4850d2e55e4058937d2b0a1e829bed4850d2e55e435788b70162059c474901b2846238c1f9816f0a4a04ac47e893f1daa1ea4966947d2b6e53ac9be8ffeab6f2f544498bdcab6b0eac1a955b38f9e0b9c3eb55b197da32845ea55af95623fdaad6d5ad10322f6c7fb8bf2ab5b2fbc7fb8bd6ab57002c94995a9801a50b2ad3c1fd03dd563604388472b19563e45d86750aa617b4a9a958f2b4b021c423414982920202ac9c8bb0f2e3f243929137098e559c9b1932f00d620fc0cf955eaaf71c947e4860d1a0a1b8485293df1efe1d8414290b6aabb080c1a75553912a2f529bcc35104be0d52728ce5111160e641ba8253044200e40549134a0375574a11957f0bd93a864448b2d20363a8436c86d7001902c60b380b11176521434b95932aa61e7403585772ace19ecaca90fd11d232d4357812b1ff602b476a8f0707e64de4abd88fd0fa609c4a3e94eb2b47400c7ba89c5079d564e05895931176521434b88e92b431314856559f97c610c45e454c5818e02fc9d9806f298a0202acec611015238c2ac6c13f02925634037559b9da6499aacccc0f17fa3a1c60055978c22223c078872d006d565633a957f0cf5564e89b87a710661c949b15591a16e0df2ac7c8bb0cf254d442180ab2b1b42cc040558b884a2f7aac4cc2d189655846ce558786ee0dd401b822b214902c6a4286972af202c4ac2c5252b01560e83890eeab0322dca1191272aff067ca40557d912655a2058d4850d2e55e435788b702ce1d8c89b84c70cf601ac4748cb502563fec97488e307e602ac05888fd224e185cabd957d0f223b6aabecb1d06fe51f47fc8ab31562369c4ee88a117ea3de45ee557baaf61e9c1cc913504a60deaabdc88f0e960df2abcc8b72ab955de75d88faaaeb2e6430f8b96a95320ec18a94a8aae71b7c3708611168a429487b8e309ca3222c728557197ee10dc5ef520f82522c749078124aadf14942908718aadb2fdc6338c6f17be208c650556b8cee1c6c0c994f0aad32fb42158c02aacf44dc26385830ce955965fb842b1819558e411845caac32fc42158c06aabf002c0a7555d8cea54d40448f42aab7)) (q (ReplayFast.packedGroup 6 0x41647f28d6e9f7f58e4ae2806f1f7e080c5a84fbfac7258dc3d2920707463efc1bb88a3255655cab1cc6e12a9b18c4aa655c5ac6e571490387a5075640a2b1bc5b1108957161d18fbf06ee228cae29572ac5b1abc33d90fd2b2a406c7fd92610faa192c4548069111e38943ca9465065253baadec6d70db2003aa90cc4712323162a06d40d180d49aeb0991a12c4121dea6a8877116e58da43bd5312c5a5354489816710ee58cc2558015098649a63cd92689f7f34641d190590c623efc7f2867b11160dda934d3b3075e49a493582052a4121de0b389130026005425594d5095a58d4b1695312c721e343cd876310ee192c3188fe5127752446b790b290ef53540b389130026005425584ad2c6a58b4a9896390f1a1e6c35787632036524444595bd1afe464c6b7886310ee08d4ae4808b127655a444a9564ab7b5244ade8ff8ac731e6c49a8dc51152179c7df867b11162c627dfcfbf1ff558de49388e2ac6b22ec5825633aa0e31f4629891d181d58b6a6a89332c5a22dc471562d922612ac25686d90dae003cb1494d50daa1abca98962d0f1a24cc3cc87630c863714a488ef9120a58c644a8c029df331bc6108c671866559477c562f8bda22bc0b98dc5023a072ab16c6d50d5e24cc3218dc529221e343cd87990ec6575c5598eb9291622546bf9522aa6354c4489562b91e2208cb0c5629917656caaf5c88b07320d429c5d38b0e35535648984ab002657aca4288b70cf643f4a6a562791164beaaadd55b17d9575eaeb88f0a9974f6c63d8c73121e302a9edd4cb27b55896b128c7b181624446275625ac4a242c4848c00ac4b314c4918c0ea70723a42619382ac474a3c1f4562191ea58647519502ac3f2f742188c0aac3b300c6de8bd49917322c1c283891761586e2d185b1110558666038dbd17b12c1687e8b052b66003ab0bcc29182e317ca45931d188d585698e8d0c83db07b44474f0587c61f5a339c88d117e19cc7824f91866e3e42715c3371c55584ea9b88f0ac2322fc33a86790aee0514037560f97b210c4603560d866e513ab05cea310263e72b04c5ad0b621d82b03c3370e52167c116800cac0b0a1c0f75601866e3f82af9cc6918c64b4ca3455e198d22f1c6118c3517c2303c8da8baa9fc3020c04280811fc1541663a881318f9540e9af8bdaa5a730142188bd69f2b06dc5d04e2b85260fc2489c0b1117e059c19589130b0617a49b8928f1f2a1042489c0b1065622fcaf989131c5614942f38631115244dcab38353111e3b1c0f18f5c9c5702c445f809b065617b405f95e10bda02fc9558913016222fcaf9809b0656059ca819137098e559c9978e2b25a63d72715c6df09ea38ac87c8610a5a757cc25b80b1117e026c48992ab02ce17b4a8195670d5e44dc8c596010f3602fc3b195731ade524454b81e31fbe541ca58944925a622545e28c6728fe2f7a969cc1b18962e8c3138c1b18c24b4ca8254b197aa300c21894b0ac031e941d981ff129e5322a81c0bf018e540a489c0b1117e57cc04d832b0c86425c05f89132bc3513c56e4913abe6190c84b80bf018e059caec80b1117e026ca819137098e559c87e95e10afa1abc36b95731ade2b7404d832b2316003414683e90802466c49994ef1225540e1959502abfb0cac2009320abef300c3f28c06abe702c4af5c8bf01365212a81c4c5251e01bc1f4828715b952de0f88738a89330ac5da8bfd185a27845e74e2b9ade0e74ae495868b3f52dc0064321a6c656cc42340b181620c8445b869711c6228c47490ad0aee5654893449baad252c2190c0b102ce167c7158793226e131c0358583234601b43c694b90f2a12dc3b194490bce228c454835316322c74a8181f116b2513c8c988bb2986524419086af29823ffca7b9570864319dc93c814f0936021c1905449a34652e42f692ab017e565444488bb29865124a8d86e10dbe38c43578fe1045a464c07a8611099252447ff8ab329ee28346108c75178a2ea462885c1007e143aa7bcab519662254a7b54bd96d2315aa24c5ed2b2a22eca6180bf255652e4a4895731ade51245fb8c2118ea2f7c63794bd18a1512644a8c4718b2305c614944918ad55ceae480f6a927530ca5c893d1afe524c62e8c75178a3034ab892e318dd524ea5c8895188e30a435d94cc9c57167c0588167292638aa7f7c08b1fdd524e3cc91372ab201ac2c191a300da1e6c3b19573126a0ebc45785e70c9618c41a98b1916b2078c8c9888f11765244a498c6718422f145ef957118662ea462884d31e05524ea4989032b19524ea498ab3112a520cad855738b0601b40359137084255cc2f395b591523892ab9d1a3238217b405f95952b6a546c37086df09ea184407a839d2ae556d645d87632b6a35fca4890b3aa0e42caadac8bb0ec623f44529491069e2d648c990b3ab7a5504ac48ff9104651ba715c59f0162059c8598e2aa9db044c2494e51852a1f4a715d137098e01ac2c191a30f4a0ecca818e2b0bce228c32595b504ba126c80f8f8b0ced38ae3d285ed2556565445d8e512bee5244a3294771c5653b435d958d912a311aa81c06b0b06468c210893d06a253162f388aea347222caf550b3a3461314058879f075e4ecc58e90b30bd24dc41ab820115b942ce8d184c5276602c41d785250b3e059c2f692ab2166031ca1a806f11160d3c15a82bb0926) (q (ReplayFast.packedGroup 6 0x171aadecba72b6b1a3caec51578b82455aaacc8f511e2540c40c92d2aaa354dc479553188060ae41f453ef86624fbaa7fd61f18f553ee9b88678a9df084c1b254e79842134c61954d98b92220aa62c44f089a0032a60c69701354d8e6968d8928de342caa84e278672389a190c555096a4d8c2d78320a97b4dc42f854938cf219d40a2854900dd4ee61d693b8a1cb002c87251a1801a003c00593d30c3e29d2859c553106a4d8a81ac68f0bd53fa62f585f1018a19527e7d1a526e10c1e4b589c7060d24ee5dc8c4b20f22f4a1edcefb07de0b9414b416798ca3a24636406187b6160c03080b123421e4c3c6879522ca131c2f185e90d2e1a3c8c8801502ce222c49d8c95875e2c6249dc8bf1176524449e8d752925059e05891a10f261e5402683db0b061a6489b80610cfa24ec97485e90bc6131c009814f0326048c04380891ca600548b291910d1e1a5c9b8878d0cfe059c7e78c951956203c15b82b329ba52e4a779473112a511462f4fcf8f1a53ea7cac00f029619f224dc49b18bd3abe80190ce8e1f2ed46158ec3179d0da63878498816346841ed93710bd20da4757888b117e02c426087a507663c4610183529d5f468403083db0b0645948c8868f06d21a5c34c8763127602c400984ab095a130433e814f01120c84a6c493b87b6160c9b885e902ce21921b4d1a107b61a3c34b85e90bc601842c187630f3655648b2801523220da444588bb117e3cc4a488b19073a42ca1b4d1a100c20f6c2c191652322556400987990f3644dc347869726e217a434c81670ec619f41b4886525d2053c044808729ce2124788893a90cb104419582b52c450da68d08799226e018433e83db0b0645948c8879b009a394caac868f0d2e4dc42f486990bc619fc0b38763192a32acb1495551fd2203c41a8865056e0ad400792e90326537409196331afe0d5c1bf836929fe2254a2295e086d358cc6288c3318fa1aec7ca41998fca300a030c36911fa46841ed85830bc617a434b868f1d5e0664370963329725564009806120693abe3c694b883330f6c347869726e20da447e91a10cce19a42c181672c6652e47f7831b0f32394cb0d94e70dd23c440cc8849093232ee15b87d6922731a45e38c71181e2f845fc94df19963d4a43bcbc118c62f6c109945e86d321dc36a83db0cd619a40b385e326e20da4260891301610da61ed869726e217a42f191a110ee1b8436a8eaf0cd6199c33486af0b06059c25b876322ca131c72996390c22004c4479629298632ec3ca82e706d2229449e8fcf2bde4ecc1ab81f1297a225439c8c7d2ae236b2a5ecc5f17da2f5421b94c0a93751dc63a523d9776305ca5e8c469f9f10141f64369915e0da41da80f499771e94a4d88a5247a24f2574cd0d09a632ea43bc3db0d2e3f3c7f783db0b06459475791a10cd217a49b88877002a12b4a62879515d258dcaf7920695d33f3c1ed937110ee13048d094c50f2a013425685e90bc63abc33486af0cfe059c64a8cab15d2203c14582b705661ba40d1819902465374a77d4ef18ee314c61a8c5f1846303c5e38bab0c3239eaa77d541156e3c4ca7f8c51184230cc7608c74a9bb12644528492a98b3f3c1ed937110ee130475787631fe25314a6cd46529ab2254b0b8c5490ef0f6c335866902ce21daa62c3db0cce19a464a87d3051602c243bc0b110ee469419c8f5c9f9f1a3c1ed4eafa3420f6c33485830f321e6caac804d0026178c34c85e90d1e3f3c37090352bde3cc407a91cb1d5d3f3e1ed91a10b061a3c34b93710bd2178caac80130f361e34335866902ce1d8ca6294d52bde3f3c798893aa9ab0cac8d254c587b646842c187990d1e1a5c9b885e90bc61e6c0268e532ab21e3433386690d5e19fc0b38763192a32ac5748fe9101e219414582b7056a1ba40d1819902461264af7835706fe52447cad54115662adc4e98eb91e2653449c58f95286f5634628538b97ca2ecc60c8bcd1ea62fea7cac6191a1a1bec7ca8c0485cf0b9c1718760a4f35364934c90729b94686a1b83da922721dc8d2833929c921de19b828707e10f6e0b38913002612ac25694d52c6a0f6c43b9269095619d444580152a5219dc0099279095a12a426084c3271653bc1d991a1027e01bc1018b5106a624f4a6254ef8f4a53bc04480872b9253ee4228d6f240d53be33b814f29024984a7880692b694e2e32195f50e3549a63c6879b095619d444580152a52004c93c84a90ec646442618ef924d252449c580872b9208d41be90b2a9db192c955538b911649ae33b91a1829e5204930806924813be6321938a87b722dc474867b21fa223c1ed926090ef54c443b8913095612b4b1a94d502ce3be27dfc3af069d3be67df8087011612b425484ab002a004c26084c31df21ba4b1686311e92222c30891a1293624f49d9926aa93722bc58583a701e949ae04383b92c4e0c44a7680f4a34318c404387a5293608c48c94ef99f7e022c26084c30bb6021c35787630daa190c2f6901b29f623f449b949123421e5477c95d9279653ba8d0d4911116190ca6186af0f4a031c93591a11572255cade8c6f178a55946068c5d25c631d2adec89517da2eec62c8c0316ca2f52a7dc6432c5e1c8a7dfd5bd29721abc25684a90956005400987630982130cb16888b2c723efca4895c50f2a5194a7d9612ab8b24f4b1b87a5240e) (ReplayFast.packedGroup 6 0xd5aa7ec3ab29f95aae18b8492ad53161c33a5579aaf23192b53cf5319964c6ab51c19329014ed620493b4a167358485955799ea62f72aafc00d001e28da7e7c66b1f9d52f62f88b1906a608049b8544d981a31445ef8c33289a2ea2747d55f001e3a3aa26c1b724654e9e0e3871e960b1cac2aa8b049e5f05347978e26a48f01a4a5e501b867e3f9a7f5c3b1025209841ab4b51984e30cc5f3908d17f9272e0728036816302c4a3e435b999232cc40e8741059a215a058c35b0162272c62c890718b5272e05888fd290a22dc1ad889318e6243c4868c0b189e1a4c6ab41679d9a3faa058d485116e0d6c3d1823b0f421d8c34b816718b2315462d88192d0a59445cf80b11b064e9c49f8c5708b6105c47487db1ee22d445598ab1156a3ae46d38a69196632b445087b710ae0e2c16581d905420c0c4e5821c96a3315c34b88b71f26342c3579579288902c60b3835b0f42521434b8c5b2d0a2e7cb288c5518b222dc3209097206a5a8c498901b017e02c42c284c11806491c404944d07220a1c614918d0c46108c5574167a90a1a5c45b835b0f4608ec3d087630cae224c6328c7310322d4462793a718da1f74b28893f08b6105c4748f712d4e2acc5588ab51d7229a46598167253a3384854885710aa163425282cb05420c0c4fdc9fb0a755a9e6368697116e3e4c68586af28a655e6211867522562a2c8c69578aca31a5c45b88e711c6103485685850af654ceaca85f0a74f1a5c45b9273127e105c4748a2f0ffe54ca5a8c89306b61e84a4286972d0a2e9c63288b70f46190484b9035018e02c42c29651215a2024636901b2d2a080c5a8944d18164e9c6858c3117ba5a9655989d324015a8eb2896a180d254ca4fdc9fb139927d64fa8d0aad3f0a2c713569d85c6079411c569b84e23382b4cc2c1057a0992185c7ff011a0c2c9a387d72d2f16ac423530d94d24a727e0c1451f824c32b4ac9311d31594634988b7145e018447488b70d2649cc85688dd0ba25942b49c5dd0a555a46194908516f2087c36f86e11bad4c8e45b932324e5513631a86d5289a40d2b41d34d26e152ceb4280c52bc25a0c9b8541dacee4dc231ec63d281e507426094b2a83b503cb42941d26415a3e697929aabcf31d460695e717ed5a360b9817506a13e3e7c794b2ad172254619435b86b651f2b42c64925555a0e9a680b0acdf1fe4b37568191ce21ac47453b5850e08049da5605866e5812b27c33707dd42be0d290aea9eb0b941f5542185060fa21adc35b11fa521445b8f078d2e34fc78388e3196e3cfc0b794208833200c20c88eaa32b003c8ca54c19ac220dc81b45078756080c132435b8ec6593c3ce9485116e5a04b428c65183e31b44118697196a302ca6086af1f2625445598ab713163ae478981671a1a30c437094f506b602c4a11886b1db6498469f435b8daa313c10386af0bd617c430b86070c6602d45d381b70dfe141c69e811102120d6c5ee54f58d2e5a0aa60d485116e32d434b96812d0a593c3ce87630cf219d46e6913707b221ac2f8816d298253d4b44d2e90c295a16b409485116e593c3ce87632d0a1abc4498c55182e315c7c98ab31d72369ca4586d50d2e32d46238c030c4a22841c89687a82a2e7ab42d681290a22dc34b889329065a0c5f68cb50cf2300cab48dcd025611744358ab111d227741f983ccad0722dc93a886b01355a06a4287f700c222dc34b88e310ea59feb2895deacfb108c215843718162f74658839f1c1501f6199807cacf70c741d589392cf34ecc24a4b51865601b4204820316a256fca7f56678ff6599ab3bc40904060cac1a75675810a1562b39c3b703921272b38c939038233dab37c54d23154ebe45d93aea61b0cac986806eaccf102418c828b04060b1ab27d64f10d6521445b880310023294b2fd0ad11cd593eb278bc318ca1e9c0309485116e597c63688232cce2fd4b3788f11572255c34b8cb511d217ac605903507e619246278ba7071a43bab37c697206a44aca295667a90a530645b94c0accb287cb32565fa90a22dc03087a72cbe599a403c72d066e201a4acc05b12c228844ac566d905a135c39f4959993217144ac566ba0e24462b34c44f089a4392b32cc990b8a06bc37e564fac9e59943fb9484accb1e9cb27966511765214b33c6972bbd4ebe9b893aeaa674dc4a5e80c72a655956195928f2ca959963fc854d0ba6131434a8588acc7024c04a846ca1cf002c87356618b1e1cfab2fc7f70a9a174c34d8588acbb174c2c4565591765952b2dca1d0b8959561f583e9028a5952b2cc0c90215561e1cb832909ca13849f18b452b0d2c063958b00acaf08444178740acab0a2c0375653806600c43a156518a9a16221fdc2fb07f540d63209034813b0ad404e564f8f4e509c4498aa9116e0a8c34b93a329062eec6018c4710d60e3c03088e9013657841f98bed173e560c22e42a3916e1a4c49682a2ac9b24b4475564b832605ac0e556498d1e49c2b23cbbb1d862f52b22c62d0bd5590e07884e1007559069f18376ac7f0e3c1c88b8eac7b208c603563b97de208c5f85639817e17c2b17ca95153629a465987b52c5b31ac625907710a958a675d8ec2a0f72f6c5d6907b1795588e5f98ca117b5587e5368ab4abc3192464640e381c600daae2c0c106ad01064ad8040a97b031ca5e45c78a1a288428885130ad6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22d49a342db86520b6a240c48124b1432645c90c8a09308c48244eaf87823aba20cc92f08315c7e34b85eaac4f1124b134e27917e389a7c8c8bd1f2138ae45e8e2aa9b70e5ca6d5575913255d2a46c5ad29194c560459314813722e404d52038aca480a931c4ab24c549fe162927eae3725844af8c992e362502b8ec093012a11bab8dc81d042f085c3a0571984361d02b8bc6bb1f255c56182846a922731a44898771178d55eeabd8bd6ae2715ec40456438c76183cb21860cae2318fc458562398ee318ca9b9622ae1f221c7e685d8ae1b2ff44888c269327264c09d570b999641e2b6ecebd20d142366078c531756433c5f08bc72dba4232b84c48b04dd5c1eb8387770ede2f02b83cc1d0ee22ecab82cbdf1ea62f12b81cbd31ea62ee2b80c9371a415bfe3b88ec2adfb344c6ff5103985630bc5da877122055be632896f8a92b30145fe8bcb172a2feca4a8bb0adf719441da88b2adf30ef445955b3ab6645e43eb56f7a0e23672b7acb95084a2e42b79d08d2de33684736c3831cd91d169948744addf06540e556ed842646eab75c3bd11615ba65e3906917595b960db900313de292455990ef08da430c38091ef1eee0fd41fb82d10b7625b24f0cc4718a62ee46008c4b13c22f4ab70c5870afe221ab54c7771775053e058814f116e3d1434b88a30bda19e42f5816d00c228bca1a56939892249460250578ca6415ab3fcbf917d624445f14e99916e24a43498e9911c642b42bd96a8abf722dcb3f54cd92525332971c7dd25c557d63ee8ba2ab63311c6298bb917a6563c6004f07916e249c783556babea55aa0a7c14f2da1569644a8c54a5a3108c96851038e1e332c881535780c217aa9a2cc75103231f28c9cc591032317a84dc0892b493c46696918e9b1b161c4064ceb87064d5a436c32d1c5e223c0f49698864317941ab414f81620c841d9879f10da1d8c0a7880500c25b9c6c68631268a4a04457888b0d2a4dc4675893c9b1b585c44a9464829f02c41d9879f10da22ec0a791372ace018433a84c3101a17a49a6414f81621e7c45d93450766491c0a7909b2c720cbc05f8f1126e1053e45d8b01029e13e224dc03b010a5a4a190c0b110da1e9432391930ec60c8440280612dce17ac2f794b9017e126c1d78d8d297257ec34a849b27664dc4444888b0cda0d3c1008add096a132427096e12dc61cfc6648ab5112a463ead88c5e8937524424d88952be13636058886d0f4a191c190880500c217bc05f85eb0d2a578402496e72972491ca6191930ec622bc49e93b31c5e2b740a785dd0a56132427084af0cfa3e2c6c694dd05e25b84b71918f0e7d5b8ea9b881118e15b86a368876864321b43d288bb0642018426284c1101a0b141618ee321371b9456e432190da02c43d286472bc217bc05f85eb26e25b9c45d86e515ba1cac7f3909b0aaa0c8419f83430cfa0afc4578f8b092624f28c9c0b110da0ca41ce96e1100a0184b7396e30c8e4ea4af085eb0bde35fc58e8695127a527c94a919301ee561c8c851938652021c225823523255b8eb70880500c25b9c3b187a52dc65b94a3256e78d1e190c2f556e3adc65b9631892811afe1a549b8893d0406525ab71c8952c2d5b86194839d11761b94a708fe70f3e559c56e9639017e4dc41019514a9c70034a71562398d62f045ed94af2c4546de8db873eadbf33f46b78207084654ac65656d381f602caafcd5931631557e15d82bd06a953363268d7e9e07002caaf4d4583e202d4a8a486dada2524443688bb01621e6c3cc94cd17ee30846a2934518a230cc26995f911fa58cc5e288bb29c240fc5ef95711e062ea2afcc4d318a22f14a7096d317bd533643688bb01621e643cd804d1a8a4d14afc9633112a5114a6694e1241d5b766d08f52a41f03141da864b241d57e6058879910da22ec9a28d450f3624d444a8c1717da2eec6238c2909a6538481f8bd52bf22e7a9a2c63126895b6e3289056adaf077401c4db789a636dab6ac4d30d76409ab69cdff1d764c6a9a2d3450c1d53861ce86e5065257bc44792950e56564a436d6d1016221b449a88a311fa1e643b194e117ee31f46378c2129e6303422e8ab31d723a2468684c90c1a30caa70c86d016224d447e87990ec651e4b698895182e53842698c28ada74644264889529c3315ca7096d290db5b4443680b10f321d8cb6a8bf718fa31bc6108c5129e65b5ca398c332db3134c30c8d6aadaf31f43188ce9232222bc06484c906fe3a2453289d920d235fc5ef56d58ec602c43cc879b10da225462f8c5717da311c48196031afe18c4a22948b1d763e4ab69cc572ad2342a436c0b10d1e190c38c85eb10da0182b68cc552d4722546334ef9802603d26a2c68f1a8a190c77c96a30bd94d1630683d926895b3e61a882318595b3660d882318455b2ea418c5e8d231a442a28674ad930aec16084989b9b1a5c6e656c792463012675cceb2ab95b163478674a68b19d49a2867c94cf299c53c56c397e62ebc7558be2ad8316ac2ac56bf98c65af66048bdb1ea62f02b5dcc61180e2f647a98bbead7330b465f8ba2ad6f312c0db8ba2937b30ac4088c2e85973dc4474414f8112004c2a7814f0cf905be0b7806e8307119c23482cb030626f2b5ac54d0f9d5ace10195bead6316bc2d584b501095abe0cb81a1024d4766005800d23b228dab56c3ab03fe) (ReplayFast.packedGroup 6 0xa1c1f757e9afaa375c66d875aafcf204c3ee97e58f6a587c47957e381f207440d357e1807200ec3ae4c9d89da3272befc92b1acd5f766088c15183a2e2460d5753979e2f4c35d9752afb71d743ac82eb10895f66271933ca1a3434462957d79852317c5ea932b8d76364499557d58eba490c3ac57d3802a4afca9457d18b56169c3ac57cf8eb616bc3ae4e91a5423a42b66d6cd18313a468528e90adf324cc3cd96f8a5430e9c950541fa83e35843e957cdaf562ea2be5c8952cdd5f2645f89290d265ecabe3c7711d555f169948c7d18ba31d46068bc525c631babe1c5490b115f065e5890f17b55efe2e8919aad53084c40c8daa9c33386460b96a918a95ef6601890529610666811960f08620662bddc2bd110d5ee618f82b3057a0fa2bdbca6914495ed644a8bf6af67103447357b1985e243c5fe57af983a243c5fd4e9186620e9c7488dd706ed5eb6025826eaf5722545cf51b59866319c6108ba9178a46d45ef4f95810e02247ca5603ac062fb2bd4c06b00d22032bd3c2eb0fb12bce6338bc517be084ca4e496d95e62cec5bd896caf4b2bac5998b7312d93e1e1dc89351f0d5d8607583a92ec2087abd1c313044a09b2bd0cc7d2e0a5e7e75e8ff8a11b42345fc570397d65c0c600570597ee5c14606535d8f365c42797c8bf0656223c884803b029a3cbc370935d001602cc1a494f5a9ea0fbabcec88710fa0b8418f577f982e3064b668bb31da62f32884c33722114b4eb1592d311e95d9e306860f2ece1394bbf57658c1a183c1ec9764af3721a413657998dfe214c23657978a5e14b42be85dcad7f5afc5f9579598062f547a98bbaaf272f8c5d78bed1da62f22bc8c7a519b1572e1b090692b9556b6ad68f752b3e23e2bc7c79f2e230ef4b88577daefa301abc6c8bb29c15e2e21a9122af0f5e1c67e578997ca488c5d757879bae35babc2ceed27995e0e1d38f84ae0f5c1c6318bbd0f123062bc0c4311b555dfe87c92ed8cfa4bb433c577d98965adc83b86feaef7300c6238c5918ae2e7c60b81b70b825daabbad53718aa300c62c8bd5182e10c43b79774aef354dcbb48ab3156a3ae465992b9180a5dcc63052f78fb6237497b5777989631ac60d8ba31cf62efa950c331089a4a82a95d52b1d115dd662a8c571eca3a22bb9cc63177a5dc63ee8f7aaedf2f545ec87dd17b55db622b83e8aed71bfc6ec8f92aed350ac969942b1f26583aa3fcc05176251fc603575397b22f2c5ed975317595d9e306860f095e5d9687c867caec70b8413657619bae0de2bafc03700720de27eecfdd01395d7662f919315455a7e63e94f32d3d5d6eaaa972aaeaf311c6268c4b25c62ee2b37cc5518b2317c5dd8771296150aea9b88f8a59f0cac45f872d05264b3ca158835001a052c1f7966f251d3cbe0a688bf1e5e5d5c33e5759ac6623c2b4fcc67181a317463e8bc51da62f7a967c837052250aa7e0cc0f036e2eaa713c09d040a0b047134ca586561034652969f1f6e00e40418081006e4b3a652cca501361ff47e057578a9a4a3abaac06317f55d4e180960aa4431dbc91040419c0a010427f5751a34a0a5a17cc42d05f211b2ba7c8f118f95d362e0974ca6571aec995574d99e621727fac6bb181d135626a873e90a3134c7fa42cf90ae0f1c2374187859e214464c81870dfd5d2e06b8948836706cc37d4efd956629f45248efd0dfd5d260d786fe9dfb23e422f885c9d230cc4748406390221704031876f1df95d1e79c885510222efaba2c033005e00c48dd57438ca65d063cf96ea9f2b15547ca573f91ea23c4211880f100d3e5e3cc8f96ab53002c00795a8ae7b5a2c614573baaa62f7ab9ccd131fed5cde1c08d98ae6b52245fb4d638f3224cc32685d711664a246b1523384de09ac16e8238939f06dc1c18e6d139e48cab99cbb12c6a2f2a7d0c3b31f415cc65cf8bd52e5f3ab475a8e6cae5b081c5b6572b8eca3dec52d8ec29eab0ee43cf88b2910b22147aa887eae530eec3299208ae4f2eac7568be094eb002c007800d14e95c36b868c34ae4b2e744888baaae4710ac63d4dfb8ba637eab72c45b2dc93f0645d8fc0aa83541caa0537b80224dea73dc6271cf54136494904cac030ce4b0055818d2e5602a86c6e12a19341e3c58d06a80b0694a02534b882a4d2ab90c7691a19524e45f9492ac6b1dc4a6f54138762504aaaac84b2c694dbe2aa9554a4e749fc9b7440b916a49ca16dc40b05b5345e4968d171b724e4aa19c36101b60364a194959a0a225624ffc91913fd42d68aa90b49f833f040375253812a494a6dbc6191b6d126e011849aa90f240ca43537ba6f60552a23c8b9288d5b8e196944e9cf7249473d504d8c86413286cc4d721b10d6e3b2835a860f0254183538391724e0ab00c88d2c010f6e19583daab035604b8f55ab801e56aa683c62b1a0d5016043940496d324345b4536780da4d9a9a5c0692695467e195919ea3b3003c8ec4fcf8cd23f3ab2bc76b2cad3e5645f8f9490cb01b443254358bd250d2993c1a5264d167e19b859ea60f1dec983533d802a4cf26a4c9031a914c0649c9300a19b22dc86651c987824722806c23120195a461cd9690a98301a4a60569f917a5a7a283c3170a0d58d639d96e2aaab1cacb1a5527917a5552754c8031d5151eea9392caa7630cb4a3d536f858a4ec274fc7291d3d4d1e30c936ea4b3)) (q (ReplayFast.packedGroup 6 0x5c7c32296b884fb09f45498d2d152a29a49fa881311e64a742188c0284fb224cc4388a0815302a447f827d18f631cc486890f189e059c605427d815223fc9ed816724f1058e31285c11dca215437f81630fc21f8c853412d8ad612fa054c12d04fa31e40b38c6d18f61abc5ee845b0cae313c0548c731026316c7518ab114d2338494e8ab519662acc75c87dd19063194b0590a910aa0d6c550963505420c0c2dc84a513f502a662d8c6d18f631cc40986af1d462ac4534929d0a6622dc34b90fd156635dc5ee86572536615c0548c310c3e5a147568ba6815331ccc2b87630dbe38d43178d052a9e38ec89380a909354a6e62788131d462ac4534929d156a32cc5598d7714ae1f745ee88550b72170460f8ce50e7207c420b96851dc62e9c9328c310c3e3ab213ed485253609f436c869719061abca3e889318ae2f547518ab31aee369ca2194151b062e7c1c588a0a88731545ea853b2c2d4a6e0b3812c8ef324c46ab416792621a4c0b3427d8db21a5c357827d0ec6615c3bc8c5f18ae2f547518ab31aee14ec37084e90c5e553c8958e3b224e1304ace453b98fe30a4756853aa48b2f541c5853bad0a2e7a13ed5b70d5e04b4a3e853b0d2e09f41c588932d0d09f629d869711265054bfb8d8304f914ee29d89c191262f5229dc697116e14ec1c588932fee311c5cf84172bfa5a144748bed182e1f6c922461f8c2e4aac598453b91265fdc63f827d94c24a6a096c61f0d5e195c641944315f62d0c5c18c6d18f62f7463994ff1816316c63288110fba5da4a9593332c165fbc5588ab504360bfc2ca84a513ba29a46598ce110aa158c29d8a1b1382143402d827d025a0fdc7bc54438c3e5214c5186d50d2622dc64186af28865524864947d0e165da444992ab1566300c6148b9f1b4e4da2aa4d3fb2ca1187e30f948528875604b28870b127d187e30f94428db3224c62c461fb14a5214b2886d90dae1b5434788bf0d5e4fec38590a32846425c763947d2b6e5524c2b96211566274c6d3943f2b7a316c6018c17070a187c45055bd9126302c90095bcaa9313042629601270a210c47482b905860fa4b039548b14b5214c51c93f2ca162861c18ba6a9c7003ca714a81801e002c0068a80b13f2ec41c98b94ab171e546434da197ee562c6d057e381f25f8c0d381770cf162761178e9d114a0dd2c4dc4af09e562661e3939694b7296c76152ed82964bb2c4bd7031891625640e9718b1270794119589183ba08e2c47c72916314be68f592f8b11b0ad414b588b85fe1f8c42b4a678fba205c13c8eab14ce3382aadd55b17a945c60db8b968f031e1c639878118b11e1e3c3917117856166c2b8c7318b21dfc60e5857b0b2615c60f588997d62f4c2128c00b0b31de4c2c5887870a300a8fec6bd23f932261c28c88a21b4434ba65885acc633cc4b083f508cd620e1fa8960b10313cc3b0587f8e4a1e54936587d9ff63064c3dc77f18a961e65c7972f175940be8178c02b0ef61445f5586bb0d619f2c3ac517110161ce17183e88f031e045e0587198b2311c5cf8bbb1aaa2bc46014e5b97d62e4c72d8be2b0df49fc9b2586d8e7e319a7fecc6f18ea3ff46335825b04a300ac35c5a7095e4bb2a6fcba11722537c5c75203835a448a672c4a319ca480a2b8d5df215a4d922b5c5710ad61bdac34c4e30969619e3938729010561965f28bed2e422f9ac31cc272e42311ac30c20304d16176c2e8c608ee7315460b8c290ee634324d3c9a71931617e18c820304dd61766168c1b2e42315ac2dc04d02413fee3b38773182d0f761ee8a8b11d13b6e062835685973b6c93082cb1ff5432686488e6b0b31e1460b58578ef6316ac2ac7270e520202c29cc75178a3aac606585197a63d44600584f817e6112c26c727193a003ac25c337000d61266368c5b0fca31e2c23c77f0f022eca6d0cc5117be30cc5e28bf717520c047368da12279126e24d84c1004600ecbcb449b8bd61a5424d85dd09c614a2c22c32b0822102415a83eeb08730046018bfb0ef639f2c20c1b7173d60fe2578e60ade31094b789396b07b13cc3ac583bb01a3172c1cc727010960de199944eb06b08a49e65833836e2e4a8d4d1a92f2d5e161988fcea6d7508cb1c4173839e05cc9b55763af0a490cbb156838c964aac06283b52d06192c1da8c8d00c222c2c18d5950bd960beb7892e6b05b3c2437f582ba26e1f4cc14d1371c121f62585c64b1615609e1d99676aeab3024baa8c0694b7296c9115825988e2e7c5ea8bed139e30a2c11cc05172a2ff45fd8bb112862f2ac10ce0900c1607e866971eaeab3014600975517f9214630e877110a1250e2698213070e03544a1931aa4db20fc936581d84520e9c9378f7cb03724a4455581997ca2fcc3c48baeb02f5f4425797d4b02b20fc3ec5813807600e404197e10ebe1c94422581186be2f6ac07d777180d60366068bc51842314473d8ba8b0170ed45865809ad1a073ac03c9351a454d26394872721be4d2400b8a87146e2a4418087dd121e582ac02c78d1a21600e043808106725d42c00ce3900195ffe606843117bd5ff62d685b10eb15d46ba883f0aff70b8416e875a8e131c2438688aaafeb31f4bfa8bdeaff330744098c1aafef42ec62f57f5981a10c4be257f38a2e1c6abebcc032fae311abf8c3bb16195fbe40997e4afdb16ac2d38e9eafd7) (ReplayFast.packedGroup 6 0x5c7c33f8df911be234446d982710da080caae95bf111a0c2c67486110d5e16b47f984c907b21b9c3e78087053a0b1c17884bf19d631dc6078c5318be308c63881b70b821f745664cebaa6e628a25fcbab17422e7c5d28b931d5e3772185d7a7250237e43ca86310f3e621c45288df2aba223410195bf11a2012c43698272e3e2d243b18929125623f4b4380c91c7e021c0d1823923220994264830b097e2eac5d08b9317463abca9544bf8cfe33aca9b98a3097e3ddc5598eb90e7e30ec35a8c48b1473fe45598ab71d723c4c39f8c631892425460c4ceb98ee303c6348c71219e33ac5f057a78f2a621c452879f23025e9c19498a31bf2237caae58a38c62621c495879f114a1e548c080f101e6628c306832912523d2406398a5215a629eaae806eb14b0ca42c284c300c2026cbaf86e700fa022c7ac58a3a2ca12a468f803b0d521614045807d013611528c0c6312301621e318984b876622ba8c0d18119d15e9e31896af2edb02240d18d1f23215abe9a080f50bda004c35484c6ad0f1e6c493908eac5f035430e914e9dbb1fb476e56179416352c9a356018c86606a8d3d72f17c1343e444801503ba41924d0c2291a1d267e32591a71c3906e649a8db483671a140d941858b82443c37f8185134206e44cf89610fde0bcc42f554fa3fa03644a484ff085a083c17a800923d6258a28fc51f00994f0e36d93c2a93349fc9d04ec58f2a22b2562c3290752470482c80c50c962d84458825304c20dd424394990251049ea4d8ec518d60ca41d486b12a9e192c6ba88fd125631dc6048ac5156635dc09395bda382031446f90ad2b6f13142f94ac591ea4464478842317e6203c4038fb7081a2b12aa7c64b2a9d560639287953039553eba18c1d075222c46ba920d0ec623f4631945d18ee56dc5148db71992108caa4d72d0e853b161d486b10bea1eac32588b10ec63b145e09743241a307430c94629d8b56043258d7511fa0ca41d48dc311621d8c44a8c752a9e3b1439c84b72382031446f85f29d8b56043258d7511fa0ca41d488b10ec6225463a892b13ee1eacaa481f103ee0d3c76285612159560663b8ab1144a1eac35886ed2b6e5604a5c88f52c26108cc058d6f183a032430c85fcab6f0ca41d49743183a4d1c30c8c63229e03249db55818652560420b9320ab031eaca9e864b2b01552634286b12a9156063588a251562049cc059612aa9f0e7419487ab29861f9c3f486b113ee192c6ba892b1d8a1a14aa4d1070cc22fcc09588b9081a53d41f78fdd069d3b1663b8c09073a0ca43588af7167e2dfc11d87ab12be258caa4980b024e35dc55988f51d8a23c2aa4cc770d622bdc59f8b7f2c2654dca2f8c6315662ae4103820d04223ae41ba83792cda135421180c912d625240d781330321049e1ce83290dda013460e8619229e03246b7812729335abcc0454759d563bfc7bb5443afee463a9edd7d10ab14db685b97a681fb192407e529b911a12d207ec0fd076e011c93cc0c50249491644a8c38a14f49e46398e13189d03f631e80fc995b31cc6328cad18d906f6283806e81fb03f41948649018a17bca7e85832d0903f6324807b018a06f42f7968501fa160c853516b844e0c4413650cd9872311c8a78c28a14f0cbca7e50358116021c188826d1bae124a7bed3b3282201ba71dc01301f9373644588891efa08a4937495b85ea109c89e472391c6160439146bda48e031c03590cd215a229c1a846b9875e40a22b9c0c7076a192c9b681288a13105c49588e48a0324a447288e302cb1a94856404597c2303c5d58383036e035437685f517162d2c5818f0718ee54e46e68e3b17f239b44e7972f13a2275c4e980b50d721af46e1898f134a3c4c4f7810f0bfe0be49cb846909fe32645e383f302ca256c1d99885008a0d5c2b985090a0207c439c8c5e9c773c1c63b88b7175606dc20686972ca223a471d8ffd0766229c5e39127272e02d44f7898b02153ff619583512522031c7abc2c300dd38ee45b840d0d2e23a41e08f07175617d42bd85850ffa19d42f585f10d5e191c543945a9b9b3c1c45b8423219e0cac8c68a19081a051434b965107ba23a433a8a2f05723fbc4048fdd0b0a0d3c45385ea99cb1bb42fa8c4520721a0c7874a87816a27ec085916b229d27ee7ab80bf152e58343938a8691ff34fc43088e88ad724b4938453b916e50d225fc6970d422fa435a8bea82c7058ca42427d99ca3ff20b1c6d9015209f40b189c084fb22dc34b86751b9a19e413e86172e3e449c89b8577098250d4b0880ab2932612c161953108fa4a420b1c1630937224c62b4163a7ea02a46e688b70d2e19e433a827d02ce224c0b18c8330ae3cb4a228ea3156635dc29d4163916e1a5c33a889302ce058c24d944522564c2c7a1449b9026059c45b86970cea14cc89b971f1126511460b8633173e105c1c58f0b11d21f6cb1741639026195c7518ab3156a2adc6d38cb31e26224c450915515d6311c9228163182d09f649f84bf226e5c7c322862d274a09f460e8ba518ee30245ed8c59185e1dfc7858a93194e480213ed1372e3e19149d286170a66615c4508a9514d209f45f08bd92ede51d213ed1372e3e185c32293a511422a4c653862d0a6609f4638960f093512fe34b88b70c8240d48938f430aee1304a1a816d01560224045938530960f74bb6449ba26e))) (q (q (ReplayFast.packedGroup 6 0x293c7b08c0d0d062ffc9658a90949f19fc5d486831736524c9658a4e953319fc6198683184a524c9658a989ec319fc5a886831b123d761e089fb188a58442f84b5198fa51cc4cf4593b1920cec1d98e67286e1e3469986171e9e0ecc7338d1125ba012c2c98b5118fa30d45d58f3db05e2fe25a8d7cd16a238e65f38d89ad4a3a6a5a8d73d150f3a6c75e8e6c8b2723f45ca8c0f17fa2f8c35d80d51bfe2acc4e98d7716a24bfa1b3c78d1a22632419d83b31e9e23f469986170d5e402c5438b95181e2ff406a92dd00964bd42c990cf1ff22acc4e98d7706ce2d46813820709925e6c3af4a87a0161e3468898c906760ecc7339437150e31f461a8bab07064b7402592f50b26433cb798bf8950f1abc7a788fd1b7a63247f786e30f1a3d3c47e83b31cce344454397cc8b271b8c19588bf111e1c9c2c98f5c950f2ae44ab8ab313a610c433f8383036e48042348b5107e60cac45f93b11f7a223c374947b3071267eb528dbc86832ea45e28c51181a2f7c6218c21186606dcb17803f01aa45b219dc67f244a63243c68d112c660cec8a1837f076a0d045438ba9178a30345ef8c7d036e362455d925b1e924a0405a80bf018e38c493287291c72513c61091371c064a4c313803f133e044462189871a5a4b826c4cc7d036e10c4a398c331b12187406a8d9d13d6261c559846d021e274c11f8364950f19fc19d834122860ed43c68d1131924894b198683150e3cf481c8c4517a230945cd8bff317a5a9447a4f3d8cfe0cec1a086890d0e1a0c5438f3d22860ed43c68d11319217b42f580b5017e0cfc26098cd08f2513c45f8895173e30a430e982488f311e4a7280812a5253c279ec34122860ed41bf878d1a22632491296331e7a17b42f58f61017e3e34c6697e129ca54a444494349f1b1c9cc6b4f618bda02d48a183b531921e34688832d0e52223c45f8895173e305c614862130493cf66228bd1184a2e6c5ff861d07f52a1e33f833b06821a0c8a183b50f1a2aec92d8f49250202fc0638e3124ca1ca4a2791371c066004922899f917e1b84a8d43418f1a62aa19dc78d1a22632433f92252c66185c32586310c8e0cec1a08b35286e191c32586171e7a303c5f08bc71c3a2eac611899f1c1a06dc01f810f130e329c7368bf9150e4b0a79ec6831dc618c43258f3d172a2f2c5d88bfd17fe0e1c06a86bb15223fe4b6e8be295230cac45f888f289e1c9c5484f3d8d063b8c318864b1c1a3cf45e78bad17222f44a0486bb290e535c5e44f3d8d0e1a2432386310c96185c1fd938c800700fc0db898b13a62834087937f0a2642ac26e80cd0942000a1fdc4311d361aec5598ab71572262c4e98d771e26255c00d905124022e3c5878b9726fe0fec898896312fa252405c80d921b6029a59ad63317522f146288c0d17be31f4a398c3318424cfc0db8383007e03546c48f8c868318c432386170f1a3444c64867f244a58cc1a080150e4e3cf410284c9095213b403682c30be2176405a83453152223c4079437166a30345ef8c7d265630ca59ac64b0c6250dc44c8683166a40e4c674b358c2e192c31898da868319fc1a088890e4a1ca4102806d098e17c405f8a8d1eba59d459a4341a0ca2d640ee82bb05863d8479e433b8c8e18c43c6833b114e50b41a6834105822c64c478b59002a4192a16c33b114e2c74318864b0c2e1e3468898c90cfe4894bfd80b5289a63743938729285963763c68d11319219fc91286170c9618c419d88a7163a5fec05a944d0686223ca1b868331ba636c81c58dd8c62192c30b8899319e636e45f98d9912a6092c6acbab139e2fe2c67cc4517a22e6c5ff98bd0706633aa26cba9181a2f7c63e838328995fee1a99419065a17c479e84a92fc10cee32398c90f1a3444456834906766354bfd902d1c120054c6bc4a91e795feebfd806d2abe5c3ac6ac67f0be15feebce857d2e1e394cbfd831ea44b1e346888e67244a249c323939331a610741a488d7215a5e742be85f0b1a7249c9c9888b11d6200c65b8801018e17c492098d1802a131ac67c6171e8231146128b9b17fe2edc5a6803f122236240db8f8c9e373c6c97058cd8f1a427c39288bb0dca295401d58cb98022f4cb978beab1931e3449986431155631e1f783e9033a485aacfc42307d2433e8678eaf2b3d63165f1890517ed408e8118bdea003400463e58c39872310c3f28c3cb1832d3461258bf8baa5e72c5ecbd108622ffaa26d63317be4cfca398d73289962ee2fd98b99732309c7648bfcb16f30cc4828bfcb16b3abc1af58b398fa303c6298be1186a33945d558b187f22332c57c6dd0c6e183ac56c5e72a7562ae4558933244a50dac54c75b11025fec11958a58f3634cac51d1811a3e02249a0588798fa4d1447857eb93fa28044b5805b0b360aaa864c8b90d4243220bac1750326073abd3d28f098a503abbacbd30d6a2f42185c631061634cab57c9eb1a5a27bc4e98ff92126572ab43c6110c1a068cb574dddaeda4d02675cbf317da2a845f74acd9eee567c479430ba8260c2a436c67f2501117ea9b977510da23c4479845f18021ad45ff486d95662ad475c8cb30e7e318c6248c1918c217043ee885488bf10c4a81960f17a22f34bb78bd30d6a1704b05845f277d12fe19b97ea87b312c4447430b8f2a621c452879f0ec624a449588fd2d0e18c402597a72502) (ReplayFast.packedGroup 6 0x4444c3898b1a5a5b949708bf7117e310aa6bd89104dd52f63768b35986658cc59a54a5834651ee67680f687db0fb444583e6a89b32dc06384bca85b27ac69688f528f9502630581a32fa94f76bfe97d5034618429bac7e3227d39c6211972c825318c41da8573018a3f1c0928129125639c29b5c3b506523bac10f819730114cfe3ca832927a24facc0e533b912a310a961d33b0eb949ae6968ca0a4c34374088525b926e19347aa4cbba4fe05f43958583095632ec0375225875659da896c9311d9a36e4101894ea1bf1aec5f050cd991218944505075a0ea2ada78ec90d10323c7285bd61710a1414640c876f1b45402e3628a229b47368c6864fc78c9615ccb41940f25563e362c186ac9ebb190c84b4e278656004405f8e270bde17b492085831e7b01a43564b2d91ea23c47fc96190846203c1958725117a201c7f38a551659399eb178b9e9c4f389c7714d4587ee620a54cc78d15312d4663e86b51885164eb5b8c0684674c5c3e7415b9cce6324a1b82331dae2c44025878d02b6617c8a186311cce63246888593207251cc32b9371271a1abc35d8c0f17c22eac7ae8f3c8b2708cc8a186311dae1e3445688fd0c2e399c01c98c91a222d4459a859328f12cd659a8ba88b271e3468898c90072399c8a18617115a23f476b863104662d44588804b02b6617c6a286fb0b263a3e5598d770cdf22542fe8b9f01aa2f522c9cff91b3a19bcc5e93710b2622fc2188a9715221c940a6936a8cdf19b4970866e9a8b1e346888a451a5a2254b0e4b51986a2ff45e798b910d337646de423382b63b5c588804b228618c43c688ad11fa185c73398c906524f5cc0e82291b9a4edc21187250e4e09b4064901910d21d7c264948d30d640e47c6823328f22df4b9e423398a6309c61b900b2311056e73398c9286e22643c68d11319200e48a18e67115a23f476b8b110c622c74119815b065240e430b8d4518522ff45da801d182262e41c6803f036e1e0c5a84d458f1a3444733866d11321e3468898c90072450c73388ad11fa3b5c5888631163a08cc0ad90390c2e351474786fb036e5f32747c329149229144c58d771a5a23d42118b6d1ade08bc0648b19239e02d492d4d4586522f1c7148bab18460e340db8cdd807e1bec5a8ca49131639cc1fdcd450221056e30b98b3286e40e430b98cf02b62ff45e798b91bb24b820add0390cda38341a08b511aee17ec2648cdd15622adc4fb8f130cbe198437d86f70ac6056c0db83fb17213376bac8e9b101e50243ac4b5194922acc37d8e9b0cdf06dc5c8466dac62303215bcc0117a62e747368bea8467450c3188ed70f1a22b447e86171cce632468882b70466203c41c883b0cda0054393800f0cde0cac194933d219e13244fd88f31566274c6bb973d16a230045e9920117392d4635d85fa966b30345a88bde93f7433c6298c0f17c231f461a8bab17f23834b79466f963a18c458886171632223c05a85e5117e3d8c8679825286e41444798ab31316225485b466d963a19b43948adc8cdb2c443188b1d0c2e5f84832832d289e08bc6878353117e2cd405a98d884672c743188b110466199c3ad87592fc25b5ca4684f3065a513c1a7808906a622fc93085e50ced08ce31880150e4e39843ad84a909da491c11986e90cda222c1958fc68cdb2c74a5e888f0bca22fc9354233963a18c4043823306523d8c2f294bc856f2c748a1863116221e3415b983f0cce5f44c1e46678e526154c33808526e90ade5889137248e14cc58e91430c623b5c3c688ad11fa399cc648d11101e20e441d8833056e27ec2288cdd016a17c433786950cce19b4bf18e8e93f72c4489b8533163a0caca5e85e513f53376318861719ba314c828cc0f17c2635461a49fb8cae0f0419588bf0b262a444fd944f152e10c439390df2fca2a343f28a36856f203c58891370a6618c419494bd016a489445f91410ea62a5a01cd8c90f1a344433f83671b660e741948e671dae2c443189051163a43340449855056e223c45f88bb1ec614cc01c880f244a3d0c8965225a9223376318861719b900e63ad8759045e12bc01c4cddaa822acc5588ab9131629a44ab95dd216e33746238c03173e2eec899d13317d942de5d48bc518a230347428c209ec755cca528d6e856f0d9c1ce9051163a4334c2a878d1b6618c45888ed71cce0ca4c648d11207248948108f6324de113c11780391632031c44788c1213e20cc6b084af0fa6027485b82b7069d3d8e52688fd1b66185c194839d16da35bc117803901922c6405a8f63130e34b46a588f10c02203c2648e609ec7496c949868317522f147b18c0ca52730045dc8f631739496e5cd8bff176e3d8e1c68f62a043408463e5225984e30cc3418c24a19b0d9c1ce9051163a1e346d986311dae0ca407b978706f220e4117803909da3982828c367073a3b5c588804b0f1a36cc3188a4d11fa399c30b83290cfe632468893d7303a08a49db97a3084606849e480c908aa4f74a3d875f207213247c6900b11ea4082805cab31aee22548664f8d98664ddc68986009ec306845b643678f1a0cec699863106cd2a6684f84ef31990d9e19d878d1a66192c19d83b31cce0d9cb9d4a4f912a2f7a2c9c32b117e223ca049639226e3b1a1b3c78d1a22632419d83b31cce3d3c47e943706ce164c1d9867f25ba609c02592f51532)) (q (ReplayFast.packedGroup 6 0x28bc7fe947f0e0128de0248697013624ac6078927125223f4195840d117218c45ba92811e9238242c280c714623ff4517839d17965d9c357947e8e4322e4206892b12523004607892718122e5447e832b0d6a28dc84a8bfb0e422ac44fb8661147604ac5fe83ef29ea3bec185809d08a60d3c1ce845694772acc6bb864714765e0cb178bca8e4324ac607892711fa0cac45c8721111d28ee30e86b506562acc5588d7713ee58bc8e7866117960324095839d19fa35bc1f78b1103ca2b5251bc32b148e29144fb8d2d23fd28c631884e90f263cb4515d0332f2d1c866048ea311e2301c39290bc8e030e745e54509916a142228fc1b70c4e1c0212cccd90c7e4dac5bc80eb04b2147c30945c7982e1f7460d44bb9582228223cc03f0b8d0c8e1c4906c830f2044be34185857e0c8a09cc6c5027217ec252853c82e722d468b4035916a1ff4b5a4023856609a200cc00b247d005e51788e8801f247c508400d863a1e747c0400ba7ce0034007800b003205cc00b890f120241ac546800f001a002c68e4019801a002c0078173002e429400c9195006a41ac9f3978724ce10c4ad48a8d125228dc011958b21ce4b8c54088b51c661402011c00f001a002c51b8019232a56a45468929214a5e1c93393e7006a41ac0b980172122008c40c8ed3309628c203bc2131b5500ee4c789a5021e17f40d486af0e4100d6011801923b64652015d1cf0d8a41ca011c0190c86465200cc02b14ea0034005800f02e6005c9f380352122206423c86ed27ce002c006800f02e600ac53a803521224f4c35d8add0076008c00c88f10ec62accbcb8d770ca6415c8d78ead24cd00d63c99812803311e49e993e70d7623c45598eb908f24f4c26a86bb001a002c0078add006a00648528eed11e243645598d770bfa1d046678a8e805711e49e9800d0016003c0b98017005642443b793e710325852015c00d0016003c0b9802b14621e54c09402ba7ce01dc01f800d0016003c0b98017146e1dec2e0847927a62b7401a801900561aec8e38185030e42ac25d8e87156a2adc6598f130556217488786ff05ee44520c3c6bb0ef617045058e05141a34b45258a7d11f2443c15590a910ba21544b08186830b4ad450590f080ef0034007800b02e6005c51b877b0b8211e49e98add006a00649f386bb238e061403b92b5099e291453c8a0b260e443c04c92230556410a0c2c47927a61aec006800f001605cc00b91c711e20034005800f02e6005c51b877b0b8211e49e98add006a00640158ab3156a2adc6bb8cb31e26488c15590a910aa443c37b818523b225348e78a3b0d1511e6006800b001e383a0b9c00f001a002c707800d001e002c01d80231c6229d459c91950f324394835905724ce4f4c37486470a5a4f9c22b84c51e0628ac0b9903d235611e281ec00f001a002c01190a50bd240f46c491aea35722ec33c85ed2caa5202781c00f001a002c7188a75004600ec59c919521ca41ac9f393d31e06415c93392e1156635dcb17920f235d3c0e006800f001600ec0118e3114ea2ce48ca879921ca41ac82b926715ba191c707852f27ce4f4c2da843112221aecba192df235d38c6781905724ce002c006800f1c1e4f4c71891af2356439c4a190910f1a00ec776875d111222545468927274546ae3cd93e721ca41ac82b92671b1246548d0c9330c860ecc4594e318c9638c43cd96ea9c63002c006800f0c9638c482b8023241d4396007800d001646aa6a1c79b1a8506e632381b8a0af42947768cfc967319348724add96722b748d783b523422b7656e94e3001600340078617167238c49e9803b0046188430e8a7521ca465256ec00b001a003c30b8e3127a62b7453a90570c4246868d78617001e00340058023214a49e282bcadd14ea185c007800d001638c49e98621235e0ed459c4add90962ce430b800d001e002c01d802323422b744529797303656aa56ec00f001a002c56e86171672607c82990911f42439c007800d001628dc45590a50076340c9e993e70dd62064a1891950c3a46bc81f90572b3641aaa18c6a12ade17aa8d0c00f001a002c8d0906b23573474ad551a1801e00340058b39214a3bb48d08a8f99fa2a3a8d0c00f001a002c59c8a371622424430b88b10f3e439cac793e6a1cb1e648d541c5818607140914b39801a002c00786170076429430890e5001a002c00793d323422ce431191af2d0a1a84a18523fa1ca002c006800f247d52f65068d7721e244c464d4e2789924c6a434c3b302b50d9e62894bd17be59d4713969f0f1a450c43483670bd95a7e39d8bc50bea30345d4838318fa10c46288b4715fe31d449e9397211e42fc4f78763184260ec31385c10d7e000ab3ac3b329936294a64561989a64c7455056178b5a1394bb24e838c1a184437086df21f2429471f94f49c4f3144a5e8c670c6258cc62e969f1d060cac45e91091fce389c54680bf2c2317bca8dc5831e913a0e5e2876b17be084cbd097050d5e27548c88cc91d05389e318928f117a44247138a8c90d33144a5e863111622ea433f963318fa30345ef83b32a36012455d85ef0b06131c7968ecb0d5e16d44349004aa371e341d98366a4cb190c59a4367817e0d9c393872915190d9e5ef8c7d178a0dfc5d480b5170e2d1c57f83673192344419f8c512c663034a5e81b724ca223c6108627007e) (ReplayFast.packedGroup 6 0x29de3628c4282e329dc2a988bb0dbe19d40b8883d0e4a3f2457a90b3145e36328a0c725230544565f78c0517ae39b45d050e7973e1df45c750d9988e1df45dc50a598721df45db509198ba1df45e25079a5023d24447913720e70cacaca506d8736087a835c5eb0bda131482bc0c700dd40f66828f2d0f1e49dca044f9fa292466a7c0c0c51e3319148a64f03a312344c8e74d918d8a36448c44f0191164aaca07858326a50c8e83c8ccb06453bb64498c029da70e64b3b8df901353b1e0ec8ce09d0f4dc4a994e339d7a2b32718c6a111cd0b5e47882d711e936161db8d849c1f186c37d4b3992522f845eb8f071a2e2f545e888b51e9e2f645d6876b16721e6432186a1229a22bc68ec34931a52ce64558d410c2e19345e789e109a62f3251bc0bf0dba03d24f0c6c528c11af65f08cd1179d1a9e5ed8bd50eca2f5a2c9c637303513ee45a88e70d4e42821eccc2918065cc45f641dfa382077c05688b7116a4b7481c83d909bf0ebc69d43d98e7654e453a966f2b5a54dca248ab32f26274c75c96bd2d765ccc3b287dd29be39b4ba941dfa3821cec05681df018e0f6404481cd2902137a1ecc73b03be031c2c9806d017e47042ee84fb146e1af4aae804907b22cf235ec73b03be02fc063859300da177427d8a3707b21af227dd1c1002a4ec410084fb00920d3c295852f0bd2229447344df8e76077c0638593017e4704056808b09be28dc9d8804904020d3c1d79539064a2ce434b85e9207227840f682c693c31cec3ed87ff2cde29d4bbc8f8913c12ce6a9c873b11ce23a48d888a50fb61ffc81c966f14ea5de47cf89e094eb244c63b49e18e7656b4a9b8ab3156a5e4c4e98cb32d7a1d9442a45939bf201bc56e88e889bf02b4942808b0e76077c06391c10982137cb8f85eb207219fc6fc86bd069e55749e38049092614b459e95390ec616d47f396232cde2784aaa8913159a4efc5598ab50b263ae465987dd2e8e5cca35ec4c10e7602b41d783b3251254e42968b3d0ec622942da88e521421f6cb11955512263c0456641dfa38202b41a88355224e17b42f792891bf21aac26093670402229451b91a90112054cb6940ad917210341958a75125224ac49381df0022004c35e873b167202fc056835124820e7494488a5114e01b42f7984f098e051c8d48ced8116115a652c60f0c7639a235ec6bd015b2ce40ef8b7514ea24ac494832b081a22e405f8ee30c620c2c22995ef013a115c1f7808b015a3c6235ec1df14ea249c49588fd0656103445c86bd185e2ff461a8c2b167230a421180bf14aa0d4439283b3185a4b8c5da4a81873a0d4235eca7512522dd481c81df124e24ac380832b081a22e435e8b3908462a046298bab0c3a23f405f8351073a229c5f085ed0cfe3c3a5bac1df0026004453a892b0d2e4b2c7639639194a428a59cc1df00220cac20688b9143202ac4329240950340e4009801111fa0cac05f8ee306a249041d9839d114e01b416182b5308a17b4c63812b028e19fc22b808b0aae1f4cbab8a8116722e9422f8bda96732e245588ab913ee255c59c8661176d2ce69718a8fa72e2e7a540cba317b2117e30e8f0e83bf2a0422f809b151e077c53a809b124e2b544048add8b0a17aa56acdd5145d2a460638a2e83bf29d4493892b011a1c04195840d114e228c323834f1ffa012c0ef809d0ffa0a5c171826c951f29d435e8a8108be026c3ed8927125624a447e87010656103445c918d07de108c0ce8a8f06a23ff48d987fd0af6161433a92812e3e1abc7f786e90c2e228c32384572c6e16b4717975f228239841038a9118a631dc6388c69186a018c6114a91aa6e50ac9b18ab3148a3ae45608a912ef52b065d08c6318923a5c60c4a91a5ca1d02547c32b07de229c546c5eb0bda16144214a8188be026c3ed8a75124e24ac49488fd0e020cac20688b900da01a43ff82b9304e3ff48c683ef0e421af4024839d114a229c0a590f92e3e115c9cf8e530116619c8d497972cde33a426486af2ef22f8463b8bc72eb631a222fca75124e24ac49488fd0e020cac20688b90cfe1a5c9258df90d56609c354828b056a0a1c024834f1a0228dc1ce88a714764e7c0448fbd0d7a12c439385dd232214acb3790392be65ddc4f0845f18ee30d461187dd00c5117eb378e1908be5124269977e94eb103445c88e715021a5c53a4a81881a22e447288e70b0e0cac0088a81214201bc8cf80ab26cd2a06034817b248129d620688b911ca239c195924b057237e2380c40d0e0128ee195815129ea115c77d4a37810a020c040800a8e430cac20688b9146d1af620686bd0e030ed493e46bd9256249c6078929180223f45ca86bd17fe1ad4390867f01361c048178a3b073a229c5e58a8119da29d2540c06b00d23dc40638411040a3d24b9f8bfd156618748ad4a759256303c4948c010d6a249c47e832b117228bca3f9349111d28ee195840d11720d3c1a88b1d013a031c51bd38923191c06195840d11720ecc9d8955d06a23ff405f80c70ffa467c0a88087033a0a5c8c646bd881a24ac494892711fa0cac34b809b0fb61af41d9830b06a23ff405f87fd0b0a2a442f586472ea91af649589291802303c493869701361f6c47e832b205e28dc5fe86bb0e02229c35e8647163a28bc54897548e031a5c04d892b181e23f420691272e3e02fc06385851522)))) (q (q (q (ReplayFast.packedGroup 6 0x155c81b480d865622f4a7a829107d2113487c8087015605b451d86311fce33a436a910929c9115e45e832b08ae0d3c1a8809d07d20fbc0ce8fdf0031115e0b888bd06560e74b0b809d05260d54447872b0102564c05583eb08ae00640d28ca51019115e0448456ac2f22f4a994fdf815605b40a886310dbe53849a14171917a0cac7ef8401075e02741a883e9235e0fbc2218445003202ac0b690f902a218c430881712c2d5a260d28018969b17ec2ff86b1169959e694783490bda59d62c185eea43722f4226921aace3030c0be85ecac9f4e1449386a924e9585627897fd232156ae9b89280ab530eec69d55a790961bb460795392445566e044808b08a9324664893b682cb102c0b284faaaeb032467e553f9842225460b553387de0fa40ce8456a9c7206466854df95664b82a6bcc1d124a2feaa5fca7f0ded51864929460a8ff314c607953918ee51862e0851e817b02f40404e5f880e397a964c68f25914b2e95f92cb010150d6c438c66a86331a46078be1178e3d4c5fc542b86520e7494a8087034208d45b653e7ad1a07329e9c8bd0526593a9d3cbd31fee2faa9cfc939274d07f69e680872ec5008e0fe80232b4d4e26271883f898214a2147c019045a0a3c41f82eea6c71ca4116901d0eb54d4e39384ef2693183436d931287cf01b4143928f07cd4c4e30894090c194c0eaba8c31174e188460f52df80324af636e860f032a1c6a926c5ed30de4932351c0c70d4617b22d7d01d2c6e21142d7860ca4f32eac4098ba2a4ef16c4373526785860812925d7fd2fa9490e5d58b9b00562e6291fc725011620f495e51e5a7f213c400c8401088e051c77d51e394fe216a8eccc150d6a308a8eacc5f188e1ad461c51c7803e2baa8dec22303dd46be22383e8a3571d641298760a32b111c00c5183810e3f72896c7592d625f6a7f0d3f90ec220346eb4f9998f630c40158c409e8f1d6cbe788449c0f2eac1c58be0901b06947a342278e4a0064c0b91d481072234196832f1fc1001e1d5800700ba16142bd85810b0e58e404188010ffa105c1a791bf03fe02043939869096a17ac02584ed27f20214113916b003220347f48afd92563482406c93103824c0c24b42278c2e13241d58417069e46fc3ca825d0caa44b4b4a8931092a108ca3e943f044e20346208907187d203636285fb1aee2acc47d97f711262bf43e0c81318e5089e6c68d910377224c61c4083800e01742c285872c720eac041822303fe1ca40f781bb100a1f04989948483771e4418e82668107020c003805d0b0a15ec040872730d22034062834d009652141d587952e1234820b5c8bb2b2902169f193d68107001c1d58351069e02fc0ff8081010a1e54a4240818102020a042c3ab000e0d3c0ff8351017e46fc02e85850b0e15ec3939869096a17ac02584c909da4fe430b916b0032021440294851a42223c321981d11fa22f445d903929225cf40b58b9d17a62facb9c902682d717ec6bb8ab311ea55c40b3c8950cde2f54b7e8bec810b0eac0ad96710ca901761d590292766629a003c3ab111a0cb4197805d2fc205ac00380850b0a46f47be80c5068a06ea042c00700ba05ac197832d111a5f841d58805063a02142bd858730d217c406283452f590216003805d02d6201418e91bd065e0cb444697e107564ecc7be806f018a617c02584e330d21d64c0b88611c0d001e02e816b065e0cb444697e111160eac65a8fed010a3dc400388091efa0b0c0628166800f22342bd858730d2001a0b3c809062e09bc133804b044e138cc3487592fa22112042c3ab0b0a3dc44048f7d058603140dd405d86520cac44583ab0fb61d8c3c887970f2a02142c2916502ce01747b88f7d286a03142f485e71aae5a1c47e89310c3e363444994bf28f90c465498d2d1ffe51f202eca9100b9059e3cb8585098e1e4440291e3165201743a780c50096141a042c7950f2e1e44197832d111622340b3806d0af6161c2f880c5068a012c003880506224a6ca9f8083810a020c00c43118f2220141d587510e9a099418891e4800f0cbc196888b111a001c6ab84b512624fe47f441678f2a1e5c3c8832f06520cac196888b07564ecc7cc88051ee2202446180071efa0c5c062804b0a0e1d4494d91830ab6059c05486971fd25a2433c518381124a142498495126207327ccc79500ba031c51794849c0f12740cb96789b1b31ec5d38c4117ba2fd461886c51f323fda0b5c05d068a0cb40638a2f018a02fc39283ab2fc206ec0b5806f062e09bc02584e330d21efc3ac41bb8b0a1304037804b1c0d05ae392926d00da15ec8f284b530d21d5c025826a80bb1c940b5926d00ba4d840dd480d87560d44a7e927f22b506ee1d5934d29fa203441991e480bb05ac1d5934d0e4a22d4517805d0ffa37e470883572d5a3ff4197800722f217c426084a930521d7441e824d248606ec0bf819d092505ae1d5934d1b1a05ac8ca8a2f00ba1ff46fc94db06ae05fc7fe825d0926067422c4d8d8f220eac9a6883f044e36349a687250ffa37e43b091650be105ae3c891830756006441e9195116a28bc02e84811c2205acb568efb065e001c2a89014a32b1e441d5934d1b1b36348ad880ca3070eac9a681bb145e3df46c6915b8b0a17c28a4c8bb027e19ea8a0c2290f224502859c79b0c964a9402594d704d920ee41d88390031) (ReplayFast.packedGroup 6 0x13cc2578015202a3f9a49dc33b0c8641344574927aa72413c635890d18950cee9d5893b124e374c19d44839726189c5f5433b89062ce456c8927127641645c9833b0f1a2fbc5f38f070ec635fc9d18643116a40e45fc963b25052b6659c892712764164783833b0f1a1e6c3b1839d1afe0ca49d18b1d0c2e190c45a91852072081c56c81dd1cfe54541f980b51ea6347461a970d30713d4e5de8ba1180a3124634803f071a43bc0db973113dd347626991b91bc92ce649d8f0706761e643c6879b0ec6249c60c8bfb20b20e746bf93a3163a190c45a9185182a40e46118c1b040e24444a8493b86761e6c3cc804d1276483cbac893b9e0e0cec3cc878d127630645eb8ba1275630146348b39185656643108984967324ec19d878d124e4e8c45a8c6118d24eac6028bd7015a2fbc7838c3b0f362ef45d083870f32306462a8631115e347462486b50c4e4b8448881b715662ac455a8ab72d5e274c4fb82b11e26256c06891072e4924ee0568f0706761e643c6879b0ec6249c9d188b52756433c49d8bcb179a2ce45c88be117b22f4cbba882312224a0ca958f53099218c4aa7493ba7560cec3c68927274622d405687990f361d8c49d938b1766308cb858c1a9277249c05693ab219e0cec3c687990f361d8c49d98231ea63834269896f171e5a9c5c953ab924e4e8c445833b0f320ebc20b8e112756371249dc33b0f1a249c9d188b5015a3c1c3cc879b0ec618c469f88af2a9e433c1bf8d1d099224eca189703197a593a7f2c37706ea3f940088234b0771a946585839985625446165759924e3b62b92d08101322bba68ec33b0f321a8468e84bcac9f2ec45df89112a5524ee4ea89d319922acc98d8e4b12762edc9708bb0aa9f1834308968703464d042f74f5397fa2f3c5da8c2b17ce3d4c4ea8cc91d864e8c45a96cea7571794c694d3f8c623cc2241c9271172593c69f433b924e3d3c24188b7124e22ac31886432072192c3238617115a0dfc45a88b911320e741d783d930724eac61a970d17fa2f3ca248dbd06762adc78980eca7574eacc658b9ca757469c9d59758a34f2fe45d591a7181d4eae86793ab17962e445e68bc9036e24448e48db7156e2f5c789833b0df54eaeaa78be327562e4aaa7d0e9158e2c3c5a78b97172a1e0cb9292e115662adc55c89b113a635dc789895706c24dfc36691312102553ac1cd039319e30dac14c437197d60765ec8bf1177e43a45d158138112021c424580997fe10ac5f44e8b977e2ecc7458bb4816702cc0404483924e120c9c940edae1a62e201bc0ed006d120e2419801900637e2bfdcbd9180e312c9708c3cafc710dc86a579d87660d42acccc2b0d8a30eaa12d1771871120e49388e311ca42b449388ad00da5b842bf84831e9e5e72971c6c52e5d447631d879309d244742d89312a3c3243c97149a79a8a3262164c32b081a22e491483ef015605b439041fb8c221ea470d87a5182e07ec62e8929315e12f4350930f0bd650948b241fb973e300c1c6803f18b2317cacc8c03071a0c0467498af0c221abc2d6875100320b240fd87db23c22fb4ab483f92cd6119a0fdc03f19fa300c1c6830116e62ccc5ea961d08622acc55a8ab91362274c659895704960ab49bf885708da07ec40f81ab134d566662f8c0318b20c0462b97f72b3229f453c89b11a5a09241038cfd19d21abcb0e57e186520ddc6c3819527cd5f565df87e517752b6656c9294a30b2db48c28cfcaeaf2fac2159756af5b1b1488c57a1983a306caed9210ae733d6422a964d8e3602242ed4241836e5dec6a882412e710f0e350964c859f0c040db8811030e0b3c53d8a8514d2255c3db83c3272d005e45a8016af370ca4a4752c3a5861d62bbdc42b1aa241c489e495592aa5182bafcf1328c15d6e3588f0eab8b0ec4ae251e9a3d229fc91156ad870e01da901c6fb24061bda4ccc417132f24c447545099256105c7af850921421ffcb5642739aaa582a09dc3cd0796436c09d899713322524139894c8a0322d420584fb24fe140283ad075223143a606a83871d5a3ad483440c1818243a2515ca2b0c194a1e9438660ad3f1e24b4f4ccbb12e332ca845171a2e22fea787c9251e1d5d665d78bb1176e1ac4c3c575389a62782ba3c90f08b95ce65599731931604429cdc3af27353bcea9e8c091de64462b96cccb19795c46196832f01015bf64b090f312ce27941ff83cd026a5bf2b84c7e304ee1edab7ec95f12ce41744b589e504f20ffc1e556eb81825baab79c92d1b725e7447585d521595bae1cd8350adcb248c3c590ccadbb1dec42a52238f12488ab6bcb891dfe2da2b69c5b10dd15adea3081b70cb21bfab5aceff1d455ac635a976a96fb1aec0648b7cad5b05ec1d78fa11c495a96358972ead3f488c77f845cad2b1e54b88568d83e239cab30cd0d1d76334219cc3390101585e00a872920c9539631390aa9b2f24cc49b8c77258a303a672c8b1115e1e6449e4837923a187467240b7821e044405180b684b320d441b8018843f0ca41d4821f16f2365c12c503792525b6a7efc92911c53f4e3b2881b2cc22152676c08919d93cbe19583ee994b332c7614a3b8fa216ac3eb480d907a3f4a22bc8bd0656203465c8456901b05c445e832b052253d41f4844d05da43e4406835506a218c404588bd065644244478611040a499c3958f2f00da)) (q (ReplayFast.packedGroup 6 0x139a390c635278505ee0bd8df90d2e02fc15a8720aa2717d4a81c6ed28d9524e20b800711c95196446837903d24a52a2dc2df278d508e26184b49e430cac790541d81861a642f6421f8776192c69d40e58c9603142f7821f01ca4c4c06283b50c9622bc9558d330b0650741ab88df29355076101826127f315cc0375313809a483c97ad2f51db11c56062871481cb039410f864b075222c482c87a5293624a456250a181d6460210fc21f0776194c69d949a843f51dc10f470186565e9c8df421f9812039463a90a1185e5e3c5e08ed919b21c0447e8929043e31dc6268bdb07024c4c35786b5029e30fa9e4cab111e94c4e63b8c6317b6540caac8ebd1979428663a88f78bea3024329870111ee2fcc47e892918ee51b488c8ab313a656f40728c6306525d0cb5e48f78ca635d2207c8b9024e103c47b8df911c5049e47386ab214103960728dbb1252526a072cc4d3016039461794192d06013461f8c59024e483a31fc64b05961a5c89380c3002d039631f87932196447407293c88c7f18fc6ba928b009a4bd61da863f255604a4388c7111ded2dd65ba874901ca184286ec8bf2c2a552c27793129fc319fc86e4cdb875218fc8428c9309e23f840d28cdb111a5d827f0cb4525e9336e31f8c9309e242140d2976119b60ccc19a8fe0882b105424952f5a7f2182c7b949fd861632724dcc9fd140226e44b5805b19ce1adc88352ad82ce1e92919cf6312661e928d5d3710bd617b4a1184c5108545760628064a1a7191c6724ee38e765b2c1658ee32975402616594909e573cac6244f638c86059c67cc79b19f13cae8698c52910b1e6c1dc922b126a0c7432390b301162212771c0830596177ea79853b912a5b2a245c6313149059e04182cb2986201477181670ec61e7c03096e7286e526c1d994912a6e54fc73e8a791a5a14ec8ae973d0d5e4a04a0e814e84fb3e4c2458e8880c7530c03195372a7e368c7d58c6282cf0ecc0b3406398e2018c63b41678596020c7958c9d100a3b8c13e93b10bbe22cc526864b0c8e059a2efc27d27620b2c7958c9d100a3b8c041893d1a664b74b4181671cfe0ca4101835100ba4dc42f380bf01021524be195731ec640246c0951282cf012c402923304064dc40b396390be2491c040806f0a925f0c80485df292619c433b4167a8ca185cb9e94370bce44dc1a892570cea0cac357816728b53cae32188b09dc723f4a5c93290c865b9c1dc8061116509f613e82cb100a5b9c0308de8993b18c4847832f91620ee449e427d84fa0b2c0419437100a0cbcb9e889518b2317c62a905125ba305a29dc6bb2c2509f616594b901062014a618c7d18de317463a8c670eca09f40f883b3065e5194a39879f12a24ab4b05427d8596020c4028657065e09f2245c6af0992464213ecc7518ba319c3b28c6f18fa50dca6194652e7a13f45c48ab31562295c75c8a690e7259b413e432f876618c469994c900c2104cad5408385961e54a0c928b0c2e18c43238643009621a464383b325ea530c40294b9127a45ac23f808304de0cbc2009491091631bc62e8c7518a230845ef8bf7102617043bd8f6a891722546238c29288a059a197c48b065e3caa245d5f304064dc4040853b091617c492b84a90cea58dc8d5448ba6e2031c2f3806f193a177cbe14083862e122c9b895f31e8e09341a78ee306ae222c041853b20e557ce4468f2b16e911fe71e847f27ad562639388890cea43f4a46944990761d7a86fcbd321be2f3a976c8bf25d9506632583bd2419447688e8dde8a77152429d53db911a3c1e1968f06a30b127424a8197249d457e30791cb0245418e6078c53178e418c611512da4225622665c3a724192dd63938729010129d60358f712bbd199e80486748a7714ecc1f866727b521162778e608a7716ac42296c1010e619cc0b40639846018c63442cb86760b2cb8f86470c96012c5ba8f4511461a5c45b853b11d24814aca857b10120b0c45382bf04de386c3ed85330c2e4a048af8929125623f4b1c928d1c5e39fc89690cf14ea332cb1197ef1df914ee165971f0c96191c025869716ea22dc90295951e8a229c451928122be24a449588fd067623741a696392bbe0d0c2a4888f010207a4a27826b230a386c53a95f32eae59bcb11977f2c325122165cb750a76449c3238697116e508c19d913721fa19d41658697116e2dd429d91270c8e44dc33a8f4512523d2487e86e91256566c35794230c96406445388a3025612dc8af88fd06765ff44468e0906ee23a41f9941903e2593c6388c4b17e230b45d18a8717b1593e86786172c9e469c70e564fac422ac44ee83d92c9e2fcc7bc8bdaac9f2ac44ee8ab314ae1f7439c877b079a2f928afcb751e8a24a449588fd0d2e0cec6048c07181e300485c915f0a76449c7a4864717fa2fec5c485c1156a32cc60187dd2db9457e5ba8f4512560cec60790b9125230046038c090d2e22dc940920517fa56545c48533156229a494e8c029dfb31ac6388c2d18c2306c83b95370d761dbc8af8efca25b02043939205225a12bc83955e78dfe3c247564a5b924a296a11bc2e9046d566640c9780a75710c403b538b92563d7a9c0d5e718cd497e6238c4b0fba31328dcc60d0c224136197925e9ea71ad47c94f0786520cbc9fc92c29ba722f4aa54b398a6e4e0258ecc2f1732309c73d8bb495b3) (ReplayFast.packedGroup 6 0x5e4cb41830b168338e45c945b997de52245fb8bf917e620645f6876519ae185c5a08beb0d6a16e448688f1125634648278ab3156a2fc475c8cb30fba4a6473e8f5517c916e65fc8bef29122fdc66b8b4117d61ad432b8bf310322fb43b28ad316b62c6c5f1931f2bf62acc5588ab51d7227dc6598ceb2152132498c8fa3175e5e4cb6183012cae3b843f787dd10ba2f9c2dc86f309aa197c330853d1436016c097850ca6332fe45f1931f17d6185ca448bf717e620645f687651726120c30e8be70616464468197932d86012407987dd0dce2fc42d188b5167a565a66bcbf929122fdc66b8beb16832fbc5f98819271e2d044948643115622bc49d88b526312d065f7903716825e4a98ccbe3263e2fcc5f79895077a0c2c3cf83a717ce1b1498c4cd797f22fbca448bf717e620645f687650d6a24344788ab3156a3ae46598cd71256413c5f887dd1cfa2f943238d191eaa4a6266bcbf90d6a2fbc5f98819121a23c45598eb913a652245fb8bed17c65d2c5c98cd706162f9cc32920127522f22ba5cbed17e62fbca448bf717f21ad440c890d11e22acc75c8ab519662adc78998970d0a2f8c67584c90eca42a46bb8ad316b62c6c7d18baf2f265b0c180965722763b843f7885d17ce448c4b1914f09aa5d2ac4bcbe317de2fe440c8765121a42a45698b5b16361bec37b81b7036a06bc2dc8b9319e63e8c42b8baf0fde595c891589597c62fc44088bed0fba2ebcb959891873a2f22ad4c6532b51619ec338bf6a353192c1fe4fa397de2f8c5fc931f2d062fa45a08beb067657ec5598eb917e620645f68ceb1bce1324103830b16820ef45f79865008e194c3cf852d2352022c9e64b4197c62fbcb7c8bf317f24c7c40c948917ee40dc4948acd16823e8c5598eb930c95e2e3b79660aba7176c04485a32ba557ee35a951c8ccf22d4aef95fb0a9a199a872d71106a91c3631d8d9b009242fc765879309d228ac38692f2a15f22dca7082ca99af2fcc40c931f175e1df4180845b15a62c6c4788ab3156a2adc55c8eb919663c4c4ab96572d8621740d993970fde5e2a006c31d0bae1e7400688870fee200c65b8cd7273e071c2d890af09320bb4872588790ae216c3c285c29edb10d47b65883904210cc47958798d5e1aec8438be69d671b04759531f88b6631498f890f30cf0cec5f955c98efa0c0421791eb25f225ac76e8f38a9e31c9c39495929b931d247344aab8c5a372436a868f2b9253c2552c88915562a944e98d2d19422c2497f56fdadfa31ea253c4c9094d4d2644484e90c6a4d22b7ed6fd30b14f769ee860cb0bf0204059585583464f7ab7ed6fd2fb731b445a9484adfb1eacbed8c312dfa1b14c1f57db8ec631cc4448c831c6a3cb4bfe97daadfb5bf45ee876318e6320c3c3984f87323732b7ecc73302e5bf4c1fd4c718815bf67518ab114d227dc4ee8ab918b60f043d586571182230c21b881315f62d0c5c18ce1253a09dc13c8e470a6a14dc32d867f079a05a4b428b392dfa2e9c06981ab005160f61d28dccb0731f7c40986b52d6b5ad473e45a18bb6168436d860cb02f2fd4c0ac8b92909600e75197ff89925fbe357860caf8718c437457a78e96223abd0cc510b8231d2b8dd6532e354436492910cae9b2494ba6424192220902b57c3592d5d4be649292f8a8eb243ca3a4341ac2a0d0298ed31d18f94cae488932aaf132494bc449e7ae0e279a9bec5f526f9579e30e95e6ab33243cacc577b92225dea113c015044d41d64889074af1f5ebcbd051e9924a47a2acbc0bf2b2d20de6c48836a19b248c866567d86b262d2afcc3333139299e3be8a66a55b0cecb3e4775ae2257e2058d2ad01610c8e3ba8322adcb08ecb724d5192223542007c625001d5bae0a39802a447249491149cf8c3a273a6b1d8c91ac50f9e19b83e6a7fb0ca4b75456b8d4215aa90dc765312941b6198921a9c430ca48364335a7fa02fa0aace21059502fe1998154810302fc0404141828202020a3c147010103c60788080817702ec040414d829a0202055c0ab0101055619a8080814302840404013802605520a8c01302a1055e009815681f3004c07c401180220542bc0c01102ad03d600880f481ef004407b49e7977a2e8460c8c6313ce301255ec38d15795dfe77f8e7caec30eac20a575b988631443588c329de33bc4622543596a250d2778cc3f187630dc60988191de15d6661f8c451876304c8288c24aeaf31d463e8c67188630845d48c332e631884805551d91e255b4a8e572598ce310c9a28c212cc230cab86c0e517495aa65db96a918755c0ebff8c7cadbb2f5c5de8c0515862fbab60cc51181a06dc5d4564f9cfa3aac5fd40af815e03e2b1cd1b5181955ee30e975aa6fb55ec9be85fd1bca03545cb56159c1a2e545d88387179556ae5f58bd318022e74b978c269e1f307460a8c11172e2fec7878bcc94ab29547f38080aae71b145e7843117f9516e6318bef18762ef45d08c0518920c04bbd53d38d6a30ea9e1cbb90d6a2eda6cbcd9717554e0663e8bf717be30cc5e290e91751125e24e945b092d49b663397051d7a4e02173c2e73029444645d91112216020291fc8bb0aa648fa273d26d09cd120e2418be4968b2d1403e8080a63b20646288c3318424c7464b4f9da2a60bdc7ce414382860202815c8bf29ea4f4c8154339866e0ce2273c019107a))) (q (q (ReplayFast.packedGroup 6 0x179c6bf88fd0b720e74588815b251660645d78db30bd22d0406380e7096e2fcc096806f040a16142618ad900c22fa45fc8421125227fc460442197262f945f584830b821ad48558d9f2129073e2dc839d1622039c025844102b60ca41a895150582073c3188ad9162a1e54ac593d71c7a11fc57041cf873a5454194835105822c449458205002a2b64a8d84c681cf0e7458883292832192c82c80c50e2a47040268125058215cc77b80e700de12340e7892908411106220864b191911062dc839d16222f940ad8bf306b204b45ad8b1b17263d7c30b86430c622fac5f38fc915b217c405a8b41010222248298229175e41e46b780c9262206045fc803f121a1aec84a8a49148a262c69692b5021a367416b838d088141e62dc8229175e0e740ad8bf3025a108c1b9907908962fe45f1953d1b3a3764a3050798b720e740ad8bf32f0e13b425a855117da2fc43ee96d717f1414e1ce832906ea33f40d0931095b30e74194822f15b13f262dc839d16222f940ad8bf30c862fac2e0863117ce185c194812d0bca0d44a8a83f305824dc46fc8be917ee1ac448c86f7148e2a9c97588cc9ebf16e46bf8bed0bd617bc5a088d12f6938e6b7393371182080414494a096830ca4c1b8b05911e2bc6393808095b30dd467e8687834203da096c12d0c861a1c3778d7e93ff0ca43218db30f264a0489b91c3073a35ec04084c7205a08bc2be837519fa4af422a82e527be1f4a465c64319f61c32343c12d0d0e1bbe49497348da31b940404687979216e4096864319f619fc91788ab115e2f943b1879506fe2ebc98991db17260abc5f38fd50c4218fe2f584b7007e1a8c2f6919b016a16d4368810c855f190c8ed92810d46466c2be85a0825b04b45f980390b7104b65f5867f0b722fe4157812d0d0e1a045fb8be9116e0b2c39286ef0ffe18fc5e4910b280e48fc95f8555306243f4be1463f97d62fe4157812d0d022fa43438bf71e8a1bbc46e863f17260b2c2dc872502aa2f8c45b884b0cfe0d746c48baf17ce232c83c46ef97d62fe4157812d0d0e2fdc3408be9116e158433f95de86bb2fe45f585b90f2a50644fe8b40855f19fc2dc81590d121a145fb8be9116e0b2c3928a2f111e2c14b88412d8b720abc5f1835d17ee24ac09684a18c8e414a096c2af17c60d745fb892b207e2e4c5f5815517d21ad433f8f5f17e22b645d7890d10962b4c5ad8be53032120c2e0803f0dde42ac28984b709424a045f396d717121f743f18ab71e2604b2377c81317d21ad44868aad14150d761578be310962fac33f88c30d062fa4377835d0c960eec2f68fc90bd51bbe2dc850b875e2c421aecb9317d61a0c5f48ad9175e0abc5f1884b0cfe16e45698b5b16362f94c0c8483007e38e45e4838706ba2f9c7ea8af10a162fc440787250dde17c405a816b241615542a9820731011bbe2dc8beb0d062fa439288bb111e203c461884b16525c421aec387007e1704486867f1e924a0405a84b72156282c5098e051a5a26444db8a4b02220434377843d11e223d440f835d13fe0bf41244e3997ca2fac3418be91186212c33f83a31c7218c47a492811f9322c489b806102d6201271ccbeb0d062fa433f85b917ce2bc45f887251176444488592bf0aaa405c87f4af18fbe5b5a56cc2af17c62fac2dc83b90f2a359ca0c8b111fda012c5fb868317d211fc2dc879507722c44a0c804b22d63fb45fb884b13fa2f9c2418beb17923f54003850b101e204c5f8872511763f2456c87588a171aec5138aa2855f212c5f585b9055e2f943c9850b1726232c5d793a913fa38e45e448cb97d62e4c42585b9162208ec0248a3117ce3624c48450bb01616e2157cbeb121a1704774850b055e232c99696c2919724345698b5b163657ec5f642af89fa2fac42585b9055e5064c0c850b2f12204c5f8890d0b822ebc79c87db06023ba422d867f15a62d6c58d8a5112ae5d2482c893d17da22d4afd88e9086a06bc1f9846a855f142c7748beb0b8213f422d890d109616e45c9804b090606dc157879513fa2f9c35d8d890dfe2f2452283a71a5a60d45c4987f17e10abe2e084fd121a212c5698b5b16362ebcc0c97891e7200fc41082af14a2284cb6185132bf65fac7d942af871a0c040db895715e20abc465808e8a172fac2e084fd121a212c33f85b914fa2a0c5068f13265a5d2c5c981b70dfe1abc35d8be70c624a048c884b725161324c0c850aae9713f45f585b92832192c0269749075261e437f81a91ded5d262dc941926254cb627e8beb0b72120c30c941917ce013497a4ee997d63ba45f68baf103e1afc27e85b90ef65e2473d8a79172634b49968bc919b62f9c30c92b49dd32fac35f85c109fa243442585b90f2a50644fe8b9309062f9c0db92b51dd15b0e3609748abf71dec2e08cf32e9a217c410896b1db944763c9911ca9330cd4ac05489ae22223a98fc6511ae90c9614482c729420b74192531981e2460294ccd8917f137c67c98ab31aee3ae43008df11b5d3e8e3418f0c9eab043c08880c9016a46042f74f0d8d623c349a34ee1824e52642054ceb923a2494c334cd79fde3d647f24bef874e53222dccbed0b720cecbda45b997f22fbc5f9948910322fdc2dc8be919ae33ac5f3830b215d33ae5f7881919ae3d144948beb17da58645f293a9215d335e7a2892917d605545f18bef1792) (ReplayFast.packedGroup 6 0x57dc4618e5d17de5f542388ee3214246046c2862721113b8e46188c50d8e2b443188ab31a6e2fbc23897d51cba262cafb85ef016a5a446c281b70c4e387a69bc6c715a2365424588c5118640040cc90231d72274c87586c715a218c4bea847104264c6c69b83648d8f2314afb90eb1186134c83c90230d8e630c80081991ebe2acc75c931b2faa3d8c72e8d891dc63614b908ed69ebf2314afb88c3200224143ed8e9b11ea39747af96e70c86018445546c7918641e481190eb09a61b1cbea931b19922ad487f46c78d8e39744619079204643ac2698d952df236147b48d77156643fe80088c52bee066448291888d8f230c83c902321d6134c46295f70c32247487f86c71aee2acc6de9000a0f3230c91f8e5d21fe2314afb891d073a0ca483c90eb09a640046f89305912a315a91fcd9523bb24cc6be4f5f9b2a230c4998f5f200141e66ca86190c4239746c2893320b123164619079309236541d788c51b3e191c90448c59b2a230c83c98491a7e2b4427e91a91b0a188446191dd118a37f491f8d77156640042ef88f0a35324d482c91a90f364c4a91fcd95118641e4c248d3f15a247746f290eaa3bb230c83c9849247e397444a91dca47f230c83c98492002365435d8d3f15a1482e49c831d0bae4c12875cdfd247d41e646194269bfb230c4489849200237f448190791cb937f64618891309237f490595f69bfb37f440788c31b2a40044489849280e408c21888f31572255c0ad98c906fe0ed472e88c921d636126fec8c311226124a0390231b2a40046fe88fd126a24ccafb81991cba54f46c281b707065b0cc6192e11572255c4648468ad873654461889130921e346fe89331cba24d4afb9001280e408ca9e8d851b122b444228383036e066447e9711119211a44f796af13a622fc9ac960d01920204b20c14d016554f64618891309236543c6951b876a37aa6fed51b2a7a3654461889130921e346fe553d9186400472e8d95112261243c6940720463614688908f2bee3624b9e551b9186224483c9848a9b33a7c07883730e4e1d82a35c6db0dba0062844c0c901d642246c2540791863654448922d30914cb67fd987a9b270ca402e962711120e7c6a6807d01e603c400c84eb1b254bae37086df00314a6643f8fcd109148fe62a87e518c148b61ce815aa4573af46ff520d901e00aa905d8051b29477683c8ed71b0a31546ca88c31af6190c811922b2faa47741d78ad1245a250c6cf4ed79132230cc2483b51dad4446bde90009daf230cc248d951dae230c6f98deb1f2e23f449a87630f36400403294b0a1ff1aec8005079b19236527e4c57f0bb1397672e8c469ebf17d435d8e5d288911ce9d9847329b111c623894849cbb1f946254ad1985a1f94614447195a211c4a619729262624d482c4d9f98361f9460b4d2386525902568c47106fe530c6918bc515a23032691c47106fe530cbea889518062b461c783813092408c7cb8065809a031432590590ae624cc03244719cba5f546c2838d2bee367c8118e5d1b0a5f541c9984906fe530c3ed89351a46543c82d87630f32185c2388b6d1ade081c0648f5f0fca18c46308c2d15a2306a7afce5d2faa36141c998492986367c81189351a461e6460b837f20b631543ed84711ade03245b682072a1e185c3b1863115a230a2238c4490896006449a950f065211c272ecd9f20460dfca6187db178a2ea41c68393181a612419489351afe39749f1844b08e33ba47af8e7f08e2525c23985c90bca179ca3585889ebf08145ac8cfd0c6203da774c9350652104c18d8e771af64f9a72ecd9f20462f145d48393309235bc0648b6d040e530c1c68c0d126a29343cc8c211afe185c3b1837f02b6319c3188ad11865367e6cf8bc5070e2ea26cfd7d5070e36165d187e5173d3606200832b05b60e5c2218d8106ea066c1f682e303ca62344a7419b9b0a066c0084d85aba2066c0a84d718c5a13c43064ceb84020d52646c31926092fa637b86fb0ade35c258ac583098d2b4e45a8cb493ff49bc1ba46398c72324a377c6cb086a23d22fcc1c9127236122dcc929245d120e31d90bf09d224dc515804907724832220c7252221073e494893a800716e40e7800308435064096d80b2625000eb9a85b9025a63245f98003075e2f8c1d98baf039e1a84494840b17f2433c5f891e117d90d7699b85f2825b000c1d78be307664a241bf81cf179204b45f9833b2e6904b65c98beb036e33ac5d7812d0b72212c180929917ce28c45f29819090600fca308a4914a2262c4d88957021e17e475840039726073c2dc815b16222fcc5f2842109060d747628baf000616e458881cf115e18c45f3815b17ca2fcc5f585c1025a2fe448692390d765cd4522904f1a5a3ffa1aec5b916222f940ad8bf308422fac2e084831726073c5e4812d11fa11045d78795251618c45f38bf906ba48e435d8be3149229144958d771a5a2fdc8138fff154613243928e5c888316e4588842109062e4c0e785b916222f940ad8bf3000624acb9a400397f22f241c3878917d617042dc873b15a62c6c5f190cf1b124e5c774800313dd108632186ef115d073e2dc8441039e179c5a08d7f17da108473f88d32f6910862dc839d0882073c2f38d7f11fa2c440ad928b30322ebc6d980e7096e2fcc09689ff058601845f486ef08422fe24ffc441039e)) (q (ReplayFast.packedGroup 6 0x182e52f94e289eb3414274852f06de219c3af4453917e223a133c64704ce2f2cbc190af0cd9099e3238c05181e0d642298ab313a63ae41338bfd2d064b74b0a8bb1042659f400188bf09ea1e6445896791d0613246d78457180d13d66028c09217a5bfa229c647181e114cc0f833b015a23f4ad64453981e13d430588fd2a0e3d2cb2486d71ac5099e6078d7704ce5b9c60086bb08a657845ca861d1d59099e13386970cd9114e6028bfb0e8a5a0c5ca4267980a303ca7682670d5e1aec6008e990cd9099e6bb86991d72274c1ac8c0f172a03543a28bfb098a191c260806f0bda5c4404086db04022f8c229982925fe0d3c9469615040e0af403082668e8b134c31090268d33303c06386990bda3d7430b864b0c8e30045ca96d517f51b6e45f832b06b2303c36d928f0e8a051481583ea8db716142bb86db231658f23a2c32b06b24a3c03791c127620a1c5ca8bb12c2a567c06a94ee8db713145fd97211805167e45f9655259e167a305d2d31ff223d445d973f084659542cfc54d0ff21a5433d936f029913d66079559217a4ca447d80ad219d114e1bf83b530522e521f3c32b117e3d7434796e72592513cbe980aa86cb0ca45404327975a2f349118bca864b22fc1f8428f8b82579a146ceb123f626ba011c2230045023691f8637011a423c45782af1afe0ecc34f93370d421e940fd91650e9213bc3a885ef2e2202041a5888f2c0a38e20fdc63725e6184436e8185a6823be426385ee811b18dc351923f0096023497986110db61b7438293fb0032470c9a0839d065236cc0c287a504623a84a7882ed0ec1061611293cb05be099410181ff00de130c078408d925223f431b91db247e13240468db3116234cc1bf818503f61a7c146828f251e115a147c6371b6624a469988fd23b6350444a97f4851b5cec00190cf0e8a49b4336953f29360fe4b578f672db907ee94098a32385061631b808d11624d4c2789711030a4a048e184c7069602042be936325bd061631b93532e2234cc70d88b106fe36cc49488fd0d46476c91f867f0d1e1c1434f933719d2131c064819b0bde0d241a580812686513c22983e70006433c71c88c1040e0c943ed94910cda526cbe6973b06ca2a944ea98b11ada308496b8bc4811b24a431b86a3247e012c45281fb27f617bcb7385eb19d24cdc0cd808d1dae06143d28d710e9213bc3a88b4100320a34040844d1c710616194955d2d3208941109500811b5b9c34f93170c6e1a8c674819b01924cdc49488a511fa476c02593430112021c2298dc9051a1e94be684f5304e080c00a8003047209941478847030a02343e9428fae765244a9b866d070638cc834428da66e24a427787512e22020444783e71c7107ee3b1892911fa18dc8ed923f096e4594254806d0d3e15f42c2971123863b8c0408af90d5e1b6c36e860b1b9213d400c9787111e1e543a68751064e0a3c790828d0b3e530c17781f1084607ec39c8a5314b234b44db88f51846365c5e341fb83f62eea147c451051e230257cc6370d46476c67496ef15f148fe31b8d7519b24aaca0787050d3e45948c85103842656624decc2d137a440a391c06f266e1c642be85ea85db0bb4aa2411d823a1c8a913c7df030d46ee31b9168a1d71e546f150238e4a4ada800ceab1dff3bfc6684d419a8234cc6d9966e9cbb300c48280032ad20fe4bf2845d15622a9c4ee98b11b6b196c1e64d9f8e4e03c26cad5531af6601ca8781b90ec61e3431894d49b0b30d4634876316da35bc10380c9237533764818be090db12dc43648b39266190c4594ad1920a2f82032d5530c960ea4a8788b11f2e1e6c032419991862244c24819919ba36120ccc8c32002230c4489849118a57dc6ca8ad1204606641c18db5126639740db88c9118a57dc48290eb13ea4c12568c4711b3e3654461889130921e6456886171b652b462388d9f1b2a230c44898490f32191c6d988c3112261246ca84711b3e40046da89331cba03fc46295f7036e2b4491386b531861abc323879911620dfc48290232ece22fc00196af25cd489e2388d9f11862244c2486471cba2314afb9001120a489c46386faa44f2314afb890508e2367c6ca88c3112261243cc8dfd148a34b46d992d295a3230c44898491b2a11c46cf8db51266397446295f720022b446c490230f3244463238db29b6b230c44898491b2a11c46cf86471b6943fe1d8915c9f6310d47d8483f89c220fa83cc6db26153b5e36e922688e3230c23894848fcb160c72946c7873646fa238c6c715a218c46ca98a5260a37f427e8e19118611c446287e52221337644a8ed688e333742384f5f80d617542c1919a99bb1b1c3188ad088e3230c69b98c30d8e2b4427e88c52bee37f46ca8329073a35fcc5288fd12665f54238804d1c32400472e936b0d6a1a0c6c281b70c4e337269bc6c715a22314afb8d950fb6230c8008631120a3d7c72e8d3709164a042f797d508e219fc9b880b520f242241ce88af2d2236140db8627007e04444c589ef149243b437d80030d5e22fc79b93b5232212c404050898c6236ca83ccdfd0d8e2b4427e8d950916386446288c320023da644a97bc9a6f1f6c6ca86c715a237f47af88c320022314afb89051a6e3da40cc85df11e53da631887db00c236ca7afcd411dc70184b734d37956634dc4c586c715a237f431884fd118a) (q (ReplayFast.packedGroup 6 0x3a0e1dc8fed292138e6040835087770eec6f54e2d83e6141462f8afd2975349e44687290e4e349a13ac5051d06141413a8d5c9bbf301c60d8c4b28c22e8a3f2c6311e921f942f7427584ea2c94282880f1a82423c0468ddf1a0a3cb4a7887052385350649e908e84eb0ed46a08b25138607cc282859304ea0e741d990d1184638b471c97f684eb164c96e82749a8307cc6384b25938607cc6a049c383e631da4d3c9c313ad117e358845e92f7032409580b283e714144bd970d1d3231d40f98bdb134e30bcb0090d11b122bf485c49a792f63a6463a82cb1afa1414a9b859321a21ad47a581f317b631ac414882b2e1a03945bf8af7167e423c6ae89fd11fa24ac1bf80492172588451880ad15662adc55c97f90006274c789895721022c9406889a69e9725ec74c8c752e1a0394a9b85050c2e606c86886270c3a307461789fd04eb012451841f392f63a6463a82cb1afa54dc282960121a21ad469290b91e9631ac414882b2e1a2dfc57b8b3f015a36cc00186170c62191c2158d511de630bcbfc8ab315721a143408f031aee344c06480cf226225ac64c93d119fa25144af8bc1040e09d40f989729e97141447e8a4c9d3325eca3b4e83875e3572728cd9708a5344e7b68d130d9d25ee409897b18de225485d4dbf9b7e3ac26cbc7270e5202023f8c78905fa1fc47404d278102623a4bdc8132a6e141440782cb12f642e4b0090d11a4e49e46cb8e51074e4ea4875822900962234135826d06ea080c5704e518a0a204c165897b217258048688d2724f2365c6be86b52222204c85c97772175365ebfd8bd92c1e2ae46c48957185a4e5c4fe8bbe9a4f1414a8d497b95fa14166cb850512f642e4495903f102e49e4b8648178a0a54dc6cb897b217224ac81f82cb1afa1e4cbfc8795102e204c6938c2d0d8a188472883a31af62052728cc2d125640fc056981c9a4f365c282897b1a4e42e240bc5051b2e25ec85c88171a4f18c426f48178a0a54dc3c997f91b2e0b2c6be897b21721e545e08d27125640fc40b8c2f0a0a54dc3c997f91b2e0b2c6be897b21721e545e08d2721a2189c35a8bdb21d202b45f94d279af6023408e8bdb185e000c58ec6c5135b1884874497b9b2e0b2c2828d7d2a6e1e4cbfc87951ca2204cb868bc112f624a4321808d023a30bc00186c50c4243a46bf8bda92f71414a9b87951ca2204c5e0970d071a1e4cbfc803f01ca116c6cb82cb1afa5fdc86895390d6a189c0db897b2c422f6c5598ab71b12262c7898b1d02223f8437d497b8a0a3944409970d21a206dca9b87932ff2189c6cb82cb1afa1ad422d95390f2a2f041c6803f16fe2cfc414882b1d0630bc74c80d312d625ec4d689b5131e3c4c0d980b6935b1414728882b10262cfc4148b7f2e1a365c1658d7d2a6e1e545e087932ff200fc1c68627036e3a640698079135a033c06483590d6a2bdcbfb873b0ec6075434c94bd03ea349c123469994922acc34c4e99a2da473a741c5051ca2204cb8695370f265fe486886270f2a2f0401f8d97059635f43b18631036e0e3422d80ad1afe0e745a08329000639646a8834f2d1a2aca728c50518d6243ca9b8d97059635f43c98e51189624a4321808d115e30b41bf86c5023a000c88c8ab3076a35fc4e98ba330522f6208ec643125222bc35088b9219238c449d85f3023a4e12728c5052a6e1e5422d8d9705961e4cbfb804d0dda15cc6ad46998d6a189c48882fb0d3206cc8414d7d987e204c61e4d5b987a1ad4c074a5981a600a231fcc5518ae204462c45059b2e18fc28289291af9141631f8c7118ee3504bfb87dd0f26308c3ca8bc7009a365c1658c450ec643442e08a591756189c4278c351c3a346c60790630602255453e867f0a09213e358884e94b3192c68d8572909f31dc5e380ff1cf6303c49588178746205619497e1092e112c9f3463f98e231dc6a097f70fba1e4c6118795178e365c1658c450ec62f8440a88fd109e18fc86895391c7240fc61a8bab0c3200fc1c3962f145232cc6b68e0514b21cdc1254815902a18fe6cb892917c231dc6a0879318461e545e387630c8602349c786a11ab630d49898bab0c42035431f481598e231dc6a097f70f26308c3ca8bc7102e20546cb82cb188a2e2c5818b4b0ec643442e08e39207230d430c931317565c9c5148d77196629249ba8dc89c731f743188c230b822f1c02692f51756553c01f86270992144c5068a7d09be418a719c621239d372631386b1221e445a6cbcd972a0a2254bfb4d97afee22546374d71978a358e44a8bba8ae70ed4325857322b93506aaa8c68998b190c77188b096832d04af747c39176442c3e183310ce63f9c3ead371029a0a2c20483ee8f871f0c34b949a8f8722ec88587c31fce1cac95f85552346405c87e90730faa3d7437447c3917602fc4478cc50f8660c4aca86470be24d842634cc5917633147ef949a998b110445d910b293642bc04092dd240a2be622088bb221644dc2639567263201b47f88fef1ca119ce45d83311fce19ca552d34518cd19ce45d92b722164b2c0a6906d0cf646c400c93270ce52a0631b92f30c221b7477c4a5f97a6314c8688ca094b317043c48b6921562eaa529d47f1845219e2e08d48908f211ca7a86790cf616a400c48478296331236dc8132539125e20b8497069d1a66377896b087e45ea031ce1b00c5) (ReplayFast.packedGroup 6 0x27ea47bc3810ca60ed46ba8ce51f2e23f447b921b2b91010e264832917c20e04b88849f09fa17d431d8f8f0c2213640d18a091c7e257407f83b500863e5c7588c7683bf14246078c6908e63bfc6298bc714a62f841c081df15ca2eac6c29431211a433c4e98c7d13de365619d939718ed3616056949088af59e422b4ae58c760ed476c95bd19c9077ea4884730c8e294c2848c691dfe0cec056953903be0fcc5724cf5975630d45f08c0f18a640e441b8fdf015a31f2529c50908e63bfc1ce90d306760b3c428c8b529c1199e2bf8fd88a130ebc239864724120b3c284949088e72f1c6118a53210e2eac33383af1c5242bc6348f2908e6282c67a8def040e33f45b69053089620d607b877488e72f1c6118eff14a6421c3338e29175642bc6348f290652314c1d786b906b230d4269803f0c322144289851118ee16d425b833b126a3cccc038c7d1b0a36549f1844b1ac220d42398ee906ca01bc2f285470b1142be1d7815b20c70b3c9cc94908ccf5244607908717563bfc6298c2314a62f1c19d8c77059e317c73d903918462f1c6298c77181e317c73d86af116a1e2434b90630cea1f6c89b8666a0c7308c6298bc7181e3d348314f339e66543c7948c68a10f421c9895089945e4e0a810d0212c65421e0268eff0ae6192c8435021867654e2529c04d25ea294a08ac1152301294e5e38c23175600fc77f8c530c4e18c452990210c22464406486af2112303c0db90831316292481590a198a631dca9c8a10a11318c4843cd1912565242841c1b7071a043a810ca53204213bc05f9083059e32e445a9490a10748b4529502194a6422481587a49ba722f4a704a538c62294c6e991910c22392e0d193412c21374e5298bc71c522eac5f08387184600fc77f8dd31c964a0435494909c9713243188c5318462eac31384b70b0614447a48a131c0a02d4c5189911496043408880c9036e183c60786af1e6631dc84182ce9ba713243188c5318462eac313867f25023d2425b9137314612a405a85111426264408881b7181e3ccc16787251ba605ac9c5902094a70614529867f22c64a020c2c631232218440d1818494a72f1c7148bab17c20e1c3188c23007e3bfc6298627099240ac63b82cf0b82144c5058a131c0a33d44c88a4b1c96294c27784c70bde02d408680c90c1e1abc841d09511fa413ca5c4eff9dfe31dc815c33b29212c962ea8b249fdb02ec2f64eff9dfe317a794cc350c4230d45f080d509a65bb277fc84b059e225463e8eeb92521402752c20103dd2c9634f919a846f0cac7f38b2514aa0a4c403823703dd2c96195872d2cf202041aa42338fa21f5c2d5855683e7203c0f982330eb1296e77f885c92270fa4227844d0031176e49992308b4b022c04386ea859f524416789290c8635d41678643125235fc8ed80ad0d4231dcc0d88af12760ecc44489130d4617ac2dc919b0afa176c8b284c70116169400a9206859f52446298c77109e0b2c5928c69059e296c5e392dd0616308c61a90390ede5b6252dcc7118d20b2c6298c77109e1dc452d8c3520723a94b6c8c229d4b31c442795a918ee303ca9c8c5f0c961f74b958be1065256f46bf4a5b8c9631a463b8f29181e54e452d8c5f0fba5cac5f08ed9065256f252dcc0f18d21dc411d864b18a6308c0268a5b17c242848438eeb1692472a167cb2518d2213c63b82cb17563a947f68e1d18d231dc5e3877118a631c405684df059e000a7f6c84f18ee0b2c5d58ea5178e311462990b71846191c05684df00062eac6298c770ee231c4167cc0f2a720e3462f87dd059d3a9696e830b184630d481c8ea4964b0b2c6228c5318e231dc4278b250ec61e543c98c2318be17043ee8fed125640fc8158a7d10b20bc424e506d81a6033c64d449d92560ebc20b8495093a065c24081cca05724ac81f8bab18a635dc1d784df102a3874b178be09fdb314c63b8b250f26308c2e08c5f0f2a01345e38763059631145c58b03169631c442795392b4e29ec5418a691e2602b42b98ce1253a000c5d5827704f214dc7f68dc918692c96165884f15fa54e46078c5318ee2c9496e89fd2832308c0258c3520722eac2e081b72bce2f841d38fe195c238f41709834964b314c63b8bc7164a3a645d58fe12222308a7f0cfe1181d3fb66078c5318ee28c46118fe18f12569c7a6c9c315052c965e38c0f18a631dc5928d5d015a336494490cf175628c49cb8c23138627ca592cc53186a40e4056812d1fbd213e0f994790a0b09d40f98c7d0a0a580213ac27503e630d442781f328f1213e0f98fe11e9a2c945ae884e9fc30b2c63e4f4d9e9a213c13a8b2503e61414868903915fa602c0568fdf975618748d34f4d83e631f2147cc5118422f7cbad8ba92d820a3a7a5d5f3152d398e30b8f4117362ffc4928e9693870e3401f8789036e189c2e0898f1a2a3c4c08890ab28c202d4731484f9c5a09d40f985051846434461a8f4b13863a645d58a4d127a0b2c622884f18bd3a661d48dea938707cc6118f4b178e01347169539181e2f844e185731755270e1c089c30f120c04868827503e630d430c85c1036e00fc06a8e99021e0b2c4c68c7d196650bc7404f4b83e6308c8688275138617047169539181e2c94282880f2832012c5d581b715c22f840b38e99986a40e4af34ae19e9a43ac11483a71c7a22341ba82bb15c1))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x203c4f8851316222d8a4f8c095012e283453e889510ba2e1c19d8b7e8ca3194449b8b5e90b7418c5c189f106a60ed442d49f1818a216e5a7873520c62e0c4f88045067602b47df8b7f16b62d7c42d838d150a255cb318e81084a39fc5ab49f1a1122dfc88b8b8713e23efe20b8fbea1130cec3c698c91a222e1c5b7891d16bd3dfe5bf833b0e69216e028807500a601cc027807112da212c4278095012e216c784c7dd16e53a061f984172e3a2d7a695c61716de2e2c4d486bb0c622d9a677c891170501160228734961301d4039807100a6013c02888952f4919461bf838d116219445a747cb920a2e2a08bc72510663dfc3e98577262e427a022cb730f962dfc022811713e32d7c329c90f1715045e02287cb16fe045c5c18465920e2e2a08bc11715f9011608b823b11262e0c57e8b5f13e20dfc1c6804511622d3c329846493e3045c4498b8315fa2d7c3e58b7f0efa025404980ad16b627c4236842b171527c608b8725012a02444f789f1136232cc1248b0922a91f2e19d8f44822f1cd48318b831dd61cd408b823b0f261196026939916be0e34232473580a2014c038807300ea013c77f97a4822f0144029807100e601d402797a50476418c5c1879316c6013408b8eff0c2e137c7758b6f0c4e11962b98b4e822f418c5c1879316c61e345bf805100a601c40398075009e5e943b180950122025c08b8207049226d46b689b11e2627c453e8465170e1fac42f8e8112364e3c5b74465812a024c9cc8ee116be23f4494846d22aa26a44778040822f418c5c1879316c61e345bf805100a601c40398075009e5e943b18725012a024404b8117136a26c468a8a7d0a2613243b0880f10b245543f588fd1dc22e1a08bd06317061e4c5b1878d16fe0144029807100e601d402797a50ec608ec86381f1022e2d5c232873503e234ac1aa47358f261e345bf87632e221cd47028a0d149629f43e58b8709f62dbc77088fd114626a40208f8d222113ee49484fa8f97025404b87eb222e217a39ac32b16b65c444458b630e4a024404b917d0a2612dc39a84c90ec212d4020880f0f7e3dac47e890111ca2e1a232c7630f262d8c0f8811716ae1c9404880971e12222c195971106862d6c232917d0a2612dc2648b010ec212d42f885ef0c861efc3e588a3274233ba232c3f31426255c2328b5f082e3bfa232c095012610942324f098ec61e4c0f8878d16fe34ac1a988a51dc23bfe44a8b869a572d8c0f881170e4a02540488093012e02d477f917d0a261cd426487612626203c5a788591a56044277fc0b50122024c509899102223bfa08bc0950122024c04b83291cfe2db41ce8cfd07e6108c0d0835301923c242648513142626444ab810f08ca2d3c5af8117090e3462831c05100a601c40398075009e224cbd24ff1898217ba7c6c72509de1d8430698550c213d164498b829e131c943b093df06f13bfe0628b4e9d0722445c34303a2a20c0a70ecc3f1f5e30ba67acc431f5e30ca622cc7d29e661b257cc32925512076b88805c90370eac4a742cf80de4cdc6d44045925222b2020ceff0081002602096e70d1e190c0048f63226e22ecc1897c92921010600480452516317c70e8c6919ea0b3c63b8045001208ec3b294bb25ba4e6445a8c23008242bcb8f91370cea19ecc188ff1028a338c844814c808330d42698c7718a6170430c8c0f16962e2c622903915f24d1c6b581af036e28a440e881b00813876004830b2921350e1de80c5237e4aacb4185ef2ce23e3267ac009008a6292113c40f1e8901166a18009008a1e54323864b009618c41d988692b160b3c49e987f0e4a02b445a9835111e33d4b8890af044d350e00480450f2a3a0a022c6470c96012c00480450772387449a831d1a86221417590b29c3b418c0224af995f2314a022cc530c962eac60781b718d2191c6118e1d0c62185ca48833b008a2be66229039268e3c248504045a9220cec1678ee1116a191c056864b1c3a185c62990af0dca01141948fe701020d942f888dd15f145ee49e958a844f155487e8226a2db155419c5163896e17ca8aed5d10c29452607880b299372d0c57d8c9aa22f24045c551118d762d9a875cb6f12062e2a864c8bf26e23f3c8d290f919d142f6101832906a642de7f38080a15f317c34b94baa11b05341f75087917e54a4851867aa0570ca465c50098366033cb8d4fdf898203c20b1c8c3082e5e6c00b81629ecb3cb468281a301e93cce4e580b29dc322d47704cbb8bda17bc65d84c69e5305f40bc91490aaa02ca774cea12bca0dda714d74719aa4b12119c0150e5a08ca6f7c8b70d2e23a26cac8f10a5a23ca6c2d657105e10cc7b24ae5ae7a5094362933a94a750dc8ea889516a1125e20b8497069e4f9c04393c693f724dc917495d987e1ad462648f7974a30245ed8e6d185d14b6ab998bc80ef2ec45e58c05217a01da091c51d024514265e08ba517b643a46174473899214b20efc8bd0672223a004c473001214240ef939b29211426c05902b0e19077e239800916ba11cc004980b1dfe33d48048eff08e6602c67a8bab18a630d430e879300861c94229804513f5010e19497d92e21002662f84731dfe314c5e38b8b16062d2c634876b0a12303c0ef832906562f84a1890cf04260e044ea89d3196635b466489ef00121d0c761859b008630d447b8bab1b2a) (ReplayFast.packedGroup 6 0x1cd45a58b330062225440c8de7168e332449580ad156a2c7cba38b1a844f2d2c11383fd0ece2d0a1fec03307fa2cac01786c50c0628a4664874713532cfc19d896c844f0ff4595802f0066089cb2943fd87fa06fe0df8b428ecf1d9c59943fd87fa194c4b6cb47112a2cca329c6431252607a1fecb4b0ca600c40198b2f0d7625b45148a2d1aee33244ec8a49156636bc59d8747167e0cec5a383fd12062c3c6ce861d084626a458b9807163e44640db80030df619fc33949a9969600c401792ff0b3e000a1fec64b1d322c5c1fe8e9b163d1d1e01880330e8d25b65a58b2f122b1aec42dc02f0066180a329c1bf16862ccc3298735967e0cec44a8b468ca700cc018876316661d0c53189a5037e2d0c0178653165e2d2c44a8b471dd60b2c39a4653806600c43b1874314c6269468a81bf16861cec01786532e8a180c30e86b1161e2cac1da94b28f972434478473596561b1430146539646186482a422794c6269430186c5169506fe4498b32824b031403d8703008e0ec40df9711065238ec092413d91fa589448a809124ce119205dc32904524f5c1cc93d124de53c41a8409798522e7c72a8bd4812b0a4c1458147027a152c0374093810e022448995328123105c4724075987e0cec620407394ee30ca038cca121be23c2029ca1b0a7901466008f871899013e96e953e808b1cd48318b83012a2dac0229683169d01163e58b6720c62e0c04a8b6b0596089c4948b6f10b605545af8b8b06762dfc329807100e6014403a804f00a6024c577804516a618746c489a916ae292c04893a90ede2d8a04acb8b20c62e0c19d8b7f00e201cc0288075009e014c0498aef012a1d945b940958f962d9c329807100e6014403a804f00a6024c5778095012e02ea459c30b0c6253223e5c9f10e69194e8318b83008a2d4c3e58b8706762dfc3298b5f07722e2c4868b6f11662d9c31b8d3a916701c4039805100ea013c029809315de418c5c187cb170e0cec5bf865316be2e2c4868b6f229625b40228b5324b62d8c0aa8b6b11fa1b148cc8b0b169d1f2e8759063170601145a987cb16be445c5bf879b077222ca049d063170601145a98795012623f46434093971601145a9906317061e5455f8b671a6621a430b8b7f160e2dbc695885b012629142118d2d27ae3a8c5ab8b7b086e1c947908b5a960f418c5c1804516a61e546f44abf808a2d4c8318b830f2a34cc83186311705024e049809710b63f146ce49f1808a2d4c831830b17050036905800d100232c24bfc14100dd216e35d8b8a812332cc7029155101e01145a98091012e204c40c8b7b16ee08a439287611bc613243cb851316c51c0e0628b6104064f12314c331243d0116022862888cb0ca420b948e855f032408340458e062dbc9c78b09170e1c0c5b78929008a190cc0f8b6b00e201cc0288075009e014c577833b16fe2e2c40c86a108ca1dc404a809716be194c52d8b67247e0aba381cb09170e0cec5bf870317152166026864b0ae6346c9894465971611945b78b09170e0cec5bf8703921a2dcc038807300a201d40278053008a2bbc5848b8706762dfc40c877122aa29e46968a7d1d72379c761820716ae3f2c5b6446596122e1c19d8b7f00ea01cc0388053009e01443268b8b2f4a02b426f8eeb299a2d7c4b690cf23c102ee40c8a5a814724d482d4045817608ec194804520c604b45c14045808a02ec1958b5b169e028c5848b8708ca18a68318b8288cb0254165892b12522dac5af8b8b2ef62dba051c0a317063a0c4bf8b7f01462e0c5a780bb2e2208ec232862b0c5227c2232c85901760ca45ab971110b6222c4468703153a1194450462997062d3c30b86290f522a0626085ea8e073c4c4c780910126025c08780c901aa2d9c2778611208e1854b2f86af0cfe1c0c37c8b6e92ff028c05d888b19de4e8c5c34859817608ec3b1878b13e1028e7bf8b4f0176014403a805300e6013c038804512da08ec04a80971096213c0518b5f1e1225fc42c87630f1227c60218b6292ff02ec1958b5b06522d5c2128b4f2e2229f454289d312ae39b49cb8b6716de13bc54040a3808a212c42780bb2e22127c42d805100ea014c039804f00e225b458380950122024c55f80971a4237143b186172f4a1f744f8885903ea29f44c58111021e02dc051897e90b702ec1948b5710b60e1c5a7485b81760ca442d8b8306fe08ec586931290b70e241948b5681770144029807100e601d402797a501763d12314c6290d422dba05dc04500a2014c038807300ea013cbd2885b03e202ec4f8877d16fe0cec77f49f180a201d40298073009e01c44b68095012e431c4d88a7d112a2e1c19d8b7f109e1f7442c40bb80a201d40298073009e01c4022896d2f4a216c0f8823b012a025c1bf80bb0ec61e343c98b7f109e2d8c3ee885914fa26c444a8b8705962dac4f888af1be6190c5a78b8d070e2d7c40a8b5693e3025447e892917162dbc328c6b52c1502ee1bf805100a601c40398075009e5e9402288ad116223f4328861716de02ec4da8f13135222545c382cb16d61ad45c540bb86fe0144029807100e601d402797a501761df40ad8b7e81770dfc42d81f1047602540488245040e27c4394872716321dd405d8cfd169e0e1c5ab49f186fe22c430b88ad11fa0144029807100e601d402797a50122025c3ae875b0992)) (q (ReplayFast.packedGroup 6 0x468264dc943182d2fa65da8be9176e2ef45e08b8f2e622eca64cd5770e812fa65e08901178901160228c9a971701148044b87808a410a016c02d008a41b25c1c02d008a2fa234cc045005a1a625bfc02d008a37224dcc02d008a26e259cc045005a2ce25bdc02d008a57ea5bbc045005a57225b9c0451a892dbe0228edc96d700b4901413b805a011409d4139808a00b409c4479805a011423c41f9808a07e25b3c02d31092d8e01692f896bf00b4022910c96bb0114a194947808a251a5adc02d008a33ca183c02d060d2d5e01680452cc9256601689588bef011401685f696a700b40228ca8887f00b4022843e906300b40228830811f01140474b4f805a011475b4b4b805a494a5a3c02d21692d0e016804521e52cfe022802d20b92cee0169122929700b44a54945805a2512519c045005a28ca4a4c02d129125060168940966f00b40228c9889ff00b402284fe92d70114016896a8a1b00b4022850c92cb00b4022896480f300b40228078929b01144a64967808a259a02dc04500b5258e022896292c301144b0495f808a257a599c02d008a391a597c045199d2cae0228cc6964f0b0c9464b2398ce30cc61094f317522ba606a8ae884cf2c6c1334b1fa86e19b458f973c95231a5caef8a91224d2c7e6c497cc963b0e1c6b14b1b98023fd45fe4b1789820202589d62d18c21dbc60d4b0f9d765c82586cbfb1b122e5a584ceb91aee1d14b908b9e960f1ddc6864917880246ba2c9d84721162eea2c0c581122e1604a6588fd135208046dc8593289a23ac1a684bc89e7078c0ee801506f20dd40d0959b2fd24fdc3c784f295df0674bc045938b02532c47e85932ca226a410093370b0207741968015031a3e0431b930311da2004475834715de1a1e1bc868706e92bbe4f88a77188230c45ee8bf5174e2afe9718c7a94ef242c9fa49f19dda302a476d33720ae4ce242dc9f10bd518de99b864120d5164e48b8581935223f410081dd03fe005402085810b264ca42ed8e19009a29dc31b98b710b6483cb1c890517fe30145ca949517f61b1447692828c6f23f431b88af06964cdc8e14a77ab6a5b9c32189f19ebe131a42dccfd16da5b6c3434593808223f419d80ad0ca6000c2c997b110b61e94bd796fb149a400cbe09495121e27c242dc8fd0c9a36e4775833b263e22bc1a38a768b2736e4775833b1db2216c31b8593068e1e9453bc8eb1ee25efc40445819352010447e820103fe6324917931f26525ebc0568eeb1b72000c1658a770c6e22bc1a388eb1ee220242c0919a94ef5ec456c97c113e2243c5ff8bb1163a2e524f8d70d17822c7461f49a9a04258924d0d70d185e5a946264991a9ae30524b6cbd31796249448e8bdb06762f7a48acc492d8e319242dc8ad115e18ec3d24257ae220ca43b0884503ce095c12983568a531e7429447679a5a329c7fc94308e8f53ac641873511422a4c69695c728f91cd66418c7318ca2f0c63d8bdd1032084c21b933289cf1e5c39284e68a233ffc35a8d7c8a17100496a43fd83361842146c4172696005a122c28d08260912146c649018a089c9dc84c50bdd062e1e583d302ba062a122d321037f5c4432481be844f5c440dfc0c51fe1043e3c28e7c80673e04a42403186621034363402d805a06fa017c4e90f2e0e7c4d08c911d3a367a016cb4b005e2cbc0168d4b051a2454593402f844e2cdc0198b230f261934c0d896c805b00b458f8227166e00cc2858b22805b261c0198b23051a2c9c1138b37048a2c5c0188b2f005a602c587402d805a00bc0db83830c3a043a018c245135e089c59b8033164600c4016864d301663246cd8e0d167e2c4c758877d166509161138b3700662d745914033851a2c9c1138b37006200b44d480330c3218845978b0f22de0ff4a0c8b1f16260c0428889af1d6209141c081f10e2a2c5a288c28d164e00cc3108b0f169614443629683165514466a5828d10b62c9a019c28d164e2d2c4d484fd044e2cdc01780330a222c3ca0c8b130f121cd459786bb2242415239ac96d13522d2c2888b0f22de2c7c487864b051a2c9c017903712520474c0f90cf1e062caa288cb4b051a2c9c01680330e8e1b1435d8b2b165e5b9c25b83fd0a22284c4db873487fb190c4d4878907fa2c4a3a3c28d164e26a427e802f006618045148d6d1c0a1cd459790550ef62cca39ac9a9044e2cdc018802d271e190c58f928b16260e343c48eb0851b1d1c58f8735161e1d9c589838d044e2cdc14690bf16462ccc3c18031005a18c46e88b3f011a3ac459789c313691d9e1138b37051a562a3a3c631051a371239aced9051b2ccc1138b37006200b4017896d067624ac59f8b1f0e8e2cac1658725223a2c8c3bd873519b65a5458b8b1307020a3239ac96d06762cfc5998227166e1d1c59582cb0e4a4474591877b12562c7c39a8b2f005a00bc5878627036e415450989912106043c5898383267e2c5a3a3c96d0676089c59b874716461c343a38b23044e602c59b474792da24ac58f8b4b06762cfc39a8b2f1666089c59b8031005a1dec3a38b0f19b65a5458b8b1307024b8466a8eb08e8f25b45a58735165e1ad44958b1f06762cfc5998e7b06162c4a241c7932fe2120a39ac92912d90ff6113928b166d089e0df83fd044e2c9c018802f211e35643b1837f2ca629944ec8363073a2c5a1fec1bf1666) (ReplayFast.packedGroup 6 0xb0c404880b0c6e311c0dd94db29fa2f548748bba9017305c816880b002a12a462a92670f223cd23b6c0c52d0a17c41aa94e90d1b40b41ffc2c3002a0812077c1630cae224c04d80ef18be1a34a12876d188e0ffc48480c52d0a305c0b083b107360eb42c98ff91dda34bc86641619126317c45a8c571116495c70883f30f15035e4af8b3f07a609e413d896b01ae2502007c89318be24240b18c570a6a14dc5758c592fee3a8c2e08ab1156a2adc4ee8a6919663c4cb84810f2472003c3d8865b02c11db60b18657112603bc62f868d284a30a445a8c570a6a14dc29c809b17da2bac4cc8f8118061e2c5cf8623121644641f98b7315660f0c5028d771b4e31647d793690f0a1db426d468d912603bc62f88b518ae026ca0a8b9f07fe26643168c032ad217ac48583910d1a1abc30684c9095228f4496856b10b528f644c8c5913c64844a958ab318aa369c64f8f0b182d1a364498c030722317c48586ed02c622d462b85350a6e2fb45758891113244645598ab1156a369c4fb8cb30f160fcc1fa83f716e60f0c02d8a1f18b25fdc51e89e30d1a3c2c33085c3026a2d6c42e49e38ec661649a48c828f17224c5f68c031216446455889f713ba55a457581630f161eca1ffc893173e058c07788b518ae14d429b8c5f01362fb457586571122311c8ea8d83121206ec22d841711d624bc62c97f71d462ac44ee89f714d2441cb84894d167e278c1ff8853879a1e2e1e5865b166506ee48481630a6a14dc4498bed15d6300cab48391036e35445598ab1156e2ae46d389dd1e26255c45086fb0dfe11a4236865b07ea2dcc42983d31392287c13c83050f161712077c09b02c6195c449889911c623a4aef88fd07e6105c60180ef0cba3954a0a9187173e305c315839123aa224c5f688991a2e317cc2c956903753956a12947c81df224c474841701362264077956928f9391e32485f293cb22646bb8da7229e228406489c599064f443c3477398b2311c44c9415173e360c0db8391230e305cc2c8f15001d03be0b189c5112623a420b8c03083e0fcc47188fd2bbe026c5f68aeb113214cc62f91190f662acc558865b1d7227744fb83cb04e22ccc62b87d70fa61c944f2888d0e56203c04080b301de17c4a0f84c5127e470c3b94da5836e0e446d28f0a93cb1cb43eb40efae2202042f680b30c2e03bc01b80e107b1271644988e9082e0fcc47188fd0136226409587b328f906ee1e690c51141058e4498533284e058c0dd88b70d2e37bc33a88e30cf60fcc35788fd0256317c04d84170f672fb46019569079a271488c45bf88563dba0b1d4271126391c61c85330d2e22dc33d812b0cea1abc87e889315d6317cb2888dd02c6200c4008aa9196e24b43fb88ff10e22a344218c03248e05146238c570c2e2fb4ab4911915662ac44e98d771b4e27741e982710f6609e413d85bf17aa11441c28d9926b2081c17792eb003230a4beb858b23fa03642528cee8b7f185c194835506a20dfc1cc88a124ce164c95385191d3d058eb28889318be14cc34b88b70cea1abc448889918b2058c03687fd0b0a02a462b97f71d0e4fec1948ea3127e2ac42218a6925ed058e4498c592ca2237462f8aeb0a661a5c45b867b025619d4357889111323954623893f08b6058c161806f151a210c0ac81450c2e536c5f68bd5086e3fdc5588ab713ba3c4c1e983cd054a0ffc4f289670b7e159c37b41638d5e1a5c45b889908ca058c05480c7248e051454891f506ae185cb88837f07561d1c25484c10f524cf272ad65111ba1a5c45b90fd0cf619d444888990dae1c2c00c9831151a2a44141832b122602a2723c8fd2ca206ea71dc32b065255c2715d1d50c5a30a2706c68f2ad537a60a690869bc7203c86087c1909e1f024bac08b073e4f8c4ba467d83fe206a311cb9f0c4630a2335c8bf26e21a543358409308a12fc04043258ec661842c941ed8656110c20083972f364a7c1ba82e31fb9052e45f8087029607b400a832506565d440d2867d1ba312cc4474447a5d661ac8c8432583da22fc7ca85550e5643f49b8828b2a4e0b148ef41ed829622fc19c81ed064a53ec8d2828b088e1024049432583da0ce445f81a503463f3c6e890fc83db22fc19c808925da06940a5832503da5baa3e0c7c118d9374645f814b07d646942a68e2b1e5201ba183c37906ee081c1834dc9917e053433d4b5f81de02ca1e8cb5f170d05861e883d302c22cfa6cfca6919c2316a6cdcb53167e23e455889dd07a534ae4258c4f1c265bf47c98ab31d723b9c2648ab519662ac453489f71026310427e8c5b28721f7436d8ce121523f4cb058539054234ac6cd862f0c19366e425943911722fd46278e132dfa25447c98ab114d2204c62d8ce103b2310436d85390fba2acc75c8ab519663f4c1ad89f715f635f4599867f2d0935f66188afb174e2cc40168f989a8b26ac27f4d2b8d5e313c57d88b7117231043718bf50bea1364502910712c1345644580ef033a02ca423c8bf108d264e0da81af1326257a686cc031b12311a41bcc37106e2ffa679c8191bb64252442cc3b186e304c8d4861909a61da45cd90271b4628a44078cc9110a4c6c5db405380b6014a677c94909fd336e88a8c2a99330d341a4826e961b2c34608430788463262153c2a7060d33564a0895e999f316419d8c5c998f25ac4af4ca98f36))) (q (q (ReplayFast.packedGroup 6 0x224c6018aeb112205845f641bb9126029c601803d0d42311c62f890902c6195c8ea884b1bf20a7c33f8aeb112222d445c8c5717da14d40b0c78b22320fdc558895f00b627dc5348a730cc22ccc3fa80ef826a10fc3db40a7912600f43508c4718be24240b1865723aa212c6fc829f0d5242b4575831b196a24bc569888b1172315c02e932117da14dc29a8bbb173e360c8c28393072e2f547fb8ab315622adc4e98da713ee3c4c7538f1f220e083c4ac403d82c6195c077803d014e05844008cb7196a031c44585ed296a53f42f8862f0d1905864498c5f082e50545cf8c59120e06ec0b08617113a360c31585ed0bd624c48f3914b182e1614766888b0c6e130402e82c3010211947b29602837717d435791d51c5624c42f587190b0a168428b860c82c3224c62f8c59120e105ca0a8b9f1132058431691e7229617ac44589e318ae1614751805d15662eec6d38e7482c3224c62f8c59120e105c3ed8c4702c22f54a6d979b018e0b0c517806f18ae5fdc8c38ea3182e2ad4659810e82c3224c62f8c59120e50545cf88990716058447a8aaf156631546d3840a82c3224ca0a8b9f0716311c62f8c59120e1f6c44c8423086e2fb445c832b14324634a988f8b151a18bc60b98590b82228454d8a93196634b4087885f101e464c85d82f118aa28bcb9f87c5052210548f292ba814f224c60181bb18b224840b08bd5014e00f4a0a8b9f072203bc3ed8aeb02c6317c2188dbd1d7e2acc5588ab71572274c6d38a691e26255c1b080d1019a071431686a3145e315cbfb85390a6e1edc16981d919dd07164908b9f0722311c6c181b72f3222820ddc89302c22f54053803d282a2e7c601839101de2bac0b18891113232dc3fb944d02b2315c6238d832c4a317c29a81b7037610c41e0942d08d211b4047c2a9011d05860538893007a50545cf80ef18be058465b87f7289a031c62b8c471b0617b42f881bb0c5e22e47048f3682c3224c6018c5f12160ca4a0a8899038a0584447965f049624fc8e1862d0bd63b5c3068e09261e5fca0b0d0ad18b2317c3ed88b510125fdc47882c3156a56fc65981608497224c60181c5215a316462f890b06521f6c44c888f2cbe24fc8e1862d27f61a8c2568a2f00de020462b82c30e5256fc6408272838b224c62c89210b0a59143b940a7912600f4a0a80ef02c6195c05386af0bea475471591c30bd63b5c306930f09521c6c28b902c814f058c32e86af1126300c01e94150bea03bc32b81c5014e233c8ea8e2b2386183c38e81952685029e0b186571126029c68b91d4814f239c47e889317aa058c32e86590b2e1abc01e9415173e0e440778aeb0cae316412587b3225618bc79684c10bda3e3c62a8081016a031c9bd8a2f00de315c25f853918be510c365959915662cac06680a68f67224c62c9415173e0e4444c8c1730b23c2c5498a9d1a5a3c4ca308c472386031c62f8a2f086242ec479424b91263164a0a8b9f072222642c291870bd6305cc2c862d1e16311cbaf8a9c838b224ca0a8b9f18060e4444c83f3148610348568c5917da556c8c38921079a305cc2c940113bd00f60b186571126226472a8893185203bc0b18657113200f445c832b081a239c47e81c5126232d49908c4718fe316462f8b9f04962f541c580d52c5e00ac4d29193153a3154205c8a105e7001c3c3424b881a22e416d94db27de110cbcd8a2f2366460c8c641c5807a03bc0b188990a6651f40e28893180622e420688e711fa0cac3b6889318b230a444c8b9f0c4626145ea824b11e200ac55980c91b4e27149b4424ba32642ec62a87251e6d071645c840d11ce0cac4498c290cae200c4008cb70fee23fc68b886b10de3ff40638c5f18ae31fc37184110eda2e7c6868bd50732499c04e8b5903c6244c2d997cf0992315495389e0807b226401e947c82c32eec3c38eaa817306fca74403d91262fb461480ef0fb62bac64f80b918ae102c3fb8a2f11fa237462c82a515662ad44d88d7719660bcc01e81610b3216542c685fb113a215201ec8931852127c25297110bf6180c1aa83510c2e227c44e8c7f0c4603240f883b1038a452c5dd8d55007a092a179c89301de2fb464f80b918ae102c47e82a5156e3c4c55889f711ba28bc61481630ace4414095817f0352383c62387170d450a965f688f51fee55a4a6d8bd482c305640b1853d143628544fc805b143a2d0c8c48ab1156a2adc4ee8cb31e2605841e982a50799058609581350cb605fc28681a910420bcc7079886817305844498bed185203bc5758163113214e429b85350172290c65b8cb51a2e0564b128c032ad21e2c6238c7f1aa20fd40dd8f0315662ac44af8b9f13a627749fe80d717aa04d45a983852cfa08544b540b982c614d429b85390f5605844498bed185203bc3ed8aeb18b25fdc4838ea315662ac44ee89f714d25c243db8b3304f209ec32d8e8101fe1ecc4af896301ae25044be80b9014d1ece3428169188e1de43d94e8198522bac5cf8623005a00aa64fc89318521f6c5758163018a031c5cf8623145e32dc62b8c592fee14e429b8c9e82c3224c5f68c2901de1f6c5758163111622d446b8c570a7214dc3b68b9f0c4605840638cb718b25fdc64fc9071d4600ac5588a690f6e28f613c880b84f600b20b0c89301de222c46b876d173e22d462b888917da17c40b083550b0a) (ReplayFast.packedGroup 6 0x38d4c2b8c830c5e3cb468281a3249653c42738889111a45342f685ef249a0014354805d127d14fe4618763067602b4b008afd000614fc847830b0c62357466c88fd1c3640bc6d9837f00821c3421586a72d5e217c6678c47151e2eea42fc85f0efa2c8242fcbc10ed6318a29fc76315fa580419d853f10be191c32592e51c36012c1d98041113a227c3bd8c4d181230bc6318d891fc22f6a44fcc1517f6304460c8d891fc22f3244ecb970ef65c3242fc53f015a000c3b18afd2c020cec4588d331b6601041da902f113a217c873970c913b2ed43be8c2e90bf217c62695130c3a142242fc77d21b236245d6453f8ec62bf4b0088c3199e30a429f88b11a6636cc62f83b521ce21366868bd48a7f1d8c57e8c032c02311c4618ccf124a02b400186170c8e192c60b8b9f0b8206dc62f86bb1f8a446222fc76308be2254a42884d17aa115c1d992dd190e34cc6ae8deb182e185c321973d173e10f47c38d0d18bd10f644a8c4711fa31642e08c5f0d76283c75695e71aee06b45248ab320fe35245c4843d0a7e27e459b4457912a2134a4287631776217c1d783b5173e115c62c8e1b0ee2191c62a88ab0e1a19aeb9e891b112a31646018bd5290a317c49e920113a627bc5598b652c3a000c35783e72849115e44a948510be0ed45cf83af18060dfc5dd884d17aa1d8c01c8c551c32084c32385db188e317c8108d0d086236646d58c2913a6177c4f78457226500e644a83b5173e0ebc601928917762f54c648c47112230a43188abb18be00e479684e91a0a3d9435781a320665674a4386e71e9219ac0014039912a0ebc1da8b9f007263246018c47123a22446148c5f06fe18c42188d4f154e06dc60b8627113a227c61c91d51e35227e01c8c03153234dc86e98b117d9227639480810fc92246686804090bf1d8c45886471c32056c70d484da90a1d8c1ce8db31aba191cb9e884d1c3248b470d484d912a1d8c6d98647182e3a640258b9f0c86185c52688fd073a35742cf8c590ede315423f8fe08b3f22546238329073a21a47c38c551806317c26981b7288a36dc6f88fa3084655a462b859f187120265248a471aee27dc2fe897b0cc11fce1af83610416083c06c80db00891ece269896e8f1706dc80286fb0ac61634313896116ad1e166088789185d1a363468c148d9730545dc878918991a363bb8c488a234b8475e8d9888bf003c63c845f0a22319a32ec8ab12660d9a288cc5d0eca1da43b5949b18422f1432398a488bf003c63c8c5d08be191c61087830ef62f14434949a88bf1d8c9458db3116242441da83af293663241b3428f8bea0a3a20ac2232c2d0dbe05f836f0165003e4488893001e317216ac2d52e310a962ca858d0a2509ce4be89628497308461994e7160e26cc88041c58b821e1455a8ab719663c4c42a82ab1dca42043f9868500b629ca0ddc6570d6a14444784163978e35445d741618a6a5c2459980a78cb6035a03dc5990b2a35aa01ec0c302fd003e0b186571126226401e86a104e6412c007816100f62acc346407b912609cc61481630cae00f4350904b18fe35dc2fd84a513a6058462c80a7188e003c60189231bf20a7c35490ad0cfe2bac44c8c5f127e10547708ab1156e315c4fb8f130a6a19848e28e0f21b6305c0d481b5037e01ec4af86c7177625049bf8bd482c3029c0628893007a1a84623800f1806248c1398c7f02c6195c8258c291bf20a7c35490ad0cfe2bac42581bb18be058462b824b17da0a9483a8ab31562158c2c68d7713ee17ec88384a500a5029e449803d0d42311c0078c03124609cc63f81630cae412c61486a9215a19fc5cf81c50722117c5248a47148a2f544fb8d2d0652029c0dd8c5f23fe35445f640a793ca3162007c03d0d42224c1398c7f02c6195c8258c29188e37e414f86a90cfe2bac44c80a718b2247c0078b9f18be1e2c32e880917a9197648f80d52c5e0e2c0158d77114221345249238801f029c01e86a1112609cc63f81630cae412c6148c470d5242b46fc85332bfa031499083ad17da223444581bf269a0d5c60b95b3001d09ce449803d0d42311c6fc829f0d5219fc0b18657113209cc62c86cb0ee6317c3d980c50c7a504ca6d8c1730b22eec5ea83890cb91ece4498c4718b2247c5758899173e360c3c587b310130ca402e8bbb0f0e39d23d9cb9f18b222645ea838b1142616464187871e5a3414826805c8f172a4c54e8d2d1e260b5c0d98b6a8ee71a848ea46cb912609cc01e86a11bf21aa4856867f02c6195c8ea840b9126300c62c889908161a3620a947c8cbb247c77286251e2910564498c4718b2247c44c8ea3127e3b8462b440b9126311c48f8ab1156e27dc78986611dca07140958c17018a48740df84c106aa08047994273912600f43508c470d5242b46fc867f02c6195c299884b18be475448480a7180606ec0b08c5704962fb488c8ab3156e274c6d38f13038a18cc13994130652089c5dd96e5182d09ce0628bed298209cc71094e906aa5e5415a8cdf18a907160e28c4684e71154228959b1eb203cc65c860f0c2a223c3178e688497224c62389090656092c9578fb682c3224c6018c4712120a7c0b185370a6a0584195824b2c3a0b5c8ff86ef0d8e27dcbd28b9f1b06291c0d9424b9126311c5588ab713ee3c4c330812b308a03140e2cb9f1b063b220b0c1630a6a)) (q (ReplayFast.packedGroup 6 0x1e1c00383172bbe09bc2f4986900951e1e5d3832917ba0cac5fa8bc300863c1c9818c310b1b514c8748c7a8a2f0e040078c1f1862313ca2993091d36163455989d31aee145a398c00f17ba31ec2998c0b29fe48044e98ab3299636f48c486af0cea31022e8cdf911be33aa29fd3a111fa2f7463d88e90136105c7fc8c0b29fe2acc1c089d31aee1b3428bd1310fe5117ec378df885473784c58415f81962e9a093c8091d9103beaab9420811f478c37f400588be003c29f8c7b08be14fc00780051862316c57d87630a66023c605812717861e1c3b5878318e6319460f80430276057c33f86970d5637e43508c41053e313cb12945301de0a8c5fa911915622adc55c89f71e26255c88385172bc22e9a28bc95b0f150a8e0078c41215a14cc45c82a302564dec33089f715623a6c6ce8bdd08463cdc5788864854712fcc22808104831c9cc3440ef800a003c22f853f02be1a84a29808f2c4a313c6fc829f024e1e1c63986ab196e1a5c620867f0a66316c5e18783183e04ec85687630ed631940218c0b18621cc457d85e91a020d44aaf809d0402045c6368535048203bc5fa918d308a108c09592871b3903be88c8ab113ee29a48838661166603bc4af4241a8a6313c33f8889117223445fa88870b6a145c83a91972585057e22f8533001e14fc093878718e6316c5e18783183e04ec856876b18ca023c605800518622bec3b1815f048237bc1e188e901363104627962528a622d45fa8d512d0a187c6368ab1156a2ae45d38d1313ee0ac44ab910712b62ce2120c043100632dc0638355040a2d64394906b0a321d720afc53f18b62f0c3c18c1f0f0e31cc0af8d65196d057e6f783c3013631046278bf52d0a17c430f8ba7016a0e34120413b8d522004262965c824f003c22f853f011e302c0028c5b0a66049c1f9840d215a107c20e8bf50ac21aa44bd813b02be616426286410ba2466c46e858882bf003c5d3845f0d5230c43b1853310020a8c68b86370baa31044448c1f260616243628769098626146328bdd0452419209dc00f174e302c2158c3115f6313cb129453166206dc6ce8d1315662ac455b8d7713ba3c4c2fd83cd0df6129432d815f027525ee0628c0b08561aa46188f810c3e17c4627962528a6130c6ce971115662ac45b08d7713ba07fc2fe86a792f60f32093c00f08be14fc0478c0b000a30c462d8763024e1a9c06283b1017253a492b8357183e2234b888d1704061da46fc8c651fd223fc25487588d4f003c618845f0ec62e9c1798c1f26061da463280bb17ba36244c28c4f0d8a0a8c62042f3801e14cc1798641189e36245ee8329073255741a88df9018e179c65b965d00dd0bce17983c3189e36245ee8329073255746fc906a85e7200c65b8df91ba9049e29f8c0b0ec631ccc2c8c83299602ecb7e8bdd29fe02e45d38d892402313c4e986a10c822acc4749211231231b462087fd152102e606280b8811f117c29f800f000a30c43b18533082e023c1798c410d4e2b4c45a8127229631cc64188fd0f0e02ec39280fd000e2f745d38b310f9e035490642f3882e14fc6f78aa918e60bcc64146a78a7e023c20b8c3118b61d8c32b86c50d4e2f0c3c3876b18e63194021932112b21a8420c863692b32e9c65a88b917ea24bc20b8c31166243a45ee94db072e031c490ccb711d637e418d91848d4f14fc047841718621d8c07e8ba70d4e23f4497893119061f0459880bb1f3203545ee46a7875603f420b853f09ea320c65a8cf71c160034445819727cd13d620b8007292623ac44586a900b9023e20b8c5b30b2307c65a892f0f061da44458bc318ca017400386a911d50016007845f0a7e316c3b1800518e651f427a8c1f0f061da45e18c65011e594477093a3188231b444585370a6a1a9c20b8007063a0174b7088ea8d4f4e8c4448e0323ee00640c088b917ea5944620941300962e9ca3e8afb18161a9c5ee891b189e1a84316935310b5246e1c1842b036e24446a88ab31572274c4ab846d08d23e940b4cb73166d023e22f94130096003c5d38c1f15f6230c3b1853311fa24b44978c4f113e3f8c60581b70d4e2f74a7f83831b7a2acc55b8ab913a63c4c4ab80d106be1bec04c856d08da11a41668169166e2dcc04746a7a7ae4f4405d80f307325e8c72644f588be14fc007800518e651f462d87310ec618bc3538bc30ed6319479684e91a0a068c41d924b24f622246938049274632d427a83be8d4f117c0078c730ec61a9c632891b0c5e1a842eb944d125a3234835491b801e504c5d3862f18e614cc627889f02ba3b8463688231236461c83590ad100623aa48dd3a311722fd44458ee118da59446208c4f15f619fc3548df911aa2d3c02e8c8d148a302cb1285b52009227e62786af0d6a385c7498c4082bb003c639862f113e031c65b9413174e24bc60581b711fa2bec0ae912b230e026caef84c1215a01bc5fa888b116a22dc040829f0632080c16392ad2aba31b462081d304e20dfc4fa88230a7214dc29a83f71b3505760079413174e31cc4978c0b036e23f457d867f0d2e37e446f8c41053e080cadf8bdd29fe0e0c6a78dbd0a2227dc55b8ab90436198478989570f160574234489f8bda17bc6fc88df0982080c87246a78c5e3cb42748d050346492ca788889111a17b42f793a31bf2237c1018d00800b14fc3b1884b0f0e) (ReplayFast.packedGroup 6 0x2552547c425169a1ac45148a2d176e30f45718cb312ae299c5bb49a580060cecad58f0f12fa2694521c5c1297e39f2519cab3156a274c6598e7d11ed285644687290e4e349c0408a150d5237e42639367114e17ba50ac5ed0be2229c81688e28eaf022407d81e7111a1ca43938725010202cc0a986ab14e9079e045888f03ce5f3a3a9c0ad0d2e0b2c33a8a1b0e4a1b9480b41fd86d602b419d853306164b7420a81fd0ea61a5c0b386750e4a405a3a9c36b07660cec96e804b15fa07f404593cd0b1602b44f18c87219e010447e8d330c2e0c2c0019601000a003c81c8a151ff256ac1ec880f107a1d4c5598ab1156e223c52b89d313ba27dc5348f132e2223dc731977d093e279488387dd19c23c0c8e3816083fb0dac643804111fa4b740258d330c2e0ecc1858afd015a278cb00833b000a14cc50d9039142a3fe41ec81fd15661d4c3ab8a57111e5c4494d84b70986179c2f190ad2bbe0d5c3ed94b694371a5c9de4a15a19e010430b8003001e40e47fc95ab07b22acc5588ab713a635dc4ee89f714d23c4c47b8e63220e279478185fb19e213242ca84a50eb21c94427977d02c233824f2cb9917fa3a5c60849e386d60cec74c8d25015a2d0496e93d727a2012cacd82ed15c127864868f6a938b24944d08074934f58546268c1530a22e746008bb9007e36fa4d2c075134230224becbd517962f6c5c88bad21be39ec5e647f3b0520d7c5638b9517362e3c103820f15860c043ad83f5101e2d8c52d47559872399c5ea46f9996628a21b5c00f290a1be444687290e4e1c94040836b18621d54a6d89b310111d561b5800f0df21c9463687290e4e0204446948518b6302c08d81db0eaa15c65e181270d524d843f9809b17e9049e5d38c31010242b41aa820524ce4d9c2b88def11fa19fc3508c41189e514c59881268fe71aa42f885ed098a195468b8c7318f610ac8f047558a66521437c81db001e0dac61887290e4e020489a80bb27ae4f4410190ad0846032480c8df926c24cbc2f693a11882185c353c8fd1e0631ea0edc7270e5222341cd80e3276e349a08dc00f181630c43928c6d0e521c9c040888d17ba1a9c7c0945302362fd4206927d245253a41bf8bc3040a0274933886507de4234474842302561d5208dc00f1f02514c5ee8c310e4a31b4394872701022234212811b0256076caf9835529d20dfc5e1926711d237bc3aac67f188214e429b8661134e1fca0edc00f17ba10947c08c4f18620fcc1e689dd156225f208dc425001e3e04a298c310e4a31b43948727010222342998afb0166032408d83f3215a1aa4997861f188217f45128d7713ba36d4519411b8192003c3928c6d0e521c9c040888d18b62becaf9835529d20dfc08d8bc3040a39ac2f6912703b60a7c4e8867f188227dc29c853516a61982353c00f18161c943948727010222343aa80b301f60684b7586a717e91d560078c0b0e521c9c04086a717ea10340a092292be60efc1018df900de4d8447446a7801e2e9c5ee8c311cda275c4d289b328a62cc4756436b8df21ca439380810e4a22342999485001e12f4627880918160dac2f885ed0c6618bc5d384c71c1206dc03593a111d2026c47e83f317ea1d545ee8425070611a44f789ed13a627743538e6a8eab1c9c394888d01e202cc3aa8153201a562449f436b8e521c9c04084bd111a1aa434b86ab1bf242b49b395f306aa0ad410189c5077e03c4059875502a64634489836b09e2512449f47558e521c9c078888d033a067c1be87550c2927163938729243a272c8658e529013003c6278c6d0a66316c57d8417196a47d4a6d8e1118e60eac102809d24ce01b42b893671bde19fc47e847d188231ec8c681bb0f82227c5fa8ab113ee29a43c3cb3319c11be6a42800f111e5c444048787068a1be46188f07097a080c6fc95df000e271237cd485111e20243c3832d13c21be4aef800724cd1be6a4289e1196a223c1948809136617d43c38345067a5c4400785330d5637e47be82b50586010c99e87d7099212a463d87c10df127862fa800f290a223c19488091366514c3c3834517ba5c4424f832b17ea14cc6058425138a1a5c6fc8c41056a0b0c10187d71786010c99e8c6d0702321426485370bf63ad43f949c5a15a17c4b2f84a90eb223fc49f49b3801e2712404c3292e22003c29986a9098617c42f5929b30d203142778ba70caa26cc6184787911e0ca4b889485001e1e1c3ad875d101e132425484e309de30c44e286f9801e30c460f832917ba0cac5fa8c5b15f6001462794531fd232142fd867f0d2e37e45128a291aee310414f89f71c0a29248838661026a20246058cb518e6170476093070a261be447e8b8709ea00fc5e14809a65631ea3c3d485215a003c447832917ba0cac5fa97110a660014103880906ae0dfc3c38c31108a13bc78384bd101e4a6c1d583b1189e13046058c1f2a9e3d442f189d52bbe597c47f8cb30fb623f473e8c728f0f223c1949485001e1e1c4e2c6a11a2e57643bc87318e622e9a3c3c207138a302c1d683ab0f0d2716627837f06522f741958bf51ea2274c559897da39231ea404c00f111e0ca45ee832b17ea5c442999485016a03145d3897d186227146278809139e302a4e2c3290d4226ce68b87790e6125f6277929b0982179caa74809818e01bc447833f018a5c44a42800f0a66)))) (q (q (q (ReplayFast.packedGroup 6 0x1966007803b072e302c2118bc3011e316c038809d05ca19642069229018e31ec3358df92d02005c63991e118d919ae14380810e4e3cda32cc3291972223c394829c853301b435480170531023ea42803b80e214cc3c987950f1a00ec047865916824c4a32ccd270cb22d04447971109de4a6c26181848cb322bc47e8d272e7a2d0432c938f0082079cb81961517522f7c6068c21111e2a5c4b780d50c425c442648f03130a4a6c62186af0986383232ccb41293622bc47e8d270cb2079c54b8da1181919665a08d2703e60cac2298401129e0d4404e8f2f122e46ca0f9c0412e7a000c0f9889517523084a398621270107ce5cf8bbb17aa305ca2289ac811f01c43c98795009a00ec457892909be15cc6938659168214cc3a980ad219e1e341b5961511fa010481c8ff91566274c1b098c1001e33c4001967d040e23dc55b8f13156227dc04785690fb6230c447971103e61d3494d84c3215a577c33f8df90bd2198414f83570262258cad9899b0fba5ae20f9c7db0ec21f3c254833f0b8e17ac15b867f23d9023e0209039009a137c2b980ad000614ccb0a808f1ff22acc55a89d3196623dc0f9880f15ea1f3c6fc8ad483e70dac00281f310aa2e742e08b968cb32d0444794172a9d00ee038878d0f2a1e4c1bf88a5075e0e741da803b015a594477093a10fb60f9caa78a15087b505c44743e7800624ec810808e865b2e745ca89252e19023e1b5884f000a07cc5cf8b9d158e2e54b7a970d17362e3c5cb8b99174618642e08e7d0d6247a418085350a6e299c542808f0d0a255c0d78b67166d07ce0f98c4d185e540c6048c1d0c325cba0f9c1f31822304c60b8bb317f63054b1786f91ef507ce00281f3065a309c6128bfd176a39ec32c895486d725f45e9432d8c4203541968c0117fe39f437c914e865b39b44ea8cb31cfa3aac5dc41f397aa2244614403b876a0e741d78071114a0dfc3c687950f260014299949b265207cc44a8b9f17762f546018c17007e0c84b9e80d50c4222440209201130a275c357942500760f9c3488e0c8643225460b8c0317762e7c046832083e701c43c683af2652526c1da87950f26001462e8ba9181a2f1461081f3011a10f20f9c071075e1e3499483b5175201c43c98c212e7a18841ce8bdf01aa1e545e283af181a31743c6949b000a14cc21e80412e065fd44c28f030e4a3c84039827f306101c6002836b03e601c445588b11b664a2c47e837f075e0ed40f5832d175219ac021888f0e4a5fd2335cbc5181a2f7c62e949b184210f404697032fea5cf44b787250dca1324961443d98a25e844e18a83136a3ce439992c4865b526c47e8895173e2eec60181e70e1a023460b8321988e270c2e08a8313e63ce44649870851f5cf45d48bdf181a0104039899e83d70ed41d7928b1b6600e432e41e7912a2e7c3358bba80e30dac0f981e7115a23f40ad86470c96012c318973d0c86185c29980710bc6179c49e81eb06422ea45ef828f28e63ab49de86751aee5ff455987250ead0a3e020973d20720a3c6938a9727010c8644a8c17173e10f45ea428f97522f7c62180d51e0655c471d84012f3907aec1b847f2a21079e32586310c860ebc1ce83b303ce00e459a41e7873a0ebc318973d0c96190c323949b2876025c00489a5112a21345cf40978c625cf432586430c8e0a3c44a8b9f11222f52038c36b02b622b432181f3127a01c42008f4a80e30dac32186310a6601c432384150c96012c456815b03e624f48b58007012e40e423f8041293623f4b9e8617000a000c0f387270e4a020442794c31ffe17c45598ab1156a19fc52b8d7713ee29a465991c70bfa19bcb1698c10f0e31720f3c041111e5c4494d84c90bf635dc5598fff1e4a165a04bc15b02ce491c39287d71e4229548d1917903d60c82038c1f306d6056ca4d88ad11fa18c4b9e864b0c86191c30b800f0a662d0469381e7111e2a5c196800325861324020893d138a3a1c9de84130bca0d5c9a6809d1bc601c45598d77012e17ec44a9472938b5cf481c85fb270235dc44a8d311492311c7608c16934b24f45268b34932320f43ec4757909e165e02094b911e114266868b9e83fb23a41638df883e70daca8d836b015a000c57e89e32c020cec002853303fa01240f986470e1a1284021875311fa223ca278041219e40e43ab87270e4a5884bcb808115662adc26485ef0bda295c4e98d771e2612dc33f88df11ee0d540f898bb067e0adc3aa861d2bea1ce219fcc2917fa2ed48f08c2c83e707f41b58a15111e3c1c1b581fd142a223cb8889e3065a4b0c25480ad00062bf4b00833b000a14cc3a981f30bd617c430b80c7067e0d0c45688e9002e23f43ed884f008240e47bb95ab12fa28cc58641f386d607f450a888f03e60cfc2f288b083e71aa4856867f0a660dacb00875303fa2854447971113c60cb496184a9099202b40018afd0676001400785ef0c2e165c47e88a711b6010481c835703e656ac28483d9134a56cc3ee8d5a8b2f19fcb0a80ad00060cec002800f1dc24e8442787db0b2e26444b68a8f2b560f64c0789c5172a2b5c6048bff17622d3c2e0803f1416144a4e2c33b13892a3e58d842515322494a8145978676213c6fc829f0cfe58540018005001e26942cb904b1636437c2128a8f182a2a66613896f17392a3ea818a8f17322ed460889558602) (ReplayFast.packedGroup 6 0x203c57a41278d42345c3bc8c731816563c63d40a9800a003cb4292ab183e185c3198c3128a6347204bc06d1e79023e2888c7a80e352140078c7b007614cc46186970cea1abcb2888fd00e20cac04d91ad145e32dc63695370152584c5588a6925ee110cb3486d7127d01c6007965111fa14cc34b86750d5e19ec0958c7b17ea01c447483f3082e302c2df911880e31a5c29995950be212dc00796510cea19643858c4f17ea23f462d86af0cf604ac63d803b18ca2bec00287db11ba01c43fb801718e624fc0ac881929b623c45ee873515662ac455a843713c208ec52b8eb913ba32cc1e685630e72086442b82a903f101c6007965111ba1f6c34b85332b2a17c425b86750cb21c2c5fa88fd18b61abc4618c7b007631940028c6d12a2208c7c9820715662ac452b8a690e721edc0f8827106aa5c4419484c117ba02a421b8cb511fe21c4af4845105de4baa01dc0710076023c09387931152228c3ca86430c622d0404b8757065607cc9d0813d893a355c15f8df8812f049c0388795011e00ec5a088a91a4e190c3c688a30f2604f419580ad08a650ec04b949a827b18c432181f32c2a594477093a10fb60f9a093c03b00e214cc093862d0c5e10f409e9711253652142f184c3215a577cb2f96810f52001c49f413d824e5b8c007803b0c5e307c3168c4f00e2023c5d38afb0c2e001444794850e4e1c943a58d971012302c0db851709e6262c4d8853f01e2117c9e8837d06f22adc55c8bc308460dfc7898957007e044409e912f0ada0ab405bc273016d14fe6278ba7181606dc5ee958507061e4463995250b821bfc528895726f20fcc2068469084a2fd228bc00f0a66227c63d44f3956629246278ba7181606dc4478d972dc6307c22f95850f2231cca928a1088bf223c3a587272dc603c49e8837d084631ec09e88f4844f07fc89a4127a90a003c618808f007614cc09385e71b2e223cb88832930d2089a093c00f290a316c04781270652536c65c888f181631b439487270ae2049c1949485001e30c4047803b0c2e01c4299879707324f5c9e8865506a2108c06490190d4242b433d85f10b0a310435393a0824f52140078c31011e00ec03881270f2e089e4d98654824f5214047803b00e2049c11386551a2e1ea2113c00f1862023c5d38bdd290a00ec30b80710f1e14943208c730be24814627867f1bf2163446f8c412af60cac432835108fa302a093c00f1862023ca42803b0c2e01c49d1965127421ea429285f108be0cac2c6408f8076192ca42803b0c8a003c325863328a6192430b8071011e049c113844f882e001c474422780e2003c01d86170c9618cc324864528a6023c093879118f624fcb2f88e707e610344bd8bf4824f307c6188bc30f524e8c65a968110d614fc20e840d07360ca438a84f30409023e062800f0cfe1aa46fc90ad0cd62f0c3d48cb518f65894605808f17ba046e19486c6811f10c428b403b80e2003c01d808f024e03148938c41089e2f7478c92ab0bde313c3548df9215a459408d888d044e19ac5e187a9274632d44318c7b18161d841c082070a2119ae1d894108237023c09392ab0d5242b4038803b089e4c844478b750235113e0ed8ece824f00ec038800f024e30c421e8611089e0ca49f5888e889f01c401d800f024e30c421e808f089e553a21ec7490879113e04780710076003c0938c31089e1a847b28f2d1a0a1e5c0d193411c7e2c6444783bf0e4a2022227c44f0bda17ac474858522ca5b8c58b9686889f42b435491870bda553c1a19218824f00ec04785f5024e2cc44d9800f007601c42fa812726061e5c5e1808f16621a843bc8c0b1a2e31cc002853306521e1c348840d0136310471887db11fa31ec800880f0f821c946718a54824f113c2fa808f007601c40078127065610343988691188219acb4088e711fa31ec7cc8f030f82108c3928f9114a919ae206832b0bea19fc3548df90d42313ca29914f144a27dc330812b07de19acc224731811e049c206832b0bea003c01d8ba717ba1cc433f86a90d2e37e43508c41189e514cb178a2513ee198409584bf160a6112398c00f00762f740478127081a0cac2fa8ba700e2026cb408c730e621de40038c7b189e514c5e18ead070e28b46bb89d9156632fc5c4842318da463465195310ffa027442194b48e63003c39841278bea003c01d8ba70a66023c5fa86591882049c5ee858d11222afc60548919122355a2c6c00f17ba2fd42fa8ba70d42514cb978c0b0b1a2f0c27a889191fa36322c6c5f5001e1a842c64127801e00ec299808f0cb231045fa844f0bea01c419497a70f0e1aa46fc86a1215a313c8a78d7715665acc0938375072e302c6a88c7a8f0f1e1c9eb93d1034251ea3c3c32900e25e9c093837d111e53c42f645d1810217b2093c00f0076023c2998659065201c4bd381270ba20db43abcd27111d174619485d0824f0ca480c93d106fa0de40938753872e302a32cc6973061113e2fa800f00762e9c0478071019203545ee83292f4e4f441be8379072e302c32c844f0ba206740939481224d174644787290e4e617a093c19d15de054c0ab806b024d113e211800f00762f0c1948533011e316c038840d2cd23cbc2278c7b0d22174463991e118da1be639289908ba346cc9d196810d521aac2e88151024d1a4634b971f1e6e32e439487271bd1)) (q (ReplayFast.packedGroup 6 0x117e001804108be30f46038ba3177e0c04268d77b1895117e10380030082117ca5890cf2c2a5ccc3ee91e1238e5ba4a688b2f1759117e1ce96df07cf2db482981a110690d6e96e864706764eb4193c1bf2b790bfe32384de85e701c4179892b027b0244495903f02790bce03882cb2072010419d884f00760014a9c961315663ae4a45940d042e0864056800305aa1f74c2e42d5800a40e4b098ab31d72522c10b8ab5196642a45588a6913ee27746bb8a57156e3bc4b1691c710ae39f442a85390a6e441cc4587b712be2d6c5998c1104f6250409a86f302c2438c4b44219ae1a30743139462804b00945c54217ab76309a0aec32717b502e629a8539000a04d45a981311672209c10b40a9859a251a03dd77f1ea501c60078071188200ec6328533290a01ec0548c731a2e4e8c65a8c7b189e302c35a8219027642b405c8ba705e605746184219801e01c46209485015231cc63d8d17189e1ad465a8c0b274623f403d82d507e6103446f88dd17ea0864215911928262ac455b8ba71fc6277478981b7079a196c37d42d5a90a003c0548c73274623f465a8d1700f600ec63282d5018a504ca7495e9065253fa16ac005001e01c46209485015231cc63d8d17189e1ad49d188fd0076319460f84d1196a302c03d8ba71fc60bfc1ad8bdd05aa537a1adc3992d660d446fc80c7196e23a216aceb913a6003c60581b718f61ad457d800517ba53fc970838305aa2adc55c80d11e26255c59b856d036611a423682a912c10bfe60581b718821ad457d832b06522fd47fc8bdd15662adc1c189d31e2603442b6891a855b03146fc88df0cd509ae1fb813121ea11a2093c5c12d6d02a6093884b00f652140078071188200ec632800518f6206415686a10152302c17f84fd2cc21e8461884bd0c5a504c2f586a3174e012c1ad88e906920d3464c826b05ba49721adc585215a01bc10196b3057e2f741348383040e566217fc00f290a0ab40548c0b0d421bb401d8c6518f62064093807b18b601c46208afb000a14cc60f86412d0a2e9c17f87db06b642b42f584c107ce30c425e88ed01020a7c10196b30ffe0ae40e98bdd29fe31b416488f32a5614e429b853517ea2ac426c8b5313ba28145b98f7887cf20643628cd115662ad455b8eb901a62a821adc6a10c822b7217fc6a12bbe131491b40d3894a1654659881910ae0d6c42a82ff0ac6170c50e8a1f140625ac4b084d9025e06ac21a80d312e10ab6007803b18ca31ec40c8127109601ec11d8c5b290a01c46208afb000a313c35a88f115662ac455a8a571d7227dc5348cb31bce2a848548595055a302c49f8ee1274231b43ed960b19c2622c73e835b04e207644dc84a30e7207c40fc82c9220e2fd2156c00f189e31ec03d8c5b290a00ec6328417055a02e4a098c1f2c3230c2156d485082e003c01d8c6518f6316c40c812700e2310462786b511e22acc75c8aa1094a16542648de7156a32cc5588a6900f600142998ba707ce23a43ed8e7d06b6307c15687fd230e31b47638d7c855b2074156805c87cf003c299867f0d5233cc40e805d183e0ab6260929a824f212ca42800f18f6532c48680a9189d023e40c900080f7003c5e1948500f6105c054808f0cfe37e414f8c7b001e313ca428cb518e6316c0388c410076319457d80050a66206444f890d11e22acc5588ab51d7227dc6598ec3154244ec33090a917ba12940958b5327de2fd2047c00f290a01ec65a8c73082e023c5e188e918f6049c5ee846503c6499a054c6a10ef101ee047800f1786316ca428071188200ec6328005181602a463d82ad11ce23a447e87db00f631cc49f88192f8e400453e8a7918623ae4696862d15425ffc478407ba90a0ab4474888d00f632dc06385f10bda18bc70442ad801e31ec605888d290a01c4620803b18ca2bec29983f3081a2fd421582ad189e227c6a88ab31562274c4ee89f72af20f341e5812b0cb62ccc6368ee122161cac49f8081229201ea156cc0b18f610345fa842b07e6345c7c08c7329962e9c40c83012e8e0e3494b40a9801e52143508c4f1bf20a7c35490ad0cfe302c047888d178601c4620803b18ca2bec002853318f6589444f80a9055a2e9c02481b7071a401437d85b50ac6185c5988fe304e62f741f38c6d0a72208c7a9895115662ac41068eb913ee1cfc33084c902562d4c924984517e90f9e446910b0e56020407895970166183c272819f0dcd0ab636391bf17ba0dfc139c2130a21023e767808e8153291c52289f71a5a47fc88c8bf480f7003c6058c7b00e2310461886c518b6521401d8c65000a345c9d1861f2c4a01ec6c280a9041a086446e87f70eda31b429c88231af90866a428d17001e31ec01d8c650a66577c04d813b17ea10acaf440a9801e01c462086c5290a00ec63280050a6634744a88c1f18da04ec3fb95de811f003c5e1948500e2310401d8c6517ba084c0478df9043231cc68b8cb518f6313c0548c0b2c2a144210cd485011e37e40078bc317ba31ec093c00f007631941098c5b1032379c5328cc913b22ad409397371815049ea42800f0a661de46ab889f1d29023e0078bdd1786316ca428071188200ec6328127189e023c6058cb518e608646648ab51e3a31ea047c00f00763194a428c5b17ba049c627821300e231041c0808e8433003c01d8c65042600142998ec3195a) (ReplayFast.packedGroup 6 0x35c20b8c2a300a601c401d823702e2063c44a8c0306c706e469f96d1173e326cb9e418f9752303463381b91842250c69f8c3282e308dc151823b00a601c401d8005031e11c429f8ba9181a319c1c3821302e230cc06a836313aa33245528ec282e30d640208aa51b5605c4ab8453f846e2254601889508e2063c11d82a300a601c401d853f00825b441098b9f23260e1c6d5843702e2000a29fc05300765b4411d805300e200ec002853f126e2254a1b973d232658a4bae453f8a7e191c6e2453f8f4a3482238c05300e211c40388053265223f4151803b000a2ea463382131b8a185c318864729ce4bbc619418f8546014c038803b000a213c0c788fd265211c45d48c67070e084c7618a6513b20d8c06a8dc7186511c6a4d89010081063e029949b000a01c442784711d863ae453e8cc9156a29944ec8a5d154e370c10982370546014ca6191c710ae0bc417e853f112a2e7c6018387271e0ebc65e8363188e108c064818f01aa2d1c344973d02b223346748d5d203e0fcca6e453f975230341c3938f06c6032406a8c3319d21abc2cb447180a600ecb684237846e0a8c1ac8df500a601c401d80052da2084c02085df194a366211bc47105460d646fa823b00a601c401d80050a665b44109853f13a227544ee8cc91d861d0c40784c9046e1fec3fc8d61018e1504001845b06b201042188563111a5c443ec929b04e213041e5818507f258e22b1c5411fce158c93f9273267217b432381f28ac749041aa81e3013a1f622a0c32b19c64a3c920423788b60d643e787d3111a1cac3968271013a02041aa8b1907e6010421883cb00060a4411b841107aa5ee445388a91f5914fe1098d99008111c615183591bea014c038803b29365b44109959900810a8e01d807100a6001411ec64b076a03146f5823d0bda17bc2c182a3276614fc7be42a3818a08f432597410bda17bc2c18e53111e0cac00183290cfe0ed46f5879b1aea23f4b418541266e0234020804f0cd62b94b9295590cda32ec23882a28a83025c356934f0a7f05dc7f5423d876a192c6ba823d293624cc7988f97009a15ca11ec3b51bd6031442587a5037e57b41a941cf876a37ac262852727f1014e038803b047a014c02cc64b1aea0d6c7758859055a4aaa029c071047a4e6419d803b000a073c0298c4d1812318c0568ee1000623f4020842b00b215045e0853f13aa33243a1821329c22f6a2a0c33b06164b746178db7183914fea7096be80b301c411e833b00a63b84020803b18c601649cc8c09015a000c21588fd039e5c34264873d0a2e2f041c6823f22322acc4e994e1302108fe357919128d90166038823d0676014c770804111fa02b4001803b18c64e64604970d15ee073c62687ab000a003c22e8ab315622adc55c8eb913ee3c4c3a0873f040e16542528517178208fc10887c319fa01d4064895d036e00a402c451786760c2c96e95fe80b32cdc4fc85410a7a441c02c85670f15014e03881cf047a00ec0298423273202b4770800311fa010475795cd2ad210ac40c8b6d040e379c6648ab511e22c6c18594e080a701c40e7823d273200ec0028533015a3b8447e80410a2e20644798ab313a63ae43a0820700a614fc18594e12b6114fe6138217056e4b741ce805587ce33f2029c071047a3b84020853300764e6447e8517103200144798ab31d721cfc2648741040e2ae44ab8ab71e2635dc4e9853f00aa014c5ff8bfd172a1874b17802b2aea2f2a02ac0ad039e1a5c32c8a1b0cea185c323959b0d5e27945b6937c80a700ec038823d1dc2010447e85332732145c40c88f31566274c55c8957000a3ae439f84c90a7e12942ca8ab519662ac44fb80ad0006073c3d590390ac62e6c5cf8ac700aa441c85483f500a5158e03881cf047a3b8401d804111fa14cc9cc8517103223cc55989d31572255c0028eb90e7e132429f90390e82081c55b8f131aee02b400187ab0ac64b742df8db70c3a15c46098d47005516fe608858d8c4e27922b8c61d26f9158e40c88f31572255c9cb81b7000a2acc75c873f094a165455b8f13156a32cc5dd8acb176e2ed485480550c3a29641fa8b8b005514fe770804111fa02b4001939906760c2c318861129c20324b0a80772b96529cb744517815a000c0e7833b180a312416994ad1aa218c432c8c3a85a72e84624833b156e2ae47898957272e2ef418592dd185651bc30e8ac080ab00145598ab11d7227743a0873f07960f342ca84a505a6076409b8135166e27e44a280550a7913ceb96963489b329fc73e42f38fba300a157c9f7220d08fe6318bdb17823294b5e423d80e20bcc01d823d061608fc1ad8858847f01c419d82f3047a18c426f9539015a000c18580410596213c01d8005001e516c22f8c4d2e1a31ac60480752c4625745e081b72ef60e344a8845d073a0ca4af7823f15660c1c05a898b055d117ea9c80030082213c22f8cc9156a23c4479974730121ad4600445f808254e4a2d80030c62213c39f87410992081c30686110d5e068c064956d0dce2accacd89d316da5aec867961529625ccc8f096e885e7190c4948d75127508f6038804105960cec427803b000a003c81c82f305fe54e4b098ab314ae274c75c80ad25ba000c1ad945b0e7e1d042ca84a508be3134b868c2f181201d4b5f8bc1036e5dec30e839d06520e3411e823f1ce5))) (q (q (ReplayFast.packedGroup 6 0xa8e31893e484fb001413e8ad7172a2fec6038bff180200fc31386b50a6a17047518ab3156228344fb8a691f66441cb84805b140109f6002800f2e8e0c0455a8cb31d5621744ce897904fa41dc625427d8ad25d1c5588a6913ba10ac18097090f620f2c1fb805b23a62b9cbbd8ae280a718c401d888b000a003c029833b116a22dc45c830b1a360234427800300820134a9c936b073a35fc46888d325020d3c25b81f1024e2bdcb868075178230246358c4d183a5dec01f8627036e0e3417a8e730d31049e001812718362ecc60b8bfb2bb64782093c127173a30047148bb8824f05c45c793c3177e2edc5d886271d46376409341718b825a7c5ca8c03180e189c85587dd2b9e2da2029c6311b66014ca4d808d02e2308413e96d10f4a18c46bf88fd0076222c4448533008224f402e8d93084611dc7b395eb27621324a11808084fb18c403880eb17523144313949b1afe23f4002933f1ae2010413e94c3109e31bc73e8a7d14f228346969803280509f63188005007601c40758ba91afe23f4a4d933f1ae2314431397a10bea1eac45e88bb0006310c5a8827d15662adc5068f132156425425b93fe84fb01046b8873b0c4e526c1ce80050b2e454c8f788f50b322cdc286842313f228245b684dd045e38143ba8a4b093e420429e417180a60234a4d803b0c6201c40758d7f11fa36cc0028895173e305c62386270b8205c499f8d71007e010413e88bd1176000c61c91d51a9229245238a4b148a28344fb8cb31a5a0a94855910720be1fc48f785652f4909f62e08dfd18ae213c73e8a7d14f2283469698030a2505c6a4d88fd2da2042644a8c47182e00ec00280410a7e22ec2844053807618c403880c91afe23f46d980050f1a477469f848b2da235c4026804126d6014c44a8b9f182e311c601803f0c4e0e34841898d130e262c6648d2d13de09f48768c57117a000a038c60f19fa35bc30881a525e1014e3188ba91842314460696c1007e189c1c68f55007600144c68987199234b413e8c6f117a22ec0018d51188500ee002803b00e2014c151817108e25b44b9d839d065204245d48c210d22314431386a70e62356469f848b111e23f46068d7129c257bca328041007e0e3463780b501921964086473198422ea46288627073a5b44b9e804128e634741038b6d19fa414c19984230eea36dc47e8f4e8d4f014c238810905462ea434881712e760ca4038839d0076001461097a12936314462e8aff2da2010455294b9263a18c46ae8d59111e1e9449e823b08b601742b086a714a6310ca1a8cf315662ad434280a99d7232cc6f382ab01524882353d8210d2a17aa348c053021231742388c2102e25cec01d96d100e20014299864323b647740208aa51b664ca4046968b2cc21e94b92827f02ce425c33995948213014c0b8973b065201c41ce803b2da211c415180050a6622545cf8c1702121a446238643011a476c02091932e7a4ca4b30928318721abcb624691a936246444a8c172da20104828973d111e35743f285090d131b9485b4109912a2e7c194839d2da201048ee8c470c4e240c344973d1a7e122ca70888f2bde300c6b88c5728ca02d40db803f0192042432cc98d130e332432c468992061a1e35d8db71ce2347232dca7d14f23ae432ccd2d04f90cce19986868b2b185c60896cd00563d022a0c0bf01e24a52238c07102e2014c2a08bdf2752191c151803b073a0ca46bf8659111e4a5458c877529c21654256964327f611c232cc07102e2014c2a08bdf0c8e36cc3cc8d7f06520e749d4803b0cb22db421194e11c5e121cbe2465980a605c42a08bdf065207a4447454180e205c41518053007622545ea92dd0a821656194839d111e57bca3285950b7f0204a1593108b2b03dc0f48f608a83191c6d9879906520e7496e8895173e538444795ef18ae205c40294c328ca031c2a084c1098a0184397806f187238bca4f84091cba01022a0c0f30c8e36cc3cc94c3100a22545cf881718ae4b74af78d7f073a4a0423891bb1dc61c1483c80411872590c00c8e5d089a43da238d28101e6031c19492dd0092191c1ce93e708e21ab42bf852b2b0e3392238c6471b661e646bf91ab0d2a24f4209949f292e590ca8682bb2946537211bd76d230105c6038823700a611c40b882a300765b446b883b325ba150444a8b9f182e1654318808d2991165660183832e7a1ecc21880408a8301c402981711ae24b741d9803b2da211c411b835905462ea46068c210706150404697030f665cf22a0c05302e235c401d96d1046e526c2a080708acf160c8b281848ac73d2494080b52cb246022a0d4c90c624c72238c23702e20d64151805300e200ec002845b271e526cb688d7125ba11c45d48c5118420104a5c931d0c621504bb286e10d5e33cc33f8f4925024d048c04541807608dc0298aa5297201c4020949b18a2170462e82a317522bfcb688171000a310c529943519e62acc55a85670d0a3ae4659921b24420aac4a34471ada2526c9c78895188e305c2a084712e79150644a8c17271e311c5cf95210c6201048c9853f2eca1abc4788cf3156a231c8ab453f912a311c8ea8d3119e5142660b8c57016260e461c4471a0a2010211bc17100a601c411b8f871ae108de0b882a300a601c411b83592e7a35c46548041166a2254284423782e2014c0388631314a) (ReplayFast.packedGroup 6 0x22d445b88b915fa213c81c80032ada518c5598ab71d723c4ca45940d2efa1f7416a425d814e085c52688fd1b66190c30b8053000a09721e8c6af0cee40e2169d2af16d90976b9e94372da21a1ca9f4217814e0e740298005042e0974169879b2e7a50dcb6886bb2a7e4cd430c8d771a3a2acc1038b6d19fa108c47a88fd1be60f9a169c03b05a622ec05842d384ba085c029800529725cf4a1b949b2da254fcb9288191b45097610b80a7073a014c01d864322d2477445793290432526cb6888190076222c002973d0f4a5b44a9f972515ca1c0c94197aa843322ec9194217814e0e7410b86431a71085e0538217158a216210bc053007622dc81c88b900060cec45a884f014e0e74002800f031e4084ab68ab3156e35dc75c8f13042e503410c842b05a61d041038cfd20a60ccc064959306ca234c6bf86170b2a37944f2418f86760e74232892b093a097440a40db874e1e546e640a7814e036c325931325560ab46ba40db81b6029c01d864b1116350c98940db814e00ec44587032625029e029803b01b6029c45b973c814f029c02980db184e00ec612818f07a20cec45a88b9185e213c0019747271e2ff21e8c05301b65cf20c7c0a700a6036c6138bcf17322acc4e9973d0c862b7c01d833b116a22e44949601185e30b400188af0a6e14e421b837f06be0d8406880cd165630ac3ca91db067d036e053803b07a211c4289818f067622d445c80db109e000c60a8c13086e190c49486c5115e23ec1bf8ab303d7274cc14418f8a2611c41e880530076063c0f5864323b614fc5598d950a1222f4867853d112a4dda29fc0d513a635dc9008bfb1c662ffa29ec64323b650941ec8621182d07ae1e880a703d5144e23883d1014e014c01d88b7117622fc0c7851303d707ac62845138006190c8ed8509159a2acc4e998291ec65852284c643109e33ec2ef447187a2029c5cb97cd01b700ec19d88b5116e22e44278003086e11c45638b9d17462e6c32189292c0214dc29c86c5115e23ec1bf8ab313a641a41af8b5d01b603645d08795171e082c1078cee88e300ec45c8003067622d442788b7001e188423889850a121b1403a4471807622e4001833b116a213c45b888b000a11c49c7892b093a0ebc7df8afd04ba125a238c62117fe11c43629283180914269008ebd2e8d11c66008bff0c861b1494590e917610f46053803b000a2e445e68bd30c865cec19d88b5116e22e4b008bdb109e2f4400186c525062f5c3ca976f23b62eb4a3a8bca814f11c41e88b91179a1874b9d8acf0d7600ec19d88b5116e22e45ed8bd9109e2f44001890d141e14d429c8b8900562ac455b89dd13ee29a478991072e12029c76043d188e21aec376805300760f445cb861d1d5a35dc5598509067622d4bee450987a211c437681eb18410f4623886bb0dda014c01d80050c320f440c781eb17522cd475683af1aee2acc6ff88f1000622f4591815b109d0f4630c86bb0076001419d88b5116e22e44278003086e23ec5598ab1156a2adc6bb8a6919663c4c75686cd23fa54d4563970d173614d42e0890d2e12443c1e886fe88e3014c6088bcf15be1bb401d8005001e11c4619833b116a22dc45c8c2f185a213c81c8c250006170448685351d46278455887dd0fc627dc4ce910700b511c6029938c83d707ac44a82999a1a5f320f5c8950076014c0f5829886c715c49be8619172d0a6644a949b2f9a5cf4a1b9445182e1704310866f1aee29245598d49154630e445d8e2c83d70ebc7c3815b06c635c20c7c18f112a240c4828c470c86476c601418f91fa063c32191db11563034994878d0f3646d20c7c8fd297231448108f4f122234445e2878d031d05766ee91808213281c27f4053821214240f580530c6211c404684c902ba356447e80410532137c6b8973b2f9a54fca1b949b0076001422f84f1870e00fc3138513141628346968ca714fa13c400188bd2986213c42a44f19fee424c834445fa9365e842e0958c853301040ae8d5911fa00ec029850908e213240f5808d0212222c002893d1cb222d445b88b911a20d3c4278acd250207c455984b7141a049cb868bc1189a3074313910082bb0ebc0f5808d021214240298631000a54e40ae949b06420d9a0aec041075e07ac046810900a600ec45a88b9219e05746238c01189a2ee413ed1e118950576002805303d61424084808d06fe0ebc0209539007622d442788b90006433c5668ab5196614fc1038ab71e262ac45348ab313a622dc461847108be13c42778631111622240ae90690192183c35786e7010e3d1c29e80c706920d2c04081ef04e20a6426385eb0cfe09f4b868c1d0c4e3bca13ecddf19c209f45dd453f9b5605744d3445f8076014c2848471099207ac0468109000a1e946ae908f06fe0ebc47e84dd116a22dc45c845f2c450426318803b0a12014c945888b08e234cc29e98a30bd619fc1d98d5911fa0c2cb6881eb011a526c020804f29925f34a1b810900ba33cc34a8b508a7b18c47a485670bdd1426318803b111648fc284830b1a851426029931283d7014c0f5935d262507ae245833b1a7e014c318961508e2132426e91430f1a07aa26ecd712e7600ec00296d104261d0c53289d906be137445e80411ed25c0a26ed705112a556a238c6310c220614725860c854b189c8558a0b1c0a34b45258d492869)) (q (ReplayFast.packedGroup 6 0x2ce205cc6a100a600ec445800f07e60f0c4018801196e51343b6863711da031c6188ba7260600541aa86c5130a0814af58bdc8053003c0298c7315f6313c06b8bc30322310410485390a6a1ad46a88ab315622ae475c89dd13ee255c88381f907e60fd44b180b904f209ec59c8949035e00a40d6815e8173003c0298afb0a6a257c29c83d3026a02e45a98b39087e319416c82150f2202ec5ee4209801e014c06b845b0076589462783c10f562bec62088c10a6e14e429a86b51aa2230c5588ab913ba27dc534910703f20fd45b9805b1392267418282d1059a09e46cd87b70e6625ca0fcc00f00a62bec429419180a6531c01d40d780a600ec007983f00a6116cb12800f189e2bec29b85390a6a1ad46a88ab1157227744fb8957220e06445d380d7035a07e413b83f5079507e64af896b087e09e416c82091b3506b6029845b007658940078c4f111606bc236846b06fe0fcc8df40d78d6a354455889f7220e277455c85350a7214dc007805315f60bd417d8b39035e04d4014866101ae19fca0a8c308323014c0078c4f0d6a354455889f7220e2ae44ab89dd0a6a14e422d962515f65dec0db895b05f62ce44af813500520f4c065827b1281014e01d800f00a6191c147833b116a22dc45c800300820bfc96e81ad2042064403a8c4d2e1a2bdc5e08c6b181225740db8d51071a5dec215826b15662ae417a82fb1672274c52c802901a230bc064807117b5064601d8053051e22d417f81f90322301a0fcc03b051e010445c80030856117a0c8c1f900760a3c02988b51172000c02082ff035a4084323833b116e0d044278005172a2ffc56b8c03180214e429a87dd0d6a06447ce88f12c1610ec55882fd055e2ce20d6c64705fe0cec1a086a12c020b9429085ea83231f7456b8041204230044798f9d0d6a2ac455a8ab92c1627dc5348cb305fa441c670885512c62cec13d8949035a04d4065819088bf07e401d80530c8e0a3c45a88b90006010417f833b116e0d044278005121e5d1c1808ab5196621742da82e508be47845cf8c392ef6311a22fcc3d09a22e8a172c9290d420a66351919a83f300ec029828f116a22dc45c804125ba000c17f833b109e13f40028bbb176e2efc5d88acb0fba14e429a974708562acc5588a5713ba29a4b848ce104f62d4c1e683f703f2016c39c8a0109450a3e01d80530c8e001496e8d71051e1e4c3cc96d129360a649c7804110320b94529845f0b2e58a4b9d42e5917622fc172445f8076014c147879929361e4cb6886470532010440c83af111640a49c78dc525ba0014529859715663ae43a0873f040e132424393212f36012422f86670d59117e67e8b6d0342191c83585eb2a1608047ef42e5918220140a7866926ad0a661728053051e1e64994803b29361e4cb6892dd1ae2191c00280410cda0d04be6838d22065cec1ce8ce50c6e01b414c8055840e01521a0c88b238235d406283b51cb234d49e242e58076014c32382e52f9a0ed43808f0085cb014c1478799265200eca4d87932da24b746b886471116001429980410cda0e34881973b073a01c467280f30c6e41e400c806d0532081c5b682ed089a0b9455588c1164e1f4a14cc8190e82299466489b7156a2af422e81f12522000a147c03b00a64b7432388891b6622c41bf83b525120ebc147911d09ba1324308860d0a5e40cc0d187090dce4d043348f48851f00ec029864711620ebc1da837f115623f46d992dd0532197414788bb2fe90a66b9e973b112a0b542ed829900810b5644a8c032e7623f46b881e72da201048c993aa80a7014c020425d912a34c46018c39123a06dc78642179232290a093cbcd172e304460a982f17f5029ea1b973d2a7e18641a0889520960f62029c0530076222c44480050a66029c1ce8217245a036c12e82d5116a22dc45c884f01ce2b6458c80b50102414c3a884b5096e179c26188af1a3642b447e89291cfe40e40f888f1024e2acc626970d183a30bc5e08c091316186474242d5842e097401d80a701b60134916839d00a6222c44485332a7e0b543219169115e0f4456c8b190102414c3a884b50bd2130c1f3845f06ee4c44a52964c88bf00ec053839d00a6085c06d804d04ba54fc16a864322d222bc1e8888b15b22c641f38081111214cc8298751096a130c2f48231245a4ca46b8949b2e7a00142119739117e22f442797c52986225461c900118050f9e445930f032e06541bb43d18e224aaa16ad73d073a00ec44594370d760b5432590590d8e15cc2468ef685ab5cf4a1b8619245a117ca5c803b01b635c41ce888b111200142998ad92f9a2c6401f808120a6081c3a884b5096e179c26190ab115e282c5098e05127a352c4db8a4b292e17f437f81f10202091a12ec03b014e085c06d922d073a014c4458e991b66293456c864304ba24f416a847706ee032480c8c950c2e00ec44480050a6617942f3808107a212d4b9e953f2f9a35c426485fd08be00fc88f42d595b200ec06d922d073a222c444853306e25e6c2f38081096a414c27682311a464f8c00c93c7032a124a12ec0a7149a23f46d986430c2e014c10b8e9915b248b41ce803b1116222429988b5116e2bf4469884f20720d4447885e701022acc55b84b51aee3c4c2648e1d0bf627946134217814e014c01d8005042e3a646d98a4d0c2e190c47e825d0676) (q (ReplayFast.packedGroup 6 0x22e445b81f90172009c42586410bd617b426084c5010218dc856881d040256fca658d8c85b3009c029800f0076037c63d8813017230c445b8c410d8a22e45fa81610d422e9c0fc90e917ba0b6460f86410bd617b462d84c1098a02043ee919d293e302a16cc00f00a600ec06f8c7b174e07e405c8c3111722fd445b8c410d8a43a45ee823b004e204c29a85390a6e230c57d82d923e600ac55880cf13ba29a4b8482e5112e268c4a5894d168609ec09883d285cb009c00780530076037c45b8c4118f602e461891f3156229a40fc8813005614e429b88b917ea2e9c57d80050fba33847ce880a85b3003c0298005017230c401d88b7188231ec0fc975318ca13f40b086a1004e212ca65899908ca1ea41618d0f04090a3e1c398291d7a42720fcc61702c2014c00780b91862009c01d888b03f2037c45b88b90d4245346208bf518f617ac3628c5b0fba3e045d393030c6e130420e808104020d3c1bf826b17ba5acc2328bc3233a302a135c4372a2e60a20fcc02710961eac029800f0f8231ea0c8d107223606ca0b0c053290a009c029803b001e313c70980b928a630c457d8005116e22e46208bf518f614dc29c8535102647cc5588ab513ba27dc5348d9f1966441cb8487b116662cfc0b088550de63c0a05cc00f00a602e460f80270076222c002948518b622e43ee8bf518f6204c0c8862d0d423e042f581f92e8e302c4cc902d0b0a0054254805d24ce1194aa741f9801e001401d8053004e02e460f948518b61f740c8862d0d4217ac25b8f8110962acc52b873903e207e4a65899908ca085681682098952553a0fcc027001e014c62d803b290a31ec4098ab114d2338413887dd000a02e460f81910c5a1a842f584b71566295c39c81f1156a32cc3518f81097a215442b85b505e24af4104858503f226643579386841318b435085eb0d463e04856806f098e0b1c25488cf2a9e11948cd41f9804e014c007803b18f6204c5588a6919c209c43ee8005096e2acc52b873903e23ae435088b917ea212c3d5888b1112161426189990102302c0f7919d040e2f0c1118cac832331ec409884b189e429c70b96b4822732c44cb40b9822618bc013805300762224002800f290a316c05c88b711721f746328bf518f63cb468284e90f2e204c35781a301922f0c8ce8c0b0c7a01240c886370d42470c4cc9341058611920c8c6af17ea31ec3cb8bc3233a302c4258c4f1fe61b9c3e587610b462acc103852b14ae274c25b873925fe07c42328bdc8227014c01d8889001e521445b80b918ca3cb468293492ffa41f205cc053001e00eca428c7b116e009c05c86a11c2e34aa05cc73b0172009c029800f0076521463d881311722fd445b8c4118b61f7431784fd10962bec00291872d0a44ac83585ed215a2e9c26088eb010223f41008113181624fc21597470dda54ac55a8ab709925fbc0694113a15a23ac47e88b917ea222c02e84651332385c39a40b9804e014c007803b290a31ec40988b917ea18bc42587ab1116222400288d511ae4934895906b09820b0c15c8081069e07bc1bf8207195a299466489d9156a3a9cba3875317b9009e00780530076222463980b9022606b4632862f004e302c44580050a66521445c892f0276105c31e819117ea31ec02e815f11d62f0c70b8df9020e0c6c5ee8397230906b686b8f2d1a0a1e3c41c94088323200c46a906a822702e40078053004e302c63980df082e044c0afd44d0785044e0078053004e302c01d888b01be105c9908c73125e02e4299811309ea057c3548df911aa0c6cb879185072e06440ea954f0bca52d410081ac83ab41843a68ea8835b222425a81ad2d923454a05883b0ec106b6445924f1f162d7a0c8c6a90bc64594aa7415f882e24bc445841911d6200465b80c7296a17c4c6882048227003c01d805301be385c0138c0b082e31ec45c8bf518e624bc445800518ca044c4758801196e01740638bc329b6041c5ee4113925e222c3548df911aa017418d87a72e1d041ea5797e281bf014ca4240b9801e014c0138c0b01722fd406f8053001e30c4639803b1116521445b892f00ea105c63d93210d8a4c0c083805d0d5220044754107801e014c01d888b290a105c9908ba718f630c45e1895921d21a841e18bdd0832200457c949f040a119206fc053001e30c40138c0b18e600ec4458533290a22dc03a813b082e31ec02e93210d8a2f0c4ac863710060f0a05cc053302a00ea013c00f00a600ecc0b800f00a65c8c0134029836e0e3484180df0221009e007805318f6014c01d94c700520f0422d800f00a631cc3d5803b1882230449680b902be277c4ee898b1362274c5068d771562044c88c88fb1f02003c0298c730f5600ec1e088c103222f0c4118c651056203c350892d188214d429b86ed08b622240028ba7071a041c61881ad183e4c0c01f86cf1f5e10fc2648a1d0ec2009c62d82070e6e091a0d6d2710f1e175c2d293d8820f003c0298ba718ca1a84496845b0076222400285330c5a12f481e85eb016a307c25b803f020e032430786110dba132498791470a1d041e1c69069020e118c0d58d4503a9044e35086af0d8a30c431684bd0c1e1c740898195261d0646029803b1112003c407882318ca1e44576875b17ba081c75383831f022e9a0afc00f00a62bec1e683cb026204d406bc27904ee) (ReplayFast.packedGroup 6 0x192c039823d0432350a11ec07328320d043b1888b047908660399419161623f41a0879b0ec60ef4ba18c7d247e5c9410c8cc52dce0ea6704888e86bb16b41bc81a51bad01ce1e88c670946124482c88fd0752192c63e96830652031438a8b19040207745bc8cfd16da30cc03980c908464ddc5598d770c06539c86981cf06b90f46251849120b20ea474c864b0f261e3402683d11279128e2488e9909461e4cafe82fa894712446bd8c510c96543c74c876320b20ea463e8c67154a5a0c19480c5237e2d4458c84871c860c1a248cbc518ba31f45ef812d18ce084c248916f207e314447e893518ea379c6648ab52d0650d2248c12d2a3631f498987992be10a9698e8c7483f307e43c482a510da33ca1e0c8bd117e2d4457983c12939123e171989288e3077411a40f581ea3be43ba44638a4e17ca1a5c78d10d200e601c815a867b312412d8c2a85c32ee412d8bb4851b10ac136c0052fc9096e35d8040843b51c40204029807e256c10e802884730cac3c9879508a660846cb8d27115217ba0e2c893182d070eb278e7d176500f645a8ad32732413c8a584170592071446d8a2f0ffa1ffc06394db04720a34ae283ad2826070c01e881d285217c409084ab04b65d84942819d1436055a11cc0c70f42012c17085f11c12131c25484ab002a499c2f683ab00ba195419e849104da4db411c433d82fe40d487c90152a861852170cfe3018e23f4a5a83570be217b4b88837f0756123c254865502fe1d1c87c8fa6838b0b2420b904f11fa11c48a5939915a622d43d58def11d208cc6fc82e1056a0a142328239061a3f8c025850728fa0714ae38ab31b4e137481288a0838b118c0e2430d875a3b6a170c417116a23a46fc867f1bde413c47e939922962b4c1a5888d2e221f443eb880f213612ac2d5801929560c341708345067a17bc24986170352493c3199039094623c4a3e44a395662adc75c8f130df6123660a986318910d2e20b88b511d21aa46fc86ab059237bc119904f11fa11c48a5939915a61eac990805d1fc612341a594b529b638440f8837f0946134423195c71566369c45084dd8e6a2fd2231d09908c62572268cc7b184631a45d58bc717c2084c68344a3a8fa0716a208fe30cfe07146398c1f18ca2e9c62086b519e50716461889318b21dcc61c8aeb182e07148c7434b81021cac3e887d7213616ac0e68019061a0b841a58492891b105c45a88e90466413c569847d1c22020439587d10fae52acb4b42c9882e452c827939915a60cac24684a3288e37e41458fb7059211f40bd8e1089470cac8278a2f0ffa40a4063805d08fa48a404e918c891b22d434b8017028a46b48b6884688e34e64569985888c720649e9445f89d63e0a21dc39f066a08a49c8442f9126188a1d2cbfb1216308a193c0b522c50a263548df90d2e22e49c2937b097d08ce3548df90d2e22d4144823285ff0e94071837885b350f430d80c19126311a023c0470762030487f421d930613fa03acc3911320bfc0fc8c37271e01d419381f9186e010410e8bb718722ffcc0491e1187a13ec99d407585b2105c19381f9186e010410e8bb7187222645ff980905b201d48f08eeb18790f0610383a30c510c9e61c80ad267507e661c889903f20bfe03a933a83f330e40fc933a85f7039c98941f9808208745db8c39113207e44959399187a1f746e286311e825b5c61241f98dda2ffc0fc8bd105fe02b417d42ff843a2edc1c68b9b0c964164193885885f70104c04800303f22f4410e8bb717fe0c0448690a518722b8c17d8c3b1032361422e8ab5157232cc4ab97c710ba1fbc5b142fb808260245ff821d176e30e48f08c3d116a2d020fccbff0082243410e8bb706b20e0421881f9015a04b40018b9b2de24e5cb578c2485cb3ec4838842e85b34914621421d987208745cd8b0b05ca0b6461b42e5843a2e6c1a0879b187e506461d83bd05fe30e40209619112a30941858c42843b08741728c3b07663d3c6ac8c3f08763092172d58b043b03fc1d992dd0096087417288690f2a4f5c23f8e3d05be60d2172cc3918760b94612845f26750b9617d8c38843b4b7407f82e50cfe08741e08c2502bb4a040ae8f488783087461d8bd107824b7422f8c430bea1bb461c8041207220dc442975888bf226421d8074843b2f4407f83b305fe0f043ca8d5d184a630410e8c43015a24ac0018041150e2ffa10ecc3910d230fc3bd87950c4e23f43f580411f56203c42787251e421d6410e8002887701041e08c392c32304c17f93a907722f446c48bfe878330e461b82d90c86612a1a0c3bd1bd50bfe44c8c131e823e12172cc3905ca0bee185933a85cb30e4172833b26750b961728c3905b230fc61282e525ba304c61b86190b82491462180ad1256000c020903920ea2ffa172d2dd18260ecc61c8d591d8a22bc7a78c251876190c61b8c3f2c32010216cc9292675087621b84c9170107e65e898bd2d51058675c8c9681bf02b400140b98b8260b499a4053865647c201dc9152d260cec631403389fe26ac10e400f90325e2a002c00f0076014c00297da804f0e1c65e400580a60584019800f00a6001405c8c310076037c45b8c4118f607e41728c1f2ea6319416c8bc3004e204c45c884b05f623f427a94ca85f731ec6208c311b1a00ac06493d085cb003c02982d91786058406f86a10076)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1abc5a8919119d20324841898d199213240868c6718ba2f143b5978d18890b4e0398ba901520aec61986312a1e30343768bef178a0e34b60810d18fa0b4c17ecab3156e262c7898f9b0ac50bde064860114523324aa442bb821a319c15d864718fa17d4a7382fd040e0bda17eccfd16da108c5be42f7821a319c62e82bb0c8e30843b48c7d0d76347215dcc7d0d7617d40868c6701520aec5228ded170a539a15dc073175202a4a878c0d0dda2fbc5e2838d021a319c62e876b2d8231f435d85f50df619fc1528c2129ce00fc6f68987141604441939100854b2e1405441f9887e257a086c0a9021a48b45ef41338b2225acb2d410d81521e341ac8d11015263243c680730cba18c459a40a9815252e49c79328815301cc054810d0c6204cc3ca8ccb193a423c9a9808d1eca3cb468295930e0a17b2099c10d0c6202a40398049026609fc04681f906cd09fe5188f2d1d961e4c38441f98c6202349f2413380e602a408681f900e30e8c0248133011a18c41948d2700e203cc9f3827f0c1a0a9422494d927c620f4b1b42a58c6203cc13f860d06521ae41d18d5d1a323a84afc801901e2403c2619497276601bc15d94dc84ff4f848248b6c83f304340548073009204cc0468c5118425e8463a9091178a18c45d48c7d17be0ebc6ae80f5099213c421e40f58c1a18440d180f4826727ec518410d82664e3c63a81f921222f1463e8c33015201cc5d48c5d15fe2264606838d04fe2d0456c8329073a2c6458880b501023084829803f0c42081c75889af136a26c469692b5131e29f47b69883021a04444b580c903622dbc1bb985308461f0445d937684ff07e409980a92fea1c946198f210f565c0c5ef8c0d18fa01cc5d480031cda274c5599189165a4ddc13f86af1eba22ec95f824badc602020fcc1330c864a2c054413398fa30cc05480731752314430e8133178a1e540fc8d6707720864025823d17be035412581ed86561004af98f2108a6213c0f6424b97be1e5463e80032ae237fc7818b811566310c26489d302ce4bfc39292b2847b0ee43ca847e83f301cc49e92a3166904cea3980a918ea01cc62e823b026624f4250980c826708eca398c51186602a40398ba918fa2264099880f0f821c940fc88bb16822f7c1c380d5041a2fdc0a581df0aaa2ca43ec829130990836915906883f302a444c8c7d186651cc09987c10e4a31d440f8821101e08ec0398ba918a2187462e8aff00ea1b8c0fc8bdf07462c4461097a1041a33d48a784c901923a7ca888d23010208462a885432a3d08363be8a291aee32cc5248b7f0fde44fa0fccc330e4a08ec0398ba918a21874a3983591e424e020f6c02b00e904ce0398ba902662f7c06a8c510c3a289cba7413398ea31743be80731752314430e8c7d01522bfc1d18b1118425e8409988f12f4231d462e877d18a22ea45598ab5141a32cc85594031cfa12dc26494c316021102099c61d00ea334452d8a0f156e0bf417b8f1316fd02a663a80731752317463e8aff18ce2a943b281ed00ea02a45e2813303f230cca71860b15660844109820d1d722f7cb3684d51af600b4628861d005507e6099938f18fa07e4a9f8647026601cc0548049178a07b462e8c7518ce1d945528c51286a2acc75c92b91d86379c2648bdf040e340c3068d1901e61b9c19485a3090e2cf47ec8365293e03c20fcc0a9178a07b46338c7500e62ea463e84fd2eae023462897a114a607e2099c0a903da01cc09984fd2eae1e94318808d127a22aa099c0a9178a317463e8c6703da30346c28c75060201d43b28aa500e62ea457f824b257244ec11e8c3315ca538c52d808f2cda135455c856f005a00ac30e85c3143a25ac4a0813303564b1a125cc7d18ce361463a83010eca2a946648eb9156a29f4a1a8d5f0dde3dec42e896b0fda456211ecc7d2a7e191c0398ba901522f14606838d18ea0c04af8804903da01d462e8c670eca2a9457f84c90c1a1abc4788ab5157232cc4ab8f7b10ba1fbca6187ed0b6a163c59e9597117a000cab2977b23d6170c02d8a2081534b7405481ed00e65d5c318808d17de0d9a054c23b03da01d462e8c7518ce1d945528073175231f457f845b077208646109757011a3144bd08a53286a33cc5598ab50d0a1a0405442198c8e3e120f6c2192a7e191c11e81ed1f421e7c197423583d261cc11a41ed978a08f463e82192a7e191c62e8c7518ce1d945528073175207b445d978d0dca2f7c1b3838704263b0c53289d91d4e2fdc1958fe7010232520f6c23d18a231f410c953f0c8e317463a8c670eca01cc63781ed06ce548c57983c10d5e5d9ca3941ed900a191c6bf839d1b665b7c49e80612d4207b42f585ef029e4ba49b88695293e19a480f8413292e16fc22382bb2946124a11ecc7d043254fcb7392dd047a20140308cc52e020e74af8423d843254fcb7384c11eba22ec368421998ba31d46338765154a01cc5d484fd043250dc046868f2dce30cc25b91370c42092c5e28167117639bc837421989fa319c03986ed054a18c410c82370f4a3bba11bc63102ce27f45f788bb221608f498c8061046e130c8b292732f5207344ba954c847b4a0434a832900b9086627e8c670dda0a9431880731752189c63a85c118ba1d945528c7d02ba19fc34a818509922a848db8a63007e3c4c5e286f702ce1abc45d976480e7) (ReplayFast.packedGroup 6 0x2f66fc80bc858f0c6416342a98552159e4b089e88acb2d6c42b45638ada257a230c42b169611844b082a1079502962128a9515262a7c4ee8ca712ae39ac1e583cd08d2119c15080a5132514f606294e8881f103c46d853c8a8723a429ecdb1051637e2297c725045220349f192cd246a02fc07993df27e51486200832b06aa0d441d5820489b71cb439587cd0b52169c8ae8f2e8213042426d4513917232d2287c4370fb609b2249c329072e38846a6849301e64f9a284c39706520dd2280c0c91ee50a26355828889ff38041af44fb8c56387a05eca81017913c654085d089d724e47dd811289a341a406880cd16550da649c836919621a942ea88010e3e12244414369927213441b48cb710e63ea21b4c5d512724c04089887906d1134649c83bd11d64e7c65b409585220a2c04a80190a8e4c544bf44ab888a46521b5c31d075612520cdc443033501d603a8c3885b73cb46828a372385066e6a682db1b02066c2854195872e0ca49f1849327ce065469143279ad21742023c0fd0c92011cb42407580ea224c62040bd8bd617b426280bd00dd037eb888a5481732f84aa98bdf01a60cec5ed80b90c62191c1b540b9aaa62f7c19d8bdb01a62f4c05c9775121a037c056850081bf554c26f8bde8173554c5ef8697116e0b2c05c86472e3e131454840b9aaa62f7c19d8bdb01a602e4278815d06d502e627d8bcd01722eb406f8bdb0f1213442758bcb064e13c45c88631011a2f4caa989c309562f7c4f9976f2a9e4e5c45a872509de552c86744fb81721e4c27d833b09fd13ee278870d064d134627d8327864e1342280cbcb17c202e45d684f117222f2486794671ee91346aa98bdf17c2140426890df17a602e45d684f1172202b41b5939b1796433ca338ff886d7212c5e98bcf01722eb42788bcd06d624ac8278bd92ede5b5a280c0b917b60cec3c684ff80722f7a268cbd309a22f6c19d8cdd17bd13462688bd285cf41cc17344fb875e18c427d40df86760d2c5ef40b98172140406f92dd1799037e05c84ff064e437c2788b9117a62f3c30e85090b82554c5ef97df179606dc37f8a451a5a2f848e480de8a130c9c05c88fd1ace25b227fc0b909fe14064348bda89ff0c9c05c8795109627f205cc0b917a60c9eaa980d281735cec2788b9106162f3c30e86ed21be0cec5ed8bd7064e2f2c27581b725ba02e45e6432786162f3c19d8bdb09e20ee4495904f04320c9a27dcd3b2e7513c6278812d26260d6cb9d44f197aa36ec32592ab055a293a275cbcb12da2b4406944d1921a2f82255c5c113862a0c79c42e78aaa22ec39292bf0be2405c25482e70031128e002865e892313ac2a1447f9f025892216d63f313d086e10d842d06bd06f62e785d5127259ec9d98cf7032e071c6eb81bc888f16ec3788b7308d1110662a833b2d45104e00287b487a31ac470743c180f227321decea91b710d9e18e9672868344dc0b5433fafa2626a197c06d317d0aee3aa8c28821b010408695c682e33004b199118823b17ac02a88af1156034c19d84b7057622d445c80412a72213c001811d18022fec6048763076605c45d8411d80aa0aec45c8003067622d442780d32a72010405a88af06fe0474626970d183a189c0db845d07662acc5e0898b1c3d0aee457834911cd047602a88b5000622bc08e834911d50476020842b00aa0cec42788ab0ec622bc06987db0b0a45946bf83b32a9e0daca3a833f177236245c740d380aa0cec49480d30576047422d86a10c8617ac2f682fd9f3e15f4ae9411d80aa047402a80d3271e0bf2193cbd917222f348cc8bd685fb24a417e932305950bf600180751252140419d884f05762e54020808d0c862ff44578d7f0d8a0dfc1358bca857724a498f40d380aa24a498f8055299a193426f85b912521934457837f30361e7c3b1865300ea13f402086ed067602b42808003219e213c15d89bd01a61abc16982fd18aa2ef463191e118c10bf686782d305fa31acb5e8bc12e162f6a17ed0cf2e8e243c559960313a63ae455096bb0992478430980c92dd10b4e6038c09179630142798bb081a723ec5598ab1156a2adc52b89d31d7229a4b5f96bb01a65ccc60240d39966243cb0197732ef21b6c3ee91e1238e034c5c742bb8d8a23ec5598ab113a63ae453491152d7e5aecb2382a5800a1b6a086c483127a42fa054c80f1bee1412039c821041e36aa02ac10d00aa02a4039864703721e6432e410d80aa02a40398c21054a18c469f865d0f36308415280a91a7e2f1402a8bdf021a319c109807317520e1c61082a502ba18c463e8c0d06ce366434f89d503f6332471342a580aa2f7c0868c6700e62ea461982a512862f12152c055015201cc7c3879b24ca197202ac0a900aa47746284055815201cc5d480550c2e189c5c28c2080ab1bb40868c67015201cc15288fd2c664a94a87980703720e8c318876329ce51cc15d8a29199201543a142bb8bf630ca152c6ed021a319c05480731752317415d8c330c62543c60696c117de2f143b5838d054a3084169803f040e0bf45318a65131e26dc0888247016a0e74a8c42fd80e62ea431886ed0152543c5f78bc5054a30341c6810d18ce31743b596c118fa1d0c3a084c929e6183435782fd2232374c5fb42a58c620a92169c2bb186618c437680a92a1e2fbc5e28c0d00e62ea4610803f05a6)) (q (ReplayFast.packedGroup 6 0x4e3cc64806503da04b439d800b0d5e1b1407d8ab5196608e44659145284a14b46168bb523c230ba11cc0ad01464e3cc6493290016213c0f6823917fa2ed461787851d5508e605198c9011903ee03280a3008202b49c798c92652002c42781ed025a01246ca827f0119028e05680550656002c07d8401075e010405195f3109e515c22980750296563402a414b8d6a169c83340fb815a015403281ed025a0cac00580b9008258cc1a5884f127a1284151829100ea22fc0a5823908a658348478d970e4e03ecb2042a3989631346008bb90d961f7c2188fd11d550a46056805500ca58cc1a5804100161ad4b1085a7156109765c7962f176908d610e9007184d07b644c856f0016020c03a80ad00aa4a2c3218631043a21a44278795190e23f430b83b32832019405c88f1127a2ac42d38c27173a03540f641858c62066c2f784c709520612061c6f70df617048b840b1985a30bc6148bfd182224944f287dd0ef61362055c8bd111a0fba005c0c3001602c445e9109046a0f7c055814704b209741488865266d0a460208065017202b44328521163e24f46dd425d917a442411a83df008202ac061806501720a8c2f885ed0c86191c263806d015a148458f4235917a002c05883e083bf17b42f784c30d59030e00580b1117a01948848235018605040ef40c38c622d24034806b098212a40c286110c1a507406193c501d249da0efc8bd03bd08d611a88bd2212002c058825d00de066c14883e187be077e19c87c903bd0f7e45e832b1fcd0a4645e80ab1fce1cac2a58f0484bb02c4318823508120a2c45e83e907da223419c9527195612bc1fe423580161ef4790400b8656002a0bec58715b9038645e8542801702c440388bd1fce002c2e880ad0c8e190c31886170162201c45e8fe700160a8c1f1888f0e4a0f7c1f080550a160972005c0b1117a0f8c1f58807111e1c947f383df07c20a44145817d1bf24cdc03780550b0608d400583f10166066c2f780e10c2e191c12e80b10a150fc60588807117a42da11ac0b1100e0f7c14588bd07c60fac0be806f1fce019404486d1046a02ca1f1c3df117a02c4403888f0e4a1f347f383e105220a2c0a080ab028e01bc00c819b07e24cdc2c1857f0bde191c1f143f1917a02c4403888f0e4a3f9c05583df05160504037819b0522051c00c87cd07c217b42f886430c8e15f41f1c4f70dc616ca1f0c291051622f40a593af26e200642d491b11b920f8c7f343df8162201c45e83df06563f9c05583f087bf0f841ef84058b0e15e43e943df816222f41f088e107bd0f8645e83d687bf02c445e886500dd02c6032854119da02c21ebc5ed0be2191cc1540b18a82019445e80b107c20f7c7f38405029a02ac0a0819d242e0f5c2a387d326c24d9403745478aae498c2bc85f08a8322f405883df080a3f9c05583d706e1101645e910887ab14cc32f4235833603ec32596750545066e3189610816322f41958fe7016210043688370816322f41958fe700ca442479086d101660684058921703360a2c1ea9240833722f479787d326c24a3a058c8bd0f9a3cbc94785790aee17c2032c331033622fc0328fe70ce6442c3ea4065873a01940cd82cb066222fc44780b10c8e2c4445891ab0f3201b44028ee321a6110c3148405046902c60328331033622fc44785471aba3564c10928126e2167c25887490a824ed4058459f8336052caa69191089a5e122a3c19b066222fc44785470c865b9cc1088b08a8f066c03288bf1682066c165805500ca3864a6a406580ca4ea41d3819b0a8e357445688fd1162190c74c8443059624f42ccc61700aa5f34b9e859f2a7d151e3cd87950161019695083a703360b2c02a8331117e223c0a5835900fa0ddcba8814d0962059caa6806520310976a1b97cd2e7a5b4412e953e8337066c29dc0ad00a90a8e3258fec84eb015419d885f199e31543b88bba8337066c13a8599118601d402095070a76294c3369437127a1a0c82c97ab036e0a8cb9e861d0df629245228d771a5a473c96894ac8547166446182a30a771664020827500ea151cac686b500ea010446195070b4e2ac429d88f08b4f27dc34184a28b4b18643138b988a8f1664461839d21a6151c95b4597a51e3ff22a3c8bd06623f9c13a85990e5a1b44a7087e52f3a1b8c27b928f0b2e00dc74882590a8e17242d94597866235bc1eb80b2811f010403a9707011e1ad434188c3127a4164a839613156e3c4c2cb8ddf18d5165e461893d20b20a8c46180412a0e01d4b83808f0d6a584c5598eb91d122ad46598be90dc650349138594811f230ca838c4d1802312c6248bb90fbe489c047865b184d09d62cb8599118601041ce922d1622515c0cd893d115e41646ac958b0c2e2d0410e88bd04ea16940648d6f084653dc47c45a580ea490c0158c2717fa30a45da8c111cf630ba2ccc8c3008201d444c86431af622542cc8ccb31924ca46018597177631641ce8b11224a0234614900120461f022cccd7b112a190c461804100ea0cc46018c5523ba36cc482919318b21d8c2cc8bbb0b4a023c755973d0cb6374c62b45a59ba606622ccd1dd18b2315402093a9009e1c0c0468b9f2e625cf22cbd02303310fbe39587c502820fba2cac4c928ba46446174591aa7210c4c21935e8ae3000c5fa456f808231ea29ac5390a6a33522b4c1631761) (ReplayFast.packedGroup 6 0x309c020800b0006300421590210f2a07ec07f8725116a0b54a4c84e708a20adc05789d31566462422e911900ea203c05486af0eb6138c1118149034e19e40bb81d085ab22d4c3f87250676003c613804120421e540fd80ff1802002c001804b082a0bec15b89d31566117416a888e85f71e541d3983485ab1c9419d88c30016203c054833f202907ee0078b9d05aa506400782fb03f62e7416a9743067630040058003008240842159099295a2acc75c848c85f70b5418581fa85ab07ec0078b9d054f2164c05835a83f707ec02a42839d32192c007800b0ae6031438a804d06ca4d4423141fb801e56320f6c8192d3d07ae005800311324e5c215856e822b02b4026800f0016000c6028c49177a318c08a81eb26d62e849cb842b18d107ae4f789b11316045460c8bbd001e312460280ad009a4dac1ce8ba113ce0e340db8627007e0fea08ac8990ade2ef460280b90702002c00194d3015a318c180800f2d26312408a913d2f222e8208ac00b2d5d02b619d96d10676034c05680410016015408a88952ad10456020804d001e3f1c005800300aa0454bc681cf912a073a0f3c135079d073e6018c4717762e7c8ea9486822b002c001800f2b1a22546018bbb173e533c62b40ad801e02b405c40d3a042003e00580d31186003c47e83df2652632465485db0c8630145d88bfb115e0dfc1da839d0172433c65e982313aa0574664869f263613240fd406589a63642007c00b0006034c0208643001e63244998ca9115622bc1bf91dd076a02e48678065011a274c5598f750d5e053c44a9424811b002c00180b922ce41a485894d0801f045400780d311864b74046973c801f0454321800b25ba003c84b868f2dce0d047b1400f8016000c06988c30082190c08a928b0cda4b74a9f807502d61884b868895001e31520b5c42b23122acc6bb88c32a7e4b6cad2411581a658c40f581cf022a386c046800b0006034c4618041085607b40b5807503ce0e7419480e715b22c640409053040e4e348c48ab31ae254fcbe689b125ad079e0b580750016000c0698041039e07ac0f6842b022a023446180b9271a462455982fb0a7e5f320b5c00b0006034c02081cf03d607b408a808d0c86230c84b868f2dce44dc0b588051dc633146d988ab076a079a0e7c0d32c62045406988c31ae2002c069864306fe22c43d288c307020e3405c80e72f99045632180d31186002c08a866d1ac60e041c680b92f9a0ca438a86c7018a4d4416081cf0be5099eb86838d1781045606988c300820454588866d0016000ca4d81ed87f210ac6b188950602315423391932bc5045608a81eba8ee034a08ac00b073a02e41da800301a6230c02081eb271a22546b88115180507ae0058003073a02e406988c300825abc3368b651ac5045644a8b65173e07ac4f740659266356465493553192034c461835900ca1a7c98981fb09925b44461800b000622546b8953f2d4e300a056c359015a4c4cb0a40ada04201041ac93130676002cb57835902ba19fcbe6884b0016000c21b80ad18022fec5d886270eee084c013803f1b5627544eb882f105a35b4789824704923acc15340ad86760154005800325ce50da051c35917fa2e641c1800b00062ff41fc8c27043a43bc8388f7480cb18c42f69281022a0572031c12d11f5013e5fe8b1b180e30146048b9523322fea005c00b01a60a0cb18938f001702b481080ad009e018c19d8055043a028c005806501723cc468880410c2e1d8c3cc89032bfa309c6248f2b173a2ba460a40ad80c602b419d8055009e028c0058d110ec61e64a6a40ad809e018c19d8055043a0a0c051800b00ca02e45fe8c05015a099c004968317f658ac5ca8ab31aee1d12056c06300ea0cec02a82831802028c602800b180e0104411814a80c70a0c02780a3001601941f0806318122c6c6038c05180202b402a87df2eaa4b74133973305aa01d2031c0ad07c2002c03181ed02ce01d2031c3af00c622c403280a3009e015410e800b0ec621dc42780412c262acc75c870f2a12018c55a8cb31aee02e4afe804907c606640f688052f9a215403a80610c3a3e2481343e381461e92031c055009e028c00594372e7a191c031411f823e4f9a1f0c0ad29710a0e141845b20420f7e069890500810b562d38a5c85070a0c0568290850722642b7853b0506002c0cc42a3961a3052141c065017210c4051800b0473315cb65826c809f028c0058065009e08e419d805500820b5414182a308ae52c216ac2390676015402089050506300c151c23906760a4644a8054850734fc11cc239050602b499442838a76002c11c804f01460194be542398c6202b49c794b903da01d4afe88bf0016019419582392ece46ac36f92eb08060a0c25583e884730cac45f80a300ca0574bb290c90dbe12aa027c00b0616013c245816700ea52e40f6c00b109e0154020814b286d013e185863119f2023427e804e825b2ac407dc9f70945028e00580ad065601540518643033203ec03a8e51212d03ee096800b015a028c9c798c92652010403280b901f6588455a8cb300aa08e455989d32c6207b4900970c83db019405c80a30082002c0f680ad00aa63249c7884f265203ecb108ab5196658c4218812d1c363aac1368bbe825b02b4051938f319201940f6812d2c2a015446582d5094103ee32b80a30082))) (q (q (ReplayFast.packedGroup 6 0x35fc03a80b9030a047433f804120421ad46508ab5156e32cc78981c30186377c3ee85c70c4e2e7a00fc899003e15ba039c7b701ae1ed200fc01f01062ed45fe803500720cec617800f0016000c2158073065205c45cc80af272e40e44f58d2d1c8a485442741718016029a039c00b003e00e40418bb500e6029c5cc407397fa00d419d8c2f124a002c00180b9070210ac039830105ca4e5cbbd89ef13da27ac03a89b113a6277469682cb2cfa41a465092110b3a1c94103880f166e1d6c4ca89bb0f26062c60881d7258905a61c181b7124a0be40b490ee810700e4020928b0c2e1e5419d801f006a002c05392dd082a05c4357903b010622dc34b872514aa4afcb88417180961e545fe8035185e2494005800313ca29146968ff71c8a02e44078ae08073007c02a938d03ea1e543b1803902e2003c49e8ed926520154190949a839f01040058003001e073a0fac0390377003c6a0403980aa21a43c6922d007105c600784a1048624f2057c2cb116e40aa00fc243003e010400790210016029c01a825b0bea000c0578725117640acb71888f01723dd4b888ab3156e274c78988f701ce19fc34b8ec1127a128415140e78aaa22ec87e82e6815f003c8108041006a002c0b382cb2986213c49e954109422ad470d8cb30386526a00fc243001e408405780b900ea002c053803504b617d40018041219e37fc5598ab1156a2adc4e98d7713ee32cc78988f7057658bc8838b95158e007c586861921021b348fe8b7a803f01d405780b9006a002c0018dff156635dcb178ab912ae274c00f8725014e4b743c9961521ce1fca057c01f0e4a002c05385f5001e000c1948ad92b02295445a8041039e015200fc00b003e029e0738420803f00d400f86170c3a4a2c5ca8ba3171e090cb8681fb173d007e03a85f5006a003c0058003113202bc44580a701b60e749168ad916222c6442780b50102127c8298207003e2e54196970d05aa2e3a00fc84f006a007c6018bbb18b2305c7a69222803f386c427803504b6003c005800302e25ddc0db801f04ce2f0457b8c1d007e04444c689871ada38146a58247049243c48a781f505ea00b200fc1b70fba24940e18a7d14f62a0c52b8d7714d23c4c00f914f1eb628f46704171806a22645d88c0718122fec3ee96d70add029e03a803504b617d4005800301720f6405388690376213c0b840a7801600d412d85f507b202e403a8003014e2c4413e884f02e22e545d1827f2e1905c6b17972f144a301c0b88c08814f002c01a825b0bea0f64007825d0676029a12ec0b900ea00d412d85f5109e0adc756953504ba2e540fd970c85ab2e5cb4f856e856f00d412d85f50016000c44c8a2d1aee276455988f70f9615ba057c0af01920adc9e88b40856f02bc03a803504b617d4007800b000602e406a8b951746090c4d083d9037609fe0fd8b8e848709f40ad41fb909624943ee884f1ef605c453d41bb97462e540058003017201d401a800f1132562c43492dd11fa213c4d08b97113a1f7451981bb0add02be03a80351132453c6bb8ab3015e562c43488fd109e33442b740af968201d401a914f145a27640058003113202e4b0a90690add02a6002929c806b090c1ce80b9001e02bc626800b000630040548bb903f603fc13f8c27056e274c4f78b6500aa2accc44804120423fdc650912d295a40e440788b50e4a4c8c01a88a7152109fe0079021113215bc121839d0172003c0548bb9180202bc62681fb071a09fc624935b2b3109fe121839d01720b5402a800f001662240578c4d03f603fc054804917723004001827f0d96269c10382fb1896478462342fb8c621c947c688b529110b560058003001e02a45dc8c01015e313418081fb071a5abc81840af801e02ba13ec33b00aa0e741a54243801e090c0578c4c8487003c623804104fa309c0058003180210ac81081fb01522ee41c68ae710960c0486c8243310616747b694ad166e25ac16a89ef14fa47ac5b38b6f1e7216f45888c1485ab09f400790210082002c0018c010856309c12188f5043a015481c80a91772311c8f08c4b109652b4357845d101e07ec07f89d31f720ada121c0a9001e43646008bb90016000c020830104fa309c215902103f60e3407f8ab3157226c44e98957056e119c1f983651cfe07c4121820719fa414c199959284fb002c001800f18020104215902103f602a45dc838d15ce311c13e8c490ed6361416a8c4d21320c04ba38ab3156a2ae475c8cb312ae2a84be3885d08da47ac5b7858f035625aa16ac00f067602b431d8ce484fb003c623800b00063004020842b01522ee40fd80ff02b61c3462686cb04fa269c8f08207189618c46ac81851f1a24f445a86d084fb003c0ad8c4d188e002c0018c01008210ac0548bb91ab22d0449e88b504f9088e1948b190b7e4a520b8c005261902a60078171015105de00788b282e30c2ca1b40a9801e02a4057c33b286d02a6054800b000601040078c0108564084a568ab31d72426405793a9091902be054800f184e07ec07f800b31120adc4e98ab300824084a5640a9801e309c0fd80ff0016000c02080a900aa08740b88ab313a60adc916917a8153003c61380410016000c600842b20421e540fd80ff0676313405482cb225a01d455989d3056e0e9c66586171e06364406484c9192102a619d88c3001e) (ReplayFast.packedGroup 6 0x15419d8168811f230cb9e800b000600d400f80b9011e016401d800f024e134c0518c0718061da402090cf2a55028e461982f2f99023e6028ba1305e30aa027c01f0076386400f80590076013c02a808f015a003ca6a408f809e015402c801f006a003c0058003109e4ca4020893d0146023c3188d591afe0dfc05c90cf1b560b4cb57821325ce2e3a047c0a3001e013c49e801f0016015402c803b01860e74194808f149a335c0a740a3808200ec02c801f001e002c08a8c632b9a51a2046c61d172d013e005804f0172585402c82cb00ea00ec00f833b2e0e213c01a800f0082408486796230d6a36ac169945b023a1d9c109815d148a2e3c5d9867f28c1013e02c82cb0676007c007800b009e23f4020945b00b20b2c03a804f11fa00ec00f833b2e0e05c2027c39d00b20b2c01d801f06765c1c4278035001e002c0018d7f1ab2185c0278041204240e43718efd08ba10aca2d952b15662ae42ca8eb912ae058474581eb172d00ee02c801f006a002c001808d180a31545d0803b29a64b745de844118c2213c631892531325dc201dc01f011a2e8496e839d003e315400790d3003e2ef402c8c61180a00d4007833b0076213c63180a32ee502360b5808d00e905ae02c801f001e002c165804120424b7402a90d303320dfc1ce80b9219e05acb5795dd104609b2046c08d25ba191c6bf8db311fa1d8c3cc817180b2213c1ce8657003e00d4007800b00821ad4a8e8ab31d721d0439f8207099233f45b6959b03421b9c8c880f70445028e1e381ea811b4b7432b8059011a2ec45dd8bbf01462f043ee8035124a016442780b90016000c212889904da15ba051c33b0315023600590cf2c2a02e432b8059003e32f44ea8cc90316230c19d850504ea3b0a03bd8411805017e6ec88f480b3028c00f805f00b24b7403b816b00b2017c96e961500ee007c007800b06763b8447e8041219e0234a56416b80aa030e007821d2042047203bc05f0c8e4b7402c801f001e002c00180a3012e01dc19d8055008240840c588bb1fce1b942e886d126e217bc3fd955f02d62acc4e980c32da105ae3cc800b00063fe47bb86af101e61d48c840c3912a5e52051c05f25ba007c007839d29c222d4869407780b2017c323809725ba01dc45a88bb0315025eb888f8f09c24134681407780be191c37284f125ba003c7f386d10bde2c6403b80a3012e61bc03081ba8147002c9a7924080ef002c05c805900be4b74b0a80490c8e007c01a800f1dc21a5c47e88a500ea01048678a2b0d6a516c03b84c92a3a09cc5598bc117763ae4550405f80b2007c051833b116a017c18586e50f4a53840c28d5d2036020202fc00b01463b8402088fd116a0cec02c801f006a003c0b483291fce05c4a8e8ab71e26017c6028c1918561864560405f806a007c051816b00b20cec77088fd02d2002c02083b3116a0ca47f381712a3a2acc6bb81c3156e3c4c025881902c22e5caed8c11182e187402f92e5060e030c103867f06662db42e890bd010200dcacd932511465d8c1eb41c380820cecb868517185e1f0c30e8e1c82e322d4357903b2ace1b449024161903254745598ab702c23c4c0b841698016000c020801f006a003c05c90cf161a52b45598ab5156e2ae44e98cb31e26255c47b8cdb10321dbc0b48b0902e316345cc4169806a003c005800304b61afc3608b1b288a2b7c5cc90a902d105ae005800301463b8402088fd0676016400f8035001e214405c9615219e0474586807705c251b40f6833c8147003c8108055001e05c410e80a30016000c02c801f006a01040e183b329923d3c58f866d2e7a185ca8e953f017205ac55b80751e261f0c8288ac082e3028c00f8d59211e0ecc05687a48147015402c801f001e23f449e8171014605dc05640a3808223f402a8059001e073c05181d70171073e02a88fd0082003c10e893d00b2070c0b894c90c2e073c5598d770cde075e02a88fd001e24f402c81c302e21664a6441cf803e002c00191191ff223d46028bfd17f6300c21184d30ed20bdc6b741c380aa003c10e801f00b20474bc6818b839e015208ec0410016433cb0a811c811b3af404641718082002c00f800f06fe0ecc1ce80ad219e087408ed79f011902be1a290b68107031432583b51bd6003c2b9800b037e149c8df835326a217ca02cc01f0106016405740d796160ab4a7640af876a003c32594c88107003c04182a70505020e1da8083015e3e5c98940af803e003c49e93ac8107016400fc00b014e007a01cc00b000609c4247809d07964fcc1f99711069d007e01c801f01060cec42788b50239020e00f8039067600d4005800301060394604970d15ee1c340db8c1d0c4e0c2c3188267178200fc057807501ae31ac020977b0d6a0bd434c8ef3131619fc930411d8c620c2c19d870d2dc62d040c2954f09de020206bc631015e01d417d88b52056081c05c8511008102be16588b70d2e2a44b7183268107007c01c833b00160c2c31880a70e1a020c17d8725116a40ac447954f0ea23c1a041c00b000600e4041804111fa007c185833b014e1c3470d8035001e0b2c03a86b5015e29f453c8a0d1a5a58847228b4117622fec46885c1250212dca728b94815f386c0e185c70b8221746aa87dd301d020e00f803906160cec00580a70e1a386c31888c3006a003c00196511dc2)) (q (ReplayFast.packedGroup 6 0x15400f84fd0012007401c808f00c2028c1948071109e02b4462888f01b630a470d8faa8147018400f85c100160074053803909fa00d4047800f02aa4e3ca5c8009004e000c05c8ff7156a2adc6598f130dee19fc05180b1801e055402a808f271e52e400f84fd001200740b38dfd247902b600e808f001e0ebc0b38d268147002c00e87251176223cb7180e72e2101c600e88bb2055018600781550521007600f800f271e0074624808f18c61704005800318aa1dec03080552732087c027884f18c2010405c87dd13c1018600e95a48073003c31884df00aa0074ad2800f0c6201041d78d5911fa137c6ae8027011e007c27e800b0006029c9458d2700e202e40c280f5086e3fdc063843d0e9a13bc3a88ab1111602044ee803903de0804037817d00c2230420291390fa50186318801f09fa003c1d7800b014e023c9458071030a031c07a84ef0102349c6ae843d11161d443a68041000602e421b80271ab223f47fb8ab113ba00e40f7820100de05f49b89356804f023c00783af0016000c35780a3004e18c46ac8d5d232233a426f88fd00821ad403a9683029e4a2c21e874d09de1d243a88071111622ec3ba80b9109e201421b8ca100c22ac494089dd26e200e475240a3804e003c9c7863109be50da013c00f271e08740589038803b003c9c783af003e13f401380a3003a371426f88b12e7a5f3406281290336013413093b30619028e0138041011e5c34007938f003e028c03a81552d0601548288b9c81471cec01380a30082023cb86800f271e007c05688fd1256288c30c9436815b0104047970d001e4e3c00f903f1b8a2e7430b890d2015009e01380ff0e76023c00783af003e13f402080ad2e7a35743d2800f0e76009c07f8041015a5cf4047938f29720154051801f09fa50dc069823700ea1a0c06140d381fe1cec047801f09fa057433f80c399e6526a056c08f001e4e3c1d7801f09fa002c001939912562bf424e804f1ab21d8c17880b9185e309c21b85c1121a551a051c00f271e0ebc05181551256356481c40a38d5e003c9c783af0016015410e8d5d029e294a013c0ff001e4e3c1d7801f0016000c2fa862109a601040138423086e02e41948b6d06ee081c06485ff1aee2acc0278055043a023c007938f2972010400f8a23189a028c3b48d1c809f003c9c7804e8147023cbae8054804f007c31085f50e76023c007938f0146313401380ad2e62288c03a821d0163055402a40ad811e003c9c7801f11fa52e449381552ea601d2051c08f001e4e3c00f825b266a36dc6bb88fd2972249c55990d4811f003c1d7815b06765b440078d3f06765cf40078f310c2e34443b1938f0676015469f821d075e056c00f84fd235224d47a7808f0172088c19982071a39023e00f800f1a7e4e3c19d84fd235224d47a7800b06b207ca046c1b3167d020e11a8b9c80b3003c9cc94b880a3461447540279892007c27e800f08b61a343b780511771007e007801f00b206e432380410106023496e938f075e137c31e94b91aba01243b18027014602c45b68d6f015a081c0799587232208fca2f87c3011d02c619492dd001e18f402486471b8a4f8c23b930b09ca168c1b88d031fb22cf4a4f9592815b003c40c83af1aba1d8c5b68d6f040e03ccac391910d5e4cc2051c00f0c8e137c0dc808d2da1023e373808b0b4611c47ec9496804f003c0dc808d0c8e137c02a95a50082002c00180b9086e003c0dc864709be4e3c31e97cd00aa52e496e80271ac62064b5640278082002c00180b9086e003c0dc83af1aba1d8c32384df271e18f4be694b925ba2f04109802713aa274c6648ab30e860434264823e811b120c00740838c8e003c26f973c80b3007c608800f0c62137ca9f401f801e007c02c938f182901660078647075e003c4578d3b126e50da00fc5f5001e1bb400f83a300b206e43238b111a36346447e8041011a01d4047808301c9023e2fa86ed011a01d400786471a360e8c10c8b111a3223f4194804100aa06e4bd582230c3a0ccc0ee81e5292e39fc036847706ee032407b802b2136213c202906a811b003c32383a3001608645888d19065222c4b41814f04463fbc7f2833303ba11dc73f408380aa052c40c96d080b3003c00f86ed2a7e087c027c18f1a49007e2fa800f003e087ca9f800f0776192c3cf920f018a149c2f7401f8172003c027801f0c8e137c00781b901720154376800b00060104a5c97cd01aa2c74106401f8172013c005800304b622645d9801f172e43a42b7404f8016000c12d86ed001e3e1c1dc8219003e2e5c06a804f00ea055400494b9086e289c47a404f801e3e1c1dc8219183a002c001914f1aee2acc020890d1bfd00ee5a98664806b007c0568b98803f1864046400f806a007c007835b0105003e01a83b5001e15cc6f5864b018a5a0c026826101ae350c1ab97112ce2077a01ac04f076605dc027803b001e023c069803506761664c52403581a6016400f800b0082013c06195d7156e3c4c55a8cb315663ae46bb803b006a003c427940d02ce01d40588c19172e307460b8c112a7e171c9728fd30c3a028a058c5a501624b6c56040c3806a003c10e903b05960152056c6271821028e005800304b635ac28b84d3172e2b6c60d8c17036e0644002929d14de29c45348f1314b229ec2b68564811f003c810803b011e) (ReplayFast.packedGroup 6 0x4c64fb86b5105220ac3d681310d0a258459b81350cc9079e0f3817111a229a44fb89dd0ade036c21580e70d6a26a406987e90fce1f7407288f915662ae44ab80050f76197c13c86850cca259c1e289cd070202c4b4280a721de06dc1c6971483cf034c1ab81710fb60d9445c810d0546079c475867f01f60e0a098c82910561eb433181350262331a1c1c56f01b615c41b880e683cf15bc06d88b90ae20a8c08689a901ce0fcc46c90ad03ce0dc2157c135166d079e21587e90fce03944ee82af12be079c1c188f883cf1ebc0f3843e87072ae44ab8ab30fd203943f3842b055e259c4e68a690fba0e0c05896850276029c29990ef036e1eec1c6846b04f20c121c1c9dd07031f9c3f4896107960f343d8827904f604d45a98b370972132c4bb4371956235421b2c17127460d5a012c3572836027c35880590c7e315c62a8b9f09aa1f8c3f084d700490d7647495bf040637e2179cc0905e6301a1adc62f0bd90d5e06980b90fba023a1a5d39d03dd0d16214813507990d064128d28867f3224061838101e90cf644580eb19260d7484243098e5208bc4ff43038546345a174cb7905d23882148c30306110756148884080f7243403d41258f1e0752076c11501d9025e3178096808f0494023433b8cae1baa19bc6570dcd004e32b80128023195c00841518cae05420abc65702ad0cb632b855c8643195c2ad43118cae155a185c6570abd054e32b815285ff195c37140758cf601d217ec67500e90bee33c80748293052403a4143828601d217cc54f00e90bde34e8074827f04fc03a4145828a01d217ac69700e90b9e2a4807485cb1a6c03a42e38dc201d2170c6d700e90b5636a807485a71a4c03a42cf8aa601d2165c6df00e90aee2a28074856f155403a42a78a9a01d2151c8b700e90a4e17a869885231ca42d7407b902201ea144c84b1625095e4468256850717a417e41d580da075210bc21707b109fe08e929282c30584c12427dacfe396a04bc1bf012d040e0818a3c84eb248c6d2427382aa297a133c06b164909862d085e084bb0f941ee425ba0f6030a124c641059d091e1c984fa821f247c0874243817e0bfa092c64f0249024e8d78092805b040c016423f80da611211ec44925f508e6395845e80cf22d403342378f2e10ea11ac72727e5088e1988912843f18bc41f421d872e348a006c931001908661d58f7c812b0a4c04a42178c46023a109c6a9230d084619b828883f70e9405841f589fa4cb20f9cd83011d07b606485fc83d70164449945883d3223439482310e4e03c41be41df818e00e2001c00321c1075e001847e839f000c3c041c38006514a0ddc003113d06e600195848367000c26e419b8006187a022c0030089066600194ca831f000c188418b800661620c2c003260505de001942c82e3000cc24416b800655e20b4c00329fd059e0018fe882c3000ca28415d800652120adc00328a9055600190a6829f000ca3e414d800653aa0a5c0031dbd051e001943e827b000c64241378006511a094c0031f85049e001917e823b000c7f1411580062cc2086c0031c2d03de00183be81eb000c5e140e78006313a072c00315f5036e0018c0a81af000c49f40d3800631b2061c00317b902e60018c728163000c60f40ad80061952054c0031861029e0018ba68147000c632408f8006316a041c0030f5101c600187a280c3000c3d340598006320a02ac7251cd1013e0018b31008e3212020c0810ba22c542f740398bda17c4317902c806b14cc331402780064e945ee98a11815007e0018afb17ea31b409b81310a6900762118f592aae1f6c9fa88930471003e00185ef06a20d5425681e30406272c07883be8017000c4f840099e6e0cc400480b3029a051c00c844d06ee0df411882e31226002c8fc860e80171b9c316967880130cc40f494c506f9000e44c856f008202e4007804f27320154005801d014e00e4013808f271e007c0018437297223d45598d77010600d402080b9011e003c0279399271e52e4013800b000610dc47a8ab71e262acc6bb8055001201d400f86832c5e3b04b864035808202e4047800f009e4e649c794b9004e002c001843711ea2adc7898055001201d400e80a70072007c27e8c27185e00d44334041801e013c9cc80392e7a002403a800f009e4e6402a80610d06009c02080fb14490106005801d014e00e400f84fd00c200d402c880f15b2003c1d7804f065256049c78b190102002439286e3008201d40478faf239e132406482111a450186027800f271e4e64a1b4059801e013c9c79399286e002403a800f009e4e6402a8041011e4e3c02c814a809f0074030958b00c2002c00e80a70072007c27e804f006a023c427800900ea009c70d807100aa530c3418217293501c6005801d014e023c007938f075e127424b888b02790186027808f109e002403a800f11fa24ac02a814b0081013e007938f189600e4613800b003a029c5ce808f189a213c00f84fd0096311c03080b9009e08f46b34061803e188401380a92f6e3ab2027c00900160074053804f11822d02004c027011e003c9c7801f09fa055400494b900aa01846268071109e23c455a8cb3112a02c2038c01f09fa002401c800f271e0184613800b003a029c5ce8621011e055402a94b9004e01c474793a680c30184047800f02aa526a030c00f02aa)))) (q (q (q (ReplayFast.packedGroup 6 0xec496806311d60e9c118802102f2006442490ad083a1754441887d063e098c12a8d3d03420dd20bcc087074e00ec0b8808f0462028c08980210fb64954151817906760ba42b58769016105e649688eb0c5a12f42f581790706347c12485d70a365eea1c1c62d125a18e41d042e9807605c42b787db24aa0a8c11880030226028c054833b0d8a15ac05895d92506029a118c171074e044c010803b0fb624b447582bd00c6063492a8889054608c417490ad083a18dc2ea8267062a0d1c1a485f1098653e41b48399006e0cba1b4c019107643ea01bc791010e4e7418f88830e9e5284c568036868f0d4c1f3871f25fa0cea18ac41d068e0c543c88b590666081218acdcd2de50ba67c0803a846318b40d68ed7003220ec118823505d2216a15ec08b0b9e20e4441887d057a1e4418f41c78e4e13bc25a4113822600ea010c03b0042044e3508170804300ec3ed8315004211d41e18170804300ec18a81c1038e24e401092710162034c3ed81710226106447583690ade04942ea848910761c8c44380a30c2e18b41c143b5aea602a218ac02100761f6c275817085d755bc2d58588804300ec49c83a70fb605c4048893911160ed4a358449062a589c1db811311d6175444394a905d601841ba8635090a00821dac2a312720ed42e785b1077a26621dbc70711b212621dad3e3067607046c343b38b9e16c443e42eb862a0bac44143af85c21c6a187c2d301350ace159830f2a650e9e01d87db02e20d5c1e18417074706342b89255054615bc1e180c301b60e8c1d2c6170c5a191405492e3014d0e8e350892d0bda03141d0c26721590df632f911b0df500de01b837c873b10dc2b8403b8076023a1c1c0a90ec65d4a07dc0fb148d0c6e35a84a285ef02c407380e5015204f4898908116a5073617b81cc80b7016c53987f485970a8c1c0421d8a660bf20e6c2e500dd06be79794f51fb900ce0438fdd0125000659b89f90f76393c00084a51d1236bc3b5803282630b8c1658018824b0a8c47288e305ca32c2031c88b11c500ee1ab803b02e224bc3ed80d3035e105c4758df9063619fc65a88b90ae20a8c086888b111215bc3f487e701ce0394990805106fe0e5c061843700c610dc18d892f0fb6203c098887f13a2049427f41af82e20d5c01d87db082e15bc0518cb5117215c4086892f01a623ac6fc86a9063606bc04480873026385494c91730ec617643ce80f5020e087406141af925e23ac6fc831b0d56028c65a888b035e022c7e6876307064c840e68e76870722e42b8810d018649440838499092a03d41db81cc835f24bc4758df906361aac33f80a3196a22e42b882a3021a06bc061812d2fc506be9f183a082b7067c0a9403b82e2034c2b783570fb6036c4d4803b05460bd447483f3035e15c4215830b0146342c55889dd070617c415780750256056a1c1c56f01b615c421589a901a6028c6858ab912ae2ac44ee800307e6039c1c083710bd60e0c17d86af0b520e74319862f0c0e029c05890ef0ed20dfc0138343060d0e7635786170ade10ac06980a31a162ae44ab80e701523fbc09988490162192405381b721de11acbb5838d05e216d407a879d11010e0e2b883f302560f32185c56f01b615c421582a305ea23a41f989a901ce0d940bc838106e217ac1c182fb02564ba412580a906163672125c61509de092a1c1c57107e626a406d856f01ce1abc2d4838310761ba400c86330c0a029c1ce8ff9004e560a1cecd9721f50e0e2b780db0ae210ac4d480e705c6068c0d280a91b3a2ae44ab80c507e6036c05390ef06fe009c1a1837687030bf4abf807486e3428c7a1867105f50d962b780db05460bd447483f3135217c415782a305ea01d409581bb0ae210ac47a830b956227740ad42af854615dcaef41af85ea026a099c0d30146000c5879716825f19246d4403b935205c407387db007604cc097856f0d6a036c21988f9156227dc0d784a284f33cdc30880f1095a2cf42948048835f09e42b8412f826605c401d857101ce15bc4d487db025e09e406986b511e22ac44fb85370cbd04be099803b0ae2039c2b786b51352036c0b880d30fd21f9c3ee80e50fb60abc0518f9315662ac455b8eb913ee3c4c13c8b83035e4efc18585670b8a28744b5812f0cc106be0da81af198d0c2e3b485030e7d0abe0b8803b0ae222e4073856f0d6a26a406d80d30fd21f9c3ee80e50fb609e41b281b50616108c21a81690a1a28841578ddb17050abe073861706e20abc79b93ed02390dc62b780a90c3217149df42af86620aba185c0e70ade1ad44d4830a86cb1f6c13c86b501b603944b08b37086a0c2e09688f884f319fc04d413382e200ec2b888b901ce15bc35a80d30fd21f9c3ee80030f5a09e4099866501ce1ad44d489f7279104ce3d6856f105620a407386b51352036c0728423086a05a421f833112be1a140da866313ee291c5588b830dfa185c09984fd027a0474157cc9301d6323c79b427981a61eb40b8803b0ae204ac13c8423143109e6073856f0d6a26a43ed88f5156227dc684809a8077039c2b780db00760dc20f3c3cb07a62dcc157403b800a15bc06d842b01ce1ad44d480e501a61f9c3f4813111f22acc0f38a6913ee27740b883570fb61eec32f827904f619fc342803b0cca23a44b0849f026a0f1459b83810b1642b4058830b0275) (ReplayFast.packedGroup 6 0xcfc6fc801701a6013c06493d10146023c1bf80b10ed2040465b81051172239c2b780d700760182082c065014d040601380db071a03d419f8df924260196032857081d7029c2068571020203ac2628064820310342b8806b004e036c053838d01ea013c06493d101461f6c79f8a2f0172034c408828d0add03ae01380db014e0e3407a833f1bf20dfc2f5840d009e03249e880a30202041419480eb11120de4471822101023f9c25980d3070216242da871301ce5ac42b740eb881a15c4035837f004e036c053838d01ea013c19f8df9020204142b780650856084c054824901ce070c6ce8ab315622adc6bb8a691e261bfc2da85890a6602a406493d10146029c194816d111e020445a82a3093e034c01086c302061ee2032c0db071a03d4047856f085601940548239061d01962b780b1004e036c02780c9071a03d49e880a3020a0194023404f81b6009c075804f01ea0e340538715018a046c32482c1215a37e4adb413b91ce334c2068380809f0dfc01380db01d615bc19f8df92d0a0ca41c280c7049201bc10980a902da0454040804f05ce0a8c09d838101ae5eca1c2c3512b4217c20b6c221066503ae04780db004e0ca41bf816d015208e4151888f061e03d46939465071a03ac053430f85ea0a8c013832906fe504c025830f081a42b41c285f1044e44dc26180f105fa0de41128130870b0ca41a6838103420b9c040430f804e0ca4447837f06a20cbc47388e9018e12b465b85eb0c5a035a11cc0270162036c194837f061e031c06280a700960e3407a833f1bf208e445c840d1da638bc1a78017065e467c1b9c03302a10cfe20e96b28473036c2b785710856009c18780c5014e0e3407a80c706520dfc11c834f002e5acc19781ff01a6008403783270c5a039c35a833f02520dd4acd82ed046a0b7e001826c8253081c16f8128867f0ca49e883790146081c16fc76912a108e606d8027061e0314053838d01ea15bc194837f215a0d3413285eb0c5a039c35a81a1010208e49e883790146081c3b4895101a622d47f3423981ea15bc19480f305be0dd49e58207025200643b489510472034a16fc373256211520d0c221034201f2132c3290bce130c1938b45044206861bc826503420b7c22a430f86520dfca8a835105821034856841f1bf244a42f685f1014e130c1c680f5044e2d1407898ad02a602ca0b6c56f01b6009c1bf85f5008e013c09e8f810309013e2fa832900563c0c211842b0ae222e420680311df646341a8834f203205b404e817b27a2005c00140478ade17d404780db06fe0a8c17a8047018e0314053838d01ea013c68b80b900c215c41c0842b0a665f9c0698017054e42b2030c0c705ea0a8c2069677061e239c197806f0af6130c9fd82fc809f031417a82a3015a059c89b838100ea59dc546809a808f0bd4151802706520dfc1a885ed0be2103485691370b0a0bf4471870b06c9009e1bf8027018a0cfca0980471f020e9c02783b51bf217c489b81d7070a036c06180a90ae20edc212856f07663c0ca148060876f009c0648f8113520ecc2b743b5883a19aa1c2c38500150ece1bf8027074e0cfc7c09413008e03140058385011e030c07381c3015202c46de8ab113ba15c41a99257237e19ac44697111bf2239c2f888e901ae21ac43084a90fee1d64099435387e642b47bc86a9025617c4261971106a607fc05943a7881a49f2033d413008e03144198ee10e4a019c15683a6870b0e144e0433f867e322c06d42e985ea0a8c7c0968501ae059c9d085852cbd090620b82e911d106c60d88b5a845b17b42f8870b0aee0bf203dc76f00f505be17a86ed0d5e05bc20b80d6827f49a46a982a305ea0aec09f8cb1080e106c47a88f31b3a1abc17e82fb0aee0a9c97485f12a6e092c1d9413fa4d204fc47a419d8982090209fcd5305ea0a8c47492690d5e1aec17e82fb027e08b41d982a305ea0bec17e82bb24d23dc489b8a8b0bd617c4319819d231a4ba41259550876751b49088c2c845b0bd400b816d074d04fe17a82a311d20bec17e92690766005c3ff82cf056e1efc09f816d02862a3400c85f10072146429294ad045a1d7a1d9c53324d25544796944528da5f9c61642bb85ea49a406b8d7902df0a8c47188e7058a0bf417d8cd302dd067617a82a3084649a415d88f50d5e0bf417d819d29020e9e89b85f085770bd409b84ab088a3b3423e82bb015a05f42cb42bb85ea0a8c09882fd0576165a02fc67f05ea1ad402f9094870723f4718815486af15c406980210f6a0394039801f07ee0f32197d711272a020218fc88d0e5a1cac71c42eb911601d417e819f1da90ba600380f5070e5b8c0539267061905c60b885f885c324bc23a928508b223ac7e48a408557243467f42918d5e0bf2131c17d1961095617082fc84631b0435f88ef10ba0aac8a883c1052105e615382fc82e324e4658841b080e32dcc1d85d5250a2904b4484ea8233051403a41138c5e44aca0784e91e5a0124295857f0b461772031cab114d2104a030c2a300e9008601083568077185c31683b480431f6c01d83a70042044c118817102f2173c045892d00c623ac68b809b215a1074acd8119065e0c7c030961b05d6220a08cc5cf01160e641ba837704aa4a64b0d8253023109561cc85cf04aa09341d98119a26a1c7c38c811907cd05e63ed811302e2)) (q (ReplayFast.packedGroup 6 0x15b437f8f5b0acd032e1118f2f231a0514211832d05fe33046c8401f80e613f42b7884b01ce036c05381b701ca009c04d88e90ae20a8c086842b003e02a408a8d9d15662adc55c81911aee3c4c4ab856d1eb61bfc87782a908d9007e06d856f0ae210ac44480d3004203940d6862f0146000caeb85ed09e241ac4fa97e515622adc05a81d3053e0fdc4ee8a690a6a007c1ab80cb12d101ce069856f01ce036c05381b7004e01cc1f9840d215a15c4400842b21de27d44f580a31a5a35441854073823a02c4053808f00e602a4056810b1baa32da085c56f01ce04cc06d81b7006a009c04d830b0ae203fc6a885ed01922acc05a93d11316387c07a4073811e00d41948073100632dc06381df06aa0d4400a923a80e700d408e80b10ade039c06d80a7036e009c04d88e90ae204342158073016a042c07a803f1ae60442085c0b50ade034c194823b073204a41ba8379065e566c17680c9046a042c77a95d680e702c42b78021065257ac2f8835501ea12dc0f887831b5a1ce201ac0351f0201cc01a86a1024e1904278812d02d3107420f8248825b0054b888017018e0d541a881ff01ed049e05380731dc200d40b4856f0d4222d406180b1025a031c00b840d215a05ac054812701aa3c0c0c1c2a7070105ae31686e5064d04b6058856f0d4212f4054812701aa3c0c8a685f10e1644dc17e4035806a01cc06cc0d71dc1010e7f386d106a900d603988b51dc21eac06180db004e05cc3fb80e70ade05a409680c501b219fc17a8df90d56237c15692e10d6a0a7c07a8ab315622adc4e98d7713ba27dc789937f006a15c40b58725106649643e78271056a0f4c0a581830f1e010a0c1d137281e0bda01ac8b506560a2c11f98c7025600d49b940d9818a039c061809b2bbe23a4894857104420fcc05481c3239208345598ab1156e2ae406c89d31aee2774789895706be3de41e5846908ce07640da82a105ee060a096c1690ade01cc0b980e70fee030c06d8027014e04b40cd42278fee08cc77088df1bf20cacb33814b02f606e20cdc0c3116a026caef88e90ae20fcc87789ed13d6277469683cd25c204ac153807480e701cc2b7400f8c5e003c68240738042034c06180db0862089c06180db00e606341818571074a1a8c65b83a280e7030c06d80e700e604b633f82f525c21ad4096400f9b2e003a039c0e701a6008404780c301b6039401382390152070c6c48e9b014e2acc55889d31aee27dc534824b111222e4151819b2d0a15c48fe85fb01623664883807309924744099424b81b6030c0738239015236240539393049621ac43096850152023c058813304a703142f8902d09523982125c0d301b6030c073823901523a6c55889dd156635dc4e98d89014e03140e18431011e0394013809b2bbe23a42b8856104420fcc6cc80b1027a3de41e581332262076413b8b53061508e612980e701a6030c06d8431004203940139415014e06dc11c88b9054604342b88ff915662ac455b8ab913a629a4789895706c2034423480c907ea0fdc30780730c2e10fc2b14239a82a039c061843101a608e447a92e11a1606ec17d80a321f2341489b824b0be1094e07380d30186036c218802101ca009c35788f515662ac455c89d313ee29a44ab825311720a8c2b882ff282a029c0db80d121de11b41fa83f71f4a2ce43dc83c50cc9094e06180db08621abc47a80e7011e009c9c9823901520bfc7f78d89014e0314b4285f1016244dc0998075033e0064129886b1c125ff2129c09b06c908e655c89570042034ca0a80a7036e11a41f988e92d0223fc65b81df108a0b7a113c7c104d903ce1948377279603cc00c807d064e02042f386091b1d07d63b18dcd03e908960358329044e17c426180f1168a02cca9d8152834309649b9416d86520d340d08265010212cc2c4887510f63262082c8e7008f32dc06b4027808e009c08240ff88563c0a071c0ad0bd9009e07f86a902da009c194837f0e2a031408d822503fe17c426180e3016605d4090825104850896023800b071e224c5dd4221898a391a0b6cf81008e05b41c88eec82db040402341059dda0e44080c893173d03fe023802706520dfc856811b06a20d3c063806f040610b2075c0c7196d011e013832906fe036c02389a9009e029c1c680f5067e03ac013837f01b6011c4d4804f014e0e3407a833f00d6092407f80652a2a1a8447e832903320c0c68b85d51002099c1f3862d0bce1c7c1a385a90b1103fe35088fd11d632dc0cc406593521a842c083270c5a02a4058804f014e23f4770808f069a17c42c288e3033215bc151831500061b1405187692505013e3508715023619142c083272159011e013832906fe013c06480650e2a046c160804701bb2d641bc404780ca0314013811b0e2a0b046fc91290152107c856803101fe013c064832906b208ecb4281ff072a17c44ed84c31302028405980dd0302054c023406581b6009c194837f014e0e3407a833f00ca03ae856806f018e0d42032c37f004e036c053838d01ea0cfc6fc832901d60d441c2840d00c903ae035837f004e036c053838d01ea0cfc6fc804f01924f4419480eb069e005c0ff83270202084c12481c3020a484c475837706f2035cacd822504a609342e98f3a820b01ac00b80d3014632dc02c80b910220c1c2b74101804e036c053838d01ea) (ReplayFast.packedGroup 6 0x46c0c2801f054622e400180270062038e0c580db91422a4c696814f00c305bc0bb401f806a0ca447388e900c20ea400f406191d2239c01a811b00c2038c07580d680c3053c0018027006a046c0c28031031622845498d2d01b601840bbcc0717fa47cc6044061806a036c001802702360614018818b11422a4c6968a9b196601840b7c16f185a30bc9608be682df1b148c491192ac247cc5f9406191d200c453a87db065201840b7902d0be20204b71953719a230b46178c2b030e2ed20b7c015233e05440438fb50125036e0018027023606144748031031622845498d2d14ea239c19480db02de40b42f893fb0702020417d857b25b202242ac416f9ba20bf403a819f16e1036e474803114ea239c030808301b640b42f893fb01020bf45459161231a3a74211955081b723a40188a7511ce00548cf80db0446097415c82fd0e162a3206dc2f904a900d60a780db006a05dcaec81851172433c151888b1112002c0018027024e0f0c65b88011006031c47692570be20d5425480f7049e097c3ae8073152634b46538acd23125b3c66d4127831622845498d2d02de049a0bbc03501b6002c001802711d2345c53a8f81029e062c0c288a1152634b465381272c421abc0b782fd151605dc867818f033723dc5f94177824e0cacacf8177031f4844b5c8bd882ef2e949008bda82df1b14b104127985a2f3c6178431242100d606d800b0006009c09e8035111622e415190cf024e14f42c98167914205665498d2d02674fd4094cd532312309a093c0ad013217b45f08c53175630d45fc80b5139d00d6001803527e9042e44994b0806b036c47488e701ae32dc06380e310c221ac401813d0006009c0b38253226e40b40608073002a00d45498d2d02060a44aeb40db8006009ca0a80db097a18b40af85eb0316042c45c954f0952131c2be92bd26861abc0c781119142224c5cf862b182d042ea0a862d0bd6085447440db80065054005802701b622e4151814f0133047406090cf1aa61ad45598ab1156e05dc4c589d313ee3c4c00d889309462e7c60b8bd500ee2fb434080991ea20344234846d16e60b3459b4109823a01cc5498d2d029e040e8678d531e562b3206dc003282a047401388e711d2035c00f8cb71002200c4358861226e131c00a884501824fd401a90cf00e62a4c69695d71aa60a42039d87d114100d61ed811902561ad49698ab113ee0014332401f8be217ac063862d008d000e01380db006a000c770801f07e6103485688df00e642b477088df025e029c10980a9081a15c420f841d07e615bc07d824901cd03ee21595831b3901ce45a8ee10ade01cc0b980d92bb202a405c80b1014e40ac0519731054e0e0411640d9916a0ca434484bc80e715c42b7842b116a039c03980a9016240ac6db80a280e7039c2b788b5065250547f386d10be2029c89b90ef037659aa00fc003003e01cc35086410d46005a039c0350236029c06d80e7036e007c00188b51dc215bc06b87f711d208cc33f82f50d561ad4004811500e50026194862f1fce1b44acb80f109ca0024059815b0c1d007e01a8003116a0ca406d8027003e036435088e9002e1ffc3fe80c706aa0d441cc82050197005499c401f8162046c05388b502e61fdc073811d0ade23a40db867f05ea37e435a96b30df603d45248a45007e262c69681111aa223d405a857108462192001c0db0042007c35080e7006a37e420e800301725acc0e780f506020bd406986510add000e00f86a101ce036c01a8df9083a046c05381b701a60bd433f856f0d6a032c27e80030152045468986fb06fa292452285390a6e35dc6968faf1ea60b5c0844003804e00d4194801f0cfe1a8417a8df9083a023c08d96b301ea039c06d80a7036e15bc35a80cb10960a7c07d85710006003c0d640038ade10ac35a81b701a6008407280a300063d4c6c289f52fca2adc1fb8f130f1503ee01a8329003e19fc35082f51bf2107408d80e701b6029c0db856f0d6a032c31788b912a60844007872f000613849df85b504f1032e073811d00e703ec37d401f803e3e0406d8035003e01cc065840d0ae2008406980db0ade1f0414640ff83fe56fa065c56f0f82008406980cb011e15bc3e080d3017222e453a806101ea5dc48f08a7b084629a4b4d918c80c322e41948399067e56fc0ff8351065e0f6c019815100c101ce053801f0042034c01a80db004e24b468b818d060615bc2b8842b00620fcc856841d11ae175413386370c2e18b405880a9231203fc6c88ab11572133c2668a6912ae040c23387b705e23c8a018cd1706520f0c4018cb71002031c47683552bd60ffa00fc0d3006a039c00f8715018a00c41cd811b22520b04856808f0152070c11080b1027a01cc05c818b01bb0aac2b74073811e15c407380350652036c400856f02660d9407f80c927a2037200fc0e701b6009c053801f00e6007c01080d301b615bc06b87c111ce22e4065c28d0ae101ce206856f0ae20fcc05c87c121de27ac6968e450d6a05ba00fc0a701ce036c013856f00e6007c1f9840d215a15c4109842b21de5bdc054401f80e6023c27e856f1096039c06d80a7036e034c01a832901ca007c4018cb710020564063835506a20e6407a8205013a005401c80a9038604540858571117249d447f886f0195042e88c8ab3156a2adc6bb82b11e26))) (q (q (ReplayFast.packedGroup 6 0x4fd44508d2f2ed1004e00f8df9006a3b8435486ab05ea1a84001802701ae004c062811b076a164c02680230082503c31984c700d603a48af4041a19e04f40b34023916a0cac7db828b047e024c676815106220682009c0351dc2007c35080d71bf21ffc11988b50d560bd4011801300820ca41aa8a551fce0ad407880b300d201560ad81530c2a022402a4069865222d4049822309b60682020c01f006a008c00986a10d56047477080d71bf20bd433f8003004e05fc0bb90cf2e2201ac0438181018201040398a93153a2a7c6968ca7131e3c4c4ab8d530036308c6078c5f17562f846348bf90efe3c5c28f821b0d66111c59b4041ae2220cc2778256802737e43ff8233116a1aa435080ad0bde010472991370026549cad98cc2804700d400f8df90ffe08cc45a80810e563b3c00f803500d237e43ff82330102127c2f286a1023a3b8406b82f50cfe000c01382270046433c0398a93153a34b4653898f1e26006c05a81611aa63f0437d40b5a19e314c5ce8bd317d661dc624859d09a101a66fc86ab1dc21a8406b87ff0466020403580890e5617a408e884b116a1eac17a867f0006009c034815700260ca465c807309f22a5425a89f707a9004e35082f505fe37e43558ee101ae01ac0e8822701f2114400981a680d71cac45a82591c8249642a88285003101a608e8c53182a30046138b9d188e1dfc9b486c51a262a4c6a592db106100d600f86a90d5637e417a86a10cfe000c0138035018a046c1da859300d2503c263806b018202d400590cd038902d68678a931a5a354c0a7406b91720cac2088373047d01a62c9813d11422a5454989f71a5a01a4867813280d322e411f88650256108c0948c5302ae198201ac01f1bf21aa417a86a10cfe000c013811d00d60d64b59859311422a7478980351ca6030403483d112a604b2034c109018100d6013801f0d4204740018df900d65acc2c988a1152634b419483590d560bd433f80690bde0d5405682010bea04b445c8953047e00cc05a8034825b2a7c4ab8a9d131e2a4c6968593023a03042b4812d1846303c5d58bf91e2e1adc3598028825b2a544fb831a816b0ca41aa82011172254c11f886500661c9cae88423089a4f5430a86af011a354c11a408d91ea314a034c003004e007c350811d1bf201acb59859311422a744c78a931a5a0bd433f80b500d202346cb80eb025a08849fa412d98a630546008f2b02de23ca075c8890bca0ca435582f5042205ec040834f09621834308940506da054477d408d80d6009c00f86a1023a000c6fc96b30b26228454e898f00360a7c17a867f12a603ac9fa812d153a3c4c5498d2d023a354c35a90c3042a576c5ca8be321020232096cc53042a3002075c01f05ea1a840ef814e80d3009c08e80030b2622845498d4b15363324075812d112601a2075c0b5004e0474001859311422a744c78f13152634b41948d97111e22e4075815701da383c084c89300ed03ae6298c15180205bc094406b803e1aa403580eb0bc6082426340eb80d6007c35086a91bf20bd4001802701d605fc0bb971103fa04220bbc355040205da0fec1c7064202242d48ed082ff1aa46fc821102fd03ae0138003003e1a8417a811d024e01ac6fc85e501d60424011c04b1b2e553c2779711010208040a58791004503ae00f802700061a8417a811d024e60040258df90cfe22e419582b302f603ac0fe80732d3a2a4c1928d2d018205849698235981e3c5c5d541618d6a4fd2093c18b029e228454d8a93196634b4b1086b521a2497c5e9859111e501ae00f86a10d56074408e86a91bf20bd433f8003004e0bfc0358161024e17a4263801501f212a40bf84510026069c41d81f102ae39843b181011e2e002a0bbc17706a907c66298099180105fe195841102ef080c0dc4127804e000c00f867f0d420bd40b080ad0bde02d409388b901d5058608e807315362a4c54e8cc91a963c4c096815706c603b20abc6b10d6a30d2096cf2b0919049e449816081d70cac065cd97111d01ae0a78127001501a660b8c29268e315200fc01f116a23a43fb8017018e01ac77080d700d20ca41aa83510732032c9334069803e22d44748ee10fee035c7c08017018e12f4034806b0006009c09685ed0be24ce438b870b1c1244dc0bf82fd1e42062c0c288a1152634b40ab8087052a60ac4078893231d00d60a8872e803f053c01a817701d6007c15188b90006009c0f881de84431ad4aeb41f1823604740fa88a103ea046c08e8a9d131e006c0f8800a83eb1d8c2c98ffb073202ec0fa8c1883e32a4c6968a9b1ada369c08d88890652085405a95eb06aa07c40608d510ad22fc45c98be505262e3210aca9d131e2a4c69682152bae23d421195db27ae05ba10aca931a5a1bbc54e898f15363814425811d0d5e1ad48ec86c918962e745f5845d101e3cac4158aed177209fc793847883bf046c08e8003004e062c4508a931a5a5e3c005818f831e04fc35a8d512ad255841558bf2831f2fac868845c82ef03ac00f88b9006a046c0018027006212f4316818b018e3b5c2f581cb02ee061e38d86af27ea04460a681871566369c0884187a23242e447841778afa0982075c01f054622e401a8003004e03ac9fa811b030a05dc5598da7114201cc3b180bb0b2505deabe812882df10ac5f58baf172606dc12340eb806a) (ReplayFast.packedGroup 6 0x62c0c2806d1141003e00490ad0d52003c25e862d0686365c2f5888f11a60a0a007c009215a1aa40c5840d219e0fcc0018027030a22845498a9f194e255c00782a3002a01041c0813b069a0d0c6cb80130e160b9c12d82fb01020d7ca408207010e0d2a00ac2a30d5217c4116904480270a8c85686a9081a0d34020838102761c2c17382fb0102520400a80872739003e0c280e28013002400981bf0a7a003c0628355013a192408d8ee10006009c00f80190d420bd46fc86ab0d52236c06b82010bde008c2608035254e010c4e580b302b6054c30981930245010e16c88a1152634b46538129286100d63c781168013009c00180190d42003c45a8035065232e46fc96b300c22a747898a931a5a2a544fb8ee111b608cc35582f50cfe004c00480bb01f21b14024865f101e14cc3e982b5008500d600780191dc20bd4350867f0006035c11390cf1126311c62f80db1aa500660078017018e22d447487f71dc2004c00c80d680235fb437c400f8026000c00780c5023619240df80190a7a01fc04e80110cfe0bd46fc82010bde130400f8035139634140a792a7021500d69fa80db0251007e211918d219d004600796850025003e009800f0032004417a8df9003e18bc2f784c12e220d540bb820101e2340c30780b309ca067c19b401f802237e417a867f0026003c00c8003016a5acc07c8115000a224c623944500ee0df2008c00f00260d6c009800f003e00640018027002200d444488b924ae17b42f885190a4a130404d95eb27ea01ac0238d2f00c101ae74e90130eba203c1b7812b00922ac44fb800511265114332404999a223c435a8c26806b004c00780190022007c001802711d223fcb408803006a0ca41aa83510732499c5ac81e30eb6018406093f511262a4c0ab9483155900d62f685f109821464b88835506a203dc0ff824f0ebe3a3200fc01901ae239c475888b1ee217c41aa84c51ead0046009800f0032000c01382a311ce23a400885ed0be2035c435886109821464b888355003a05140a181ff03ba1d7c03093f511262a4c62b95692896315200ec07521460bea00cc6a10c8217b2007c0130006009c063801f042601bc007801d05ea17a400c96b3009200d40498061152634b403588b9008e053a035c0270006003c00980c7003e084c03780192d6600742f48049006a024c0308a931a5a0ca417a888f01d6022201ac62f006a01c48894019803a0bd433f8013001e031c00f821300de000c013806b3002024c00c8889111622e4468808b00c22a4c6968ca7020650c2045c09304061e7418c82c7253221fc80e808a8033004c007801f003a19fc17a806b000600640a78093008e036e55889f71126128c35a8c46811718bc040829d09c2022c0439341066e184a049cd9703590066c0080c7042601bc317832b042205ec077814b01021e74270821f0b9a00647de860c80d7004c063821300de000c0a780c10d6a102a01ac62f09d2044c6cb879727b90076009800f018e007c109806f0c5e000c013806b225613c402084c104025c440088889006a5acc00e81ad00c22a4c6968089808e4fd2030d2a71142016e44981f2808f0884ab18c4a803b075400e84e91d3d00d6063800f0022004c00f912b09825c44109806f0c5e13c4100806b0082000c7b2814b003a32dc3ce8319058e079414082690a46147444091750c19007606b814f018223ac35a82b903d6081ca50401191ce011c474400f818e004c00f821300de18bc00186a102be44ac27884c104025c441a781d5006a004402d8ed720f20064115828103de528400788e9057e0bbc1b6801d0c1d016e0af80270006004c35093f50c5e13c416d90cf00b254dcaa88ab114d200144498c5717aa3154bf28ccd0f761f6c1038271294223a2008c8b9050e12fc0498010806b1a84895821300de18bc15182d5008200d425f82fd21f21c847a1401f8026000c013801f022a036c02d867f05ea37e435485e90bca5acc024806101f2022407688a10ec6224c0058531188e51145f685b520e903b608a8a93153a34b46a58f1301d202ec3c784731f5d0226001801f0026016c33f82f501b637e4b5980f9022a1aa42f485e50092018401388b90422020407688a10ec6022495340ed952a2a4c54e89f71a5a3c4c07680ba81f3314c6078c5f17562f1c0ab901081db04a436284230cc204ac77d40bb984e055c07640618652000c013814f039e444c45080711526365c696888f1172018202dc0c7003e01ac06d81150006009c46180bb109632dc47482a3000a224c005814f15d62e7c6238c57288a30a45f695691a2603ec0db81911b3a0fd41be8ab10d0229a44af805b087e1ed2074d5d70252570c58d40bb81ae053c47382a300c22acc6d388a10ec6073c05d805881b7007c05ac0030137224c0a78b9f109a30a2044d389033a1734190406b9172041404d401f8026000c01386a10c8213c400f8041085e01ac01880ff039e036a036ca931a5a224ca21406b80261a843208003003e0104034d3f5028e1b144498216802b0054b888d9723790106151838106e217aa00fc0130d42190427880152e22031c45c801f049200d614384bf0126088cb2580110b960eba00fc027000622e4350818d0026190427880c704920054b88806d04020a1c25f80932a66004404585592c0e0bf402c86af085e)) (q (ReplayFast.packedGroup 6 0x107c20682a305d217c440082af003a0bf40ba92e91fde3d64090837b04a20132009c009215a1aa4000812f00065054007813d083a103401390cf00263b8406b801502b201cc45080670b2500563fe88b50d520a9c17e80751fde067c12c93ba8027002420690cf215a1aa4000812f00065054007813d018a009c009814f02522acc5588d771b4e2774450859311260ec46238c2917aa2fb48a780c906a5004e00490ad0d5200040978003282a003c09e80c50ac2107c20683f3004e0a8c17480410be22004157801d098615f417582fd033e1abca4696d3002601cc45087630b262204a24824d16a9004e8678a931a5a02347fc8b0317c202945fc400f9f0200060098009215a0004109840d07e6000c013800b1126053c5cf8c47185203ec5f640018016002400780190002010c0138013023a000c85686a9006a2a744c7801b153e255c7898a931a5a2a6c6648e05152a27746d385f5002a012c1ac840d07e6007c211804717562fe46118c7118a606dc1a280551112015c0148163073203cc11240578b6e1acc37f40558006002485686a918be1dfc2068bf90bea200419483592746223c02a8c69068200a40b1839902da089202ac35927ae01842b485f1007e00a425b85b70a29011e21180472bb6558421593d717d62e4c13e82930ad1010e194841f081a22d48858fe70da2223c0788055016500d603988a100d21d8cc278592803f2a4c54f8d2d12ae11a401a80428003002c004840d215a10740078329002a006403580270006004c08e82a300d22a7c4ab8a9d1e26263c5498d2d1536332454a8a690bea212c1ac856107e6230c00f842300da000462f8bab17f2308c6388c5318d21dfc0db8429084e0d04237896b12ca00a44e38a39147e0c1436980570d163c5a000c11d086a10cc21595db2ad255845f58b9304fa1dfc0db8dcb00f226fcaea95cd1cf200040ec8ce680db42b419482a3111e2004354806103d217c409882af05f901ae151888f10021aa4153872d1fce0bf407882e302620684a96959080d30ca4447807311425b8c393859301e24f3a00fca9515262a7454f89dd1a5a263c4ab801b08ce11a400f8043a7d22eaa00fc8f511e616740c482d10bee06dc0da846117250066009811d001e002485686a90ac210341f98003004e02b419381d3008201a45498d2d1a9601ac3d5801917f6303c5ca8c0117c62ff458d81290872027c6c59131005900665498d4b1a5a2a544fb811d0086007c0368049085600642cd8faf17cd01ae5498d4b1a5a01ac6078c0117fa04a4074809f08461402035ca931a9634b40e9811d0086007c035806d97f2308c61a8c53084e1ac4a0d809f2262133c016406b88460124074842b11de3dcc0f68be680d301cc450822f0ec6585a021ca93153e34b44ab801f02524fa423440418d520a8c01181830bd90056009811d001242b42068003004e053c0c580d711423b8454d8a93196634b4bc78015031e302485c8c0105e6043a00ac6a9054604ec9b093a08027002420f841d0492003c1948009215a1aa420683f30006009c0098173125a0c0c40085d504ce185c316804115262a7c69689572b72005402140419a2e42b42ea8801060624b4194807311420c5415e859307320d1a00ac46708d20bc40d4888711061c7c2d8833b302606940d18e64802700242068003002a56e4009401f97322e4cbd68baa803310d4219842b166e2f9c4fc91cf019e04e200ac009215a1aa40c5800f083e103400180270c5a03642f58ed70afa072c0c34013801242b40c5856107e6000c013818511422a4c54e8a9f1a5a263c4ab801b0026005400f80410032010e607918917f90066233801908d101064508a931a5a16740a7401f973246245d54019835606c200acc77231230ba009d0ad0d521034151801500320e0417380812dc655440a7400f801242b40018013003e004c004840d0006009c0078069029d00d66a980c0801f004c08e800f1dc2035c00490ad0ffa22d420690cf0d52107c1f98003004e0a9c1c082eb05fa01d42f885ed0d5e067c095857d015a09640d092d90262390413881b927821c943b18073152a2a7c4ee89570792010c00595a3306611a2009c009083e10741248009001e00640b990ad116a1aa42b0841f081a000c013818b02d6433c0c288a1152a2a4c54e89dd1a5a329c4c7819b0036004c8c48aaf006a1c946154013981e2eac0098be0806b23cc2ce9189101e20845fe8be7151209c40f34019916a42b4354840d054e0e0400a400f801242b4001800f003e003c004840d219e0fcc0018027003207c4020803500d302640054041823a22840808a931a5a354c6118275181d006601380030012103485686a9001e026c8678019100211442b0841f083a0fcc15180412dc60a6c03085f1055e007426182eb05fa05240dc813110760c4c65740618686032a020d87d023a01cc54e898f00362a7c4ab8a931a5a2a544ee90cf01820104021cc23181e09d45d5404191e611ecb1d846708d206d4230403598461dfc62f4023808217b200cc019003f084c04d4019829e04740c58127114234bc15d400f80121034856800302d2003c496830304ce18b4034401397f239b461a400f8012103486790ad0d520fcc00180270316003c009862d0bd615f40a781112aa21abc55c871b12ae06a4234800a8027) (q (ReplayFast.packedGroup 6 0x4c442d581c70bce1832030c889072e0ca402e832f1b26130c9f1900f0921016e004800108ca105c00d8155116a016c44981f3173e01840e78bbb00a601541c98c55288a228440c968e80c3002400094db082e5acc0638df9002d004600893e31dd1016e00084170236002202bc001082e031c17a801680ab22d4000846529b600f4109949f015d014e1cb832900224f8c0ca8ea1278d0046392809d14760044933404f8002110c72f404980020e7c2038443142e0cc47c58e5f12ea5aac03e8296806b0bd426082b7059617c2004c6d9006a002400d81550002224c6238bd500925fdca218ab3156a369c6598417048a062c60b8625021e4c8445087db11160e2404888e9055a2eea024c0090002010e12288b500020eb420b9321018a0c3418f803d00825c44712809d01064cf43ff87d727b64582020c8b50002413c01e82ad089d00d600095fd0013006c00481cf204a00d4020889302aa07cc530944280831b6445a8035001240940e7801b02aa224c6238bd503e62fb4450843715262abc6968c551fee354ca228725111e5c449ed82b709de020c0e38525237100d636c89c1065600d445c8009204a073c00d81550002224cbfb8c5703e62eec4508a9b15263324696963511e631542118053013a032c8fa40358592000200ec2f50002101c45a88e9002e046415b82cf0f8e0ce42558e5e8013006c02d8001006a002400e82a305ea0124011862f00822ac45348417089e23a4a9b87db000a224c3da8c568083006c0aa8fff0086437c02095c08093007417a804d006900760048035003600cc02486d9003a224c559944517aa2e7c6148d771fb5012600d8049009a19fc06d404d8002105c1d5831f116a005c06386e501be13042f840498002105c1d5831f116a00cc00d8155009204a440788ef2b8e1e5c003844f0f9e1aac3548575043220742f2938880670004109809700b9002600d8155000222e420383ab0592489440d867d065638446fc8009035e00cc0409029089e054402c953705fa224c3578bd5173e0e2c25d40478002101c0708807081e005c05588b9008e397c1f58095033a0502023c33909c63922020c437027d00d60008035007a22d4025818b0036055420b83ab0592113c33f82f51bf21aac35483170a0e080c10c826f0bca1d44aa7804115262a746968f13009204a421188ef2d56475c9d340358316006c0aa86d9006a0106449952f114100d60c5823b00360554000845b152a2a6c5498a69196634b40208fff2886010c09f86b504620a8c83b82f50069010e1398bea80832a4c6968a9b196600041d5841702aa22e4912881b0cfa0cac6fc81af006614840409029026e113c0a887db2a6e009c144401b829e006c02086a10002105c014832908ca0e5c08d899920520b0c12481848083006c00089311126226c8a586a12fee315c5ea8ecd1332143c5f6403b8076222c3508001133205f402e403b8d4200044988e3104c6238a00ec9071ffe1b14616801d17cd00de00082a305a61de201acea30db61abc10e40279d464844357842305fa54c4b89401d920e204c00e401b8036009c014c62d097a1a84000899908ca031c0be8f56804f006c00c8001229624c43508779082e266423282c30c6e07d4013802927ea241c4498c29182e402c62a402998ee31ac6178c1d2ea6318a013c32900020e5c23284f501060c24102401b8d42006c316800112623b348a594150ef22664445817d00ba073c81286d9003e009c0a688a127ea00a4549953724d62f6200fc62d0d4200044cc817d0bd60b6c26384ef2a9d006e000914b003e016400c89310d423b343bc84171332222444593210fb61b6400d837f204a55741a8805d065e18dcb898585096a13e4942849505e2381c483889318ae053c44991772c15007e00c8001229624c43508ecd0ef2105c27a888b2642073c812801b8db2006c00f849a805322849fa88931526204c788401f803e009e48393f4803f053c4508813152634b400ed09d0d79006e5fc8bf117922f9c7ea8907102600aa00cc00112621a84766914b0546049471882c52e2632c4165915a802b1abc45a82e502f1004e710839b0679003e09a81f880170d3c1018db880135c4c09b4003831602c405c808f01a6039c0e182aa800300044d4800f0012013c47e8ee1033207ec1818031215a099c00580d30ade023c00180a30ed200ea001c00f001200044d481991a2e00c4856800b00ca013c47e82670baa235c20e888900060c0c0c683290d423b8415e834706920e642f896f3098653e401b83688017000453b800a801f00040cc80011352190435088fd03ae175c14c4009800226a40cc81d7031a0c0c001800b030a29dc061856f014e15c497180a8800700040eb89a911fa18b41d0815e8003002c00490ad0d52000c0009415025e031420e840d07e6009c007813d00260ca41cd801b15262a7c6968d4b12ae006477080d7002a007c211801d02ae0ddc064809f0051007e09e812908d2308c61a8c5303524d1c8a78c6901924504c2d4019804e000c00490ad0d5200040979415001e04f4009801b1526352c696839b0652103400c8159084600740ab801f005330d488c8be6803f453c0648376803b314c2158bea80370ca403988a103b61d8c2c9983d111d0066000801307361c540078009215a1aa4a0a812f018a) (ReplayFast.packedGroup 6 0x2ba000400289310006059401b800901ea034c00380b90ade1f0435095d91d9a029c2b8800b018610dc1c384f30146007c05486c504d5002e00086a113325764001802908ca0e5c161800a800f001c0024009800a001c004400ba4ce2d6419940079a2e222c000841700061a841e18419196e200406388ed07fe0d52002c001000e001456988b50012039c2b7800d014e002c0e186b5002a06ec02b82f52bbe0adc01c400d80022b4c021400b8002001456980090ade05541648571000e030c7fb8ab313a6000c0d9843701ea0e1c65f906901520324682921501064f6a002c001082e001c00180050546004c17a8383001202e40e788e901860084069856f1026009401d80a700160cac03180268017034c00180f505ea15c4011828f0c5e02a2002c01101a6023c01080e70ade1ad400280b902aa00bc751400581ce1ad400180f5000e030c0008417196a0034444888b0ae24c840028115023a006c0d68107014500160008417000e030c00180f5196a2224445800d0ae24c84005837f000a029c21b80e70d6a03948e680a90036041c05181ad0162006400780172b5d00660008417125e0a7c0fb82771bf21ee44758a6b196e295c0638e570e71005e01f8005086e006435a80e5001e26244e88ab1002e3a9c83480d111f6128c103820f041603344078a35008a1d8425c84a6801f001435a89f714d2128c883866508261a04007401b8ed61e0c05181ad0161006641485371b9e587c3da40118002105c0038003001232d400688891116002c990837f0022053a00bc6850d021bd405b40118182242435a89c111262eec62b8bed03e62e7c1918ff721d231545598c29035a369c2c988a0801b144c00040078002001c19483970017000420b892f264240a449040078012023c00180e7017200040aa856f082e119400387c101a600bc5c488f30152108c24980490a11001e004856f0652000c000846529b6105c0aa808f039e02e445a80110146206400380550151001e000841701ce000c07a85f50d7623c45598d771d72595c89d84d52cda4c8402b8115014e00b48e74003800600040038017001a002c0258001125e105c68b8cf706d612040de81c1196e2904928400b800224bc0054017800e000c000831d125e105c1d58cf706d612045648197196e0b84000831d125e1e746fd80fd19620142009c2a3000224bc00d40078006001c00084170061001e0008003073e001a005c1c902e20d9a003c001196a222c18e892f082e4c8402e880100a1000e004856f0026002400180a3011e002c05480b90002206400380d3000a1b6c20b832908ca5acc02e8a6b14da07fc6fc8eb9156a0c9cb908b89016219040734007801202e400180a31032004c02c800b0002001c827914b11fa070c00b801d006a02fc4788ab31d721d0410380190ffa017200cc01d006a02fc17a8001209e22d424388e8802f002c00480012296070c82788fd000602e40518013073e02a4a718ab113ee128c20b83292052005a009c0090ade002405c80030146004c069808f001602a400c803301cd006600480b90186000449880190d421b147668571005e5f8a009c0090ade00240018007014602e4000881901fa002c000914b209e23f406180a9022a029c06a802b05ea0132003c03d0001000e004808f001602a407280b900021cec00380e7002608a47eb856f02aa15c4020802101a6000c3e08b8909fa08dc19a8ab10e521c9c71b93f114d2090c050842301921b6c3db8115170209ec8204041802622d48154013801215bc004808f000e004c06980e7001602a405c8033971200be5588a690549004e00980090186001c000856f02aa03f445a80e7001602a40008115014e035401782f5003a09041068570805f002c054802b1e06203c2118437008e15c2009c0090016001c0e180e7011e02e40c580b10026037406940138082001c0aa80090ade02c406180e7014e22d400480b90002113c164839d00bd002e0058001063a24bc20b83ab06d633dc5648481032e370465b888b24ae23ac1a782031b724f9c08f80fd00260b8200dc125100632dc0e68e22801700040048417001605542b7801b0042034c3e0802f00b200ec019862f0426536cb59949f017900ee004808f01ce02e4058804f1cfa06ec53d853314d21b6a017c0090036034c00580e7000215bc01d804f005e00ca027c08f017202c40c582aa8077039c000810d0d6a0bd4227401b8002006c02a80330079006ea0980010a5e006a005c62d0075001e00089310756105c00394931332222c00540098012053a008c397065200440294025861a4c840f092668037000420b83ab2be622d4372844f111e037c35486ab09de08642f291b8802f19fc00b40098db2000420b80090236016c0048001072e119419484170036055401281cf112607cc5cf8c5717760e4c4508a931a5a3a8c90894450846124c1ba804985ba4f1a012c05b001200041cb846529b60ca420b801b02aa5acc0ff889315d6311c0f997f718ae0194420804f288a30a47518ab315622adc0028d771d7229a4789805d065e37e43da802500920b9c165404f98aa315c000846503fe105cb5994db065208f414b804f00ba37e4030821306ba305c3ed971300f60e02032d3d727a20214114844b29e2564c27687612c12))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  intro h58 h90 h105 h106 h114 h123 h127
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u42 := (R u106 Z2117 106)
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
  have good : Claims4 f s2223197 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z2793,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u90 Z876 90),Z3641,(R u90 Z876 90),(R u90 Z876 90)⟩,⟨(R u90 Z1508 90),Z4094,(R u90 Z1508 90),(R u90 Z1508 90)⟩,(R Z2195 u59 59)⟩,⟨⟨(R u71 Z308 71),Z2908,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1031,Z3830,Z1031,Z1031⟩,Z1623,Z2331⟩,⟨⟨Z533,Z3266,Z533,Z533⟩,⟨Z1181,Z3936,Z1181,Z1181⟩,Z1803,Z2461⟩,⟨⟨Z686,Z3422,Z686,Z686⟩,⟨Z1380,Z4008,Z1380,Z1380⟩,(R u70 Z1947 70),Z2662⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2815,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z926,Z3696,Z926,Z926⟩,⟨Z1531,Z4111,Z1531,Z1531⟩,Z2232⟩,⟨⟨Z368,(R Z3077 u59 59),Z368,Z368⟩,⟨(R u6 Z1060 6),Z3866,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1644 1),(R u106 Z2367 106)⟩,⟨⟨Z574,Z3282,Z574,Z574⟩,⟨Z1212,Z3954,Z1212,Z1212⟩,Z1837,Z2486⟩,⟨⟨(R u71 Z729 71),Z3472,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1407,Z4026,Z1407,Z1407⟩,(R u71 Z1991 71),(R Z2694 u114 114)⟩⟩,⟨⟨⟨Z162,(R Z2853 u127 127),Z162,Z162⟩,⟨Z970,Z3756,Z970,Z970⟩,⟨Z1555,Z4137,Z1555,Z1555⟩,(R u106 Z2260 106)⟩,⟨⟨(R u90 Z459 90),(R Z3155 u127 127),(R u90 Z459 90),(R u90 Z459 90)⟩,⟨(R u70 Z1100 70),Z3900,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u106 Z1721 106),Z2392⟩,⟨⟨Z612,Z3317,Z612,Z612⟩,⟨(R u90 Z1300 90),Z3972,(R u90 Z1300 90),(R u90 Z1300 90)⟩,(R Z1878 u5 5),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z775,Z3525,Z775,Z775⟩,⟨Z1428,Z4044,Z1428,Z1428⟩,Z2028,Z2730⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2887,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z993,Z3789,Z993,Z993⟩,⟨Z1601,Z4153,Z1601,Z1601⟩,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z501,Z3204,Z501,Z501⟩,⟨(R u71 Z1146 71),Z3920,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1774,Z2421⟩,⟨⟨(R u6 Z647 6),Z3373,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1345 u25 25) u59 59),Z3990,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z1905,(R Z2646 u123 123)⟩,⟨⟨(R u65 Z826 65),Z3596,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1468,(R Z4076 u127 127),Z1468,Z1468⟩,Z2063,Z2756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2802 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z899,Z3651,Z899,Z899⟩,⟨(R u90 Z1512 90),Z4098,(R u90 Z1512 90),(R u90 Z1512 90)⟩,Z2205⟩,⟨⟨(R u71 Z312 71),(R u121 Z2939 121),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1037,Z3845,Z1037,Z1037⟩,Z1627,Z2345⟩,⟨⟨Z549,Z3270,Z549,Z549⟩,⟨Z1189,Z3940,Z1189,Z1189⟩,Z1809,Z2466⟩,⟨⟨(R u7 Z695 7),Z3433,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1384,Z4012,Z1384,Z1384⟩,Z1952,Z2666⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2820,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z933,Z3721,Z933,Z933⟩,⟨Z1537,(R Z4125 u114 114),Z1537,Z1537⟩,Z2242⟩,⟨⟨(R u65 Z396 65),Z3098,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1071 6),Z3875,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1670 65),(R u106 Z2372 106)⟩,⟨⟨Z579,Z3302,Z579,Z579⟩,⟨(R u121 (R u90 Z1246 90) 121),Z3960,(R u121 (R u90 Z1246 90) 121),(R u121 (R u90 Z1246 90) 121)⟩,Z1846,(R u121 Z2529 121)⟩,⟨⟨Z739,Z3491,Z739,Z739⟩,⟨Z1411,Z4030,Z1411,Z1411⟩,(R u71 Z1999 71),(R Z2699 u114 114)⟩⟩,⟨⟨⟨Z188,(R Z2858 u127 127),Z188,Z188⟩,⟨Z976,Z3760,Z976,Z976⟩,⟨Z1565,Z4141,Z1565,Z1565⟩,(R u106 Z2264 106)⟩,⟨⟨Z474,(R u58 Z3176 58),Z474,Z474⟩,⟨Z1110,Z3904,Z1110,Z1110⟩,Z1746,Z2396⟩,⟨⟨Z619,Z3321,Z619,Z619⟩,⟨(R u90 Z1307 90),Z3976,(R u90 Z1307 90),(R u90 Z1307 90)⟩,Z1883,Z2623⟩,⟨⟨Z784,Z3546,Z784,Z784⟩,⟨(R Z1449 u25 25),Z4063,(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2040,Z2739⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2894,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1000,Z3803,Z1000,Z1000⟩,⟨Z1610,(R Z4157 u127 127),Z1610,Z1610⟩,Z2305⟩,⟨⟨Z507,(R Z3209 u122 122),Z507,Z507⟩,⟨(R u71 Z1153 71),Z3924,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1780,(R Z2433 u127 127)⟩,⟨⟨(R u6 Z653 6),Z3380,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1351,Z3996,Z1351,Z1351⟩,(R u6 Z1915 6),Z2650⟩,⟨⟨(R u65 Z834 65),Z3613,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1476,Z4081,Z1476,Z1476⟩,(R u106 Z2161 106),Z2760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2807,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z905,Z3658,Z905,Z905⟩,⟨Z1517,Z4103,Z1517,Z1517⟩,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u58 (R u57 Z2947 57) 58),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1045,Z3854,Z1045,Z1045⟩,Z1633,Z2357⟩,⟨⟨Z553,Z3274,Z553,Z553⟩,⟨Z1194,Z3944,Z1194,Z1194⟩,Z1823,Z2477⟩,⟨⟨Z709,Z3439,Z709,Z709⟩,⟨Z1394,Z4017,Z1394,Z1394⟩,(R u7 Z1967 7),Z2680⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2829,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z942,Z3735,Z942,Z942⟩,⟨Z1541,Z4129,Z1541,Z1541⟩,(R u106 Z2252 106)⟩,⟨⟨(R u65 Z411 65),(R (R Z3102 u122 122) u123 123),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1079,Z3882,Z1079,Z1079⟩,(R u65 Z1682 65),Z2383⟩,⟨⟨Z590,Z3306,Z590,Z590⟩,⟨(R u121 Z1255 121),Z3964,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1851,(R u58 Z2552 58)⟩,⟨⟨Z751,Z3510,Z751,Z751⟩,⟨(R u90 Z1415 90),Z4035,(R u90 Z1415 90),(R u90 Z1415 90)⟩,(R u71 Z2004 71),Z2710⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2875,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z980,Z3764,Z980,Z980⟩,⟨(R Z1582 u127 127),Z4145,(R Z1582 u127 127),(R Z1582 u127 127)⟩,Z2268⟩,⟨⟨Z480,Z3187,Z480,Z480⟩,⟨(R u7 Z1120 7),Z3910,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1752,Z2404⟩,⟨⟨(R Z628 u69 69),Z3333,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R u90 Z1318 90) u122 122),Z3980,(R (R u90 Z1318 90) u122 122),(R (R u90 Z1318 90) u122 122)⟩,Z1890,Z2630⟩,⟨⟨Z791,Z3574,Z791,Z791⟩,⟨(R (R Z1453 u25 25) u61 61),Z4068,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2048,Z2748⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2900,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1004,Z3809,Z1004,Z1004⟩,⟨Z1614,(R Z4161 u127 127),Z1614,Z1614⟩,Z2316⟩,⟨⟨Z516,(R (R Z3232 u59 59) u61 61),Z516,Z516⟩,⟨Z1163,Z3928,Z1163,Z1163⟩,Z1789,Z2444⟩,⟨⟨(R u70 Z668 70),Z3386,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1360,Z4000,Z1360,Z1360⟩,(R u6 Z1923 6),Z2654⟩,⟨⟨Z845,Z3617,Z845,Z845⟩,⟨Z1480,Z4085,Z1480,Z1480⟩,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z2768⟩⟩⟩,⟨⟨⟨⟨Z35,Z2811,Z35,Z35⟩,⟨Z913,Z3668,Z913,Z913⟩,⟨Z1522,Z4107,Z1522,Z1522⟩,Z2228⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3052,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1054 u69 69),Z3861,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1637,(R u106 Z2362 106)⟩,⟨⟨Z560,Z3278,Z560,Z560⟩,⟨Z1202,Z3950,Z1202,Z1202⟩,Z1827,Z2482⟩,⟨⟨(R u71 Z721 71),Z3446,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u90 Z1403 90),Z4022,(R u90 Z1403 90),(R u90 Z1403 90)⟩,(R u7 Z1974 7),Z2690⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2838,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z950,Z3742,Z950,Z950⟩,⟨Z1549,(R Z4133 u114 114),Z1549,Z1549⟩,Z2256⟩,⟨⟨(R (R Z447 u26 26) u42 42),(R u121 Z3138 121),(R (R Z447 u26 26) u42 42),(R (R Z447 u26 26) u42 42)⟩,⟨(R u70 Z1093 70),Z3886,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1696,Z2387⟩,⟨⟨(R Z601 u5 5),Z3310,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1261 121),Z3968,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1869,(R Z2564 u49 49)⟩,⟨⟨Z760,Z3517,Z760,Z760⟩,⟨Z1419,Z4040,Z1419,Z1419⟩,Z2019,(R (R Z2725 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2882,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z987,Z3783,Z987,Z987⟩,⟨(R Z1586 u127 127),(R Z4149 u114 114),(R Z1586 u127 127),(R Z1586 u127 127)⟩,Z2278⟩,⟨⟨Z490,Z3194,Z490,Z490⟩,⟨Z1132,Z3914,Z1132,Z1132⟩,Z1768,Z2412⟩,⟨⟨Z633,Z3341,Z633,Z633⟩,⟨Z1322,Z3986,Z1322,Z1322⟩,(R Z1901 u69 69),(R Z2641 u123 123)⟩,⟨⟨(R u1 Z804 1),Z3579,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1459,Z4072,Z1459,Z1459⟩,Z2059,Z2752⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2904,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1019,Z3826,Z1019,Z1019⟩,⟨Z1618,Z4165,Z1618,Z1618⟩,(R Z2325 u105 105)⟩,⟨⟨Z524,(R Z3236 u59 59),Z524,Z524⟩,⟨Z1172,Z3932,Z1172,Z1172⟩,Z1797,Z2457⟩,⟨⟨(R u70 Z676 70),Z3408,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1372 u123 123),Z4004,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u70 Z1940 70),Z2658⟩,⟨⟨(R Z866 u26 26),Z3625,(R Z866 u26 26),(R Z866 u26 26)⟩,⟨Z1485,(R Z4089 u127 127),Z1485,Z1485⟩,Z2188,Z2782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2794,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u90 Z882 90),Z3642,(R u90 Z882 90),(R u90 Z882 90)⟩,⟨Z1509,(R Z4095 u114 114),Z1509,Z1509⟩,(R (R Z2196 u41 41) u59 59)⟩,⟨⟨(R u71 Z309 71),Z2909,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1032,Z3831,Z1032,Z1032⟩,Z1624,Z2332⟩,⟨⟨Z534,Z3267,Z534,Z534⟩,⟨Z1184,(R Z3937 u127 127),Z1184,Z1184⟩,Z1804,Z2462⟩,⟨⟨(R u7 Z688 7),Z3425,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1381,Z4009,Z1381,Z1381⟩,(R u70 Z1949 70),Z2663⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2817,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z928,Z3716,Z928,Z928⟩,⟨Z1534,(R Z4112 u127 127),Z1534,Z1534⟩,Z2233⟩,⟨⟨(R u1 Z370 1),Z3095,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1063 6),Z3868,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1647 1),(R u106 Z2368 106)⟩,⟨⟨Z575,Z3283,Z575,Z575⟩,⟨Z1213,Z3955,Z1213,Z1213⟩,Z1838,Z2487⟩,⟨⟨(R u71 Z730 71),Z3483,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1408,Z4027,Z1408,Z1408⟩,(R u71 Z1993 71),(R Z2695 u114 114)⟩⟩,⟨⟨⟨Z163,(R Z2854 u127 127),Z163,Z163⟩,⟨Z973,Z3757,Z973,Z973⟩,⟨Z1561,Z4138,Z1561,Z1561⟩,(R u106 Z2261 106)⟩,⟨⟨(R u106 Z460 106),Z3158,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u70 Z1102 70),Z3901,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u106 Z1724 106),Z2393⟩,⟨⟨Z613,Z3318,Z613,Z613⟩,⟨(R u90 Z1301 90),Z3973,(R u90 Z1301 90),(R u90 Z1301 90)⟩,Z1879,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z777,Z3531,Z777,Z777⟩,⟨Z1430,Z4045,Z1430,Z1430⟩,Z2033,Z2732⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2890,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z995,Z3791,Z995,Z995⟩,⟨Z1607,Z4154,Z1607,Z1607⟩,(R Z2300 u61 61)⟩,⟨⟨Z503,(R Z3205 u122 122),Z503,Z503⟩,⟨(R u71 Z1148 71),Z3921,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1775,(R Z2429 u127 127)⟩,⟨⟨(R u6 Z648 6),Z3375,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R Z1346 u25 25) u59 59),Z3991,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u6 Z1909 6),Z2647⟩,⟨⟨(R u65 Z828 65),Z3602,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1471,Z4077,Z1471,Z1471⟩,(R u106 Z2154 106),Z2757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2804 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z900,Z3652,Z900,Z900⟩,⟨(R u90 Z1513 90),Z4099,(R u90 Z1513 90),(R u90 Z1513 90)⟩,Z2214⟩,⟨⟨(R u71 Z313 71),(R u121 Z2941 121),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1039,Z3847,Z1039,Z1039⟩,Z1628,(R Z2354 u42 42)⟩,⟨⟨Z550,Z3271,Z550,Z550⟩,⟨Z1190,Z3941,Z1190,Z1190⟩,Z1820,Z2467⟩,⟨⟨(R u7 Z697 7),Z3434,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1385,(R Z4013 u127 127),Z1385,Z1385⟩,Z1958,Z2667⟩⟩,⟨⟨⟨Z88,Z2821,Z88,Z88⟩,⟨Z935,Z3722,Z935,Z935⟩,⟨Z1538,Z4126,Z1538,Z1538⟩,Z2243⟩,⟨⟨(R u65 Z399 65),(R (R Z3099 u122 122) u123 123),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1073 6),Z3876,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1673 65),(R u106 Z2374 106)⟩,⟨⟨Z580,Z3303,Z580,Z580⟩,⟨(R u121 (R u90 Z1249 90) 121),Z3961,(R u121 (R u90 Z1249 90) 121),(R u121 (R u90 Z1249 90) 121)⟩,Z1847,(R u121 Z2531 121)⟩,⟨⟨Z745,Z3501,Z745,Z745⟩,⟨(R u90 Z1412 90),(R Z4031 u127 127),(R u90 Z1412 90),(R u90 Z1412 90)⟩,(R u71 Z2000 71),Z2700⟩⟩,⟨⟨⟨Z189,Z2859,Z189,Z189⟩,⟨Z977,Z3761,Z977,Z977⟩,⟨Z1566,Z4142,Z1566,Z1566⟩,(R u106 Z2265 106)⟩,⟨⟨Z475,Z3178,Z475,Z475⟩,⟨(R u7 Z1113 7),Z3905,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1747,Z2398⟩,⟨⟨Z622,Z3323,Z622,Z622⟩,⟨(R u90 Z1309 90),(R Z3977 u127 127),(R u90 Z1309 90),(R u90 Z1309 90)⟩,Z1884,Z2624⟩,⟨⟨Z786,Z3547,Z786,Z786⟩,⟨(R (R Z1450 u25 25) u61 61),Z4064,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2042,Z2742⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2896,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1001,Z3805,Z1001,Z1001⟩,⟨Z1611,Z4158,Z1611,Z1611⟩,Z2306⟩,⟨⟨Z510,(R Z3210 u122 122),Z510,Z510⟩,⟨(R u71 Z1155 71),(R Z3925 u114 114),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1783,(R Z2434 u127 127)⟩,⟨⟨(R u70 Z661 70),Z3382,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1353,Z3997,Z1353,Z1353⟩,(R u6 Z1918 6),Z2651⟩,⟨⟨(R u65 Z835 65),Z3614,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1477,Z4082,Z1477,Z1477⟩,(R (R u106 (R Z2164 u105 105) 106) u122 122),Z2764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2808,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z907,Z3660,Z907,Z907⟩,⟨(R u90 Z1518 90),Z4104,(R u90 Z1518 90),(R u90 Z1518 90)⟩,(R Z2221 u123 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u58 (R u57 Z2948 57) 58),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1048,Z3858,Z1048,Z1048⟩,Z1634,Z2358⟩,⟨⟨Z554,Z3275,Z554,Z554⟩,⟨Z1196,Z3945,Z1196,Z1196⟩,Z1824,Z2478⟩,⟨⟨(R u71 Z714 71),Z3441,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1395,Z4018,Z1395,Z1395⟩,(R u7 Z1968 7),Z2681⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2833,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z945,Z3737,Z945,Z945⟩,⟨Z1543,Z4130,Z1543,Z1543⟩,(R u106 Z2253 106)⟩,⟨⟨(R Z417 u105 105),(R Z3104 u122 122),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1086 70),Z3883,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1685 65),Z2384⟩,⟨⟨Z593,Z3307,Z593,Z593⟩,⟨(R u121 Z1257 121),(R Z3965 u114 114),(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1852,(R u58 Z2559 58)⟩,⟨⟨Z752,Z3512,Z752,Z752⟩,⟨(R u90 Z1416 90),Z4036,(R u90 Z1416 90),(R u90 Z1416 90)⟩,Z2005,Z2716⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2878,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z981,Z3775,Z981,Z981⟩,⟨(R Z1583 u127 127),(R Z4146 u127 127),(R Z1583 u127 127),(R Z1583 u127 127)⟩,Z2269⟩,⟨⟨Z481,Z3188,Z481,Z481⟩,⟨(R u7 Z1122 7),Z3911,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1754,Z2408⟩,⟨⟨(R Z630 u69 69),Z3335,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R u90 Z1319 90) u122 122),Z3981,(R (R u90 Z1319 90) u122 122),(R (R u90 Z1319 90) u122 122)⟩,Z1892,Z2633⟩,⟨⟨Z792,Z3575,Z792,Z792⟩,⟨(R (R Z1454 u25 25) u61 61),Z4069,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2049,Z2749⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2901,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1009,Z3817,Z1009,Z1009⟩,⟨Z1615,Z4162,Z1615,Z1615⟩,Z2317⟩,⟨⟨Z519,(R (R Z3233 u59 59) u61 61),Z519,Z519⟩,⟨Z1167,Z3929,Z1167,Z1167⟩,Z1794,Z2446⟩,⟨⟨(R u70 Z670 70),Z3388,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1365,(R Z4001 u114 114),Z1365,Z1365⟩,(R u6 Z1925 6),Z2655⟩,⟨⟨Z846,Z3618,Z846,Z846⟩,⟨Z1481,Z4086,Z1481,Z1481⟩,(R (R u106 Z2169 106) u122 122),Z2778⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2812,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z916,Z3670,Z916,Z916⟩,⟨Z1523,Z4108,Z1523,Z1523⟩,Z2229⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u58 Z3064 58),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1055 u69 69),Z3862,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1638,Z2363⟩,⟨⟨Z563,Z3279,Z563,Z563⟩,⟨Z1204,Z3951,Z1204,Z1204⟩,Z1828,Z2483⟩,⟨⟨(R u71 Z723 71),Z3465,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u90 Z1404 90),Z4023,(R u90 Z1404 90),(R u90 Z1404 90)⟩,(R u7 Z1977 7),Z2691⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2839,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z951,Z3746,Z951,Z951⟩,⟨Z1550,Z4134,Z1550,Z1550⟩,Z2257⟩,⟨⟨(R u90 Z450 90),(R u121 Z3148 121),(R u90 Z450 90),(R u90 Z450 90)⟩,⟨(R u70 Z1095 70),Z3896,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1705,Z2388⟩,⟨⟨(R Z602 u5 5),(R Z3313 u127 127),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u90 Z1296 90),Z3969,(R u90 Z1296 90),(R u90 Z1296 90)⟩,(R Z1874 u5 5),Z2594⟩,⟨⟨Z768,Z3519,Z768,Z768⟩,⟨Z1420,(R Z4041 u114 114),Z1420,Z1420⟩,Z2022,(R (R Z2726 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2883,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z989,Z3784,Z989,Z989⟩,⟨Z1587,(R Z4150 u114 114),Z1587,Z1587⟩,Z2285⟩,⟨⟨Z493,Z3198,Z493,Z493⟩,⟨(R u71 Z1139 71),Z3915,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1769,Z2413⟩,⟨⟨(R u6 Z635 6),Z3353,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1330,Z3987,Z1330,Z1330⟩,(R Z1902 u69 69),(R Z2642 u123 123)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3581,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1460,Z4073,Z1460,Z1460⟩,Z2060,Z2753⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2905,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1022,Z3827,Z1022,Z1022⟩,⟨Z1619,(R Z4166 u127 127),Z1619,Z1619⟩,(R Z2327 u105 105)⟩,⟨⟨Z525,(R (R Z3237 u59 59) u61 61),Z525,Z525⟩,⟨Z1174,Z3933,Z1174,Z1174⟩,Z1798,Z2458⟩,⟨⟨(R u70 Z677 70),Z3412,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1373 u123 123),Z4005,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1941 70),Z2659⟩,⟨⟨(R Z870 u26 26),Z3627,(R Z870 u26 26),(R Z870 u26 26)⟩,⟨Z1496,Z4090,Z1496,Z1496⟩,(R (R Z2191 u41 41) u59 59),Z2783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z2800 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z894 u114 114),Z3644,(R Z894 u114 114),(R Z894 u114 114)⟩,⟨Z1510,Z4096,Z1510,Z1510⟩,Z2201⟩,⟨⟨(R u71 Z310 71),Z2910,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1034,Z3832,Z1034,Z1034⟩,Z1625,Z2333⟩,⟨⟨Z537,Z3268,Z537,Z537⟩,⟨Z1186,(R Z3938 u127 127),Z1186,Z1186⟩,Z1805,Z2464⟩,⟨⟨(R u7 Z691 7),Z3427,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1382,Z4010,Z1382,Z1382⟩,(R u70 Z1950 70),Z2664⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2818,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z929,Z3718,Z929,Z929⟩,⟨Z1535,Z4123,Z1535,Z1535⟩,Z2240⟩,⟨⟨(R u1 Z379 1),Z3096,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1065 6),Z3873,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1653 1),Z2369⟩,⟨⟨Z577,Z3284,Z577,Z577⟩,⟨Z1214,Z3956,Z1214,Z1214⟩,Z1839,(R u121 Z2525 121)⟩,⟨⟨(R u71 Z732 71),Z3486,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1409,Z4028,Z1409,Z1409⟩,(R u71 Z1994 71),(R Z2696 u114 114)⟩⟩,⟨⟨⟨Z164,(R Z2856 u127 127),Z164,Z164⟩,⟨Z974,Z3758,Z974,Z974⟩,⟨Z1562,(R Z4139 u127 127),Z1562,Z1562⟩,(R u106 Z2262 106)⟩,⟨⟨(R u106 (R u90 Z463 90) 106),(R u58 Z3169 58),(R u106 (R u90 Z463 90) 106),(R u106 (R u90 Z463 90) 106)⟩,⟨(R u70 Z1103 70),Z3902,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u106 Z1730 106),Z2394⟩,⟨⟨Z616,Z3319,Z616,Z616⟩,⟨(R u90 Z1303 90),Z3974,(R u90 Z1303 90),(R u90 Z1303 90)⟩,Z1880,(R Z2619 u59 59)⟩,⟨⟨Z778,Z3543,Z778,Z778⟩,⟨Z1436,Z4046,Z1436,Z1436⟩,Z2034,Z2733⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2892,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z998,Z3792,Z998,Z998⟩,⟨Z1608,Z4155,Z1608,Z1608⟩,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z504,(R Z3206 u122 122),Z504,Z504⟩,⟨(R u71 Z1150 71),Z3922,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1777,(R Z2431 u127 127)⟩,⟨⟨(R u6 Z650 6),Z3376,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1347 u59 59),Z3992,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1912 6),Z2648⟩,⟨⟨(R u65 Z830 65),Z3603,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1474,Z4078,Z1474,Z1474⟩,(R u106 Z2156 106),Z2758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2805 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z902,Z3654,Z902,Z902⟩,⟨(R u90 Z1514 90),Z4100,(R u90 Z1514 90),(R u90 Z1514 90)⟩,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u121 Z2943 121),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1041,Z3848,Z1041,Z1041⟩,Z1629,(R Z2355 u42 42)⟩,⟨⟨Z551,Z3272,Z551,Z551⟩,⟨Z1191,Z3942,Z1191,Z1191⟩,Z1821,Z2469⟩,⟨⟨(R u7 Z700 7),Z3436,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1392,(R Z4014 u127 127),Z1392,Z1392⟩,(R u7 Z1962 7),Z2678⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2823,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z937,Z3724,Z937,Z937⟩,⟨Z1539,Z4127,Z1539,Z1539⟩,(R u106 Z2250 106)⟩,⟨⟨(R u65 Z405 65),(R (R Z3100 u122 122) u123 123),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1074 6),Z3880,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1676 65),Z2379⟩,⟨⟨Z583,Z3304,Z583,Z583⟩,⟨(R u121 (R u90 Z1251 90) 121),Z3962,(R u121 (R u90 Z1251 90) 121),(R u121 (R u90 Z1251 90) 121)⟩,Z1849,(R u121 Z2532 121)⟩,⟨⟨Z746,Z3505,Z746,Z746⟩,⟨(R u90 Z1413 90),Z4033,(R u90 Z1413 90),(R u90 Z1413 90)⟩,(R u71 Z2002 71),Z2703⟩⟩,⟨⟨⟨Z190,Z2865,Z190,Z190⟩,⟨Z978,Z3762,Z978,Z978⟩,⟨Z1571,Z4143,Z1571,Z1571⟩,Z2266⟩,⟨⟨Z477,(R Z3182 u61 61),Z477,Z477⟩,⟨(R u7 Z1116 7),Z3906,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1748,Z2399⟩,⟨⟨Z625,Z3327,Z625,Z625⟩,⟨(R u90 Z1312 90),(R Z3978 u127 127),(R u90 Z1312 90),(R u90 Z1312 90)⟩,Z1886,Z2626⟩,⟨⟨Z787,Z3550,Z787,Z787⟩,⟨(R (R Z1451 u25 25) u61 61),Z4065,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2043,Z2745⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2897,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1002,Z3806,Z1002,Z1002⟩,⟨Z1612,Z4159,Z1612,Z1612⟩,Z2310⟩,⟨⟨Z512,Z3220,Z512,Z512⟩,⟨(R u71 Z1156 71),(R Z3926 u114 114),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1784,Z2435⟩,⟨⟨(R u70 Z664 70),Z3384,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1354,Z3998,Z1354,Z1354⟩,(R u6 Z1920 6),Z2652⟩,⟨⟨(R u65 Z837 65),Z3615,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1478,(R Z4083 u114 114),Z1478,Z1478⟩,(R (R u106 (R Z2166 u105 105) 106) u122 122),Z2765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2809,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z909,Z3661,Z909,Z909⟩,⟨(R u90 Z1519 90),Z4105,(R u90 Z1519 90),(R u90 Z1519 90)⟩,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u58 (R u57 Z2951 57) 58),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1051 u69 69),Z3859,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1635,(R u106 Z2360 106)⟩,⟨⟨Z556,Z3276,Z556,Z556⟩,⟨Z1198,Z3946,Z1198,Z1198⟩,Z1825,Z2479⟩,⟨⟨(R u71 Z717 71),Z3443,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1399 u26 26),Z4019,(R Z1399 u26 26),(R Z1399 u26 26)⟩,(R u7 Z1971 7),Z2682⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2835,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z947,Z3738,Z947,Z947⟩,⟨Z1544,(R Z4131 u127 127),Z1544,Z1544⟩,Z2254⟩,⟨⟨Z421,(R u121 Z3136 121),Z421,Z421⟩,⟨(R u70 Z1089 70),Z3884,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1687 u105 105),Z2385⟩,⟨⟨Z596,Z3308,Z596,Z596⟩,⟨(R u121 Z1258 121),(R Z3966 u114 114),(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1860,Z2560⟩,⟨⟨Z755,Z3514,Z755,Z755⟩,⟨(R u90 Z1417 90),Z4038,(R u90 Z1417 90),(R u90 Z1417 90)⟩,Z2011,(R (R Z2721 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2880,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z984,Z3776,Z984,Z984⟩,⟨(R Z1584 u127 127),(R Z4147 u114 114),(R Z1584 u127 127),(R Z1584 u127 127)⟩,Z2274⟩,⟨⟨Z484,Z3192,Z484,Z484⟩,⟨(R u7 Z1129 7),Z3912,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1760,Z2409⟩,⟨⟨(R Z631 u69 69),Z3337,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R (R u90 Z1320 90) u122 122),Z3982,(R (R u90 Z1320 90) u122 122),(R (R u90 Z1320 90) u122 122)⟩,Z1895,Z2636⟩,⟨⟨(R u1 Z795 1),Z3577,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1456,(R Z4070 u114 114),Z1456,Z1456⟩,Z2051,Z2750⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2902,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1011,Z3823,Z1011,Z1011⟩,⟨Z1616,Z4163,Z1616,Z1616⟩,(R Z2323 u105 105)⟩,⟨⟨Z521,(R (R Z3234 u59 59) u61 61),Z521,Z521⟩,⟨Z1168,Z3930,Z1168,Z1168⟩,Z1795,Z2451⟩,⟨⟨(R u70 Z673 70),Z3390,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1370 u123 123),(R Z4002 u114 114),(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u70 Z1935 70),Z2656⟩,⟨⟨Z849,Z3619,Z849,Z849⟩,⟨Z1483,Z4087,Z1483,Z1483⟩,Z2170,Z2779⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2813,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z919,Z3689,Z919,Z919⟩,⟨(R u90 Z1525 90),Z4109,(R u90 Z1525 90),(R u90 Z1525 90)⟩,Z2230⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u58 Z3066 58),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1056 u69 69),Z3863,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1639,Z2365⟩,⟨⟨Z565,Z3280,Z565,Z565⟩,⟨Z1207,Z3952,Z1207,Z1207⟩,Z1829,Z2484⟩,⟨⟨(R u71 Z726 71),Z3467,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u90 Z1405 90),Z4024,(R u90 Z1405 90),(R u90 Z1405 90)⟩,(R u7 Z1978 7),Z2692⟩⟩,⟨⟨⟨Z141,Z2844,Z141,Z141⟩,⟨Z952,Z3749,Z952,Z952⟩,⟨Z1552,Z4135,Z1552,Z1552⟩,Z2258⟩,⟨⟨(R u106 Z454 106),(R u121 Z3149 121),(R u106 Z454 106),(R u106 Z454 106)⟩,⟨(R u70 Z1097 70),Z3897,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1715 u42 42),Z2389⟩,⟨⟨Z609,(R Z3314 u127 127),Z609,Z609⟩,⟨(R u90 Z1297 90),Z3970,(R u90 Z1297 90),(R u90 Z1297 90)⟩,(R Z1875 u5 5),Z2613⟩,⟨⟨Z771,Z3522,Z771,Z771⟩,⟨Z1421,Z4042,Z1421,Z1421⟩,Z2023,Z2727⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2884,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z990,Z3786,Z990,Z990⟩,⟨Z1593,(R Z4151 u114 114),Z1593,Z1593⟩,Z2291⟩,⟨⟨Z495,Z3199,Z495,Z495⟩,⟨(R u71 Z1142 71),Z3916,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1772,Z2415⟩,⟨⟨(R u6 Z641 6),Z3359,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1339,Z3988,Z1339,Z1339⟩,(R Z1903 u69 69),(R Z2644 u123 123)⟩,⟨⟨(R u65 Z821 65),Z3591,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1462,Z4074,Z1462,Z1462⟩,Z2061,Z2754⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2906,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1025 u5 5),Z3828,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨Z1620,(R Z4167 u127 127),Z1620,Z1620⟩,(R Z2328 u105 105)⟩,⟨⟨Z526,Z3264,Z526,Z526⟩,⟨Z1176,Z3934,Z1176,Z1176⟩,Z1799,Z2459⟩,⟨⟨(R u70 Z679 70),Z3415,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1374 u123 123),Z4006,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u70 Z1944 70),Z2660⟩,⟨⟨Z872,Z3632,Z872,Z872⟩,⟨(R Z1506 u26 26),Z4092,(R Z1506 u26 26),(R Z1506 u26 26)⟩,(R (R Z2193 u41 41) u59 59),Z2787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z2801 u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z898,Z3645,Z898,Z898⟩,⟨Z1511,Z4097,Z1511,Z1511⟩,Z2203⟩,⟨⟨(R u71 Z311 71),Z2911,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1035,Z3843,Z1035,Z1035⟩,Z1626,Z2343⟩,⟨⟨Z548,Z3269,Z548,Z548⟩,⟨Z1187,Z3939,Z1187,Z1187⟩,Z1806,Z2465⟩,⟨⟨(R u7 Z694 7),Z3432,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1383,Z4011,Z1383,Z1383⟩,(R u70 Z1951 70),Z2665⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2819,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z931,Z3719,Z931,Z931⟩,⟨Z1536,Z4124,Z1536,Z1536⟩,Z2241⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3097,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u6 Z1069 6),Z3874,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1661 u41 41) u49 49),Z2371⟩,⟨⟨Z578,Z3301,Z578,Z578⟩,⟨Z1215,Z3959,Z1215,Z1215⟩,Z1841,(R u121 Z2528 121)⟩,⟨⟨Z735,Z3489,Z735,Z735⟩,⟨Z1410,Z4029,Z1410,Z1410⟩,(R u71 Z1997 71),(R Z2697 u114 114)⟩⟩,⟨⟨⟨Z187,(R Z2857 u127 127),Z187,Z187⟩,⟨Z975,Z3759,Z975,Z975⟩,⟨Z1563,(R Z4140 u114 114),Z1563,Z1563⟩,(R u106 Z2263 106)⟩,⟨⟨(R u106 (R u90 Z466 90) 106),(R u58 Z3175 58),(R u106 (R u90 Z466 90) 106),(R u106 (R u90 Z466 90) 106)⟩,⟨Z1105,Z3903,Z1105,Z1105⟩,(R Z1742 u114 114),Z2395⟩,⟨⟨Z618,Z3320,Z618,Z618⟩,⟨(R u90 Z1306 90),Z3975,(R u90 Z1306 90),(R u90 Z1306 90)⟩,Z1881,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z781,Z3545,Z781,Z781⟩,⟨Z1442,(R Z4047 u127 127),Z1442,Z1442⟩,Z2035,Z2736⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2893,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z999,Z3801,Z999,Z999⟩,⟨Z1609,Z4156,Z1609,Z1609⟩,Z2304⟩,⟨⟨Z506,(R Z3207 u122 122),Z506,Z506⟩,⟨(R u71 Z1152 71),Z3923,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1778,(R Z2432 u127 127)⟩,⟨⟨(R u6 Z651 6),Z3378,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1348 u25 25) u59 59),Z3995,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u6 Z1914 6),Z2649⟩,⟨⟨(R u65 Z832 65),Z3610,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1475,Z4080,Z1475,Z1475⟩,(R u106 Z2158 106),Z2759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2806,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z903,Z3656,Z903,Z903⟩,⟨Z1516,(R Z4101 u127 127),Z1516,Z1516⟩,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z315,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123),Z315,Z315⟩,⟨Z1043,Z3849,Z1043,Z1043⟩,Z1632,(R u106 Z2356 106)⟩,⟨⟨Z552,Z3273,Z552,Z552⟩,⟨Z1193,Z3943,Z1193,Z1193⟩,Z1822,Z2476⟩,⟨⟨(R u7 Z703 7),Z3437,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1393,Z4015,Z1393,Z1393⟩,(R u7 Z1965 7),Z2679⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2824,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z939,Z3733,Z939,Z939⟩,⟨Z1540,Z4128,Z1540,Z1540⟩,(R u106 Z2251 106)⟩,⟨⟨(R u65 Z408 65),(R (R Z3101 u122 122) u123 123),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1077 6),Z3881,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1679 65),Z2382⟩,⟨⟨Z584,Z3305,Z584,Z584⟩,⟨(R u121 (R u90 Z1252 90) 121),Z3963,(R u121 (R u90 Z1252 90) 121),(R u121 (R u90 Z1252 90) 121)⟩,Z1850,(R Z2537 u114 114)⟩,⟨⟨Z749,Z3508,Z749,Z749⟩,⟨(R u90 Z1414 90),Z4034,(R u90 Z1414 90),(R u90 Z1414 90)⟩,(R u71 Z2003 71),Z2704⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2868,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z979,Z3763,Z979,Z979⟩,⟨Z1572,Z4144,Z1572,Z1572⟩,Z2267⟩,⟨⟨Z478,Z3186,Z478,Z478⟩,⟨(R u7 Z1118 7),Z3909,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1751,Z2401⟩,⟨⟨(R Z627 u69 69),Z3328,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R u90 Z1317 90) u122 122),Z3979,(R (R u90 Z1317 90) u122 122),(R (R u90 Z1317 90) u122 122)⟩,Z1889,Z2627⟩,⟨⟨Z789,Z3572,Z789,Z789⟩,⟨(R Z1452 u61 61),Z4067,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2045,Z2747⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2899,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1003,Z3808,Z1003,Z1003⟩,⟨Z1613,Z4160,Z1613,Z1613⟩,Z2311⟩,⟨⟨Z513,Z3231,Z513,Z513⟩,⟨Z1158,Z3927,Z1158,Z1158⟩,Z1786,Z2439⟩,⟨⟨(R u70 Z667 70),Z3385,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1356,Z3999,Z1356,Z1356⟩,(R u6 Z1921 6),Z2653⟩,⟨⟨Z840,Z3616,Z840,Z840⟩,⟨Z1479,Z4084,Z1479,Z1479⟩,(R (R u106 (R Z2167 u105 105) 106) u122 122),Z2766⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2810,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z911,Z3663,Z911,Z911⟩,⟨(R u90 Z1520 90),(R Z4106 u114 114),(R u90 Z1520 90),(R u90 Z1520 90)⟩,Z2223⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u58 (R (R Z2972 u26 26) u42 42) 58),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1053 u69 69),Z3860,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1636,(R u106 Z2361 106)⟩,⟨⟨Z557,Z3277,Z557,Z557⟩,⟨Z1200,Z3949,Z1200,Z1200⟩,Z1826,Z2480⟩,⟨⟨(R u71 Z720 71),Z3445,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u90 Z1402 90),Z4020,(R u90 Z1402 90),(R u90 Z1402 90)⟩,(R u7 Z1973 7),Z2683⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2836,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z949,Z3739,Z949,Z949⟩,⟨Z1547,Z4132,Z1547,Z1547⟩,Z2255⟩,⟨⟨(R (R Z446 u26 26) u42 42),(R u121 Z3137 121),(R (R Z446 u26 26) u42 42),(R (R Z446 u26 26) u42 42)⟩,⟨(R u70 Z1091 70),Z3885,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1693,Z2386⟩,⟨⟨Z599,Z3309,Z599,Z599⟩,⟨(R u121 Z1260 121),Z3967,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1866,(R u58 Z2561 58)⟩,⟨⟨Z758,Z3515,Z758,Z758⟩,⟨Z1418,Z4039,Z1418,Z1418⟩,Z2016,(R (R Z2722 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2881,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z986,Z3778,Z986,Z986⟩,⟨(R Z1585 u127 127),(R Z4148 u114 114),(R Z1585 u127 127),(R Z1585 u127 127)⟩,Z2276⟩,⟨⟨Z487,Z3193,Z487,Z487⟩,⟨(R u7 Z1130 7),Z3913,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1763,Z2410⟩,⟨⟨(R Z632 u69 69),Z3339,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R (R u90 Z1321 90) u122 122),Z3985,(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,(R Z1900 u69 69),Z2639⟩,⟨⟨(R u1 Z798 1),Z3578,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1457,Z4071,Z1457,Z1457⟩,Z2054,Z2751⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2903,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1013,Z3824,Z1013,Z1013⟩,⟨Z1617,(R Z4164 u127 127),Z1617,Z1617⟩,(R Z2324 u105 105)⟩,⟨⟨Z522,(R Z3235 u61 61),Z522,Z522⟩,⟨Z1170,Z3931,Z1170,Z1170⟩,Z1796,Z2456⟩,⟨⟨(R u70 Z674 70),Z3405,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1371 u123 123),Z4003,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u70 Z1938 70),Z2657⟩,⟨⟨Z858,Z3620,Z858,Z858⟩,⟨Z1484,Z4088,Z1484,Z1484⟩,Z2177,Z2781⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2814,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z924,Z3690,Z924,Z924⟩,⟨(R u90 Z1526 90),Z4110,(R u90 Z1526 90),(R u90 Z1526 90)⟩,Z2231⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u58 Z3068 58),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1057,Z3864,Z1057,Z1057⟩,Z1640,(R u106 Z2366 106)⟩,⟨⟨Z566,Z3281,Z566,Z566⟩,⟨Z1210,Z3953,Z1210,Z1210⟩,Z1835,Z2485⟩,⟨⟨(R u71 Z727 71),Z3470,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1406,(R Z4025 u114 114),Z1406,Z1406⟩,(R u71 Z1988 71),Z2693⟩⟩,⟨⟨⟨Z161,Z2845,Z161,Z161⟩,⟨Z957,Z3754,Z957,Z957⟩,⟨Z1553,Z4136,Z1553,Z1553⟩,Z2259⟩,⟨⟨(R u106 (R u90 Z457 90) 106),(R u121 Z3150 121),(R u106 (R u90 Z457 90) 106),(R u106 (R u90 Z457 90) 106)⟩,⟨(R u70 Z1099 70),Z3899,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1718 u42 42),Z2390⟩,⟨⟨Z610,(R Z3315 u127 127),Z610,Z610⟩,⟨(R u90 Z1298 90),Z3971,(R u90 Z1298 90),(R u90 Z1298 90)⟩,(R Z1876 u5 5),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z772,Z3524,Z772,Z772⟩,⟨Z1426,Z4043,Z1426,Z1426⟩,Z2025,Z2729⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2885,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z992,Z3787,Z992,Z992⟩,⟨Z1595,(R (R Z4152 u114 114) u127 127),Z1595,Z1595⟩,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z500,Z3200,Z500,Z500⟩,⟨(R u71 Z1144 71),Z3919,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1773,Z2419⟩,⟨⟨(R u6 Z642 6),Z3372,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1344 u25 25) u59 59),Z3989,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R Z1904 u69 69),(R Z2645 u123 123)⟩,⟨⟨(R u65 Z824 65),Z3593,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1466,Z4075,Z1466,Z1466⟩,Z2062,Z2755⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2907,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1027 u5 5),Z3829,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1622,Z2329⟩,⟨⟨Z527,Z3265,Z527,Z527⟩,⟨Z1178,Z3935,Z1178,Z1178⟩,Z1800,Z2460⟩,⟨⟨Z682,Z3417,Z682,Z682⟩,⟨Z1375,Z4007,Z1375,Z1375⟩,(R u70 Z1946 70),Z2661⟩,⟨⟨(R u90 Z873 90),Z3635,(R u90 Z873 90),(R u90 Z873 90)⟩,⟨(R Z1507 u26 26),Z4093,(R Z1507 u26 26),(R Z1507 u26 26)⟩,(R (R Z2194 u41 41) u59 59),Z2788⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223197 ok2223197)
