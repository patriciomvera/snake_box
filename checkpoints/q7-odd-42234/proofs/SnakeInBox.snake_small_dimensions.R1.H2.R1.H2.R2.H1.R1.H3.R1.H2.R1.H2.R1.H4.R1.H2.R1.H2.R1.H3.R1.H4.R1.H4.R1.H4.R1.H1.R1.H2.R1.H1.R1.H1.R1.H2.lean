import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1876149) (lf 286739) (lf 286739)) (node (lf 97318121824421) (lf 123157785346106) (lf 97318121824421) (lf 97318121824421)) (lf 141300197728417) (lf 69825364451415)) (node (node (lf 1543675923) (lf 141304224751857) (lf 1543675923) (lf 1543675923)) (node (lf 11745452199) (lf 16644915306) (lf 11745452199) (lf 11745452199)) (lf 110514274869385) (lf 6913024035)) (node (node (lf 50029725442067) (lf 3342687) (lf 50029725442067) (lf 50029725442067)) (lf 31339772813337) (lf 13893198023) (lf 9150666052578913616040)) (node (node (lf 106113677910169) (lf 2064401) (lf 106113677910169) (lf 106113677910169)) (lf 7084401006900703232156) (lf 5973401625) (lf 140203907735783))) (node (node (node (lf 565253) (lf 141303956054201) (lf 565253) (lf 565253)) (node (lf 8560118009301034123400) (lf 16644571200) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1613893) (lf 122610245099727)) (node (node (lf 702645114753925252) (lf 3219847) (lf 702645114753925252) (lf 702645114753925252)) (lf 132503030849709) (lf 8560262142083443753096) (lf 1892455)) (node (node (lf 981871590655615122) (lf 13422862408) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288703129) (lf 114912858317001) (lf 62129722712165)) (node (node (lf 11476983971) (lf 16912678936) (lf 11476983971) (lf 11476983971)) (lf 69823216705567) (lf 136904298930329) (lf 9372026984762097385646))) (node (node (node (lf 79791760533807327459983364) (lf 1153060608667254972) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129205167022243) (lf 126458199326806) (lf 129205167022243) (lf 129205167022243)) (lf 1026932878448541828) (lf 53332690051105)) (node (node (lf 87421443301523) (lf 3260687) (lf 87421443301523) (lf 87421443301523)) (lf 3557187603) (lf 1053955576194228418) (lf 62129454243941)) (node (node (lf 14832378013) (lf 12080701492) (lf 14832378013) (lf 14832378013)) (lf 4501275802401721630746) (lf 680003) (lf 139104127639757)) (node (node (lf 8412526040113757855876) (lf 139649252048936) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140200551866551) (lf 999920078253801626) (lf 132507192074449))) (node (node (node (lf 1302663) (lf 140754603065566) (lf 1302663) (lf 1302663)) (node (lf 12684992677) (lf 131956428636256) (lf 12684992677) (lf 12684992677)) (lf 127007486189767) (lf 123709890896033)) (node (node (lf 3246879176145877762056) (lf 3309873) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 34638307581975) (lf 14832738501) (lf 136904835915977)) (node (node (lf 12819095707) (lf 2031751) (lf 12819095707) (lf 12819095707)) (lf 35738221977645) (lf 52232641372183) (lf 69826572574823)) (node (node (lf 127005875314855) (lf 105565330604086) (lf 127005875314855) (lf 127005875314855)) (lf 292768064666468384) (lf 139103322218701) (lf 1007735)))) (node (node (node (node (lf 1335429) (lf 8523800631) (lf 1335429) (lf 1335429)) (node (lf 97318121824393) (lf 131953878499386) (lf 97318121824393) (lf 97318121824393)) (lf 9445602264933595545760) (lf 69825364418639)) (node (node (lf 10403094675) (lf 141304224555201) (lf 10403094675) (lf 10403094675)) (node (lf 16040452263) (lf 16913399920) (lf 16040452263) (lf 16040452263)) (lf 128107668906183) (lf 59930430971973)) (node (node (lf 10404224882845128286226) (lf 3342703) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35737953542169) (lf 16040714439) (lf 59930565173291)) (node (node (lf 123705863938201) (lf 100065759117336) (lf 123705863938201) (lf 123705863938201)) (lf 9298023808193998979228) (lf 6510288969) (lf 140203907735727))) (node (node (node (lf 1613957) (lf 8523833403) (lf 1613957) (lf 1613957)) (node (lf 58827831877675) (lf 119860189937736) (lf 58827831877675) (lf 58827831877675)) (lf 6778560579) (lf 140202699612319)) (node (node (lf 30238247673875) (lf 3178761) (lf 30238247673875) (lf 30238247673875)) (lf 106114751766697) (lf 12175328513094859710530) (lf 4353900032388126785574)) (node (node (lf 2214830101) (lf 15301640197) (lf 2214830101) (lf 2214830101)) (lf 106115288604825) (lf 132505178595529) (lf 59930565189677)) (node (node (lf 55528894275619) (lf 102265856147496) (lf 55528894275619) (lf 55528894275619)) (lf 96114251522628260181950494) (lf 1117012018962432152) (lf 62129856913457))) (node (node (node (lf 7379382255801213173892) (lf 69826975096895) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1053944578930204834) (lf 16913186902) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 56629748359235) (lf 436900847076180000)) (node (node (lf 118208171548823) (lf 3227927) (lf 118208171548823) (lf 118208171548823)) (lf 1482805) (lf 6241787981) (lf 57731273269289)) (node (node (lf 8117414157133615939732) (lf 12886007872) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911211163) (lf 5839151123) (lf 132507057823917)) (node (node (lf 56628003282983) (lf 109963242962996) (lf 56628003282983) (lf 56628003282983)) (lf 140200551833759) (lf 1810525) (lf 141303419347177))) (node (node (node (lf 1695903) (lf 1153061708313116862) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 126459138850916) (lf 1433647) (lf 1433647)) (lf 127008023044291) (lf 9445746397716005191888)) (node (node (lf 101715094462601) (lf 3178821) (lf 101715094462601) (lf 101715094462601)) (lf 105015777091751) (lf 1695823) (lf 132506789388489)) (node (node (lf 14966841503) (lf 10201735192) (lf 14966841503) (lf 14966841503)) (lf 106115557187741) (lf 4353854988144777674774) (lf 69826572574767)) (node (node (lf 127005875364007) (lf 123157516910646) (lf 127005875364007) (lf 127005875364007)) (lf 106115691421873) (lf 1135030266232406172) (lf 1007715)))) (node (node (node (node (lf 1597575) (lf 17249018089) (lf 1597575) (lf 1597575)) (node (lf 128105521160357) (lf 109964048269376) (lf 128105521160357) (lf 128105521160357)) (lf 6644342851) (lf 123710025195727)) (node (node (lf 29138736029715) (lf 141303419248833) (lf 29138736029715) (lf 29138736029715)) (node (lf 62125695688749) (lf 17047715966) (lf 62125695688749) (lf 62125695688749)) (lf 128106595131529) (lf 486445941139456036)) (node (node (lf 102814874558611) (lf 10201636888) (lf 102814874558611) (lf 102814874558611)) (lf 101717107974297) (lf 62128917192783) (lf 130307900137643)) (node (node (lf 8264866511433774596240) (lf 117657945423896) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 69823350956091) (lf 123709622509769) (lf 140203773485263))) (node (node (node (lf 581639) (lf 17249050861) (lf 581639) (lf 581639)) (node (lf 102816082665643) (lf 128656283091016) (lf 102816082665643) (lf 102816082665643)) (lf 97926681079912863791333380) (lf 8265145767599913156766)) (node (node (lf 47832447000599) (lf 3195149) (lf 47832447000599) (lf 47832447000599)) (lf 7084346957107568115856) (lf 120410282221763) (lf 128108608413863)) (node (node (lf 6241361941) (lf 16107217008) (lf 6241361941) (lf 6241361941)) (lf 7084382990303170461848) (lf 132506252353741) (lf 13429720636300764741676)) (node (node (lf 55528894341157) (lf 119858042454056) (lf 55528894341157) (lf 55528894341157)) (lf 140200686117051) (lf 4501428942933745877018) (lf 508967238281003056))) (node (node (node (lf 630829) (lf 572024230804963390) (lf 630829) (lf 630829)) (node (lf 7315267629) (lf 126458467762266) (lf 7315267629) (lf 7315267629)) (lf 56630687883331) (lf 123710025212113)) (node (node (lf 118209782145171) (lf 3178785) (lf 118209782145171) (lf 118209782145171)) (lf 270246767524986900) (lf 7315628109) (lf 62129453998121)) (node (node (lf 4228112407) (lf 14630838362) (lf 4228112407) (lf 4228112407)) (lf 103366643761306) (lf 50583441129540) (lf 9298240007368016167084)) (node (node (lf 88858040197222780681601030) (lf 125356405981236) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9371810785588751483038) (lf 6510321741) (lf 132506789224625))) (node (node (node (lf 270353) (lf 141304359002337) (lf 270353) (lf 270353)) (node (lf 4228243495) (lf 16913301604) (lf 4228243495) (lf 4228243495)) (lf 8486466157489704943750) (lf 9445746397715736690848)) (node (node (lf 119309428072601) (lf 3342663) (lf 119309428072601) (lf 119309428072601)) (lf 104465954168998) (lf 5302214727) (lf 136905372803273)) (node (node (lf 53330676293663) (lf 12483436602) (lf 53330676293663) (lf 53330676293663)) (lf 139100906021045) (lf 122060287959238) (lf 69826438324271)) (node (node (lf 8486322024707295297670) (lf 131953610063926) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 141300197744825) (lf 69825498701915) (lf 811059)))) (node (node (node (node (lf 873787397950718084) (lf 16712016057) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6789194545579406164104) (lf 125357211287616) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13356277955) (lf 140202833862871)) (node (node (lf 1946361877) (lf 9482761497348356702400) (lf 1946361877) (lf 1946361877)) (lf 91880723694654925561987088) (lf 7969930299079227113608) (lf 15638241477)) (node (node (lf 120407194820755) (lf 12482723845) (lf 120407194820755) (lf 120407194820755)) (lf 136902151184567) (lf 62128917192777) (lf 1071986469458493610)) (node (node (lf 2617548835) (lf 126454038577176) (lf 2617548835) (lf 2617548835)) (lf 69823350956079) (lf 119311441666201) (lf 9372026984762366017742))) (node (node (node (lf 1630343) (lf 141304224653501) (lf 1630343) (lf 1630343)) (node (lf 129205167038635) (lf 139651399532616) (lf 129205167038635) (lf 129205167038635)) (lf 125907840344261) (lf 9371950412022486253726)) (node (node (lf 47832447049751) (lf 3326221) (lf 47832447049751) (lf 47832447049751)) (lf 8855301943827363070096) (lf 129206509461699) (lf 1071984270166769830)) (node (node (lf 12684861595) (lf 2064517) (lf 12684861595) (lf 12684861595)) (lf 9150449853405299277976) (lf 8855446076609906966672) (lf 132507057873069)) (node (node (lf 125905692598437) (lf 128654135607336) (lf 125905692598437) (lf 125905692598437)) (lf 140200686117039) (lf 122610379350171) (lf 141303419363565))) (node (node (node (lf 1679517) (lf 141304358887647) (lf 1679517) (lf 1679517)) (node (lf 15906218155) (lf 139652607492186) (lf 15906218155) (lf 15906218155)) (lf 113812943986883) (lf 141302345490641)) (node (node (lf 7896026205551422750854) (lf 3309863) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 846777897163456660) (lf 15906480331) (lf 128108608659625)) (node (node (lf 10805829783) (lf 15436144742) (lf 10805829783) (lf 10805829783)) (lf 35738222026797) (lf 50583441014804) (lf 1957999)) (node (node (lf 100616656707747) (lf 16644472884) (lf 100616656707747) (lf 100616656707747)) (lf 35738356228145) (lf 139103322218715) (lf 8892402629997261095088))) (node (node (node (lf 1319057) (lf 141304358969537) (lf 1319057) (lf 1319057)) (node (lf 11879702699) (lf 16644882534) (lf 11879702699) (lf 11879702699)) (lf 3837319124235667931144) (lf 6778806339)) (node (node (lf 7969822186296669536392) (lf 3260753) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 104465886920854) (lf 14027448523) (lf 9150666052579048063176)) (node (node (lf 87045020344130017658339344) (lf 15033573472) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 139101174472877) (lf 122060220711062) (lf 132507192090855)) (node (node (lf 3837174995301750325284) (lf 105565599039546) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 106115557171377) (lf 53332690001951) (lf 2040037))))) (node (node (node (node (node (lf 548883) (lf 138555109966004) (lf 548883) (lf 548883)) (node (lf 101716168335525) (lf 125356808634426) (lf 101716168335525) (lf 101716168335525)) (lf 141300197630113) (lf 52232909938719)) (node (node (lf 1812127763) (lf 141304224751809) (lf 1812127763) (lf 1812127763)) (node (lf 12819226795) (lf 16913350762) (lf 12819226795) (lf 12819226795)) (lf 119311039013063) (lf 7181459523)) (node (node (lf 50031738724379) (lf 3309933) (lf 50031738724379) (lf 50031738724379)) (lf 35737953558569) (lf 14966972619) (lf 1925227)) (node (node (lf 123705863954585) (lf 2064529) (lf 123705863954585) (lf 123705863954585)) (lf 9298023808194401697964) (lf 53332287348809) (lf 132507192058063))) (node (node (node (lf 1122437) (lf 1153058409375531192) (lf 1122437) (lf 1122437)) (node (lf 8560118009301034107016) (lf 16913006656) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55530236715075) (lf 140202699612375)) (node (node (lf 810733704834072708) (lf 3227907) (lf 810733704834072708) (lf 810733704834072708)) (lf 106114751783081) (lf 1663051) (lf 4353927054535982596166)) (node (node (lf 981886983952629915) (lf 14362386518) (lf 981886983952629915) (lf 981886983952629915)) (lf 136902151184565) (lf 123709085573325) (lf 62129722712141)) (node (node (lf 93469629776035) (lf 139648178307096) (lf 93469629776035) (lf 93469629776035)) (lf 69823216672815) (lf 136903761928345) (lf 9372022478413690945710))) (node (node (node (lf 79791760605864921497911300) (lf 2089087) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 837765199746654370) (lf 128657222615126) (lf 837765199746654370) (lf 837765199746654370)) (lf 1026932878649892996) (lf 53332690018337)) (node (node (lf 100615582834835) (lf 3293455) (lf 100615582834835) (lf 100615582834835)) (lf 3959873587) (lf 1053962173263995074) (lf 57731273498697)) (node (node (lf 12684861589) (lf 12214919222) (lf 12684861589) (lf 12684861589)) (lf 4501284809600976371738) (lf 679955) (lf 139104127639725)) (node (node (lf 1368103) (lf 100067638165556) (lf 1368103) (lf 1368103)) (lf 140200551866543) (lf 122060556427418) (lf 132507192074417))) (node (node (node (lf 1433735) (lf 140754603065534) (lf 1433735) (lf 1433735)) (node (lf 15906218149) (lf 16644833376) (lf 15906218149) (lf 15906218149)) (lf 127008023060679) (lf 141302345474209)) (node (node (lf 88520954929301) (lf 3277119) (lf 88520954929301) (lf 88520954929301)) (lf 4353710855362368127014) (lf 15906480325) (lf 136904835915945)) (node (node (lf 14966579355) (lf 2064391) (lf 14966579355) (lf 14966579355)) (lf 35738221977629) (lf 4353854988144777773126) (lf 62129856897103)) (node (node (lf 100617059360931) (lf 109963377180726) (lf 100617059360931) (lf 100617059360931)) (lf 292768064398032928) (lf 139103322218653) (lf 974947)))) (node (node (node (node (lf 1597573) (lf 7986798679) (lf 1597573) (lf 1597573)) (node (lf 128104984289447) (lf 16644522042) (lf 128104984289447) (lf 128104984289447)) (lf 9445602264933595480224) (lf 69825364418591)) (node (node (lf 10403111059) (lf 141303956250849) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 139654083887216) (lf 16040583343) (lf 16040583343)) (lf 119310502125705) (lf 57731139018789)) (node (node (lf 10404368998033204142098) (lf 3252619) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339638497305) (lf 16040845519) (lf 61030076604459)) (node (node (lf 123708011454621) (lf 102264782405656) (lf 123708011454621) (lf 123708011454621)) (lf 1564735) (lf 6510288921) (lf 140203773485287))) (node (node (node (lf 73735) (lf 8255266907) (lf 73735) (lf 73735)) (node (lf 58827831894059) (lf 123158724870216) (lf 58827831894059) (lf 58827831894059)) (lf 5167980613) (lf 140202699579599)) (node (node (lf 47830433718291) (lf 3211529) (lf 47830433718291) (lf 47830433718291)) (lf 132503030833321) (lf 12175328519692063703115) (lf 4353927053985891008550)) (node (node (lf 4093911069) (lf 15301910628) (lf 4093911069) (lf 4093911069)) (lf 136902151184553) (lf 132506252353743) (lf 62129722662989)) (node (node (lf 29140078370853) (lf 105564391079976) (lf 29140078370853) (lf 29140078370853)) (lf 106115691405495) (lf 1117015867454455960) (lf 62129856716849))) (node (node (node (lf 7379454313395251101828) (lf 69826438225983) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1053944579064422562) (lf 139652339056726) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 47834058006599) (lf 436900847076114464)) (node (node (lf 118209782161559) (lf 3277079) (lf 118209782161559) (lf 118209782161559)) (lf 31339638579237) (lf 7315529805) (lf 62129454227529)) (node (node (lf 1302559) (lf 13422878792) (lf 1302559) (lf 1302559)) (lf 104466222637226) (lf 6241804309) (lf 139104396091597)) (node (node (lf 56628540153895) (lf 117659824472116) (lf 56628540153895) (lf 56628540153895)) (lf 7084410014100092207262) (lf 6510321755) (lf 132507057660081))) (node (node (node (lf 1695919) (lf 140203706269886) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 128658162139236) (lf 3288719399) (lf 3288719399)) (lf 127008023109831) (lf 8302034753247350751392)) (node (node (lf 101715094446217) (lf 3162439) (lf 101715094446217) (lf 101715094446217)) (lf 105015777091735) (lf 5436465223) (lf 132506789388457)) (node (node (lf 8191210140627843104918) (lf 12080783412) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139101174472891) (lf 122610110881991) (lf 69826438324327)) (node (node (lf 6715398561535624495238) (lf 125356540198966) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691421857) (lf 1826911) (lf 1007699)))) (node (node (node (node (lf 1335443) (lf 17249018073) (lf 1335443) (lf 1335443)) (node (lf 101716705222793) (lf 117660629778496) (lf 101716705222793) (lf 101716705222793)) (lf 6644359235) (lf 140202833862875)) (node (node (lf 1677893651) (lf 9482770506747171700960) (lf 1677893651) (lf 1677893651)) (lf 62126769446959) (lf 128107668971721) (lf 468429893160960036)) (node (node (lf 120407060603027) (lf 11275378728) (lf 120407060603027) (lf 120407060603027)) (lf 136901614297269) (lf 53331750395977) (lf 131407411765419)) (node (node (lf 8265006124671624773776) (lf 119856968712216) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738356211759) (lf 136904298930391) (lf 140203773485231))) (node (node (node (lf 1122439) (lf 17249050845) (lf 1122439) (lf 1122439)) (node (lf 129204361732267) (lf 131954818023496) (lf 129204361732267) (lf 129204361732267)) (lf 112713432342723) (lf 9371954918371161194654)) (node (node (lf 30238650327059) (lf 3244301) (lf 30238650327059) (lf 30238650327059)) (lf 8855234388183685070992) (lf 129206375243971) (lf 131407143297191)) (node (node (lf 6241624093) (lf 2031621) (lf 6241624093) (lf 6241624093)) (lf 9150449853405433594024) (lf 132506252353737) (lf 132507057873125)) (node (node (lf 88253503491431971867082756) (lf 123156577386536) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115691372719) (lf 4501428942933745811482) (lf 508967238012370992))) (node (node (node (lf 9887797121271134814212) (lf 572024230268092478) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11879686315) (lf 128657491050586) (lf 11879686315) (lf 11879686315)) (lf 56630687948871) (lf 141302345490653)) (node (node (lf 118209782210711) (lf 3277089) (lf 118209782210711) (lf 118209782210711)) (lf 252230719546621972) (lf 14027432139) (lf 132506789404901)) (node (node (lf 6375596055) (lf 15033491552) (lf 6375596055) (lf 6375596055)) (lf 104466155389082) (lf 50583441129492) (lf 8855504637150434525356)) (node (node (lf 88859811084653856798556166) (lf 126455917625396) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9371810785588483047582) (lf 6510321693) (lf 141303419117745))) (node (node (node (lf 401425) (lf 141304359002305) (lf 401425) (lf 401425)) (node (lf 7449468967) (lf 139653278580836) (lf 7449468967) (lf 7449468967)) (lf 1646665) (lf 9445746396616225063072)) (node (node (lf 6789122479188201341064) (lf 3162443) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 104465954168982) (lf 6375989319) (lf 136905372803241)) (node (node (lf 53328528777241) (lf 13422362641) (lf 53328528777241) (lf 53328528777241)) (lf 139100906021037) (lf 122060287959190) (lf 69826438291535)) (node (node (lf 1384489) (lf 16644489270) (lf 1384489) (lf 1384489)) (lf 106115691323553) (lf 53332690034719) (lf 679987)))) (node (node (node (node (lf 73733) (lf 16711884985) (lf 73733) (lf 73733)) (node (lf 8560118009301034123428) (lf 126456722931776) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13624713411) (lf 123710025162911)) (node (node (lf 3556974613) (lf 3162371) (lf 3556974613) (lf 3556974613)) (lf 91882494582086001678942224) (lf 8560226109437932765320) (lf 128108474179749)) (node (node (lf 120409073901723) (lf 12483338298) (lf 120409073901723) (lf 120409073901723)) (lf 101717107875993) (lf 101553310987325458780586000) (lf 129758144315562)) (node (node (lf 3422871587) (lf 128653061865496) (lf 3422871587) (lf 3422871587)) (lf 69823350956063) (lf 136903762043033) (lf 9372026984762366017710))) (node (node (node (lf 1122313) (lf 16980484317) (lf 1122313) (lf 1122313)) (node (lf 102816082649251) (lf 119861129461846) (lf 102816082649251) (lf 102816082649251)) (lf 918844288368394372) (lf 1843297)) (node (node (lf 84022336846697872777953286) (lf 3162383) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3691421747) (lf 129207314800843) (lf 127558852591782)) (node (node (lf 14832345243) (lf 17046741118) (lf 14832345243) (lf 14832345243)) (lf 1531963) (lf 8855446076609906933904) (lf 139104127639781)) (node (node (lf 6641602578041397330052) (lf 131952670539816) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200686117023) (lf 121510733373595) (lf 132507192107217))) (node (node (node (lf 1679533) (lf 141304358887615) (lf 1679533) (lf 1679533)) (node (lf 11879686309) (lf 125359358771296) (lf 11879686309) (lf 11879686309)) (lf 118210990497987) (lf 123710025113761)) (node (node (lf 1253401) (lf 3195179) (lf 1253401) (lf 1253401)) (lf 1499191) (lf 14027432133) (lf 136905372803303)) (node (node (lf 12819112095) (lf 15704580202) (lf 12819112095) (lf 12819112095)) (lf 35738222026781) (lf 1761367) (lf 62129856929895)) (node (node (lf 127004935774371) (lf 16912908340) (lf 127004935774371) (lf 127004935774371)) (lf 35738356162593) (lf 123709890977949) (lf 9445818464107209818288))) (node (node (node (lf 1450129) (lf 141304358904033) (lf 1450129) (lf 1450129)) (node (lf 11879702695) (lf 16913317990) (lf 11879702695) (lf 11879702695)) (lf 3837319128084159971336) (lf 6778806307)) (node (node (lf 7969822190145161576584) (lf 3342673) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1515577) (lf 14027448519) (lf 9150666052579048063144)) (node (node (lf 87046200935750735069642768) (lf 15435874321) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139101174472861) (lf 1777753) (lf 140203907735787)) (node (node (lf 3837174991453258285064) (lf 109963645616186) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 106115557171361) (lf 69825498701903) (lf 2039989))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 8523800679) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 128104447402149) (lf 126456320278586) (lf 128104447402149) (lf 128104447402149)) (lf 7121298999747529801888) (lf 69825364451407)) (node (node (lf 3025491222364862709779) (lf 141304224686305) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 16040452267) (lf 139653681234026) (lf 16040452267) (lf 16040452267)) (lf 128107132035271) (lf 7181459491)) (node (node (lf 50031738740763) (lf 3342701) (lf 50031738740763) (lf 50031738740763)) (lf 35737953558553) (lf 16040714443) (lf 61030211084363)) (node (node (lf 123708011454623) (lf 92369177608216) (lf 123708011454623) (lf 123708011454623)) (lf 9298023808194401697948) (lf 53332287348761) (lf 132507192058031))) (node (node (node (lf 1220741) (lf 8523833451) (lf 1220741) (lf 1220741)) (node (lf 1400875) (lf 139650862661696) (lf 1400875) (lf 1400875)) (lf 5167947843) (lf 122610245099679)) (node (node (lf 810733705035423876) (lf 3326211) (lf 810733705035423876) (lf 810733705035423876)) (lf 132503030849705) (lf 58829979623499) (lf 4353927054535982596134)) (node (node (lf 1286173) (lf 14630821978) (lf 1286173) (lf 1286173)) (lf 136901614280873) (lf 132505178595533) (lf 62129722712109)) (node (node (lf 1351717) (lf 98967321215016) (lf 1351717) (lf 1351717)) (lf 69823216672799) (lf 1117015867454570696) (lf 1974385))) (node (node (node (lf 110512261243017) (lf 69826975227999) (lf 110512261243017) (lf 110512261243017)) (node (lf 1053937981860438178) (lf 131955757547606) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1630279) (lf 53332689952801)) (node (node (lf 118207768879251) (lf 3326223) (lf 118207768879251) (lf 118207768879251)) (lf 3959840803) (lf 1679437) (lf 57731273498665)) (node (node (lf 14832345237) (lf 12482723847) (lf 14832345237) (lf 14832345237)) (lf 105016045559963) (lf 6107619411) (lf 139104396091621)) (node (node (lf 56627600613411) (lf 102266661453876) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866527) (lf 120960977551514) (lf 141303419363537))) (node (node (node (lf 1695879) (lf 140754602934462) (lf 1695879) (lf 1695879)) (node (lf 15906349229) (lf 16913268832) (lf 15906349229) (lf 15906349229)) (lf 118211393151171) (lf 123709622460577)) (node (node (lf 101715631349911) (lf 3309887) (lf 101715631349911) (lf 101715631349911)) (lf 4353710855362368126998) (lf 15906611405) (lf 128108608430249)) (node (node (lf 12819095703) (lf 2064519) (lf 12819095703) (lf 12819095703)) (lf 106115557187765) (lf 4353854988144777773078) (lf 62129856897071)) (node (node (lf 127005338427555) (lf 117659958689846) (lf 127005338427555) (lf 127005338427555)) (lf 292766964886405152) (lf 1008927827197264028) (lf 974931)))) (node (node (node (node (lf 1204359) (lf 7986798647) (lf 1204359) (lf 1204359)) (node (lf 128105521160359) (lf 16912957498) (lf 128105521160359) (lf 128105521160359)) (lf 9445602264933327044768) (lf 105784551419033653416149022)) (node (node (lf 84672462880915) (lf 141303956250817) (lf 84672462880915) (lf 84672462880915)) (node (lf 8781505959783715651750) (lf 2064632) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128107132035269) (lf 59930162274341)) (node (node (lf 102815008792731) (lf 3187075) (lf 102815008792731) (lf 102815008792731)) (lf 106115288719541) (lf 8781650092566125297862) (lf 131407546245323)) (node (node (lf 123708011454617) (lf 105563317338136) (lf 123708011454617) (lf 123708011454617)) (lf 35738356244535) (lf 5973286937) (lf 131407411994831))) (node (node (node (lf 188423) (lf 8255266875) (lf 188423) (lf 188423)) (node (lf 58827831861283) (lf 125357748158536) (lf 58827831861283) (lf 58827831861283)) (lf 6778593349) (lf 140202699579551)) (node (node (lf 30238650343447) (lf 3227913) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607917) (lf 120410416455883) (lf 131407277777095)) (node (node (lf 6241394717) (lf 15436128358) (lf 6241394717) (lf 6241394717)) (lf 136902151184537) (lf 123709085556937) (lf 62129722662957)) (node (node (lf 55528357437477) (lf 109962437656616) (lf 55528357437477) (lf 55528357437477)) (lf 106115691405487) (lf 1794139) (lf 62129722499121))) (node (node (node (lf 630789) (lf 572024230805094494) (lf 630789) (lf 630789)) (node (lf 1417261) (lf 123159932829786) (lf 1417261) (lf 1417261)) (lf 56630151028807) (lf 436900846807679008)) (node (node (lf 100615985488019) (lf 3244315) (lf 100615985488019) (lf 100615985488019)) (lf 31339638464533) (lf 6241755205) (lf 62129454227497)) (node (node (lf 2214846487) (lf 14362001415) (lf 2214846487) (lf 2214846487)) (lf 104466222637210) (lf 5570600981) (lf 139104396091565)) (node (node (lf 56628540137507) (lf 119858847760436) (lf 56628540137507) (lf 56628540137507)) (lf 9371810785588751548590) (lf 6241869901) (lf 141303419314385))) (node (node (node (lf 927837191354318982) (lf 141304359002361) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449485359) (lf 131956697071716) (lf 7449485359) (lf 7449485359)) (lf 7896134315035445444742) (lf 9445746397716005191840)) (node (node (lf 119309428007061) (lf 3211591) (lf 119309428007061) (lf 119309428007061)) (lf 101717107859607) (lf 6376005711) (lf 136904835899561)) (node (node (lf 1318945) (lf 12215001142) (lf 1318945) (lf 1318945)) (lf 103916399665325) (lf 122610110881943) (lf 61030076833839)) (node (node (lf 8486285992611741450374) (lf 126456051843126) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691389105) (lf 53332690034775) (lf 1007667)))) (node (node (node (node (lf 1597587) (lf 17249018041) (lf 1597587) (lf 1597587)) (node (lf 128105521225897) (lf 119859653066816) (lf 128105521225897) (lf 128105521225897)) (lf 6644392003) (lf 123710025195679)) (node (node (lf 3556941843) (lf 9482770506746634698944) (lf 3556941843) (lf 3556941843)) (lf 62126769446957) (lf 128107132035209) (lf 486444291670442020)) (node (node (lf 120409073885339) (lf 12080685108) (lf 120409073885339) (lf 120409073885339)) (lf 106115288719529) (lf 62127843418185) (lf 130857723322570)) (node (node (lf 8265006124671624741008) (lf 123155503644696) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 35738356211743) (lf 123709622509721) (lf 140203773452495))) (node (node (node (lf 1237127) (lf 17249050813) (lf 1237127) (lf 1237127)) (node (lf 102815948431523) (lf 16644636744) (lf 102815948431523) (lf 102815948431523)) (lf 125907571876035) (lf 9371954918371161129118)) (node (node (lf 47830836371475) (lf 3260685) (lf 47830836371475) (lf 47830836371475)) (lf 8855301943827497320592) (lf 129207314784459) (lf 130857454854342)) (node (node (lf 10805813403) (lf 2031749) (lf 10805813403) (lf 10805813403)) (lf 9150449853405433594008) (lf 8265082710607389065360) (lf 139104396091627)) (node (node (lf 95119098552483) (lf 125355600674856) (lf 95119098552483) (lf 95119098552483)) (lf 106115691372703) (lf 4501428942383386017818) (lf 508966138500743216))) (node (node (node (lf 1417361) (lf 572022031244836926) (lf 1417361) (lf 1417361)) (node (lf 11611234469) (lf 16644784218) (lf 11611234469) (lf 11611234469)) (lf 98530627489893313900199942) (lf 123710025212065)) (node (node (lf 6715326495144419672198) (lf 3195173) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 270245118056103956) (lf 13758980293) (lf 136904835916005)) (node (node (lf 6375858207) (lf 15301640199) (lf 6375858207) (lf 6375858207)) (lf 1548349) (lf 48384015106068) (lf 9298226494919463764140)) (node (node (lf 88859811120685952352403462) (lf 128654940913716) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9371806279240076607646) (lf 12839366271999406604316) (lf 9445818464107210014928))) (node (node (node (lf 663569) (lf 141304358969585) (lf 663569) (lf 663569)) (node (lf 7449600047) (lf 128658296356966) (lf 7449600047) (lf 7449600047)) (lf 44535120453701) (lf 6913040483)) (node (node (lf 7969714099905612644488) (lf 3260747) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101167352037526) (lf 7449731143) (lf 132506789159081)) (node (node (lf 53330676293661) (lf 14362001425) (lf 53330676293661) (lf 53330676293661)) (lf 139100906021021) (lf 118761685827734) (lf 69826438291503)) (node (node (lf 31338833158153) (lf 16912924726) (lf 31338833158153) (lf 31338833158153)) (lf 141300197744817) (lf 53332690001999) (lf 549504032302579762)))) (node (node (node (node (lf 172037) (lf 141303956185305) (lf 172037) (lf 172037)) (node (lf 8560081976655523119240) (lf 128655746220096) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13624729795) (lf 140202833862863)) (node (node (lf 3557007381) (lf 3187075) (lf 3557007381) (lf 3557007381)) (lf 97318524526761) (lf 8560262138234951729288) (lf 15906676901)) (node (node (lf 120409073868947) (lf 12885991488) (lf 120409073868947) (lf 120409073868947)) (lf 136901614297257) (lf 101553901283135817486237712) (lf 130857655943338)) (node (node (lf 11208532131) (lf 131951596797976) (lf 11208532131) (lf 11208532131)) (lf 69823216705591) (lf 136904298930377) (lf 8855513644349823500462))) (node (node (node (lf 40134926082057) (lf 16980484285) (lf 40134926082057) (lf 40134926082057)) (node (lf 129204361715875) (lf 123159664394326) (lf 129204361715875) (lf 129204361715875)) (lf 8412634141899923931268) (lf 53332690051161)) (node (node (lf 84023517438318590189256710) (lf 3211535) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3959857203) (lf 129207314768067) (lf 130857387475110)) (node (node (lf 10805813397) (lf 10201653272) (lf 10805813397) (lf 10805813397)) (lf 4501284810151336230954) (lf 712787) (lf 130307900350669)) (node (node (lf 8412526037914533249156) (lf 16644374568) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 105015911309487) (lf 122610245001371) (lf 132507192107185))) (node (node (node (lf 918828892453732484) (lf 141304358756543) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12685025453) (lf 126458870415456) (lf 12685025453) (lf 12685025453)) (lf 127007083520195) (lf 123709890961617)) (node (node (lf 3246879176145877778452) (lf 3309867) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 34638441930775) (lf 14832771277) (lf 132506789404873)) (node (node (lf 14966595743) (lf 16107233392) (lf 14966595743) (lf 14966595743)) (lf 33539064504365) (lf 52232775721031) (lf 69826572574827)) (node (node (lf 100617059377319) (lf 139650057355316) (lf 100617059377319) (lf 100617059377319)) (lf 292768064666533936) (lf 139103053766861) (lf 9445818464106941382832))) (node (node (node (lf 1712273) (lf 141304358904001) (lf 1712273) (lf 1712273)) (node (lf 12819243183) (lf 139653412798566) (lf 12819243183) (lf 12819243183)) (lf 3837319128084159954952) (lf 7181492323)) (node (node (lf 7969822190145161560200) (lf 3342685) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737953558581) (lf 14966989007) (lf 8855486620552901755048)) (node (node (lf 88521357631641) (lf 2031633) (lf 88521357631641) (lf 88521357631641)) (lf 139100905971885) (lf 6510288983) (lf 132507192090831)) (node (node (lf 3837174995301750325256) (lf 117660227125306) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 106115557105825) (lf 69825498701855) (lf 2072805))))) (node (node (node (node (node (lf 1204357) (lf 8523800663) (lf 1204357) (lf 1204357)) (node (lf 101716705222823) (lf 128655343566906) (lf 101716705222823) (lf 101716705222823)) (lf 9445602264933595545776) (lf 69825364451359)) (node (node (lf 10134659219) (lf 141304224686273) (lf 10134659219) (lf 10134659219)) (node (lf 12819226791) (lf 16644964464) (lf 12819226791) (lf 12819226791)) (lf 114912455614601) (lf 1876069)) (node (node (lf 50031738707987) (lf 3285391) (lf 50031738707987) (lf 50031738707987)) (lf 35737953542185) (lf 14966972615) (lf 61030211084331)) (node (node (lf 106113677893785) (lf 98966247473176) (lf 106113677893785) (lf 106113677893785)) (lf 9298010295745849426076) (lf 48934106505241) (lf 140203907735759))) (node (node (node (lf 1351813) (lf 8523833435) (lf 1351813) (lf 1351813)) (node (lf 58827026571307) (lf 117661166649416) (lf 58827026571307) (lf 58827026571307)) (lf 55530505150531) (lf 140202699612367)) (node (node (lf 1237015) (lf 3350935) (lf 1237015) (lf 1237015)) (lf 132504104607919) (lf 58829979607107) (lf 4058752127208773959718)) (node (node (lf 2214830107) (lf 15033475168) (lf 2214830107) (lf 2214830107)) (lf 136901614280857) (lf 123709085573321) (lf 59930565189709)) (node (node (lf 29139809902627) (lf 100066832859176) (lf 29139809902627) (lf 29139809902627)) (lf 96111964126363120197550110) (lf 1008925627905540248) (lf 62129856946257))) (node (node (node (lf 6198790635083801870468) (lf 69826975227967) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1053944579064430763) (lf 16644751446) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 47833655337027) (lf 436900847076180048)) (node (node (lf 100615985504407) (lf 3162391) (lf 100615985504407) (lf 100615985504407)) (lf 3959840787) (lf 5436448837) (lf 62129454243913)) (node (node (lf 14832607389) (lf 12483354682) (lf 14832607389) (lf 14832607389)) (lf 103916399583387) (lf 5839151171) (lf 132507057823949)) (node (node (lf 30239724216359) (lf 105565196386356) (lf 30239724216359) (lf 30239724216359)) (lf 140200551833775) (lf 122060489179290) (lf 141303419363505))) (node (node (node (lf 1433759) (lf 1153061708313116862) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488486564) (lf 139653010145376) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127007486173379) (lf 141302345441441)) (node (node (lf 119307817394327) (lf 3350935) (lf 119307817394327) (lf 119307817394327)) (lf 4353710854812276670486) (lf 8707854109071898132676) (lf 136905372803301)) (node (node (lf 14966579351) (lf 17046757502) (lf 14966579351) (lf 14966579351)) (lf 106115557187757) (lf 4353827965996922093590) (lf 69826572574799)) (node (node (lf 127005875298467) (lf 119858981978166) (lf 127005875298467) (lf 127005875298467)) (lf 106115691421881) (lf 1135028616763637916) (lf 974899)))) (node (node (node (node (lf 1335431) (lf 7986667575) (lf 1335431) (lf 1335431)) (node (lf 101716705222821) (lf 139650460008506) (lf 101716705222821) (lf 101716705222821)) (lf 9445602263833815416992) (lf 123710025195735)) (node (node (lf 1220629) (lf 141303956119745) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 17047683198) (lf 1450033) (lf 1450033)) (lf 128107668906181) (lf 486445941139456068)) (node (node (lf 120407194837147) (lf 3219847) (lf 120407194837147) (lf 120407194837147)) (lf 101717107974313) (lf 1712209) (lf 131407546245291)) (node (node (lf 7084274890716363292816) (lf 109961363914776) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738356244511) (lf 53332287234073) (lf 131407411994799))) (node (node (node (lf 319495) (lf 8255135803) (lf 319495) (lf 319495)) (node (lf 10994736874783114616866) (lf 126457259802696) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 6778626117) (lf 9371954918371161194702)) (node (node (lf 47830836387863) (lf 3178765) (lf 47830836387863) (lf 47830836387863)) (lf 132504104607913) (lf 129206509478091) (lf 131407277777063)) (node (node (lf 4093878293) (lf 15704563818) (lf 4093878293) (lf 4093878293)) (lf 136901614182553) (lf 132505178579145) (lf 13429734148749316948012)) (node (node (lf 55528894308389) (lf 117659019165736) (lf 55528894308389) (lf 55528894308389)) (lf 106115691405471) (lf 4501428942933745877066) (lf 508967238281003088))) (node (node (node (lf 630813) (lf 572024230805094462) (lf 630813) (lf 630813)) (node (lf 3288703013) (lf 125358956118106) (lf 3288703013) (lf 3288703013)) (lf 56630687899719) (lf 436899747296051232)) (node (node (lf 118208171532435) (lf 3277083) (lf 118208171532435) (lf 118208171532435)) (lf 270246767524986916) (lf 7315497029) (lf 57731139051561)) (node (node (lf 2080595991) (lf 14362402902) (lf 2080595991) (lf 2080595991)) (lf 855787295844155546) (lf 6241689621) (lf 9298240007368016167116)) (node (node (lf 56628540203047) (lf 123157382692916) (lf 56628540203047) (lf 56628540203047)) (lf 9371810785588751548574) (lf 6241869853) (lf 141303419314353))) (node (node (node (lf 139273) (lf 141304359002353) (lf 139273) (lf 139273)) (node (lf 4228243499) (lf 16644866148) (lf 4228243499) (lf 4228243499)) (lf 8486430125394151096454) (lf 9445746397716005126304)) (node (node (lf 101715631349897) (lf 3227975) (lf 101715631349897) (lf 101715631349897)) (lf 105015642742935) (lf 7449747535) (lf 128108474212521)) (node (node (lf 53328528793625) (lf 12482723857) (lf 53328528793625) (lf 53328528793625)) (lf 103916399665309) (lf 122609976533143) (lf 69826438324303)) (node (node (lf 8486322024707362447494) (lf 128655075131446) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115691389089) (lf 53332690034767) (lf 811091)))) (node (node (node (node (lf 1597603) (lf 16712016089) (lf 1597603) (lf 1597603)) (node (lf 128104984289417) (lf 123158187999296) (lf 128104984289417) (lf 128104984289417)) (lf 3615931174303144902723) (lf 123710025162959)) (node (node (lf 29139004497941) (lf 9482770504547611443392) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446953) (lf 8560262142083443769540) (lf 486445941139210276)) (node (node (lf 102815008776339) (lf 12214902838) (lf 102815008776339) (lf 102815008776339)) (lf 106115288719513) (lf 62128917192781) (lf 130857723322538)) (node (node (lf 1335331) (lf 125354526933016) (lf 1335331) (lf 1335331)) (lf 69823350956087) (lf 136903762043081) (lf 140203773452463))) (node (node (node (lf 1368199) (lf 141304224653533) (lf 1368199) (lf 1368199)) (node (lf 129204227498147) (lf 16913072200) (lf 129204227498147) (lf 129204227498147)) (lf 125907840311491) (lf 9371954918370892693662)) (node (node (lf 47832446984211) (lf 3293453) (lf 47832446984211) (lf 47832446984211)) (lf 8855301943827497287824) (lf 120410416439491) (lf 130857454854310)) (node (node (lf 10537361557) (lf 2064389) (lf 10537361557) (lf 10537361557)) (lf 9150418326558640242840) (lf 8855378520966094717072) (lf 132507057873101)) (node (node (lf 125905424130211) (lf 126455112319016) (lf 125905424130211) (lf 125905424130211)) (lf 140200686117047) (lf 122610379350219) (lf 132507192107241))) (node (node (node (lf 1417373) (lf 4686022498755334094910) (lf 1417373) (lf 1417373)) (node (lf 12684992683) (lf 16913219674) (lf 12684992683) (lf 12684992683)) (lf 98531217785703672605851654) (lf 123710025179345)) (node (node (lf 7895918115861830975622) (lf 3227943) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 270246767524872212) (lf 14832738507) (lf 128108608659657)) (node (node (lf 10805829787) (lf 15301927012) (lf 10805829787) (lf 10805829787)) (lf 35738222026805) (lf 50583038361620) (lf 9298240007367613317292)) (node (node (lf 96218610196643) (lf 131953475846196) (lf 96218610196643) (lf 96218610196643)) (lf 1581121) (lf 123709890977997) (lf 9445818464107210014896))) (node (node (node (lf 1187977) (lf 141304358969569) (lf 1187977) (lf 1187977)) (node (lf 4058562945784431853606) (lf 131956831289446) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 3837319128084159971396) (lf 7181475939)) (node (node (lf 7969822190145161576596) (lf 3178833) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 855785096552431766) (lf 7449862223) (lf 136904835670185)) (node (node (lf 53330676293657) (lf 14630920282) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472885) (lf 999917878962077846) (lf 110621361574202983892762670)) (node (node (lf 57728185999397) (lf 139650191573046) (lf 57728185999397) (lf 57728185999397)) (lf 141300197744801) (lf 69825498701911) (lf 2072825)))) (node (node (node (node (lf 303109) (lf 141303956185273) (lf 303109) (lf 303109)) (node (lf 8560118005452542083208) (lf 131954281152576) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 111063963566275) (lf 140202833862815)) (node (node (lf 86321931657363) (lf 3195139) (lf 86321931657363) (lf 86321931657363)) (lf 106114751783085) (lf 8560262142083443769480) (lf 1062977070777794724)) (node (node (lf 837756402579759250) (lf 13422362629) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614297241) (lf 101553901350691461298487312) (lf 1941613)) (node (node (lf 11476967587) (lf 16644243480) (lf 11476967587) (lf 11476967587)) (lf 69823216705583) (lf 123709622395033) (lf 9372026984762365821102))) (node (node (node (lf 79790579942186610048679940) (lf 16980353213) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129205167055019) (lf 125358687682646) (lf 129205167055019) (lf 129205167055019)) (lf 1026930679425286276) (lf 53332690051153)) (node (node (lf 84023517546408279781031942) (lf 3244303) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3557187619) (lf 981897982156300482) (lf 1908841)) (node (node (lf 12684894365) (lf 11275395112) (lf 12684894365) (lf 12684894365)) (lf 4501284810151336230938) (lf 745555) (lf 130307900350637)) (node (node (lf 8412526040113556504708) (lf 16912810024) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 105015911309471) (lf 122060556427466) (lf 141303419363561))) (node (node (node (lf 9961593105864873607174) (lf 140203773386943) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906250925) (lf 128657893703776) (lf 15906250925) (lf 15906250925)) (lf 118211393167559) (lf 123709890961569)) (node (node (lf 3246879172297385738248) (lf 3211569) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 31339772698647) (lf 15906513101) (lf 132506789404841)) (node (node (lf 10671579287) (lf 2031623) (lf 10671579287) (lf 10671579287)) (lf 33539064504349) (lf 52232775720983) (lf 62129856929839)) (node (node (lf 127005338443943) (lf 102266795671606) (lf 127005338443943) (lf 127005338443943)) (lf 292768064666533920) (lf 139103053766813) (lf 9445818463007429755056))) (node (node (node (lf 1204243) (lf 141304358772929) (lf 1204243) (lf 1204243)) (node (lf 16040468655) (lf 131957099724906) (lf 16040468655) (lf 16040468655)) (lf 128106595147973) (lf 6913024067)) (node (node (lf 1269787) (lf 3318163) (lf 1269787) (lf 1269787)) (lf 31339772813353) (lf 16040730831) (lf 9150634525732254580904)) (node (node (lf 123705863954589) (lf 2031761) (lf 123705863954589) (lf 123705863954589)) (lf 139100905971869) (lf 5973401673) (lf 132507192090799)) (node (node (lf 3837174995301750308872) (lf 119859250413626) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 141300197728433) (lf 52232909938767) (lf 2072757))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbe264ac80b0ac5324e15d8ae099230a5c3da4c8f8d821a3a611c53d0afa308a646c5831849322e2fb875d104a201c4264c8990522aba643c5190b1210b423b4c85835e2c3a623c6750d8a311a641c01501162fea640c825109d31fe00a846901aa15e263ec78b10c131ee194840498f3022c1a64b2390de2c8a5b5c6c1100a2daa61cc583187131de0ed86b698df209c6374c75889e31ce28c847698e322143384c6f8be22132636c391109d31ae18282e498d30af41684c678cee1a42632c2e515d60b8a45fc8bf00bd318e1c5885698c315142b24c5f8ed6213262ec39d10a1316e4398ba298b315142f6856498af005408e8bfa98ab06943484c538f421c52628c75b189f19f43514c4d85760b3a625c445182131260d78b0a988f06bc3494c0f904a303a622cb570931310e412884c98831c7c3474c3f8b1605dc3244c3d81360b4a61dc589187314643234c37813616342168558986b0aec3fa4c33835e0b3a618c29707b930be2168696985b06bc34b4c2b8cea1fd2614c0cb062e03ea613c0cb01f52f5e4058bd6984b14f460b4c2388421542610c80b0a7a2f5a60fc1af05a530762bf8c0695bb203c56e4bd98afa2f6260dc58117b1306614b87b0982f10b42a84c158eb21f62609c53d0aa130463ac86a2981f1d744264c0d8cee1c843484c0b8eb22182604c31d05e9301e29e8552980b0b0c601c53d0fe930060f386bc97ff079c35d4b7b82ee2dea5fec4c10b7d2fee26085c697f313042e24bf78ed61a8a5fac42d0aa92fce3b586a497e30c342074bef871a0b925f6c5410a862afa54ec82d1539227e487889e97d705d445ec8bd00bd2fa628c87ae97cf0aec1724be582e20e541f14097812e0b425f1c1770c992f861ab83de97bf1fdc4bf4bdd83c20be2457c8af00a52f6e0f08bc497b314f444ec09b0aa5226e44e889a97af113c2b14bd581360b42253c42d0d1d08b6114822d0b6216bc0818107094e129455f4bd38722214a5e8c7e7179f026c0d7830b05a523ce48688f2870b106c26a844087070e1402b8382979b19d433b8a790ef22a025e5c315179307841104b1f86f62c7a5e3c78503ca1ada5e2c31505e12f0e2318a349783062c2f1866c977f218443283bb15f92e3e2358b8e977b139402e85e30ea92eee270843a977311a45dc86b50af21e143c180d300d92ee600b84690d6a1aec3c281ea976f296c2c98a3e976b13842204baf975e2ed44d686cd14592ed636886cb13692ece3c287dc975f2ebc5364bb1861600f40704baf94661b3c4dd4bad975628bc36789b697571b0c36289ac975315cc2418578974f05640b2840a95a3177c5684ba58a0a13e43ee486987721e244344ba3876e21925d0c329031a03ea5cfc59f0ce12e7623086b483f7070c0fd4b9b855e101a5ccc82711c52e5e3ef827f0fa92e560ec82f4972720a44284b918c2e117c2bb4b8f8f061ad25c6c75910992e2e0e186bc9713111435e4b8783860b8a5c2c39d16c12e0e1cb884e97030e5c1714b7f8ef62bea471c809072e21421d3c05f074e230448388e296fb0e444284b33889e1a8a480cb33126513be27684ee918b2404453c05f114e23125bdc5190c992de62a285ed0b612dde3f9855496e320145b84b75823a0d4a3a3c74700b92dce142834a96e31dcc4264b6f8ec221325b6c74b0fbd2d363a58b4c96d71d845b4c6750d452d9e33a86a896cb0eac1794b6383c21ada5b0c5f7100e21425afc62b16bb1e544304b5b88c61ad25acc28700d92d5e22286a296ab186443244ef89de21325a9c5eb10992d462c88572969f183c2b94b4d8e9a01725a5c4630aed2d2616182e2968f17ac4284b4582d20f4a5a1c85109ee213a5a0c36b06992cfe3b3884c967b0abc2064b3b86e20d3259cc60110a12cde010801d0a7a155259ac6210976171a599c7f7126d2cc63c08862965f078417a4b2d8bd615ca595c30d05e52ca63128578964f12f42e34b2586560abc1104b238f022182590c5eb10ad2c7e1bc805c963b188c2bc4b1b889a1a8a46bc90b11ad2c66229856309ee1a8a58bc4450ac52c5623186ba9627007c00d81fe91df242c47745ff901615142ff84530ac52c4629f8554961f0aec17f82d2961b10b43494b0b8cea1a42584c82b160f14fc3fa4afd8a122bf2582c7970a1201b2581c2410e392c060ed86e30d752bfe3bc871c95fb0a2c0364afb90ea218257cc4d90b892bde36087e90fc22bd60e586a495e708c41a74af18f0e2bbe437886095db1c843474aeb817202dc574c1cd039e2a86550800495cf0d242e34ae5823a170a571c3af06992b8605882e495bf072c1714add8162159256dc4e50e292b66419886095af217c1a64ad590de1dec4314ad38afe154255ec00503622af2568c5dd00b92b3e1e18352959b0dd455a4acb8e2e1c7413284d900b92b265628a62958f0a1c0d14ac58fee299245ec8bd1163014c450c8a111612b0e3ad86a49137226c0024ac1897a1c6a55fc005157b014c44d890d115d2aee4368860957309641a54ab790da218a55ac7430e820172559c4bb1563189c2df4aaf90120e744274aad88c615c2555c42d14552aa640586a2954f1164552c4b7083d2a8e41988649543017c44f890f11792a7e45e805e953b0b0c3fa4a9b88361c5254cc0cb0ae92a5e0f086ba952b29bc53c86c1150d2a4e523857d14c5) (ReplayFast.packedGroup 6 0x13f429b49658cfa20145f9496187220e744f0495d90a2253c671495b929e25664f88c0f13dd255e0b1811e92a727e447189de92a319dc347494f901231724a5c50b0f4218ce03386368c5f18cc034862e929301940308636928f1efc3e487149287059c06b40778d9a29ba024c07700910156009828104860154006494181a20bca49fc2b304be24f612987169277016408f4931807200dc35e492f8e2a24943ab4921833e2482496c2bd12570c1c6194927897a107a492c71504b21c72491c80d1239248612a81ba923b0b0c1c6830315bd246e2bf8c20803324c400c49179246252a48ac91d1291244e48b8942922324e44a3490f924e2502486c935127d242e49d893c920f24bc48748ff9242243247cc915121523d6488890691cf24b447f48db925623e229dc91311e901ee48d88e680db249446d403387562d02011c0230065009e013853a809709e403d40498046012a023c023008d010e0118048805701bc015403f80de00fa020c06f008500ae0158040807f00ac01f40438056010a008c01100d9003e007806c801b0034036401992ba00624a5c94f003125264a480189287250c00c494792ca00624a0c953003124fe4b08018927b259c00c490f92b60062486c94b0031242e4a08018920f24f400c48ff92b2006247cc957003123d649f801891cf251c00c48db92a20062031c063003101860308018807300e400c4037806e0062019c033003101960328018806b00d400c405391ce014a002c8e70009017e47f805e916b241c45a48a5920e229246ac90711f1232648388f49147242c45148c792162322456c90b1159230e48788da9183243c46a48b9921a231a02fc8c300bd22d6460805e80a722e402948b39166014a452c8b500a5001645280049147228c0024c65901a3192116c82d0459343633b8b089a131b0c6604bb980222ee258cc80b16312bae0168aea95d300bc5744cd38072334a63fc01118fd2efe01c8bbe9a07202468c4cdb9012336a66bc80f19ad2f4e4148bd2970b20a45c24ceb865e3432668c6c119d5330e01c8cd098930cbc6814bc1862e33225ddc6c5189121a643e8868976b22245e04b0580722c1205ec02d01790a6e039829a82f301c40bc417b80e205ea0d9c01f036502fe01680be817700b405d41d3805e074a0e8c02f03a1075601781d488ab00c422a44578062115a218c0210861146e03a851a8083006c020403f803600fa28fc0750a3d147603a851c8087006c021453b84aa342203dc07b1aa501f603e8cc2805300a45dd453980522ed229bc07d0a7511c601c847088db00e4236446f807211ba21fc029087d012e019804a8a6b01f429a42b980fa14e2050c07d0a6d009601280a08147009405142b380f60aca158c07b05610ade03d82b6831f01ec15c407980f2063a0cac0790329011e0198046809300cc024419180f2064257ec03915f9035601a80d481af00d406b41ef806e07ba0f5c03703d5036601a80d8887700a421d40a5804a029215ac07b0569070601381c0832701e40c941f1806e07c20f6c03703d911060148440887b00a421e44438052110a0dfc027037d06f601381bc8377009c0dd4cf380f233ca685c0251a15327e26a8c9e870b00a41c24d558b2615c26a9c253056935460bb830907bd353e0a385e91a9b016c1c44d4b808a03ea6a4c4bb0b7d351e1c5884e9a8b11ac35e4d438cde19a40c685a89a83113c3008545192934fe0c3840e9a7b142c27e87dc9a771f5c27f87de9a7312ec3c687149a6f12ec2864d3588c615e2699c5910ae134c602280fc9a5f18044264d2d8e221712695c135081134a60b1834c9a4f14c43374d258e6e1ce402e4d2384720d2a690c46b0a1922ee45d805e9a3f09641224c4f889e313a68ec16d0c9d346e13a827305c534661d28d178bfa214245bc05311fe22da68ac6011a2715142b146658cca1f7a688c7d709be1f7246fc15d081922860c5840a913f227c00242998532014c45088de9a1f08fc1a54d0d8dee168c4114d0b811204dc0514d09833e06fa683c04501e534160d0834a9a0701142d180fa9a031e2c4354cff8eb21ad267ec80d039a1a043524cfb8dee165c4114cf984820d2a67bc45b0ae933d6311886a99e7055c09a819099e3061408d816a99df04d41a64ced8dee208a3a8c8910a661f723a4c353069604e456547478e921d1a3a7c74f00b61d42475c90d11d533ae33a88050ec21a92674c1e105e1339e3668c1899cb0b0c1ce833e955f2abc4278ce387222782670cce11012203c5254ce193ca201c4fb4cdf94fa201c5204cdd83ce0be21e7c05900ae1d4a1e6c3cf00ce0f3266dc3a519b3182c4284cd78162161c2b34cd5936629845338a01052e0e441ee4cd388da13ec28487d899a30efc57e4ccf850a0912666c5e10bc601721c0c05900b60e02665c57d182533261da80c705e5331e4068cc58cfa1fd2661c4df0a69330633a84a6997f19f43524cbd871a0b8a5acc03716b132ee3c483c310c532e615287890fb932de4fd8a0113fe32d62c4853f182d32ce17f8c3299630af415d89de995f25840364cad82ca15e2655c5450fe932a633a867714e92a764078a9c994f06bc3484ca5905a328a45dc90d1175328e15e87f49943113c36186a2993f106c2604c9d8bda325264dc05f0176230448388ca99330af41674c978782)) (q (ReplayFast.packedGroup 6 0x36744f9899f1b3606bc6cf88509b4b166423185749b3f366c2f585f7148e032c2bc8573088a15ec2cc8d9f146936860f3846b1b05367e367842d1b4618fc23b4d9d933e27cc1c589551ae60bcc05380cb1af7362c5234d7383fa2a4a4aac5f703fa291a289c7f71b3e26f4289838b07420e741cf89f312fe24d46ce8d7b109a1d644aa8b710ece1dbc53c8a8715021cd438a84b5163e21042ef8ad11ae60ab40528317080d25566ce8d7b109a25f44af88bb13e6366c4be89331b1236446d08955115e291c2178cca9af727cc2fb8a4712ab0af4169809b12a9144e6ce82bd0a2615ec549857d0b12162c51a899f10a2213c2f585fd0bf615cc06589f31af62c3a289cd9d10a2213c5b085eb0bf617f42894d7b948e25f44af80950136267c6bd859911aa27ca6d1c42d0d9e15443f78b0c8a27291c6cd897d12be24cc15e8d891b220b4c04a809b133e35ec4f980cb0ae615e42cc8445146a10b436784770a2622c454f826d04e607e26d0c5c912fa257c4998d91193225bc1aa8a9f10821dc43b48a810e6a2a1a6cfc7f71b3e2882212c541084a15426cfc35719321fdc4de8d9d835e366e3fe8a6e9b330af4168809512be25f46bdc2e51a3635ec05e4d978b12305a6caca6d0eba29aa4c4c32d063226226c9c1c312c936461ae81ab1931363e2a086830fe9363611b87169b1714f42b24d89857a0d7c6c3c09d05a136160ae840a9b07004400680369b0300f423e4d778e56145c3d74d7390762b4438a87170b7612ec25e8253046608dc498800d174e02326b6ca87035e01dc6064cb78a06327a002c00514cf276c3fb89d8800b00145338a62958b1de435a4a67958a00160028a5d952223ae3fb8a8e800b23ac002496f8ba6174445848eb91d625bc52b8a8d0be221444a7838b072225144fa8a2313420c640fe496f92de17c44b84a518ec23222526c2bd12ef0c2c61e496f92de25c63fb8a5492df23ac428839107160cec3fb8ce3144225144aac4a9133d25162e589298a7e227248cc5410a86226a482c6cf16191536349854d05a523a606580f6913b162c44e472f8e5e014c48248d5819615ca464c1790c9d1c960e481c5154118be4de8227150d12a618b81fd81960bca0eac1ff03fa06640ea447583962592002c00508631ff43fc8a8c8827143c32342918a7a158a13bc57d0afe28aa113c297060e0f720e6c39d05c90536284846c824f1b5435a41098e4a22c2002c62f0676001203fc107157d01ee03a80710c9901b633b87f4800b049c1c588e9000a26a450189c5141a282c4ff8a0113fa17b42be853f0b960e2c55d8759051601b4084882b140e2dfc3c58791141228143668c9508a2114c4b78945123225c42b286490d4a05340e481cb038a2a7c4ef889f079201fc008800f00f5042655d875913fe28044fe85ed0afa14fc2e585630aca191c324814d09d627fc29f8a010b9625bc4a28919196e15442a985b10b5e11cc2178429013a026c04a8109119a233c46388ef1146232446a88a5116a02ec6c081cd09521474113829104ed01b633a8677140a1e2c5034005800a01b452a8a630bda291a036cd75158a17b46b84005800a20bc41689b114ae294c52a8abb05161e2c3c88a5100da0eec1e48a151246279a036c97700220034007806c800b104c5378a93148e298c4ec800514a9104e6bb8a4d14b6274451f8a4f0a7a0af42b187f50b96191c4aa8929082613ac2a98551012a11d42638430949b35d46b88a4d000a35a2526c53d14ca273c55d82bd0fea19d433b8a5c91d3257452688eb11d229664288a8e949b25745078a4d10a123a6475895d11d2214452548e991d623a44288a5891d323a44288a7291d335cc474885113b923a6428800514cd049e6b6886512ba23a450789fd140215f440389ff0a7e29342e5896f128a158c2b286470c92214442684eb029a09d445a88cf0b6204260a68083024e04226c0c9ff0a7e28042e58cb70aa211cc214845691d323a46ba88071aff1fdc54848e991d623a46b4c7f713b5253633a867b1ad123ae414882f14b123a64a687f714e110c621888e911d6226c34084569afb0e7c64d4d7b918e22fa4a6cd71129a35e63fb89be929b25346bbcd731aeb1fdc5244d738afa2b124a6c95d129a2b14002c53f0b96158c323890109d614fc6b9867b0cf219d40188551180e10b404a80049ae714fc6514d69806213c4002c457000a23c24a6c1af149625d44a68a3d125a172c509894f10a227941d0839f063235a26b8c7f714ad35be2e8842f0aa135b64328d6c94bb29743c58a5e9adb2a4c4ae8a8f149a298c4de8a6f14aa291c4ec8a0b125a288415e81af12fa257c6718d6d05f60c5c61e899e9adb201c49685cb035e21441d0839f1ad335a41858d6b8a7e172c323864909de22d44698179024e16c26b4c64902da10241aa8c98925b0d5c4964a4d9052209c4ff495d92ba35a45268601147935a62f885f7147525765338a4b0bda29624a9c95d12a5359e11987189acb18ac31680109ac713f4283849e9ac326ac3668a1e9abf09043a44d5d9266298c4af897d150e267c324864702e605bc6adc5170a2222f26acc1630241355e0ae81909aa70a1414481a29a33079435e4ce393e6282c4a78a8e98bb0904692871697e7349438a4b4180d6140c38e892504852b7e36e86b493c300e401a857492cf) (q (ReplayFast.packedGroup 6 0xd7c6e44de9885e1cac6164de78cee2bb26f2c30b057a378e3fe809b183e29ba512c005144a18ba6f0c5cd0aa118be51083910c5d377e35a87fd0e01376e25d84b5014137161838a209b6b376c5104dab86ae30c26c0c09b0aa9356e2c88aac8c5f28841ab862e944b222454646818ed2213a002c00513b61fdc34048838e561ed2340c00513b1071634081c50d49220620d84d50879001603d8005152222044e08883144a1fe46d54cd5915a22ca440c07b151d133e28b84cf0f5d111e29f855082f3111c6ad407b82f2001403d888114c926ce15e8d72910326cc19d88831102285c1ab830719a935ce1858bd49ab7151c2b1498580ea356a0bcc07b10520af40028179137e220c4d583911ae617ac2fb89af1b5a26142cd8dc7134e35f617e8b2c9ae7220c52689aa82f301ec41482bd000a1fdc0bc8a2307220c1c6d689a1149a17dc5248d7d0b3636d2526c391172505e64468a8907ae24dc4c0896302f217ac2fe85fb0bee292452689a11afa166c4fa857105fe32243b487611b22362454f8a7b1ab625bc1ae84630c9e162451b48d38dc22d6a0bcc88d15120f5c49b898112c620a4428894f109a0e2c1d0839f13ea35cc3ac87670ec222d453d88d31b8a28dc2c48d81134207f40bc8a489b8b260c49c86e10d6a1adc22e846103ce07a44888d83019a0bca5c4c8ed08a905e628c864d171205e26c0c6d10a32162c414884d0ece37646e2842b1b0137762cb8aac9b8b0c2c04b8d91116136661c8822786ae089a6bec5eb0bee371c5244d7b8a0213022a6c54d0b7d35ce18c888313e935ae2e9809d180d3576234890c97872a0433b8a6e9713146461c812d0c9925562b98641814e0b9231ec1c3171115360b185c486bb05e445a88d283eb07a435e41a783c60bc203dca63000a01ec0d381f5128a29520fac82910a20e441cf83a1109a253c5468a5512be25f44f9899f1442221c543876114f235ac2c48a931b3e28d20d3c5f114a901ee002807b0a9a26f40d3830b105221441c8839f07422134546893312be25f45108887150e1d9c4aa41a7905221344288391073e0e841c5894f057a2a34499895f12fa27cc4cf8a211ae6221c5438767153e25bc0d3835d0356291c29e82d5012a07d22a6c9bd0a9a0c2c31e864101362f0c03780e097870c2c2fd85fd10522a34499895f1786213c6d68a21110e2a1c3b4895592aa2a7a5e1c95f12660c2c2fd8dd912ab36444b7454d8a9a25f42fb85fb0bfa2a34499895f13e60e7417f8c891b320d5c1ae8a2112de221c54f8769150d15362fb85eb0b9220a415e899f148e032c2e1857301fe342c2cc8049034e153451088c986ae0cfa2a6c0cb062e03cc1fb81fc834f0e2c1c881fd062e288203dc829000a0cec03d8ce3137a069c18585fb0bfa0af42c5809b11922a34499895f13e60e746448dad1442221c543876912aa2a7a0d3c97d0bee17ec2fe85eb151a24cc4af89f3148e0e7417f8c891b320d5c1af835d1442221c54387610ed229e445d8d5b11a205e4327857b0b122f0c2b8407b800a01ec0d389bd061620a44288391073e2a3451088871b22162c06d8d5c834f069c4de4097857a0d7c04b41a7861617ec2fe8829057a162c04d88c91af6213c546893312be36b45108887150e1da46e18d911b120b4c0d3854c9af7026c18585fb057a24cc4af8dd912ab22746e282d280f701ec4de41f59afa159203dc00503ea20a44288391071635cc03d8829109a21441c8838b05b62a344af899f14420c5c4438a870ece370c6be81fd1af507d62f58829000a07dc4aa884f03ea232603a80710c9d07de2bd8a9311aa267a0fac5f70bd60af4546899f148e032c2b985790b32111451a88c906be02746c482d5060e07dc0fa8a2108f6221c28c8a8691932a344648ddb925a366a464c99f0bee291c2fd85fd0bd6032c2b98599151a257c5108a35110e2a1c3b48519117623224aac391144225544cf4d73944235cc4cf48c991a223226ecc3a1073e2a7a0e6c2c3039925ae2698534829f25ac0068011001e23e2041c14f0106042a6ebc6750d8a1a4a6eac00f0a75374e007890c9ba30ab43ef4dcf8ed629e24aac31712a937360d38abe9b97152404185649b93027416a4dc78b3623526e2c1a71b65370e2a180950aa513d627a856292ab0e2c4aa4d73862e35ca2a6c8bb0a9a2a7a002c00514cd37063ae884e9b7b1b745ad454d915e109444f45138cf619e444f40059592001428989bf152215346de89a09b7f0e446d64dbd949a2a326ddc96f113a36ce2a08543113d29366d98a4c9b7306841214d7d874235f22a6c9bf0a9a2a3417f89f5060e288c17d8829130636bc5248b610a7a15f42fb838b1b620bca2a6c9bf151a15345118db7925a23aa2a6c9bf151a15346d9c1af11d71fe4538454d951a0cb44148983057a15344758db31492166c6d78db593ea2cb61728851014e2cb26d9c82916c136be196859b1b5e208a475c38b073a23ac4fa8a4905e617dc2be8db1814e15922a6ca8d0ff229c419682bd0fde14f4524859b10461afc2a64daf9782032c2b9857505e60bd431086b10766003c0f648eb87160e740fe89f48a270014289882911d5144e28988ea9b5b0d5c6a84dab925a29ca6d4c53d1495369e512838d13ed144e3fb85131379367e0658da49b3b17dc6c545138a260bec3fb82ff0616) (ReplayFast.packedGroup 6 0x21ac3df88649d3b0c5c0658b649d37032c2ca8b4e9d33019c06b4e97900a001274ac28703d93a4e18b818d08093a460f682f89d1f21f4746c3b710c53a2e1388e8a8337066c0cc82ce9d1709ac1ee4b8785760bf45c34e898a321eca743c3c306953a161b082cf049e0f72042c09501093a0e41385f111c52fbe15d82fd17dd3a0611f83529cff20ac3fa4e7d8ade126273dc4f30d4539e614087169cef16542b94e7591ae074a739c23f0e3939c614583d29cc71fdc4864acf847e2b3a6c3c24506a12f861b18d868c13187443d8860889718242258562926b0bf41c68be080171d746404009850a0d4a003c00b0012001c73189349cdf164c2b94e6d8bee38aa735c88d0de2208a642c09b190939a60f586b69ccf07ac35e4e658ede22ea1d2c34b05020912056c809074a02b41724b9b910e2e6a731c7f7122139861ce82c31c3d377e2d08dde9cbf23bc22b4e5d8172159272dc11b0b8e1c4c1a94e598d9a303272bc3b11cab0dac1a54e5387622192728c27f05650e8641483a11a2d04ce4398bbe82570f8c09583dc825f21c4430412d898e13246094129825e0f7c0968129180d04be099812f180d393e2cc8572967f182459f460d831a19b4337859f0c19393630988649c9717b461c4e4983ba0ecc17b4e478e220d3a722c23f0e2d31b64148c6c9c871de46de4e4185a61a342ac4e3f8c3a2bc271ec6b50d761e140f54b2d90122cb271dc6790cf6226a71cc1cb101a1a9270dc44f0cfa386a71bc53d1c6b160456e4dff835e1b346ff4e338dc211b2718c3b110f22192717c6c31c5b19d4554c44f15512afe2178429157d38ae2be8e298a7a2b72713c4a30b5d389606380f29c4705841e54e21860a387e4078ae09c3b05740c94e1b8eb62aa2633c1b118cd386639f873d00b9385e02c80570ea9385637884a09c27113c66b4e1188a2114c550437f86fa0dfc02e4e0f8d921aa2706c53d0b023602705c533093d382620c84709c0f14cc3394e05869a095c1a94e0382ae19aa700c6cd12a137fe34887f1059d37f60ae807892f30f041a5490f92f2003c006890e9bf7170c2e3814709ae01726fcc67b057e1fd255ec1a9157937de18982f09beb21fc5aa4df382be03520aac155153d37c60f0831d043d024604882c105a137ae377804509392b0e33e8ac29bcb003c00880349bbf063407e4d798c0a2dc25d8c43b0d3d23a63bc86b6807b0e441ce8097057a001447487f713ea288c01e8355176216846b989a09763222c18c88230ff21b6c3788a7114f628dc0d7842d1bad00f63fb888b073a27d41c88a23063224dc4c08963071620a46bc840902da2ec42bd85930b3a00f25d8c09b0632208c3788a370b1a2ec24bfc1af120923a604b800511d2377c54683550af60e441ce838b057a221449a897f13e6288458f85e10a6235cc4cf859f0b2a0c5c5238d4305e617ac6f1c0a71b15377e5468391073a0e2c15e888513e6377c51048e987220e741c58097057a001449a897f151a28844428de306aa2c7c2f085310ce606344744de3910a27cc6efcddf133e0c2c6f14dcd8a6219ca6ccc53f0b6135e64fa8a23134222446ef4acb855a1f6a4bbc60f1bd524e612e82b291d335cc4cf462f862e23a204bc62f012e35e2215c29307b902ae1848bd4812f18bc00280ab0856025a306c4f9014110ae2f582bd0fee2a2421587f914e206bc3068a490ae224e44bb89a09273223c0c6832d0cda19c441184dd090a13ec05048c588fe106421e460d911e10ac3fc8a71035e260c49b89391302258c2f5860b0c12180452b860d061626840c6866d0bb6175c02e824d159637244624acb905237d2462c6cd1be118363fc8a710d9a24dc4c089631be510ae49b898112c620a42bd85a10b2616744d0803d949200f451b4411918a1832055c62f1596025e3fb8a891b32288a01ec03d0a7a026c18582bd0fea155406f82d3012e36442158411015637326edc41d0a0211b26dac66d0ce613f40504acb8c5e00143fb8ce3130624e44478829067621444a7884d181e0e2c4fa87590ec22a0c18c8a7b05e207a449f840d080e062c1c38257159530360d78c0c9b372134607876114e9338e3fb8a888c5f18bc4de4a258c36185c6c146d1811e1552317c62f1b6a28945438a8d009220a415e800519c628d43688d9b148e37943fe8a6f035e376c54086771619376e51a86d112fe24d42f58ddb14aa181c302897d12be24cc6f9c8291be637d654f8dd90d0137ce6c88d891be337a44584ddb8bb2376c2df866f096a062c58f8ab51081366e2f5855b0c0229542ec8d9b0a7a350c6ed806d1501376e6ed85be9bdf01d403987b2873f20a41cf86809bbf063418b840899c7377c52387fd14de06bc6714de586160bfc4cf8c2913e5338e0248829057a001419d8ce3185237ba6efca350afe14f4414884d0eb21d8453c8b171bbd30a60c68595185136d66f28db51519379651282bd000a37942f58a87151a37c452385910ffa29bc2b8844508c62dac53c4deb976a17646f68deb0b8537c62f5860114aa17646cd81af1be2167c6f74df1835e19b40c68def92ee267a6f5c185023e022c5a7402d806200b42b34de5944a2a1c5468829000a0cec6f2899f031a37aa6f6c5d90c1e19b26f5c97f126a21444268c0f19c60e2c3ac8a81062e1024206837b159609e449f4dc9857a)))) (q (q (ReplayFast.packedGroup 6 0x20a44ad4ae1900e2b821aec07106b92abe4148aae815f201c0574b8190122e02649c80f1925112e403844a929b1b346f44415882a25325a0c50b16812fde33e8bf69e0319dc7804f058ed63c1277dc7851df52ce64038b389db7201c60f415580ea05526bcc8271af1253e414894e99cb20a46724e498f161af26f9c3151c9136e61408db89b0714047924d6d833e3b6a63cc08b1be5303624e84fb0941239e4c1800f001a0044473492b8fce24aa48ac983001e00340088914960b202c4078f5918f230343fc87f70ff629c453d89db1ada0edc5828a229adb260c3fb87fb13b61fe453882f305e233a40f481e7137e35b43ca8d83018e3d7a6b6c98310c621ac40881670d6a141c6c14b058fce0f241e08a0d06ae2c1449589be973b2e747b24b05930607843718b04981b260c63c880f1eb2202c53c8a8d0ffa1ffc53789d91ada28d47aa8a21181a0f241e08a0b1eba3d8c4de86e5160b2d8c58286ba9ec724b45374f5d8782282c510880b125a3d5a606c80f1eb231e44058a79151a3d5451082f1181a3d5a761c08b1d853d564c18ef5076e21cc62d82f305e2218c0b38f549adb2a343ff89d90ffa29bc3f1897f1ad93d560f387951b0535b64c18a8d0afe1ff4537842d0ffe27644058a7918f2203c7ac89bd1eae33a417a83c9078e38344cf80c31bca1e545b186bd0d7e1b7c2228507150e21844388c7314c531e64078f591016156c7b18a8d0ffa1ffc53789d91ada28d47b383551eba26f47ab8f55062a28841ab8a0b07820d3417c815f18f2035a7aec7fd14de28d43ff89d90fc625fa6b6c7ff13b21ff45378f5d1ed20c5c5108c0d078224b45054c0d8ffa29bc3ff89d9101629e46b6886f106220d45438077125a282c1a68c0d150239143c5886b0e2a058c2818f649adb29bc4318ec70f0235b45404f698ffe27643fe8a6f17a2267a7aec9830ffe27644058a79137a3d5c7aa86e5133e1aec35b8b0507923d7417c887110b220cc0af8a630b8629542e58c1a9ecf0bec3f3842d186638347aa899e9ecb260c0068011001e24c27b1c80f1eb21fe43fb8313063a0c7c53889db1ec326fc7afcbd113413d764c1886510c62c143598f5b82ce0be27acc9f50fee27ca7abc9bd03c229e27aac31f063626f25acc98316b13d4e0078d829ea32a446ce8a489e9f070c5a44c4d85fa31327a6c1cb1dc52fae0b88bea9e970f041784f49802a047a7a3c59909413d1604d830105a13d0e2fd8b7097bf0e5c771498397be260a7a0c2410e2d3cfe0f080cb05e93cf60ec82f09e77004c05149098dee12823bbc9090eed3ce61db8bc49e6f20a44274f358d8a3cba799c0d71d293cc62fb82909c133854704849e9e5f19d43524f2d8382068a6cec57d1b393cae39688ae95eb202433a86c515e93ca63ae8ce69e4f088c110819d037d3c9620e846e9e4725bc4554f218026047a0a8c85102a2159245ec29311793c7e0d0835289ef0c1415d8ae0815f02bc305856489eb13dc27a44ed89da13dc3d74f1d8eba31b2570c39715c13c6e25e85be952f1b6454b420d8d7a1ad4106870082df05bc3244f1985f208341794f17823a0d42780c6cb1e013c561cb88549e271b1c5f44f11823a1712787cd0503d53c3607e80fb010e0362785c49f1c121282784c2af0fad3c1e1bd8ab49d2b0bd474a82f29e0b20146404025802a00921b7c2410e350db61b6836f00b924264538908958f1c341318ac70e91262619189891836270a781c28b07aa01a43cf4d59827235622c3c58717ad3c0639084a69dff13940a3805c9dfb04d40904efb8dbe3be60ef86b69def0eec4324ef590e63bce3cb8ef18772218a4b6c96d001e003400889129ddf221c15787de9ddb288c5068cbd13e93bae29988910ce53b9e35b8ee70d693ba622e80389dcf11740f3803897170e7464482e30eb22e2a6fdc57d1bf525a64b4800f0022003447a4ee58576203c6154ee385760bf41714dfb82ea174c32448bd852a22f2003c0071bf50dfe003837e944b001c5124de5800e379270cc0071c3136860038da09b07001c6c14c5d800e31726afc0071abd018e00380629293001c4a44bf3800e2fca030c00700c100d6003803480cb001c0324037800e00da4f0c00713c100e600380389263001c4984747800e1d1a666c00719991d2600387489a4b001c6924bbd800e2ef25a6c00716992c7e0038b1e95a3001c568405d800e017255ac00715692b360038acc81c3026c0bb8ed11d7a03846dd88ab00813b860a3813b069d3b7e2278b6a9c371b1c70d4d2f904e34ba76ec139023d3b6e12a82429db305040c8415589da055276bc60b0736215276ac5f70c8d2af6217842915793b4e18a83ab19d13b460d482bf05a53b3e18a82f69d9b026c3f84ecb81a60bca764c6f3104537d61db8df49c8b1e3c7224ec78f16218a762c86f10c53b0e0af80d69d831eec3374ebf8dbe2d8a3f8c6cf0fe13af61b081b105ad3aee31285729d7311bc2bc4b5796ae15e275bc0d305f139e673c81ec9cc7398c4884eb384861c5a73cc2891cf1307e2a28eb28fe306bc60f87f11619108e21186790d253ad63e982229d6718042b24eb182ee0372757c0a707160bca756c3c110c52ce64138b389d5721bc4324d9d900e36726f8c6e31be13aa62df8ea78a161c52752c6b30af13a8e35e82ef0af13a8613e82b49d3f) (q (ReplayFast.packedGroup 6 0xaec15e89f5141a161c179831d06a606840f649898a7a0d541a68a0d06ae288c2048319065a26245eacadd13412cce3fb8a650ff229c433a87fb13b62ccc7ac8bd51f22324c51183b1077228347b9878710c218ac3138a4914ae14f4659c82f1dc9324e7c882bb071619d41eb8357141a0f0c7b9878710c217ac31586270a06292452b8c9318062684415891b150628dc49286f119d60ac469e4bd58ff61fdc4ed87f914e219d45328b331eb20aec6598a831972218414587871ee60eec0b283c51446283417e882d1efa29242b9859b17a93df615d8f6f8cea300a65cc67502d232e47b9862b0c4e292452b853d10563b9265cc2bb197628344168c031492188c5838a5699671fe43fb8a710cea29945998f590ff6276c5bf877b02d232e47b98cbb077232cc5114cb98bd61fec3fb89db0ff229c47c7850314921c5438f891b1f0132ce5bf81690ef60aec1eb82fd079601ac14187170e3e2eec4df86f3197201f46758bd597aa2682599c38b0fee1fec4ed83c9076e0f1c1e08f73144628343c38f6f057a218452486270a7a295c41787f496131fdc53d8ca114ca2a245848d65166627d47c4831d1966218c43282f105e61e440b38f5c99673d9c3fb8cb314921fec4ed838b07920edc1e08f73144628343c888611b5a17ac4d08f7f1ef93e263fb8d6514f632845328a8916122ccc4fa87fb13b61fe453889bf1f120edc1e08a23125a28327c4c7f90fee29c45848d6514f632845328a89166627d465986c110c621943ac87910b0e3dd60e18f2e9ecf0f1c7c24cb39f1e3d9c43187931ea92cce3fc87f714e21fec4ed82bb166629247c48f75196626fa7c4cf8f0ff61fdc4ed8f891eaa3dcc7c8c3bb078a288c1ab8a0c9f131e4c7c48863141a0ee41ab8a229eeb1fdc3fc8a710ff6276c5998a491f1e3e443c98f8910c628341dc8f7514453e463fd87f713b61fe45388f551ee60eec1e28a231eea28327c7c62b1f1b1e444304f558fee21947aa862d1ee53e261e18f858f26218a7bac38d1b5a26842cd8ceb146e162421685191eea11142ba80a717dd3dd6360847696671b0433a8f7510ca21841c5875905161e447b983bb078a288c5068c931342248c4df8ceb166628da7bac57d0a7a0aec33a85eb1efe28dc64a845308a21fd47ba8add071626844318ceb0eb22bdc4df4f75857626044b1893718ca319c17f8f75137d3dfe2be8c2096131fe43fb8a7114f62a246508a650cea1fec4ed8d6515061c847bf886310ca17ac285879d050a0a245848a490b0e14f42be8f59192a113c7c0ca371c6e26846758d59977626fa584c8650c46295c58482bb057a27d450682f912f20d4c0688d589eff1fe43fb8a7115122a0c3908a7b0eb6328453287fb13b635947c08f5905763dfc5248de9146e165c7c48f8b10c2188c7c24f8b85161e727c4c62b1f0f117c2b84f859a1a295a7bfc2bb071619d429e8f7f14460ec45068f83905a1fd27bfcf7f19270bf46494f8187161c843ad83b70782288c5068bbb1bd236b47bbc9bf146e3dd667589a09943260c3fb8a7b0ff229c433a87fb13b6359443b8f751eee21841458ca115fa3dcc3c8878709fe2a0c54487210d822eec34789bf084210b451b859d0dee125a7bfc9a11cb23c044df8f7d99d628da7bdc3011c3d328643b8f7710c21d641c587f71ed629243fd89db0ff229c41dd83c902ca056c1e28a231eb2283465882fd1942387c4d04ca18cea3dec6508a369ef731247bcc92d137d3dde3fb8f6b149214f443b87f914e2260449b87fb13b617ac30e81691ee609a41dc83c70786288c7ac8a0d05fa2fbc1ab80b1017202dc4d0892d193226fc0d48ceb006228dc2bf85629eeb1fdc7b58a490a7a21dc53d87f914e219d43fd89db1aca218c432861d0c3e184c7ae8a570b0e3d6415d8f730f2639fc5414f739306003c008800d1221161e4c185eb0fee292429e8a7b0ff20bc417c831d1036206418f80471342250c2c38015146e11c47b8c49d093e136c2204f6b90ee3dac5aa4d658fee35941c58b05149229ec40689f5076e0f047b38a23141a3dbc53288771ed53dbe31587fb0fee276c7b788d51ed93dbe3fd87f713b6166c7b6cdad13413dae4c185930c3215cc43085711ed3059457e4f6793060f241e38b59001e004400689e11bca206c17a4d658fee2c146b28a491eab18ac432886b102614242b84d65960a1f943fb87fb1c2220346b28877102a3d544358a4914ca276c4fa862303fa295c4d08f638b9622727b0c04504453d566b28813102a20343fb88591eaa3d741788f589ebf01141104f5d85123d4a7aaca4913ea3c9606985729acb20343fc87fb10c621946b28a3f13ca272c7aa82891ea6059c79282f29ea7260c7a94f558ff635944e5880d13ca1fe451f82f11e4b0c7418f89af17a226426b2c86510c620343fc87f70ff635941448a7113b627d4178831d063e3d826b2c9830c5a3594007800d12da00dc01a82f89c231fdc53d4b8b85862e2a01ec2c90079025e0f980969c031c847004c5f9086317a03dc2c900f537fe402872495c30c145704c678602324a5fbc72918cd1e6e4028bf68f331e64035879a971720245c5403d83e600f26f4c6cb17d12af61838dfe812f210c04b401f803e2af2018c0311c21317e164809680f7210c03d41f78b1607da392c82518bd00be017872492b7) (ReplayFast.packedGroup 6 0x32783ca630b9629524c1c9831e0d3bfe4c18efe8267260c09940079306001a1bfc98306fd28964c18a249bcb260c6f24e19930638626d7c9831b5d36864c18da098bb260c62e4d5f9306357a5f9c98317e5003e4c1800e801b260c0064011930600423a3c9830e8d330e4c18cc2999b260c6664d25930634925dcc98317712ef64c18bbc969b260c5a64bbf93062efa58fc983163d2b464c18ad0808f260c02340439306010a57ec98315f901764c1805c956b260c55a4acd93062b32814c431204f29c43fb8a6ea04b35a44ec880114dd408e2a0854315d140864c1834b069a08e408a805ca03f260c43983b110c621041a5834d10ca0a142858d290b720034090501d88c21ae280dc9831ea60034008800f00721ae2613c31b184d406613081bea02f0c6c0fe4091861202426e9c9830022374a657c9830c4e18a4657501590c63d7417c501395160e5c50f50118cda19c426e80a086db260c1b6500f93061b8424d84970b46011a806c983156a1c5a760c5710af2166406a47b98f723b026eac983002237527b4c98305ea1aec7b486b6a017200454a50098a0a401e2e38b1d0b7e401609d8ca09a5305a46945003851207aa800c0150026110402d81be8b07160c5eb4fff900a21527feca91104e295a7fdca55104e2a3a7fcc71b0e2a0a141214e0f8396383a764c32b111a3b227fbc501083a12fa7fac017097209127f9c983096a01742ed810f0b853fc637186b6962b1b9458a4fef81a20be20dbc1b71aa53fb63cb886a9943057c6504fe382d23f8a7f5c6d70d6d3fa608a83509fcf185c7c34fe58dea3d7a7f1c1610b853f864488f089d4711ac7514fdf8f0e21827eec6f50fbd3f6e15087da9fb319542054fd7855a103a7eac60110ad3f4e0b4866e9fa3260c41d8acb19993f3e4a889d49f9b260c3eb87d5055a14c46668b1f1081033e06780609f9705940464e099c12260c10980469f930cbc698496b89f225aa7e3c0c100c13f1640b88110cd13f0e08c8cdd00c13f0618c8fbf82ce05a41794fbd84a60ac27ddc6c3094d3ee60ee8bc49f6f1b6c7d34fb58b1215427d9c5971b053ec6067811901193ebe21686cf0d1d3eb60f486b69f570e7442b4fa99e0227227d3c1690d6e1ad47d2c50716b13e8e130834a958f260c25e84b5022a047402e8ac700c53e863b58af49f3f07940d14f9d8bd6303a7cdc4bd08d93e662278b689f2f260c37885330b3a39ac334832d0656011c7cace15093e106429c4f938d862da27c8c6f10b3a125a6b4c7fb1ad13e264e282c313853e0626b84c09efb15f42f686469eab280c0d789a89d630bf418389a69bc705941e54ccb8b8e16fc09d811e9973015c2f44ca18116047a647c98310ca3da44304c878d96321a625c6c30d8228ca4aac983001a379249ac675191d121e06280a301f91206240848709cd161e6b287f90fee29c453d8ca114ca161c43a881315121b0449a8955146e16242168519189629242b88c93888a11da4aac7f71942161c43a8d6514f624d45328811102621e45118a8912aa295c63987f917de29c43fd84970942324c280841d08e215cc6f185c302be022c7b980231996016402d811f071232e2665c15f1ee6022c260879310d6332c1e1875700ae047a6f1c8130ae61fdc43c8a2310ea29943fd89db0ff2135c2f484c100ae1d5c665885b0f261c4c7708f73141a034c06483571eb226841c68d50999721ac38b816505063dca649c44514f61b045118a6513b6171c2df85c91a9e04ec2f484e51926142438a8c511505324e649857308b6057c0458f73023e008c65cc3c3193b08ec1a54c9394f629242be853d00761b044c08963113a301c6658dc31342027400f8045137e0a5c18381fe98e731942e385bf027613742f44c6589f2134c15c4c4b8afa1b04227842d18e52fbe1c285c70b7e04ec27085e892ab1fe43fb8a710ff6276c2e589550ae229242f6891b146e15f466584210826125a4aac53f088a25544fa8bef149215f464e4bef8a7e172c46a8c9292ab1114360867505760bf4625886b07162fbc2f6895497df0aec1c582fd17de25564aa8a4897df14fc2be8c9495ef10a463249358ff21fdc538887515121b0443c8a23102620544088a650ff6276c2f5885d10b22bdc31586230c5a3dcc52b85cb0a7e2fbc17985751eb2111444e89a1187628dc6288a830e9228344968935137e05b46244bef8a7e172c0538bef192722744d04bef8a7e07f47ac82bb17de28343a48a831056331a57bc5eb0fee2994524857d1bc62bda5eac1dd05e12c2604d83091d612bde3fb87f914e2299454485eb1efe28dc2be853d0ff6276c1798f5913122c24541875b10562bdc52b89bf0c5206546248bd4832b064c0ca813d008a03e2584c7f90fee29c43fd89db14ca288c2f582f31eb226247bf8a371612324c7b98749141a0e346d68923134226fc6248045032604f407c4749930608fc3a44c93930617ac0ae862902c6295c71b882f1342283407b8749069a08e4599c14307112c2628384fd0a06125c49784e30e29262629e8ee48b0f1fdc6508a6514f61fe4538898112c61fec4ed8d6516122ccc43188650a161e242f58f551ee629240b3815d0c52058c29e857d14ae172c48d8a371312161c44e8c071996370c4d0808f013a007c2d182cf05f603da2c3c7f71ee6058c0b387fb13b6))) (q (ReplayFast.packedGroup 6 0x44006893b0881450e5388a830cee2bb289dc2bd20a540ee2f58621227d331e44387da94b3331c3fb83850b8a331c2df913b228217ac143828b071640ec89e8a58a28345044148825140d4506507882d150944fe52c9137a26e2a3a89eca79100a2a3a89dc067077221747a4c8410ffe0e0409c8f49088144e653891359506442e54489bf1cb2276a81dd0ff0d790226044910a998f0e142e285bf198e019c89385eb050e0a2c1c591350dc21bdc548903b0c1e337c8978850a07735a4506903b14f544de4038a46a26b43fc899c38b22631af487b4cc7a25e019c89383c70c462a343708cc6a25f28344168a82998f28345418a7b13ea2924161853d198d44b60458c79221603f2895c7e7100a26dc53489d3179e2662893c43f0886005449d5113891a136c22150ff88fe106421f4fffa22627dc4068a7c9c37386c5434f2d8ad611b236bd12714e11a6e40489f288773ffc00b90ff1e5a1a6c83d912b001e046c0b485c1193e12d4120843b0e2e1b5c37487a0a2570a1c890c23b034541ee1e183c5001d3cb687f8fff002e0e2c2208385087e016c1b7847f0b7e05a483d800f16b208ec1e183bd1a32448437b91110ffe3cb2888c5eb225643e4888512ba1f244a64288a90a24f2a0c3908a88a24305a400783c32241449652389f31c6e267a891c3450b8944861b7838b21ed447e428911d94e62a1433b8692a23729dc7008a74a1ff1a6487f51199052283288bc28b05061c5a88ac09713b143fe00b8441070a016487f50f9a1f22a42888d1112227201440489eca2231f9c3f28a7d150a331c4fb50d79952435a887c8910fb543de87b8a8ea1af1a4c66f90d714e543fe87f910d82d205842e050ff802643fa885c137023d43a666f86bf0dda00144fd8a0f13fa28148748a069c3729e451a8a811c36291a7ffc6991ffd442607c80fb027a028a883d101148d44165048a1f13ae29846d6899ca20714f45225101901629e27ffcfff00d20e1400980170882016487fc11f0b8943f61c285c4a1f71fec87950e9889e1e6a66fd0e919be292a87cc825150543de5408f0514f1435e4278dcf9b9e2a027ffd0d7002e3ffc87ac6f10dce10fa7ffc69921ae005c1c2843f0dba0dbc2df85eb0c4e0e2c5478a791ffe1dac54050f1946e43c454450f394e229ec4df8c4713b5438e5488a490bee2992870d0e3147d435e87087f921ad43c65248a831c3629ea877ca77089e28ca86bd0e121ae005c35f8441070a10fc02d86e10dee43ba66fc80519bd32a66548a6b0cfa29a2877c36f0b8a0d2487787fb03812bb65448a8315da29c2877c1a303861fdc5488a8312ca29ea870c69921c143b64fa90eb9c6e2682874c80b19bd439e52385f714c543961548266a1c3435c00b8441070a10fc02c848f09224382871c5f714b54386009838b0b7e17143108611068a2a343ff88410146299c44b83f707e20eac07e90daa1bf436c53350dda1ba203c4068a40a1bb279440589eca1af1a6486b50db93e6267c6338a46a1b327cc4078a46a1af189c86ac3850b7d434e34c8440a1a30dd402e50cf95d20b8a866c05d096a2fca865c7170e6e34941b68fe8a19305940af8352a18f0a1c1e950c582be022c06c50c380b2016c1c350c183921db4352490b801e242a6e6c8911b9942fe15183b3081942f615786df044142ee56883790bbe176401983ab0236101c2058317032142e63be877f12a942de219849b09a6107a5cfc533173d239635a86bd0db207aa1d4c8e5075142d623186bca1671b6435b407f820601fa858c61910c14176231905ca15f0e1424d50ab8c5a42aa856c7e5182d42ae3158f52a153186459150a781860ce2852c16306a634a412b8244a11707a417c908b0ade3462851c2ef0d792d5606585950aee2d5443083c915f94286065909f862e0bda762c7891d893ce60ee8f38a1270c6c849509d8dca407284dc61d025d426683486bc819b0f2406682f8a03b1e5480e509783c22c5284ac56f05f1424e1e49091818e0bda847c4bd0e2942362348038a117422417c8fef20ae421401a508987923ada661c46b19860ef41df8f64a10f3d7435d508588d21af2841c3ab069941fe0f083150dbe41fa840cb1f108141fe7b48bdaa0fb09f43ed490b801a0044485507b8a1605a4145800ea0f303442bc507792aa0bd283ac78f0f1a2552839c7830f0a2552838c7dd0faa097c1584ea58c5a034c752506f8f023b1204cc099130941b625e8ff8a0d70f24435430f861e33a2834c46908d6419e0068038a0cb04fc03c4917802200340078916a0c707a46d08578a0c3088410f825b0569417e1878bd4a0bb1b9435c505b89f611b282cc1e9078e0bc282bc7950f2e2552333c0f901e604d40c9866710c141561e0886a9fe718547f950538a7a201c3fa505184f60aca827c32b080e1024154814100b939963b88e64a09b0c5c5b2504b8dbe3bba3e4c7cf0f92099a824c5c30b7e045425a805ca08f0c7c18e80469a470dcc691504590e22d526fec6731bfa19a24ffc82d105627fa7bec5cb1ef9410e3ff8898829b1adc0a686ba847b08f400750418dca11b281fc6bd0d6e1b5c236503d8f2e218a81dc80500f540e63e6866c86d30da41b3805ca06f1b5c5ce503586ea0dcc02e5033904e213a818c3ab05e140be11a834aa05b218c43282850a160032815c77d0efe) (q (ReplayFast.packedGroup 6 0x429e17c82f1214e00d28ccc5bf233217128cfc8810dfe1de438a519d870a1c528cdcd8d00c13e265248a7b17ae28da658ccb11f113d2617982f1006a078c4aa4e91a23e0bac546853921aa10fc247848d08820e1402c85c51942058c74888850c1e19cc4208f49031a1ffc1fd82f3151e282c4f9839d21bd3a46546853921aa10fc2478441070a171402c86dd223e44f465486f508fe45041758e9123361ffc4ec8a471962300a8cdcca10ae93a4629c83850b8a110402c89570026058c65085750c6e01ac748519982c602228cbc1e905f137960068de51ea60be28caca630b16267a8c9c39d13e54646506839d13e9463e247848d0cd1463629c90d4887b220421e84e10b7d462e5068391144545f65038391143945160d789daa23f0bac54685391d3e3b141c286290c4e4512888c2a70fb540ee31386291ee529de006811e94eb3b1465747c98dba10fa175c69905d50f9e1f387610eba29d21f3ca770ed629fa175c2eb22fa447c21d84190836005c3e483e709c21afc22191130de21bdc370903b0f32444402b87f70bd2462c1de9186a31700448c4c6110a19461e8b68a90a2230e2c568805d022a051c2e38d87222140ee00b83c3076240ec15b85c702760d241a2805d04ce1fec0de47c98d321f228c1c28304fa099a6c3c3bd1b0d1f26175917d0f92447e20d871b222e2a6c1a485c702d2447a3e4c7c922c3108486bc6bf1bcf29bc5408de7150d40ee1e1862700211f268be841b05d60f9c81d8ad10f923cce11c871a8f9340ec17583e715a20dcc2ef85d909c2110c37a86dd0922123c889917d0832106c00b843b1e660eb46cd80110ffe142c0de85c706921f22799d18721ae460c1e98017002a0efc0c987ff0146458419c8f32a1af0ef45378a8f150226f453c8fa113e540ee1f384e108861b74175917d083610648899187091e0e2c21086bf20762fbc2e385db02360d241a2805d158243e42b887c9034a435a3e4c7c904ce41f43e1850d002144ce0d28692a0770bac8be841b0832444c8c381692076445c54d877d002140ee0b4838b21f240ec8998010a30f0f0c1e280110c4e1e1c28651858dd61bd421e443b82d210ea8c1d18307a605940b48576a3070efc2b886212303003c8a45155a2aa27d28bfc6230ae145f61f3917b8d3214e28bcd117047245de38b871b09761e828bac16512a945ce3ad8c1885d71a6417551718b6e1c5428587a095db005425e8aeca29f176c02e514d8a7a2922882c06922090fbe1f783f10ce1447e285801085d70bac1f391730b6e45c40b48539002e2d04008511d800a283283ec28b20f9441603583d490bf28344fa8a2314f6248c4df443b80d2058464f85c685d70f9c2708421070a43fc88985390886005424784910876217c2e387f7229a05a42f582eb002218848a74d9b855a331a175c5df0bb22b4435f828b050e09f435e91750df617ac14582870d7a44f413e828322820e2c17583cd163e099c0d2911e85d717ac145828702d201ac31b86bd227a09f48a0838b0766064c2ba8c2705d608643ff81a5220a366c88e517590661f6a8a6c5d90b92188c3fb8a932297304c523485f87ce13842218539222643fc1c2838b08421afc897885f22e605a48a5914d0021452e35f914b2265446e4db911b14d144ce143828b226545ce1f383850a720054576c43b0b8d217e00a843b0d7e171c0b4885d10be189c5ac80110d7a09f465487db15d910ee09d8161023d0f9e34c843b07ce0e1438d83490b89443637886e10f4110ee34c843a9a933524006443b87ce10ec1c2910d22e245cc5a085bea2e70e148a2517185161c521f3c69907cd456e572915b0b7d45be00685031e2145b654189f514f611d44df516b8af215c42cd8c78a2d31a6c54751678f3e3d9288aca0b151e44544de5165941a2a4462f89daa28f15cc8a38570a2c73db44ed48c9857a23228b0c0f505d603f28afca91100a29ea8aec06b0795456e64f841b00c945660028a0aa2af27d44ed8a4922ab319c4d051538ed6215a8a4c621002200344f0514781a244a62328038a1b7022c06b4f7995061dac53d4a59941a24ee5388a231ef2276a3e7c48d09b614d21f3c385127644a4891881112760e1489485bf224621743ff8a59221a10ec1c587cf228e0eac1f3888907ee299c2e2811d1a1645240088621218a436c07b848f0b49452621f8949091e27828a3c5bf2246217488688970c22374a3e7c93b070a44a42df912310ba17ac3ff8a59221a10ec44387bf0f9e22141e99147002217143108349068a0454685819314ce452421986f500ba45460de8266a2932a4c87f85a5229229e451a8c21148d452636f86bd00920bbc07a8a6f146a26f44cf8dc51d99451e1c2843f091e171408e913193c22522891d123108144a689491309ccf1b8c733513188421afc8a14a3d8b1228f2894ca592252108437986db21f544a68948385221a0e2c87c90d52076374e0068dd2a2530e148868ab11ee5296649d838521fe0e2c145828707860ef42df8a590fee44c287ec9f305fa288252cd0ff21f217ac35e8fff225124ee1c2910d14b245248a390fd127616fc2f586210fee453e8a0838b227d0f9e1f883e71081451e1c2910d228d45261c2910d0716108435f912f229243f4893893b0b7e453681d914b8de2450a8a4c385228f2ac48a2c5c51277) (ReplayFast.packedGroup 6 0x2a043928a78a3c746b438051cb84620d2a8e0c367222308c48e5502f93e60e5c5104205846208141334e5780220ac465bc4fd0a161f6a49dca1d11c627ba3e4c54d1d5246fc008447f88fe24ec2df447f88fe1fdc21e902f0f9232dc2a6847f23f20bac8888e570c4e003c8d0869923c620448ff8261087e1bdc0e051a190ea32ea72bc47f0f92478c2f58e5722b743e454883e722be213287ac9ef148638dc4cd502f8f9211fc21e91f905d61fdc87a915b205e482287accb71e22153487a86271222327400750f5996e15342f590f5222234141a5823b001e141c28586210d7a467e66f90f923462a42888ccb7222143d621086e70de61b6c87947c98f9210f449d848c9caf43d423f47c988fe10f417587f70f92395c2df47c985d610f467c87c922233c44488447fa3e611fa81dc36f0b7a47ea72bc4d520411f262de834c891b17141a3871a88ff1f2423f843d233e0bac24685eb151e29e46ff8a8091030764178821103451236904823506960dcc546447fa33e1a6421e82eb2382046c23f848d0dea2204558800f0f1208ec0eb82a50519123623f843d2382046c8cf86990f9247e417586ff091a395c313903b1d8a003a81dd1c1022a40ec11d834b22220e2402d8440a2231e2443e91109caf0bac8d0447f887a470408a811b233e004c34c87c923f20bac37d86f9091e124423f917f234217ac3138613001e08ec5468e570326028c6f290c5a18a03d4892519f887a456c65b919ea41316fc2e184d5022a0172809c9ef072e28723e4c43d05d61f2469c8e4520260904007920582360d4a8cfcf111219404e34c843d121a0e1478847c98d321f24809513f8a0e142c35e50138d3210f48fc82eb0842110421f838521fe016c3728f110a9a16fc0e09205121a481c2f586210a162a3435e8c011a0a0dac5408a8f104a44fc8cf9012a40f44840f2800ea40b189c48691210d5e255a901c235034548064f88e59134d47fe43288630c4e354c3ce4205840a0a328a2d145137d47f6031806500c2459a809d01313e1350e4488d429437286c1cb89eca3f709041a9447588ea27d28fcc7fb23e945ce65486d70d1e1b5c5348a6d136a28648b98a6aa3e710f449d8f1123e547de00781e3224147d63ff8a8ca3e70dbc48651f1823618542e05121a242003a87bc9f314420e5c87b51ef86de01948f6c715237e1e8249dc699070910f621e87f71275474e8e980d68c6701ac31951eb94f629c454489bf13ea47a63b08af4a3cf07a41784a3d873a387a49dc699127610f421f86f70dc2479c51e9187a2be447251ec43d0d3210fc37086f1088201641c2853912760bac51e918723cb47945485187863247a251ec43d0d3210fc37086f70de2123c2208059070a444c29c893b05d6314c35f9187147a47a61798ca10b89479e3fd843ca3cb283453d8a8914a227d2629d1bf1d52314a51ec81f063e37f249dca3d1275478e36a86e1087d28f63fb843c936f29a44db8a1b125a274a491c9b51432248c4f5493b85d610f47268699088210fc02c805b0de21bdc49d88790ff6219443190c30c523944203840b065a064249dca0d0ff624ea13bc277147a289a726c8771c9910f634c843c923b24744f94b7d941a2a445248a2314ca20a42fb8b7c98eb29ec5248a8914ca31d451b51e1818e25528efc60f0b7d4776510876118d9476e23a89f2a3a31f44206403d941626f487b803d13b145f642891d122f9475e7a9895505ed47463b591d692b7256c8e88a06a3b3022c01a4da79b4e283a8ebca050722286a8e9c16723a547568738a8ea3a7057c2e051b9a37221328e8cc0f1411473e64489f29d5312ec75451cd8466472e14f8266a39308f40d151c7806a00dc7674ea789763a9a8dac069236a18942e151c5a38618548da85c2a38712ec30885bea383170c2e28627193d46f65208add133143be519899d13e243bc66b42518f6609443d74341948e16044cf426f86820cfc137822ea377003408991bca357085c0794d2b827234aa8d2c20b080946364f18bd713d943560f182f8a1a7101c205832919e53a4650589bd14f2288449189f29c070b0c4f949579eca3464498443d8a7210f4034854d193e12d4869443d92ae10f2043c0870069255e29c838512ae16fa21ec43d0a7243542f58e9105d6380c37d83850b8a463489e91412349463631386231bca1ffc4ec8a0b14de2a0453c8f59148e20b44c451598ffe4562701c43d1d2210fc37287ff13b229bc54089bd1cb22a1a21ed1bb0a72463430a843d0b86123c2468e02a31b46ac8dd918d0c223dcc1c291bf8e2a0a1438d51bda36601728ddd1ab12ae2fba8dcd1b90ec227c44a78a08a37328144a789ec92af14e4220838500b2016c4ab4d678f26359a8dbc1b5034546d603387a1233546ce3c991b184661c5a8d7c11900c137966f290db83ba0bc417c831b21b546b63cb81df0d7946ae7489160a34321ac8d085bea353183c2b851a7a1fa27628d2ca8f23470f9c42651a18a0a327a8cfca6f1c0226f24fcc9f9072e277a8cec1851dd5461689e9158a23f282c4f9894f151d40ae11e87169d2314e4748902b230a1bd402c805b09aa10f44abc5c512ae004c7fc502ba23e3a44175919f0dba40ac1c2854ca337043c08c919b00b940ae8ce87590efe40ac3be8f5d2172242c0078dd511ce236c17c8af512d9))))) (q (q (q (ReplayFast.packedGroup 6 0x423c4864ae7877e0ef46e984bb0efa2b9c38c525d823a480c59a83530c4a08fc006525b86de33e425a83688f9f495c3e752598ee6114c3515257875a0ebc6e94d378efa14a422f8d36a4ab29345055217897a485a039c369204101c6038807307c537560068dd4a4a713ac35152518e6a12d429785dd09cd43468108d2321a1147647b851c8d33349434c524f8e6e081492741c983921dd479751a580ba062c8d2524f8e6e12d42eb84e6a49b2b44824524b8e6a17644428533108245ec334813f0b3e170c2df8157096a2c7c03c4c41896a139a248c6bf084231042485249912206345cf524786d62102922c36307bd490e2cf924182ae48fe09a8078a47b14cc2c88668a477034422d8038a46748cc541523980621a8a91bd0e7234548d630a85c2a2ef030c01a467f8cfe1a8a263ce79098e078c8bb44898af212242b9451f8226170a23cc8a711f611e2263c1a11cf111e623c847b098e147a919d18b1e0948c61b49082a45f1c441a8522d951229ec4fa8a230ec23c528e9c2f905e20c5c8e94ab986ce2ae2817d02f151d48ae2608f10a45304541c4516fa2de2b92913c6271fbd48963fe8a8ca4470efc1de800ea4430d4c146811b001d487e88b81691ba5487625e841f0e2a14248f6521b86de09040d184bb0e2e0a243d05219888a0baa90bc45b083d48562e185bf022a12c402e5213888a3142908c2fb05e1480e08e8ae51c0a0d342e3914f028e135c2f451dd823645f6702917ca34b453c8bd519f86ce3414901517d800e0d328bdc66f092619b2553caa700c9343e88b8d0ea29f175c8a75173a22e446a8b6cd830af1446e3bf87489d7300444aa8eb8a22712ec3be8714a13f0eac84f4cb9875a45f254dc4b700211e6e02d8cb88ddb0bfc15d8c3c8d332b2c02e447f84c20e2220dc5c7023a08d4118803908ca10f2175ca790f362a02102c20509c21244376847f040a0bac20d886510662a3221ec0110236171a20dc491040a2a34270869908861b9436e8a9b087a10642ef847f0836171c6508015023e2ca48d24a9b840a2a34568849109c2108435f8699070a110c79986dd1bcd23162b8859518fd124646287f70921231634c820509c211fc24885d9118a110c24785711535124634c847f05d62a342488e4d17dd124688d820509c21a642218a8d0dee12442208017002a123c889838508fe0bac35f8bef0b8e176c650811f00d2019c0ab91ed03da19c440f8a9105ee45b288dc20509c21a642218a8d0dee12442209113070a231423f82eb08421afc5f785c70bb6355408d805d19be3ccc3cc850d002208c43cc86d719522a441f3911b0d4a070c146828f0d1e1ec4536515ba3ba282a7edc9611b4d290e4d78a41148627940e58cbe9d4f29e440689f29ca319842054577807200d42bb47cf86d208e467c81bd055a0da413346ed8daa1b84221447f88fe08142db85eb0f9e1bb431186211ca21b848f687f722b5394610284e10d32110a4a5c369069d1bb623f87f70dda18a431382eb08fe39343e782050b6e138421086bf0bd2015c0a081470d32110c22086f70dc2004472891bf22e51bb623f87f70f9e11fc10285eb09c20bac34c8ea70c66110422185e9002e1b8402b894b22e2091477086ec9d4f1a643e7847f040a16dc2f584e10a72482c22191bf0dc2467a3e7c47f040a1384248c6e70de2110a23fc47f0922108435f86991bcd11fe24887cf05d608142dc8a8d15a211fc7538df715e6450415085d90bbe10642f584e10d32110c24786dd227a3f6c4438b1f0816101c6ab80e50ae93f6e42c8a8e95e70dcc5794ea7840a2a342ec8a9b8b922a6a3e7c205151a1764568847f0c4e18a443787cf00221e247ed4a9b952610848a5449188fe005c00a82050b6e17ac27082eb15362b0475391bf241637dc008862902ce05748bd8ff900ae17a424891ed0d32110c37291a5a26e1ffc88a44919ff2015c3bc87fd0ffe110c051848f09221bd407a81ed05f244928bdc23915a22a3223fd17b040b08143fb847ea2870c7c8e950e9a1f6276a728c8790816394443146ed8d7e1bb421091429bef188431280108ddb005c37686d503da10d48d28df721d1483e4038004a41b142c3cf520b8c22185400851ff902240f287dc9bf14e22f3c4d0447f88fe106c87d87c923fd482654891618dae2a245418a3714e2458453251ff88421afc34c9142a34b106400b8e67233d3f3e7e78951185a26e28c2c34b04f2101a888c369222201728bec2a7081543ee10287f7040a1b6c37386f3084243ea86bca3714f6246c524420588fe106c10285bea18b0c548d28bc4a07340e4335420588fe106c00a8205151a17142a687c91dba210434c87ff084215342e2912721ae21bc44286dd0dea461201ed13d007921668be884c874b246c523420588fe106c2e28115151a1ffc00a80a30d3215342f5841905d60e9431386230c26004476282050f2e3bd48d686bd1c3a1c040f4848f09224312102cec50df21bec219805d06e60a744208859040945863ae8de8874b11fc20d87c90d320e948b051f3848a395e14082850d790e9623f91ff00b6106c546869922261f242a68419002e0bac8f986df074a395c3c286bd04f620d43ed4e5786d620d472b43a590821efc1d286bca3ff11fc20d86990f92108435f84431bce1b748f9d13d08fe106c3e485eb151e) (q (ReplayFast.packedGroup 6 0x485c2cc8a870ec20ca402285dd15a22c7c154823724c2243450580c501f203ec6858181166a00346f991ce826f1d0455a85df030e03f407d81371b2539f60df821905460fd43d090d11d6537b6273852123d9364e59a82b90b8a170c1c28e7c974304740324839865201142ec8889031a167c5d0917b1bda184430a8f0d217e255232cd22500021be489e86591502209441c8d930b3248da6c9c8390cb22a0453c913d0e4a3c142f591d511aa40ba41cc0010cb22a045108a7907ce489437c86fb008a47d4546913d0d7e17642cf8c6d0e4a3c1450585eb071640bc74d831b1b260d2c81a852d121e20e410284e721a612626c9c04b004e364c10c4659951a489400086f9227a29e45438a210cb23fa456684849fd31d8487b4485840a40d42ee84b522b231047888485083e243232cc001150e29e43b08a21151a44f432c88971a5a2ad42ef8c4521ed34b60008a8714f21d845108a8d227a210489190f68cb300045438a790ec2489437c86fb008a2a3489e85d90b3e196455a874321ee045482486110c2a374c11f83508cb32a342ec8a790cea47d44ec8001150e489437c913d040a2104847921d238647146e98d0f141620a415e87f516d6124429e84450cb234cc5234c45822a34b47f444918d7e19d43b084911889448e56887430bba45e486850f798da282a62ac67518a9434e25684b108e1423e2968c409aaf355c33550818ae2116c18a8f3792823cf448848fd8a1e1eba2eac05311fa17526cdc027043136163348d57890a15c2627ce71125d243e2eb852d0cd123861b583ad21a60d32000c001151d237639b9158910305a46c247cd9806291a3e0c39110ad1efe7f481150d330a0c1a6448d9ef2313a23dc735222611ec42085c50a9a12348df837b14ed11ee39a84b521010f863a6837910810e96008890e807b0da41d6840a800300045408a79227a00f42f58724807b00f437a8a8d00020e945408a79227a0f84505876b18da3c146448a21071608bc4f98059062a170c65082f287c300f437a8a8d00020e945408a79227a0f8439283a5150229e48ea85c30b7e360c782838b08f640bc443836b055e434a23dd0170b5615c21f0ca8d15ca000401e88851e9a2d342e18841068e0d141b58373242a243444090f6874b2a0451a8a790bba2b442ec8f0507160e941178a0b07c216e4310862515e6374a1d2d0e707490f862ee903515a20aac2ec838b07c240bc44390d322f90f8680b8e05069616ac2dd841b0ae10156455924a80032a3401e86f5227a000453c8a3500aa0f84505869907c2282c4148735149a253c428847b144227cc1c58887055e0c547df8841196e103431b81fd06f6355a1f0c735040a0f843df84b518823c443e687c12246423a3dfc735206a4084889921e80ab00f437a8a3514f20004546913d0f7e282c34c8f1b141620a439a8a4d129e21344288a2113e61d641c58887055e0c5479e840d05e2444c38b85c3121a055c02a469995a2177c48d8a471052293434c47bfa4c649321f0cad10b6e3cca14dd035108100065468735244a44f42f58a7914de19d400090e7148e176444287ff249e14f478d884113b22c7c92f8a0b1052328a000ca79151a17ac39a803d0dea44f40008f1b0b8616fc25a8d8305361efc8cd9251121a022c2bc429b8b7e12d42e18f1b0e6a210458f81390af2497c65040018bd6177456892631416000479b822f87160e441ce8a2123be27ca000c5eb15a2498c50588290dea176453185fd0bf609344be895f03e61e943ac884b0eea22d402f88cf11ba238414d8d9b1442498c505824d0e0616b43ff89d9057a0d5c19e822f00020f826cdc5d915a2177439a8d9a87c30d5c46483e102ea042a931c2ab0e6a42ec1b992609b37366c8898534a3bf2c7c18a8b9a92eb3de4426469994421ce44268851129e1d641c589f31b1a0c544a0890d097a2fca23dc84d10a229344a787590716288434c89f280eb477c6c191a880df01d40378975089e11ea34cc315055e1bd49278891081a101c0c58185031a017434c804304c214ac10c81dd1ea5493e298924e97db15642a8809d17d9498611c8f17046e243292ac065098149468899251001d41b600b906ca4a31dfc8154237836a08dc133524b807e11f28edc329031a103a8acc4b506dd3f2e9018fcb001942ee25e911322e610f23e7c1150b8d00f689e8a790f9e2a3439a8a81104a1dac4268a8d0f9e1d345688b4d0e6a17ac01e8f4d822a170a573d14f20911f3e54687cf15ce00f63ff803c95cf29e43e78a810ed6209489e884d0f9e2a0454689bd14f21afc573888706d6210456882ad2176476a573c5eb244a29e43e78a810ed62a3453789bd0dfe288457a89f30ffe27645738a6323aa07dc69bc489014e032c584899e95cf176444285330cde2104334813f0b3e170c08d80788f9f489437f8a8d040a494489e8ae7110e2c7c3ff88412226276456885d900f61f3a573d13d244a1bfc5468d371442495491286ff151a081492887ff13b22b9c7a690d102d20ef48898dd295cf2a3491286ff040a49443ff89d91e9a2b9c8684f4d937a288453c913d13e640bc7a64d378bd6492c8ea8d37040a49448ac8887163e1ffc420800515a21f3e3e78a0aa2b317ac92591d5040a485c8ac925fa49a0dcc11c8f17121a33e46c68ae706a2046c738508f9abe) (ReplayFast.packedGroup 6 0x1c9454687c9195e29d61e18ec491fb16e470247c990de21941e183c511f91c960118a8d10de1c943e49227195e374c1dd8e9e8e4b008c546872514ea3a7a392c023151a21bc3358a470a7a441c5058a7914de19d44b989f305861c946578bf71f062a025fbc735222d1c96011886f12e627cc1c5866b0d7e09c439285c90ffe276487e8af70bb22a4a57bca790cea291c29e8a0b058625f44af893322962c6457b427190de09c24bdc78910c525de692911292e70f241e388fda44e374a41cc3c71ba51f261dc8ec480df25ec03789728f6f003c00888da8cd7188c33582110912489c74f878922e91c9691388611d3e1edc3c488410ffe0e042df8fe315361302335c6230422489c74f8789090a3ae22b0d2270ac118fe1e388628ac3218474f878909270f247b944858c4605940b085c7091245b2175c18b0cdd0b2e194840c852b0f0c6af806284e31dec430426b897a1f22108c62310c105560628034815f1cac05788ae826f124c07e40af9da20b4c48c868d0aa9024604a801e80472a3c000d22514de000489e86bf23ea04dc53c8a8713b2267c0118a8102aa008c5408a79227a1c945468091111204dc4cf91f513b2026c2ec8001150e008c5408721244a1be489e86bf0bd645ec0b680af148e0d0429e8a81104a29e433a87f516160bac165856101b902be2ec859112ed024609b899f23ea276454685d90002489401180af079e2a1c540872114f21d844be895f12661be489e86bf14420244510821121ed02be0008a8700462a0409b899f23ea276453c8a8d244a1be489e86bf015e05563928a630e4220943b0897d12be24cc5858bf719a2213c3d781a904e236ec0aa40af95021c844128a790ec219d44af89330bb202bc444884106d6282c15e87f51b1e2c2c2a1839f109a213c3d781a9113e0552057ca790ec2288487b8a210bb22a0453c8761015e183c7a68210815f267c540872114f225f44af89330123291c1a080af181e0d8c29e83091502209453c897d1266182c6fc812901220bac6c98cd084231c8430785910b86046c03c88fd0cd5008e53c8001150e04dc4cf91f513b22a3489e86bf04d6298c0118ab50e86177c1088983024a1c7c3b0897d12be0a5450584850a860fc633a83f0890b3acc3d7863f11390a562c581152092420c2f589f3052a38a45234295966a171492b8e4684232a1c5108fe9156a177c5668c4480471214102826b14f20004543876123ea2a3491286fb227a0a540118a0b042236121f8cb0b003e1a3a011ce9b097a008a108c001150e0a54242820504d629e43b091f5026e2a3491286f90df644f490b80231416084402c837b236a0fc42f58eb284232a3400082111aae2c7a108d22500021be410292170df6314c75484b5236a01740c883f11ba60aa490f91cd04221012011ce9b096a008a242c26b00022a1c53c8a8d244a1be489e8897144234b42428fe8852b04dc135820514f20004543876123ea2a3491286f90df644f42ee8ad10bbe029414a8b1f055242fc11b8a0b191227cc41c8d85a1ce3aca41cd217121a034424485b901190a560008a8714f22a3489e8a2122463fa2135ca7900022a1c09b8a8d244a1be489e8839156a1d0c6c28a47156a04943a187410e3e17643b0899f12fa257c49986bf068202bc510888906f6469462285eb1da902be33a853d0d1e10bc3b080af19a21ec41358295115e496445d4d858c1e16449268bb522b520e654685d914f200045438761026e489437d86f9227a08148478839243a3aa48e28dd3222e43445058eb30bd632242e190db13e525de3078d84907308144bb88389b2709c401840239d522c7c81083af0045355e25a8c5287e33aa42e1848919e631e44aa91172189008e58f88412042343c1f88b5922f2003c8b780231cf925de444908f0b22210481a89769073081490b908f0c1e16448e285c3247e355a32ccc65057213fc38a449184723c5a09bca8d244a000437c86fb227a011432c8329107229e45438761026e2a0486985eb23aa16646c988d513e63c14644838b14160dac8e784910b7d473e56888370552101a869c8252345364e6c98205000204dc5408a79244a1bec37c8a8d0cb220e4022913d0d7e166439285eb0b7e319490c84989b27000454381371502209453c92250df61be4546865910720ca489e85dd15a22c7c15492370e42011435f859916161c940d285eb04ce086446a87eb850206840f8413794f20004543876112fa24cc91286fb0df22a3432c8839227a04dc8738a471b261d0455a87eb0af614f464a8eb308a2114c5058115246227cc6c58aeb19a11fae32c8a8d14f219d409b8d93156a061c2ef87430e3e291c91280010df61be441c90e7150e1d841948045227a1afc07d884d0fd620a45498c9514161a3c22290490842126427e81670c6d364e91280010df61be4546883921ce29e45438761008a44f41028d9309263acc505836b217e310474d90210976495a85fc36b15a20aa490e92609b27291c8738a79150e1d8489e8d93152614f464a84450932319474d8ed594163ace414884c9d373c441b7921d1219364e52390e714c61724549853d192a111424c850f1da904de91280010df61be4546865910720ca40228599026e000491286fb0df22a348fa8659107229e41028d930b322a1c022913d18a6124663284909b27))) (q (ReplayFast.packedGroup 6 0xabc50284858af61fec2e48a010b2e166c5fd8484940335a42e48bfb13fa283c50085a31836262a5e7c9611342288c6d689da8dcf1b9c5394a5994b22f3c2f44a5989ca29625e7c1470282103a52cc4dd0fbd12162428a02940b00145024a419a1603ca364c6c9136928be8718f889357286472c89aa8857274439089d483ef07dc3fb842a938327045e789a290bf270472c8a84890b001424289a913f6262c2168bcf0fe61542373ca391b52305a246c7211e5110ae53d81f70ff210aa244c955001a4422242c9c51d2e277223ac38b1c3d10ae23a81f7229610ac24684850dee12242cb8571191e21e442f4485890a07da246c48d085632c48a5847503ee437437386f7151229c44df89f513b60bfc0e58a41145e3bb2520ce5915051b9e8a581f708ea1afc5388a371492290443b8c0b1c5910ae8a581f7091a11d435f86e70856296443b88611d521bdc53889bf13b6124c5dd87910dad3aa63ac906a885707dc21584890b2e0344069857108be116c64789550aee207c1e381a6885707dc2158839103a21947b38f8f07923ae252ccea90dee29628adc92d14453aa635f8ea8a29707dc8a586f708ea1afc8ad8a431f31456e0fb914b0dee11d435f8ea9102e20e28a5c475091a43ea897c5c30b7e360c8b550fba2be4592862ca890ec22a42835ca71146e38b45245039941a2a4453289a11446276c802d18b1b593e665448a71146e2a4452487611c593e2e27287569d5329045384d579aae268274dca71228a2c2a723c2b30819248e4918a029b770f9c3ad8a84885707dc41c881d085536be26980a0890b20e440e8865085621842428f8f05163ae269bc42d147131d625a85d70b7d306660c8a2294832994524857d146e10b463a4a2f90f2219443087911b751ede00687b68dcf21e45d144759a6e07dc373847516fe29f450286f30de212345178a43107200142cd912a945f28144e981f70dce29a43788a2f085a1bcc66f8a41000a38344cc8c21136f26dc5024d3783ee1b9c53886750de228dc37986bf0ff645145864c219842222c37886f300920cb40c685a101f619c4786816523a1308618c86f10de601240c685a101f603f481c80c30bb6028a551c19d006d28064fe89fb1546280241cc8390ae5158633a8b0c891b1fec0fb447588ea20440fb447594f6158423a9233152111d6246856103ee1b9c37986f10d7e28345418a3714ca162423a90e31842292223ac9bf152211d46d787fb13b60af487d4bfb8ff60012551c5f7123512362b081f70de21afc5218a4914f6337c2464a438b262d3c41cc5711b060f62246ca911506123451b466b8b92306a2b0c1f710ea218433586f30dce1bc435f85610eb2290c53d90dd195244bc41c8a0d058627ac7cc89e2948743743ac8a4290734374601472584b60984205442b90c210ac43246fb95e2374a2a7c2ff13b110ae7a68f8a87b316fc80285c6871f0af43e641f7a44a2a345378725071e2a04505882d03ee153c53c86750df2008c4398c5b1d363a9c4f98c05148d0e3e0fb854f00461e443c98dd307762a34127c87310c907de011872508561afc5438a0b14422a348738a6314de2a04390882d0a9e1d6453c895f126607dc2e185bf01fe14143ce826916161ec43d7824f15ee23241c783d91b1226120fbca8d0ffe1afc3928a0b144210ac54685df0bba172401190e70a9e423c53786f913b207dc4f98bfb21fa0e3441c41f7857a1c945318a6f150220b453c86750df207dc69b87cc88572a343ff8a8d0a9e008c3c987911ba6288453c8a6f0cea1c9437d8a0b150e276415e8e470f9a291c5058a2113b20d5c15e8a6f0f261e446e9814b0eb219d44be89330d7e1f845518f1b0b863f8c08c815f121a065c78c89f321fa0e34320842b24712a8e3f08a47141628844ec8357057a29bc4be895f0b9217645498aa313e643f41c6864122b52a8e3c987911ba60f245514e478a9e1c9437c8a0b0046391c24480c9208a034c4cf8a6313e62ace1c68dac8a9f008c2a790c51519153e0118a0b0a9e28845468ab3150220b48ae85c301fe232457bc7ff13b12ace1c5886a90732a4c57b454f80462a34862854e8c8302dc172454f951a008c8ae8f1b1566170c2df84b50ffe3aa4011915d15662a3438f8a2114161c94097883913e60e341618ea714f229bc37c897d12be1afc4ec90fd0c82291c5498357058619d4835854f0d1d41ae603809522953aa68cd8ea91ba5190632084888a9f153c1684839a0d620e28aeca8d15b2008a8adcc07013a304c00f8c4ca297301c04e83f0a2470ee41dd8dd2907320e443547cda20e1f3287bc5050981439e09785d910e216fc2828f8b10c92fee7a68bfa990701a48ae4bfb89122fec2cc8c8301a9434e1e3886aa1a301a400a84b7023e171a862c87310c142fe2848505083e0192847c06900ce1e72841c87f1ded402674f8ff3a29e16fa7c1d14f1fe616fa7a6c50920113b560458c830b8e135c2e14ea9a05646ec0314e9f8976249274dce4710c9124e432828b092539f625d892e9c8f0a2c242848915fa40244aa4e2982b6059407d4adb896a2b6a5fdc48922fe328422d8bfa9b770ee41dd8f729b270aa42024d8589ca16fa6abca491836276a696c97310c51c969128724923b29e4753891c988b0f14901806094ef055c09a8a768f93135c2e347258046) (q (ReplayFast.packedGroup 6 0x32645438ca515023fa4547812f10e21d643c987911c5a374c51a915d0156267a8aec59f030619b27f4cfe9150d32966528a0a99330af464c8bcea29710e402e43a1864a29e41d084178cea489453743a1864a2a4c50583a1082d2db62978b6c96f702742e985528743298c523853d14f2441c4be8933151a2dec3d287fd152a29bc1d08d499ade2c2c458896f013a154a1d0c53d12be25f41d08b191a922a7a585c72d03622c2a6a4c39f0eca2a3c3528c5b039e27ca5bdca47151a0af45438c991a92414c5474417864a29e45238a0b0592105c51a844f14c62a345bd8a87197f321c8144b7b864a32fc505458f8b1e2dea8a4c6252291422e1e3908a958f05a456341c9900a0722042c2c1010936ee3d28dbaa2571e2c1088ec716be2184316912aa25b1e2c43b88610c261874431816922572d6435e8f6505061c7488b84d91fed433e40582e5017202dc86740af8e5a02ba070c30901c144764078c029c5b1b2c71646678112199a332c8910cc9190640786409f9704747e550e9900e2dba470c2a311c12cfe4038b3e918b11a446250db875a4612868c15f2259429603390daa1171e5c8454ac780ce4292388c711158d3f464488fd09f2f22347cb44f7901e13da04bc2c9012d1dd64028774a183201c92c41c98d8a0722841c67d2181383e4068e0e9613162c58450078c46401a7e6c8911f99407e1b5901e9daf201c76b40858a86021223dc88708f50a563c982949feb187c8414dbb8d4236ea576caed1e352d5630c8b549f2314cc7c841cd901207326d0c1e91b413f6e19d8fda991f183c64743e1910e0f82097c613025d3cb62838f2c9ec301ac7fa4efd82ae3bf277fc2651dfd0e862fc83a11b162a3c05c8c5b13e535ae64c87f49a93221c91391231d5532664168829150209c4547490d86523d8220bd11d21020c9454981f714f2298c52389d9144243ec74b899f21d224346b5841715b319d4814490d93b20bec6e290fd137a011464c890d01860bcc17a83c9078e2d646a4879115b124364868f1b097a177c56885c707b22ad405190d1236629dc6834c999e7a07641e3906091e705c432444178e0616b43fe8091950e0d5c15e8a4714f225f44af8933152a29bc048809505a102461ab82bd0a7a0b4464c81b10352024420b872b07e1105e45788f3082e226a255c763153d105e2288417163212aa88ec325223a282a3bac3990eea215288ec325210232fe65f827121f7441c5108a8f23aa293265fc32521d2282a3b6c76d039e32fa874c32513b229e4540867d105a0e3a4b9c86f12e63aaa840ca8d064b1fdc1924fb38ae63ecc2bc506da37a27b2835c5970ae648ec2b84a11942e28745088fc98e4237a27cac7df1a7614d2192c7f906493dbe7ae82209edb168c7e44f378bee37fa754ca371d5227d2794c5a11d993bb62d0832710453b3619788229d53384c4d04e9786ae3102710d1bf1ada1c6a704cc8310d5290e0a0816a864b07dc1928a711c12164c521888f1a8e1fec41189a11ad20c64195809b161f27d44df9145161d290e6478d55088a164c2b98a7114f607dc7108bfb148538865488b6b15112fee445853317f6208a70fc2bd1ad138265068587152244645248a7114f62f3c15e8d7d8ff6276a5e7c80b1edd2806445859d10462f3c5004c8f8b2615cc6aa8877191d351e44785a1065a208a620c2bd01552fee5e786710cd205040ac8078979f222c2998b9f0cd203bc7ca4a01911614cc33886690282453c03c806900ce38243ef87dd0e721e8a4c3c30b1d99199615782210446067480c81bf081e098c3324755871a1d524b0c9c3130e1bb44e5475585863882192c587064912168a28c3c864b12144b08b7d14ca28345488a2323160c9487d875513b50c96189832523d5258653d81f7090a29944b0889510461fec5068a9122be288c8c590c513b636b4500859b13412df6191832b06322b867ff911c92c329ec8af84850ff644745068a91218a25844e0cc8913e925862428a0d14022a245488a711382458451b8de917de31cc38f8ae11e3616fc6208f37097646d44b04ae1a2321e6c8368d471e6d280654890e31d6527062cb85730ae24204069845f12c30ecc7b947d38b4601145f78c7309411d566d6832f134112162428a648ddb0b0c5704485a2be1bb43fd8485141a2a44511918b13b60af488c8dad1342371c2cd8d7d13e91bb666f8b7d090b1fec242832b06320cb465890e8890b12143aa86ed14f51d560fb888d1046165c2e185bf225e360c2bc80d31942016402b8d2b0766255425d850509f21d543ea46ed9ad2283415e8a4920522a4433a911920a512168af8a7b14ca121444686ed0ff6204c40a8d69107215c42b98f8708b60f6426b85e9028a050450680051a622a444e089610fa527062b980d101a63d241c587d39eda288a376c4850f3617240fb88130ff620545f78a0d0dda00144e080451c2a127429487d308e2088c00b81be8ddb277c4ed4485a2be1bb43fd848503ee208c5328a0d000a0cbc18e8bcf1521121653d8d69090a166c5328a0d1522288c8c58f6c890b35a42e4848514ca270467589df94922f644d049c19492438c48d8a368ddb35a43fd81f70dda1f9c66f8fff1b8e0c6452c82af2256270453946ed9ad21fec0fb8a0106560c6419680051eaa26a44c586ed13bd28063fd882314b2) (ReplayFast.packedGroup 6 0x2341a681430149237646e8a1b11ba37fc80951eb8ae215cc20e91d198f2171a057c7fb015d47161de83bf1ee546ce90d8d0f22e309840e05159a2f6170c2df811b09761c4475c514984c60702791c5711b0616fa74ac5731f0e359c06a4e7984fe088271ac34b071309941c44d6584ca2be25cac0cb1729239e2cd8dc703fa0ef48a440af8ff202d447387f714ca29c45118a7b13b624dc4c08963151247444df90c5060e2eec38f8b771342026c2c580af146e02d48b88d650482486c1b78717038212ec3d082611a1d35962cb891120d645241de925c96ef371c065831f03fa18849118e9491cf1fe405a81f311ce1fdc5328a71144629ec4ed89371302258c54489a1218a026c184858b01c202be2168de90ab2174c5bb80ae939f2d6417a48e783e6036c19787f7112a29c453d89db126e26044b18a8919f619d436090c5146e299421685890a3237a4395872d161a11f40d4803f1e462fb2242d1c51e650e862068407027e064205acd750ff6121405a888d0f4a02441d083b11aca489c4328d4911ce17ac64b83a5123638ac47f916123650e8671a8485016a1fdc3fc8e7921f232a466f853d0742273c61a89e89cf31fdc532848501220eac18c82f3014e1fdc7a84e359592121405a87f71c6a0e862be83a09c6b121404883ab06320bc4179807300b2016c39b9159219a39e485c86f32102396a05ac7fb0b0e1fdc3fc8a6519be12140488a7b13b629c449b8a9121c626044b18a89218a3dfc51b8e3513ea38dc4d080b5137e1bdc8efcfe90fa538d618c8a2f96ca029c7a843a18a7a438c4fa8a2f1c6a0e8257aca911ef22bd2865c5eb1bfd23761f3885486db09048ef90cb0efa003c08d835111ba0db257aca7b14e22a444df8af513e9477e3bf823f219547468f58a90a39f2b6c02e4af98eae3e2c57c5171897a314c90e91bf22e22fba242c7fb09094736140821aa38b16ec1a74e898d8e3a228dec3991e09325e7a98955192e25b28ddce05048946d61c9829307c5202e28c880a9e2b17dc78a480b917a1eca33fc80b08a219fa0d5c8a9115e00ac0d581fea36726748d08875244e35244b451a5822a0d4a6a4c62916170f1443240b58d8215f42fb853d192a11442298b0b129a35245bd8d9d039207144598a9f016a228a0b9c5d302e619228c5c6c11615461615d839705fa433a242c7f70909311614987b0890b12144ed4acf878a311214ac295023a2b3a622c11b23f6019c3148c4522ff12f421e42958f2608fc14a8975897a1c72242c9751492299453d89371302161c81490c5151214f42be880b1522438c64a845308a221343f68f5119a2029c0e18aeb1eb20bd417d831f063a12144d0517b8f363e2a889c3c30f261d22696cd291c0a2ccc04649df90a221341c587591abd25d63fb8a490fee35a42c3917b1a5a13f42838a910a0617ac048897512ee444c08a871f0b8a17245328a7b2052277c684917f146d25d666f90f912e945fe2d186f11846125a8bdc7f70b0e34b404887cf152229ec8718dff15051f3e25d87cf12ed34b62c387f7012245ec31b86331a52058c0b381691a9e0d4c70285c5071201640a1808d1a5945ee3fb858719be02446b38a911ee63e1487c8f7921c621328aecdff14d543ee65490f9149227d415d911c9f0b45cc39c8d252092353c3df4d6780ce046c2e185c709ae353c3cd85e906a205147e58d2d9a5a130400b82449a5b12f412080609933168478649d390522a424bdc7b30e56146a20bc87d082e489c657912312f5105e43e8865244e448a048c0910002105a399c5b715a220dc6b34417a3ea27621d0d16113410e3e3fd89d2812335a4000c3a10bd623ac8838a791416024430a86110c26374c54780011052105c1c786750cfa29bc540873316de2a1a399c891054e1ccc3bf87d6871f184c5478829071d105e47583a10122184c50591070bd62a3c5268a20812323ac53c841711d6282c15e8a47074202446968c99151d34b615e9107148e189c6579123151a21cc601882d1f0a2a02048c43111d6298c5238a0b14420e842d690fb151a34b42f58dfb195e2a4c8ae882d01220bec18390fd137a0f1c5ea515d871e282a696ccaf057a1e244378d2d13e644744168a8117ef2fdc7624ced865633b2703c59d1c0d2e5e0238f0a8ccb0cac3328ec893fb222c3788533172d23ae4fe87f714f619d447550ed9522431442648eb8fee23aa840c88d06560abc69e863702d2237a03ec7dd00fa1f5a63ad0ed149127f670883a10bd631d48ae858719be42044fe8a4b22f62912840cca50b0e1fdc840517b90522dba8b6c3b91f0945763fb8a0d0fee45745249081857a42028b0c32d0b4639aa8aec7f70c4e18a46b28f72a10332645484d658772414a63acc751aca337a829c87512f53fa62d180450dee358c31b816702ba3122716c75b1f9135ae1c58b4891ff0034008800f11fd31d663a8ca58fee283264cc82920a531d61d085eb0b0e1fdc5118a4d15210e861928a79082e0c941d08a6f0ffa420256cc2a9037224321d0cad9074218ec1928a0b057a291c29e8a79220e25f449985ad0d0e2a3444485d919322a1c54a8b0b0b7e329463a8b1f0c1a21044cf8ab51c1a306c092842f0ba9329687391410fe9326629e8d6a95b30c9453c8ad920520e8484085d9064a282c5108357057a291c29e8a79220e)))) (q (q (ReplayFast.packedGroup 6 0x1c2cb84b722c2021c31086251bee07bc1b689e0810f15cc7c391eb18f2021c8be8013075e035225bc0b5000e165c3fb8401015e12dc310862503de1fec3fc8f73075a08fc3a480731eba016c25a81c10e3644842719217226112de2cb85710ae6117c22d8087048243243fd87f91ee60eb48d98749157207046a940878aee021c92e83ad1f95001e3fb8401034e02bc05a87f916ee001c31086251bee07bc3fd81e306db003c1d6911a83c744c42cd81e283df1894310925d075a00320f1c53b11b6244c47a8c8511f1001e05a912f0f3612dc0f1801704820db43e781c108de068c8b581ef000e1a620f1c0b503c612d439b88e7217600e25bbc7f70ff202bc05a8eb10fee2dda0f1c0b503c644ba200c7fb016a02bc3fb832b034e1fe473986210c4a10047b885970dee39ac3cc8f73075a0a8c81d8cf70476075c9104cf799ee04747028353037e473281dc045121a0884013819d19f53dc619592091d920abc379859b008608841118b591ea60a040eb8cfba0320d2a200c0b51ce6189431080af0fee0cac0d38f710dee33ec7b983ad054608fc3a4834b06a63d742008d0b04363db47c2c1a51f653dc605a8e730c4a18843fc80af0fee0cac7588ec9055e1bcc6fb859b008608841118b5924ba2a8a758c6250c4229947b98f85075a1d247b8903a9ce71fe405a80af0fee0cac0d390f3225e39cc75850f38ff202d405787f70656069c2cb86f71f0e39ac2b987d318f245f41d783ad1ee539ce05a80af0fee0cac0d3912f1ce62dde3fc80af016a2ddc8ac824106de496c38b84bb075a1e827d9c9db13ea0aec4ed89f513423e8e1808c3c9f0b29947b983ad047e497448884bd15821c747b8c71f0eb229c45448de9146d3ac69048e73911a0abc3798a5897c701a4033811b00c210f412284d712952dde05a8bef034e02bc897917b243a244425bd25d023a0ebc1d68b351d71078e2f481150b8e3ecc25e8034834f1fec05783ab0fee02d418c8b6501a6250417881fd0ff2069c310856f23ae3d747a4827b05021d241a5835306d216f4679841f081a10cc4469208834f078c05783ab0fee1fe418c80b503fa2d9406985610b2e41ac7c381a7001d078e05a80af06322d9406983ab12820bc48e88bd51e7a3d4c8e384b708ca171c2df81150fee17a426e84e109ca14344938799111a0abc37987de815f02bc19285eb0fee078c3fb87fb015e2ddc8c349cf81960c7c4e74b778fee1fec05a80af064a1894310831d16ee077417a80cb20712dde1e891d694370a940ee8220939f273c0fe41e39ffe2a4488c8952815f078c3fb8d690ff602bc5488a231d6243ca057c7f70ff21fec0578f850de202d42cb81e316ee011c73985eb23020ef450d8f7108b6127c2878a65144626842c58be29ee33dc44f0856f21a939ce3fc87fb0fee165c8358f871ace488c8fb80271f46070234cc69906a137de25e8df70efe39ca879ca7b13b6288c4df89f50576072c5c04f8583c61fdc3fd87f909112e561de911a8e5f1f7c3ea827f056115864d089db14e226fc4c38a36893b06bc2b0448994e228dc21690f283c735fc05a80af0e5e12243fb912921f2078c2f5849c83c71fdc2cb87fb03c63e1c2b88573065e359c22d80c512aa278415281d71fc9127624e8a7a891302d4057872f0ff611cc3fc81f30fee12245ca8a6489131fdc2cb87fb065e01148998f851f0e359c2445133808a1884312848922360a945ac8fe4a253165c18e91d122522f547c38d5181a6255267bc9e101aa33da5cac9371342276c5388a231302258c070472f8fee2a443fd872e91cf45ac2e3472f91ce1fe405787f70e5e2e5261bc2bb072e0bf45964b95a1f23ffc51189f51ef22e0a397c6f30fee02d43818b950c42189453d8c37065e1cbc5324c37a05228dc7b986750d8610b488d82a516b244cc10d4b959f0a48b2397c7a5126e26844ed8a71144627d451b8981172a19d41cb86c3085a17442e98d5106c21cbc3474b959342276c5388c37146d239e05a9129014e1fdc3fd88e7172a2992894d1d1063a30242bc8fb305e607642e383bf16b2047489451d1863a2f548e89180a45b1f3c6b38eb8961b29c451b86c31619474618e8bd524652e5651189a11612276a473c31d172a239a7c0c5710ae647ac22f8f80927716242c5898e91bb15c42b98d8323a112766ff893a8573127c24e84db057102be3fb8a910fee02bc19285eb11ba3ffc916521f94b629845158f0114bd237605787f711ba1fec8c348dd8fee225405a80af064a1894310831d0ff248dc7b9920903ba0bd4065804305e20a0c13e828b222e1c7410c82630b7a2be20c7cf5320c102be05a80af0fee063c2cb87f92411063e3fb80af031e1fe446e8af49f0331e474ac5c71f02170a46ec0af0fee1fe4904818f112a02d467587fb03c617ac46e8a9083c715cc7c38ed51d29063e05787f7112a1e6405a87fb0ff2482491b818f0bd6078c8aed21f14e5078e89a915c831f15c42b9906b08be034c911800f0476078c1a5818f051948de18e8cfaa4671884312856d1ea63022070c58b01c145768ae8a68831f09740c751818c4218948c04bd5877a2f5246ecfff11b9489617e83031349487e4ee885f151548064e1920113dd284650f8a11143110ae21589d697cf0bf45f3521993d627bc39089f0943704745bb80d1077a) (q (ReplayFast.packedGroup 6 0x45f2109c7fb0fee41ac89480d3244647dc4908bab0695076605a80070c1e355422285930ff21fec3fb8f231b06175c0ec88dd1222171c08d8f11189e15da0ecc007016a183c6aa8d830b8e046c2c98f23229e106c2ed84450ae61fe43fb8dc700f2084c4458f490ce232a429581d90d92457c53d8a911ef21a8a109c007016a183c6aa8d830b8e046c2c98f23229e106c2b987f90ff61fdc10991c515fa0bbc8a38925236e33da109c7f70c1e355422287f90ff615dc75840b58fee001c05a888f04260cc42f586110c2a0e842ce89f51ee60a7c5cb881921b60da42eb8673031a3a6a1d0c7f90ff61fdc1d0866509110cc605a8007111e1fe43fd87f7066216746768f97121e10041d783ad1ee6149c1f78669104613dc8a7440186d245f490184010696046c08a87990e9e3aa2198c7f90ff61fdc1988488880314ec0394331800e02d43fb87f90ff619941d04213800e223c1d5831916ca0bc419882130c2218548eb421386320eac003888f0f9e084c0c6859f121e0da42044331850209ec1a9840d031a3b0a109c3190756001c44787f90ff645f43e78d0b1a8e06342d08c210dfa03f205ac7f90ff61fdc0038401111602d4308861508e211642ce86f10a66208c785896d04260cc40778e0711fa453a109c6f112da39cc10944c78eae2452238c007016a1844200888b08b2167437885331046411c7854459816a17ac3fb90d683b3131c23840b5816a1fdc22c90f91ad240a47ac8a49131229ea05ac00708021fe405a86f1140102d605a84590ff21fdc3fd8ca9205229ec8a28b0c816b001c05a840111161fe437984c70eae2804238852b128604749208ec30cde30242eb914f03b2110c15590bf0fb9250e2e185c7229e0aac5d247cfa2fa3b0c179447192aa25d222cc4010ff21fec3fb80070f9e14ec22c8ae704721ce47998ac1070a11c47c88915122312243abc88b0de63ca222cc7f90ff6001c5ca80b5002225547a98471088225d417a8f91063e053a200ccdf0ff235a43fb8007080217ac30886151ee611643ab84c721f51d5e87c91a310bd131e18e8bd488b31fe430a87f70c223dcc3fd8943047e11647358dd51ce21d5a22cc34b06a604542dc85bd071237da200c7f70ff235a420090fb08021e647b787f70ff21fec00380b5098e0ef48e2845919ee001c3fb87f9238a149c2ce86f7193204741a48d57122214040ec85bf236e453a64cc5c30b8e14e42808496898f001c3fb80b508021e647b7917d2406131c64c4d578a4e16743fc9189070a16ec7e2849699331fe43fb87fb19ed217e545885f14e5131e18e8de5214a3cf422c891088031fe43fd87f7000e131c29d85770802375414587578eae099449787118e221a622bbc53b22fa480c08a90210aee0e2423f921b122114ee02d85d72091131e00387f7016a3dbc2ce87f90ff6131c8e28527238612ec2e485d7229e24bc8bc8afd0e3e326437b849f008a355a263c7f7000e02d47b787f90ff645f46858f6d19321c7c26382f90a760bc27b6c59d0dee0c746f2882305e6470c3318f6d1d853dbe3fb87f90741250e1de8749047e3d745ba82f905e20c7c4a14f49a172349438c4f45a4420d2c1a9825d24513ac68af8eb09e233ffc758ca911ef228dc53d8f9314e113de35f84f70e3e45e436b4b97911e16746768d47172d0a7e296865b06d20a7c3df805c9d53009c02e919f2382244422c8f729d3743ac52444f79d3629ea109c6f119d6084c27b87dd0fbe0a1471ace171c6925b6738896d07a539ce3788ceb042613dc3bf87dc9cd7175c25a91f11ce20f4c141871c9bef3c4413591ee893b2a445388a89144626fc2468a8288030f4c30a811b080212747c14dd5a22e45e41e9914f0c2a41226acc4b109cd245648a8a9099ef1b5c64cca7b14e235644ed44598a4e116454d9188975b185415c4bab924225a68d2847e8d932eb43648a2c8ccb222c37986651e52010a364c6c914d1053e4b48dd50f6e23fc4c3814e96fb0ac4129825d06952dde13181be95c3472c02e4ab9a29e4852502c06700d60a147ae83530696087408a847e92db09f43ee4917949627dc71b89a2922b288c4fa839722ad242e572823b0462485403144f7922a245c485896d12d213dc0a7429f853e00f237ec6fd042e10324fdc32d031a32624bac31d18122d64179491398ce268a47cc88f031a168433648f58a7a279246dc2bb1e8915de25e8f1b229e3bfc799453b863e3b0a24ed17904723bfc1a844018236170a1d0ca7b14e2312c7cc8a7a86db29247548a7a857307bc08d920323f601820f7c06700d245fa05ac11b077e38148a79234800f161c00340af80d2359a003c0b5015e001c19286210c4a1fdc3fd84010b2e0ae40f78ec915c10ae63fb85eb16fa3dcc15c8fff06da2a4215cc597139e0ecc17982f10ade077413d8047057220441d044018ff21fec6b480b5000e0c943128621015e10040f78fff096e2814002849d1756280a24eca05000a27ec4d4849d140512de446832b1d920abc379859b00fa010c7b741ef911a0c644e781ef1ea641da200c7f90fee02d400383250c4a18840578b7d1ee648248f283b312820bc47a48281051225d21b6d119237107be15383b30741069e144871c800f1fdc0038401034e29ec5489029137e2a0c7d089f4810f00e401a8578800f1fdc0d380af016a) (ReplayFast.packedGroup 6 0x13dc00b80070ff602bc90381c100b61e6c5fe44f7800e11c436a86e3010e1fdc00387fb015e003c90391491c8911c61b287f7000e0d2650083af015f1fec6b3408786ca001c05783af075a28040439166815f1fdc00380af0dc21b540438a910e9e0d9446e90f90dc61fec0de8349023604741a2916716b247f41de91830d7a4854222908d0b9209dc6708a6508e223aa1a4c0070ff60d94057808711ba1fdc2e385c309ae1e6c6a784c11b0e10743e78484810f001c37086d50fee0d9427b811b023a0d240438f1b22f62b0227bc0070dc21b543fb83650b8e170c26b84bd22f617a488b81451f960184043c08709ed02be3fb8365000e28043fd80ae94030a7c5ac8afd0d6d2376145879e8f9f0a1c35e4365800e0d9436d88dd171e1f3a46ec3650fee480c00386db11ba01a4035878303b2084c5ce86b508ce13ec03281db034234141a98115140222341b48d850fa9280636d8b7d19a61fec1c4498999c2438c2b18a4891bb001c36d87cf8f9e262444687f72406001c36d88dd124224443cd8be3053e004422e82a70f0a01f23e7c0070db61f3c4c4cbc723ba003a3e7c7f72406001c36d88dd124224443e7841d087a171c3c281150d6e17a413d84e509ba1f62490c03700721aea488c5bf0b86046c14f841d0071237690185770ef234944988115164d1f3e3fb879b000e1b6c35d86b50f0a3d74122811b0ff610ae6a7834e86cb001c21587f724060d943e7806908d615c42bc859b01aa0c6417887f9102e079c5f790bf0d691f3e003842b0fee0d943fd87f90f9e23748be811b22ce481c11d81e506960d9c0e08b152411237600387f706ca480c3fc88dd0f9f480c003892122f616fc78d870d1abe021a1b2c00708561fdc90187cf06ca1fe44888401131225d40ec49a59022101a4c4c0170a721fdc68281db06d213744a1d2090e7b11848074401800e47f45f783ef88ce2a921b2c7cf000e10ac3fb92030e7a1fe44a18975002e001c3fb879b0ff21c4422c846d0d661e7c13f8d53050a10041a5836503820fbc42f49438e7a001c3fb92030ff247f44a189758dc248224a1c7110fa7117490447998656077c151821a8e7b1f3c003842b0fee480c15c873d22f615dc72286e10f311cf63fb86d50aee1cf403947cf800e2b943fb87d30f9e23f48fe87f91286118458089598ff644e24abd10b14e1250e3fb920890bf438c63a47d388561fdc57280070b7e170c08d885f22ce250c8fe84c10ff6481c0f2805b0ff206940e08bc50dc602d43e98fb29287242c90a83670695217e2e1811b08561fdc57280071e3641241b38cf9006e00e449880630d76443427b442b800e1fe4215885f0fee480c8bd8bef12ae01a42358d390ae215e44a1859b01aa205c5ff4957800e10ac3fb92030ff22fbc42f917b1242250c3fd8d671a9e32748b349438f3647f4846841f09ae17a48f98ee09243480c15c8e45121f0044007808690bf2b942df85c310be11ac47e850522d63004043485f95ca170c3fd87f7022a046c42f916712160d2c23f920711bb42342b888170e21217e2e18115023616fc5728f1b096a021c81086e788fe481a215c6e700d601a43fc8007121e1b842308b9d09fe10ac3fb920310be005c5808539201d217e5f78aa688571b9c003806b00d2243c3708b9d09fe1e343ac81d9038611843fc8ae511fa019446e8b01201e10843fd8ce10856457442f9201124219dc4a182bb13ae38044d249438d1e35849128b809243250c4ea485f924227aa215cce10856217c21592191242250c3908a4514c23c5450f4943943a404c771492194324384535882511c5243e37387f9000e1fdc48789112411243e3fb890e922334e41d0917a921f1fe400386e70f9e4822475c8eb1706284247ec06b00d22a6c2df48eb93ca27a42fb895891bb079c6008cdd05e214148a147cf95ca1e3478d8d5f00c91b9e3fc80070fee1fec9018d670f9e1b84373917b1a9e15dc1a591670e2208ec77446e7800e1f3c370917d022a1fdc3fd8d6724061b9c8b387111216117401c834b08fe3e7a3e7c7f70ff223748bd87ce91bb1fdc3fc86e7241115de90182b91c8a004400780390aed1f3e9049203000e0ae47228799802213da388c6bb0d6a0a243cf46fd8dc6077c35d46e7a406001c15c8f1b09ee1b842bb80390d93357c3c7800e8aef421c4ab44f788da255c244c78f1ee512163cf8e6688e311c45228a6d191a28ca238c4710eba1b9a238ca31190e29aa22cc6b703ca0684902901a88031b8477381e70801106e35e895703424812200ccdd05e21e7c18f8e988743177481a8ad10bbe2ad411c848486630c74674432593d2278c6f489ea853f1aec7ae86b4816b1b8c2368b010169084e28285010d69076635b85090d7502d623680370d75001e2c380071ad202d4475860f064902d63fc87fb0fee001c05a860f0b2635542b9829f03b2223c1098f871f2e243c4aa83ad0801084e3078573053e3c8c6c185d7229e0da420d834b07560eb446e8eb9031a13ec33841d9800e02d430785930ae61fe40ec82130de22fea109c0b5000e164c30781d91f0e15cc14f89550426355422d87f90ff61fdc19890c71ce209f41d08f8119ee0fbe37b832f1ebd0e8629d8ae722f224bc02b83890e210cc63078573053e25549018577010e1e6411d8f4503ae2bd214fc11b02ca))) (q (ReplayFast.packedGroup 6 0x1cfe00381ef0daa049c04383f30e7e1f3e722878f047e1c742de8d650d311cfe30a8f7287e707bc1f980068bb718dc846829e83df07bc0938087000e176c39f8637053e280492e908c8e7f176c0f780070ff6021c08d873d82d21b9c49084bd0a9a353c1a646e782ce05a469646338c6e41a414f45db83de049c04380070e22176c0338633057228045ba908c8bb7001c0938087158e459a263d1bb06a507be0038127010e185414f8a01086e10f43fc81ee887b1e3c11f871d16ea12f401c44378c2a482c006892083df07bc24e441b84fe09ec35b43ed94e63c0451c42b985020a1435b41ef810e001c30a812722ce280414f87fb03be3fc41428b75007211741428cfb07d9049e3fb8007010e142c28386b50dc6049c0f78401093907be00387fb010e141c28581270d6a140c308806b00d2205c0f78d39125e45ec271916f07de44c20f7c6210c2201ac034874f040a0fbc4a4916f0f36353c1228f16810f021c00381ef05721b6c44587830a56084c3ee87d504be3fca1b2c57713ad0ae60f78087087a131c003843d0dc61b8402482b9010e07bc248841b0fee10dc3fc86d71ad21fec87c80690b92175c8a78369046a0d2c1c583ab13f60d922bbca6d133a26ec4c38a32887b021c15c800703de12443fb841b086e1fe436b8d690ff6005c87c81d90426351c0ed81e7033a16fc2e4914f0a72467c21e838b06cb2ebc2bb853b06ca3f3c2168a271836263a2bbca4b122627da29dcce1109d131e2df84f91f890ae60f78007098e1b8c04387f70ff6106c15c44c7800e021c0f784370ff2106c3fb81d903b61272248c46b1aa910f6293873c886f001c04381ef083601ac3fb843d09221b543a7820507de47f408e92030b8e0eac28284368923001c10985bf0b8e175c08e806508ce107c35a84ff09121fe422144899a8e223c2ce849f19da011a21ec00703de1fec043841b087a001c37187f7057110f604387f7000e07bc3fd841b03b2084c2df85c70bae0474032848508ce107c35a84ff05721fe4221859d093e07840228914883712ec3c6900883df021c00381ef0db6106c21e8017178e003c23fc11b1d2910f6003808703de106c44586db015e24844888ab90bae10f41b482ad092200441d78ba719e110f6043800703de1b6c20d80af12422ae42448491087a107423f44918db6019c1188a01069511fe244800703de1b6c043841b015e12143fb87fb0d6a0a7c35d8785023611fc1a64489800e07bc36d8087083602bc4888921157212143fb87fb1116097477f87d70f0a004421e811b083a45f435d847f877e131c0f5441b8ef22b9c1c4c2390e721c5a1a7c0170026019c1d7879f0835067e0ce819f0d6e23741a541ef869e005c04387f703de001c3fd87f91d2a046c007920707121b8c40888190382098486d849c8713005c74a811b001e079411d92070ff21fec3fb87111402116413f834b071209844478d4703820cac11088230916010a1c4c017128613042df85c70bb6046c373434f810e1fdc0f7800707121b543a786e30ff602bc0de91fd08fe2ae402d91c106ce459c08d9231069d12168468d5488ff11fc1c4434f815e47f437186d50ff606f43fb874f0b8e170c20e914f090a08c48c1834e88ff001c3fb81ef07e71b54371849c871307bc04387f7000e1c443fd80af0072244420e845d0bae453c21e806714020e243fc874f07e6223c8e08369209e06f21f9c0870fee453c11885db0696001c35b87fb08fe0ae41f6c27f140a086c197804287131fec0ef87f90e9e06f48e0849c86cb365453943499cb226b215cd135205107be043800703de0d2437087f705722b9c40888172022056c007920704c6391215cc2b90d910d260f78241010e1fdc0038ae71ad20d241c58a01077e0ebc08d835106aa09840d181db07110d2615c857704c6481a0f7c00706921b8436a80870fee14ec57380a103de0d945728491001a3bfc7224365891224c425e892e83df2b9c02b87fb0fee019c0f78bad00c23f2c0ad80a5102216843384349810e1fdc003853b15ce1fec02b836500ce07bc5d680611f9605941d780a50692166c5a743659402480c2bb89210e7e12f4008878f125d0d2600380870fee14ec3fd8ae700ae0d2403381ef175a01847f18fcb071605940ad84910b92023c05283551ad20d9435d846d18920e265448f59137e288c17e8c3086cb07ac6248a49183a28da1a4c349140215dc1c4902086930efc5d640af823a02bc5724087800e021c36d83650f9e004c00b8bc7069201a43c18b8f03b22e7435a81db03ce068482d804907a603643fd888d0fba0fcc1f683e910460d4452085a692eb1acc3ec494380b23532475ca650afa29223e7c007010e1b6c1a4878304261ad42e3846717410d2604387f706ca001c36d834888e31e6c2f48245028e3c5a200c4bb0f9d021e3fb8401010e001c23887f912ea2fbc639800703b2076c4a147cf8f1a2c0a3e4c5050a02300227bc23506a11006043806b06ca001c27b83ab0802141410984378a02399a200c087000e1fdc23885bf0b8e1e6c08a811d00ba0194200843708ce107a238c0070ff211c227bc00706ca021c3fb87fb00d601a41e987f908e2100408e8ae50f36353c6c344719a7212ec8bd85be815f1f2462b408786ca021c05783af075a003a057c7f7000e11c436a86e3010e) (q (ReplayFast.packedGroup 6 0x1cfe43581611d2a171c39ec41d0d691b26033886b02c23a542e38017083a399a32dc7951c1118ce3c08afa8bb70f1c8cb4577878e40f2125c24b22a115366658a9b0f924952263ca23137e28346d589da896f19f4707418f831e3d7473c4481941a27d41c68471941a288c8b18a6488b3189c5ae444390f218a477b443d833e084c2e344378f1e3be2215c78d1cf90d9e236829e869f078418e823b9ed233a20f1c213083a0a7a093c6e303c20c747f886bb15fa33a2043c78f0e3900e601e80390c520f148ee4039807a001c01c86db10ea46849138781203500e601e80070476049c01c82db07820d3c0f18015023a10dc5ba834d0c4e40b464b886d20b20a541898086869f0f0466e81e720ae3d2c35b881f10c5078e01e823b00720f0416d800703c610f43138c9720b2207c81e41e3847600e416d803d000e078c3138c970f2e3eb211dc03d000e21e41d887f71c6240f43138f72807300f4003834f0c46189c11d86e103de00e400683c323fd07be00b800f08da1e5c68c4039807a0d3c31180d9000e08ec37086e300921b543138039078640f4436881d103e1fec0f7403980223d4c3db88ff003200e47248f01120d08ee01e834f0c4e001c2158367001a0f0c11d442b801e41ec3cb845886cf1fe401e834f0c4e001c1b3886d08860fce1e1903c86cf049c01e834f0c4611c406c8627000e110c3cb83c300c61ad4431841d0d6e0ae43fd81df00920fcc1b3856087e710ac2e24367822a342c1b38e1d07e511c601e834f0c4e001c221879700c6117435a4443802224821a7c127007a001c2008437069e10f4007881116b910f600386e10daa049c21b8007007a100421e8011074a3d943db88ff00321d643c58fc9120d10f601e80070f2a01941f78abb17dd10de003803d0802004c08e8ae5001a171c3ca84bb095a2aec238440187863fb21a7c7f90ff6078c0078007007a1e5435a846b01b207640ed8b9d15760d3c5ae43f3904203ca1b3c1151a16064c07a434f8092204c40a81efa21215820f1c03d000e24840f18a011fda00420f1c79508ce1ad2093c03d000e21dc3098e4d16ba1fdc1e18f72810f250c6a7922a80e71c8455e403d810e00f430a800700e61b6c0938625210205a408d80671f82078c3bc91fb1cd1078e003812700e600f403380870c2a189408d81690db642047e081e319c2067c3fb85eb21f2079422c83530eb2068435d846d22c2213448b41e580ce131a0f1c6db002e07ac35b8779098d00f6003808700e61b6c0cf803d029f2f1c007403d824e001c03986db111a021c0cf829f007a18dc2b5882306321fe423184b708d228043fd86330476078a01ec19f007a003c21b403d8f0a0a9c5d98d110cb600f2039c087029e05a408d8007024e057403380730dc6381440888191c8d01ce3fc8087029e1fdc30a807303ca11141a741e5810e053c30a862500e609dc0b4811b03ca47ec00387f702ce1ad40f7806116ea0234389808f0a9a17246038a4883df12f420f83470a9901ce043814f0c4a049c0b4811b03ca47ec3fb861502ce07bc030808d00e6023c25a854d0b9229244758c06869f2a245388a37190e29921a3c4e1088507be0f284bd010e053c003812702d2153422e841f09c201ca0f2c087029e05a408d862500ce049c00384c700ce01a43cf8017069e38cc22c41bd84a609120a7c127037a1fdc0438007029e079436a87cf03de100400741ef800e021c09381bd0fee053c0f286d50f9e3dcc3fb86d50f9e1b8c89f85030a1634e474f81eb0e3a24fc57c83ab06320d1c4d241e5833e280414f863708d215ac92e89e10ff21f3c007414f800e1fec3fb860f0c22079437186d50dc21f3c0248f5312aa053c84f89fa83cb1844500829f0d92184421e8436837b1fdc00381e50daa1b843718127010e1fec0de8811103207bc308920883df459c903917121b506f600381e50daa1b84904800703ca1b8c36a87fb037a1d3c3708127010e183c3089167075a47040f791fd08da395c5ba41efa29e049c00380870c22459c0f286d50e9e081400a81ef0d6210740938007010e18448b383ad0c1e079436a86e10dc601242f591d31ad227ec6708577122e303c87a41ef875a395c20f85bd0962252a0f2c007010e067c500916705722dd420d829f024e1fec0f78017240e07941a9834b0ff216e42de83690e9e45c41958221090202d421f860f0a6e139a0f7c007010e067c500916705722dd414f80390bb611741a58007024e351c3fd83670ff206fc3cc8560824f021c00381270db61fdc0cf81ef002e2f1c0078615023605a469491fb07e51b9e475898887e71fec6a7894317f107be0038087024e1b6c0cf87f70ff607bc3bc8ac50712433408a83f30c2a1cf2356ca23072e27d224ec9e511ea158a1f9ca01087a406a0f7c007010e049c0f78067023605a426341ef8db61fec0cf87f7140207bc490800d04770ae45ba41ef8db6067c50080150022176c3c282b90836222c3fc8e350fad067e283850b0d69049e3fb8127010e001c3fd81ef0ff2067c371823b023605a48fd849c8477001c04381270ff607bc3fc819f0dc6003c3e7849c833f067c033811b02d247ec3cf8458833f2804007920704761f3c4b4819e83df001c3fd8127010e07bc36a873f07e61f3c7b9811b0dce018425e854d22f61c5410286ad124d) (ReplayFast.packedGroup 6 0x2440c9855b152601cc14a83c314c62a040f789d90ffa081653c8a870eb625f44af89330a7a2a545378721040a17e42fa8d770f622dec45e4205952a29e4543855b040907be1b881ee8607319485741ef92162a9456841939dea2884035855b0f2e01cc7f6828700ce100406c903f0a7a0f1c141838b10c23bd45918a9304d2298c1b285f90bea24cc4af897d14162a1c4f98a6f153e07bc1998a811daa3a54044811303263c046b783590eaa28d417d8303133e341c4de41ef8bea17e4134895f12fa2a7c035855b0f2e0a1c81f8a6f078e27cc499838b00ce018c50081ef0d7e2a6c4de829706060f8c0958645110601c21acc12900e301c445e88b106b20f7220bc3591161036600a80d90d790d962ad807315260d921e7c82d00d90d9629e855b1fda0f1c86c82870f2e2c5c35e43338e2e403441b851e81b3107466540738c4e18a40398f730fee32bc039c07301b20d9400383331d8e1e4c0f488110d6d0d9603980d9000e0d241998ec710da21e414a8a23141a27d44df838d06060ccc82980071d8e21b4544834910f20a543fd84c686931b8c21b4333800e1e4c31486270c460a1c1418a011c921c743708f9a81b301cc06c8a8d10e645b206cc62300e60a5406c8090826b1ff454a40d980e603645fb8a8c81b301cc3118a930bd6036444c8f671d8e43641438e49088a0a4452340d98c462a1c03982951416288453187930c4e04d47b381e90d7a1ccc06c8a6f066626f43ff892d13b10cce03981e90f261af4222833314c504d63c989f3026a26f48d68445066504d614a813514150cce21b81df21661b94537829d990e28d209ac38d044e2bda06cc73b1fd609ac236407380e6036400388791de50366039862301b20244546887307720dac1a5828510c503660398ef5151901ce039878901b2001c7db905281b3188c06c809100e629d454640d98c4e18a403980d90da628047628a8c81b347d403980d9026a105a146cadd133d04d61e18ec51005036636f891680e7188c06c800700721fe4146862301b2001c3fc829d00721fec19983490d7e04d43cb80728693280c09a86cd13510a7606c87f90072001c311829d051b440c5228a7f143e29b4504867706920a3454e89f0869329b44eb8135125a26ea14ec0d90072001c14e87fb0667281c50e879713aa0ccc12489b886670a5c1ab830707ba2a0c1c5886d20790a7606c8039000e188c3fd829c8627203c171863d05210ae61618332853b1e5c14e86e1062604d4039cfad19620ae41a48365139628fc4d7835700e50d961c6882d0a7a203c19986770d6e2e1c4e8434993d6270c49689a68667203c3fa4313938a280c33b8721026a3d54348429d826a0c4c436857705390c4e51b8f0114e10a7614e89c9069228b214ec29d057326ac4e3429d853a3c044e889b513d60e34113429d9e02280a146c31320b109260ef8ff0826b1b8c48b40d981b2092480582490c4602441e18a79148e2a1c5409107152617ac09a424981b2200431180d90492282c14690d9208615da146ca8114de19dc523853d105a2a4c2f58c0513e636c42ed4259888a0a42124c7970786410c43140d98c462a4c06c8a81012209242188a9484930f0c5438a790bd6188c5238205a20e04d629e8c9508a2114c4be89331b1627ec56140d981b2188c3cb8205150227645058a21105a0af41ab813514de3fac0e181e921b227cc10bc38d1dc504d6523853d00da1e5c4958134840b1e5c06c83c310c622643fe8a81150e27645378e590f2e04d654d89bc823f1b943e740d98c460ae404886230bd603642e4891281b32a3415c80d9026a21743fe86270c4618a44c4846d083a00542e2811f1dba0f3c42040d98ffa188c48b80490c521e5c2d285eb0d6e20640f4801501b20ccc8848364826b1ff431386230c5207bc3cb82b912ce17ac38081df0492081435e846d124e10746ac829d0b8a017409a821684931c040ef87970bd60f3c70e8217051a096412442178e02169410a821720b23c3489242b98c460ae43cb8e1a85730f0c31188631132163c15c8e1a8b1f2b442dc8af2857316f41e1886311320ae441a834a86cb0d9451a8a631442163c4cf45bd878629841e1886312ce2bec10287bf09ce16f441a8698960728d45408a871e0229ba3dfd0350f7d2bee1e1883110c52be676c840a95eb078480e4abd957a171a573c3c510d52b863c086dd0d712b3e1e390d4958329c45b48a7a957b140420e8e9495730ca46a54aa780b212c4030811e954b0f0c8e5490b92163a1a54dc6e51df129ae541867714e11efe3df8ae094c32264431486787721e4c4334a4185fe27ca51ccacf1ba5286678d85bf0b8612d40878d2523350c4618882f29423143c60a4a058f123bc24fdc0a703862bac17c89f293c30aac11182630fb11536311806b08d6196c83c854c935b046474a49a587763d924c4d1e3053d25a6435865b140125564358955078e078480d85010d71255648b83ca92931b2c5374203855210141018266927f2a2460c89be926326845248a230eaa27d220bc41714de26f450589d9125a2882493c015083a1ac42e2828d023e015c12449178f2e3be2489ca35148e298c61c8a8687df0fbc0084911830231ea47ac691035e2762410c4811445207e1ec84c11d2a016465048198c4e18a41b347cf83be1ae23e4c17507bd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf2c42d80c518020424006850d00ca12b42dd85e9028a1fec04682ef01861ae43718560801b003474a80cd199504263a780390b8616fc0668065095a044c02e81090ff60e0c09941098072001c371810882670adc12540cd801a2a9c26040c580ee00e404c8007006a01cc5f783ef003221e41e5885b08da2af428083d90ff6031404c80770072001c0398b2f0092199c2b040c5863e0c742b0401980ee001c01a807310ca21ac43a87590f2a00640068011001e1b8449040998fee01de54680c514c601dc039809904e22a1c06684bb200e111422f8622819b02640628a6300ee00d40398dd3019a17d43fe83c919ea1d640698b1d088a29e41388a6f152a19d484481c30d4d03366e98a0b13e6033458e80c902ca267c12787ff14422acc4ec40cd8ffa11140668ea714f209c45378a950cea30445058133144227cc066891d137a0e340fb8dd319ea21840b28fe315da15cc568883708de16646c6899f03e20c140bb8335051e0f8a066cdd304e22a1c680816520520a7458e4099818a282c531807700e602647a68cf510c20e2c4398a21068e033458e80cb06e103367a684c710c1026603b803500e6374c1138cf51d561e7404c80d31d4a2c7466e80cd1ab902660398077006a374c113886510e6288467a8eab0f3a2a1c3ac8a8114c640a44f9814b12be24cc7e48a350bb6118c4cf8b1d0b160c140bb80a718f2170c2e48ad1049a037432791b50131031603b803500e6031454683c110ca41542de82050a0a122a102d0551ba60ccc09acea5211103165468a6300ee00d403981350ffa16f45408a6f150e0a5458e8571040a374c0628a791c5a28d42cc8210818b374c22c80c518f220cc2e14205814e081451083c50236032459d899f1612276214aca870b7a2a0423f8a79052a38b422f8a3488ff11ac234847f1ba51536034846b0a9a12b480346298da61ad21a3cf4d190633d2108cec118f22b942e388330a0a0842062c46b0ae22c743ca8af100d203142cc83470e021ad22edc0c91c9d089e0b28161157a2c72048c00d121d01de03980770bb6298c048878b10c2089c25d8e9f0c521c745438db90d7a11142308623997e28d2113c0770bb601cc0488035151a188c2fa8d0115da0e2c3c58a0b04e22a1c3ff89d913e6288486c90fd058632f411381c3137a1adc82086bc8c5312ec57f8e9f128e36e435b4627811e341a311cd010f162692143c765050d17e60d081ea8beb34043c583c91ec9176e03b803500e616f42ed8a388b7b16f46e983c51cb62b9a2edc79109762ac42e3879b022a473a2dec79110c212ec558924d106e08e438c458f921a06740f844e9946e3f24538407780ee2a32084c86b07922554558407780e601dc0848091040b21cc7294109821201dc048807312e61ffc4ec8a2115261ff41e08a81148e08145314333a0aa0f04755879c821301dc01a807301220424543813590de352437d4109821243f457b410980ee024452389f3220e2a4c57b8a8114f2298c03980350f4a0a54510897d12be24cc27487a5026a14f45bd82bb0eb604243ad867f219d0a563ce8ae71ba504266f78b370a7a0ccc1c98a9f025a1c8c084412d9bde2cdc3d887af025a22f2143c1cf1e5d01de039807710e621945ae912280ef01cc5918a87050e01dc54087fd14de2bdc5058a21006a24b44de8a2103c20a546e990931d2e267a14ac58f052916960f090b28623031c188458f83c242721d2c38d1e9d0a1e3fe807721b2291c54089f314de282c29e82c3079d01de3fe83a5078a00d4143807316462a1c1d283c50b1e169403b8a8114de19dc39087ff11ea26f22d2c0350dca2e7200cc00d0031163e0398b231605147e0ed81d8868f21841a3806503b61af4263c501091720cc2df434791fa0d1c1f74401950e01de03b89bc874b01cc435803523ba0a1e3ca8dd283272a1c06cc949146902be51a842d14dd018e5558a5a80330e94008800f11fe1edc4838fc9003100d601a800700e600e403387971fda21841e383b9102225a201aca8d00e600d41dc824e806b02bc505807306b2064c523806700d6288401a90d3078e1e4c3cb8f5d03ee3fbc665806318ca327c20e8b1d0ae2032c4cf85ab0936011c82f8e9713b100d60c98a4701b21e4c67a80350e76445a01ac03500e60d645318193148e2a1c0578a21141627cc161838d01b20a1c75381f7080215cc05383d918ca0e14250891d137a0114635899e880300d40578a630326291c5108a0b13e60e342cc8371933e36b457b403580e6298c0c98a4706b22a1c05780d9050e1e4c67a8aed10c2019c035883908de16ac58e80c5091600d2143ca6f0f2633d41438e49053b1114231829c81b302bc03983590326291c53187fd15022a1c033806b14de036453c8ea7152a38b451a8365103e484c58e4365802a0dc206cca8101b20a567808a3483df111464340d980ce01ac7f6879708c60a1c58e80d9103d02be0398193148e298c033806b078607bc1b2886b13b228847ae80af05f2029c0658b09133d02be0398193148e0d6453187fd08023a9c5438a79052a2a0403580af00ce29bc54a8e2d146a484c760406380d6207c5678062891720c481543358b32122c11087ff06690dc622d8ec0866717e472e4193951a064c2ad809100e60d641998a2106cb0f0c12743598f122bba199c1930ab6) (ReplayFast.packedGroup 6 0x16742c745bd8c022e622c7c6f11c1516160d781f88ad7015c11c900c8887110c532454d8b222d2a286c1470bcd1406013804b0431111e1f7844714ad13a62b78167053d131e2cb84630dc212b62b8819f053e059c2ba44978be230ea249d0030d75122e6d28dbd019241ca0dbca9708d2078436c81d90b4a3fbc4908cdd036e35420a0c6690ce2050403c4483911e167467644818bee17b44fb800d13cd11fe3b08c6e88e3209c42644178c0243a21adc35b082d116654885f114ad0bbe53289f514ae0bbc524444d883238f2221ca2313ea2a447418a5684c7018c13185508877111468a44399b52003411344359b4e3f6c4fc442b8aaa0fbe51b842d14e10e1e298872e870719dc7d7437193ce0e5c50a435992ba21321a7cfdb16910d1e20d8bb2866b186c73743339ffa43b2192ce0516660d32182caaf13f2213a177c0b1101e161462c42cb8e563caa15bc71f12690a76224844d15410a5652b85cb14c9098e49d8a2b0b1a265212ac8d505ea0bcc30d861716b106e6371834e834f084c26040c19b72069a051c167049d000e45388f10a7a362c2b18c9b0006115a030cad9229500de0228329042201842cc859f006d018624f8e2908ba419a01bc1b9008a0ca410891f900c203047a98181006e0aa44868261081d00de8fc8061008a0ca410880c11ea60ebc1218165030203cc0b08169077606e467581e10406028c01b814508ba1ad418187590b8225741c590d90529028e658816102d243641c580a3002a0954546900d14de291c50580191501095686c87590d660c0c24d85390b820a72060c221043e0aa40df406180c20eec500406195b20b2c0228263037233ac1018329042244dc177901b075e05a40b08061056e030402e84390d3e386474a825485df2b64165804504c60ca410882ef093610e402e8037043e0adc3fe83af1ee500de7a980c1006d0bbe1658329008a1acc57e8221043e0ebc15482b685972d8c54b83b515f90ade0dc8ceb226e0114131838b04060ca410891f907aa06040b280f300c2027c02e87fd070e103c100869d21661d6446e8ff9096a0a764ae829590aa2a3a0dcc203008a0ca410891f907ea0fdc5e58221121a3d4c7148165075e0eec0b481610b46167c2cc80f31ada224c0dc87fd037d098e22e8435093506e602d80570372028c00a900109361acc80684c119c2171c12ac95d12b62a3a101c045065208448fc82af217a24347a98181052a015c131825504c206e4101840f1c52059407980a320020a74359848313c10a7624d87c515bd0a5602291f9055e0ca485e890d03b60a540c08bcb042201740df80c11546117421a849b053a01942078165028603ca14ec7c511c90306194809f01810a5602c805b0a5e06fc21c874712ea126a138c329008a163c110424f8c62003431b424d830e34c2125ca8714f22b0c5404023801a008a113c53f0a7a28ea108c1df054608820fbc4610a42126a099c06b00ce0a8c1108b590809030606081811a0d04be67481e11ed1030e27f850b0ce102462b980c9012101de0e186b880e70034310856b0e21004669b8a72801b003403980110c2621dc430800708b21fdc2498076801b01cc008861310ee001c22c8099225a00e4221800c80ef0044039861310ee001c01c88610eb244b43fb8633191e288c3fc8a0d13ea29245448a830dae29c47808ce70eaa3dda039c01100ee01cc3c8812f151901ce03980110c2601dc43088650f26374c0618a8c818b1ce449e87d68187030c008407780e601dc0629227150d031603b80730f4a2a3422c80110c26439a03bc0771ba601cc0628a8c801b0044309800c82130f0443240cd8b3e19a2062c0110c262194061c5d91fc501de03b8a8c81331e5c43040778022184c09783590f2e439a039c01110e22a32032c181059500d63c4863e803314f41e7401180ee1fe403b8073000e00443c5886110f234043198099007200d40328e231bc600642e185730186207435b401980ee00e401a8073000e0044680878b10c221e404c863300ca388c00c86e10d6e170c061c79b22f636e438b40658bea12ec69c8d850855006603b8073000e00443c5886100723404576801908da204435a401180ee1fe400840198072001c22c88790cb5004603b800700e6004403280190f0202646ee87590189019603b800701861b8401c80990022110c039806510ca21843c08161071610ec6398abd0936403c02287fb08e1030e03b800700e60194430878101321b5c008886507921d640668039141a0b0c2218a2302c20e2c55e8d6905fa042417181c30d761afc37180c282132c14524406580ca216c084809900ee21d40088039000e01cc5f78c7303ee04ca102cd0b01ed07de03481f7103e3f0c74a41f78dc211741a7900e826701dc43a8073013231cc5f781090022110c0348039000e04cc40f8e9502ae288c3fd88151026342c07b848082671b8422e84970b4624c45064113883a11b2084c0650eb2026403b8875018b031453240cd864a27c2062ca8909d22a0a061c6d7127d019603b801100e6006643583c900d2001c364873e802301dc01c8007006a0064008887910b601942a68f64802301dc01c8007006a01cc5ae800d8022003c0064065803201dc003803510b601943708b9c80cb01dc0038035013201cc5f783ef10ea31cc01c801910f2)) (q (ReplayFast.packedGroup 6 0x1e7481c859d111614cc41181b919c226ec1f6441b883626821f6c6b7040e1f7205ac00d152101ce003800d007a1fdc03980b5037235fc1f6841b941a292451186ed13e90fb64ce89a3121e262c4c8898d100e31b205ac073016a1fec00381270b26183c5a7827f89223b52093c7f7001a00f481c4073816a004c3fd80070dc6003401e832b00e6049c1f6827f0836088c3cc80430c2618946ee441b8656004c3fd80070dc640640df8057014a3ec450081910809049e19586e3111e120c02181b9024e088a1f6c007001a1fdc1b3c1b910bd09fe00386211bba124406a4073854601cc44780b5000e1b8c00687f70372217c08cc0130232184c834819f04fd046631281e280e70a8c19580b5000e1b8c006803d0fee208c0dc811912b6004c03981e30c2641a413fc21311cd078e00a80691359046619586e31046005400684830b2604640cf8f2d0e210466154914f09060054371827f0b86084c08c8366824f406446140b58f3a003401e8007016a1f4c09386e303c61ad422e83ed19c21fdc5418a892322370213fc2a91fe5078e0068007016a1f4c13f812719c200f4371879d0eb2078c37e81df0836117402183ed04420cac18241e3800e1b8c0f1800d007a482c3cf80691995049e00386e3001a049c5b1806900ce1e7a3e9c0170dc6423449d86fd0d76078454d427f8fee003405a80070dc600f43e986bb03c2256a05ac0070fee1b8c006803d0f3a398c28f81db16021adc3cf827f11ba019c05a80d508c6035c66e895a81ab1fdc0069208816b001c73181db0dc602d42c98b15169e010c06a831d044102d600386e31cc6076c35b87590a3e003401e80b501ae120c66e8d7f0a7710d429d41e3801a12c40f1495b95223384871895a8e7b103c203815b1db10fb654283ed1515078e0f1873d034d24ee23486b483c714143cf90f700ce078a3cec79d001a1fdc87c479d8fee1e7204cc86516ba02641e2c3c50c251e7652f8a8282130f0408488630a16423c3ce9015050a25e41a983750116048232dc93b113a154432d899684af0ab412b8880954f01a40c2861b20212a960ad90108c5718ac7ef4aa39546268252fc82b14ad27564ea8a5e9547227453249d78f221e4c30949d193ae3ea44e849318b96251449889971e02263a529c0a7161127564cd8a53128a275254ec1db16292a6e54b879f00d231fa54bd0ab241929fe14181f50226021a53ac2bd079d29ce2bd855294db178458f42f781ce0bda530ccc90c25296e2e58cb487c3016c02b85e507c1293e1fe818112e6331a4c9c99313cd27361568f949327293c4d889cd190a264a51fc5f1129d28ee03480670f4528e671f8a33006a1bea046c08d1cc528ce762861f1d5528ae431816910c1283e3ac8856940f283c15e89dc93ff27fc503882f14a526de1ce91528d4f32c435389b6944b165c37084631bba287e2858912943b21941dd8612942b0634448840e941300d430e4a03934e218a4fdd05105e127e666683791fad18765d18ff50c3927de0c689f18b3e19ca249c4930d6927861bb89c99112210230ec61d0c25270e14a8459187526ee3ac8304936b05a412749ab8e72219230fc61d0c3d26a60538eda934f142c12749a58be237fa159c409081e09f4159461f8c3e184a4cac5f10b5d262628381670c2508ee0f086df047525d618d9090829b005c0a649738efa1dfc30942d79d7a0b4c76882d705820d8c55f496982b6056417c47af8d821d8c92987ae83a719d433d81d28ccf01a43334427913e109c45849678be2215a4aec7170a0a1c6a4aac78d1a89136638b871d09b212fa4a4c1690c25251e1de8e808d9b0a5c36681f8927f01a403583d0927b14fc52b4287901a0a1a498ca33196a29b21e9c351069605841e9492b878a0f0c30940638aa21fe4031492785763e8a199c33314f50c966858324924709041a842eb91220baa490c3bb0772184a1f5c3eb20c9063e8308067031d247623489178ae2185c489c57509d215c2487c9a30eba266a486c19f053d1cee3c5873b1c91242e4cf858d146924260b38f0c920f0ebc1a548ff8f1a1e3c30948fd875e184a472c05d0bca0aa48ed48c39186239420382a3040223d635b81d90f3d23960ad91051401230e207840904023c0c35b48a78af215cc23185aa913305a46564893911206147e9840891071d74543486d8dbe0abc10d47378ef21cdc3ec885d89a61c5242dc7370a621f5242ac369075e102a429c1e10dbe23a241cc7850f06184a41bc66f0cda14cc2d44833944a15e2416c60114ad20764448b1f0811206659a84bb0c4216fc09d878d1a7224944bb8ab51f1520462308ade8fc319d488e47cf94e21b344df47bf90fe3bca3dbc62b0c5a118c08f86128f37094c1594755802e016c2718ff88ea32ce416e8eda8e7f0f1c1e48af50c251cee6dc871c832b011446a80cb184e05740ca47398c5a18ac3094275909a09d442847338db61b8c62f426f86522cf2083c8c3113e041c13747238c2618747c64719911e208a37dc3c90c251b26300891a8d4f1fd433a89228d3b320c431850b10c9199e03583d28cb710b44c7464f90aa1f844294645808a242231ec3ab05f118de12f82b48c6712d43a085dd08f6314a309c6131ba518c615786f50ea1105e41384168c470edc17b46138fee3dca2fbc6f3164917d636d8ac48b1f) (q (ReplayFast.packedGroup 6 0x302c71744778cea278c216844f08ee38bc3d384a686db2a2c1e083f31086164c21c859d0b421fdc1b64a4585763432518d0ef1489266e518899b1c2627ba545c587150b21dc391d03d0e450fce43b809981320fcc30f427f908609fa53bc6e316c50f161e2886494bf176c3094a598736345a354c61b1e4909ce35482730d45289602c853109c237f250fc891055e27fe2998fdc93d321ec65d89dd8c3e21824e9c5290c25273e4038d148d731b7c0f086b890231e0c40849c7828a17a24e2c6250c42184a4ddc7d71a761e8a4dbc31b1e7d26b62ba8571019224324d5c4dd0a69268e67f884c933b20e43ec498d8b3e3baa0a8c60b02a1262e1d983b50c2525e636e85290fa92586235857092b70aac7ee47738c8e19242658bea89a322bc16581b10d2d13265b887731cf5109e7b482f080ab014426884c9084e30b402a48c38b2a230a03ac5d900e9254e2ca8a9892831dcc58d492590fa1dec43188610e2a140c490490f8ef223a40628db891f31b7c1578f090fb222444b548f38c0e0e6c4284631907a18c230ec87f1e721872473c18d112209ba461c3170401217e49089aa903f2d6c2318a1f15591bf623186fc903714cc448834710722e723e9c1e117b60c547b4471986321c623ccc5031369053e2d0888f11f20634196814f01f619cc3cc816709fa18e224bc46323510fb62e5849687430fb41d047c7831a0c5c20647938f2628323b6c76d13fd1b2e51c877b0e6a2b5488b8a2b079506b6365872d035a30ba318c2af0a661bd431887df0e6a1d143a68b4d177a0bac0c5850b1102102c14586128f5f0e6c66c479f8ed20e644274799911e001c2d088f9024e0634308804901fa19cc6d791988c6b0c7c08c859b019607f4003857511aa141c0b4863482df17f40b747938fee282a3b6c00d2281065618d859903291cee43883ed1ece1c8e30f88648e232c8c36f8b310d3a0352213c5130d221a3c0d484268dfb164448b46e78b2a2352356ca650a322a22331c8430dcd042600681088837156c20d46418cea1eba319c00d0c6518de41289b6869f0b6c1a7444d802e11322d3c2bb0c8108be3fb822e840b1e2c10241e5822e07920b9c58b02e514ee4038d2e850f1b041434121901a1db2088c1111cc5045e08b8e6281a30344731409f813e398a08ec11d1cc5005600a81208027004c09040d78026035a240cffd09022a4228fc5cb11e512468aa8a48890b295c53285ed14910cce8af8459066512064fa90c51706288a21ec18b1b6910de3568a9088374374836918d0aca2f5c058898e87db3d9c1e48722874321dc43288630f26187a15ac60113ca0e5c509427f952245944038a4884d710dc123425592823cf4731424993a6283211ec5730af21644237400f801e08f404342478c261e345ce420f8b222e42045c3ab1caa00cc1b590db080e1024695879b04a601745b28f3d0116398c1228efd0e820e841354205924a1cea100c0cb04a9078e0d78c4c837f377c04787f0829f16841968d47031a1b843718ef31fea012430e8f0c824f168c370882282330c7c2cd88d51532049c4a08118824f166c54c846b11aa05a44e74119a11a15bc66e40d582d22802044c7f9000e068c00888190692184a025c223043e012c13d82b50c6e016c38d8ff7060501ce5bb81bf00b63e5201ec9e909022792008c0070022022401e87590492035201ec0070dc6022405a800d037201cc01e87f70f3a053a06ac6e3016a00345ce86b70d6a076c22e8e6303c618547f44089800e1b8c08c824916c6003401e80070dc6004403982010c26022406a87f70f3a00345c7812681131b8c19785a11e521844109843d0b7e0f64044866301ed0806008832f000e1b8c0068069040216843ab81830c2a1fec3888abd02be0812100c00d0022068c039803d0fee1e740068127952233848718952823301cc0088007001a00f43fb879d0eb2046441c8127029e068e2cd80c91d75053e67083051521049e19780c7165d046600381b900e6004400386e3001a00f406a85a11afe00343ce853b0c1e24745a78491103d01ce00880070dc6351c039859b1d92035405aca2516b501ce00386e30022351c3fb800d00e6477c3fb801100e6001c3718d4701a901ce00386e31a8e0cbc006803d111a0abc52c90810b7e170c77d8ba514ee184c0b0826e8023001c37187f7001a1fec0398011065622341578efb016a0464241908114b2170c2df8cf3174a10340b0861282333b2433285a6816b001c77d81b9055e22341958ec90dc6164c2cb8b8f14b2010c309807d0bee1894359916b0b85004603980070022080405a8ddd20ba189441c40b5800e1fec00881b900e61b8c09382a5016a049c0218119041e01cc152800d007a0aac12382010345049e02182010ff6001c00880730dc6088409380170a3e053c312800d007a206c40f8572824f001c09385930c1e2d3c13f84848403001c3fd8011037201cc37181db03be02d208cc0070ff600440dc80730dc60a94100821f03b602d6003800d007a1fdc08c8b8f211a02d4489420180e6003401e80070ff6004437187f704023fc43e38823016b164c81c40118ff6001c371800d007a1fdc05a804300220c740f08df11792053412d81be802300444e389dd12c22712008c41b134600447068a4a816b1fdc3fd80b500e6001c371800d007a) (ReplayFast.packedGroup 6 0x77c1a48a77009600b400682ef0dc61e2c4d081df8d6a077c316404b8f161ce489588130da90106022804a80371a9c00d8cd500811d1e448840b0fba061429586128e7f060c339427390f627a465d878704e51c9615787248c6318c450f472586523f92379c11100b91226178848905f11b5e41288508d4f1a9c4be41bb8e4a06ea353c7f7130103163bc87350e2e1c543eb87d5018a09e427c84d30562184c58f805d108204ec571890e8c07034c83a45f78d7a41d417a45e794ae273c524458f830a19844b9910e844708e41a8419d85520172039c32b111a0abc37985f70ff6088c0ce8072892f164424b4577a2d244f418a81e110d914e607980f70b3e012228fc18d142a14ac69d87dd1a7a3bfc3dc450d91221f1a279c0d1011913c643f916d09e113a630c887f10ce13a2278c87f07723fd43c8861289d321fc7c78ff50c2513964af893315410ee643188610772187a06ac19f01a9138e7fa897322da277225bc6df1e1112560dc800689130c6c761447982362b8a23bc5110bde191a23ac5f30a3d115622a84f109e616ba226c0cb05f207a4226861288b7479c8f082f2889b1654354444193163a4a20cc77f0e2e08cc86642b5856a2132182c039060909267fe803904910dc670689a0856b213c15a8370844f070c36641c18dc21674060853322c21fe424480471036117425085392339051e6a3832d031a103420490c304ba01740a381430ce6377c24a804881df223c00240eb869603a61df83bd0c250306378888b0a660304074805b09c61cba074c0c108ea1674378888b104614cc0748e070cd203bc0c181891ac6163c309841913fa1d1c22040e981821674378888b104611d418f8eed0a661fdc01687f90a72113420c80070b1e3ff428680e901de15d4338822700d6030c83840c188ea1674378888b104614cc3fb8f911c2a03bc33986710a0e1fe423b80c1068e41c430987790c2a179c02b8e170e5d0306378888b0a66167441184751c2a03bc33984770ff23e44338850701d203ac18f8eed0fee00b40038ffd1fee14342f3805702761cbc0e08e17044e116c30d808d0c2625b48fd80c12391089e7ff82270c7234a4353447780b6139439744758a66222c378859d008e163c2508419144a1fe422041e58842254209ec4b7027a00b46bf413d827a07946ba43318e7e0cc21e4c3231f5a2e7440a83c91f7e21aa0f2c47708f211d43ac84e90c0615dc3fb8a231ad206e481486b50d6e3eb45ce89bf125a11740f383c903ca3292274c4b7027a13a2316cabb01aa2ada274c79d0fee1fe46b48f59087229ac4078c3488ef1fdc09e8603001a338c5328a37052a29247258a56864f21e4191c8631f4e21820efc507157504f623c813d03be0cb426387f906560c8c3fb856083bf11e423a875916b611d423c813d0fee1d6449d84b7152221e441186b51e5a2efa09ec7f9096e2974193847508ee11e46b487fb0eb21ad423588d30d6e003401686d50c5a1ce42748da103be012436b813d01f51b5e4c9921f1262275236ac6b508d615cc4358165140111de23c875911a611d435a893b096e3cb43fb881310c22a42193c7f90ff6180c01687f7001a0a54193847708f21d6436a86d713a2487c49e865a8daf1edc6ee46d58fee2562301c4b71afd0c9e3fb832f064e11dc67189db137e3964814447999c612dc2c384788aef21e474644b799c61d7423bc7f7150511d63fb84750daa1b5c371847714e229ac4df8faf146d12ae40387ae88f336ec53e44778dc211d653d8a890eb62a0a215d0c514f5106e404800487e71b8c1a48779171e271450c861287871b945e443a1876e0c5c0c687c7081209744fd438f8dca2d8a09ec0f9027a38721b6c86110c60f0c39c409990e20262139c61f078900b63fc802c80df1d94255402d84e601bc01688770b0e1e043cb8795150a187c3098069154909ce03782730c3e1e5c2c3427384e60fcc2c3427380de0db4145838b071e161c3c087950c260f246b48ca5057a3dac43b8d690fee1fec7ac8a49150609cc6758956871f44b42c3436d90ee2192161c28b22e901be03785868127218c43083c30c3d01be1f98ca51c3e01bc0494153a13628ac31f8612812744b48148877001a3dac430861f0aee27944f389ef160a3432037c06f225a40a443b800d1ed6218c4308fa70dc626e44d789b1101e3432037cd6901261fdc43b88611f4e1afc36d806e812721dc431406fa05244b436b8a6b194d00b63fd802d151621dc03783c70792187c5ae861280df0db454587f71ad23d640a98093060201ba139cf7b1341054e2c98a48812716843fb89a080df32c423a402d9086164c21c859d0b4215ec31d802d144e26443fd89cb013629245fa87fd176d00b63fb8a8b005a0f1c1e486130c3e21dc1d085930b3a3f7c878402d8ff2164c42184390b3a16840168a2d14d227ac7098996805b164c545838b0b3a16842bd863b012638443fb87a5108610e420d85eb16fe266c016898f13c6319c6b4402da1ba00b420d8675089e1b0c2b3827300de2c640a988bf08f222b44fa844f096e335c01f409395160e2c2d08093133227b4633838e81270db4652800d10ee15ec2c985a10b3a210c21c90dd1462312c23b82c3083617ac33a8a8b071601bc58c87a7123e28a44c786030162159c17384510fee2ba4049842a8f4f)))) (q (q (ReplayFast.packedGroup 6 0x2ba2177c75722c2030216aca71059f29ac1f78692856b1f6c83e82b084f3380c505426b8dca09aa0efc87d0c56077a131c2790f35097e207825f0565095e43f86190cd9091e30b861b0c25085e0c6898c83bf21a430941a38dca118c2cc89ac82fb1b8c766415d90c6218488b87388277185c373410792be1fdc4b140898dba0d1a03ac93f07a20a2c53f4063848208e408b810d09660172011c06700d203ac1e940018e6a1fdc44387ff13b240a403180230112210449285c9151e44f4000863309ae17844b88ffb0e2a298c29f87590efa25cc2f8807524ae03ce1a6807f81fe366203aca0b10ae01fc8c94001910e1cd43fb87ff13b240a403180230112210403a87150e3625cc0798ad1020e11e412b800107b22ea2079c8870e6a1fdc3ff89d92052018c011808900ea1c544b987590e36249489e8a8f108225c47fd80f3055a0f8412b858f081e102c50f8b9f076a0cda079c53f0b92333402e8a63027617c403f89f310ae0e2c1ce834d141501fe5e0889d133d01d603187f70e6a221c3ff89d92052008c0448925151e21042e484a300ea25c47fb8ffb0a7e01fc666899514c501fe44387350fee1ffc4ec902900c6008c0448841055a0f842c78533221e102c4b9838b02d222641da8b9f21bd01d644387350fee1ffc4ec902900c6008c044884115a2177c4bb8419020e16dc1568613174e11e45d4800080c7221c39a80630ef21c5403a884109ae01fc69c8ad10bb214d4565407f8e6a1de438a888700ea210426b87f700c623e44de8717146a40a43ff89d91fee1af44c381a10502267c0f58bc11ba612e427c9177159641346dc407580c61de439a871511f201243fb89bd0e2e28d481488870ffe27641b58b1f06f20dec6dc84b3095e134c3ed86bd054e0fe41fe898708da090c309899f1e76032407940238fee28d4443873500fe210403a80230bba2b442ec89cc80eb1fdc39a8887146a01fc42087ff13b225c429f8074820f221c3fb80231ba22b4203ac5c9146a29e4361842d0cea15442bd890b0afe16243498a4714c606bc03a85e10bc623944de407f8fee10b453c87ff13b2041c03f82af188e26f2083c7f7163e068c4b8853f085a14c45318f071f6901fe35387f706d6282c58f81a312e220bc39a87ff13b20af4262835514f21b0c21686750e0624cc4af815d198e2a3c89e875912821a8c3528693089206640d8807f020e376419f4089963e1cd43fb852f0ffa29bc0318a79011226f437a8eee80c71de403140898fee05740448a8e82bb1cd44924089835e02243fb836b14160af41aa815d148e0b3c0be8a408347177423d417d963e14bc3fb836b14160af41aa87351ae60b544cf808f0b32293c317415d8fee282c41486a1057a156c3e640c58dea3c22031c88700c5022644387f7179a19d433b8a791502018e36e87351e120312025cff7125d00f602580890dc60d24123817d102601043fb81b900c600f43ac86b508ba1adc0ed815d03023f1c55c403d890633841248a5d007a120c670824906b229720bec08919d6057604480630096120c3fb804106cd022602580630dc61fe40448d470fee35a452483ef06e102d64168a488113018c3fb804121c61b8c0208a5d0372018c04487590d6a11143fb827719c20a4452440898fee33841248089007b00e46528c89007a2132044c24906b1018e025832b0fee1fe41a486e3016a018c6a3859b135a022423582950c2603240c080f7011e24f41f7855680c71b8c05a804b03721fec3fb87f9008229741a4804300c611a423586130346057401c862502fa077c10b87590d6e076c8d785c70b86023425a89c6842f1fdc4e08ca483bf1fec02586e3016a010c031846b0692184c0dc87f708d20cac06781db1f0a087a0bec18502f9068e332807282bb05740c2861b02fb164c447901082bb1fdc6b487f9052a24f432d826280c71b8c05a87f7037235a43fc834916021ad43c68613122615ec2c9815d052a24f432d806282bb2ca43128c79164e033a025c6e300961ad43c6815d1226164c2cd817c82bb1b8c02586b50eb206e402087f70492077c52e404b8fee01040dc8d690096057452e81a300720bba0d1c4350921057602583490dc611a423580b50c26010c0ae817d0c36164c19a80cf02b2076c808881520c105f60dc80410fee1fec2218039104105761a4861303721fdc02086e30ef223a40ed80cf066a057401c862507e646bc1e68adb148617a20aec7f7019e0cd4221404b888a06e402083490dc60cbc02582b50d6e070c0ed817d0eae085c49d90690b36068c064857302c6057404680fb013e08245f987371fed085e52e8ce104ee085c5098f31142d085e6b48bdf007a12720beca5d02fa33843fb8d6905de00e46528a23042e27d2177ca57144627d42de8a4882fb05f483442b58fee092452e87590ef21e34309817d03bf338418282b4831f4534331417d8fee166c0648823066a2252025c32f0dc6011422e846100961de4359818e8097011419785a30dc60d241238e2919d61fec3fb87f900821adc0ed8fc7189203e40be8183064a22545f98d25070a1c5c3228d6d1d6901061a486e3001a00b43c5832714ee1ad435b844503b6012c0ef82ef065e18b43fc87fb0daa01040138b770e2d1b56006802d090b09dc524848513ea203c148462d90ea0c8a177c6e30f16) (q (ReplayFast.packedGroup 6 0xf608b834c80231fec4ed801101de0c7c3fc8a71028e01248a2814f007a166c06581fd1532235417a8e291f4900f6039803d146e00b45488a49016a201c2bf891b052229ec22285f4829f1fe45388a37137e1b3c00880ef007a1a0429f83ef126e2a240a78119149215fc4a68693084606b433d85d50aa9053e077802d146e00f4340818f0b42004418f8a9114f61b240a74147802203bc18f802d007a1a0451b8a91037229ec0a3818f0d9216840a7c2011491051e077803d002228dc016875714ca116448d8635149103be51b87f90ff6276c01e879880e728dc0778a490afe00b4548803d016a01cc4df86810a7e00440dc8f8881df01cc4df802d002228dc3fc8a7115221fec4ed80ef0232166c54c915f14f63de422286c3158103be00887f907de28dc4d081b90b1a1e6a039c7f914e207cc03987fb228901ce3fc8a71146e1b3c167403d802228dc3fc8a710ff612544df91450d9e0b3c3fc8a71002212544df87fb007232944ed915b007a01cc0088319000e1fe440b80ef0c1e1aa440c85711316368417840ef800e00f403986db111e004418c87f9092a01243fd80390ac206340a78bc1028e03ec2eb90751cfa262a039c7f9002212543fd8d470ac100f6003802d0ff2004424a87fb0072329454885610232483c52440118ff627d40398039194a00f43ce85a1002200b420d8a9080e700f43ce85a1005a166c8718a490ff229c451b8011137e1b3c242891b088a29ec0c787fb0db6451456282d4802328dc3fc802d0022010c0be80ef088601cc0c7c497151103be3be80ee82fb03bc008803d0af61fe42c9817d0eee295a0bec9a113ea2924058802d1db62a42077c011134200f42bd87f907de1e9a008c03d146e00b42d0859b1492438c008891b14f5004601e85a10b362924532857b0ff20fbc51b80110d5a3df452b80390c810046371914d005a2a440088ac5088a063a008c7f900220a542a8403d805a2a444fa87f9146e29c43ce87b901de26fc0be803d150600443408f0115123b243d740ef805a2a444fa82491ad20aec17f80ef007206fc511843711c62cb405a41bf8f721e7419681bf111a1b6c41141bf81de00e44fa879d1ad20bfc544802d146e125c19687f914e207cc02481bf146d03be6b481f30f721e740168a9113ea20246528db714460cb465282c901de1ccc41147b9805a001c340853f0ff229c453d8675152227d44048249186a35a23d7c88b14463a0c532479d8ff20fbc4d08a370b1a1e743d3cd7d0f37026c3cd4481952227d440484808f3b35f44fa89a10ff229c464289bf0eee1fe451b87999342026c2c683ef0f311e6e003879996221a0228ec47b064d13be27783670a391dfe53d842b0f3519064fa802d15222e1465240538a36014c47d45a396a623521e4ca23005a0f245484587852a24a4340449793862992223c497000d0f2601c900519490cc6124884c805b00b42c34323901a1b045b48cfd0c820fcc5c44041901a30aa016c799088e00346b883230ff6168c4ed87f9005a0cc402089f50f3a29ac15d881f1492151458287f4805b1fe422387fb005a21d43cc91390f160f24006878b0d6e1ad4230845d09b217e614085f886471fec4d0877f13b500b6223802d14ca0034263829514920c8c4d087fb17b2276a191c799088e33ac3fc87fb06461e2c3c091388f3719d471c4799888e1b842c3479192721022223ca37005a29942c4800d052a1fe4223477f805a29940068d71052a24a22eac095013a17523bec7f90eef00f4008477385be2d9a1ddc3bb00c911be23785090e290936194824c83e307c43f5877f0e2d057e463837082af055c0af80fa8443087c12d822081131b743c0808920e11d963b383cc8ebb202452c41ef83de2e2a113c1af044d1a064b88a5687470e8c34046fb883a1bea39bc8091dc5035606a8c7c8e63218c3cc871481ab035476346fb88ca47b236ac06b00ce093a102cc7d1d8e0ec489185030a0e08120e8c37111ae0742359cb1f13911a9e58f90e48ccb1d2c420433f867e240c398414d83b60532331c8e313e9196e176808c878f0f1c37d4645971e20e47d686128c6705c427c44ed904a1d8440284ed109918be09e8883150118b64028f7505e9040647888ed231606a4029810107e517b65318a4723aa17b40068a548a9f26f42a789f28bd30d8c3e445d587b20c9a272c367064d041e35384e480ab041c353805489a31a9c26845bd820e1a9c3b9406f820e1a9c03743a7820e1a9c1d3435b8d4e0d6a165c6a705950a7608386a705390b5e353810705ad163e35381070eed000e08386a7000514d608386a7157d01c60838070825b041c096452f820e1a9c40542998d4e0a620d5c6a70355144e353918489f3041c35388bc89731a9c2ea43f18d4e041c1f840e1820e1a9c07044118d4e041c208449d8d4e041c5f64491820e38ea23dc1070d4e399223cc6a72045007e08386a7003d00c6353803088db041c6d94449820e246221ac6a712dd1066083851286bb041c1ae43f9820e26121f9c107113d0f8608388a287b3041c44d43cd820e1a9c54f4371820e1a9c45f43678d4e041c45d4359820e1a9c45a405f820e1a9c02f43498d4e229219fc6a7116d014e3538052865f1a9c459432b8d4e22c2193c6a7115d00be353802e845b041c353822c864b1a9c57543058d4e) (ReplayFast.packedGroup 6 0x372c2d84497800e3a42089c1130d690a0e22f83c705f1021e0038087151905763628ca6810f1cd443780870ef62bbc0ae8730810f1dec43d849710c500360068c7d02d2187c5ac82831c92021c20e84d8892f125c43d84a512561b2c22e428d800e27cc1468a46894b1dec304449790f6138a24ac007146a3424537424b800e092a242c0071525120e38b80630e29120623486fa88bb001c546445b904e16d222cc7890c25111e3c8840c87930f241e2402d876e00b4432844305e20a2439c444390c218fc39c44378d02003452e442b8cfa39fa03dc00d0d01012e0ba8632807301ec025803910d5108e1ce8b2c8837203461a42fd89f20bf41f291b506c213921e9cd0f0e361c5c1e9850501d507f63af8c44822f191c2b184eb0b7903b606588d50af211a466181fd05f23374076865b022e36821f7c45f0c250f8616083e087933bd439c43c590e63bd45ae8a1c877307844aa898b17b50ea6443836b07620ea475543ad86d621cc1d88e530753218c4d3816315ad0e9e43983879f1e45b442f436586ca05520efc87d03be281439c41df90fa3bdc0ef4335876e21cc311816703810cce299859102810cc601f83f311550cb618b845a863f1eec3de88910e962d3458f85e30316102c337828b02d2142c30943059122349c35940ad839a02b40548304863b224418e8b1f0bc214c43a5866f07fa1f6a18ec89106320c745a687cb11410c7629888911f9a1acc3e88e50863322447e8884105d62d32031c23f0472018c30984af1ec21bca17fc4df10b906764448b1f103a101c0c5819c85df2224420866f03162ad2170c3ad11f90b5643f83b8859f30048518832852b21fc3df8ff507721e54309427f8a5a27da12bc2470dcd09261578a14821321c439d8093021221943cb861e84273aac57883c6837f0f043c389a70146058c0df41cb8526072a100c23f0c25072e02f83a88383280c5d141bf958e3c7c17c41b996461e0459886b90a0e0f1a0d6c46315c105f62c8817c831f16540c6825682fb118c36e8bff123a03442ba414f943e239c2d44147894a17342d7413d865234fa09ac2af23b5049e1cb8736823320144798d7906cd044e109811281df016c1c340c18e2e3ef43ed40b5997618ac39c83c480f7422c39c404b8f2a1e5c09a861280733a8c1e3402d90ca3efc50140078fee001a008c09b024d001e01680110096001c3fd80b500720bbc0e084c70372245201cc0b5144600b40038249152201ec06080390372198a060c007002200b42f58ddd21c501ee0038011098e453201cc011018202d40168a9114ca288c00387fb13b61a8412481191492201c03d8a0d007203bc34041198182268405a802d1522288c00382490232198a077c473100e15f429d827502a2238c27a8002818302d453287fb13b60f242c340b5805a012c00387fb13b600443fc8a7122c22684263809b149202d453290e3018226fc8a2830b1c6e27d418c82d3057a28bc50640c18022001c02584c7005a02d48718a65149245844d081b91c5627d205ac4830381001e008804b0de21fe4538800705de16744d087fb1ad2026c05a8ec90e322c3a05ac007009600444458d690ff61674378882305de2684299802d22be09245488a2301820c744fa843711b6455c1ab8a0d17ce029c1078573066a17ac309896d10ae446c7bc40079afa02d45248007005a299422c82950d0214fc008804b04922a44551916114462e644fa8f5116c20c7c75740b5800e00b4340853f0ff229c453d867522be09243fa8d69000e0a54340853f005a2a8c15d863513e9012e008802d009602d453284c7000e0cca05ac0110096165c544802d04921fe45388a91088e1a0405a81f309061fec51189db01de0b6c0dc831d22be29ec10089a101360c24093c6c10cea1324668879f11e63b440e840ef8022012c05a84830dee00b42238249152227d421b8809090229ec2318d5b19fe2c8205ac02d0096004422386810a7e09243fc8a7115221fec4ed80b513ea202415d80ef185629ea077c4c7002102d60258011098e0b6c008802d0ff6276c3fc8a7115121f3c4df804b088e1a0431d847304922a448af8a7b0856317c039c67509920724426884f0c0e0e9c1b38ce7052e23dc4bd404b809600e40168a911492201c03987fb22c901ce3be8006809700b45488a49100e2a2400882490d0202d402580730dee120c475841714f6179c22289a280e7012c0168a910d02292454487f914e226fc3e78073134216040778a7b08561dfc4fa8319135218b2077c011005a01cc4d08a49229a160454880b5100e158c22286e119fe29240168a91016a201c1984073802200b43fd804b152202d43408a49100e0924196807301de049c370827f0a7621443ac813d19fe0e2c6af874908c2116c0f5412795121fe43e7802d1522201c5388a7b08563cba077c073009600b454487f9152202d453880ef19a229ea077c02d1522292440380110dc2351c47582590d7501ce025832d005a1fec3408a911492201c12481c300e6223c8b28a6511d640c44fa8b6105c23b6a039c1c30022012c196802d137e2a4405a8a49100e09240938a7b0856072c4fa8c6305e1012e0168a91016a2924511802d0d022a44403801104921fe44718a4d0a7621444fa8a0d0eb210ac09e838b13be1b843fd8cff1f5a11740258b9d1286))) (q (ReplayFast.packedGroup 6 0xcac0d48dc88033166c343845d097e00bc20981c500320f2a252c6250c42184a00cc4a514ba209433b80190e0a1c8e2c3860918051c163ac86770e3e1c142bb836d0b5206bc4828dbd0b1900662528a5d104a006438287230fca215a391ca5d104a19dc42b81a58aee1c8c0d289b71b3e16a43bbc9050b191c8e34385610d5a026c2aa8bd1015e425c2d44705959208bc36ac53f0d13172c315c5b30bff25142b0422f872216841c5822f0b5212a42b089870b1a1b7432286250b7b034c37140198b0e182400c45b39b2e367c2c64577959216846d6892d0ac226dc2d441a5834a06bc2bb85a88aaf02742ab868d1b9112962528a5c89cb11243fa44a5929e3d621b6c887096d07162cd802f14ba13d41b6868708ba166c33b802f14ba12fc2098623000e13d441287ff14ce12943fa89010e522094393853d0b0e071422483270b6613942d445b3835e37220e2c5b30b521b140e245b3904a139642b822f862a0abc443838b045e103402c901705e6034c0c844a594ba188c19d8776892f2094583445198da1682209c2bd07971ffc533406d904a01b21b6c6371eb1048e0b1812286b73c1427a43259c5e1b0c2c38f2f03861bea13ec17502e213920d6ca670c6616c475f85a8822f0cf41a1835b022d040e412876f0ee21c142d981050206139208bc105079900be343845d097e21bc564871f005e12143568589006a077c05a862b0b1a045c430886314561ce45ac827d035a1f5c37a8496822f21bc31587890e72297a017c07b0d0e14fc2cd882b08ba12fc4378677022e1e040178587006a02d433182790fe9045e43781170bd6218208bc07b0a7e21bc564871f022e218c43083250e461732192c07b0b9621bc1928738822f2b2403d85cb10de1c7c08b8587006a077c1b6886314560f2c192c41320f9045e03d853f10de1c7c2ad886114561b5430984fd0faa1afc3ff8a670e4613d448d858d0dea045c2d4402f959201ec2e5857d0d0e166c41584bf0cee156c2f689010eb21e243c0878709ea16f4309814b064a344c25285ff0b521144362802f0d490c9634384bf159201ec2e5857d0b361174192868918250c963c084f500f62b242be855b0bda16f468984510a8a15942ff87890f0e184c3ac85cb0cee24043ff86a514ce070c1928f5921261dee44e8560822f01ec2ad85ed1a2611442ff882b0cee2b242e584a50a8a1ca44808ee521063d6408b8759134e1a940a5802e822f01ec2a2855b0bda2b244808e8f022e1682391cac900f6172c4378b2320de1b540b486130e6e1c8660b858c8d03117c2bc44bf8b36165c390902683d721c4391400d8f1621c484d800d1d8d005e2fc81eb0e2e1c7400b87410a0612fa31cc367059500d64378213006a1ce2141c2830ae914060b18612884f079c21344cb8f62132c3d943d18482184a1a2c5d90c2614ac3378189169a21042e182f3068a0f4202ac59f008a12646f5852d0a4e140481a80ea809b013402a42d78e020b5a241cf41090506e643781b8828f20ac0a343a983be0ea2084c3c1021116b62d686388bcb16b42f240138b5a004a00ac5ad0029130e2d684c2897f16b425f41238b5a048a2e2c5c50d0116fe2df86808b87170c3404711a35e1a0208ec11d0d0116de2db86808bbf177c34045bb8b761a02087c10f0d0116e62dc8680822b0454340411b82361a02258c4b10d0117762ee86808c4b189434046158c2a1a02308c6110d01183e30786808bb3176434045d78bae1a0225dc4bb0d0118863108680897b12f434044b5896a1a02249c01708d2124a266c7a509910156266805483572c4c0d54151900e054216bc87b0e21008601082d6806f1b9401b47778eda216208cc827023107061db81c08a3f224428f443d80b210f2353c31714c1051e29f81468bab016c353401d803a1752011c90700451d7e41388f2874321fc1d04637901a18da3abc88913f10186377806084071b941014535804214d23aac3b31f710ea613983a8865b262c196410984e604223a4c6e50fa51cde3c189788e670a2454b4631911218c2398c4d50ea91c6643e8a08848316447f340638482018a0a9c87102a51c064378a388b8f021c52e43eb82b60faa110c0450dca08822e0c5c10d010f0e2e38680844307841e182211d4233a237fc6e7048e077437dc0cb06360bd237cc597159213d4744858c8def20c488b46f38b2e297427a8b6b204d001e0038dce829f001c0a746f1800e469a2a7c0070a9d100600384008bdb001c2f64205800e08122bbc0070aed09e600382788dc7001c4534107800e041a370c007223d1b6e0038bc28d97001c41b4193800e064a360c00712151ab60039194815f001c05740d9800e036234dc0070f99198e0038ea68cb7001c8174641800e350a31fc0070d3518d600391688c67001c87e462d800e379a311c0072279182600391368683001c1a04607800e429a2fac0072229179e00390d88b9b001c88345bd800e44022dac0071ead0836003820c8b63001c6e245ab800e2f3219cc007067116a600389bc8b43001c510459d800e225a2cdc00715010cde00383368b2f001c5434593800e200a2c6c0071469161e0038a468b03001c2d54561800e267a27ac00714f113ae00386f889c7001c38044d9800e1bfa264c0071529131e003913d232e45a2257cdf307662cac00244a58a8a) (q (ReplayFast.packedGroup 6 0x1f7c2bd8591013620e42c684d900863cf45fa90190a7e08641938f5c829f0a9c00c88910e3e053c295850d0c8219bc22e924907d60ff458f8b6d063a463c28284e68a1b0064196ca6d08b9053e0f180190e32053c533837708b9053e52e8587054e078c00c814f0f260da419685610cd60e32196c53111220cb40c68b9f09ea19bc2c686c90bad053e0f1898b054e006438f82bd08ba0d544488b1f0a6217843378669031a053c2b08d730b510a9e00c81e30b361c7c218845d0db61c0452e88250ffe299c15385870c1214f4286836b19461e4a286c8911082333432a86511fa20ab428584bf9316102a153c891048e0ecc15384bf1fb2210225fc7ff14ce0ecc153850d0ac2026c448835506d62c7c3c98531097e484463445b99236161a272c1e11d9d12fe15382890fb50e3638f834308b90c9e28285be83c710c40f14273823618542e141218242184a0f1c32704e6078c00c871f08ba12fc2ec8342864f166c139807b14ba209431a8f5900321c7c2d091f914ce1bc415d843108ba409c36d84bf0bb21c9c394888510820d545f082bb12020c9c1c684e484e70b440f1845d0b3600643fe86db04e61ffc31a8a5d1eb2299c15d84968ae71b042a941e383c61172180c3010ac1107620e8d7a85af183c2df85c3027232845a88579083a360c23584c083c7078c00c82d1112209e43c9876d1eb2166c38f84310db60b5c2ac8b0700f6176452e884106aa0cf4672870701fe215c2f585c28ab318d40ef85e685af0e2c1ce8a3314b9078e0f182d1886212fa0f1c45d0f2616848fc8a6706ae1bc47ac82790eda166c0f1807b0c6a40a4393872905a20b5c1c6c1a918990b461688a6685af299c6c7801c83c709e43b6859b0a7e078c27a86631989078e0f1853f04f21db400c82d70c6a1fd43c985a123f2299c1ab8f59071a09e43b6859b0e120cf20f1d1f914ce1ff42d487930b420d5c7ac81e3204d155e7308792888721cc62d83b708861ccc850454b928a299a29acac9187e168226bc5cd092732ac2c341a78786170c26b81a6864b124c1928bb8898f078447a4465894a170a21ac6350cb632021b2c1c3024d057e2ef815e86b731b43c942c991aa15cc2ed83648033006481441bf90de084c0df8eac837b2004533406d8bda37fa017cd410b190066564871f0d0e117425f80190f2601b43f9802f110e1ffc1b5834314ce172415d8f59017a0c5c3bd40bd87560d2c81890db080e34140de402f80da1f9c2cd802f14ba1a1c25f845d0e521c9c56480bd06b60b24782827d09e90d6e1e5845c81bb2094640877101b9057e2ee805c81bb29645a183cc817f15ec46a8484817b29742cd865b017a0f2c2d0839b07320e2c3f387f3104a2b2448082bf0582037424290170b5202fc0d78901020e0f3421484350b66375c27a40dd87360e6406e836716f60c9a06ec825017f1dbc2fd884c817b1fcc56485610d5a1ffc533809b057e0b0444e85d30a6a1552036c68708ba00643c9859b005e297441284bf0cee2b2438f80bd09ea188c003849700da150c29e858706b60e2c23285a10cb60e5c1cc839b098e158435683cb02ee0c2404d80dd1e86057c05f44c78196405c17c85a903863cd2232c8870ffe0dac1a18e55069a177c2ee8027023616e402e9111233e0ab4309811d080e102c232819101ca15e21adc59b005e297405e835a893b17ec42b406d805e297405e862300da166a117cfa11eb102f6343845d0b3600bc25f80bd045e06941178ac90b9614fc52e88250cee296c2a9858d093a18d43fa449d9b3e158404d83ca845f14fc52e88250cee18243fa40bd8b3600bc52e88250cee1c8c343845d00321e4c01784bf0e3e1ffc05e838b045e122c23d865b06d60d0c72a81c5069a177c2ee80270bf2046c02e9111233e20e484c447b81da032c8cb84a4845f1c7c3ff8a670ac208bc2d0847b0cb508be3ff8a67110e0dac117858d038a261c2d440bd8d0e12fc22e80190f2600bc2cd80bd14cd11ee22884a50215114677d83bd03d2104e19c82f0869318d407680cb094a0ef4263427d8b42299c4128901109e2d0c1a487590ee209f419381ad24890d7e3f285b30c690d264128a5908f6213a117cdbd0e6e20e4170812182360d3205ec1a50e521c9c480871f017a158404d822f0b42221c1b583430bbe177402e82ad024108be04d830917c230f476883270d1a11242aa40bd834a2974412867715922404245858d017a17242e98327068608bc4db897f0b510d0e4439246864b12943c28fac845f18d431987f50a963b4422440bd8d0e02bc2c680db0ab6209456489011b8642b424e8559035202746d183490b52232c4db8f59038a16845f3875d01790716443836b06da412c42087831355069656486ad0b12122c2c641218b921a1c2ac8e41015e0bec245873c82172b242b08a530dc50066343859b005e297441284bf08ba1ca439386771592240438f8413003217b42f885fd0bf61ffc5338121038a08bc1e6822b02161fd40d286348217150c1928349119e042c1a1432586be0cf2117c4350656155c6e481a908d907161ce822f1eb1048653385ed159229742fd85fd0bd6188c0038451110e166c33b8a5d0c46001c22884f5104a1fd46c78543038a09a40e485a9055e26ec35f86f502422da42c68f59088a0c94382c5810ae1071648083cd020e) (ReplayFast.packedGroup 6 0x9203fc11d0b85019e7ea8586804b03cc27a8025002a078c00c871f08ba1c04442884114ba019c03580f10c22142c30b813f00fd03c6295806b00d21c0452e88850cde19a483280e701e204ec2cf834500ff161c364858c80cf11743ff80f30e3e006400a845d110a0094420806703c61c043d1807f027f14cc3ed87d504ba1bd4158407f81e6078c00c845d0e02019c3d1861314ba001c38f8025110a166c813884109ea00542d0858d0d86056c03f813f0a620e043ea83bf042a082c178413f84ba0d5481a805d043a08c40bf81430ac2081c1048e2480ff1c7c00c801501e6117401288851082409c27a858d0d86078c38080670f462974003859b06aa19f42d087db0a6240d410e856104ae053a033c0f303c6006422e870114ba001c38f8025110a210481384f5002a166c072815b0ffe0a940ee871f01ca1634442813f00ce1c0452e882510820d542d08a6703d208c481a837501d214c478c807f05e217ac18d891b1bfa15b42c342318cfa08742b086fb029d08765338c410f2507a644283550fbe1f5c298828b206a1e4c15e8bcf0b0e405c12d415b910a409c2d085a909b203bc81a837f0f2624b453340e5910a14cc83e815b13fe1f6c14480e482b72214299907d054a09ec072c533110a1ffc17c82f1067203944f8413f8d8a1b0c2d4858d054a27fa079c0f308b904e6309883903e903ce012871f00322214420801503c603cc29f853d0b0e183c2e186e7248219bc298903505ad03ce012871f0032221442081e30d420054079837304c20df412e87930ffa299c81380f50b5216d44ff86df0436087418d804281eb24b42d040f38e3e009400c8885002a210401481e306aa1684079853100ba40d41bf8139027e050c3c98a67057a03d40ad85a90b6207a20adca6702b633a41618ebe82b70af415340f594ce0af42d085330b1a03d40ad82f504620a9e18d825b81561582118c2fb14ce16a40f4cc332051056e53386a10b6a0784174853902631ff42b08987204d03d617c82f303d2078419c8613009203d432b816a81e71c7c0128019110a078c07987db0fbe20e435789690cde05a47ad40f38e3e006400a8885004a210401481e301e60a94309813102d2059c5ee41318cde05640ad8bdc81e71c7c00c8015110a0094420802903c61c042cd85a90e5e0ac436986dd0f86019c83e81e9204e1634393872900fe03cc84a81f481e718ec48085870afe16b43ff8a67035a305c3f88131097101fe337866920ca03c417b402980d614ac3c187db0faa097436f82b0804b00540f180190e3e172403f852b08ba22142ec8ccd0bc2178c29f80f30f0600a439b87db204e02bc2c682ab04ba096c2d4802503db2b4c2c3402580d6091c690846b0986421409d85790ac20094176898705b2299a0bccca314cd03ce00c81e300fe11742cd81ed046229742ec80150b4217242f08623000e03cc3008587110a05e429f90290b1a1ffc09d8a670ac21b0404d8bf481e720941078793206a215c1c580f2841f20943e041ed8b3608c452e80070c46006422e8ccd110a209403f80150b421c7c2f58cb704a6097442b838b07220d2c3c9402980d601a43c186d3206e18a42d287d908ce0ac412d80290d3d05e6034820f01960cca081c6e70d8101fe00c81030ca2194c2f585c9002a16842cd871f00fe183c30c82470c3620ac52e845d199a0a843ed87591072188c153407f83c600640f6859b0032078c00a85a1020617ac18c882b061a161c29e86510ca6172438f8a5d0c1216b40a5816908ba33343fe86db1cfe01fc3c98391057a0b1c1628a670622215c1a087590ee21dbc3ea81070dba05e42c6430d8032040c32886530b920c3418cc5d908b90c362cd84f50b9a161c2f580150b421c7c415823114ba16b4003806714761f6c3ea86c90b1a1bd415882a780fe1f043c9423183c600640f6c70108b9040e21881ed0b0e172400a85a103c600642cd890108ba409c38085d9199a1c9c3948a5d0c1220ac300807f0f260e44081885680ff166c41581e301d201fc70241ed802a078c00c871f0862117438081bd199a22140f686a9147619742c887d50fb60aac26c41ed8dce176429f8885204e1724199858d0d82305a0dec5d90a7e17240be80af0dce1b042a841bb8eb2053e5548586802b0064448871f029e0054420845c802b053c15380191122078c2cd871f0b9211742ec8ccd0bc614fc15681bb037a06140c6865f0cc2158418c8839064e101c17d8315061a16a4533809b0ae61ba481381af05a60af43c980331caa004c00a823103da476431e4327830a20e438086230eb229741c58afd1056215c30085710b0d06f600c845d199a0ab42ec853f03c617240a782a71122102c5f8840f1316299c18b852b0ac219c404d8a72837722443ef8d3b0cc212fa0a7c019065a078c0a782a70032224438f832706ee06f40be8645076a061406981b70cde2cac66e8bb90a6206ec5d841bd86ee053c15380191122078c38f8719076606f43738315055e287c0218a1b13750ece1d983e913750e367658612837b0c9c0a781e309520e340de4377864e1a1c0a783550032078c37586e90b5201246148561071a1e4c4d99024837b1e4c2b085a906aa26cc0de432783c6053c153801911221c7c22e902706ee2c7c1828a670a6206140c683eb07f60ff43348561063a))))) (q (q (q (ReplayFast.packedGroup 6 0x184c79d816701ed06ee2cd87fd0375073e378854f020203ec1ae836b06f22c7c53687fd20520364057800f004a1b6c347400f854e12d47fc85c50b7e058c0074121831e29742cb802708ba16341f68121039e1bc407d8f590b1a0fb42ee85df00ba0a9c128879304663222128c2391e660b842dd894a84673d642c683ed0a9e1bc42ee8b1f0bbe017407d82a9046e0a9c2c485190c7604043ac87150e2e15ac25e85b704661e4c30987fd129e3f1c06c80af0bda324c2bc41218c76009c0c7863514ba117407d81011eb2153c37882fb04a200f415381210a6e21043fe8b1f096a17142df84e702c6449a128c18f14ba165c2c681cf8b3618bc7e49028824300f43c9839d105220d4153812105461e3c37b91b1237e101425a818700b90486309818102422d1c2e1412182c6043c0b085bf1b260c3201ec36b007a39143c682e10241009e0c7863514ba11742c6859714ce240407d810101b63d642a781f30de213d4013888915920a643c9836b04a240a47168edf0b36161c68781cf0b9612942df85c309761e8424141cf87ae073a128ca671202040406d8f590a9e07cc37883d70b920a740e7c7610d8e14641288e8905aa16240e78dc319fa027414784cf084a0cc423e42d58ec23c4a14ec7610d8e1c0c0128be8839f16243b086c71b86154c3f78c3b0bfa073a14cc4f514a23d62147c299050e0cfa013c4f5031e297422e8f590de2009c1b5879314a2165a013c18f14ba165c27a87611eb2009c10dcc890f25009e2cb858d0de2153c08080fb08ba0d7456488410b92063c52e84f50ec20bec3fe902909d638b42c4859b053a0b844ae87eb004e086c14786f8853b165c2c68ac90a32347420441bb9eb2299c15d8d0d204d063e03d845d0b2e063c56485cb0b1a162429f8c172051063e07d86f10b1a04042a787fd06ba0a5481380d914da13d433a818f03760b520e7ccfd0d4a1a8c0e7829c81231654722809086d318542df403d9c8a3d0438a84bb097a12d4170861306d200f21bec7690ec90a9e3c682a686ef1b7c69d421d861a1c52101c20300d208721aec88923b621041548ccc868b1c541c4830d896a0172048c24701210c0611880c485db0bfc10542cd909a284432340fb8de2153c08080fb03a61172162c2cd0d29074e1578b4d110e0b12080cf590602299a07dc10101f616340e985891591074e0e9843101f6153c37882650b250b9e30b896085bb02bc3474265831a165416e81488203117407d858d0b2e1bc42a78f590862040452e863503a60b9c56485190326036c38f81f3061a09945f48d030ece0d9c45480af24950b9e0c685950292117416ec74305d902e605c80b7020d074e378810114ba3d6431a858708ba0c342cb8265167e336c0e94265861a0e8a0e9c6f1020229742a78f590862409c53380fb0c6a161c22e830d03260aec480871f05f60f3413281d30fea151c2a483f303521a420e9c0db03e60dc446b83cd0b0e24041eb86db0832074c55a8741016e04941ae82dd033a0e2c17342dd959217b413b864c84cb10c407d81930b1a299c2cb8901204e1c7c28a80af0d1e1b6c55a8125185e06c4195410182021172102c6db1cfd040637888730202179c03d843101f63d6453382bb204e1c7c686859b040a125427a410180f610c47ac8a670576409c378845d0792198c68683a70b3503ee5338431204e1c7c7ac854f0de20bec23982dd00f603ec56482650b361d3c36d83450ab60f2433184c9010b165c27a875b1056240429f85cb0d1e3144217842908aa092c67e869111da0b7c080808507e50d1616e807b04ca166c41584310db60cce7ac8a67065b0aec2c385e719550c9e2a285cb0afa362c2a980a70c4d099617d86f108620b7403d8f5914ce0aec813845d10e62ad44c18205030e102427a83b1074e1e4c2c3882f0fc103ee022818d10fe167c132814909d204f47c580fa85bb153c02284310de20bec16e859f0292117409ec18d11122ad44c1813d10762ed4151824701f505260c681490e9d0b7631a8a5d0b2e299c21890271eb2153c378845d061a0b7431786db186a1c7c188c473120214f42a185410b0e068c19184f485bb1bc42a78f590862297431a845d0b2e0bec55a898305ba177c18842dd861a2b242f88b6f09ea068c16e85868623061c022809f0622166416c80fd21a20c662b785c286231e4c5648b850b0d0c364128829104e166c3c98ab513060bde0c385df013d0b765b082dd1b39052644482650ea6137c105409f822a248c0a4809f097a1712176cccd1112082c21e84df00b90ba606482d98b322ae216bc0450dde3d1a168c4df01410996154826523b50b1e5b784f4858b0dec09e42b190fa0abc7848d3b08b10a9e25d8714851304542e14261897618442df425d896a16fa0b5c891163e0dec1b58b4d14da14c4882907d12920c1207dc0fb121219b20abc0c9030238a40ab862502d504ce2cc8ab90192011409982710c260aa4606845f00ba136c24f40fd8b3203f468585c5070a319424c42318e4a1bd4157828904e21e0c101421d8dea0abc0358529133a09c210ac1811071082e4448ccd0ce5082644382af1dde1d2c5a68b1f027907a608a85c483c730d47ac4025804a0b420eec601041d05fe81a834c82b7173c2a8414f8bb216fa0a1d1e7071903ce1e3904481e316442c640258862) (q (ReplayFast.packedGroup 6 0x1f14032408592d63e543e2871480b7021401380fb0202153c37882fb011e027c02d81c508b9016e378854f020203ec013808f00b612dc10a8f5914ba1e4c1ce82fb0de2153c08080fb004e023c04f8ac90dbe166c4128635010a0abc25b87df1f2a09bc3ac883912d613740b4816112ce170204fc6df055e239c7f0851f10720b0c30d8e76811f29747ac80070436166c27a867d14ba001c01386f10c6a02142c6854f055e3d6453382bb02020bec22e888706d640a420784071f260b8424b84450c4215c40738578810b153c378802701f60404030c231018a016e443845c804f009c22e403783020ba2013c1010a9e009c0228f5901f61bc417d808d00b62c7c2188037108221cc52e8061010a023c2c384850ea2028c0a686e1013e01746c9823912ba0b82051c08d159200f407b408f810a18d42cb81a309ea023c2cc80450146061c1268ab901fa342c18c40a38b32068c022805d02460aa4099823701c61c6c07c84bd02a9021656480450bd617c42f685bf0b8616640ab84bb1a160b24309824d1a1e3c82030c6f101f6016c58f8037108221cc31a8a5d0862409c2a78101004e3d64012862f01460c442cb403780b61bc42a7810101f6009c17d8061006e2972030c08d00f617940c381451a62341c2bd8599014e161c2f385ed18c100de21886f100b6153c08080fb004e0234022859705f618fc03085df00ba0aa401b81a30b3204cc2ea81b5010a17ac16440858a9e016c2ef805d0de20bec0808027008a0aa42188037034604cc2cb859902ae03ec378863f108604dc370808512ba184a01bc6f10a9e016c2ef805d055218fc4218431163e040407d8027011a01142cb82fb0bda04dc11b80370dc204cc090c95d04a102162ef805d00d6094201bc0450dca084415386590c2600dc48840619592209c2f885e516de061c0a284f51a62341c0d1857b014e31642c3405b8ffa0404013854f010a068c2c386f101f602342f686e500c221cc31a8a5d00b62b24022859705f63c9c2018137064e048209bcc0f0b35048602d803d096a0482051ca671eb2166c36d88251869021604286f100c221cc31a8a5d0a9e040407d8027011a2b24022859709ea028c2f585f10bda16642df8c6509aa12d425084990b361afc90940a389ea0214378806110e618d452e81010a9e009c02285971eb203ec17d80a30dde023c0b28137086613542478c0f029a166c7868ab90dc20dbc7e3416589ea21cc6ff859b096a37b20a6c6f110e6153c17d83f7080604cc72a86e0826f0164022812307ee100c0998e55129e1e4a099c7eb1b35038e0718575088a1bca091c599008a121c16c40a38862028c378806110e6297427a805b00b2153c08080fb004e023402282fb1e4e0fd41ff84030266161c242853d192a01b437084450b360d3467c90b70239028e27a86f100c221cc31a8a5d0b2e023e4138b6e810b1bc403088730c6a29742a7810101f6009c0468ac90b2e177426e84e1104e17c41638ac90be204042a780450dca068c24d81230b0d0186378854f020203ec013808d159201147ac82fb00c2172427080850dca068c10881f70b0e12143098c070302023c6838165014610241e2836b14ba03de5c28792810b01842ee853f00b21bc47ac8a670cc613d404280f70f2620bc09b87fd074e409c7728586826f1e4c378854f020203ec013808d15923d6451f8a5c81ef1bc42a7810101f6009c0468ac90b2e407c23f8a5c810b13d433185dd0a7e3d6453382bb0856166a030c6f101f621041b5805b00b2153c0808027008a165c17d80850842018426a902701ee13d426681371c421c6c7fc87eb1e76087c10c848f07fa34c209bc675004a1a3a07bd0270de2153c08080fb011a011453382fb0dca068c2c384850a7a048401286db058a1552042c0850de203ec2a78101004e023402280f70dca068c24d85870bce17b4091c48504b103de07d808509ce1bc4420836b0f26153c0808027011a01142cb8f5914ce0aec33184f501ee166c3b6867d0d36166416b8499099a484a07bc4a3159212d4417853f0b9616bc2f885ed074e2972042c05b0de2153c08080fb004e0234632852101ee048c0c08613237e198c37880fb0a9e0404013808d08e6299c0428f588247009c29086f10a9e040407d808d18ca016c2398a671eb20bec07b8663024602162cd84f50cfa165c3ad802510820dac3c98ac90ffa40a42668c8914ba01ec490808510ca218c2ad908f049d048e420836b00b601640228e210e363fe43f58f3b026e087a07bc6f10a9e040407d8027011a3194420836b008a0bec37280f70243388438d8db9043d03de080854f004e068c2c3853d0de203ec04685e71eb2299c15d859b01ee01ec3fe820481ef166c080854f004e068c2c38ac90b2e322c52e408d91120d7453689f70a5a2c7a013c59701f604042a786f108ba063c31a802702422b241ae8b1f06d6073c04681bb0ffa1cc421f408d8c6a2974378854f020203ec1ae836b0f2620a40e780f70b2a161c300818d111229b458f8f59073a0bec0dd87fd015e02343378a0f05fd02362ca857b0a7e0634444835d14da2c7c1b5837b0cae048c2738503096616b40b48167081a0534368808c829b3cec8d5814c81ef040407d86f1031a22242a7835d14da2c7c1b5837906f60bec336820b09a6148c0dd91bf1ff2) (ReplayFast.packedGroup 6 0x184c08e834b051640aa03ac04d204e02bc52e85a1012207743c987ff14ce029408880750af61b0437f8c371eb104463c9816114cd02962ec80a480eb299c29f80750dfe031e6c08560814b183c2e1809f81fe2322048c1bb009a409c05785a103ee1ffc04e80750af61b0404f82e70121027e55a81890e86333417382d1106219ca04ec09f013a050c7228f410906091c1a680ed206a0dd4052815509e5027e1de80e90f1a11ac167895480eb299c29f8a5d104e18d47ac809f05761fd415d86790cf614fc2aa81db1d0a0072026d0270b2e29742c685a10376161c026838b0cb60e443c980c7038a027429d87590e2a376c03a8112813b2ad45668cf9069a0d2c08681110e1e08fc30984670d6a01d61068ce909c501362c68587204e165c52e80c70b0e297459c81bb14ba165c0c980af204e18242c381e70ffe17d42c68a5d0b0e079c533857f0a7a240431d8555009a027434785510e5a1cac25c404d94ce16342c3857f0a7a38342aa8561013a01340f0831b165e01d4178404d8cf219ec533857f12023d640138c670b4e0f64609804d09a1079e59c81c58bb207140f386150c2215ac0e7861306ea045434c420391720d9c1c980ba83ef183c0e241f1999a183c0de85c3096a045402e41438f1e1e340a18613089a0ce40698bdc83cf1e3c3c681e703c907b627c82cb0f6104b6165812c83cf1854309405380a61eca0e2c5d903ca15ac0e241e58f1e1e340f1c6130236170a0eec8290f25076e29f842f1bc1075e3058a4d0f25073e55a821c838b17640a784b5097a40d402e807f022a248a0dbc6d90b4a06dc14584c683771ff40dd41bd8c1e053a0ddd0270b3616347808596836b0afc1f0418f89ea19d415e882f09ad01f64378b230f02063c36f8b5f0e721edc152807c831f21bc5988b230d3a26d20c3c2270b5105ae2f381e282d339243c581db09c61ad20b3c115069905964db856082c324b42d441579d063d620aac4b30e29053625a85c500b3016408d8972828b0c6c11040c79dbe13d203ac0c700e9008e41787928027017481a823500260d2c3078667098216fa009c23509ee008c009413b8b36269427a4137891a16a209aca5d0c12303a099c2811a3d048e2c6819317d104067ac88430c6a3eac3c940fd81862214033863701c717ac91e40c38e06009406184f50ffa409c07186df0dba16a41c1858c81c71ff407e80c309ea176429f85c901c61944299858d015e06f40f640e38ffa03f40718793018613d4666874d0bb222143ef87d5055a1d642d081010542091c0de41019086161c30481dc81fb1ff40718279108618d42ec853f104a1c0c36d87f481c7030c2ec853f104a210c38187fd0ffe1b6c53380e30c6a078a07dc6bf0dbe329c2d440e3999a1d3444287fd0bc240d427a80e3010a16a42da82ab0dbe0ddc3ef80e90ca206f4244834c81f304ec074844c81c71b7429987370fbe094c07540c3999a1d3444280e30a66256c2d487fd204e1c0c01287ff0185011e27a804701c5039e684902881c71ff4033c58d204e1b0c38180250cfa0b72023c4f50e060094299804700ce2d3486582ea81872eec53340678c6216a44f087fd14ce2eec813404789ea038c31880470a6622143b5880510861c0c01285d9199a29b47e882ad0e9a28ec3ef87fd0d7e409c033865f01861e8c1428c5504cd030e8138703004a14240f2849880cf14cc412840b071641f430980c30b22019a071c8250cfa038c2c680f9042d038e442867d104a039c58f81350b52063407c884101c61d143e5852b204e110411740f9831a17643ab853f062e0c847ac841b14cd038e33780e30ce5039e0c6874b0bc237344f083430b2a299c3c9913b0b0d038e2f585950b71035e25d85be81730eac0f382f105f20c5c06b4085804a166c2c68383204d01862a5856080b304540328c5d0239009e378854f020203ec01382af00b6161c04f807b14ba038c564805904ee080c37a872504e213d40eb81f11e6e166a02cc54f0de2009c07d810100c21bc4013808500b21d6402d80e30bda027c03d8a5d0bce310c2cd40a383020abc3ef8f9504de13740b481610b8101662c680b900b6038c2f6809f00f629742f38587004e03ec7ac854f0de2016407384f5000e113c051856881cf0db422e4059804e03ec2a786f101f2038c04f807b0de2009c2c6805b0bda29742f3858701f604047ac854f089e016435f86eb204e1dcc2b440b980b6038c2f6809f00f6297401380fb0202153c37880e704ee02e2073c20304621c9427a87eb1bfe1c5c2cd40b9804e153c07e80e70dd602e2073c0e3013e01ec3f4805b0bda29742f38b8c8173009c37880fb0a9e038c15787d912d6039c2c687ef00b617b404f807b14ba179c2c38f590e2a166c34286830aca112c05c85bf0b8a09a427e850081fb009c07d854f0de2409c36d86750b5603e627a88f90e29039e2e480fb01c6027c03d86f10fd2016c2f68ac914ba179c2a78027055e0b32071c6f1004e0bec2a781010492063404f807b11ce05ac22e40a385be1aaa04fc05b0de2009c22e80010b36027c4158332813f117400084310db5023e157808710fa0eec15886eb0db6124a02dc6f1004e077c378802700b60216000845c80cb12f438a4059855e1f64157896b010a016429280650f2632243ac8bf280cb0abc1708bf312e6))) (q (ReplayFast.packedGroup 6 0x3afc0f08efb10721aec17c8975091225a44c48e05199a1b2a039c6df03c23adc32240298ffe22142ec804f10723afc008884106e640d401491710a6203bc8fb8139056a1ac487f86070962139a008c04f0bb22d3441e81150d3200442e14013801618d452e865b00261ff47ac87ff14ce0aec813806709ea19d403981dd160e3d643ff8a670576025434d4073a04e19d43ff8a67057602944138b0680cf1ffc53387350b421de404887170f26077411283570679004e3fe859b1eb229742d0800b002613d400380730f26019c07e858680cf1e4c41280c31eb22214376810100ce15842f58533019901ce27a8a5d104a002c061865b0c6a2214039858700ce038c42b40739eb229748138fa10b52209432d863500ce215c30080728027409c36d8a5d0b36209432d85a10c6a002c350801304f2020c2c38b0700f1020e13c8793104a3d6408287ff14ce009c1ab8be7024e362449688c9067a066c041822b1cea2332082c53d04f21e4c41289010c0204040a3876f0ee2045c114870b045a116c2e781050a39004e36d8a5d0b3620947ac865b0b4218d400587ff14ce009c15d811d0b0e2c1c009411d8ffe299c15d90270db6166c412802501f62e040e186b70eb220e442b8601009d01e644287ff0bb2183c0de85c30182107403c857081830e043324095910a176430781bd0b8648f46c1809500f315e42ca8c788027002c44285d90c1e013c2e188c5022a047400985310cd219bc2ca8078814b1cd444285d9029a0a6a048c7790e6a22147228389199a210481a853110b61b7c060407380161bd429988850bb2013c4b6805f0c22184c1528b6d0fba40d45b9405f8cd219bc92185c280b722142bd8341030631c4339883f1a51013e2ec827280171ff4005404da02e0ef412b400b809e002c02683cb0b420c242d885610dfe16a2026c00b009e1ffc02d400b8b2e29742d0804d0016013c05280910c4613d43b0835b204e024427a86750b2e017c239833b00a2209c29f87ff14ce1fd4413876105b618ec03982db19a20afc413875f1af21e7c0e840a58b2e29742d0804d009e196c7ac80a50f26049452884f4824b29740ee8635109e1e4c7ac86350eb20e9485a40a59eb2196c31a859714ba0134005804f00a2209c4278a5d0b421d643b084f50ffe42d41b28a66812b183c2b84091812202543c78246812b0244301854c8123118c0fa80a480bf164435f84c908c6245a028c1f10e860242027ca5d0c12013c2d0879300a231b202ac6e5025d01462c3804f0c12165c3b084f50eb2013402881d5079501462cb87690ece16840eb836711a21e4c1c887610eb2409c31d80551eb201443d483e302561bb40bd405589ea01341c7805480a3165c3b487670b42075c1b3879306fa293402881f300ab1ffc2fa40519eb21e4c1c8890100a2157c0e64051918214f409482cb00e20144217868f0aaa1a5c33d8419012a06ca027c6090b0e017c3ff804e80a7168418486330b6206ec2b0404f94ce409c2cb85a10016013429d81c5099213d402783090b6215842d4804d001614ec17d8633038a13242ec8b6919a211140e18055070a053c0f48611156a47b2027c53b038a13d433a90c1120214ec0e284f5036a11cc31d8b6919a219fc289804f07320a4c745812b06c2014a027ced70a7604b4327838b1a460d9c47b86750bb211cc31d918b03ce013c092851b156a01743d9852d096a139c14b842103a20664349412d86ce1fb42ae812c80a7132c02941e7879a0d9c19582cb085e24d20daced7109a1e7c59f836706e22da433f855d036a04b65f0812c80bf161c2cb8609001601343ac87610ece1da427a805f0389075631985b1071e16a20ddc1450b51017e300882709ea409c2cb85a108e61d7c59c88e300be0d9c1c5865b11b222a43ff838f14ce10042d48297035e0c1c0ea86cd0056070c06d8412804310a472f40118c22184a005c04d002200842d0859b14ba165c81387930016299c49685a91e3a058631f90970c45002e0268011004229742d087930722409c2cb859b001629742d085970b3618fc3118137061e055449f88dc82ab118c08f80a5848e356a008ca5d004a013401087ff014a13240aa85970b42409c533801105f60c24319856117aa095a008c59b09ea13b441285a103e60f9c311855b0c763204607879f0cb60e6c1cb85eb08221b9c0088560814b02940aac597028716842cd8137204d007600e82d2814b118c2c88d5b153a1b9430d8247123a15d408f91d901a20a14738835280431ffc02680250c12008465484c90b42166c52e8597204e161c533848d0b3614f42cb862f104a30d427a84ed1dae1e7c1258df903a1008630485a10b3629742cb90270db6161c5338825091a16a4052853d0b421fd415d8f59028a158404d83091c1a1a2c01040a58b0e14f441285970b4230d47ac8145068212ac3478429104a1a84239800b0f3e2cfc1c5837117ba23bc05384570acd027611c83d280eb1b04063404d8ffa165c52e858d0b4224040dd8193204e013403a838b0cb60e6c1c883990f26348c0f887ff104e027431184f50ec23304052857b0b461b02052c53f104e2dbc60b86050b9e18e203ac04d204e02bc2cb8a5d0b4206ec03a862309ea1d840528c6d0f260adc04840a58ec240ca048c5d9037a07c430785c301ae12f41b982390236) (q (ReplayFast.packedGroup 6 0x1142001c6a114ba2094813800b1592168400885870ffe299c02f88e302a23674148884d0dae09d422287590ede0e2c1ac81ad0d7200fc46585a901b602ec00180810fe100c68138011001629742f585ed00ce18fc42487ff005200c45334067801617b42f590270b36297456485a100221ffc533805f00521e4c1c8857680bf299c52e85a10cb63d6401382bb1d0a35bc13e403f9b3a0a44053844505e61ae419c402f805211ec22884a4805303b4371845101a620e43098dbd08d61c12008c7fd0052188c0178a5d00ce11c401f80290c4600bc2d08a5d06b600a4008800b0b3a004c035903500be177c0f4870d108101ae3a084b5009a18848f640678052188c017800b159216840088a5d0bd617c46368793009a017c2ef828880bf40d40088ab500bd01362ee825c807f00a427a9027005e165c0058ac90b42240452e84850b0e17b429e8c950ffe114c5338dfb23163b5c3ba81e680531ff4014402f8ffa00ba014c7ff14ce004401790270b42002c2ce8a5d0052193c5e9838b0cb61e4c01f884d104e01343c7878d0c26046c1a68353206a1c4c2ee85c4807f2b243f286090d12004c3c7878d094a184c23d85bc80531ffc008802f204e002c56485a10b3a29742f585f1005200fc414804d0f2607942ef85dd156a40d402fc09d00b900a60058ac914ba17c42f685eb0b42004432d839100521e4a01fcac90be217b42f5884f0c7e00fc014c029002500fe53387931b5a15844db8110805f409c2cb800b14ba1d643b087ff005e299c27a8ac90b42009c02985b1061216342d485b50ac2162435e89b7088a18242c385ed052100be0058a5d0b3a00443ac804d14ce1684017803e809b209c41487930ad6073c2ef8375022a210491781e8807f00442cb800b14ba1d8427a87690ece1d6456485a111c63d6401f838b07220e6c4238793009a172c027853f0c55016e52d858c809f2b242e584850b0e14f444e8c25000501362b581cf06ea059a01fc5a1001629744718f59159221443f286090d12002c0088013006315dc3c9402f94ce165c3b084f50ed21d9c3ac8ac9120217b42f888450bfa212c009837d06ce1e4c2fa88a906ae36b404b803f07ba0f7c2b085e900e21ea43d58643034610bc23e858c805303b43c7878d1aa21b8a009c56b039e177c1ba81150b861a6425240118ffa002c52e85a10022004c2cb859b159218bc8138fc90b1a240421a87ff14ce12340a1819501c21582009c59b00da13d2008c7fd00162b242cb8a5d0b36322c2c3862f086a409c7e4858d0b42425c09b400b8016004c2d08a5d00221ff43ff902714ce00a40178793057a0d5c018892d0b521bfc12d40318ffe299c3c982bd03ba13d433a869a805f002c52e80110052188c3fe8735002622148b98031108240d4298804d0b0e00bc2bf805b01ca1632026c885108240d429880e3048e1b9c04a866f20ca0fac4b481591e320bcc10387de8063002c008873501f900be2c3873522e6029401484f50ffe299c2d0888510820d5481a8531005e04fc3ac8973029600c42cf873e8063158405585870c02209c48082c1057e215c1cc8031139d00a63ff8a670b4202443c98391057a019a008ca5d0b42004c00588850b36030c014857b009a188c0038011009e1e4c03c85eb0c0219a42c385330205013e52e804d000e13d431180290026002c814805f01c61634360804f1f25017e005801314ba013400880290af6166c06188850b0e0d042bf858d0a6619a4339805b031216b45a6806b0a1604fc4204011800e166c06185a100be00443c9404d80522974005859b0186004c0268793010605f436087ff136e299c2d480f52051020e2bd88850b0e0d042bf858d0a661b743398183031220e45a687d4809b009444287fd0ffe40a436d8a6700e6161c2bf858d0a661b74408834700b6184a014ca5d0b36002c06180250b42004c44280290f26013431184f5000e017c03c85eb0c02161c91e80e70b1901e6107859a80bf166c3ff8a67057a0d5c02f860f0dce096a02fc2bd09ea19f4412869a809b00a43c9800b0b36004c026853f0796017c814817d0b1a03d421685a9136e031a02fc53f0c1229d4814404d8f262974005859b018622143ff80c100161ff481387ff14ce004c04180f50b5100a652e800b0b36030c01280130ffa40a436d80290c4613d40038011009a038c7dd858c809f11144a9404d8ffe299c814859b104a030c01288850b0e1804717858d009a210481a8edb10ae029c1c582f305f2070c4b28bbb0d7e16a41038b6c809b161c300859b104a20f476d8857014e0e2c17c834b034204ca008c4f520521ff4442805f00220334027858d108214c404a8e2f0b0e183c02690650cdd00a600587ff14ce1ff436d902914ba166c0618025002622140398079005216a4420903501de1afc65340738d4205f42c680f90ac2261c25385a90b6a1afc03981d901d100a641e874d0ffa00a43ff8a670db640a4012858700f216a44e78445194e1afc5ff86b5199e1e0c07540fd999a20fc04e40e592e604fa071c5910d52221429982410c260ef4071867301ca2d3441e8cee81c7333441f91ca819b176444280110535025626c80ee80bf17644428011108240d4298804f00be184407286128107176436f81e11d7e1aec41c841d06d101e675f8079077e20e203cc8850dbe) (ReplayFast.packedGroup 6 0x2c27a86750ffe299c01a81bf00461e4a00cc82b09ea14fc33a8f590cc630d2006d0270016000c03d80051592172c29f85a10ffe299c2cb800d00320bec2d883090b52158401081950e41008656485cb09ea14fc2c385cd0bda160c324803f0b190066001807b0ffe299c2d09027000a2b2400585970992003416d85cb108611d423b8019004205d42f4836317c20f9415e81ca80432b242cb807b0b9611dc2d0847509ea076c48084f923162514197832b0ac222b4037852f0df200ac0ca85a9035e07fa00ccac900f6172c23b84751202161c2e685ed031e2f646fd8c591efa1e4c2b080a70a2e0f0417982f909f20c6c0e185850b51003627a85cb12023d6401382bb050e2f8423a84772316079a005c003000a2b242d087ff14ce002c01385b1061216a42b081b9028a016a005c00300f6001456485cb0ffe299c005886f010e2c8c2f586470a1e00340dc85a901120212006c003010e41bc1c586db0f0221bc515800500322c8c81385a10ffe299c7ac82bb001a017c3c9807d06ae00a2006cf590576093c2f3850705c603ec03b400b80f62b242e590270b42165c00580390b0e17b46fd8e4b17b200342c68561028a1002006cac90b2e172c23b85a108ea24042c385ed1c962f647be86490b1a158428b804b028a16a40d781ff035607e401583671d1622ac1b0832a8017165c03d8ac90b9616847ac82bb17c2002c35f80d9080200340d18561021617ac29a400d8a7e2b242e58f590b0e179c2f68e371efa158c2b0850f088a0114611849a80173d64564859700f6172c23b84750d4214fc813884300160034381878b0042145c3958d770f6a09b42c7402192020bf40bb8561182e163485a81a3030d003629f8901004a166c6b78a5b03fa13e417e858d06ce05dc0d58561034616a2005cf5905762b242cb807b0b9611dc23a86a1204e240442185870bce17b471b8f7d18b20a4428b80b7088a002c3818e49001a070c0f682031dc5002e2e585970b0e392c23b9027004a166c31680210015003668d858e800b000c3ff8a67204e003408487010e7600143c9876d09921b6c15e869b00061cec01280050e02054c84788710c322d5407984ff094e03c40a04023857a1a6a006c00300f614fc81387ff14ce3d6415d8067001a019427a8663004630aa033c00300f6166c41586db0ffe299c7ac82bb0a7e019c33187f480cf1b6c01287ff000601ec813887114ce07ac04c869d00ce186485890a905861534035c58d0326129a033c59b10561b6c1968f5880cb21c488980930c3e2c2c4eb405f90de02d202dc07b00b6409a02ccfaf0b19013e780858c807f05b419340318f2620bc15c40119a52093a005c1fd08ea0dc2002c15303d61e541e3400380160044001800500621ffc2d08ac914ba299c2f8853f0b9622742b0803f090a1624065858d1c86065431184f50b5216c481486c5035e209c0e4885102320e2c45482f9005607ea01fd02914ce2b2429f85cb113a158401f862306be182201fca5d15921e9452d85cb104e17c43af82750c8e076c2774031800a002c2d08ac902ae2972002c7fd000600442d08a5d204e0014018879307221ffc533804f007e16c42d4885300b100fe018879306ae29741c8803f00b3188c5c9404f80162b2452e85a10022000c00280310f260e443ff8a671b5a158441490270bd617b406588d50af2166402c85b10b52214c027405980621e4c1ab8a5d072220a401f804f9b06027c1e1403f80621e4c15e8853005330cc2d4400594ba18d432d800500522e4c3c940298022000c39a803f0006004439a8059005205fc88b8b44800b3d643ff8a670576009c31a902714ba002c5648901000600442f585ed0bf617f402f800509ea19d401487931052013a014c73500b240d4111802e800b18d400880030e6a002c3bc80291c861c5c38a879312d6001436f8efb18ee1f64155824280bf17ac026404f8fea11e41a740318e6a0164018803f8bba0532018c947206a0d341a883bf0472184c02e84bb0bbe07a2017c04d0b86177c02e40298006004439a87790e2a12d403280591c8a3d041a29035069a2d142ef807e80071ff40058ac90006172c29f8a5d0b36409c09d80290c121ffc533889d06be1582014c00b1592409c01482db0b9614fc52e85a10d421ffc533889d0ac216cc56485f1104a296442682750ede013a014ca5d0be218d432d86d6800729742cd800b000613d40038029086a1ab486580be80532974001800709ea188c813859b00162b242d0802f0a82150c03680290ffe299c01891bd1bfe17ec2fe809b06123b44083402f94ba000c00384f50c46409c2cd800b00322b242d0806d0ffe299c014802f0063158486580cb11aa15e42cc84451f261632017c90101362eec2aa842d01c100a621a8a5c800700440058003034a1212001c6db0b36004400580190b42000c3f2853d0b0e1ffc01780310f2600a431084a501d200fa018ca6714ba2b241c880051b5a0592017ca670fca297432d86d70cb614f42c3902714ba2b242d085eb0216122c057802f03521a52017c7e5120211b406e4003a04e00440058a5d0b42000c31f86090ffe299c01789b7069216a44968792805f299c56485a10ac2042c6df84a508a21e4a001c031204e166c008800b14ba2b242d080030ffe017c52686d70f260e2c017403f88f6)))) (q (q (ReplayFast.packedGroup 6 0x4c002404380061cd41578887062a1d5401589730c2614ac663402b830a0ed420640138002000a004c013000a1b7c00182af110e00240d1846316da2c7c01588390fba047c4e9402b974e2204371401f94ce17fc564401b813622742e885d30aaa249c0d8801f003602a406f40098006001415786df0052004c00483c9110e299c52e859b0db63d6415d88250056074c104836d12d620e43fa853f014500ae001800500120abc36f8029159216042b089450dbe3bec25684a508d21b8c63c81a68027000c00282af0dbe18c40098029862a26dc0218bc88027009c7ac80030792297400280090b36030c36f82af110e3bec5c782470c26061433783050a620c7c41e88550d6e1d1c3c981c31ad5002600188870ef21cd425b40058ffe1ff40098009000a00ac001802911120634132859506ba2a9c58f837911fe0bb2015c013001200140148a67004602bc29f8074800b000c0098009204e299c00286ff0eaa1584029809b005616345fa853f0bb2002c0108612805716440284005a04e13d433a801300762974004802b14ce3d6400280348013012c2cd90270b2e002484b804e8013012c009803b14ba166c412862f204e165c02785910346118c6ad81550aea17ac123861718f20b0c00481008097004c2cd90270b2e0184780858d0b22012a030c4f5002600ec52e859b104a1b6c8138a670b2e3d6415d8b6b088a3c042c68b070c1e34ca01dc00314ce01ec3fe80631bea409c2cd8a451eb1004e0018013079213d443983870b3601ec415867d14ce00b40028f5880271ff452e80110c5e166c5648597204e3f242c681610b2e409c52e80110c5e166c5648fc90b1a20940128a670006004c84b803709ea13242b086ad00761e4c15e8c2b0a86150403b83f08077000c18a836b075600cc5ea8f3d1caa33cc6c982448027165c8138a5d002218bc2cd8ac91f92163436d8825004a156c5338901004e3d6400984f5186a150c2a0832280272974564859703461b942b0809b128a3e7435684630dc6029c63c83c3060600ec06f40118ffa00445648a670026018431187e30b52409c0d7806f1b3e1dda037cbd10ac1018653380030bea3a742ff804c802700442d4902714ba165c7ac802f14ba004431a85f51592165c00988270be20fb429f85cb00c216342cc846300de23fc064857480df42d42fc8e270e39004e01e85df002500be8f484f480231ff42cb8a5d000600441dc84f50ec2188c5649027099219d4037804d0f2600bc06584af094a2d5a017ca6700222b2452e80030772188c27a902700de01343c982bd105219d42648597062a24042b086ad00e230ac2a1854100ee0fc4165871f0892065c0d487550d261294210802f04aa0344340898a80ef174c6e4817302de06a42fd839f020d01c65648a5d0022000c1dc862309ea409c03785970ec216342c08de90e3e1d5425285711b061204237406f88fe165a008c6351eb200442cb8a5d09ea2b2423f800d14a21e4a008c02714ce1ff47ac8a5d1592165c8138011034616341f6800d03de1e4a008cf59057629745648561128a004400685810f2620a4211401780060f1477a887300f61e2c5158017227e184a033c61d005b000c439831500590196001831518b60f240f0833480c713c4001405f80060f141e48ef5052a21cc3c580d5075a28ac37286130a0e05a45a0401180221b9423186251219016e00183ab1ca900de065805b006e37cc1f7405d83c220a45c9884d07161d6427286bd014e11146c58c87144d016e2cc8a98809b000c1d580331a46395411f8063023604543098ab500ba1c54285804c807b2ad401e800280af000c1b582f6801b000c1b5800c80232a7469a826b18f2033c25e83c2801b016c0068d0f00ae129469489a7002215ac0e7405781ae078a017c4bd0902107a008c00306d6015c08a81e9005e12ec008400d80b6000c4188ab511c200340f484bb0c25016e00185df0bba2ad402e82390241004e001803d1062003447f8012808b000c1948045011a04f40a440538af60d0436080518d520f42025c05100060c54444804b0cd217840ce8f87131501460018755048d012e00183150a4e14b44c5819c807f000c01c878d0a4e15ac1054039800622241708d231caa333401c4019800622241b583ab01163954420831504c6006201cc00d040100d600188890bb206f430780210b8612d425e860d18f208f2015c82700a20772014c6e50df9008e00185d9037a183c01084b51ab6028458f82ee80431764130401991422ad2005c00b00050036001836b075e21041a6810d1569002e30a804d0b861acc0878ab480071ff400140058a7e30d2001c0030ffe01ec0028ac90a7e002c35684850b1216340068087006a017c2cd86db1962122c3318e7e801b2b242c4858d090a1ab42bd90270b42299c2cb800d099200640ca80cb0b5216c40d7829703f2070c141401989ea299c7ac80270cc60aec5f0918b05760a1c03d85cb120200641fc81e70bde1d8c3258b690f660f6c22282e5014e15d200cc2bb0b9617cc0b8839517ca192c17287ad01660fc2006c5970b1216342c590270b4200e402981a308c63d642d48401035e0a5c0fc81ff17ca070c0e3802b1c9222a401283670a223242005d02700061ffc533807b00160034043859b00320014001807b001a021c2cd882b204e) (q (ReplayFast.packedGroup 6 0x16a40038f590006297400680010022165c2c385ed0bea39b42b0801500ae00f401740158a7a0aec2e583ed1b8600a4689400d94ba409c53380071eb20aec00285a9004a166c36d88251f4213d400a800d194e06bc367858d0916249c2b040158b3616a48138e590b2d00366018586800f1ffc3fe8003001a221c00285a90002299c81380150db6001c52e83b7166200c2003c00d159200ac00380030002005400285a90daa00c2003c02b001a000c000859b104a2b242c3802d0f2600cc07f8006805b00ac00680030002166c41282bd092500ae00680030002005400285a9005a1e4c0158031006e16344c3856101962f0418b84a900770bd44c5862120c500de40886dd08c60a7c1928bff0c4a1c440d34031977613d2016c003110e0dac1d5803300a2045408d8317169a06441a1840b055a057a015c003001a161c29e800114ea166a006c7fd000a16a42009027001a1ffc53381af003e009436d8690803f000c62d8873076e218c285807b10862b247b383870d4e10e47b18560801b1ffc81380050b52165c533800d0b0e006e0088012801b299c81380050b52165c00680139cb2166a006c0050bea013452e8827000600cc07f8ac9000f172c5bc40058006001400385e70c12173414a8064800f1ff43ff801b000e000c006802d002629741d48cb1204e34342cd401b800e00c4006801f0e02010c654802b0ffe001400d8a4a806300143ff8587000e0034018802d0b8e1514002800314ba17b42cd8a671eb220ac15d8485051a074c0474031801a000c00382af000a0c540188a4b001a00140038003055e0c54018801f005a004c65487ff0037001c00d876d0a8a281c3fa40318006221c10983b711be0702016c00d086d00ae0018887055e0c540158631000a17643aa86130a561844320401fa0fe000a00dc003062a0dac1d58b9a801b000c00380010db6003400280070006000400f859a801b001c0019027062a003411d84f4801b000c18a80050b0e001c000859b104a0abc44386a10ed638bc023858d0bda1bd45b68b1f18c62e6a003c7fd0006006c003806714b9001e00384f5000a00342cd806d000a161c813800709ea00342cd88250a7a000c00d83150cea222404587930ffe05e2006c0050b0e165c00384f50ec200b42f68417001a3acc3c9402d800a161c2cb800709ea1d84001801b062a409c26488890116077479781c3178a0e2c4c588570c02008200dd027000e13d433a80050b0e3d6400d859b005a297403d854510561ffc61a8a66805b006c813800709ea19d42cd8005003f1ffc7ac801f14cd006e7ac9027000e13d433a80050b0e000c00d8a5d00f6018c1d685450061006e421800709ea00142c38597003617b420b800d0dc1006e0029027000e00247ac87ff004e00dc3ff8a670576161c2b083410162307c0108039147a1e4a004c4f50b0e165c2c68edf14ba018c56485ed1efd001e00380050012000c18a805504ee00b452e8ed30f2617b4564902700ba165a004c0070012166c36d80050b0e14f400d8a5d00f61ffc533882b02d5006e5648c8b0b2d0026003805f14ba006c2398f59000a17b456490270b0e121429e8d9d0ac602dc8fc8a6705760024014c901104e172c3fa8827082a16ba00dc005000e17b456490270b2e163400d859b026a296c03d401b9eb2001c02f8a5d1592165c2c680050b0e0fb4004c00d01ed001e00180090e9200240c980070052000c2c681e1062a0a5452e80050b0e15fc5e28bc1131617dc21d8020800f00142b087ff14ce001c2c340098012006c01bc59f0089006e0c9801b0053009436d82dd204d006e0c9800300120ca40c68889204e02bc00d85d90042002c30982a3081e10344c19116803700142c380030a7a1ffc5338f5905760a5452e88270fea00142c38003052a2974300858d0afe0ca40c687ff14ce3d6415d80271112006c1b5803908121e341c58312803700142c38a5d0b1a15fc29e8003065206347ac88891202165c3c9839d02b6006c8ed840906ba0a8c88282d11076224c1ea401b80062c7c2d384c509221342004cf590ffe000c14a8a5d14ce0014004801b0b361b6c00fc8250b0e0aec601401b8ac21ffc7ac802700060a5452e80050b0e09ac03480390aad00262c38561000f02bc7064005800a00243118663000e00b2004c01b0012001400183c90c6a0ee40db401b800a000c157855900a6188c36f90970051002600280030b2e0024564801b0c4618d452e83b9212e18bc012812280370014001802d0792198a004c005204e1f8c0018007079218d41dc9097004a01aa003c0030c4637d433140058ffe1ff4004804b000e000c002888703a6013c01b8300800f00140298a5d000a014c004803b00c201bc0388b4d0e9a000c15786f5110e2db458f8473003e057c03b801b0f261ab481380070ac1006e18a8755081e129467985c2800f299c15e859b104a001c27a8ac9120207cc0138f590036150403a407780060454470846480eb0e74171849d015901c600182af0dea221c5b68b1f018a26ec4208a3b05162be200fc03b003d01be00182af0dea221c5b68b1f0e6a03147778973174e22045d44061809600240028003009f32a4813858d002a3eec27a403b809e00ea029c1df000500ee01d8a5c80a3000c1b580bc809f0024002804b008f000c023859a8097) (ReplayFast.packedGroup 4 0x3a009c007004217640058613000622244c58013062e1f1c13d82f08027001c01080390f260af400285a9035e004a00bc007002200340318a5d0a7e209c00b879300720064666883b0472257200cc00306d6409c5338005111200644208f59156a1d0c15d804103160acc27a8337004a167c01f402580721e34001888906d6210455a818b000a1d0c15984e3041a067c27d82ee802f0034003801100c62974533800518bd0056001883b14da2224002818d062e103c204826312ba262a009cc3d0ac10046006902714ce001400885a8801b000c00090270db6166c0128a67000a16a4003800300262974061800d0616158410b8058802700142d4800700060a540ae84f4801b166c01280050b52000c0038889008e030c006879306d60d0c18f8b4d031632e40098ca701f61b3c35a86b70b1a11841708f0e8027000c1b58889169a062c65c831f004a0eac019805b00e60c740b180b91a3d00360d782bd120a30f42c682170ac1001e3ff87fd000e121453380050b52000c813800d10e6014c1c380118026165a006c007090a000c00680010021001e3fe8a67000a001c7ac8003204e005403d88730a7e00a400b8387075a13d42c38cb30f2500a68138a67000e3d6415d80050b52000c2cd8e590b2e0ea41e78792802b409c5338ac9000a))) (q (ReplayFast.packedGroup 3 0x1c0018559076e41ba000c5612052001c53380050b5200245648003000215644a2898700f6163431180370c1100260038a670006156400285a90e02188c304817d009216346148130800f1ff43ff8003000e2224002800d0b52299c008800b05f6009c1858561031a00244c1825e8013000c5e088c3002a22240459027000a2104359837904fe138c004842711fe044c7fc400b802200348138a67000a1004003801700263d64005853d0b0e008c01a400b800e008401c8793057a018c52e81dd000a16a42cb804109ea002c38f8ca70cf219ec15e81af129a364400e400b8bb2002c47f80210c2600e400186b32362) (q (ReplayFast.packedGroup 2 0x2c439829507923bd42f38317076e07040c084468017001c8138a670002165c00285a90c12006c00386350012158430488c3000500260038a67000a16a45e8902680031ffc00487fd0002409a004c0070c46014c2e640018006001c2ac8001062e002456487e5001618242d980cb0b9612a45e0803a8017) (ReplayFast.packedGroup 1 0x11743ff87fd14ce00242b0800b0002001c00280030c46198c2e683a1003e110a005c0070012158400080050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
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
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  intro h42 h60 h62 h64 h106 h122 h181
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u210 := (R u181 Z3805 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u208 := (R u207 Z3875 207)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u137 := (R Z3405 u209 209)
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u151 := (R Z3538 u208 208)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3625 u209 209)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have u184 := (R Z3826 u206 206)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u122 (R u121 Z2981 121) 122),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z978,Z4082,Z978,Z978⟩,Z1629,Z2394⟩,⟨⟨(R u1 Z370 1),Z3301,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1148 71),(R Z4159 u60 60),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1829,(R u57 Z2503 57)⟩,⟨⟨Z587,Z3757,Z587,Z587⟩,Z1378,(R u71 Z1997 71),Z2699⟩,⟨⟨Z771,(R Z4011 u62 62),Z771,Z771⟩,Z1528,(R u42 Z2227 42),Z2837⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3097,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1002,(R Z4099 u60 60),Z1002,Z1002⟩,Z1693,Z2419⟩,⟨⟨(R Z469 u106 106),Z3320,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1193,Z1851,Z2594⟩,⟨⟨(R Z628 u69 69),Z3916,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1413,Z2038,Z2754⟩,⟨⟨(R u65 Z830 65),(R Z4030 u62 62),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1550,Z2268,Z2857⟩⟩,⟨⟨⟨Z163,(R Z3208 u125 125),Z163,Z163⟩,⟨Z1048,Z4126,Z1048,Z1048⟩,(R Z1744 u106 106),Z2439⟩,⟨⟨Z501,Z3386,Z501,Z501⟩,(R u57 Z1226 57),(R Z1901 u69 69),Z2648⟩,⟨⟨(R u70 Z674 70),Z3948,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1453 u157 157),(R u57 (R u42 Z2072 42) 57),Z2787⟩,⟨⟨Z897,Z4047,Z897,Z897⟩,Z1573,(R Z2324 u105 105),Z2891⟩⟩,⟨⟨⟨(R u71 Z308 71),(R (R Z3258 u123 123) u125 125),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1100 70),Z4143,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1778,Z2476⟩,⟨⟨(R Z553 u140 140),Z3550,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1339,(R u70 Z1949 70),Z2681⟩,⟨⟨(R u71 Z726 71),(R Z3974 u60 60),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1492,Z2188,Z2811⟩,⟨⟨Z933,Z4064,Z933,Z933⟩,(R (R Z1611 u64 64) u160 160),Z2369,(R u57 Z2919 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z3012 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z983,Z4086,Z983,Z983⟩,Z1636,Z2399⟩,⟨⟨(R u65 Z399 65),Z3306,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1155 71),(R Z4163 u62 62),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1833,Z2553⟩,⟨⟨(R Z601 u5 5),Z3825,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1387,(R u71 Z2003 71),Z2707⟩,⟨⟨Z778,Z4017,Z778,Z778⟩,Z1533,(R u42 Z2234 42),Z2841⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z3118 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1013,Z4104,Z1013,Z1013⟩,(R u42 Z1701 42),Z2424⟩,⟨⟨Z477,Z3351,Z477,Z477⟩,Z1200,(R Z1875 u5 5),(R Z2618 u179 179)⟩,⟨⟨(R u6 Z644 6),Z3925,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1418,Z2043,Z2760⟩,⟨⟨Z854,Z4034,Z854,Z854⟩,Z1560,(R Z2273 u106 106),Z2866⟩⟩,⟨⟨⟨Z189,Z3230,Z189,Z189⟩,⟨(R Z1055 u69 69),(R Z4130 u62 62),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1749,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z507,Z3425,Z507,Z507⟩,Z1269,(R u6 Z1920 6),Z2657⟩,⟨⟨Z682,Z3954,Z682,Z682⟩,Z1468,(R u57 Z2080 57),Z2792⟩,⟨⟨Z905,Z4051,Z905,Z905⟩,Z1579,Z2329,Z2896⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z3262 u123 123),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1110,Z4147,Z1110,Z1110⟩,Z1786,Z2482⟩,⟨⟨Z561,Z3632,Z561,Z561⟩,Z1353,Z1958,Z2685⟩,⟨⟨(R u71 Z732 71),Z3980,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1510,(R Z2195 u171 171),Z2815⟩,⟨⟨Z942,Z4069,Z942,Z942⟩,Z1615,(R Z2381 u106 106),(R u57 Z2923 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u122 Z3089 122),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z992,Z4090,Z992,Z992⟩,(R u1 Z1650 1),Z2410⟩,⟨⟨Z424,Z3310,Z424,Z424⟩,⟨Z1167,(R Z4167 u62 62),Z1167,Z1167⟩,Z1841,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z612,Z3904,Z612,Z612⟩,Z1404,Z2019,Z2736⟩,⟨⟨Z787,Z4022,Z787,Z787⟩,Z1538,Z2254,Z2846⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u122 Z3195 122),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,Z4108,Z1032,Z1032⟩,Z1716,Z2430⟩,⟨⟨Z484,Z3373,Z484,Z484⟩,Z1210,Z1883,Z2630⟩,⟨⟨(R u6 Z651 6),Z3932,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1422,Z2051,(R Z2778 u62 62)⟩,⟨⟨Z863,Z4039,Z863,Z863⟩,Z1564,(R Z2299 u173 173),(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3234 u64 64) u191 191),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1073 6),Z4134,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1760,Z2463⟩,⟨⟨Z516,Z3469,Z516,Z516⟩,(R (R Z1292 u58 58) u154 154),(R u6 Z1925 6),Z2666⟩,⟨⟨(R u7 Z703 7),Z3962,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1479 u89 89) u125 125),(R (R (R u42 Z2138 42) u58 58) u170 170),Z2801⟩,⟨⟨Z919,Z4056,Z919,Z919⟩,Z1584,(R u42 Z2340 42),Z2904⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3293,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1127 7),(R Z4151 u62 62),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1798,Z2486⟩,⟨⟨Z572,Z3651,Z572,Z572⟩,(R (R Z1370 u89 89) u123 123),(R u7 Z1971 7),Z2690⟩,⟨⟨Z749,Z3988,Z749,Z749⟩,Z1514,(R (R Z2217 u105 105) u123 123),Z2821⟩,⟨⟨Z950,Z4073,Z950,Z950⟩,Z1620,Z2385,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u122 Z3093 122),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z998,Z4095,Z998,Z998⟩,(R u65 Z1670 65),Z2414⟩,⟨⟨(R u42 Z434 42),Z3316,(R u42 Z434 42),(R u42 Z434 42)⟩,Z1184,Z1847,(R u122 Z2581 122)⟩,⟨⟨Z619,Z3911,Z619,Z619⟩,Z1408,Z2028,(R Z2750 u125 125)⟩,⟨⟨(R u1 Z795 1),Z4026,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1543,Z2258,Z2853⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3199,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1039,Z4112,Z1039,Z1039⟩,Z1731,Z2434⟩,⟨⟨Z493,Z3380,Z493,Z493⟩,Z1215,Z1890,(R Z2643 u113 113)⟩,⟨⟨(R u70 Z667 70),(R Z3936 u62 62),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1427,Z2061,Z2783⟩,⟨⟨Z884,Z4043,Z884,Z884⟩,Z1569,Z2306,Z2887⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3245,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1093 70),Z4139,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1773,Z2469⟩,⟨⟨Z526,Z3505,Z526,Z526⟩,(R Z1316 u89 89),(R u70 Z1941 70),Z2677⟩,⟨⟨(R u71 Z717 71),Z3968,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1483,(R (R (R u42 Z2143 42) u58 58) u170 170),Z2806⟩,⟨⟨Z926,(R Z4060 u60 60),Z926,Z926⟩,Z1592,Z2358,Z2908⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3297,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1139 71),(R Z4155 u60 60),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1823 u164 164),(R u57 Z2496 57)⟩,⟨⟨Z577,Z3692,Z577,Z577⟩,(R (R Z1374 u89 89) u123 123),(R u71 Z1988 71),Z2694⟩,⟨⟨Z760,Z4000,Z760,Z760⟩,Z1522,(R (R Z2222 u105 105) u123 123),Z2833⟩,⟨⟨(R Z973 u148 148),Z4077,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1624,Z2389,(R u122 (R u121 Z2974 121) 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u122 (R Z2998 u106 106) 122),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z979,Z4083,Z979,Z979⟩,Z1633,Z2395⟩,⟨⟨(R u1 Z379 1),Z3303,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1150 71),(R Z4160 u62 62),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1830,(R u57 Z2505 57)⟩,⟨⟨Z590,Z3816,Z590,Z590⟩,Z1380,(R u71 Z1999 71),Z2700⟩,⟨⟨Z772,(R Z4012 u62 62),Z772,Z772⟩,Z1529,Z2228,Z2838⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3103 u123 123),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1003,(R Z4100 u62 62),Z1003,Z1003⟩,Z1696,Z2420⟩,⟨⟨(R Z472 u106 106),Z3321,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1194,Z1852,(R Z2615 u179 179)⟩,⟨⟨(R Z630 u69 69),Z3920,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1414,Z2039,Z2756⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4031,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1552,Z2269,Z2858⟩⟩,⟨⟨⟨Z164,Z3211,Z164,Z164⟩,⟨(R Z1051 u69 69),Z4127,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1745 u106 106),Z2442⟩,⟨⟨Z503,Z3388,Z503,Z503⟩,(R u57 Z1229 57),(R Z1903 u69 69),Z2650⟩,⟨⟨(R u70 Z676 70),Z3950,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1454 u157 157),(R u57 (R u42 Z2074 42) 57),Z2788⟩,⟨⟨Z898,Z4048,Z898,Z898⟩,Z1575,(R (R Z2325 u105 105) u125 125),Z2892⟩⟩,⟨⟨⟨(R u71 Z309 71),(R (R Z3259 u123 123) u125 125),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1102 70),(R Z4144 u60 60),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1780,Z2477⟩,⟨⟨Z554,Z3610,Z554,Z554⟩,(R Z1344 u155 155),(R u70 Z1950 70),Z2682⟩,⟨⟨(R u71 Z727 71),(R Z3975 u62 62),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1493,(R Z2191 u171 171),Z2812⟩,⟨⟨Z935,Z4065,Z935,Z935⟩,(R (R Z1612 u64 64) u160 160),Z2371,(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z3013 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z984,(R Z4087 u60 60),Z984,Z984⟩,Z1637,Z2401⟩,⟨⟨(R u65 Z405 65),Z3307,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1156 71),Z4164,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1834,Z2557⟩,⟨⟨(R Z602 u5 5),Z3854,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1389,(R u71 Z2004 71),Z2716⟩,⟨⟨Z781,Z4018,Z781,Z781⟩,Z1534,(R u42 Z2236 42),Z2843⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z3122 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1019,Z4105,Z1019,Z1019⟩,(R u42 Z1704 42),Z2425⟩,⟨⟨Z478,Z3352,Z478,Z478⟩,Z1202,(R Z1876 u5 5),(R Z2620 u179 179)⟩,⟨⟨(R u6 Z647 6),Z3926,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1419,Z2045,Z2765⟩,⟨⟨Z856,Z4035,Z856,Z856⟩,Z1561,(R Z2275 u106 106),Z2869⟩⟩,⟨⟨⟨Z190,Z3231,Z190,Z190⟩,⟨(R Z1056 u69 69),Z4131,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1751,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z510,Z3427,Z510,Z510⟩,Z1271,(R u6 Z1921 6),Z2659⟩,⟨⟨Z686,Z3956,Z686,Z686⟩,(R (R Z1476 u89 89) u125 125),(R u42 Z2124 42),Z2793⟩,⟨⟨Z907,Z4053,Z907,Z907⟩,Z1581,(R u42 Z2330 42),Z2901⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z3263 u123 123) u125 125),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1116 7),Z4148,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1789,Z2483⟩,⟨⟨Z567,Z3642,Z567,Z567⟩,Z1354,(R u7 Z1965 7),Z2686⟩,⟨⟨Z735,Z3984,Z735,Z735⟩,Z1511,Z2201,Z2817⟩,⟨⟨Z945,Z4070,Z945,Z945⟩,Z1616,Z2382,(R u57 Z2924 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u122 Z3090 122),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z994,Z4092,Z994,Z994⟩,(R u1 Z1656 1),Z2411⟩,⟨⟨(R u42 Z425 42),Z3311,(R u42 Z425 42),(R u42 Z425 42)⟩,Z1172,Z1842,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z613,Z3906,Z613,Z613⟩,Z1405,Z2022,Z2742⟩,⟨⟨Z789,Z4023,Z789,Z789⟩,Z1539,Z2255,Z2847⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u122 Z3196 122),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1034,Z4109,Z1034,Z1034⟩,Z1720,Z2431⟩,⟨⟨Z486,Z3375,Z486,Z486⟩,Z1212,Z1884,Z2639⟩,⟨⟨(R u6 Z653 6),(R Z3933 u60 60),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1423,Z2054,Z2780⟩,⟨⟨Z866,Z4040,Z866,Z866⟩,Z1565,(R Z2300 u173 173),(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3235 u64 64) u191 191),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1086 70),Z4135,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1763,Z2464⟩,⟨⟨Z519,Z3472,Z519,Z519⟩,(R (R Z1293 u58 58) u154 154),(R u70 Z1935 70),Z2674⟩,⟨⟨(R u7 Z704 7),Z3964,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1480 u89 89) u125 125),(R (R (R u42 Z2140 42) u58 58) u170 170),Z2802⟩,⟨⟨Z921,Z4057,Z921,Z921⟩,Z1585,(R u42 Z2342 42),Z2905⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3294,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1129 7),Z4152,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1799,Z2487⟩,⟨⟨Z574,Z3661,Z574,Z574⟩,(R (R Z1371 u89 89) u123 123),(R u7 Z1976 7),Z2691⟩,⟨⟨Z752,Z3991,Z752,Z752⟩,Z1516,(R (R Z2219 u105 105) u123 123),Z2823⟩,⟨⟨Z951,(R Z4074 u60 60),Z951,Z951⟩,Z1621,Z2386,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u122 Z3094 122),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z999,Z4096,Z999,Z999⟩,(R u65 Z1673 65),Z2415⟩,⟨⟨(R u42 Z437 42),Z3317,(R u42 Z437 42),(R u42 Z437 42)⟩,Z1186,Z1848,Z2583⟩,⟨⟨Z622,Z3912,Z622,Z622⟩,Z1409,Z2033,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u1 Z806 1),Z4027,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1544,Z2259,Z2854⟩⟩,⟨⟨⟨Z141,(R u122 Z3201 122),Z141,Z141⟩,⟨Z1041,Z4123,Z1041,Z1041⟩,(R Z1741 u106 106),Z2435⟩,⟨⟨Z495,Z3382,Z495,Z495⟩,(R u57 Z1220 57),Z1892,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u70 Z668 70),Z3938,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1428,Z2062,Z2784⟩,⟨⟨Z892,Z4044,Z892,Z892⟩,Z1570,Z2311,Z2888⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3246,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1095 70),Z4140,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1774,Z2470⟩,⟨⟨Z527,Z3519,Z527,Z527⟩,Z1322,(R u70 Z1944 70),Z2678⟩,⟨⟨(R u71 Z720 71),Z3970,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1484,Z2170,Z2807⟩,⟨⟨Z928,(R Z4061 u62 62),Z928,Z928⟩,Z1595,Z2359,Z2909⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3298,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1142 71),(R Z4156 u62 62),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1824 u164 164),(R u57 Z2497 57)⟩,⟨⟨Z578,Z3696,Z578,Z578⟩,Z1375,(R u71 Z1991 71),Z2695⟩,⟨⟨Z761,Z4003,Z761,Z761⟩,Z1523,Z2223,Z2834⟩,⟨⟨(R Z975 u148 148),Z4078,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1625,Z2390,(R u122 (R u121 Z2976 121) 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z3010 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z981,Z4084,Z981,Z981⟩,Z1634,Z2396⟩,⟨⟨(R Z391 u137 137),Z3304,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u71 Z1152 71),Z4161,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1831,(R u57 Z2506 57)⟩,⟨⟨Z596,Z3817,Z596,Z596⟩,Z1381,(R u71 Z2000 71),Z2703⟩,⟨⟨Z775,Z4015,Z775,Z775⟩,Z1530,Z2230,Z2839⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z3116 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1004,Z4101,Z1004,Z1004⟩,(R u42 Z1698 42),Z2421⟩,⟨⟨(R Z473 u106 106),Z3327,(R Z473 u106 106),(R Z473 u106 106)⟩,Z1196,Z1860,(R Z2616 u179 179)⟩,⟨⟨Z633,Z3922,Z633,Z633⟩,Z1416,Z2040,Z2757⟩,⟨⟨Z845,Z4032,Z845,Z845⟩,Z1553,(R Z2270 u106 106),Z2859⟩⟩,⟨⟨⟨Z187,Z3228,Z187,Z187⟩,⟨(R Z1053 u69 69),Z4128,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1746,Z2444⟩,⟨⟨Z504,Z3390,Z504,Z504⟩,(R u57 Z1234 57),Z1905,Z2651⟩,⟨⟨(R u70 Z677 70),Z3951,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1457,(R u57 Z2076 57),Z2790⟩,⟨⟨Z902,Z4049,Z902,Z902⟩,Z1576,(R (R Z2327 u105 105) u125 125),Z2893⟩⟩,⟨⟨⟨(R u71 Z310 71),(R (R Z3260 u123 123) u125 125),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1103 70),(R Z4145 u62 62),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1783,Z2479⟩,⟨⟨Z559,Z3611,Z559,Z559⟩,(R Z1345 u155 155),(R u70 Z1951 70),Z2683⟩,⟨⟨(R u71 Z729 71),(R Z3976 u62 62),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1508,(R Z2193 u171 171),Z2813⟩,⟨⟨Z937,Z4067,Z937,Z937⟩,(R (R Z1613 u64 64) u160 160),(R Z2377 u106 106),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z3014 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z986,(R Z4088 u62 62),Z986,Z986⟩,Z1638,Z2404⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3308,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1158,(R (R Z4165 u60 60) u62 62),Z1158,Z1158⟩,Z1837,Z2560⟩,⟨⟨Z609,Z3866,Z609,Z609⟩,Z1402,Z2005,Z2729⟩,⟨⟨Z784,Z4019,Z784,Z784⟩,Z1535,(R u42 Z2238 42),Z2844⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z3123 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1022,Z4106,Z1022,Z1022⟩,(R u42 Z1707 42),Z2427⟩,⟨⟨Z480,Z3353,Z480,Z480⟩,Z1204,Z1880,Z2626⟩,⟨⟨(R u6 Z648 6),Z3928,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1420,Z2048,Z2766⟩,⟨⟨Z858,Z4036,Z858,Z858⟩,Z1562,Z2276,Z2875⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R Z3232 u64 64) u191 191),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1057,Z4132,Z1057,Z1057⟩,Z1752,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z512,Z3445,Z512,Z512⟩,Z1283,(R u6 Z1923 6),Z2660⟩,⟨⟨(R u7 Z691 7),Z3959,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1477 u89 89) u125 125),(R u42 Z2126 42),Z2794⟩,⟨⟨Z913,Z4054,Z913,Z913⟩,Z1582,(R u42 Z2334 42),Z2902⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3291,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1120 7),Z4149,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1794,Z2484⟩,⟨⟨Z569,Z3644,Z569,Z569⟩,Z1356,(R u7 Z1967 7),Z2688⟩,⟨⟨Z739,Z3986,Z739,Z739⟩,Z1512,Z2203,Z2819⟩,⟨⟨Z947,Z4071,Z947,Z947⟩,Z1618,Z2383,(R u57 Z2925 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u122 Z3091 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z995,Z4093,Z995,Z995⟩,(R u1 Z1659 1),Z2412⟩,⟨⟨(R u42 Z431 42),Z3314,(R u42 Z431 42),(R u42 Z431 42)⟩,Z1178,Z1844,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z616,Z3908,Z616,Z616⟩,Z1406,Z2023,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z790,Z4024,Z790,Z790⟩,Z1540,Z2256,Z2849⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u122 Z3197 122),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1035,(R Z4110 u60 60),Z1035,Z1035⟩,Z1722,Z2432⟩,⟨⟨Z487,Z3376,Z487,Z487⟩,Z1213,Z1886,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u70 Z661 70),(R Z3934 u60 60),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1424,Z2059,Z2781⟩,⟨⟨Z872,Z4041,Z872,Z872⟩,Z1566,(R Z2302 u173 173),(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3236 u64 64) u191 191),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1089 70),(R Z4137 u60 60),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1768,Z2465⟩,⟨⟨Z521,Z3489,Z521,Z521⟩,(R (R Z1294 u58 58) u154 154),(R u70 Z1938 70),Z2675⟩,⟨⟨(R u7 Z706 7),Z3965,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1481,(R (R (R u42 Z2141 42) u58 58) u170 170),Z2804⟩,⟨⟨Z924,Z4058,Z924,Z924⟩,Z1586,(R Z2353 u62 62),Z2906⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3295,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1130 7),Z4153,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1800,(R u57 Z2490 57)⟩,⟨⟨Z575,Z3666,Z575,Z575⟩,(R (R Z1372 u89 89) u123 123),(R u7 Z1977 7),Z2692⟩,⟨⟨Z755,Z3995,Z755,Z755⟩,Z1517,(R (R Z2220 u105 105) u123 123),Z2824⟩,⟨⟨Z965,(R Z4075 u62 62),Z965,Z965⟩,Z1622,Z2387,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3095,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1000,Z4097,Z1000,Z1000⟩,(R u65 Z1679 65),Z2416⟩,⟨⟨(R u42 Z440 42),Z3318,(R u42 Z440 42),(R u42 Z440 42)⟩,Z1190,Z1849,(R u122 Z2585 122)⟩,⟨⟨Z625,Z3914,Z625,Z625⟩,Z1410,Z2034,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u65 Z821 65),Z4028,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1547,Z2266,Z2855⟩⟩,⟨⟨⟨Z161,(R u122 Z3202 122),Z161,Z161⟩,⟨Z1043,Z4124,Z1043,Z1043⟩,Z1742,Z2436⟩,⟨⟨Z496,Z3384,Z496,Z496⟩,(R u57 Z1223 57),Z1895,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z670 70),Z3944,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1450 u157 157),(R u57 (R u42 Z2067 42) 57),Z2785⟩,⟨⟨Z895,(R Z4045 u60 60),Z895,Z895⟩,Z1571,Z2317,Z2889⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3247,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1097 70),Z4141,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1775,Z2472⟩,⟨⟨(R Z550 u140 140),Z3524,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1328,(R u70 Z1946 70),Z2679⟩,⟨⟨(R u71 Z721 71),Z3972,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1486,Z2175,Z2808⟩,⟨⟨Z929,Z4062,Z929,Z929⟩,(R (R Z1609 u64 64) u160 160),Z2363,Z2910⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3299,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1144 71),Z4157,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1825 u164 164),(R u57 Z2499 57)⟩,⟨⟨Z579,Z3749,Z579,Z579⟩,Z1376,(R u71 Z1993 71),Z2696⟩,⟨⟨Z766,(R Z4009 u60 60),Z766,Z766⟩,Z1525,(R u42 Z2224 42),Z2835⟩,⟨⟨(R Z976 u148 148),Z4080,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1627,Z2392,(R u122 (R u121 Z2977 121) 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z3011 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z982,Z4085,Z982,Z982⟩,Z1635,Z2398⟩,⟨⟨(R u65 Z396 65),Z3305,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1153 71),(R Z4162 u60 60),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1832,Z2541⟩,⟨⟨Z599,Z3823,Z599,Z599⟩,Z1386,(R u71 Z2002 71),Z2704⟩,⟨⟨Z777,Z4016,Z777,Z777⟩,Z1532,Z2232,Z2840⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z3117 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1008,Z4103,Z1008,Z1008⟩,Z1699,Z2422⟩,⟨⟨Z474,Z3328,Z474,Z474⟩,Z1198,Z1869,(R Z2617 u179 179)⟩,⟨⟨(R u6 Z635 6),Z3924,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1417,Z2042,Z2759⟩,⟨⟨Z847,Z4033,Z847,Z847⟩,Z1555,(R Z2271 u106 106),Z2862⟩⟩,⟨⟨⟨Z188,Z3229,Z188,Z188⟩,⟨(R Z1054 u69 69),(R Z4129 u60 60),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1748,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z506,Z3422,Z506,Z506⟩,(R u57 Z1235 57),(R u6 Z1918 6),Z2653⟩,⟨⟨(R u70 Z679 70),Z3952,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1462,(R u57 Z2078 57),Z2791⟩,⟨⟨Z903,Z4050,Z903,Z903⟩,Z1578,(R (R Z2328 u105 105) u125 125),Z2894⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3261 u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1105,Z4146,Z1105,Z1105⟩,Z1784,Z2480⟩,⟨⟨Z560,Z3613,Z560,Z560⟩,(R Z1348 u155 155),Z1952,Z2684⟩,⟨⟨(R u71 Z730 71),Z3978,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1509,(R Z2194 u171 171),Z2814⟩,⟨⟨Z939,Z4068,Z939,Z939⟩,Z1614,(R Z2380 u106 106),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z3015 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z988,Z4089,Z988,Z988⟩,Z1639,Z2409⟩,⟨⟨Z421,Z3309,Z421,Z421⟩,⟨Z1163,(R Z4166 u60 60),Z1163,Z1163⟩,Z1839,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z610,Z3868,Z610,Z610⟩,Z1403,Z2011,Z2730⟩,⟨⟨Z786,Z4020,Z786,Z786⟩,Z1537,Z2241,Z2845⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z3124 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1027 u5 5),Z4107,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u42 Z1710 42),Z2429⟩,⟨⟨Z481,Z3372,Z481,Z481⟩,Z1207,Z1881,Z2627⟩,⟨⟨(R u6 Z650 6),Z3930,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1421,Z2049,(R Z2777 u62 62)⟩,⟨⟨Z860,Z4038,Z860,Z860⟩,Z1563,(R Z2297 u173 173),(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3233 u64 64) u191 191),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1069 6),Z4133,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1754,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z513,Z3446,Z513,Z513⟩,(R (R Z1291 u58 58) u154 154),(R u6 Z1924 6),Z2663⟩,⟨⟨(R u7 Z697 7),Z3960,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1478 u125 125),(R u42 Z2135 42),Z2800⟩,⟨⟨Z916,Z4055,Z916,Z916⟩,Z1583,(R u42 Z2336 42),Z2903⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3292,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1124 7),(R Z4150 u60 60),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1795,Z2485⟩,⟨⟨Z570,Z3645,Z570,Z570⟩,Z1365,(R u7 Z1968 7),Z2689⟩,⟨⟨Z746,Z3987,Z746,Z746⟩,Z1513,Z2214,Z2820⟩,⟨⟨Z949,Z4072,Z949,Z949⟩,Z1619,Z2384,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u122 Z3092 122),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z996,Z4094,Z996,Z996⟩,(R Z1661 u161 161),Z2413⟩,⟨⟨Z433,Z3315,Z433,Z433⟩,Z1181,Z1846,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z618,Z3910,Z618,Z618⟩,Z1407,Z2025,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z792,Z4025,Z792,Z792⟩,Z1541,Z2257,Z2850⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3198,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1037,(R Z4111 u62 62),Z1037,Z1037⟩,Z1725,Z2433⟩,⟨⟨Z490,Z3378,Z490,Z490⟩,Z1214,Z1889,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u70 Z664 70),(R Z3935 u62 62),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1425,Z2060,Z2782⟩,⟨⟨Z875,Z4042,Z875,Z875⟩,Z1567,Z2304,Z2886⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3237 u191 191),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1091 70),(R Z4138 u62 62),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1769,Z2466⟩,⟨⟨Z522,Z3501,Z522,Z522⟩,(R (R Z1295 u58 58) u154 154),(R u70 Z1940 70),Z2676⟩,⟨⟨(R u71 Z714 71),Z3966,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1482,(R (R (R u42 Z2142 42) u58 58) u170 170),Z2805⟩,⟨⟨Z925,Z4059,Z925,Z925⟩,Z1587,Z2357,Z2907⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3296,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1132 u151 151),Z4154,(R Z1132 u151 151),(R Z1132 u151 151)⟩,(R Z1820 u164 164),(R u57 Z2493 57)⟩,⟨⟨Z576,Z3689,Z576,Z576⟩,(R Z1373 u123 123),(R u7 Z1978 7),Z2693⟩,⟨⟨Z758,Z3998,Z758,Z758⟩,Z1520,(R Z2221 u123 123),Z2832⟩,⟨⟨Z966,Z4076,Z966,Z966⟩,Z1623,Z2388,(R u122 (R u121 Z2973 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3096,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1001,Z4098,Z1001,Z1001⟩,(R (R Z1687 u105 105) u113 113),Z2418⟩,⟨⟨Z448,Z3319,Z448,Z448⟩,Z1191,Z1850,(R Z2590 u113 113)⟩,⟨⟨(R Z627 u69 69),Z3915,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1411,Z2035,Z2753⟩,⟨⟨(R u65 Z824 65),(R Z4029 u60 60),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1549,Z2267,Z2856⟩⟩,⟨⟨⟨Z162,(R u122 Z3203 122),Z162,Z162⟩,⟨Z1045,Z4125,Z1045,Z1045⟩,(R Z1743 u106 106),Z2437⟩,⟨⟨Z500,Z3385,Z500,Z500⟩,(R u57 Z1225 57),(R Z1900 u69 69),Z2647⟩,⟨⟨(R u70 Z673 70),Z3946,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1451 u157 157),(R u57 (R u42 Z2070 42) 57),Z2786⟩,⟨⟨Z896,(R Z4046 u62 62),Z896,Z896⟩,Z1572,(R (R Z2323 u105 105) u125 125),Z2890⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3257,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1099 70),Z4142,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1777,Z2474⟩,⟨⟨(R Z551 u140 140),Z3546,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1330,(R u70 Z1947 70),Z2680⟩,⟨⟨(R u71 Z723 71),(R Z3973 u60 60),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1487,Z2177,Z2810⟩,⟨⟨Z931,Z4063,Z931,Z931⟩,(R (R Z1610 u64 64) u160 160),Z2365,Z2911⟩⟩,⟨⟨⟨Z368,Z3300,Z368,Z368⟩,⟨(R u71 Z1146 71),Z4158,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1828,(R u57 Z2502 57)⟩,⟨⟨Z580,Z3756,Z580,Z580⟩,Z1377,(R u71 Z1994 71),Z2697⟩,⟨⟨Z769,(R Z4010 u60 60),Z769,Z769⟩,Z1526,(R u42 Z2225 42),Z2836⟩,⟨⟨(R Z977 u148 148),Z4081,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1628,Z2393,(R u122 (R u121 Z2979 121) 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
