import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (node (lf 1597587) (lf 125358553464916) (lf 1597587) (lf 1597587)) (lf 136901614297269) (lf 1843417) (lf 136905641238745)) (node (lf 101715094462613) (lf 12953575583) (lf 8265136760400524181660) (lf 141304358969537)) (node (lf 123705863954585) (lf 13893165251) (lf 128108474425509) (lf 3375425)) (node (lf 97318457409704) (lf 14966972615) (lf 140203773452463) (lf 3539325))) (node (node (node (lf 10134659219) (lf 138553498501216) (lf 10134659219) (lf 10134659219)) (lf 136901614182553) (lf 1794139) (lf 1007707)) (node (lf 14698127515) (lf 35738356260913) (lf 140202833862875) (lf 3482023)) (node (lf 125356406571173) (lf 1044953874766004360) (lf 1612353545167503463) (lf 3359067)) (node (lf 103915996881045) (lf 1728707) (lf 2023635) (lf 1245208))) (node (node (node (lf 99516339626131) (lf 139654889193596) (lf 99516339626131) (lf 99516339626131)) (lf 1548349) (lf 1810525) (lf 141304224653533)) (node (lf 10805813397) (lf 9445602263833815416992) (lf 12986944728738600517712) (lf 3293455)) (node (lf 101716168335497) (lf 7315497035) (lf 66527500738601) (lf 3539301)) (node (lf 105015642841239) (lf 134705007239381) (lf 16443547861) (lf 100067638165556))) (node (node (lf 100615582834835) (lf 106115557138605) (lf 123709890977997) (lf 115457101795695841518534718)) (node (lf 14966595743) (lf 117111747289283) (lf 8302034753247350751392) (lf 3391797)) (node (lf 15906218149) (lf 15906611405) (lf 7315693645) (lf 3252619)) (node (lf 31339772715033) (lf 16577716375) (lf 2089207) (lf 126456051843126)))) (node (node (node (node (lf 11275534473) (lf 138552693194836) (lf 11275534473) (lf 11275534473)) (lf 101717107875993) (lf 1777817) (lf 9445854497302812360920)) (node (lf 101715631349909) (lf 140200686117047) (lf 9298167940976408625308) (lf 141304224555201)) (node (lf 123708011454617) (lf 15637995717) (lf 130307766132933) (lf 3547567)) (node (lf 1482931) (lf 1712209) (lf 139654017433774) (lf 3441023))) (node (node (node (lf 12013723795) (lf 136354743648356) (lf 12013723795) (lf 12013723795)) (lf 9150449853405433495704) (lf 138003676373211) (lf 17114816731)) (node (lf 14698111123) (lf 106115691421881) (lf 15101321375) (lf 3178761)) (node (lf 127005875364007) (lf 1486237360290627659) (lf 135805726941351) (lf 3277149)) (node (lf 9002839869819446395028) (lf 1744981) (lf 2056371) (lf 98967321215016))) (node (node (lf 117108525703317) (lf 68723570810909) (lf 51133398294557) (lf 9445872513900345131228)) (node (lf 14832345237) (lf 15235326147) (lf 12986944727638820388896) (lf 3408153)) (node (lf 128105521160357) (lf 6241755205) (lf 16712016103) (lf 3457383)) (node (lf 9076653869361651925142) (lf 121510330671253) (lf 2023543) (lf 123157382692916))) (node (node (lf 12282175639) (lf 139101174472861) (lf 139103053766869) (lf 141304358887615)) (node (lf 12819095703) (lf 15369609413) (lf 9445746396616225063072) (lf 3522869)) (node (lf 12819243183) (lf 7449747535) (lf 139104127590573) (lf 3449251)) (node (lf 35737953542169) (lf 1108004269683425430) (lf 2023607) (lf 139650191573046)))) (node (node (node (node (lf 1679517) (lf 126458467762266) (lf 1679517) (lf 1679517)) (lf 106115288703129) (lf 123709622493337) (lf 9445854497302006923448)) (node (lf 7969714099905612644488) (lf 12819292319) (lf 53332690034719) (lf 9482770506747171569856)) (node (lf 1008911880453079192) (lf 15638077637) (lf 130307497435301) (lf 3162443)) (node (lf 1466515) (lf 123159329751244) (lf 203417839386706) (lf 98966247473176))) (node (node (node (lf 1220629) (lf 136354877866086) (lf 1220629) (lf 1220629)) (lf 12685041819) (lf 121510733373595) (lf 1711436586065690716)) (node (lf 6241394717) (lf 141300197744801) (lf 17114587355) (lf 3244301)) (node (lf 126456052433063) (lf 120410416439491) (lf 8781695141208057757862) (lf 3408225)) (node (lf 1396180759832100919) (lf 51133264076869) (lf 9224480056518695862450) (lf 119858042454056))) (node (node (lf 954848893111279762) (lf 12953559213) (lf 68725987057749) (lf 9335178535360133824700)) (node (lf 6375612447) (lf 15235375299) (lf 123710025179345) (lf 3195163)) (node (lf 8560118009301034123428) (lf 13758980293) (lf 136904835899561) (lf 3457387)) (node (lf 1515577) (lf 9002984002601856041108) (lf 8523800679) (lf 136351522422836))) (node (node (lf 819742003801809042) (lf 1564735) (lf 123709890928845) (lf 9445881521099733975230)) (node (lf 53330676293663) (lf 1630279) (lf 126459139875010) (lf 3473719)) (node (lf 16040583343) (lf 7449862223) (lf 138554371571884) (lf 3187075)) (node (lf 66524279119897) (lf 66526963769429) (lf 1693419988264353848) (lf 125357211287616)))) (node (node (node (node (lf 1433759) (lf 125359358771296) (lf 1433759) (lf 1433759)) (lf 136901614280857) (lf 16711950553) (lf 1024123)) (node (lf 7969822190145161560200) (lf 140200551833775) (lf 69825364451359) (lf 3219847)) (node (lf 125906229502117) (lf 972891882010476680) (lf 9003056068993060733092) (lf 3391829)) (node (lf 169328549208084) (lf 14698586323) (lf 2007251) (lf 119856968712216))) (node (node (node (lf 1243039678521868309) (lf 2064508) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 1126004373065187482) (lf 9224371956933029675162) (lf 141304224768237)) (node (lf 10805813403) (lf 9445602264933595545776) (lf 17114587343) (lf 3162383)) (node (lf 10920940896786848227336) (lf 119860459299010) (lf 1908841) (lf 3375461)) (node (lf 105015777091751) (lf 12544182333624451366932) (lf 16712114357) (lf 1376296))) (node (node (lf 1237015) (lf 12685058205) (lf 68725718556749) (lf 14093884496544902529118)) (node (lf 6375858207) (lf 178127595208773) (lf 141302345490593) (lf 3522857)) (node (lf 11879686309) (lf 14832771277) (lf 7449976907) (lf 3359091)) (node (lf 66524279136309) (lf 14967054487) (lf 16712130791) (lf 116560447045686))) (node (node (lf 18143619768329) (lf 1432179870104207390) (lf 139103322218653) (lf 141304359002361)) (node (lf 53330676293657) (lf 15503777987) (lf 195720049893444) (lf 3277117)) (node (lf 97318524526761) (lf 16040730831) (lf 8523735119) (lf 3416479)) (node (lf 66524279021593) (lf 15101272277) (lf 136905775456441) (lf 138551351017536))))) (node (node (node (node (node (lf 1589394) (lf 126458065109076) (lf 1589394) (lf 1589394)) (lf 106115288719529) (lf 16711950553) (lf 136905641238713)) (node (lf 88520954929289) (lf 17114341567) (lf 9298167940976811344028) (lf 141304358772929)) (node (lf 123708011454623) (lf 127007486173379) (lf 130307497681061) (lf 3408193)) (node (lf 105564995961004) (lf 16040714439) (lf 139654017630414) (lf 3359103))) (node (node (node (lf 10403094675) (lf 139653010145376) (lf 10403094675) (lf 10403094675)) (lf 7084382990303170461848) (lf 104576584825608357357961290) (lf 17114833147)) (node (lf 10671579283) (lf 11806208975238779568160) (lf 123710025195679) (lf 3514795)) (node (lf 100617059377319) (lf 1663051) (lf 1612353544764842054) (lf 3391835)) (node (lf 6936804533563976614036) (lf 1728659) (lf 2023603) (lf 136349643374616))) (node (node (lf 117108525670547) (lf 35738221977629) (lf 53332555817045) (lf 141304224653501)) (node (lf 12684894365) (lf 13356277955) (lf 12986944728738600517664) (lf 3326223)) (node (lf 97318121808009) (lf 5436448837) (lf 136904835916005) (lf 3359079)) (node (lf 105015642742935) (lf 121510599237781) (lf 16443547829) (lf 105565196386356))) (node (node (lf 10268893331) (lf 106115557138589) (lf 139103322218715) (lf 141304358985951)) (node (lf 10671579287) (lf 125907840311491) (lf 9445746397716005191840) (lf 3424565)) (node (lf 15906349229) (lf 8707854109071898132676) (lf 8389501005) (lf 3375481)) (node (lf 66524279136297) (lf 1108007568621060294) (lf 17114783927) (lf 1490998)))) (node (node (node (node (lf 630813) (lf 139652204838996) (lf 630813) (lf 630813)) (lf 136901614297257) (lf 16711884953) (lf 9445854497302812360888)) (node (lf 119307817394325) (lf 140200686117039) (lf 1826911) (lf 141303956119745)) (node (lf 864779649745649816) (lf 15638077639) (lf 130307766132901) (lf 3195205)) (node (lf 12148170899) (lf 184723389923404) (lf 1007735) (lf 3473791))) (node (node (node (lf 12013756563) (lf 138553766936676) (lf 12013756563) (lf 12013756563)) (lf 9150449853405299277976) (lf 122610379350171) (lf 2089211)) (node (lf 981871590655615122) (lf 141300197744829) (lf 140202833862863) (lf 3227913)) (node (lf 100067236446375) (lf 113813212455107) (lf 131407143297191) (lf 3318163)) (node (lf 9002857884217955877012) (lf 48933972369429) (lf 1859795) (lf 100066832859176))) (node (node (lf 117110136316053) (lf 1423172670715232284) (lf 68725718605901) (lf 9445872513900345131196)) (node (lf 14832607389) (lf 13624729795) (lf 123710025212121) (lf 3424537)) (node (lf 128104447385737) (lf 7315497029) (lf 136904835915945) (lf 3506535)) (node (lf 9076626847213796245654) (lf 9003002018649834406084) (lf 8523817079) (lf 125356405981236))) (node (node (lf 10671546515) (lf 139100905971885) (lf 121510733455517) (lf 141304358756543)) (node (lf 14966579351) (lf 15369674949) (lf 15504023779) (lf 3359031)) (node (lf 16040468655) (lf 6375989323) (lf 138554371768524) (lf 3473785)) (node (lf 66524816023605) (lf 1108007568620961942) (lf 2039929) (lf 116561118134336)))) (node (node (node (node (lf 1679533) (lf 1785946) (lf 1679533) (lf 1679533)) (lf 136902151184565) (lf 16711885013) (lf 9445854496202495295672)) (node (lf 7969822190145161576596) (lf 17114325175) (lf 69825498701903) (lf 1157564759124213952)) (node (lf 99517413531813) (lf 15638143173) (lf 9003074085041039229124) (lf 3178833)) (node (lf 1482805) (lf 1728595) (lf 2023669) (lf 100065759117336))) (node (node (node (lf 46731190542357) (lf 138553901154406) (lf 46731190542357) (lf 46731190542357)) (lf 12819259547) (lf 122610245001371) (lf 1711436586065690684)) (node (lf 4093878293) (lf 106115557171361) (lf 14967070879) (lf 3260685)) (node (lf 1384489) (lf 981897982156300482) (lf 9076843046387410583718) (lf 3440993)) (node (lf 11437512784544570728470) (lf 48933972254741) (lf 16980582645) (lf 123156577386536))) (node (node (lf 954862087250813074) (lf 12953559197) (lf 53332555767837) (lf 9445872510601273245884)) (node (lf 6375596059) (lf 8338874188302428700867) (lf 141302345490649) (lf 3277089)) (node (lf 8560118005452542083208) (lf 14832738507) (lf 15638241449) (lf 3285391)) (node (lf 35737953558581) (lf 9003002017000365523092) (lf 8523800631) (lf 138550545711156))) (node (node (lf 1253401) (lf 69823350956087) (lf 139103322218709) (lf 9445881521099197104318)) (node (lf 35736342732825) (lf 21878128711) (lf 1603340847951945796) (lf 3522871)) (node (lf 1071961176731410598) (lf 14027448523) (lf 1135037413527748780) (lf 3219847)) (node (lf 35737953443865) (lf 53332287332377) (lf 13872496543862660726840) (lf 126456722931776)))) (node (node (node (node (lf 1695903) (lf 126458870415456) (lf 1695903) (lf 1695903)) (lf 106115288604825) (lf 15101272217) (lf 8389615707)) (node (lf 1269787) (lf 140200551833759) (lf 12913153249393756454942) (lf 3350935)) (node (lf 98967590600869) (lf 1044949476048404616) (lf 9003074083391570215076) (lf 3424597)) (node (lf 1387141674337476628) (lf 14295916739) (lf 2007219) (lf 123155503644696))) (node (node (node (lf 86321931657363) (lf 2080894) (lf 86321931657363) (lf 86321931657363)) (lf 137451705696410) (lf 9224371956933029609626) (lf 141304224768221)) (node (lf 10537361557) (lf 9445602264933595545760) (lf 17114587295) (lf 3211535)) (node (lf 97318121824421) (lf 119860593516738) (lf 66527500755045) (lf 3391845)) (node (lf 105015777091735) (lf 12544200348022960848916) (lf 16980549861) (lf 136350717116456))) (node (node (lf 30238650343447) (lf 16980091061) (lf 68725718556701) (lf 14093884496544902529086)) (node (lf 10805829787) (lf 13758931139) (lf 141302345474265) (lf 3178801)) (node (lf 12685025453) (lf 15906513101) (lf 1630370142700273738) (lf 3391859)) (node (lf 35737953558569) (lf 14564253847) (lf 2040055) (lf 119858981978166))) (node (node (lf 84628054252200188107210772) (lf 1432213955031851038) (lf 139103053717709) (lf 141304359002337)) (node (lf 10625612834976808796184) (lf 1695943) (lf 195720318328900) (lf 3277119)) (node (lf 106114751783085) (lf 13893198023) (lf 69826438291535) (lf 3441021)) (node (lf 106115288719541) (lf 1777877) (lf 141303956283625) (lf 139650862661696))))) (node (node (node (node (node (lf 17716936713) (lf 1736788) (lf 17716936713) (lf 17716936713)) (lf 106115288719513) (lf 15101272217) (lf 141303956185273)) (node (lf 101715094462601) (lf 106115691372719) (lf 9298167940976811278492) (lf 141304224751841)) (node (lf 106113677893785) (lf 15503777987) (lf 125909316706469) (lf 3440961)) (node (lf 105564995961000) (lf 16040845519) (lf 139654017630382) (lf 3383707))) (node (node (node (lf 12013707411) (lf 126459138850916) (lf 12013707411) (lf 12013707411)) (lf 9150449853405433594024) (lf 104576584825608357357961242) (lf 16980599003)) (node (lf 120407194820755) (lf 11806208975238511067168) (lf 15101321423) (lf 3547567)) (node (lf 127005338443943) (lf 6107537483) (lf 13208400242012188368966) (lf 3440987)) (node (lf 9002857885867424759972) (lf 14698569923) (lf 2056419) (lf 138548666662936))) (node (node (lf 117110136283283) (lf 68723839311925) (lf 68725987057755) (lf 141304224522429)) (node (lf 14832378013) (lf 13624713411) (lf 12986944728738600452128) (lf 3227925)) (node (lf 128104984289445) (lf 6241787981) (lf 15638257893) (lf 3408231)) (node (lf 7010591510958326464662) (lf 119311307415701) (lf 16443416757) (lf 116560312827956))) (node (node (lf 100615985504407) (lf 139101174472885) (lf 123709890977949) (lf 141304358985919)) (node (lf 12819095707) (lf 125908377182403) (lf 9445746397716005126304) (lf 3473717)) (node (lf 1062952877965025444) (lf 1695823) (lf 68726792429645) (lf 3408249)) (node (lf 66524279136281) (lf 999917878626533526) (lf 2023655) (lf 136351656640566)))) (node (node (node (node (lf 17985798172) (lf 123159932829786) (lf 17985798172) (lf 17985798172)) (lf 136901614297241) (lf 15101272277) (lf 9445854497302812229816)) (node (lf 101715094446217) (lf 140200686117023) (lf 53332690034767) (lf 1157564759124410592)) (node (lf 1008894837821505688) (lf 15638143175) (lf 134705812644037) (lf 3227973)) (node (lf 1499315) (lf 15101206735) (lf 974931) (lf 3539327))) (node (node (node (lf 14161240211) (lf 139653278580836) (lf 14161240211) (lf 14161240211)) (lf 12819341491) (lf 121510733439179) (lf 2056411)) (node (lf 4093878299) (lf 106115691389089) (lf 140202833862815) (lf 3178765)) (node (lf 126455515512999) (lf 120410416455883) (lf 9076870068535266394310) (lf 3342687)) (node (lf 9002857885867424645268) (lf 51132995625029) (lf 1859763) (lf 105564391079976))) (node (node (lf 117110136348821) (lf 1423205656265465884) (lf 68725718605853) (lf 9445872513900345000124)) (node (lf 8117414157133615939732) (lf 15235342531) (lf 123710025212113) (lf 3490073)) (node (lf 128105521160329) (lf 7315628109) (lf 15638257833) (lf 3539303)) (node (lf 9076653869361651826838) (lf 8117540287063797563540) (lf 8121147495) (lf 126455917625396))) (node (node (lf 12282159251) (lf 139100905971869) (lf 139103053766861) (lf 9445881521099734106334)) (node (lf 14966841503) (lf 125908377247941) (lf 15369789635) (lf 3408183)) (node (lf 12819226791) (lf 6375989319) (lf 138554371768492) (lf 3506553)) (node (lf 31339638497305) (lf 1108007568218308758) (lf 1693419988264484952) (lf 119859653066816)))) (node (node (node (node (lf 13691617436) (lf 138553095848026) (lf 13691617436) (lf 13691617436)) (lf 101716973658265) (lf 14564368537) (lf 2056315)) (node (lf 7969822186296669536392) (lf 17114325167) (lf 69825498701855) (lf 1157564758855778496)) (node (lf 125905692598437) (lf 15637979273) (lf 9003074085041039229092) (lf 3342673)) (node (lf 169328817668149) (lf 6107603027) (lf 2056437) (lf 105563317338136))) (node (node (node (lf 46732801155093) (lf 139653412798566) (lf 46732801155093) (lf 46732801155093)) (lf 104466222563482) (lf 9224371956933029675210) (lf 1711436586065559612)) (node (lf 6241361941) (lf 141300197728441) (lf 140202699612367) (lf 3293453)) (node (lf 1333122668064800809) (lf 113263389532354) (lf 9076870068535266164902) (lf 3490145)) (node (lf 1396180759429439510) (lf 12544200349672429731908) (lf 16712114405) (lf 125355600674856))) (node (node (lf 954862087519248530) (lf 16980123837) (lf 68725987057741) (lf 2089087)) (node (lf 4228112407) (lf 1613893) (lf 141302345490641) (lf 3408169)) (node (lf 8560118009301034123400) (lf 15906480331) (lf 16712016041) (lf 3309935)) (node (lf 31339772813353) (lf 9003002018649834291348) (lf 7986798647) (lf 139650057355316))) (node (node (lf 18143619768341) (lf 69823350956063) (lf 123709890928797) (lf 9445881518900173848766)) (node (lf 53328528777241) (lf 13893165251) (lf 195720318353509) (lf 3178813)) (node (lf 20401496104) (lf 14027448519) (lf 1957999) (lf 3375485)) (node (lf 66524816023593) (lf 66526426865689) (lf 141303956300009) (lf 1572928)))) (node (node (node (node (lf 1695919) (lf 1835104) (lf 1695919) (lf 1695919)) (lf 136902151184553) (lf 136904298930329) (lf 1040507)) (node (lf 155033153011739) (lf 9371810785588483047582) (lf 15101321435) (lf 3416479)) (node (lf 125355869667493) (lf 1044953874094915720) (lf 9003074085041038983332) (lf 3490133)) (node (lf 103916265447573) (lf 14295916691) (lf 2056439) (lf 125354526933016))) (node (node (node (lf 99516071190675) (lf 138555109113976) (lf 99516071190675) (lf 99516071190675)) (lf 137451571396762) (lf 9224362949183415074970) (lf 139105067180253)) (node (lf 12684861595) (lf 9445602264933595480224) (lf 9371954918371161129118) (lf 3244303)) (node (lf 92919941079177) (lf 1679437) (lf 57731273498665) (lf 3424613)) (node (lf 135802505339063) (lf 12544200349672429617172) (lf 16980549845) (lf 138549740404776))) (node (node (lf 152834129723415) (lf 16980091053) (lf 105180088500219139439820828) (lf 14093884496544902398014)) (node (lf 10805829783) (lf 14295802051) (lf 141302345474257) (lf 3309873)) (node (lf 15906250925) (lf 14832738501) (lf 1941613) (lf 3424627)) (node (lf 35737953558553) (lf 16577716423) (lf 16712130743) (lf 123157516910646))) (node (node (lf 88520954929301) (lf 12953575607) (lf 139103053717661) (lf 141304359002305)) (node (lf 88521357631641) (lf 15503843527) (lf 130307766132963) (lf 3309887)) (node (lf 106114751783081) (lf 14966972619) (lf 1648386740300070990) (lf 3473789)) (node (lf 101717107974313) (lf 16711885013) (lf 141303956283609) (lf 119860995244116))))) (node (node (node (node (node (lf 11342651529) (lf 136353669906516) (lf 11342651529) (lf 11342651529)) (lf 136902151184567) (lf 2040025) (lf 141303956054201)) (node (lf 88520954912905) (lf 106115691372703) (lf 9298154428528259072156) (lf 141304224751809)) (node (lf 123708011454621) (lf 15503843527) (lf 134706081112293) (lf 3522881)) (node (lf 12282405043) (lf 8781650092566125297862) (lf 131407076245678) (lf 3408255))) (node (node (node (lf 10403111059) (lf 1867876) (lf 10403111059) (lf 10403111059)) (lf 9150418326558640242840) (lf 104576584816600607743361050) (lf 2072827)) (node (lf 14698143899) (lf 11806208974138999439392) (lf 17114603743) (lf 3383707)) (node (lf 127005875314855) (lf 6107553867) (lf 1612353545167495238) (lf 3490139)) (node (lf 9002857885867424759956) (lf 14698569875) (lf 2056403) (lf 139648178307096))) (node (node (lf 99516339658901) (lf 68723839311901) (lf 68725718605909) (lf 139104127525053)) (node (lf 12684861589) (lf 14161584323) (lf 12986944728738332016672) (lf 3227927)) (node (lf 101716168319113) (lf 7315529805) (lf 128108608659625) (lf 3424615)) (node (lf 9076653869361651925158) (lf 134705007206597) (lf 9298276040562678857908) (lf 119858847760436))) (node (node (lf 10671562903) (lf 139101174472877) (lf 121510733455565) (lf 141304358887647)) (node (lf 14966579355) (lf 14295867589) (lf 9445746397715736690848) (lf 3506485)) (node (lf 11879702695) (lf 6376005711) (lf 139104127590605) (lf 3424633)) (node (lf 35737953542185) (lf 1108007568621060246) (lf 16577781943) (lf 138550679928886)))) (node (node (node (node (lf 1417373) (lf 125358956118106) (lf 1417373) (lf 1417373)) (lf 106115288703145) (lf 136904298930389) (lf 9187586568371679461560)) (node (lf 119309428007061) (lf 12819292335) (lf 69825498701915) (lf 1157564759124410560)) (node (lf 1008911880453079196) (lf 15637995657) (lf 128108474179749) (lf 3227975)) (node (lf 12282388627) (lf 15101206733) (lf 1007699) (lf 92369177608216))) (node (node (node (lf 7748434236364146507923) (lf 1884262) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819341467) (lf 121510733439131) (lf 2072701)) (node (lf 4093911069) (lf 141300197744825) (lf 14967070927) (lf 3195149)) (node (lf 126456052383911) (lf 120410282221763) (lf 9076870068535266394278) (lf 3375457)) (node (lf 1499191) (lf 46734814781461) (lf 1728691) (lf 116559507521576))) (node (node (lf 810733705035423890) (lf 12953559221) (lf 53332555767885) (lf 9445872513899808129212)) (node (lf 4228128799) (lf 14161633475) (lf 141302345490653) (lf 3522841)) (node (lf 6789194545579406164104) (lf 14027432139) (lf 16712016101) (lf 3391851)) (node (lf 9076653868811560468630) (lf 9003002018649834406036) (lf 8121147447) (lf 1474612))) (node (node (lf 12282224791) (lf 9298023808193998979228) (lf 139103053766813) (lf 9445881521099734106302)) (node (lf 53328528793625) (lf 1026937276964839618) (lf 15504007363) (lf 3424567)) (node (lf 16040452263) (lf 7449731143) (lf 130307430383788) (lf 3539321)) (node (lf 66524279119913) (lf 1777753) (lf 1693419988264484920) (lf 123158187999296)))) (node (node (node (node (lf 18120032286) (lf 139652607492186) (lf 18120032286) (lf 18120032286)) (lf 136901614280873) (lf 136903762026649) (lf 8523849851)) (node (lf 7969822190145161576584) (lf 17114325151) (lf 69825364451407) (lf 1157563659344150720)) (node (lf 125906229469349) (lf 1044953874766020804) (lf 8707908163813707907236) (lf 3375445)) (node (lf 1387141674337476628) (lf 1745107) (lf 2007267) (lf 116558433779736))) (node (node (node (lf 46732801187861) (lf 2031736) (lf 46732801187861) (lf 46732801187861)) (lf 137451705696434) (lf 8191345281055680184474) (lf 1711436585126035516)) (node (lf 6241624093) (lf 7121298999747529801888) (lf 140202699612319) (lf 3326221)) (node (lf 1333122668064743432) (lf 119860593524939) (lf 9076870067985174806694) (lf 3514795)) (node (lf 11437512784544570728470) (lf 12544200349672429731860) (lf 16712114389) (lf 126455112319016))) (node (node (lf 954862087519273109) (lf 12685058221) (lf 68725987057693) (lf 69826438225983)) (node (lf 6375596055) (lf 55531042086981) (lf 123710025113761) (lf 3457321)) (node (lf 8560118009301034107016) (lf 14027432133) (lf 1117020816129425576) (lf 3482023)) (node (lf 31339772813337) (lf 16577716441) (lf 17114800375) (lf 105565330604086))) (node (node (lf 48929945346069) (lf 69823216672799) (lf 139103322218701) (lf 9408965512754617893054)) (node (lf 53330676293661) (lf 1630403) (lf 1603340847951945796) (lf 3195197)) (node (lf 20401618993) (lf 14966989007) (lf 8523735143) (lf 3391869)) (node (lf 66524816023577) (lf 66526963769369) (lf 141303956299961) (lf 136352327729216)))) (node (node (node (node (lf 13825851550) (lf 136354475212896) (lf 13825851550) (lf 13825851550)) (lf 136902151184537) (lf 16711884953) (lf 8523833435)) (node (lf 10537361555) (lf 1581121) (lf 123710025195727) (lf 3449251)) (node (lf 125356406538405) (lf 1044953874766020744) (lf 13208400242012188368966) (lf 3539285)) (node (lf 101716973625493) (lf 1794259) (lf 2023651) (lf 126454038577176))) (node (node (node (lf 117108257235091) (lf 139654620758136) (lf 117108257235091) (lf 117108257235091)) (lf 137451705614490) (lf 9224371956382669815962) (lf 141304224719069)) (node (lf 14832345243) (lf 9445602264933327044768) (lf 1843297) (lf 3260687)) (node (lf 128104447402149) (lf 5167996997) (lf 66527500754985) (lf 3457381)) (node (lf 101717107859607) (lf 121510599237829) (lf 16980549813) (lf 139649252048936))) (node (node (lf 87421443301523) (lf 16980091037) (lf 123709890978005) (lf 14093884494345342271550)) (node (lf 12819112095) (lf 15369543875) (lf 9445746397716005191888) (lf 3375413)) (node (lf 12684992677) (lf 15906480325) (lf 8389501029) (lf 3506547)) (node (lf 66524816023607) (lf 14966907031) (lf 17114783975) (lf 125356540198966))) (node (node (lf 84122774184073) (lf 12953575599) (lf 9298167940976811344076) (lf 141304358969569)) (node (lf 106113677910169) (lf 1892551) (lf 128108474425541) (lf 3350935)) (node (lf 106114751766697) (lf 16040714443) (lf 140203773452495) (lf 3506557)) (node (lf 101717107974297) (lf 14564368537) (lf 141303956283577) (lf 123159530176596))))))
set_option maxRecDepth 524288 in
private def p2458785 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xed24ffc5e107c527f61cb83e293f713ac08b85470a3122b62f0866c8eb7151c28946bd8d7a005a33ac7790eb622b2339c6730b3a19d24a9c67d12a527e63c287630be527de12d823c8e6b1cdc39a49f5800202a44cb49f385f20b4a4f8c5e107cd27be0c6829313db18ac11b46eb885608f234fc69f0dc60652353c6a70dd606d234ec7650d3a1ddc4f5c6190c6127a630c863493cf063411f49e58d3a1d6c2c848ef8bb616dc47749e38e861dd24f0c2410c6a277e3c086e903292496492863493bb249432c49db8c1e081c34949d9831a08da4e6c0311399275e13885750cdd275602281aa93a7062411b49d180d223b2439c8730bdd24a61fb8928939f25e42f74225844a012c11449cd85aa0f424e5c9ab0b61250e205894293930fc42f649c78bb623aa4e2c55d09e5270e17f8549080e0c7a4e0c4070c1d26861f989a0937f09cc37d89bd836226ee3c486ef8ed21bba4dcc521136f1e243a3c7690e8d26d62ed85490c110ece0cc83b309f126ce4b98716933f267c1db49b180d2081404b49af8be61d663b186a70eb222b24d6c069012d26ae00084f08e331c6434e8731098526a616682c9063524a60fb80f90be2130c4948766934f09c432e49a5848218d24d1c273036d268607c84c2924f1774493499f8e321a743b285f0933b25cc39c499b8416072a077c0ef098d252e4a584f493331894231864c932f0cd421f48c98bc223224cac6230c911c1e27885b08d4b1a9438349938aee147a4c8c62b0cdd2186430873c931f173429d85ec931b18642af86329317189c11b40f781ee21ee43d8016931318742bb8273114d261e2e685f2930b15dc29046ad8d5a00324c1c035033126063bd897f8d3e1b8c0cb497d806a0eda4bdc1f10be125e63b2873b8d3a1cec27a49778abe13d24bac76312e71a9c4b8c7590b2125be122863492db00d40cb496b92d61b9427a496b806a07b40cc47118ee21c424b4c2c506a20bba4b3c39908712596014807092c7049c0aa48d784d2235a4b0c35b06ae144a4afc203038d25764ae84770ace19224aec9010c92192c23c88d68ae70d8400a84790ae5256e1ae82ee92af099c2b3856912ad2566275851892af220400a895584d21932133c6490c96099c440c46f1101254e14486230ce1254610d8109012d253e13281a6929b0bf429648ed87fe23b24a5c8950bd925262ae8512928f23443b2494584e6196a4a1c5b9043218324a0c631124b1e0c3ba46fb8ba609cc32e4279802e09e435f87530df51bde3b986f68e5b0e4c1f6436786ce2492361c189049e069234dc72d002e1a6c3614921873e248249fc5d10af6196249ec2010c1d24ee054823e9273099432646d98d4a1b6249bc7830e71066e0cd8635126b2184371490984fa2422499c1270a5d24460c68293122124c625c892f8afe19b2496c2ff0a591b2637086c8925705b400f49298d3e1cca493c2010b721832492c3690cb11bd637a824c924716e4109860c8dc31de43704921893a0f9a48fc7790e751b3639b86cc923b176c380491b8aee149a48cc2e70795245e34f8766922b155446743718cba0dc432d49138972007a488c62b04711b463b986d0921f063412a8238921b0cac169490b84b608e2484c18d0391241e0d0851a920b0bb400a46d78bba061c10081c88d431a8436b490385c20f2a480c5690029237e2f088de91ff152c10e860a91fb18d447dc76511f31de43bb48f78bb6100c47ac68b0c1123ce3c186de91e316dc1fe860e91df0ff430648ed872e0fa2475c4070c1123a6315828310dd239e312843891cb123c32e48e389160f9a470c18703f6072246fc39707f2129c1f348dd89660fb246dc39911b3117c21c46e98d4a1ba246bc267002923563b2871d8ef21b840cc46a38d461c72469c1990e3a1cdc37348d18ef21c62467c5b9042e183a372c73f0dc923363b187838f0a1e0a465c7430ec5232625883ec918f16cc34388c5840e182a461c67d0c912306103860c917f0bfc45b48bd85e222da45dc4130c1122e617f85328e1f1d8438748b7872e0fec1f4489391261b8245ac1870bba08040e548b38b7e188c33e82650c951d0e3c2874291630d7400a48af8bae19fc20e860c915b18841ca859091370d4c44d4701872e0ff41f340758f061e24353869f0dbe1c043778197054601d40d948ab8706228a454c5b90bb216c2453c5cb0cb522962af855a914705c400f48a1865e000a44fc59b046d2276442843491370d543244899852e225e14a801e912b1cec449c7790ec922460d885210de31bc43a4c7570e91223e2f08297097619da446c0310331222e0658238911302a421c473f8d421cfa443c4b5003d22161d38883874a000a440c46d002921fe0c8800290fb10241f4487b8d761a6600686990d5d21e63b2869d0dc2065243bc1b10ec621d63c286ea90e71d8c35387430a4121c62de865090df0624127823890db16b42d1885490d70914319486985fe0f8a433c5990b2e0bd617a886586620b4a431c6bb002d218634f877a90bf077c3fa485d85e2148a42dc3a110b30e8c001485780d20fa242ac1270a65214e02583d090a3045c28c48499092211a425c1eb0fad2126424884b022e213e3eb884d83ea1eaa425c84903c6077c08b87ac909307440d28847908a1f5c0f587c0908b07640ef87c2908720dc413853b105d) (q (ReplayFast.packedGroup 6 0xa1400f4a8388a22a0a58ec39707a12b6603485e903911ca62db8ad888bb117435987288d8b0fdc4bd40398d8a00e256ec3ff15b90d9e34c836710c52b762f48069039223b42cd818f07960b0c0014acd840e16dc56e436789262c041b38455159a131a58dc2eb0a2d2bbe2f48aee963301a404a4b178b820bac1e54b1585ca0f2a589c8930be12c062498b009623176429b4b0f8c4a193432585691101238e37687870366197402c88e2961b107c57d4ad78bb6102c56b4b0b831e000a584c5e700d22c12583c4af003d2c1620482ff07d12c0e183801e95a706cc569805c95db17a45764b0186ce130257fc3f10be1099e312826695fb101c4da4afb8a9e1822229c21f0bb6114a57cc407064100de01b8196948b18943268649148a10e257bc37d1465114e205860c889f114c2278698875f0ebc27c48d3806a234c4bec3f312f92bd624580591239215e2f4885695e716dc1fe8af18bb618224e6c91f0dc213e44e6819895df0e5c1ff8aed80d20f9a4fcc9f90bdd2bae50288bf125a0e1407584bc95d307bc2f84ae78a32144c0b0811a95cb01a40e448c58bba2312571c57713ca2b863c3865895bf13ac2a185d90a592b762ee860c95b7177456b4ad98bba105c56bc20d0c192b562db841715a91b1636286b095ab087c3064ad38d8e1af2568c9e50f0d2b3e44d82d306be0d743244acd81f61acc3694acb959607d40f587a895971eb40f787c295932b240f181ef0f812b263d481d90f552b1e25c8ac58976007a561c37707020c7a560c003059a0fa255fc5c5009a098c0d34abd957a1eac0fc8792957b07940f1878e95770e041be82d2898b03e426249858ba2261255bcab71573157c4164ab789e620b255ac55f09e5286e2af882693eb0b7418c495d89de14b248dc91b0f5607743c7491b83e6076c3c9490f87a203241e5490b80da07223c2c1a9034e057c08e47798b6e104c3b4c5490c1d1d860f381948ebf16dc209875d8a9e183a372c53d0dc91d4e344895c8e6f0e8450d472b8c5a27d2393c5d112351c8e313890a8dff09f4487400d8dfe003200bc72b002d1ade3a986b68d671d4c35946c78ec21b1a362c7610d891aae3b086aa8d7f1da435f47218ef21c8a384c7850e411b3e38486ce8d831cdc39345918ebe164235fc75d0b21005e36080168d6f1afc00b400d8d6e0032359c6b300192ace1b08014956317540d849cb8ba606ca03ac1d700e926fe2e989be805700ac4e54997874e265a4fac3a713e92a362e98a8c955f172c2f749398b7e24e23abc5510ead2a9e2f38aa69493179c5244a3b840a28ea485c18912152ab629e84f491ff176447f490f8c4e243a555c61710d52aa630b88a6914b18644524a638a9e298a0e6c5db03992a763438a9c94b3083c52c4a398b6e28e24fdc5c313f5254e2f18952917f179445f488f8c56223a519c3511465297e2a88a5e954f06345244aa581f207a41514aa381961224550c01304dd2a7e0038096953b189c2d98a7a952b174c0d889bb93762872526c5ef0ecf1d9c3b4878914391d5e10e8a4c8ea31d5c3a84a7194e217c2547c007013124b62f2892c8dc71da437147738bca16c23a7c7790e9d1aee05c82ba8d5f185c5498579002e1aec3b986af152a2a3a54dc2df05a529c6538876490f321e42f74a998b7e192a54bc5e1094e19c254ac56300192a4e22b8a91849218d2547c6330c62092422a800c951b09dc545c4950cb91ad6006872b0d692a2606484e0950f16bc11c4a858aba146a541c4450ff91dde3bc877714ee18ca540c59d046d29fe2bb880a8e1b1d84386495d8b76257253ec031032d1c2e3b9870a94f709543254a79804602ec02a4a77848208da53ac61b088a18c2358c6b1001929ce1208a718ef21ddc3194a6f81c2043226cc4d9056d14762ea85208a2f145c2cb851c94db169c2ce83e694d7176c2aa84070c2129a62d083e494cf0bdc1f4456d8bb615b2532c35b0631298e2ed840714bd29862ed8a5f8b6a183a52ec5ef0d4e1d8a52dc2df0a25296608b85c30d85284e0c88a1294af0bdc1f1498b84aa262a52ac4b10ced294e1cf85b094a3036c05c810c949f18b411f4a4d8b6a182a2b6c5550c2115ae2b580130ad9272e01689ca9497186431949e393c61482524c127038d291e008800f0add291621a8163017a226c00a470185fa14ca0e6c0e901da1c020e2c1cd0b460712499c5e71265290e3bd873308ae18d405784c2948311f423d8014947f11dc23c8014828f05240a3832085570ad415581c6947b06a40d280c700a128ee1438065039122462ea889094730e5c1fe83ce8dcb1b9427a4a3781d20fb251ac43908760b3c19a46e58dca0652519c2c506691dc633b866d05061a5a35cc7710d72005a518c6790bae280a503c619140d28be30b8630833f067c28c471b8ed21c6a516c18d0b611cf63b4873c94570b2c19a46cb8ed21b2a514c6810c1928864b781d31441289e349860c940b0fec5024a25831a288e13e823694431dec37781b2943f01140d346f38e121bca50ec61d0cb5286e2f28001060a01c41f64a19830e170c2d84a1784e206ca50ac0590369284e0138238932f00040138996942318844b849f9919a19624b8c9f912e1283e2bb8658941b18c4505c77b14131da439e84f4940f157c3184a05872e17944344a038c4619b2500c5ed128e) (ReplayFast.packedGroup 6 0x8448e4ca78bb6183a56ac5d70d022b52652c5b30c91328e2df825b0ca123261cf88c8941328243bd84f510d61cfc2c5876b0bdd32861fb898e854f05d41534c9f850619ba64ec6230cfa24e264dc18704021e1227bc91f09ed3266000804e992f11445174c9589162812373c1e90dcd26e64dc865e96ff061c5bf4c938c4e28b2648c4430985323e1cf8a2c975b1114503474d83ea2dc2379c1db0ba614f4290874d0de62eb2646c5d31759322e05882a2945b17a45164c89848e321e22d8634990b026404b802100a9320e3b2873b8abe1cea640c62d13a531fe1018a4898fb0e9c054862d087131ee16a851292931e243c3871b11f20ed431882d51291215602881aa8ca7151c42a464f8ca616543274c7987de252a63bc1a9004228f263ac67b0c9931ce30e865898e302a411e4c6f8cb231b63c4874713092fbe5f782a298d712f41f34c6985920bba633c0a9087931964db865a8a6b167c29a4c6383de0662630c5e70b61317e2e2804b079d317613e8c5d017608d262ec27d03f6069c2ca823698b7096c4e94c5983962fc40e44c5780020142628c1a9034a031c6284c5583120694629c25704b20052628c1630029313e2a588ce989b085c10c8008989702840664c49872e16dc1fe83ca988f0d840658014988b06246194c4384ba192a620c64d0ca6169c2d48c3f87a614440d54c3d8e7a13e261dc28d0ce130e633e86230b020a2c3374c3789da000a61aca05117e03ac03841ad86e2033c43141a3835a166c0d14c33809617140d34c31808a01340554b9787322e5c4b34c2f83a606c2616c0c7009d30ae06580bf047530a61aa8334984f10540274c25882a0242611c5a9034d308606082bc983f15044b84c1d818a043260dc0bf015521e60ec85cf10f130660d381ab042e047260bc5e50a6d265633d8994982b091431b4aa7840609f45534947883226d21dcc9470771304e03781c898230a245bc4acd8d162b3238ec4a714090ebe1d7871c981f16f42d84c0d872a2792605c06f039d302613e898a980f1a3415d4c05893a10d203dc0f900f5300e203860c980309c40e44bff84ea21ea5fec5b30d0e182a5fdc5950ce1033e06780d10cb9060e0b4818297f308145fbc06912112486034840512412fd6201860c97e718742e8865a97e305b40964bef91f21c0a081c10309c12fb612d81aa97d718644f24be9888e186c31a4be7872a111c1db4be5852a08da5f1c0a7047d2f8630f848f15a32b4437d4bdf88a22eaa1b6c36d0a3d2f760e989de97b705c414e4bd9848a074c34f8788806f090c01b4bd78c4e19425eac54b0c1d2f4e1cb83cc9713074c5c446e7848a00d422883f3032e1b9c37186a30ef60edc2c7896e97a3189c3264981930218ca5e7c12b0a6d2f362208634979715e435c4bc9869613e206bc5d304ee06cc06b865c978f159427b83490c610ebe1d789e48df30e641e946b3891e187c32e842504e2026c11c424d849a1acc37c4bc583520aa40d54bc391f62bfa5e0c5d70cdd2efe35986f904952e7e00c8b9e977b09940d54bbb849e08da5b2c1f116c92ee633d8a02976f10241f34bb58b52168c1418683176712843384bb182460a140e24baf952621ea5d6c273036121ce29d887281eb03d42644bab8c2e25ba5d4c76b0e9226124e7c541139d2e9e07680e704752e9634589229747282c4354ba18132025406e810e96670c745998320973f006c2c34b9d85061a043384b9b8aaa183a5ccc9730ee92e5e1be843c956705845594b9587f22d525c9c26b04da0052458c64b0c9209ac13688b09723097412f8a41002a0d7c3244b8f88d21934324825d04be0d7c00a4b8d872a2e2e221897c971309140ca4b878b3a168c11f4b85964e08fa5aec5c3022e1452159c4730b6e1924326816316ba00541ad84df09d20acc5c1c0e102152d7606180c716b929ee2d4859b14f52e062cc8595087210fc065835300292dfe10081c696fb08443614b7b8bc212e42bf867696f31a0c54b4b7781c601c2482c3cf07a2032c4824b75800e0c725b9c50b0a1e0d8a5b8c5410bdd184e1738b488c2318442c9861296df125c49f4acd881e2b325b6c4970cb12dae4b986df03312da61ca842496cf00840274b6587ea00d44bd88939126065a5b1c5b70b6a20025b0c68b11812d7e15d816702b606024b6c1e912d92d762d9868508e60f541e784e90b420c44304469b8732117c1e7449b8d36126a4aac68b083216cc2a786090b3a1d4e3a9847912a923062ee88c096b712a45acc4a5003d24062b3890096af16f42398b55872e0f3a5a9c5930b320f8a354c6b90d5200125a8c463093a138a592c4eb16492d3e1cb8b16969b103422f8399162d21a6200886880f301e409c4b1f850e2c7a5a5c39507692d261cb83fb07952d1e1ff83ce968b16f41cc8469079d2d0e1cc8469162d2d0620f875c967f16d42a78514967b07b44b64b3b85d60f4259ccaef0fc52cbe48e8a3900422cba3aec5b50eb92cde2a4892c8ed3107c3b44b35880e21a23bcc5d90ef12cce1ba83909663104c58b4b2f87fa0e642db8a3907962c9c02782c3086e0044596c37b06691ade35b843493a317a44e84b2b870212f2369cb2708791ade073843c81f703ec35b86d2868b131c1a284c2965304a429b4b278176008c0274b258a8a24b2591c34d0d312c861cf8aec963f))) (q (q (ReplayFast.packedGroup 6 0x97c4804325864a21ea112c1a5044a06aa6a4c27d038d1ede01f8b468f6b1edc3da853f10491ede29d85410f6d351e41585410f79306e11e823701ca306a6a2cd45105616cc4144d458b7616d441e48778b9a14fc43b85ee94f7189c33e828314f608da6a1c2fd0a61350629d84f2935b08244d64d3f88d6119c00a4d3d872e0ffc1e84d3b87360e740014d3982be0482572c20915c934de5c9864b1a6b05840d54d338cde33740e74d31948215c2697c1170b862d7428c835f18a134b641d8d2b84e61fd2694c59f0b422aca693c3a300e134960b181610345335e27780028e870f8c1f6840900e11d061d2801511020cbc21a46f58bce072c2998cd70a5d1ba636c83e7072e0e8c02846d9804201c227cc62b17c90a860ea85d50a7a13e439c87410e8621d436c86e90a42148c0d881b5026a06540cc836f01aa0a8405986b90de9348e2d185ad0a662574690c16f025511c62388475002926e62e889b89a3f347c420861b102d347e30b861f1029347641c861710752ace1758b170a2614644878ab29a37058400a4bd58bb22f52514c5d71451346628b8321000e046a199c37b05960cca45cc54d1171345e03681ce9a2b160433b4a2b88720d4c5154d13888e28ba46cc5990b2a2362688c61d0cb9343e050823c9a1b0bec1f14d0b83ca1f02606c765084f18844f240d38c32303204ec4270846034c04e4d098c2e28bc2e989dc92bf048c4af4d078b36166403580a5005d340e20183e29a0316e43e74cfb8c322774503433b880e0cea674c77b0e7a25da66cc5770de50cee19d8cd585fe2d4a5b1cb990c610cee2db85b50b6616642ca85d716a60f9c3d885fb067633c467a8cfb06f60b2c1908b630cee03a44958cd5003e05a46688b530bae16542cc83e70f6217fc2fd85b70b6a16cc2dc800916ee054421c812106a63056007848896c716542cc85b30bae2d4c1f387b1067633ec165837b0d0216e42cd8669066a0044009826f046d1ec63388cd70cd90cee6748b530b6a0cec50d87b086772d4c1bd82cb06751ec62dc8ce90d0233ec2db8a83182a1dd42fe85b50f622d8c407861b072a25ca3d8ccd90b7233a43408cfb0b6e2a0c60a877b0bf616d417d82f707220bbc19087b110093056318861b0f8e30543f647b18b6e17f46748a830e7a340400386190c621ec43ba4d0199d21a042dc8d0299b3175c2cc83e70b2a336417b8d01003203a4682c5870ced340600885b90b661a04009826f0bae16641f38003004e340400f4ae38f9a2b8c40d4d038f9e20743fa86e70f41340614a8d008f6325cc1ca87b1102134062cd8595047133fe28f853d0f712a0e54187ff088e203267ec06300aa026267dc5d70b320f9c2ca843f004e33e617b800299ef0d4c19a4cf599e610fc21a80bf06b21222679c373069e0e42678c969087e10d405f835d09111c661f980f90e3225f2677c123038d01ee01a81e900f533b608781110182001c04a4ceb81d63372674c5b31071339e0b8858699b312e466f4b3d863a0c7c1ab82ee912f19fc2ca8cd9152d17f62d98b3d0bfa20cc2ea82930fcd17f62cc85950bae225c25c85fd0cda0e0c20383e28bfb12e42fe4ce58d4a2a922fec5fd19bf0bec5a9428d851a0a2c00f4897967a225c4174bdd97ba25ba66cc5990b2a175c20184a707ce19b45a98cd781d222aa44bccd50b6e16e42cc85d50f821f6444b85d7051a03a425d87d707ce100c2058cd70fb9335614d8299003d2cf659e85950bae12e433886770bfa0e0c5a94b3d8b1a16dc2d985b90b3616542eb882f0baa335433f86810bfe336433b8cdf167a208440487d30fce1fe42588ac515ca205409187a508861ef40f988d2967b175c2dc85b5105e335433f86810bfe337c2ca8cd90cee166c67181c901d6007c0918a1b0f9e166c57287f50b6e2cf467287ae967b162c435877b0e7a16d45568b63048a162c435877b0e7a1b8c5568b3d0f3933963d986e70f1d338e2ea87e299c3001c0ab4cdf8baa166c66f4cd999aa17f42ff86810cfe17542db85b30b72166c2cc85d70cce336466e8cdf838e1f8a66ec16f003d336666c87e719b701bc1f34cd987ce01bc03387c10fba1f643eb8cd78dce1e4a66ac5d70b2a19c42d98ac51072175c2ca866f02de17542db85b50b72166c50d8827100a1f3c3f181c7041608343dc87a10a7a25aa3d8caad0f61334e17b8cd180c6000a571c79f0dce1fca560c5390c21264e2e88ae2921717444c945858b3e2b022c1c18f121514d605d80148a6314d429844838b0600742c2447f88fe004424143678c2e0d9a571c61d15c531062e28c40983316e460c49cf83de273a667c5cb0cb12b761cb8adc958316ac56049318bc224c25f9c57717e52dbe30f8b6e960b179458247698bb21da2586c5b51619242e2f4890a98b7189c62d49218bd224825d8c20317612d5e1fc8b5696ef009c5bb4ccd863a0dd4190494d929a007a665c5dd041a2d02664c25517a1331e29f898494a718945294cc583a6065207bc031077903c607880f699871784660c3970b61329e2058219194d32fe2f1818d0526071a65ec1870bd201a462c4cbb830e17a403481ff039532e608d851a996f16ec32448c38c46230a65ac77b13d52f0e2288a2f0b962f0a659c21314c532c601a81d7032d32be249893e995b012c10a81a8995709144ef4ca99472) (ReplayFast.packedGroup 6 0x11041388539182e386450d8e498c621dec3ba873d0f062adc2798df90cb5391e47c8631107138d662981aa9c3b077c2f749b7936e2fca21dc43b0a1e38d470e839f160e391631688891c5610d271ac62d003a05a44428a3318ce10f4001822f01420b8c71a4e43803e0df4633c62d074e319a647c62d191d390613189d58316275271fc63508a2201271ec3ed07c6102c5bb4e3b8b96386c41f4e3984c606aa71bcacb0bdd38d60b280149c6721042e888329c632fcc3f9443b887618b4717cb13015238b616e80029c570b140014e29830e06a270ec01b1c39389e2bb8832905308540d3443b905210ea5e7c54b0bb22f3a712c8850c5a10f4709c0a9000510ee4b4843b160e18b444e48298c5a25a4138817102da09fc14a828f110a10f421a822f105219442d98e129097212c3f281d30fed212e422884a90530c2416a8539062620a42a489b89053347441445f58bea17ec2d84e23830e253a70cc5cb1062174441f4ab99c3e3862414c805091620e450d849d1c4220a470f883b0cba1e2439e891709e62ae2710cdeb0bca009c6d34633943618ca61ec5cb101227244104ab7956e210255cc9c9103120d63f882450f951efe61e87888dcb20b43ea87e90f7e20d43fd8ab903aa09143724e1f9c161fa42ea883492ef1e2448b8e0e926f24dc4bb4e1d81da039451984369c37172c2e987e49373122c4dc4e199a3a20ec636865d0f121cf42798e17943620e270acd630bdd384e316839f093a10f434a822f0c9d22562e58841105a22547094c6d904a31b45f94e138f7e1d343fd4e118f1e21dc3c94e0f959217ba706c7bf107e1f540f787bf106a20fc43b87e89c1717442e987e0905320a441f443b81da039421bc4370b4e10ea597cb2f1ad138264208d5b1065381e1cf85e907c50ee61dc85ec9aff178c1448d7e9c0b0e7c4ff4e0384c638060fd81a49bff0c4c18483e29bdf37bc4004dfd8b8a06926fdc211186520a64148831107a2fcc49b8ab4912b225455b4df98aee20924e7c5cb139d37de10b81a49beb20ac41987bd0fce0a843e949b9907620bc2bb89b89be720ec6ad882e9be3194432482550d2937be2288818925f177c4974ded8b9628726f5c5e507d1343e6298d0e90e7172c4394de98c4e064411f4aff8b962bfa444c3a71111379e08b820f034537960be8285057d2fb62df818917d92c4e1cc8b97146610f20cbc5cb07a60f2c01883ef1626065a6c4cb971b1210f218dc2db06360d3c1694de3802a098c6b74de186ba098a6efc007083602626eec18b0005376e42d83e29bb3165c2d681a89baf13ac29b852d0a8e04aa6eac3971ba70ffc62f4dd18226068a2e7c1251b09172e2e785cb0fc5373e27585470a5d364e1cb804b07fe17141e84d8585fe36126c8c16d0255353e2e28cc295672b1c50249e780c600ba335c4eb1a9d19a62e084eb0a8a2aca2e6c0e713cd172e2e485cb0b9a18ac295c52b097219a43358667158a35f625d84b91afa04a46c985ad1b21364e0948d929afb063c00f81291a2d19a633482930cdd19a629584b90b022b12295c52b0cd23732295cda90a560a6414d8b028a5736a40c786770a56345a334c6690cee34546dc8d8f1afa000a334c299053619a4581800309de36ec0e185369b9b0a4c3384dcb848a25bc3bd86e30ec1277e315823e918709144ef896e84d3230c3268269120137260348205038915662ac84229b8f01b40014d0d87f634326e2c6dd054d370e09181ce9b830a6c00f4dbf87a2243c0274dbd82460712269c4d31b7921b62a682f910d936f626783ca981f188c60749139b5212ec4894dbb803e0c046be4db980de3602489c9131b51364e6058d171b02364a605c29b181536de1838db5851e0a4400f465389d6194a6d5cdab101536ce18285369b6309f411c4daf850e0a145814dad917e01b466b4dab8886234a2e5c5cb1075228e0768385114536a603683a307d9369e66b85369b4b216c1f64da385fe0fb242cc4bb00de00642958d7d10b20fb26d0c18703fa29226cfc241034d36760c381fd14d117362e6882e9b3704a458183ec9b331a5c3384a558c5229526cbc0c900a1365600f829900da337433b80030b4e295a6c9ccd71b2314dc6c7c3050005363600a82ed0795362e47c8a749b1328cc1e94d8782b206026c2c54d0a61360e2088471079d36062bf8581003d253e2df894e9aff1a5c3364c518b860464628851a9afb2b1c1d083ec9af70bec1f54d798602000a584cd7900060e845844d7987462c226bbc2930c5619da6bac5c1156535ce0b381808c7b18f43438d73057a0ae4062821f047608dc52880db0322118c0554d7386c218f40ae8c2b002935c610289089adf011c0d34a69824e179c0e543eb94d20faa4bdc3f512f52c8e2f789c903b207c440c87df12421e72131c26304c200520d6c2450c2e1c143bd878905462aac4b781ad01622c8a6b6c3a7000535ae106820b001135a62ed83fd13f931d623985bd0c4631d26b3c6230cf62a5a6b2c5b70aaa104c105860e9ac7358c3ca81df0f25358e0fb81e50fad2e0e2748b8309bd3586325864908f62e4a6afc5b30c4e16c26aec5e7053204a468a85a9038d356e2bb8c6e9ab3002418c4d578b0219ba6aac23d01ca02aa6a9c237047a0a5c0554d5184a6094400a4d4f8a8a25326a6c25f04ba00526a5c64d0c92)) (q (ReplayFast.packedGroup 6 0xb7c31682d50a72152439f8241046e06344dc450d9c4a0b141d2862d087a028435b811f01222c1c2aa850d0b363a5c11b450d8bb6143c16485b10a1a0b6c4e94b298fba11443ec49b99d0e26e2528c1891775143e28782e313a7354472e8014823f389416283a5023e10d444fc59d1bfd22562ce85a912bd171e2ef8d568293179c594411f9c4a0b6c712862d058a0e9421e80a1023e024400a825d113e194208fc4b11c4a0b1431683a5087a028435b89d305ba052416d853905aa0b7c31682c9012200542a688950efa047a0a4ce9701420b7c257801f0122052426cc2db0029052631681491cba143411b411f8c5a0e9408f85c718c239320a4c17f14a2127c00f8e5d0292136415c4a518d1a2942726c8371c7634742458e0f0ec61e0c55a8b0704a2397255ace870cb9274e712862d0916024416a85391d360b7455a824113a6201441b8e171c32347472687891d1a20ea726c73d122e13cc7264e9b85be389274cc7e504e61fda74bc2db1aa13a267448164909f213c0ef81e30f593a3e2eb8670956b3474747822f1d2e196471985d1156a209274bc78711f23a5631988389c1334747044e938ba2356a748c5b30ca13a3e4168ab510813a3611786589c4b0e7c7228af71c492e462de8b909d1708bc4ee4e89827e05ca743cd2d0fc53a163f982730fc139d673a88049d0720dc56585ef1d031dac3a48521105d31b63ef87f104e631b273fc189049e37ea73dc2ed03791df60c48e7a87af0e7c1eb84348e7f385c41384f30e7e1df44c68838956b2ad4430898c99b3200c3d787eb19b21f6244ac895107d39f605384a3086d21560c4824f16fa215273dcc53046d39e609481c69cef2adc62c4e759072114440e4e738356069410c80509767175c314867f176539c6178890a9cdf27e4245889c87af0f5c2d84c05873e3012736c1c70102073a735c263041e37f2734c2031cbf160c00148dd873e237272ec17b02c9396e0c381fd03491aee05e86ba9843031c6104a5185720af410d8a509beb28cc6fa84b50ce5394e44985ee9c9708a43c24e4983b207c43c94e35804e000a4adc59b0b26256a708c1131bf937d61bf8a32967f172c4fc4ab987d22ade010800292b704a40e748878bd20fa240fc5e91b85201e40f87a307e6201a2fcc84510961f0221dc3130622137a1e3c57710e508b622f895a812308b416f8090845f15dc4174091845a0b7404841858426069a048c62d045a0e9427382c905860b14048843b06ba110416a8539062215542a48185090608bc00783c70b6612244438271051e17e21e3c539074a0614117862d088209c418a83c70bf1221e00f849f070d17e670f8ab6878f0c5454e825d053a192c500850d0be908be31682711102005405080cb087e1bac2458ab8830b0e9431682950506221c2eb8185087e02fc1178233002a05942d885b9023d08b6048822d09fe143c59f4315831a17742d8422d88760d7404883130c5a110416a853906120bbc1cc83c7079211a469f85550a9217e411683148bf3062462981a70bf21c1a18ace1704e20c5468e8e1f1c9237d2116c62d052a0a0c2eb8185045a1c1c286c189023d08b6316822d0e0d024604882df0a1928060b481648dd7063411e450d88760c4c188809105920b0c16283a50c5a139c2868a01044e120c375827f003e12bc1c346eb91020974231862d0d2a192c2cd86eb16a528061d28e5f1ad914363168091074a139c21d831305920b0c220827105aa14e470b850d044e347441b8e050b962802702c3a51adb17941f1450d8a1a221e14a8886990b1f7c0ec87ca98c30634630450d81da34742578e4b003d024604882eb08760244728850d05aa14e42a68469088209c470c8ab79a3a385c500ce4910710c5614783148a1b0244175850c916321fc2d8450d88760244728844108d20b5429c855704e228142458d1d156d139e0768e52862b0a445838e06855b12c411388ab1159089e2588e04837b062471a409188760c4c1ae82d50a72256c28684ff0a1e0c5418483110a8a154c72880911ada118c2328e19088209c468e81bd191e20dc41c8ac91c1e39a43b2876311a21e0c3e78e5b1076197424582ad044e0424642422789ce0ef41fa822689cf00d4113ce110f3d06f6231862d0312314c62a8e5d0b6206ac15681bd0d1e139c114409192b618b41ae82d5116211041388c8f0122220412e8b0f0d2a09fc140822700b22c1c1f54227906e2b2470c8e0f0ec61e0c43a881d1cb60fc4500858f1c1a06cc32d85770fc102461388837159238642208d1d09121a3441c800f019203140658e691cd609fc02c81810122089c1604e6b9c1e1d8c43a81b30fc539a670c88371c1e1d943b188f90f061f3c4b78e31107522c61ae81891cb2315424488b1055e1a52116c22d02c9139e04484e69ccf314c11e4e5189623942732c1a50346062c0284e6383c621da728c3131ca1255e34389569cc3119400a4e5f81da1794257892b003e05c429b4e5d893a12246ee8e589cb7396c4054bc5978a098c02882110349396e5f988029cb3032406581aa9c5307f471442ad855a0abc2734e03830e380a72bc1ff1c512ade70b88390c621dec3ba873d0f062adc32e85cb106d39560fd81a69c8f385c7234e5380360394519843e9ca30c247024e4f8d0e114a726cb230f95392e41c816d02e2) (ReplayFast.packedGroup 6 0x1bfe1178e19113a063437f8239159609c4526489d9592383c3b187830c3a08bc4fc842d091609c454388e687cb0e7c24e840107c9215620a884890a7018400148498732214a186c3ed061a0f9a285c5e9143114261cc804d1d05141e0f781f90f2113f622f8dd487af347455a4173825e141c27e8c8f02e604bc283850b0a1213f429c83d7109220da1ebc189113a15c4008835506c2319c1eb8854913b093c0c48013001e1ddc4508bc5050209fc1cc8b809093062468e855d1c3225dc2b8835506c220e441d822f113a122c55a89f90f0e29cc42449778312347470c801318a2095c0e8823704e220ec2f788cd08590f5e1cc83d7079510b611788a682e704bc283850909fa14e42168553191e05ca3bbc251046d05ce2418d1d0aba386441d897702e615c41aa83610eee10d42458e4c8eef20e42d788371c1e1ddc3b24173802609440ae88a1046e38942d780a702e510b609784fd0a12154c68e8e190a7220ec117842d0ae20d541b08837159639ba216c83b12ee05740b18237031a120c68e8e19107610b44bb822f107e08ec0538ea2913f062411e4889831a36c241fce99107d21de69f8966885b38647068877113e10b21b1c233066210fa0d0c25d110104be41d88370aa604bc28084ed0b5a06842dd8e19023e14e41b18df11102097458786951112000c361894181520abc11f4889845e2224138827d0ece383a444c5ad1c0a30da1b1c5ad045e16ec70c8463196e328c328868904be097471b80150ec60e3c3c183631112122c21989410cbd22264448c36825f068408f85bb0a3604bc08a8881196e37c4328825f002a2dcc5ec4c3d9112000a5ecc003093a22225b9c3a51d520cbc26a8b72825f068408f85bb0a360f84241811b02be194458788a108c61a54001811b02be22841d282f5025e274e140827f003d2506138823e8de326143788c8c9143064463843e199460464440412f8236057c0ac823708520634053812e834320ec68e8e190a72274c0d083e10916356c68e848b1d1a1e2448b85010312170c117853913f2074436181a90aa613b455b81d10b3e316470a8831807a30da215c9410cb50f862d58e67186d06864e9822f1a3a386429c8bd909163a343c487870e8e245c47c81a10a4220c20d0c39f023e170c28d8119031216c468e853908562284054823d03420f8401748a1831230f411e843d1142314a61ec11f014210cc00a836306162696169800288570624220842b1a7e398411e89a518792f664e9811f0b86146c08c839f1cce2f62741cd3f07a5399e0c48e6697b33a0c0c48bd89d0710e421a80a1114200525eccbd908623a0c00149d38aa6274a756c9210f293aae1d28ea9887210d4050832f00293a9e220832308693a964c2882e93a714e44bb89d31be716b449d8c3693a714e44e9848b1c3234746f949d38a7225dc08f89d3014e3974214851a9cbb166c11f4977845e347470c8977106d274e4e98539023e046c1178d1d090638640ac815f1d4620da097c12f1cb93a8e4bb82370b5e06440c68173825e05cc5c0c01f05eb0bd400149d3823e146c41b8d1d1c32047c29c89d3045e25dc5c085991d452e062cd8b8104713a8e05480a1000600541978e8385ee0b4a4e9c539045e047c009800f1d46274c70c85391d053a8e2cd8e191a3a08bc4bb823f0152007c433c867000525de138889f0cb609f44bb44298852046a6f1c2111bc539862308e609d43117c1e54d5b9ab620c2744c1190379399e0548bd91111391e2f48da9186d1b6e0c8893a82ef1ae436d81769c630cc400f4e05815208e260ac0131829227e5658e370ec6245c3c1889e97b310fc1a98e66970f195c290489f9c621f3c5f981ad106521de41987bd107a1fe43f381f510ed10b641887f70fa21f945ec8bf28853057c11d4313874a007c053843e823f2e1c216811f06ba0c24048842905de0c4c702442d8a8a02420bcc5e511b902462148b87023e0d7421682ef074a391c1898309044e2e1c2168969023e0d7417783a50852227c312843f11020c44184809104ba029c2ab8483070e007c0bc8e889c8f176c6ff489f970e047c1ae842d113e0bbc1d28309085218b474e8cf0913f10b45c38e47023e0d7417783a50852227a723cb87085a047c1ae82ef074a0c24214809119e23a7c08f835d170e10b4634896905de0e942148cf108ca005468e843f014e3864189831106121104048853916a6323c41b85570906391c1c38765003e17bc0bc8e8904ae35442fc442f8c5a16bc217823e9ca3172c41885d50fc910b6728842c9d3f2a5c26d82269d3b176c681442d8c5a10a408f809106120c442418e9d070e10b421885f49d3b047c214835d0e563a6e16f80029d2f18d4748c7cf048a1fd272ec173003d2e1e16e8b869c571fe441989890fcd355e6a88236970f0e64214811f077e0c241f180911c262e1a2fac43f047e06447154429823e10ac214835d012212742fa8d57185730ac2444e4d9c3e37ca712cd510475099e2d9868704cd255e2d989569aaf31844404ca5910210ac2148c6184ba08ea5ddc917139220722fac2dd023e024421584290a1b21fc11f411f9c4a0e9416282c9023e08c42868e44846318947488ca5087a08c42fa4b7f895e2c1e259801e937317745bf473f870a1622286c4b10a19143e0c485b08a1b1434712811f0122)))) (q (q (q (ReplayFast.packedGroup 6 0x2204320817f0571052e41784091c3200340a583670a720f1c402839908d216f43db8e2d07950f1e40e8ba913910d9e344810908362d420a5c837005620bc3fa8e830f9d03463f981eb0f9900ae41b800d0b7e189409785571c32034413283c706ce1944523820f0d86157429c814b18f200aa1e3c5bf04ca189400383c70ca2291c003840916fa00ae1cf8113002a0d6c1af8355063210f421a82f707ba00ac00143c7841e09942df846d1102044c0bf814f1c0604c40b682b90c8205921b3c20f04ca16fc234888108de044c73240d181a2003434a812f0aae386429c83c70c3a16fc31283670b7e11b44408b930226396c70a87630f06036421643c7801a1a542df812f0aae08541e3846d1102044c62a43c78b7e0e2e312836784b61932068c0d1068d0d9616684f0868f20bc3fa87a103ee0f1a068c92101a103d6089801481b309c462d40d1905e1fd43f181df078d0036006883a815f0e64054819113cd02466928d3e801b04bc41380d901a204bc41b85571c32003440e87cf012203d43d080af0d89024668e882f10720e7c29c8409000e024405785ef03b21f8c5908069136203842578bb1003d02be68e8a4c8123122c249849515da1f8c0ec85ef0eca23e46388bae801b02bc41c882f1a3a207404887a107ee32843b287630eda245c63887830e6a290c49f800c81230a7c29c8091139239fc4024091905e064c3b28917123e23e4638809117b2364c40240af815e03d641c882f103a1e84249849507ee32843b2876d18e21cd435c87130d5a0e2c22b80f4815f122c1cf829f0a7210241d88347100a02bc5dd8788815f14e440e8805015e27221a3cd931ba637846fd40af905e20e403987650eda247c47c8c710e6a02446c980af100903660978827105e036441c430d8c3a333a06cc0d1025e20dc2ab8e190a72185c06c830d045e31ba186c5390916343c2f7830d081a117c1cc82e7071e27141e684e10b8a23640848b26861b0c343e781f103b22ce43d0430d881a0e641d88c3d1cd5036630b8e190a7203641178b8081b32014068812f106e155c70c85391a1e17b42f783ef07ea07443d08109000e24844a887e300ce07643e7822f126e12fc2108aa904e2036412782b7093605f41b2801e861707640d940d1825e20dc2ab8e1901a20c2c413882f107214e430b87f5103a0c343e781eb0bde1d943b18917068e23e46388783035a24fc5498bfe861b14e418685ed0bde328470e83ef03a21e843f1804b000e2c62186c6170a721d941a3891f098e024442a87a0861704bc70c883701a220bc4138539100a20e430b87f5103a27243b28763068e1e0c49f830a81a31a3c09788370aae3864068830d09160d9c4178827075212fc0998539084220e430b87f50f9e07ac2f789f90eca1dbc48b857b11f231c4352845d03590d9e206845f0732171427e869b079601341888b82861b103422f83990a7210ec4e283cd0b8a00c441c87f50f9e07ac1228e5281a31274068430b8cba1fd41b3883881a320bc186868f025e20dc70c80d10a7220ac3f888010f962c8c0f58765122e06b447c8273175610043ef844109be0c2c70340d1861a201429c812f108a1a3c41b85570266386420084df0616381c1f285f900b217bc3b1878310ea0f5c06887f913461f9a422c441106e386474b85ed0bde0fd442285f91916248474cc1eb0f213a5e3b288f91a3a398674b8838861b0c344174d4188022d4a52bc0c10186069a1d8c5a314ae3772068c0d10fe90c360978827025e14e441b8e190aae1a3c1868e1712950c36402853907de0ec42f7839f03a235046298c3d034631542c98b53061a38ae17b8ab6987b18b40898e611d5230f26a0c461071e137a1d8c765123e1d8c3c1876b0e9223e41f785391c2e08bc6a0851f07620bc45178e071c552dce30e81d516e60ebe48f83ae829f083c089814e935726ac0c885b0854f0e641534e8383d60f1a507c61d141d0a9e2de83ca816302c41534e6f8bd22fda22ec617048a25bc13a845d002e02c46e24e0d8b2e06924f3c03f13cd381622a8565145d36c62e28257022606240d24d0f8a72320a5fcc21b02120b0238ac1891a1e0052077c5bd1691003600686990e2a218c1c580ee925317a45fc44c7994207dc49483f70ec61db44fc845708aa1e0c39a857b098d0d1e3b288f918e236c216bc4c30982033c35c871307160b5c1a384f2970f16fc5c9865086cf23e46388bc481a317bc3b187830ede1a943b28c7111f2185c6448b870d6a1a641b886dd10c605d406882a4815f185c249849507e2114435c83670c6a1c4c057838b099136c630b8493092a218c34c8457048e18d26adc34d09e5322e75687d6990f1dbc352876511f2091c645863498e323e448f85651a820d245174b878ed61d245c34c518492321a263c00d0d321c54431838b019e131a4e2c399081a3a82048c53905aa27140484bd987e211445218bbf0c692f166448bfe85e70bcc291436b85ae1594279432986d60ca25c0c9370cb121562e288548e771cec5b9c74513092a1e3a788f9140e3a9c452412f8c5a04ba539c06d19f129363b187831d1925de58f81c8913b004c628478b83ea07dc3c746ff808a1be2097c12f107505ce08c88810ca104be0b9812f1202028412f889f0aa605cc097890104be11bc05085390dfe20da3a8c7510f15) (ReplayFast.packedGroup 6 0x12cc088807107d20b0c28989010c8619046254ec7873e0f8c1f382cb16ee10fa64bc59b073e0f9c758807087af387c3178c970eea1e0c1eb4ec5831a176c034820d18b1072e49581ca8187030c0864ec385820a0460e4ec185061a042d9863d8c7a332275fc6e11d053aee10f8b409bef045c6fb4eb78c5a3ada713c8411c4e3aea75ec22f1439197e117865e9d7720cc3fc882b10821ef437987e6970331e444f47158312314c62a81a70232011c00a43e1831218b45c0825b0e2a190423783e11142369a38acca30ace15a438a4d199a32144c28b815f09da22840014eb993061e824b6c24512d93ade25b82970ce132363d781e7191a1f6244acb0f112a35324cdc5dd031a266a75ac6e31d2d068631686490342192a637c41f0aaa31ba650c61719413ace2af853d14153ac631680a708722a8c11e4eaf858205a415d4ead88321d72755c11702af055c0a9816702613aa60b7866e9b7b08246de456d843a15b2753caad0f7126ce4d9897c9d470d6c1c84ea18c4a1d4a6cac17f022a3382080c41b0202138a645c24519152eee0378d948a5717942954a0983ce282258cc46317750ace34282b287172c641c54d7d853235f22e6c0ed0b993a4e30e8e928c7b18f454e4d378b7e34da74fc62d1d55345e31686da91cb172c4724b8f8b662e3a62ec18f1a2d096612c8c5c8ea716ec34487529aef155420f8d769d2f07a44c14e8383ae260a5e2c6171789238e2e988e296d7172c5b54b738baa2dca73cc655156936562f18d94941315045044bbb8d0e2eea2fac62d0be9326e2dc8c9a844b17141124df18c4e37c2699c5e31a651dc631587708567103c159422d89b608b21b3cc4706cd0e2e312838a8de3079c3784e378b9638da739c27f046d38562e58e149c1f172c7074e538b96394a6d3c5b91ce535f62c08d7c9b3717a46cd43b98b960ee26a9c62b1aa5191e2f28da68c7b191c31e4d37802634da4a5c5cb129529c62e58a70933f172c4cf4b1996322e02735c27f14a10bd644282f49c7b18a474f43138c5a0c4a3bec0130ef938762ed8e3c855b18a415648598b963872294c52910b1239630f88e480f70fcc03d433b912e0cea53dc25514f52e3e3128b8e920b17044824b658b962d925ffc5bf17fd0ec62d783b08617172c1854a0f8ba2283a4cbc4ad132d14062cb8500829f05fc0a74e5d8b2a3972424c5c5109139962f38e788e2b18b438a4c618c4e3182720c5c51c81390e7218c7c922717844894dbb8bc236ea4bdc5cb12f521a62f288689a1b0e5c6864c0b8bc2302a6f2c2031bc9261e29d89869bef16e46fb4d618b7e3582698c3611a612b962f48ae48e8318943a04d158bbe3452694c5931a51345e2f48d169173179445c4c5d830e31725b8c5cb16e11d362e5874c9723189c5c846c58b961b12681c12916052ba62e58ae89393172c4e445f38b9617ca2f8c5cb0be117be2e585ee8bdb172c2f64bd9893a340a5c0c5c317b10a9e23482a693ab17144ea4b238b6e2e02015c5bf005522563128b22867f0a1444a4329867e0ca2450c62d1141255e31289569097064c4254e2383f6388a6d4c5e91b51194e2f386529acb17746b24ca38c4e328a61cc5df18712c3e2dd8b0e988f058c6234ce18436338272dc3550add38a61cf8a738bba101c1f38a7307c537ee1108df98bb6102c3074c3b9c3e30ec40d4de186aa144a6bfc1171cb5182e2eb86810c15328613981d3194135de11086109ab71bbc5584d4184322d02687c2211681340e1cf85db08060f9c68186290cfe1ec2667c5dd0b720804305422d89ba0c8418f82c3045932de20f80070c1e16542cc8cf119ea0c82650c6bf0359322e0f4803512ff25fc0d64c3d8ff630f43ea49c18bb6270263cc02301760142637c2210c1d30f637387a6987720643ff88230f921ecc3ee853d16e52ffe312846d11022e4c0b0864a97b318945878b2317252eee440846f08da082c13388d702fe0d9c160828702192ebe0b68130975316e41098a2897030e6422f840f07952df60c38c5896a32adc3c2415b82b2056c0d54adb883a2b6a59ccdf9105929161cc84690b7a2912591c56708da32da590c1d50fa12c662dd88810c82295608c851a920f1fac3e189830f290e2e2dd86f9071624044838650949b045c71449f98fba1f643e0897d0f25279e1a48d5a934b0e0c1bf89a49363101403849978d0630ea4c7c027132e10fc1a9843892f30bec11345018b5a14040d248d98bc635fc33b485581be03a404b484582fe0ada3dbc5e11a191c4e1a9843e8dff178452a45098b8a1bfa263c9ab0e8511762f18d768877281c30c87f112de1f2a1eec2990cdd0e2e2e2800f0a110d1e2c9814b8b46069a097c629096222b2006c00d107500ae234838a801b04bc4138837105e14e470c800d0056052c26383dd0aba18941a3843b073216f44bc898f07de0f3c24d82a6887725e422e43478a723864006802b02960f743e7834708761a242de8cc889372c9c58943dd88d2126c3e6879f100625ec3b286e107b9131e0a5802b001a14e408f84c7105e386438987ce88bb263c216845d0f2d1c4e077843a8bf312746a044c7829600ac006853908d220bc70c849b8f9e10ee21d880488bb27243cd443b8f422ea44bd442d87ee0fd43ff43dd8f3e07c4234898310050f1e3e483f70f21052e0a5883686cf)) (q (ReplayFast.packedGroup 6 0x323621f80a9046630dc2d84c3b803e082c4d1405380a618b41cf849d0806176c6258a730eb92dce12b823c89cb13943fa49998bba0f5a4c7cc790479255e3f987ad0f862dcc3eb49459d3e000a215c61708552506117865a8a3314640b0851289cb08bc4a2441d83a6066a113c22114bd0686316868508c626640d08cc904be35341ad889b09ca137c73e841d0215014e0298407044e0bec17b8267003e0a54419cd17000510ce141867084cf2e7c44740538bd610cc1338957131e122c0298d010b7216d461d8d1d1c3e201470b883308a2323441d4053931e12cc245840712ae10cc31680530bb60e7c4a089ab192e14e4307821f1851325e68e8e4c991b3a2c5174941880e18b42ed839f14c63aec2a78c290c1206444a0498f880e18b42ed839f07c60f9c17d82f7131e000a419c833108235143de87e7173714f45b94957886618b402985db073e16cc34389570c7a114c4d58281080e30a2133c053043a099c49dc5b906cd099e02984330c5a176c5cd859b0b6a099c25784b3080e155400f827f02fa31a4316839f127630a2634cce11a7208da133c5b500a6099c10e84330bb60e7c203855519be0f9c65b8b7713a639725cdc053163308741b34ac1814208ea189c62d00360064053800306260d4c71243678bb6101c5cd4267843a16cc343826704aa3324229888106ce05fc761443380a609f42ed82071212160c0c6862d073e2b042cb8e2907be000c11b823f1aa210cc16d82d29583014c13e8ac10c7a06341038ad90012160c316839f062a30dc00182c9059a347411b8241103a20142038a73161e0c64245853907122c6471f84510efe1cd426083f30f4e3a4c3cf4b199c66382231ec5b30d0e18f2560c0530bb6081c484806f04fa160c0c68ad90c5a0e7c56089a3003e000c1988301087e10d40508b1909120d6424183868397176c034820d03962b62625c3e319a60f9a61ec06f003d30a6001807114cd2bee1cf8e1d087d2b8e47c88e29583176c10589a316fd1d761cf83e307ce3b1c17d875c94d709cc5f949bb8fce25bc3e049b7863e0c741ab8390928716e465348e78aaa35dc1108df90b661a4a45ac7eb0f2e07743ec45158a2a22d2364c5b30cbf176c20383d68a2b24ac36b43d784162e6a029c40700a61a4c31688e70a2a385c40e88050cbe389c364848b07ae20ea364c5db073e0f8c1f382fb05ee1b243aecb770dcb10fc67b84388d93209c70f85db12861d743728ac10d91197e0298515100a207447386930bb615546bb89150c1234044db848b0cbe30f4420465f9c2e387c1eb865f0ff21e9475a8788936f18b41cf83e719be263c64b451580a61a4c28a48e780a6347434989270a2a207440288e71d8a38a4245883b1c2e08bc41c8451145e1dd43c18ae30ba21962473c20b14d514562ed85b515f5014e31685db073e16cc02989ab080e014c31685db073e14544db8e1f11ce122c259807107d20bc44dd8827168320ec57cc22f0cbe1e243a38cff105d26ee70f883b0cbe1e2437187470aaa233c402822f0a4e1fcc3cf8e970f99239e1cf83e71d8e2ddc038843f11ce006c67b49b78a2a014c2d9839f192626ec4db858507be20ec257848b001216cc1cf8c930bb62be4587860503423a8c18c835f18d12c3e18e82c916792be62d9860f0a723a4c4174a7f9d2620924dbc5b3073e26dc64949bb8b660e7c64985db0416268c5bf89b79c0e0b3400149a3831a0a3c6774983936e242a28ac0530a2a20ec76287f5104e08bc3f1882f0de61ee2364c6c90fc61e343f987c316e61eb23c6c1d303b61ea23aece1f0bb6074441d86c98fc61fd413983e700b206dc11789ba8a2b16cc1f0c2210aaa37e2161c645047906ce0e981b280a718b42ed83e100a616b4276840700061d7416180a910061ffc3f587c5101629fc11885d10c3a122c25784b30cb2007c3c4878d0dde1a9428a86c9191914562ed862d015208c425787c50f2e16cc2a885150c121f64321827318ce2a9419a82410ace1942483cd4d114123ce08a85168a2b02a41cf820b00da160c017828f0522015c2378e428587014c27685ad07c218b42ed8003015208c425784b3003e145436482c30ebb176c31684ed073e000c0548231095e16b4031802f14c6153c586808d0c86319c5198cf315f11b26054862d073e3b14036828f005e08e406380568a2b176c316805309da0e7c00180a9046212bc24585ad07c216cc2a88a5f0c12074410582210c86319c61485148c87191445045159c3e02a431686510482097c02b802f00b214543ea87fb10461fa43d38cc50d9201ea28ac65f0f12190c28a465f8cbe283c74246438dc61bbc4d189068a2b1f043f08793141e23cc4c14231873e0f8c1f3898f06f610fa029c40700a616cc1cf8c930bb60f8411882c384461d72118c0530c5a0f842d9839f1926176c6af81910586122c257823108de240423683910006153c16f8d1884630e7c2ed8d5f0322000c2d98c9307c218b41188901014210f45198ae70a7220ec3f18515105e1f3c37887b88a2b3a4c3f942318b6618b428a82310ca20cbc6a642c38bb60e7c00185b307c63b1c16182cb15ce10d42368d4d161e18145a0405387c2101c02945158a2619441718d4c822311bc4408901022a1452029c551073e176c6af81910b66324c3168a5f0c12000c11080531d8e) (ReplayFast.packedGroup 6 0x1c4c00148d9815e177c3b8857f179d10ee4a2846908ce12c405786290876178c34ec2930ce21a5c6a889ee887702bc46c8bb5108625142348e1708820e6441c869d1b7e345c141843b1c291a761f7869c976b12c450248d9928a12c41cc841507a200fc61388d9015e12c44a28469082a32145da87710b3e0bd25dac38306f22ed2642c0af128a11a425885870bc21dc246cc4b1128a309c23480af0c520a5461585e311b206340b78e6c985725142208469015e210c70b8839196a1cf448b85ef09ea3212613c46908ce02bc31485df0ee215fc6158d44928b0e6431484b10872029c0578c270b2616f43b8843506fe166c63e8d450b0e339c27c86710d2e09444a24d459066007a613c3990c5212c421c80a118fa391437c4349970e2e4c69a434386920d0c2604bb5862e0c640038556966b177c60746f987320f2c61386f882d7178c59a404f8d0618a41cc845f086a236c14180a9176a19cc6fa867106fe164c2c383cb07a605ac2088237049e013a34ec69d0bd910ee3b288f90875348e1cc8e448557063415589ee9a331dec67fc9170be133de10a8d2e972316f45c8864c939f186453847bd90561f4c4e787bc994f02943724c8f9ac617c2522c67b1489318647d85ec985b13bc647801e98573adc14b80a71c4a1a5a543ca870ec930860928dce97b320dc41387cf139e1ee25e7c3990e2638b41cc83cb08ce000c1c882f9062d2e3e302811f171e15aa5d9c1250a612dce0c48b72815f0e6405784b114e52cd614c86769623079c3c740af8bae18a425883fd1ad21d7417b80af00052c1e3f187cf0c322126122841c818b105c11340c1821e030406283ce8123105c1cc8c5f0096086404884170b6e0864424811f0c1d2b9e2098914925f16dc4974aa3842e36c2153cb8f054d2a862db839908d200ac3268b8f185a0f4a497c4130aaa182225ac629096a24ba518c28b0b8d22ee2db854f1175013e610804e927b176459a47698b7224f2395c12704161bd452444d18b661a1430444b7886e0b2c64b442f8aba144c70b41a180a617643168191034212dc14b8eb7173a2ecc33c80a7052e12dc00d862d047e0624395823a8343064425881a0860708643b441a1834210bc2688302885f014c316819110660e9c0548c7d003e10fc2bf832d146210ba419c2951a290c0e0c8862d00a6176466b800306061d4468a801e860715fc181852c83432f640c8c62d00a606440d084ef1066029c076850c946b13ac2d585970bb20bfc2038b0f07d2183c042c085001120ce02985491065287637781b2937722045514925853a08fa44dc89b18cd20ce02982ff00a606842778191095e20cc495855b0a61241e30b89250cb122c61978e24910b1fe413987e68c030e041c2852c89a3152402941a180a615240d080530bb2338426880190ea2345c6c744d183422c1c0c844cb89a2135430442318996133c30441a1895e06460c88053034216ac118871319ad08c602983071d390686029862d137622140c881a10bb2241c2a1856b023e323c00188b10152014c31685d90c0208c2483c19100a618b44dd88850bb210dc21f80a9120d26ee442819100a61c4c483cd8f1d3922a62da85188f9316d457341a18b660682389c62d01521c4c63e472b954628d4375c01115410d8e3f787dd185e1f220c8c62d00a606442d584ef000602a463e843f06a60d8c217c489019622821b1c62d032216ac02984ef000602a421f8c7d06a6241a119c21f0ed10646119801d085e014c2ec836304fa06441bf843706f62f3a0c8c42f0466221402985d9032218b421a843f182a02840548015000633dc171830305a50d8e02985d9085e08cc0c8862d110a22a400e801b053a0c542da8cf7015231f455186ea8323221431681911abe0d8c00142338c5a08cc2d58c2b18c202a4389c7130e55220e3eb87e7165226ea119c42f13a62214029842f0ab608cc05380a91256363c588423380a618b4454842f1106156c119843f08720d4c55183350dd60b2c67f8ca6910708cc21780530bb21d446708885014e18b402988a91d6210fc165887e8ea3325c49588ab0a5d08ce029823309de3184236872b000508ce217823300a5156e0b88588874b18742ad8751143908ce2ec8191110617640c883a50b6618b46af8315046610fc00182cb194e05c467fc16d162106461d381911abd0e9631685d900060e946af8233087e0b2c6704cf79856014c442800319e2323e18188649857335c02948a9831222a2529c21d024a05f40a848ff8d0e23fa2fac5b30d0e3322217c053073e10bc68b8cd7191e18b46788cff0006363c1698353185510be0298cff073e10bc18384071ad910be236842f0e56335a217c46d0b660e7c31685d914a61cac43f8cf71b1e17d42174cff8c5a31f467f8cef000533fe316839f18fa10e42ec8cd719ee363c6b6860119c133de18a8d8f1c3933be00e801b074a38c421a4ce18a6614b40b78588996f17642a581250a65318602984ef18c110c617c8d22885f2204217843105a5329e2c48bce98c331f400144318862318264bc53319ba14b2647c62d00a617642da84eb0a860e7c64785b10322000c6c785330a5a2bec691812506fe162221bc37f06f614b21a8c62d06a2028448085130ca20ba46a64351886e28d41a88de08c6f385c31b8a0b9416209a457c219115d))) (q (q (ReplayFast.packedGroup 6 0x2722156c4af0bca0ab2015c48b009e00ac41d8837100a1fd43f1861d0df6077c3c4891715fe127440e42ad85fe3382015c49d0c5a0e640278695106e20e43fa87e303be11a42de802b172219343e781978482065a027c43b009d03460ee87a28153151c5ae404f8152013c06884a10c520ab20b5c5e31b9902a6027816b014e007c05484b51af212c225ac0d1094218a425a44c78f5a07e43ca42ad873e2a5c456850f003e22ac1bf82ad119210fc202829316ed12d6149845d06fe0e0c71e8c04809f18a406884a1009e0d4654b81711159013e027883682d717841cf80d1094218a421c884b09b60f8a027c4b5053218a406884a102d605bc62e85751a2a24842f0839f009e19ec4f78241107220143d083f506a230dc50c8b650f9d12d606886830cf61284314883300320a5436d84b105e220e437f85750bc20e7c3fa882f0fc612d44218c3702221fd402788050bc20e7c06884a10f9e09145b287a1080a312a25ac5cb0a3e232c42c44b18bc20e7c06884a1119226c41f144898c3218ca1bdc24f1ce5034602780d100a612c41cf893c81a3034441b43138a52302a161c0a70dc904be18587e681a3013c09783130bc20e7c258862901a20a4c22e86db16f60dfc1c18435087e0f8c05083ef09120d74161886706f50b0e22e857516e90346068804f025e0c4c1cf84b10c520b0c14186ff0db60dfc61b8435087e0284244835d13490b0e258839f0bc2034425a83e307de232402c812f062618a46cc804f04e20b0c2e187cf108e17c43b2876311f221d418587e70c32220a161c5e1073e12c43148c8d06620b0a068c313003617841cf84b10c5212d406882830db61d0a068c4b1073e12d4314804f025e33c418980d10b2e219416140d189620e7c2f084b501a20c4c00d8629098d12d60978313073e0e0c18084b50dfd0346314804f073e04bc2588cf10626006c0688b7b185a12d614182c38962013c314800318fa305473389bb114104be2588313025e16ec161837b8bc20e7c314845d031a0dfc4e242c3825e16ec18985e10962006c1cf889505861d0c3218c7c858717841cf862907060dec64686fe825f12c409783130bc20e7c314829308ba19c41bf84350c8a27ba097c2c30626006c2f0839f096218a425a82fb11921d0c5bb8c7d135610fc31f837f025d12d6189840912f10b0e18980d10c522dec183857f11920b0c48981c30c8d0b0e2588313060e232425a862900361e6c0388b7712ca0b0c63e479b873e1784183840907c50ef616a83bc885b10b43cb83f10f351c4e0338bb68a1f0e7c31480e901ca212c464431381a22ecc37f850f0b0e12c4068839f0e262ecc3148a87003e029c189843897670a5c00f450f896203442f0801f014e18a4338839f0a1d2dd62e588431d0217b25a6ce17108631843184a9f8fc607643e74a878bbe3662526c03d148b170c5264a338b962faa4e2c5b1087e02a461b4741824e373a366c875185d0cb641b832d104d143e21c864504750346068843b89620e7c027893d00a50aae0008a4481a320dc06882950032007425886290bc21bfc3388cdd0d2e0aac14a85e1073e18a425886db153d0d463148843104e2a1c2f641118b86143a068c295096203440c6843b1a2e1d02068c0d1146612c41a886291066271414a85cb003a211c40e83f10be21dac3a4839f0dfe1c4c2ba86cd186e044429046cd852a1bfc2ba84b10c5220cc421852081a328cc25883510c5220cc4e282950032007440d87f30f9a03442f086ff07e217c466e876d0d9a2d340c681cf00b201a403d879e969b00741cf8713153f00640018a4585ee1d0a519c04f100928ae0038eaa90f3091443c484d83be21324e2c2950c5219f412a86710b4610ea088c82f0a7e04443dc474184be09743a0800286a3062412d843a822316ec2a9811106a10f762f183dc928b07ac68c896e91b715345d948d98f6a17ba46ac0071849212e46a843e879b10545ba43358b8a32b2196c5410f710bd66238d348217212c42387d081730a646e140af9c92342c3c8404f815e0e6431482f508be128420688db169a291421a856b009e28cc08f801b071a0dec26f84e1063e1a0c05c810b09fa001c70b8bd8809f0bd422f84a1081a18a41cc8435079a236c4e285c5164e0cd4018859b015e2d34053832d009e210c5778837108e007c27c82411ca61f3a19ac38d06f62362196c6290942236c053840d08be0e641e689c50b8a2c9c21a8833185a0cb419a838d05fa2366270808706310cb6250862910660cb400f48d586f628aa3b8cb9f01ca19da34ec21b153d0bd631482f509621a7416e8d231a7e384c5b9469d8c520bd40c4869d1a7e095c5f288d909620e643db801e8d3b0bd42e28b48887718a45f242f5815e10ec34e82f5106d1a762e083990c52178c0c682931be616c217ac4b1087618a42e082eb07320fec1e8869d05ea02a401f843f19e60dec18b83190aa6002234ec43b05d617041cc83fb07a200c425886290d3a34fc38987e30f9e076461b85190df314e446a85ee85eb0bac61b82f4887702bc21d88368d3b0e6421c8c7d01421be221dc4b1015e18a44a2846708d210ec2c9869d0c5212c44a2843b015e11a42c987710b362364615857f1a892366314829717c510ee258894508d210ec1df856b023e236416e8399176a1edc6424bb5803a) (ReplayFast.packedGroup 6 0x161613981d30b091d7e2bc875e950f181426a831e943b16f423983ce94271a4c30449f787a20d7451c42c789de2adc45f423b88020bfc1f54235847616a411a416f8bca0bfc59e8b0f058e2574299886902de2d6a4e2c1df15fd26ee0c38d2e936317941ef80eb192d26ae2f2840705fe152457e8b530b2e16644d4c601192e03ac6f5497f872a25e6221848f0e31259e1208be880d7061c4b28d8f00d5254610b836692670bfc4e18b3706f23382497cd210a65194e3298305024e317400145a18b4616842e1804d187d24861ae81ab1cb20f2424049138bba1da22b6c68b083215b247ec8fd0bdd23ce1cd85c105ca0f4c623851a919b170458a48cb841e36c2464c62b086522e6207869a914318ac11e4895801e1212441c23d046e03945ed48678fb609cc3f648458ff2111c3f5412b82561c02383c49f071a137a056c617145e18d41a080ad177d1b4e37d8273143a1e2231dc62d12cd01ae07583e280530ff42ed85b7108a19e434285550c1e37ec105806b00520bac2aa88451892290432088f280530ff42ed85b70aaa233c6fd8845072e00a462483d11b7e18ec00080250e0d00a62db85551bf6176c1fe88cf108a19e434282dd05ce00a445b891d05f61b4c25e81cd01ce1b663138d4d10fe08e2369c3fd072e2bdc369402987fa176c2db85550c1e082c4678dfb00522d142348b2f01d61b62014c5b70aaa37ec2ed83fd0c1e082c422886705ba000c2ed83970b6e32a4014863b0e0d219e33c86850d0e0ff41cb85b701d61b6403884bd079e0074322863b053a284a0d9ce870fea1f3c0d987e290cb110462448479c220052369cb4508d2189436948458bb624ba035cc35117e2814010806b168a12f4561838502823612419c1190029208609388b8902b0fbc1cb83ca8fd32a0c40a8821088620223cdc4a51af51b6e31386da8e87189c2d986850db7192c324825d147d1616122897e89b3166c2cb854b0e550ee631389f686e705540a9817f02410a1e27589330ca60a1c45543578b5a16bc169400d8812003202fc5951845003602f821b000e025401e800d19f20faa006c05f000e086c04a804b006225440068ac307020ddc29c854d0aaa190c18c82d5106e201440e83f107720e54409400d80be001c10d8095007a33e4003821b00be1a7407f8951012a00f43cd800d000e086c02f809501eb00f4001400d803e0e842c28bb11bd60fa42f085db097a00340ab831b01e9053e01e8cf880bf086c003840900be0d5c2aa864300c601a4033879b0db609942df800305ee0e840a783b10e8606942cf8113002a0b6c1b98318829f102402f83570aaa190c73f879b0db6018c00182f707421fa4132806700d2001c0a7801f097a05f43448bf8829f00741bb81310632053c26c47e984ca19f464e862313fe2a64253876786c2120236dc6db06ae154c031856b000610243cd806900be0d5c2aa8643000e0bdc1d0876706e60c6416d8263002a044c0a78a0102611e6e10d8047020a2a3a1b9c31105a60d3c1b983368ecf0e8417b806700d2017c1ab85550c86102400385970b3e16b416482ab06320ddc00f892b0516053c25e838f1bc51b6e1ab855500be019c03186430812001c36d800305ee0e8418c876700220d3c05582d30b4a21ba3b3c40904361d9c54781050c7d1d9e10d804700fa1e6a36dc06304361b6c03e81050c7e0b6c00146db8812086c54780470f360b6c55b4643809e00321abc3570812334c321435780be102410d8007008e01f455b835705ee0c721abcab705b6098c00a817f0db5017e204821b000e15343b3805f003e0bf4321831f063a012c55b837905be2c3c496405f8a9a086c003840900be03a407f8003151e0be4023831f063a0d5c3cdc263108a00523b3c12502fa055237fc13b0a651b964d484f08db7191c0aa82b7038604c2323c01d003205f40aa892b056d190e10d8007151e0c7c18e810506ae18fe1318dd1002918ce2048a8e8c5316a42d28a49024e1bd22bcc54f082634a2287c395102d136e23b8b92883b064410b87d50bb6202c10587e904421e9c01a821d0ff6074440b84db104613444208d1f048a111c20e44db90160e54258c7d51b561e9a250c189034e31540268d1a889f1bbc0d6443b89d61dca1c5c2730ece2162015c02b106d0b5e178852680570b5c01588390fc63a8440e838b100a0fc421d87630be207640f187cf14b21ee221dcea1009e20ec30e848b1c761e0c32e825504e216ec312804f194a113c6f8438b80560b5c41c804f107618743f1848b08d20e2c3e781d909421e2448b843b0be1128675085bb0c4a013c71d865d04aa37c4138844f95822402156c04f05590e2e234862504ca0e2c43884ed0a062754001438b88d21894132838b10e20bb417285111c82000a21dc3ef16850b5e41b88390916013c24e82d71086113c41d882f103a201421d8a0e889f210c245804f073211a441d87e3045e18742588b3e85af00ac245804f1c76128441d87e3104e2074402861d07e20b5c29c85410f7212cc25782ff003e05f409288db0aea19643c489170be207440f28155000e1e8216bc80507e2013c41d87e3091627243b287630eda1e0c39a861d0cb215e45468863123e113c16b44b599fe1e22258c1e503b21e846e987ce894316f423483990bca0bfc1fd8b49168a0b7455c443b919a)) (q (ReplayFast.packedGroup 6 0x1ddc05f80148087010c0014665923a37fc010c3d1004236fa31cc1890ab72ddc11e44d79a3a3a32266ca79047d0cce1aa859d0b520ccc2668337003a04b46a444cd8c72013c029868c866718e4199804f00a61a42199c63906aa16742d485a7066e0ccc00e837d025a071c33283e3080e1a4223ac5dd030e080462c801901d204b44dc442d94ae0432186c2dd062d040e254810285df13bc18282bd9ada1294154cdeb136235b20c5c4711b1901160228002829301041f78d3b0cd101c62e2804d08ea0f3a020c85b008101ae3d083f51009010609e85e505fe0fbc1f48d6d091603ac24e84a5094e010400f8cd700e201ac5e781490a7215d42ad8e6503a220dc2f787630f06062c1fa830d1015062e3d387990c3e2cfa09ec42d100d010641b813d0a9a17941f782ff07d201b455e853900020104013818b0bde1d943b188f90f060aa415e859504790af62f283e900da38ec0048d6d01d60004010818b182e122c5a881ab04520474009815905de0c641bb839109aa135c26682bd0c9e09c468f865d10750aa62f28d6d07d203ac60b82a90b2a2d4412782288553090415485bf1a3e3a52154cb5104520aa4437413d87de0bfc2f28d6d07d203ac00080270316305c5e78b3d0b4a0024615813d14c930ae00082ff0bca0fbc6b683e901d6305c59e8009179e16942cb8027031631dc0a08a659b0a0e146c0855b047d01062f283ef05fe0fa4013802100da35b40758c17008230ac5e7854d001208a455181a314ca314a615c5a5113e096c2b54c1789d615145e74041800217941f782ff07d235b407580410012305c2a28aa3185629961af8a64985700840c58e390b7e15aa60bcbcf09d62cf25e7c601192d01060c5820f008215ac1cec547073901ae0358c34908f123c3ff46ff8b26168c0d24145828a1bfa380c281046d04fe296813f0a6d01060068040824b363c60b8847125501062df8265041e30ac092818b129e06940208161002a0d84664463f8a5e1c042c441259856099410781251bce017c49c8361148e18fa092cc2b024a01446cb8bcf0a8e291a5e7c265041e24e42d285a900be34bc5e74c2b8a9a30aa61ac5e50b5e363c1f44c2b8bca30aa616c1e50f4130ae33e8c2b0b5a061c0c58ddd1b1e338400d86010e6d30ae132820f0c72049451bcb81129d211e0768a36873b13ac6974125824a05441af835506c20e744238002873b1714022839d07a5211e277839b185505461078abf04c6211a092c54d0b46062c2d680030b5e083c16e89fb02a215bc0b0812482a30d5461641258ade05fc0a8812505f227cc29684370b12013c19b4c2d831616bc2d680031857363c1694a038b4616bc2d6804f0cfa0cdc55d8a028d3b042420d869c984f202c2238816984b1a2446b82ba918b1a044624c1b848a1d82518c6831461306625c84bb05fe236c00f4c0b83fe2b625f5c5a70b2a0f2c1e782e7009a00525a0c40d162d2cc62138786943b2adc1f349d58fe614fc3d649ad87ce018c6c7498f882228724accd3f1ba506660658484807306640ca80b300711b0610a80070aa6170c08b8cf71d562564303c18b1d3503860038aed00d226b40708cec8bef11cc32644dd84821b043bf8be887ab189c36d890108f2097c326419f8b6e153c3af82eb0af222ec626832109ba2cc41ea85ab033d142633f8af089431e846bb87b88773100c26843a386be0f2a04fc09f0bed0646359883a813f2f8c12d81891bee0024284819109422fac34285b30bb60e8c6af83b9013e008c48081a717da328c30286070a0a12041ac8320877306241dc45f783122f8c12d86270bee263c0c88beb0d0a062412d86270b663064009800f09020d222fbc5f709420e8c2ed819117d619e434386850312096c313804507fa00a40e68c9b053a08f400e802718d51c8e10081a68a1312845f5818904b616cc1ce804513aa069c08c860714820f3a0c8c4a117d619e40c88c2318fa319c57b85088bef12840c4825b0c4e1c8c011877d183112865f1818904b616cc6058ca3094217dc5a081a7179f291c0284b418bee12846058ca30312096c10b8aa3148e369a551c161023917de2fb825b031212845f18627131d17de12d81891816328c5f586270b66069c5f685f70a06000c1d085b089432fac5518c0b1946096c31385b3168212841af8c489683062411e8607072e0f2c1e7835f0a692a8e6058ca317d619e4343868517c6062412d86270b66004c00785691546128462d823d179e002410086050c0e17dc0538b7707320a746af801d19ae26dc70f8827123a0bc42458b4098172fac33c818904b6189c6118c1a97d7096c31385b30c9a302c5f5804f184711a40c84c0b84b6189c54c85b30c9a0d845d981891816005444f80231a6d302e00780c918312fae12d86270b6619340c48c1a97c7062412d85b3043231140d381a1008e00f45e7c18904b6189c6aa8c5a976f0ff417f8549140a2ed656189b69767096c3138a990c9a240405f889e972316dc6fd4351894e0d425bac26b15312d9622c8b5d8ac628ba126c199032a02cc126493f806a318a1b6c93f0af60db232bc53f0a3a195c7314b4589e2303a26dc67b132a136c3254b438eca172c2134b378026046a519c5ed0eca0e545194b1592ea17c2587c61d1519234e221839511a52b06204869c950f3ab42a78a870c11) (ReplayFast.packedGroup 6 0x1f8a07ec04f102629d43bd871b0e561b8c30d84450bae155425f81930c1e18442cb85b70d0220143fa8e97072a1e840038751160e00c435f8ba1013217f407e8d8112591d462cc84bf01c11cae20f84130f422e344024535873234fc1e583cf16260b9c29a46018b6e104c5134577903615dc41145cf8aaa173a24dca0f0936242a2e7c6f100ae013c2e785308047008c00145cf80ae117c20785b70bb612746fd88cf165d14c61fe85db0b6e2bcc307821d0d25126e24582f11ad10bf62d68a1f19ad029602b83fd00ae10dc2a585d90b6e1bc4027878d17aa182410e80a50b4a1a4c161c8b91646117c24d40a580ae02941cc8c5c828318b416140a580ae16dc5ea821d0de2152c2ec86090732013c2e78141014a085a0a0c2fd0a62050418f838d0d25029600f8cd70b5a1694052879901da08fa21bc5b7082e08845ea43a78b2e166410b405780ae014c2a5839f13620c9e2cb821798ba24b2090c20b09b20d9a02bc057064e0e9c0298121093a21a2090c6f100a6013c086c6931355015e19383a700a6152c21b856d0c02015c529801f096624f202bc21d042e014c2a585d91a720484007805706ce165c6838751021a0ada300c327074e014c257893c886f08740be84370b2e0d9a21bc32700a6152c39584370b2a0d9a21bc5d90f52007c5818601086d1ea625987988e57152c0c7872a886f10dc57d4799874e000400d8ca6864f013c029800319ae152c2ec8d8f0e7e32dc2998127064d1e4e10584d917a9085e10b893a81bf0b0415c80df18391e362ec8c4e8de31bc40d0473f860a2572369c5d30da51bc63128469073216cc1fe8e2f0795148639f804f0c3a20ea213c04f184606842d982a70c9a105c6a6889b1541097e5c58a410ad2310a013c18d052605ac3378385173e34cc4f7823f04be009c05541b18baa1fd43e788130f721e3421386f10dda1d1441d81b10a42188c33c89d68eaf129c45641ed83da1e54588879083db1d5c0f681e90f591d5e3e181f30f511cfe310881289631874409848f1c9901ee2d985511bf601ec098c3a10002176c1b3840705ee082c1f183e901d630a203dc6c900f61cfc2588655175e01ec2d983670282176c2a883b90d9237ec2038b5105f600a439f80530262000c00c8de9097a2ddc40344b18b661cfc3648951096201ec01480530aa237ec2ed87570cf2188c0988baf1d511d5e70f880b102e1e9c28787d50886295a38fc48f01f2324203dc0290e7e014c2ed87570b6615446fd83b90b1a000c5c586790e3e12c403d87eb116a1f643fe880b0c421e4c4df471f80da266a258c5db0aa20ee440e407b8052014c04f87cf00f6204c01480530b66110c5c684b10f2a123c4fc407b8cf200a402987170f0601ec3cc87a70f3e1b3e2478a0e80f71c7c36787170f0619e404f802900a6239c3f68811102e01ec5f980591336219a473c5b308861884258848f11cd2e2e3138d4a896300a433c84b0883b16cc475867908392b7e3cf881110362e2c3e649318c4e19e44984327864e162400d87368e7f13ac17f8adf10b63172193cac70e7d0c961938324856716cc20782b30c19318623b88d6908f211c3fe402f805e000a287c50f10153176203854905fe24f461fc385055130d62ed840715fa152417f86930cce183c1f58db91b02019c11149a58c56175c3408c9e8cd7000c00f866b05be2692540c61b11f21c8431a84250482026c11a469186c2311c3484a3b8f5207c43c78acb159207447374061831a0adc540800f046a08dc2ce862d147635c403080aa950306346b98a81038d30ae2f3812c925f042420d84e88a5b24bc2964c0184ca2996344864e8ecf19343b3864a84db09b45324bb9880614225a8cbb5136e0f8c1f5801b1a4d2656203854f13860bfc5928379136d12b6256826b04da24044ca44ad8c4619ec2564b3d808e2cf24caca3f13292cf60ff81a69243248432844ad953219342b48a3e895712ac25647538c461d4a58cc6230cfe177454b8403094e0a6c3068bb9037622ac1f547578d0e1d5a562c833034929e610c8d6e83030aec1608169030126c62a58dfa895b12b400f49a18a0a0f4a4bec85b0875203620c8692900f176c203885b07cd1f1e3bd89170bdd1f061018908833b16ac2cb8c53033a0f3c1ae83d0883b1074014880a883b15541d4886f080e10723c9c6850cf21ffc247880a8e5f1c6410b87ce8e3334041b346cb9a022c6468081a10fea1b2c24789510f8d1b2e68081a112a2176c68087c70c3e1b2c39787830df6197c3e0458d834211fc04f858d0f9d1b2e63789a10f21163640e88050bb6068423f89b10cf2201c04f84410f2612c43ed897d0fda1e6440683f301f2163c2c684c30e661cbc365878300f61c6432e8059031a082c600497d8342110423f809f0b66201c4d888050f2619e425887db072a187c473897d0f2a27e61ca861f0bb6101c1b383d703a226fc4fc48e78bb61c5c3c1840707ae1fd438cc6fb0e3112c63fd88170f4e0e540f484b08fb7123c4094793834211fc4d88679100e239a14ec7210f061aca072c23d046e039414e47198fb61f043c983950e312996523864a901b1f1c3f6880d0e321e62498c931113224c474785c71589295e31089b29363068423f85b311d7176c2aa88ea90df16cc1b34807834211fc2d98b188eef123c68446918472))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55c5d7813b18d104d60ea853d1399043e01e8039102612fc02980910f9e14840874091873216dc10f89590122012c130814a821f00f410f84bf0072204c029875f104e013c41d806d105e01cc08785cf0f71043e3c387450dda1b540ea853d026e0db406b86a8807300f425f882f00e6043c3f182210322114c01e821f0072298c4134039807a1a1c41c8221043e107c03984bf105e043c3f18191145220ec30f829f00da0c3c3dc81d50a7a04d448f88f90dc20ebc5e38038826b14f436a86ed0e8a1e1c09a80d706da05da187c4bf105e00f410f8073021e1f8c1108367032301b42ca859b0b6a16cc2db88271072201430d8395088e279435f8b630daa1e1c392877b0aca2fa462882410d621aac00281370f7212842b686810322207209bc1d50a7a04da150c24f0d8639ac6c382c08443176c01e821f083e3404514883b0f9e043c21084bf0c1e2e9429c81e789622072087c03d01e3087c2ee8bf6807b01b420f84bf0fea043c01e80f10fc617741eb8d651a0220140298245102606c630d839517322fa2078c03d04421c64078810f0362204c30d87f5048a2f720d8c03d1aee043c31787f500da107c25f804f00a620ec0f3869281e300f46bb810f0c5e1fd4036841f097e03c441d86930362204c02981e78b6e13f434d87cf006216120d8c10f007a15542238b91100903c6027867f1026111440e403d821e079c027862b102600f413880f1088a207433f8a9681e31ee408787f503621f8c01e827103ce013c409861b0c56175c03680f10f9e06241508805072a2e6453b8be881e3076c461403d821e06c43f187f500da00f43e782450b9100f608781e7009e204c30d85d703621f8c3dc87f500da107c25f882f0b7208640c488af0c1e207429c844501e2314c0d38a79007903c60c4804f00220cf40788241034e00f601e8d5281e3076c31a877b0f021d1c352851d0a460a8c1b780f0854316e410c81891a82012c3c241e78f7206c43f187f503b6043c036883b1d0e079c2a782a112861f3a150c44f185d079e0d8883b0f7212fc41787e30fea209c11786f2836312fc762410f9072162c41c810f0d0a207433c883b0de2204c247861f0b660f843dc87f503ce176c036841f036201a41068ccb031a02540e48df9104e20141388539075e1e1c32e41b190761f8c74389bd156902561cb85db00d208340c68857012a0c3c6fc410f907216cc1f087b90fea079c0c985db00da107c25f882f15ae18343048b0d0fc614e441386270542109c16a881303620e4c1ca8805139a34f43a280810a460bc447640978c3e2b4204ac1c9012e025442a8049021d172666286cd0dbd04960e981248b172f8c3e74509883e152430844bf90b6072e2a48b05042e018e0318cd6831f09040cd4125835a091434f40fd8a9226ac49685090cf230d2042c5d910b608342058aed10ae0c1c07e80ed010a16b40e540fd8b06363a042c40b10ae0c1c57680ed039622ac0c7812480db172c41b85c9010a20ec2e885d3105e1f8c2a4840705fe1d8445b839700da335c10b40858b9620dc042882f0baa1f8c20380fd097e18143e78913124e153c33c8e1681fb172c41b8085105e101c2ea87e30bfa17241cb80fd0cfe129c5dc8adb124e199207ec085105e172c41b85fd0b9217543f1840707ae1ee40278813103a03f449388c10f9e1fd41d388390c46009a1d3c445074d03f640e8085105e172c41b85fd0b9217543f1840707ae1ee402788130cf220e407e854f104e3acc70b8a74874f162c6e540fd903a013c40985cb106e19e441c84450d021fd4042882f0bfa17242ea87e3080e0f5c3dc858b0ed2372c3e740858caa172c41b8549010a0e9c2038bb9083a1e3440e88390f9e216c07e86050cd2385a1d3c5cb106e15241d340858b9620dc2a483a70b9620dc2a4879308261de42848bb7010a22fa3c9c5cb0ea220da3b0c5cb106e17442e98799105e1e4c3f146058326172c41b85c90b16201425f86050cf21a0433f88391cea1fd440e824512de1b9c3bd87a10dc61d8450d85b51a1e30d459247618b9620dc2e485fd18de1d843dc4605809e204c2e58837080e17244d5882f0bfa1754304860d0fc6153c0e88ad70f42234c40e8b191c2d12fe2e58837080e172425f89ab0bfa182447585390a9e1f543dc44bf8b9620dc33c86810cfe1ea441c87f5103a1dec37187ed0f72306c2e588370cfe101c2e487cf097e0804626860504321f8c5a885d505fe20ba25fc04f1026172c41b8a63097d1fb62e5883701fa1cba3eac827100a04cc3cc883b0faa282c3d447d58b9620dc2e48407135620bc2fe85d50c1a1f8c100820d0f9e25ac3d047a98b9620dc2c586790cfe20e473a86308f33172c41b85d1105e1d462a4872b946a216c10b471789ea209a25fc8271a02162c2eb8805097e207422184070c1e183429c8679141a20e225fc5d70cfe2fd2113c2270aaa12fa113c805107608841138813091e0e542aa83670b2e166410b8993105d089e2ed840b044e173a25fc4bf0bb61cac3a88bfd1cea20e43d0880510760d9c2cb85950b32166c10b882f00a617444098b8d072a1c5c38d87830e121dec4b386b28ea320143d087f50dce21bc41c472b907612fc110821d0f421fd42988805034225fc4094531805214c207ec04f102629d43bd86e301fa087410587f51712) (ReplayFast.packedGroup 6 0xace3d486b917962db20d9c2b3036620e2159c5dd046300e43428627056506ce4138521089e103c2db8b610fea07a450d898d0ef61cf437184fb05aa06cc53e83d0836701b41c986be80eb064c01c81a10c5a16dc16182310dde06842db804f107601b41cc862d0fea09140c9862f021e113c1a683150fc606cc743807515ea1bea1a6c81d0c5e013c349883b0342043c3fa844f007216b41df845700620d3427e87e2877f06842db8399032600e4593863507fa0f442cf85b7077e182430684ff171d18d60c98039164e06842db839907a60b2470944578b5a06842db83990c5a36243168245088225bc11f878104e233921a6c62d048a064c593823f04e20a441478aa5003e1c0c5cb88f9179908c60d085b7009e20ec03683990c5a1fd422781e9032600e43bd8789035a09c413a8e87062a06341188b85117108c63fa82450c5e043c31a886b069a20ec40e845710f632bc41784eb143500861fe862f00420bac1cb83fd0bb60f9c2da83cb121e153c3078231090a004c1b083590a2e051c08d4021872e16d41758020835306a408c85c1120a0f440d382e51bb906a62e081a911ce068a1bac2eb0a9e104c1ba48eb808a0f3a181c5b906051c8e0c3872291cf16b44798ddc91a7290413585c508fa2904480811911a606ac2d68ddd05ca146a469ca41023211f448085c50792234a2d0c5c50c4e097c0c485a1148211a43208119124206ac469c6a90a3516860c486270b8a097c69d8ca31202159c34a804d0b4206f44d08c0e919f004c2b38cb8915b1794582840900ce305c6b642958bc222b43378295158d1c9e6328726919b204c2278b8d0f9d23062ea8b62917b13b46e348bb99320f62432c4e510ca1e1a45ac0bb0fa919fe30b827315c621aa30accd107cd100e028887e86a3100c253835105f6216c4ff43518c2a152433f88b5173e007c3158350916b175c33f88af8c56264433682950955126e43287870e8a126a432c91f11f213cc31882d510c922ae02c88bc914f18b4589489b84ea2a2a186c2f70619225e2528d0c912717a42548cda910f07fc619488597de18d208fc11f16450f3617b82dd079921be2268a90854b1294502417582ea0a92436c5ff0391219e2f38dc7038613bc29b4855814e293a40dc5e510b60fa2031c5e510b637ac1f1806700c62f3a403c0ab17e232ea3fec18712ed1fb658f80aa8fd3093c12c81fb04fa242411a87d59c6a038c02847b78a8e190a0ecc8930be1035e0ec80d68f53126413a865c8f3709145f447998b9617c43c9c0d30ec91e362cb892d05fe166461f8cd48b1f0bfc2cc85970b1d052e0a585f08f0b320c2f747778d0a251a3b8c5490bb2276c4da43278bb2101c4d582ff0d162d44004821d10b60c9c5ea47618b6e103c47a471989de0112379cd03039d067e2db840f033e05ba376c5b7082626d236ac2ff073e12746b6437586420c741ba82eb1d460e4459b85168d9b15e445d46c387fa2982358c9bb148a1aa62768044857f042410282be8d3f37740d544d590b632ec2c5812316b505be20385db122a002457e89c30a920bfc489831d16a205bc26a83971d391a6e2a085ec8ce70a2410182b88cd7216c43446698952019c11d46658436377a019c033133d18de6448b650d5a2f145e588a6881731c443d40858b6e166c2cc820d010a102c0348ad900a6221c576838101da12f224ac495019e130a143c547050e31fa070c2090812038230ac897177118462778ab68c0b169c2d285fd87f635d22e4c5a70b4a0bfc2c7c4010579028e1e780a3007d162e2028aec8b0b26b46b645838cf2188c5e045738c5e18da291c5d5194114367058af889cb185c2724027809e009a1d6c06d0759135e32a84d686db17441b644fd8ba616121c5c5cb071506ce03681b28743039c3b842ab87420aaa25fc0030a190f6642d8ab88667061c59e42ef87420bba14dc85b14e50a661cb87b68157061c60540a38736233202ac86d1615000e0518002807700ec001403f807e000a012c025000500b601680028003000402a4051800202aa008c299030e216c2f48011094e12ec25c892b09fa07242c1800907b20f7c0018c3705be0c6467982d2802312fc14d81870bd207240378cdd0ce6216c2c18c371432188c30a801f1aba0a6400184fd0b86013c53182f717760b7c1f7840105a61fa419983370a26004429c8051034e090441b85ed0eca23e431a883885370a6c49544fd830e170c08b812318ee37040e444bf8532061c2e1885b0bd2006c00e82fb1c8e36a43358a3d022e04b214cc18710b6302c0348cbb05360a646dd8ac71b3604b452680028963170c62a44a18bde14fc3dc4453894e1a5a227c0390f41109e56f880287af221442043ad907220ec01c87cf0f421f8c69687f5191620121b9c6811181078648d87950f5a07843eb41578582055c15d436f84e20aea1b3c81b0d8a1e7a19ec2110e290c3e084841b09c10986200879a8443099449c8a9901922ffc480816106c215cc698848083ab163c31883ad09e506462e58c1e82d3188c64e83611531055e0b48d868297172c4ba4137843e37e2087c8390c363474078c04f102502460258e56807b11143bb4039807a00e407887e2807300f401c8813097e014c2db821f0ebe209c04887cf105e0e6420f81af021e04d43dc855518de168c2ce800706e6)) (q (ReplayFast.packedGroup 6 0x7f42a986b0866b34ec19a4707822e1c0a143c055050d0cd602585c5066a044c6c14705831a3522381c1870b7e099470046fb8a7e17ba048c5c5012111d62478e8c8177062439189b90dae04b423a8ab7003a089c11a862d01760142379c2dd07951b0e2df8bbc8d7f0b9c5e946bb8d761f52336c2dd07a118360c38e548c17083c12781891bf918260bf80148bbb005423889188bb30fd401a899e8baf164c5fd457d8cde19b414584aa8af3087452f4565889a23f2243c013001e121a2acc69906820272298c1a70346170c08e452d8f8e18c227fc2dd19320f42262c2ff0a59123643f823c88633054677442f942a0ee2215c5e9116d0ee62f28da286d7061c0fd8dfc854f34ec1fd8d9316920f444878009008a005417b82a683cf193c62081b7809a24020c2c5bb171503ce01f83d081c716e40d980e3060605ba071c1b301e6201441d8053102620e422380e3107220ec0368cfb104d03ce0d98805107606143fa805303ba122c3dc8827089e204c41c882f0a7a07cc24c8497088e06dc35c86ad01e60a6c74341b78aca13fc1b540f381e6091c44241858b7206dc20c868b174a16740c241b7907606dc2a480530bb614e43f481e6842709b43b341b7842616e44e041b380ee32cc0d08039001206cc03b83b90d1620ec53182071c3e20140718521036e19640f0c813091e20720dbc7890e36066e466881c80ef10c403b8039001214840d980530f9e20e40f687a1100a204c3fa8035088e09140cd4077834220ec07185210a9e10c42628039001216d429785db0366387c402881300ee16ac2468e87105e0bc439340779c3e20e40f08395088e1e8474387e30cb610ac3c48949085e1c6c37782d5036e01dc1dd41b38bb606ca297c693077113ee1c782e906411316667880d1225123620385b5150e0f8a218c83b013e06842188039100a0a8c29080e30012265440e848d09231c6c466448d8e661e2424685d10fb61962246c79f10221fcc1f9871e88631a1c1dcc54f0b6a271a151c54f0d0a255415142178a920e5c10b4389830e10c46ee42a786b20c620d4c04b0351059e0b382b6826b04d43a242a185ca01120c2c4191246168c1098e6b049e0a840c2889f0e02042463c8c31003e117c38342a388322bc420c80390f1a16cc68085b700a620143d087f5107209144098be9126a25b20b6c237110603940b6852e852b0a9c02942279b6a08da0eec1a11a3d06e670f8b62833f15e4366819f1d761a4a0d9c54f09d624ca0cfc6cd0ebe1a4c109821d00120dd2046c5b70a9e0bac361808d1a79067616a8389064101d607185dd0aea1484227883b009e0d442eb8813103a0a5441c844500ea1f3c0cf819d0fea25bc3bd877f0e7a1cd4373880511e20ff41058d6b08ba122c262838906420dd416a8e1709f6209a0cfc52101c620ec03a8575052a20e43e7804f10260d4440e8445089e1f8c0eb89a511861fd20cec6810bae0a2446285950cdd01d62ee80750bba038c41d85210aea0a5441c804f10260d4440e84450bae18ac0d982710cee122c0cf873111f21c845038827033a201431883950ab106760c4862b0b72175c47883fd072e330c0ce81b8833f0624315844f06a220740cf87f501f216e42eb84c3098a0fbc1f983890c1e20141868c4d072e330c0ce8bb7037213c20d9c44f01c620ec027881306a2207429085750bba0a5441c8445033e1fd43f181890c56077407c85b90bae06cc1518241044e0e4c1ca85b1100a23c40dc8c4d1c2e18c45db877b1ab620ba113c5dd01c620ec0cf87f5089e0d4440e80f90a4215d414a88390fc607740d982a3048e013c4098445044e123424886b9002e1ab43aa8563118215f2113c0e31076013c4098351103a14842ba82951072111403686bf16c61c942ac41b98b720ff435483d10a0a06aa0d9c44f01c620ec1a8881d0aea177414a8839009e204c222819f031218ac3f187f503ba16e438287030dde23e45038827156225f4417419f8b72084c30540e3804220e432a822f0bb217741dc881d01c6067c113860c833f038c11785dd0aea28d449640e3804220e432a85dd045e17641dc80e300722bcc47885310d0e027c11140e3804220e42d9822f0bb217742ba80e3051e0a4400f819f0c1e06e46a140e3804220e42ee822f01c6189c2ba818d0bb21cfc1fe83971b8e12fc37983e8833f0ff4071c5dd045e17640108839118e1fd404f87cf004220e43788813100a0e54227822f0bb217741dc89791039008601c822f0bba00841938021040e08bc2ec818d121209f47328407045e17642ee85750c1e165c2ca823f01c62532010c021100a113c0cf87cf006a14843fa824503d2068440984470335067e1178575164a16e401c816f045d01d620389128043177411785d900421fd401c88f1040e0c9a010c5b70c5e00e411785d90caa177414f80210f9e0ff4304819f0d2500861fe829f0b6e1954036822f0bb21774307802104161f8c743812480430a7c2db85dd045e176430780750caa18bc3048693048a064c01c8223004206ca31ac27d0c7917762ee8549045d17762ee857510760a5633c86230529183604f87ce8bbb1524117883b06a2207441c804f102611142a788271c2e14e42908a0c89ff218451744578a9a258a1dfc06911262bbc5d88b58869b172c29f8a10858716fc13281570349) (ReplayFast.packedGroup 6 0x20ec42d8deb00b2024c1c4853914b9024e03f840905fe37ac108800d03c601f408481030bca069c049861102021722081c5e505fe165c2c781018a722cfc2ba85371b22059a049c1a70c2216c2043c2ff0812216c6b6407f842201f408484091cfe00342f58087093a0e7c32187150762098c0a786a70bf20f941f181a7034a167403f8157063a08b44b48c04810f01f416081e3001a093c08086831a3e021c22084cf029e1ed4049408780fa0b04108824f02021a0c0848e7f0812078c00685cb03020e3c043810309c217bc24584a50eca1d8c00f878304fe05cc40b88410a1e309c540418180fa0b04108824f02021a0c73f81e3001a172c38587b5107620142f787630f06135c41c87b5092e204a0b9c48b09ad04061608109081239fc0068211090e04020a7c409076214a2043c7b505d2102429c837b062d01f6127807c810714fc417407d8422021c0d1814f0422021c37f81a310b6020c204807d07d201fc18f82db06320d3c16983571c19021e42d8083002605cc204800d042217ac08e82e902f60bdc27682d3069e0c64043834700be0442043c08700fe055c1f485e10d1905ee6ee8530812720e470b852c8107216c0c08409042208840bd828b0556024c07f84bd1586020c043834707d1024e155828b0302102410882b101260fa402385a30b3a1bfc00a8159056e0c7c076805104790ac6155828b030208840bd81731cfe11fc204800d0422019c25e8ac306ee01fc18b81a30562005408e80cd05be38d2158c21100be06043f181e3001a003c69287d5058608f2155c28b0302102410883b107d62d4c1f181a70b3a011c3ea823c85170604110817b02e6102410885eb05ee0bec1458cd107ce03d41a3428b842212f407f80ed180d05ee10885e105562b1c14582b1020a00540bd82b90cc60aec17b8ddd17c90aee20483e901062ed2158cac7051612e4204800d04220adc0bd8391002a011c04981a307be0c5c08e82df063d0aae2f084090e260aac30a42218fc6078c1108105002a0ac42f08105002a14e400682110bd617bc3b18875067a0bfc17b83090aae377415d433d8812172c50a83e8856303fc29c818102e610240f1800d0422172c2f58d1f0bde1d8c3c1883b0d1a0ac424584bd0cba0bec138807d02b20ae2158c40907620ac417f83090aae0aee280889c80fb068c37f807d07d10886204821106f614e40c081731cfe10243f181e3001a08442e585ef0ec61e0c43a822107620fac5a98059034a378c0ac8a17056d088623f82110bd6122c1108ac705160aec15b866702f635cc00a8047019a38842ab85c30679088668f85cb0bd620ec346836f0cb9060610882210302098c20481730d4e1c3418f84310d0a007a218c39f081239fc25783b116a60f8c6f1859d08611c3603384b307d51a9e204821106f5060611081730bd6013c006821100261a34127818086f70bdc18fc0f519a2024a158c40907622d4c1f5807d034d088607f839f02e6102473f85eb04420ec41588cf5063e0bec1bd801e863f0e7c2048d6d07d6190c041831e856310242ce8a6d05563342110c62d1cd62dfa0b9c409042217ac2df82650d4e0e7c31281730e1a021c03e8b050c861f6c1d881a504420ac464047db8812053c5da470d8c5e1c320b9c62f081208442f581730e1b253c01583b082e718941cf82650b7e10243f181e3042217ac023870d076206940b987db0ca210d40b08e5a8fb7099410885bf08120ec40d2800d008e05cc1cf804f1102056415b80f504e20bdc6b683eb0f6a01642f7876310ea272c41d470d8c5e00aa353c70d0c4e1a9a386c189001a084413285bf129e0694023816112020472353c00d1cfe09942df87e303c6084432882c3129e0694023848100260d741a986a701ea13b408e46a7829e216c16980f4858710242e585af0b46377438682f70bde0fa43b180590d4d057613282c3030205742d48b748a6303d429847c7849e062414189ec8ee3111c40242c18d120b02342c27f19010b0613285bf001a084408486850b520b020b9c6250b7e24040b94715871e118427045298b86106c0848211034a069c08c80f51bc6216c27682db05ee0e3c169835309c1078e29481e30fc519b66ee85af0b361054336470d9bba166c2d685390712296c3da42c18c960576160815d030119b6025866c890f121c0c0470b8b861c52080c1090422138c080892f094a0e3c00f82631d5d1a16084800d04221a2416145339436252a294c00d0f71142617f85df09d62c942a2857f0a6614a464b40638a9a0bfc2048062843f087c28442338a921e341198771064d157e2f0862b049e06244648e73158d04062548100822b2c6c08a8a40852b014c20786850529156627680f286f3151427582ff125a0c5c1bc885b05510b66385855f05b1125e24b84990bde1d9447c8d1317d2111c1ca88d10c361af4431870d0ab2002c05983bb140e0b622acc6d1072a1c842ac477f830e049c6d081fd1b3a1bd430881a68eab14e428988428e67006400d822701c91cc62db8cc08e4f2b9c3e7469f90b60bfc456469d8b820fec1758d3b121d1a4646983d305da0b945c9869e89f709542ce85a30b263324348864a861f154c69440658212080c20d85530d3a001c5478d9500ca13ec00a80c70192191c00f838d15860c3a1c0c381163d1c7e17d8dda8d63))) (q (q (ReplayFast.packedGroup 6 0x9f418f81c904a61f5411f410d943606e207ec62f0752004407181a11026111c1ca841906a2077450d875101fa2d840dc40fd8f9e286c3fa882705162e8a071c41906a2014e2ed891501c500462ed881d08a2014c02788130c36004407e810d105e1f8c2ea8407122a048c413828b00ea278c0bc412380721e842038ba90fea03e43f1882f0bb6245400483f30baa013c40983950a9e2d4403a82f10a4e1d143a588d10e6a0ed40ce84c8821b00440918ce30219048e3e78053009e204c30d8395103a11444d9844e821b20bc07ec05301fa26ac20382ff10b627fc3338c1881fb004407e80090bb6152420382ff16a103f602983a90606152420f810d00c61e3407e410d8d02087a04dcd7d158d021663d83b480230214029840706e60044027881d08a2176c08687690a72026a086c7f500a6013c409881d08a20434248877a821b186c086409b86de15ca042c039080e014c19d809b00a60214037859b0b2a176c25c8ac707be0a4c0e3812319ba00241ee85fb136d026e02980850bfe180c6b581bb0bae12e41ef89b6810b166c2cc85950bb60f9c25c84bb052621b46994011999616d402980110a9e23143fa4011903a004404283f3089d004602983a90402004465f4085903a16d4029804f1026186c1ca8451075218bc315818d0526133404280090a9e101c04d85ab06120b541da871b0ef604364b787ce8137014c0c6862b0b6a013c409861b103a114418a829b09da122c6e3802f01362da426e89ee810b0a4c0c6862b0b6a176c105885b039222f418a4053903a014c41d862f075207742da84510342204c247841d0c5e0ea40ee881d021a014c14a87750e1220ec0d08813091e0e54228842501361dec38d8d01171a166c2ca808504fa08fa042c83b0ba2204c68085b9082e0e9c042842709b21e3a20bc0850f290a5631783a903ba16d420b4053903a20ec1d4845100a6064c365862f01c5014e317829508461dec38d881d0752014c466442388462074228862f075207740d981788847197c08640f785aa03da20ec07513ba05e220bc45102f10f963c187090d65043640e83a907ca18bc0ee8451021a1e1c201c8f902f104360868e1f103a20ec1d481a11026123c31784d687d326cc3ca410d880e18bc08643e58c5e14bc317840702e50a56203810c8467269434085db040e05ac3828909070a33aa092c273024908c641c85db083213442aa87b9107210642d98777105e01b42ed84d10a9e209c14a852110261d0c118855d100a2ab41ca899c821b08cc08643d7894a337a1e0c5b70bb62edc50289c30a92132a09ac1350a3905ce2da854f11ee176c2bc81728713291462c40fd946a03f21bdc62b052e08fa1bac0bd0fa90dbe2dc82410e460a4c48888b50dad05ae315816a855b0ab450243578b822c721a3c5ab02a90cf61e582dd007d056635a86dc82ab17042ac415382a605640aa432f8c96291c3b343218d02157a18fc5db040e242413e86bb11110c7634986ec862f195420e43098a32144c19089610ae104962e9812485b70e5c2fe407780f6023403b42d186ae21fa0c0c623009e060471282370742100a151c8d714c9093620985a70b4a153c6ba42199616371c62c41a9882e08640d4408d80520a8c1ba808d001104562a9824d0d3a240408a42cd808a0fec166830d029a27d214cc4b905310b0e1cb8b468583004c44a42bb830e221a158c18703fa38420d4cd3b035104ae00e812a81cb03945008236811b02341ba42ab89de27ca145c7b90a7a20ba140c4411729051e175836106b2051c58d41bf961606fc017427f9066380a131c04d0d52295400a424d85d603ba109c0eb12c9050620a8bd281db0b9c07740e98bce1d0202ec6bd036a1b1c02e402b8c5a029c0158189047e03b45b988768057029c31680e90c5e11a4378863b0b9a00aa074c0a7003218b4074812f87322dfc4258d6881d303a4126804f014e0e64316801916fe212c31d84410426050421f82d1145a04bc2f2810b1a3a210c70b88370a5a20e2097c01916fe013c68e88dd13fa016403383ef04c6323c3b2876311f221d40bc87d307ae04ba131ce3b0fca20f43fb87d1107e2882126c2810282029c1cc862d049a22c435b424d8c5a0a0405384671c4908b62b0824c84431ed429642138b36164c05383990c5a2154076863b10960f041f14179943618c20a0c87f014e006c1cc814101da293a074c62d042603a425f82e509da084c07485c1014e18b411f818902f2088443b41798c5a14643db817884430e643168d3f0d6e0f4c5d3832f1a9a031c6a8826e8427170405383990c5a084c69f88770d6e03b445383d3097e0cbc00a80c7174d084e05383990c5a084c172887f09ce08fa109c5c10c5a029c0e6823f0b5a0624454855102f310a428d8163046903a631680a701da21dc2e083990442084c32183990b8203a40bc42218c5a0e6427341798c5a05e421d830510fd084e00d851909da05020f1c5630d59068e56487bb16421f920c0c67d050613ea0abc157079d05ce0cf81b282cf11ec52088d70ad2192a056c7250ef61094056842282af0f2c16e8044829f11c42068bea820711c45ca4101872a0642049c04f0b7e0994311867d0425021e6c8823480ff315c55b407d849e01f4204807f0daa0b0468f82ff0cd21f8c0f1800d0b96021c24584a5003e) (ReplayFast.packedGroup 6 0x1d429082730cb61e240d08805002220e404f82310e360482097c83b100a004441c85b311fe00843f185d3013e08c40d08813072a14842ed814f0f861fbc0978c6f07d1053e4028011107216cc47f80210fc6174c03a809f04621484139865b0f121bbc1b181a100421f8c2e98813072a2f8209bc4070a921e3409b8326825f1fac22187ee823f0d841d1403d807a2072065c8490fe902ee69d80778b6e0ff44fb4021817608341008021031a18b403b85b70732104c29a800f09fe032c0ce8e13170a0a3c09740cb817608041068077082600841cc85b70c5a14d400784ff1ad606342ed85b1005613c47098549047e0a3c0dd801f005e2e5c1e48ccc81770084378818d0c5a01dc2db85db009e1d7c209860f0a6a004c2b5811f0c0209f46ab40958faa02f44f7402180420a4c3158077031a025405d858302d629041c2837b04ba2f9400f40bb812a0084149823306a2063416089ef019602ec36b87d513bd02ee065826e812b00843158077031a176c39880951b8e0b246244095804218ac03b85db031a0a4c36b81c9041a2e1451c4021804220e431380770bb60634398809509de34ec11883fd1b8e24746f585cd165502560108839046202ec31380770bb606343988d3b0c6a027c2db8413079a003c278809509fd02ee010883900ee027c04640578516209a010c057040e01dc3af85db00ae081c05d8021102620ec30f807703c2207422288f10a7205e46748a7e80af01dc01080bb029e18bc41d81e1103a1a4c39483fd1076066c2e880571049066e409883b0c3e286c6c587870cb22ce402bc813088a18bc2ed883b140e1dd43c18a0f0c02080402b87cc829f18bc010819f00ed02ee03b80bb040e1de205dc62f00420c7403b402180ee35940108077159a066c08685a7081e16dc2ed87cf1126053c44b8257003e0a3c05d419b8b4a085a010c19b00ee103c1cb88930bb600e46b288970012007c1e0828f00421f3c1138514833701dc56687f480ef01dc2d9848680ef01dc243416b8cf205aa090c19b100901de03b893108fd01de31a8121013e01da090c12108fe101c31782310c4e12440d0885b0536324c2e684f105ee12f4164885706ee3562248c6c9090f014c41c41218a92048439544718bb611c223fc6270bb619e4013447189e21cc21e6ca41061103061e6887f007e334446a802f01b603020cbc5bd032d06fe2df83d30d220bb42888b86811f16ec21d400380d206342f28aed07da0c146db8ad9039e023c0df80031a050d1652183450d5911562e58ad2866707fc0c385bf17260ccc562444f8d52170c2828e7a887f0fec0ce438989d6167c418885303fe0e22219c2fb003d10c62e2804b105110a612d89ee832f065c4384427884e124c43144278eca1d8c47c87830d5e1962212cc39158d108e13e818d13150c2e3b188750eca172c18589e500b21cb220fc6230cfa177c21941818b7a095433e8283199211ec23e818082cf16ec311867d02ce09a62dd86230cfa09a208ec24f031206ac0d3820f023902ae22a85630a5901be0c381fb0bd202ac47082b700de10b20e3c1fb030e071a1bdc0e706f5026e2ef809a883b0c4c00f441990b6162a184cd3b0de60c221bac25b0efd08ae01f80450455055e69d85c502ad089e0c6822706ea08fa13dc6fd04f5105e1d7876487e70e3c46b41078d12235c61282b9020e18221f0cc7911110f762ef86831462265c2be857f003d03760fd8187163e0adc21680dd00321ff461581c485af171469d890305ad0f5e65e85e900d21fb40558daf10b62aec1f643bf88220e5c1df41e98aa6045c0f489bb0d810eb62558696874f08542a98a2a86e7189c33d85e3115e009c338858109550dbe3b58749198d0cee1418b78863f203c027882c862b151427582da8387070c37a42df8a8a179c27582ff10b601bc6e382df096e0b4a184cd3b07960f3c173804300290b5e69d85c511d509e63b6873502e62c0413c42958b8e12aa129c78b098d087e2e188508417116434c41ed8eca23e452541e9906237620eeca1b10d5008601082308237046c58d41b9920201241ab41b3881a11c45a7419d8b822cea070c85b01c105ce3b687350ec61e0c24a412587f62d3a02bc7f50326015c0f6883b19562eaa07ccb85079e04941e84057907604343fa81730266185c12280110b6a16dc02b87ff10061e5c54188470ba203e40f48bab120e22143c0857b04ea1a9400b8dc482e718bc08685db0aaa284a092c35d090a02fc445412388aa2d72086c7f5004300841a8883b00a6185c50d8aab0eea1e0c41785d102460d4441d894104e60432091c82f06a220ec0108a1b15561dec39e8ea7104d04366b287e28043014c207882f169e0d4441d80210ba2091420785db08822eac483877b09161d1c16b89fc81fb04943ec40e38ba21ea45b786b880a70044402400180023342008c62f002210641a880e302e60ea402981b30b6a26641d640e38c5e0ea400880e30342204c223841906a2077441d85db01fa15b43e787f5175609143bd88f90dc604342cc83d702461f8c4498c3a824709cc0e988e2821b26641f087e319621e8207ec011083203f408685490f19043607e8d010752068440984470c5e00441a881dd021a1fd46e587b8821b03f4008868b075206844098447072a18bc1a881dd021a166c2ca85db040e)) (q (ReplayFast.packedGroup 6 0x204a13fc45f102509be257881284db0e7c409425f8732204a12ec625102509463168812849b18bc0878a92847b07fc1eb41358c5e04d211bc61d0565009e315802684670b145014061840a0182096c12d1cf100a633680288257186c09540a38b7a028a071c61f01c502ae30c80aa828f051c5a74231855a2baa115c39b09fd08a62dd88ce844f16fc13642258b7e0d22052c7bd014900ee42d803a838710342ee41bf91a606fa0e0c1c1038508662f4821884470d2c16c40f39a7603ca10ec7010e65085e30f87a88293096c0a4421381d2375a0c5c5c103150836142895e840f37741c442018b8609fa0f4c3fb061905a6132816883cf16ec12f41e18b2e0bf20e9c5bd0bed054e1048152839f0e5c21f41cd842a07a2076c47b01d9072e2f2873e80d701ac05d41c98b7e12b2054c4eb015107162df8bb2835316ec1ea41a19a8e02920cfca3b01a1054e034885b02a50156003854d00a9060e0d081eb03e2067c3ca41538bd2049c53481c50b5a2c2c1828db311460fb202ac12700aa115c0a981831491068e3e181f70f222b2c08581d1034217a442d858b13462d6a0d0c7c303ee1e440cfcacb01c2042a0cec0691b79066e668887c8077334401d41998bde17c429d8367078d0046008822a82170044085416f8022068a0b5c011065905560088e4a829f00443aa414980221682020c011008104f60088148826f004409e413580222d32098c01117b104be0088e50825b004470d41218022386208dc011044904460088df0821b004411440f980221a3a068c0110f75032e00887f6818b004434a40bd80221f9205dc011106d02e6008868c814b004441e409f80221f4204bc0110f4502560088556811b0044421408b8022038409e407b83ee0fdc2f840438086375203ac0111ac61f9406887f6809f27bc0c682930c5608fc05e85e300f6073c027808b0172049c3e083a100ea014400f8385070600b41f6408b80f60634149862b047e178c0e7808d011600745bd812c811b063431585e307420c4c447408b8022178c0c682930392073c3158cdd1a66117415a845280f70a4c0c6862b047e013c04a407785aa13da01dc03b005d01d60088991075a19da02bc1f70f4d014e00885c5072e0f440d381ab0592044c6688dc70451010e6c9835d18a610c201ec5bd0062012448088710792055437c85128073234c0f3402b884a107a014cddd07620bdc10988b68043022c216401180220ff41cb85b7005601d40148043014a00843f1803d1072015c04f807700721fcc3e181350f5900e603b8053005200ac01e8839013e20743788813014a004429080210fc6176c01c883b091e1f3c28688ab0da500e6014802b007a20e404f8011004219e44778039044501de0218826807b014c021881d104e14840528043002200a41458a1b007a013c409862f00a60ff41cb85b7005600843f1844514ea1dec39e84f305aa31241e882c10062032c15387ce807b010c50d8011005600a4052852100421f8c41d8e1f007a209a029c011005600a405280430a4200843f18351046220ec70f8827143600f61458864802300ac0148043014a008401e8351046220ec413801119b100f601580290042176c01c8805002220e42d9809f0446207460186790342204c1ca80a50052010c02b809f005600843f1883b1c3e209c247809712ad00ae2038043014a00ac31785b30de2027c3138e4f04aa1a1c31e8a9d04620cbc0e68a47072e01dc27f8470805720e400888050bb600ac1a88761107614e40218e1710720294290882f0936209a015c04300a600f44098039005618b42db80210bb601dc3ae8535095e09444e9823680ef0e5c01085db00ed014e1cb80210bb618ac5ce8ad50976014c03bc87f12ca299a029c62b15aa0a0c190839713be08dc59380771aa100a6014872e807b01d441c8a1b014a1484010883b1c3e04ac40e402980a600a441c80a5008601ec50d83fd0b6e00843f180750b9e204c046821d145200f441d408d8086173c0298029107200843f1819314360ff41cb85b70a421fd40e98245011a260401883d10c560294029807b00520ff41cb85b70bb60a6463782dd113221fc07c407b805220e42ed856d021a1c9a029c805014a20bc0088839062e00843f185d5002220e4118858d0bea068440983950a4220ec4c989e5091e1e1c53587ee8087014c03d80430342204c0528521004201d405d8395002220e4760863d103a20ec70f8271091e2cc433040bb80862012029c04300a608c203dc043017601ec24340bb94c600e402180210446027c24340438bb6010c27682e5017606a4062854f0f9102ee02182e50b6a13b41cb85db07fa243c1e88c99049a0442046c02110760ff41cb87e30bb61f3c33f87f480870e5c0218ab7087d010e05d887f07fa0e5c2da891d005e011402186cd0ebe0bac2a7808d09a6046c027819e82372c5c1608485028e047c08d40bb872e008c21f40a5825e008409080a5017616ac3bc81370396088a097c217024104ae2478d8b15c102ee09083030b6e0c540b740a58a96048421b85b702562bcc10b8315140a22fc09885a50b5a02943088e35017628e411e84cf033104ae0148121900a004441c8931100a004441c86270b6608c40d080210bb604bc090863d0d0e09544e9832f09d6150c09541218fea00843f1883b0ba6) (ReplayFast.packedGroup 6 0x1c1c88029181e35840b0811b059a0692004cc75030e0ac404f80090e32025201cc71903122cd2017c0bb0b7a00bc02582bb082a19b40ab8431007202441628d3b07a20b5416e80d919a222fc3da815510761ed447287bf18d902466ea802f8b7a02440ab8039028e0b145208d3b07f60f4416e8ddd022617a46e3842b07ce00bc17d80e7065d051e04885bd06e5024602680ed002a055c01c814907920244158800907f6051c04ac095166502460ab8149058a0f2401c80bb012220ec0a3808d045e05340aa414787f60e5c17f81470e3215341ad40cb8b7a032a01cc0c50071055e239815680370f34190801b06fa1cda0aac8230fde15dc1c587dc822706ac089815484d70c0c13f41bf8c3a04b20dbc1b7037d025e02580968137027c15d82b10012061c14c809b072202543724157881a055a0f9c0c517a107a64f887b113fd014e1fd8053117d057e14c84f911322b1c5598d0482930fec0ab40538e32014a0a0c1c902910246076809081a30b5c02283c507b62432065c0c50c99025e1738140812302440f4818703a216f45c982bb034e37f402680150226094a048c0cb03d209ac06881f3012e024402582bb082a057c5c98a410d7d09ae0e881e904d629040c38d3b07b20134076801487b316f40d383d305ce2e4a1bdc89f043a0142135c26b056107a603a81d104b631120edc1db109e032a0a6c61f091e2cfa063c62306f5001e00383f2804b15bc0634007894e0a6407683910bc20e5c003809503d20092003c0ed0b7a0fec2f0800707b22e4c089802903d20bdc4fa814d03490fce1fd85e1072e0f9c71583e287db172c2f787650ed6247c3a484f30a3e2092003c00f0b7a17841cb800707b22872003c2f70456001c4fa43e9940a2acc2c08c1887b317841cb8667183200960128b44818f16f400a8a41079e031c3284381840a2bbc56e838113a10f562e583d51a210aae16e82aa87ab122c2e5861d140a250218bc26f062e0c0c1ea432786a60c9a150c2a113f50dde275854509890d6e2f289a907c50d662e18d7e80cf03fc033433b81920cc6204800719fa2b020bfc68902fe31841f9892e863313ac3ad430f8c560cea0bfc68917f2193c0bf8a3e851b0c4c57b831c80030a3400041d7823e235a04cc109013215aa0b1c0630119026634481630ade0d6c0eb40018812001c56080670132007c00080c70c8d0ae64e982b880cf019c560416382fe058c5fc42ad953e02ea146c0070aa60e3420d8a8f15862a2213fc2ad062d01262e0818b0092040a0f7c105120229ea0ebc689147e13a20c7c0a10639051e2e283fb1692364c17f8a0500120c641ac83770721045613f825f1681043e0c981ef033d008e18a8022813f178c6074023822a154c30285c105d62d2422082db0b5a073c276802307f60c3c1ec82fb1a762adc1f3848b07d20fb441c83fd013d02f669d83fb061e073c2a982db09da2adc1f38ac707b20bec17583470b5a0a3405e881f1c9102f669d83fb061e073c2a982db09da2adc1f383d905f6045417583470b822d242208031021e1a74078828d11be2b1c1988a6f02fa051c0c782b6813f34ec1fd830f039e154c16d84ed156e0f9c1ec82fb05d60d1c35485ad0b822d242208115021e1a7404f8097107603c414688df158e0cc440f8a6f02fa051c05e82b703ae27821fec1150aa60b6c0e786a907f60bac1a3830f09da0f6441c86050b822d2422085ad00460bec69d8ab707ce122c1f483ed021e1a743e787a1107607c4078828d11be2b1c1988a6f02fa051c4f082b687db195411781211072241c12089d304710fa669d83fb061e073c2a982db09da2adc1f3848b022a1aa42e082eb1692110408783e90caa08bc09086590f0e23e473043e9822a073c2a982db09da2adc01182eb0d5216b42e08b490d3a0fa446f883a87d320ec07883310dd622821ebc5e91b490f56128830d06250f36277830510b60b4a14dc283053600521e3c23500a238d2165c05100450a4e1458ca284c70b2c59640f38b82098a008cb0b002239da05fc2f701e500ee6c982e51bba0e5c1ff8d9318be0d7419880bf007504360d381ab022e043204dc29301350f0634f8136877309b418b41278bce049c31f42c184a2061432582c11a990ec606281e687370b241cd43ad90b6312a1d3c10b074e076a1d1c26d08750e7e24583b887370b0400a439984da000c034895b04dd0e2613685e50c4e16fc65181890b620b2416084ef056b00541868b7284df0ad4137801e807f0ffc16183cb05c200fa1bdc5bf09b50dce1fd8b54852b19ec14a409b8bc6026c5bd86771a2a107214ac5df052a19c21b3cc0d0be10d8e1ca8b4286a3154c28b41db909a02f40ed80d0869310045ad871f003d0ce65ad8418844b174c27240278bc6009a030c27d00c100a61fd8028828f154c0a341c1802608920dfcd3b037d06ee0dd81c084273084109420789da081a19bc29306e505a633e816883cf189c0f3433188421212197c42109790cb6210848080a31084028432788420ce2190c421066d0c7621e8812862f10d440943138872204a186ce1310250c0e198881285fb119c40942d988d6204a164c46f102502860508812814f029c40942c588d2204a160c46d10250ad625988128567128c40942ad893e204a153c49d10250a6e23288128517118c409428388c2)))) (q (q (q (ReplayFast.packedGroup 6 0x52a014c0bb005a0cdc01483ef005a19ec31185e1094e216c0f44029805a359c138867b0c461d5c25385e1005205243e780530b9603c40038899011a0e0c2f987650cea1f64310830a805300b4311867b00520a520a4c1490175057e2f083ac829305240af8007005a07240cbc153100906560a9817082bf057c0a481950be2323c0e681da832b00b4078818586c605c20bdc3630be105c60038804829305240afc429005905260038149005a03c42e5881d0fea20143f187591389052601680c78c4619ec11380c70cf616fc31180f104b606243268a3f05ea316c44f82970595044e3b2829d0ec503663ec83f10fb9031629d809b8be206543b2407b95fe0e9c647403793121f7a016c0bb0fea00dc062809b000e00b440e807b100a20bc3d08aff02920e9c0c181130f7103163b18783013600b441d8037018a057c06c41618c3e11d20afc5bb105e1b3c0b040d9805a207204dc037005a001c046809b0bda03640aac7eb07e21fba06cc08d0bde17b40fa80d91392201206cc15501161eca04dc0370103023406c4037805a031431380810b76061427581c5006e192c6a6835d013500de01680c5010207140c284410c4e001c4808c470592201401b815387e2207201bc7f5072a060c2f8876511a20ed43b687350ec61e0c39086e11076172c10b8395107620743e7848f0d660d0c0c68036810300b4062883b000e057c0b68183100a05ec40e87cf104e2bfc3b187830eca172c37087f5010218742b0889b006e054c0b8415f8bca189c01680070aba291c0bd85bf04b606240af8361065a005413682f50b622e0427780f482f704c4402817b00c604da0bdc1830be21f3c0bd87f4832b172c1d7417b8eca1b8403181719d2e1e820b6c62704b62a620b0c18505820b24480415f805a16fc12d81f282af00d40ec41018c4204020a4c1f50df5051e2a0841716e1049e1218194814f029c1598312805b00b405d4095854e1062023c4010a8a0bfc275885b057900e674387e30f72398c417402d805a011c04a812700722b2a093c095005a16ec3138047031a25f408dc7b9105e14fc06c84a0812b00b42dd84010c4e011c08d818d12fa001c089812d012a049c41d4141846e1ab2093c82f00d612d4093412d831a2b941478338824f20141ca85cb141e122c20c806b06cd046e2f4826d054e28b445e83e6808f00b402382ad0236076a023c83b008e08bc7438a950fc5011e3138401005a15141bc82ef05d221fc6a680468237062412d86270b76001c0e68b810219011e2a284eb0bca05b201cc18d0c4e07442dd825b0226069c0d28253008e227c08c821d02f6014401c411384b60d62066c88d019903be13682a707c503a6136886881cf0bfc46d8b5b0cd500b6016883a81b31dac3a48008805b001c313802d01b208bc05d88270f9e20bc029887281b301b40b580bb100a1f3c71b8acb0eca020605d85cb02d6209c30e83ae80db0bfc200866b0a9a12a45ad82ef1036236c43f8e351b8e2f6c11f402d8b7e100431380bb0fea00b42ae8ca30db60204267808d045e216c1c587e30bd228b41b283e2805b1fd403680bb005a0234241822f105e0e2c3f18c5b04e20a3c14883a513062d6c00f832305e20e341c3402d84b616fc200862705fe0204016853902d60dd40318639103502062df8ca30db6133c335402d8c3a209c3fa80bb000e00b406c80810f721e2448b874c805b291c2f282ff104e02ec12d8627113e05844a580151cb601ac1af83cd005a066a040c25b031216fc313800717da06945c0808103fe08ec245812c81b3096c0c485bf0c4e2fb40d282151701032e12d81890b7e189c51f828b05ea0dec07a8b80813716ec18c8228807f13ac2a380e90ca605c40934033889200ca01ec2a705160ee201bc83b0c3a1fd4743865b179600dc356403981220a4a014c5df113215fc4574007817634ec0658029007e079c00380390306036423e847b0c8a1f3c31181cf07f60a6444c803d0135036601482eb000e00fc3e786230072060c0cb40cb8052079c320812481830bac20a81b8807f00e41d88029805203b46a682990bc2188c078832102be21fc16e82f705a100a669d883b0176189c0038039030603b46a6803f00521e2448b85f10bde0fdc29c80c1046236b406540c1800e00e40c185ef0a72236406081990f3903061fd85bd0181032e11888bf09de16b4668855a805300a401f848f0c3e239413880ed1a9a189c4ec812c807f00e440e40298c4e00e400385bd058a00fc1fd80ef00520f3a01fc6270b7a00fc6a680ca813f17942c2401d803a0cba04dcb2719321b6204bc2eb06ad02563fa81f71d3101561048054805f16f41e582dd05ce2c9c017409181422402029c1eb0fe900e669d8039082211cc2de833d131d00e6003847316ae2c9c07782dd01da00be3138d4d091900a6593828c80133a9441d4007800e03b45c940078b7a00bc3118141000e012c20a866d0012290469d83d105ba330c02984f0801319b4025809710e207042b74007805e31d40a086230012061c0038a4108f634ec04d4007805e050400480070b7a061c0d381fd0356188c55188708013001c01781410c4616f40048a410226168c01440098b7a34ec43883d305ce0b742b78ddd0225001e0178c750282188c2de8149148211ec69d83c90786002401c82990bc2) (ReplayFast.packedGroup 6 0x1c007801b004e1d4c06340278036001c0078c9d02d203c4015832d116616fc31185e10126216c01485b10c0e009a014c5ad0a063962013c007001e188c2f0801b02d216fc07885b11bba0bdc169823306fe0c8200dc00f0f9e009c0878029000e006c3a9816701e21ee440e882f100a0fc41ca834c804f003c003801b0ea609a422081670f9e03c42e58027103a201431083950b2226cc35187a1076e086c01881ef0c65009e00382690ea6059c1f78137043607bc19d8a8e8037003c003867d003600a4013401b801e1f3c00d810f02d6001c33e8623005a0f743f1882f16f21d5c1388575112100b600787cf0036043c0788029104e1ee440e803f005a201201fc3f10201006e003800f0c4600fc608800712a6188c2f1867d051219bc1c2801b173e161c0ce817d1bca030c339403f801e03c42e582ad00520234310805d0056201404c803e80bb003c07882ad0052023431085cb103a00ac40283f1007f0e544b8402d8302001a015c00f000e0604014c00f003700ac003400f9076001c007801b005200b410387071c460ccc07a82e3047900b600d802900fa001a014c129001e006c01f88050fc600a440e83f10c3a0ab42f887650ec61e0c54685cb005a1b843b6873510ea01cc040844116020172040c7cf055a16ec00382550222240408280a1019900fe016800f00360b1412f83ff014500b600780290b96001c016881d0f9e201424783f1072a110c0408993105e00fc3dc8ae90c4e09540c6811281030e541f8861f0b960ab458a402d803600b44948006805b0ab4016801b001e16ec18a80c105d610541178347029e0532016c0291039006e094800f0052172c3f1881d0f4200940f2801b100a17c43b180810f9e00b40038265072a110c313818907c902060f285f10eca1b847418804805f11041de401b801e006c3138080803700a4007881d0f4218742dd85cb000e1f3c36287630f060f54313825504e2006c12f82c50ca200bc4808567091602840c78e8d0cb208e413184eb0aea168c10980870a6d006e31387a10f9e1b143b187830c3a172c0b0848f072e13ac32c808f0aea21fc0e582e50a8e08a400d402d84ba001c13285bb038a00b40c482af047202843be890107360442040c8d3000e09942dd81b70ca100be003825504ba16ec189809117ad003e003800f1252003c017818701d900be01487a1104e2074003829f0c5e1f3c36281f10eca1b840658029103a1e843e786c5005e0202076cc09000d019e03480ed00ce2ec421940ed8812216c42b402f801e2a9c003400f801e001c03e88270c3a00a440e800f0b960ab43e780ed100a0fc42f88765005e018c0b583ae81db1f3c41385bd020e05ac07641078b7a209c0b180ed8c3a172c2f7876513ca0e4c1ff89cc801f003c0b580290b96001c313825501da062441387b9103a009434d876b0ec61d244c2882f020e201408f814a820f1ee4413869b0ec61e0c3138107000d052e0c4800704aa189c1c48b8115461b0a08fc39508860f92083c3d504e22942077c3970e321dca076c00f157a05ac003829f0c5e383c3b286e1104e1f3c065c22d026103162f8803d985a1f8a007c007007a083c007802c807b003c0148137055a17c43b288050dc20ab475c87ce805f0ab441387cf018a20ba016c00704ca189c0c48a36801f00a400780258f420fdc40e400f8b7a001c00788cb14820fec184400f801e0b14016400f8c3e00a415685f10ec61e0c00382550c4e16f42e583fb072e03b4012800f045621fc0178161103900be45f8a0516ee122c4d38238805b0e5c1fd85bd005e2d52014c83b000e1a240d48029000e1a2401e802d021208140348261163e0afc5af8dc8809b315c10c402d823e00b4035403d823e0fbc06585e9007a001c1018689154e120c02684df08ee041c58f82fb070e0f8c1678326819717a400382030d122d6c142820d067e2ec472f81070b5a166c2d783df159d01360038203071a0e3c065403d84ba00f2016c029023e001c23980ef070205ac02680070b7a11cc1f7815d072e2d5c2f4802d079608bc16a82e702960a8a0aec507033d03be08f802907de001c1cb85e9112605b444b833f003d032e58f8106805303bc014815d0196209c3f1882f0f7220145cd87ce82bb047c014809987de001c04c806a8297157452388bb05e20fb2077c14b023e00a40ae82ad0bca05ac1f785cb104e20143e7861d05fe03bc1ca89730e721b7c1d9415d800e1a240208211021205720a5c14b023d05c6031879c807b001c344828b007a0a9c07784df069e098a0b6c4730b7a001c34481d303ae19220a5c0290293018c035411f800e047c34481a8823f04a441d811f011a00a42e58805104e20bc30e80cb055a1f3c20b8986823f00a4003880501960ab43e7811f07260e541538868823f047c41340cb805216fc00386890196332204cc09902fd04a62118006823f18740c887b916d600c401a87a102121992065c479000e1a24065816c809b0fe45ab839708e616f40038c010e06013408f8d1a805b0fe41cb88930bd22d5c2398007054a2c7c00f8129038e372407688bf0546291c5b3402988e616f400386891991001e05d802d000e00a40cb402d817600b407881490f9e014c0c285f0805300b433d81a9017600a40ca802d01e2188401680f102e2052401483950306)) (q (ReplayFast.packedGroup 6 0x43c250876310ea1e0c3b587490f7214fc02e80050b96045400d87e3036a016402d88df10762dbc35e870f05e5006e0278066801320bc3e78001021e12843b188750ed61d243b287b90a7e00142e5840512521f8c0da80590012201406982a710ba0faa004c8df001100063e7800500020ab40f887a100ca006c04685ed1906209a000c01b0f9e00142e5805d0be21d9446880010f4201e4402803501a600bc3e787a100521f8a017c26d04a2080c13e8e5f007613b4181826b060200bc1694001800a0174000807980460172033ccc71075006e002801b061e20ea00dc82f0f9e006c08780be8037001403382ad0f9e07c43d0806501c6006a033c00500ba008c0128001843604242a9800106610096011806a800b026c40e87cf017a0014033829f015e172c41787e30f721e84012853f0942398c3b587630eda245c04786a10e9221d439a81b500b601e405586b504f501e62e58875036a016c3c1853f01da1ae40bb865700f2047a05ec81d01aa03c43e7800500ce02bc05e40d58f9e207441d800500ce02bc0914067809e1f3c033800502ba046a05fc7b906de1282033c00500ce07c43d04067907601740d780050b960a7c40e87a1004a1b14088827d007609b4734830309da051a002c09b103a0a7c03389290f9e01cc002816f00ba172c41787e30f72128429f8e630ed61d8c3b6808f0e9221d439a81b500b20354078844500e6172c2f080bf146620141cb83ff11da0f9c178848b0a4a130c260836901f502fe1f783f1100a170447682eb017d001641d816f105e1f8c3dc84a10a7e398c3b5876304ee1a843a4878301da1af40bb86ab000a04e2033c09b103a053c07887cf00ce0ab405ec05d017a1e640a640bd87e202f4402414f81361f3c40e806710760ab4091c14f055a172c2f881230fc5053e02e83f1029b008c402414b925205720a4c0530345038e156810f077e014a06cc7d716520364071414785ee2a6a0a0c4470bb104d61488c12826334644f4409d8aba040201fc03f10c60d04368809c8253078c356844b13d5049e663878e81fb200c09487ae81170fc40aa808b0f8a03f405341238eca1d8c47c8783049a048c09386ac82231d8c3c1844502222392094c53f06de17ba049c09304fa00ec1808e68824f2c3c3578c7309261ae201dc18d0bd21f041068c3c800f001c01d411f8a420d12089c52102e504462908278815b148405641078a420882082c52102f10406290852c81f3148431b40ed8a420db2074c52111f9039e003884481c714844a240d78a4204d2067c5211d1903360038e74813b148404e40cb8a423222063c52106e1030e00380f88173001c05c40c1800e1f9a058c0070f49029e003880880bb01744134099800e20ac53a881880bb003c41780990135005e290853b0bde1d8c3c185cb0ed61d243b28c710ede1a9400b80cf04ea321c0ac8174802f148429d836d00ba005c12386dd016223f204cc53b0f09024e1fc85e9031a0834049403f8a422abc3b1878301c61ab41238564801f001c290800f01e200fc4158099103211143e78a1b02f21dec48b86c502e204c2051c0071c2d00fe00780f1013600fc04c881d143629d43bd891701450266007871d0035024e5ad89fc81230e5c15282ff0551003e41d809901221f3c00780070a4220e43fa82451c2e024c538400f801e009a052c251014d0266413800701221f3c41c87b90fea286c5044091904e024400787cf004e026c40e80990147024c2f840998a42172c3b2876311f21e0c702824d0d322a9c3f18a8d084d0246413803f800e05ac3c28838801f209c41d803f0be2026c00780910127018c01240918be20fbc2f785390b96006c07382ef140a22fc3c68575156e122c1408cfa807f026c3e7876511f200fc29081dd0fe900fe04d87cf0eca23e4007803f175a207201fc5210eca23e4437876310ea1e0c3a78aa70fc6035c0738575064a2292007c8271076003c0b587848057172c11b400f800e029450d8007001e1f3c0d087f90bde1d9448f8bc90bde1d8c3c187650dc2049c2e58140801f1f3c007800714360682007ca1b0bde1d9414f800e803702ec40288270056006c3e7803f0146060a01fc7cf011a054c01f402b900a001c290801b005620ac6f788190f960fc44a287f10132001c29080928057006c3e7802b0132060a040c81d0f262bfa015c0070a42026c00d87cf012217c43b28e750805006e40280070a42172c015808110561f2c3f8883500a6006c046882511fa17bc22c84470eca1dac3b18917063e23e43a48783035a0db45e2401b818205ac00d897b02e103062f7801b80361d92040c02b0182148404687cf00a60202060c02b0f9e014c04d80c102d61fd412280630f4201ac0ab40c180a617bc3b288f90fea1e6c0134087894e057a015c02b0f9e02d40438826816b1f3c051c2ad021e07c403387a0810f0234043405d8a420172015c7cf013200ac4134099855a2a9c087402b8f9e02640a4802b0f71026e0038838813305ec013404f800e013a049c82b1bde206457f84030ec9024609b83f100c600ac3d9408f8a42092447e80b51ca5006e47c801a810f1484040c5cb082e17ba02ec36d081500fe290809a805b14844f2402b8a42172c0a340298be23afc3b24027854e03a200dc0070a421fc40ee882a801f1b8411640078176) (ReplayFast.packedGroup 6 0x23e40518a751039002e5848005801a172c03980790016001442780811009001603c8004801701e4021800d01e20944136883b0036213c00585ef0ec608bc3c18ded1a561f8a005c04304a209b400d800d01e220ec03c80730b96207401f800b13aa00bc1f8807b08a21d8c089878310ea031c034407982ea010a039c0790087010c402881d08a20fc406b406980e6077c13984548087043c0218005014601a2000c639000103be077800081a303440004183970200020c0cd7f000105fe1508000821b04340004007800e00020becd4f00010086010800082f72df40004179889e00020bbc2d7000105d60e68000823b04740004173838e0002037c06f0001037606e800082e3087c000416f873a00020b6c201000105a6528800082cf183400041638d6200020afc70b0001057619a800082b7182c000415986d600020abc6a90001055615d800082a723a40004045808a00020a8c4b10001053e0f0800080e301c4000404180820002054c0a9000104f609e8000829b0544000414b919600020a4ca450001051e0ad8000828306f400041399b3a0002097cda1000104b6629800082530964000412598aa0002091c89f0001048655f8000823f2964000411b93f6000208cc8e10001045e0fd80008097012c000411583560002088c1a70001043e0c480008217095c0004109849e000207fc119000103ee08b800081f3083c00040f583fa0002079c5c30001038e2e28000815b13d440c40698002012c2e2800d0312010c161884f0882041a024c001080a170c0258d93072e01241768e8880370004103801a805f00bc3d5403f93aa09cc742853f0f55002e3d7853f1005000e2f787630f061d9447c800d0b96000c10b800b018e03e2005c5ef0eca23e406587630f06172c10b8d13072a111c3908e8516de00fa001c0030eca23e46898be9072a111c46887630f06245c3f98069015a2dbc005849910c61bdc125406980061fac3f98bbf072a2dbc05680b309320eec111886280a700040ff8189197617a456c8069026a014a016c82d11f2247c50d81d50059038600082510b8a012c12f84151ba60f4416c82fd05ba0ad206cc2a7077101f606c85f080c300040c48042801b003402fc7c700010036000800d00fa0004108824f04fa096403080ff144a08d4128805f00a203d206cc76511f2041202ec05d0bd903563d781f90f2d034e1cb83f9031503263d081f90f7103060f685ec817f03040f280b0801b003400040bd8fd60fd43ca405780ae1fea05ac79f03ee1fca021c043000102be000820f0739019e2ae8066815700ac09440558002061c0fe854d00aa29246ce8041037618444e785971b3d027600085c30745025e00081870bce17146d68cc0812305ac080408f881a0242045c00109aa201a042c44d00b1020e2f788fb091101e6000804b082a025a033c395010901962e589af014d01763b288f90069016e47c8a4b00b3000c5df405384c224aa014c539005100ee000811706a100e604187b8805f14fc3f0402980020b6c35481ce8023000417581250022073a00dc50b0001004607984410139002600085c505fa184a002c8070001000e0c9800181761f3c04d800500060024000805300ba13ac2e5854505fe00442f883ef10b60d6a008c0090ec621d4017883a800b002400d800300220004029805d164a15d4002804701b100161398a948007006c001800100a60024402800516121e82001c01b04da0044004800100a60174275880504a228b400180270f421b9c40e401b8002014c02e83150011003e2758820800709b40018399051e09ba004c0bb0136004400d80090f9e0914007812f01e206c4402401b81360004007810b00ba20bc00d853f00461ee200dc7cf001e1f8c43c801180021fd2007c04f001302ec41d801100120004085809b0f9e048441787f5100a1f8c007852309fa245c1d585f080230024000810b00ba008c01c4009813600040a487cf00220024417801b0be201ac09684a0803700043fa8011100a00243b288f90dc21e6c04a896d0f4100463e7800100a60174014801b002100a6000805300f1002605d881d107600040c180090f9e026c014803b0242022c2f88917001d00a6014803b8002002401c400f80023a1c0d687f48013002401d883b01361f3c09b80010306003c2f8403b8002060c02e8009005200462f48001024a073c0648c99002100a6000818300f100260048001030620ec00d809b0f9e1ee40418001030617bc007c76511f2003a00dc09b07fe0174000812505d611041a382db0a723a44074400f800220743fa8bdf100900260708001817602d4000800f008e00a400d800100120ab400785cb062a04dc2f8876310ea00be5928581158e00ba01aca7513d6111c3ff402f8fc6216c217402980120a243e780010a5616a463f810f0a12003a00dc00100520ab401740098012006c0a582ac80370004007801b0ec61e0c000800f0b9600242f2883b164a15d4639848b06ee0bfc16f83d6805f1a7c007402996120002004c00100122a9c15640098002003c41d8009003717c418a83c08013000400785cb0ec61e0c43a8009164a15d442d81b518e601641cf400980020a1c3f140018002026a002c3950281000600487a1105e1f3c000810f09421d9437087b9000a24fc402400580121e8441787cf0002))) (q (q (ReplayFast.packedGroup 6 0x20140798003021e207441d813708a200442f8813117861d94120855d11a2045407b803a804331e400b401f800a002408f803880330024005c0290009002604680058006002c0588005014e0fd4004804f017e01940784005800a0024315810f02fa055c0e7400b801218ac07880190016013c0018e150eca23e400f8241000a03cc08781830219007e3b889e880330024027800b000601d4004862b000a03cc087817d072e05e40ab83d3021a110400f400b80be002604d80050006043c00481d1001600640b78abd0036094a00cc00b00120014008c0030022004e3fa81f70f4100460e8800301e6043c084811f02222af4094801918ae167455b817a801700240e880050006043c008800b02de2af400982528017002400280030016094c0b18074801700241d480050006047c55e827d00150046002801103a20014079800304a601d407d8149030204940ab824105da0bf440a8a850181004612880030212047c5128abc80130044004802b1009006e08480f30006179c08b812902ce01fc4844009800a0c540044013821e02bc08480f30bce045c13e812902ce05644848e651b0e2adc15b823501b60142008c0050012003608782510139002641d80210bde1d8c3c1876511f200142e58ebd04e23a1c14f811f00360034008880517d2344c004856300b1004600280210bde1d8c3c185cb1d7a3a1c138801b02c220740d98013002100ae001806b14650086010883b000a0ea401687f5005620ba016c0f30006042408f8117025201340b34021907620142f787630f06172c41780cf09160fec2f485ef0ed61d2473889fc801717a407980030212047c08b812902ce04640b9800b004205b406981571ae603741cb80d10172037a015c5ef0ec61e0c3b288f901961dac3a48bf301da09d435c886303c6082c0804021802603fc0a8401f848203a200cc10900060f840b3401586960162006c76b0e92000c3d381270f3d00261ca83f50065001604d8a1b000600140068041001218ac078805d07ba0052006c009000a286c0278003003201d408084410c56043c00680e301de2e52006c00901e2286c02780030032003470a401980be002200bc251024500264138003000a00240208532801300640048a1b000a000c2f28021053e007c55e8101002e020a010c3970032002450d80e3000a000c061825302021104222881d07f22e541e5807117060b1c188808e803f043c0848129022e09f44848135078d00660048a1b01c600140018397003e006403a8e1502021d942208445123e209c27982d5079600841fc88228043000c70a87630f06001464a81be80330e5c2f280e3021e042407c814d02b6053c088804505c20c141698145027e0cac1a989d30b1205dc15b801907f2008200fc0050bca002450d810f0b9603d409c812f134604d4138801f060e0a94433883b0aea04ac554893710310026002800184a2000c04b88bf001204b4000401b84a205a2002c01b000a000c50d804f157a23643b2891f0e2d006e00285cb1436209c00d8083020e236405b87650ec6247c3a7878309e6279c02c86ad0e2220ec11780cf00560ca4452401b8006032200bc44b0109002e00180d501fa202a002c00300160014078805f1436005602780750ee20402002c0051436006c0058133000601d470a87630f06005400b894a800b006c0058133021e03d42f48135005a268c00f85ed0eca23e408280050882111c128826d062d005e0028003017a0fd43d3879d002e1e7a002c0030f2e1fac4058801000a200a016c0f50bd2268c087813500060d2409b401b9436002c40280030036111c4f5877b122e17b41fa87a080370a7c005880500360424001810f04a2288c01e401b943617bc080876508b6116402d4015904a006c416400d8eca247c47c800c8017286c00580150006013c03a85e101e20e5c0718e1502021d942208445123e02b425383f900e22e5413386e8802b1784087862b02fa03c407c812102a613c41d080508017286c005802d104d002e50d8003021e0534005803d002a0022005c15b0bd209f4005813b02e500b61cb800312960fbc01680570e7602d2016c0e3020217bc220876500ee0f2a00dc0370fe1005608085ef08821d940bb891f11f20fe4006c4f50131002e08480e304fa024c037400781c6052c08e400583ee005a001c09b000e1a7c003800302ea00e2001c005000e022c0018049001a006c42781010bde11043b288f9149609043b880f3080a043c0788251054e09b400580d90626030c27183550142057c00a808901fe0452001c0070d3e006c01c8005080a021c0068005000e1574045800b0092006c4278805000a001c0458049000620ea00dc175000d002e08780f104a2030c0058283053604b407f80e4801709b4153825101e6101408780d90626138c26f80a1069e04b40af8015011203fc0a38164800f001c005802f014600b43b8801a805b018c0058007005e028c046800d100a1f8c223802c805f014c002400b800a1014153826d013e002a016c85f0201002e002809501e21f8c0038805011a00342e587f510b21d943b18783044a00b2003c005021e038c025815d0586040c220810b02aa028c00d4005800a1a7c00580050146001c031801b801a213c0484007819a006c00380e080370384005800d00c2213c0b585ef0eca) (ReplayFast.packedGroup 4 0x47c0078c8f0eca23e4096855d030609440238034800f03cc07d80090152046c1af817f028100060048003143600040208805000e004402a807d00321144013881c8023000c0094007800a000440280030012010429c810901f22a9c062876511f20414220844704a209b40668011014a005c2cb8593061a0be41358c968003001c000801f0012001429c8003021e0e5c1fd88bf140a0bfc1ad8b7701d61694492806d0039007e00280090a7203d43148096800f038c00280090a72043c084814b01f2056c0a68121000e34ec0a781c3008a02e417c82ab06360cac0a182b8802b27ac5a580b3002900660018009008201d4647807d0eca1d8c22380e7089a23e43c180ab101500460848003021e060c08840018002002604d800900720012004c01101e200240798003021e047c07d8019100a00941ca844700421dec0278be900ea09044cf80310229006601180088023026c00480f3000a172c00c801f00722014012801100421dec3c48be9048220ec0c08e871d790086001871b122e2f9c64780310291004600c8009000a00e407d80f3000609440088021050600a609681830281008607d80f3000600a40968021028100a612880050a720ba40b8803b0b5613b418683550639009600280390012000c01240118012001401c80fb0032)) (q (ReplayFast.packedGroup 2 0x4f42f8876511a223e4006844717d200545f3400f80162012006c007001a0022005c00b000f00040b580048003002400180010c56003c07980fb0152046c003835f0051003e00080f10012000c0078041100a111c02f801100f9003e00083e900110006000800701e603ec00480a902360d7c0a08003027a) (ReplayFast.packedGroup 1 0x2ec04d8009000a14e40018001000e04f4275800f0016094c2f8876511a223e400680f3088e019c4f5400b8006000400380090016006c55e829f001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458785 : (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) p2458785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h17 h21 h53 h56 h58 h64 h100 h107 h120
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u17 (R u1 Z6 1) 17)
  have u3 := (R u17 (R u1 Z10 1) 17)
  have u9 := (R u17 (R u1 Z15 1) 17)
  have u33 := (R u17 (R u1 Z17 1) 17)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u81 := (R u17 Z792 17)
  have u18 := (R u21 (R u17 (R u1 Z798 1) 17) 21)
  have u19 := (R u21 (R u17 (R u1 Z804 1) 17) 21)
  have u25 := (R u21 (R u17 (R u1 Z809 1) 17) 21)
  have u49 := (R u21 (R u17 (R u1 Z811 1) 17) 21)
  have u85 := (R u21 Z1004 21)
  have u22 := (R u53 (R u21 (R u17 Z1011 17) 21) 53)
  have u23 := (R u53 (R u21 (R u17 Z1017 17) 21) 53)
  have u29 := (R u53 (R u21 (R u17 Z1022 17) 21) 53)
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u93 := (R (R (R Z4086 u29 29) u56 56) u120 120)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨⟨(R u65 Z32 65),Z4116,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1405,(R u107 (R u100 Z2254 100) 107),Z3092⟩,⟨Z556,(R u93 Z1563 93),Z2377,Z3297⟩,⟨Z772,(R u107 Z1783 107),Z2571,Z3614⟩,⟨(R (R Z1212 u72 72) u120 120),(R u71 Z2002 71),Z2850,Z3879⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4145,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1421,Z2276,(R u57 (R u53 Z3122 53) 57)⟩,⟨(R u93 Z616 93),Z1589,Z2411,Z3335⟩,⟨(R (R Z896 u66 66) u81 81),(R u100 Z1851 100),(R (R Z2616 u19 19) u49 49),Z3733⟩,⟨Z1312,(R u121 (R u107 Z2104 107) 121),(R u121 Z2937 121),(R (R Z4028 u56 56) u120 120)⟩⟩,⟨⟨⟨Z453,Z4167,Z453,Z453⟩,Z1481,Z2329,Z3198⟩,⟨(R u70 Z670 70),Z1639,(R Z2456 u64 64),Z3388⟩,⟨Z985,(R u6 Z1915 6),Z2662,Z3783⟩,⟨Z1360,Z2155,(R u121 Z2980 121),Z4048⟩⟩,⟨⟨Z503,Z1518,Z2357,Z3237⟩,⟨(R u71 Z721 71),Z1724,Z2483,Z3564⟩,⟨(R u70 Z1102 70),(R u70 Z1951 70),(R u53 Z2759 53),Z3854⟩,⟨Z1383,(R u107 Z2215 107),(R u121 (R u107 Z3037 107) 121),Z4071⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4121,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1409,(R u107 (R u100 Z2258 100) 107),Z3099⟩,⟨Z565,Z1567,Z2381,Z3306⟩,⟨Z784,(R u100 Z1828 100),Z2579,Z3620⟩,⟨(R u121 (R u93 Z1249 93) 121),Z2011,(R (R Z2856 u117 117) u120 120),Z3883⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4150,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1426,Z2305,(R u121 Z3143 121)⟩,⟨(R u93 Z625 93),Z1614,(R u107 Z2415 107),Z3351⟩,⟨Z942,(R (R Z1874 u5 5) u33 33),Z2638,Z3746⟩,⟨Z1319,Z2117,(R u121 Z2941 121),Z4032⟩⟩,⟨⟨Z460,Z1500,Z2336,Z3205⟩,⟨(R u70 Z677 70),(R u65 Z1676 65),(R Z2461 u64 64),Z3433⟩,⟨Z992,(R u6 Z1923 6),(R u100 Z2681 100),Z3789⟩,⟨Z1371,Z2161,Z2999,Z4055⟩⟩,⟨⟨(R u107 Z510 107),Z1523,Z2361,Z3246⟩,⟨(R u71 Z729 71),(R u100 Z1731 100),Z2487,Z3570⟩,⟨(R u71 Z1144 71),(R u7 Z1968 7),Z2797,Z3861⟩,⟨Z1387,(R u107 Z2220 107),(R u121 (R u107 Z3041 107) 121),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4134,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1413,Z2262,Z3103⟩,⟨Z575,(R u93 Z1572 93),Z2386,Z3313⟩,⟨(R Z790 u72 72),(R u100 Z1837 100),Z2586,Z3661⟩,⟨(R u121 (R u93 Z1261 93) 121),(R (R Z2061 u72 72) u120 120),(R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58),Z4016⟩⟩,⟨⟨⟨Z421,Z4155,Z421,Z421⟩,(R u93 Z1460 93),Z2311,(R (R Z3179 u58 58) u64 64)⟩,⟨(R u6 Z648 6),Z1623,(R u107 Z2420 107),Z3375⟩,⟨(R (R Z950 u67 67) u81 81),Z1889,Z2643,Z3759⟩,⟨(R (R Z1344 u19 19) u25 25),Z2128,(R u121 Z2945 121),Z4039⟩⟩,⟨⟨(R Z469 u66 66),(R u93 Z1509 93),Z2341,Z3209⟩,⟨(R u7 Z695 7),(R u65 Z1685 65),Z2466,Z3443⟩,⟨Z999,(R u70 Z1938 70),Z2688,Z3806⟩,⟨Z1375,Z2167,(R u57 Z3010 57),Z4060⟩⟩,⟨⟨(R Z521 u67 67),Z1534,Z2366,Z3260⟩,⟨Z749,Z1746,(R (R Z2537 u81 81) u117 117),Z3577⟩,⟨(R u71 Z1156 71),(R u7 Z1978 7),(R (R Z2803 u117 117) u120 120),Z3866⟩,⟨Z1391,Z2235,(R (R Z3075 u58 58) u64 64),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u71 Z311 71),Z4140,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1417,(R u100 Z2266 100),(R u57 (R u53 Z3110 53) 57)⟩,⟨Z579,Z1578,Z2398,Z3320⟩,⟨Z889,(R u100 Z1847 100),Z2591,Z3708⟩,⟨(R (R (R Z1293 u18 18) u25 25) u58 58),(R u121 Z2096 121),(R u121 Z2933 121),Z4023⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u9 9),(R (R Z4163 u56 56) u120 120),(R (R Z443 u2 2) u9 9),(R (R Z443 u2 2) u9 9)⟩,(R u93 Z1477 93),Z2325,Z3186⟩,⟨(R u70 Z661 70),Z1635,(R u107 Z2425 107),Z3382⟩,⟨(R Z976 u19 19),(R (R Z1903 u69 69) u117 117),Z2647,Z3775⟩,⟨Z1353,(R Z2141 u58 58),(R u121 Z2976 121),(R (R Z4044 u56 56) u120 120)⟩⟩,⟨⟨Z474,(R u93 Z1513 93),Z2346,(R Z3232 u64 64)⟩,⟨(R u7 Z706 7),(R (R (R Z1716 u2 2) u33 33) u36 36),Z2471,Z3515⟩,⟨(R u70 Z1095 70),(R u70 Z1946 70),(R u53 Z2703 53),Z3833⟩,⟨Z1379,(R u107 Z2203 107),(R u121 Z3027 121),Z4066⟩⟩,⟨⟨Z532,(R (R Z1555 u23 23) u29 29),Z2371,Z3291⟩,⟨Z758,(R u100 Z1775 100),(R (R (R Z2565 u18 18) u49 49) u58 58),Z3602⟩,⟨Z1190,(R u71 Z1994 71),(R u53 Z2820 53),Z3875⟩,⟨Z1395,(R u107 Z2250 107),Z3087,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81),Z4117,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81)⟩,Z1406,(R u107 Z2255 107),Z3093⟩,⟨Z558,(R u93 Z1564 93),Z2378,Z3300⟩,⟨Z775,Z1784,Z2574,Z3615⟩,⟨(R (R Z1213 u72 72) u120 120),(R u71 Z2003 71),(R (R Z2853 u117 117) u120 120),Z3880⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4146,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1422,Z2297,(R u121 Z3132 121)⟩,⟨(R u93 Z618 93),(R Z1610 u64 64),Z2412,Z3337⟩,⟨Z929,Z1852,(R (R Z2618 u19 19) u49 49),Z3735⟩,⟨Z1316,(R u121 (R u107 Z2106 107) 121),(R u121 Z2938 121),Z4029⟩⟩,⟨⟨Z454,Z1493,Z2330,Z3199⟩,⟨(R u70 Z673 70),(R u65 Z1670 65),(R Z2458 u64 64),Z3390⟩,⟨Z989,(R u6 Z1918 6),Z2675,Z3784⟩,⟨Z1365,Z2156,(R u121 Z2981 121),Z4050⟩⟩,⟨⟨(R u107 Z504 107),Z1519,Z2358,Z3240⟩,⟨(R u71 Z723 71),Z1725,Z2484,Z3566⟩,⟨(R u70 Z1103 70),Z1952,(R u53 Z2761 53),Z3858⟩,⟨Z1384,(R u107 Z2217 107),(R u121 Z3038 121),(R (R Z4073 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4122,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1410,(R u107 Z2259 107),Z3100⟩,⟨Z566,Z1569,Z2382,Z3309⟩,⟨(R Z786 u72 72),(R u100 Z1831 100),Z2580,Z3633⟩,⟨(R u121 Z1252 121),(R (R (R Z2034 u8 8) u36 36) u56 56),(R u57 Z2919 57),Z3884⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4151,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1427,Z2306,(R u121 (R u93 Z3144 93) 121)⟩,⟨(R Z628 u69 69),Z1617,Z2416,Z3353⟩,⟨(R (R Z945 u67 67) u81 81),Z1879,Z2639,Z3756⟩,⟨Z1320,Z2121,(R u121 Z2942 121),Z4033⟩⟩,⟨⟨Z463,(R (R Z1502 u22 22) u29 29),Z2337,Z3206⟩,⟨(R u70 Z679 70),(R u65 Z1679 65),Z2462,Z3434⟩,⟨Z993,(R u6 Z1924 6),Z2682,Z3791⟩,⟨Z1372,Z2164,(R u57 Z3000 57),Z4056⟩⟩,⟨⟨(R u107 Z513 107),Z1525,Z2362,Z3247⟩,⟨(R u71 Z730 71),(R u100 Z1733 100),(R u121 Z2516 121),Z3572⟩,⟨(R u71 Z1146 71),(R u7 Z1973 7),(R (R Z2800 u117 117) u120 120),Z3862⟩,⟨Z1388,(R u107 Z2221 107),Z3052,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),(R (R Z4136 u56 56) u120 120),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1414,(R u100 Z2263 100),Z3104⟩,⟨Z576,(R u93 Z1573 93),Z2390,(R Z3314 u120 120)⟩,⟨Z882,(R u100 Z1839 100),Z2588,Z3689⟩,⟨Z1269,Z2064,(R u121 Z2930 121),Z4017⟩⟩,⟨⟨⟨Z434,Z4156,Z434,Z434⟩,(R u93 Z1466 93),Z2317,(R (R Z3180 u58 58) u64 64)⟩,⟨(R u6 Z650 6),Z1625,(R u107 Z2421 107),Z3376⟩,⟨Z951,(R Z1900 u69 69),Z2644,Z3760⟩,⟨(R Z1345 u25 25),Z2132,(R u121 Z2973 121),Z4040⟩⟩,⟨⟨(R Z471 u66 66),(R u93 Z1510 93),Z2342,Z3210⟩,⟨(R u7 Z701 7),Z1687,Z2467,Z3472⟩,⟨Z1001,(R u70 Z1940 70),(R u100 Z2689 100),Z3823⟩,⟨Z1376,Z2168,(R u57 Z3012 57),Z4061⟩⟩,⟨⟨Z527,Z1541,Z2367,Z3261⟩,⟨Z751,(R (R (R (R Z1768 u3 3) u33 33) u36 36) u43 43),(R (R Z2562 u49 49) u58 58),Z3579⟩,⟨(R Z1158 u85 85),(R u71 Z1988 71),(R Z2804 u117 117),Z3868⟩,⟨Z1392,Z2236,(R Z3076 u58 58),Z4096⟩⟩⟩,⟨⟨⟨⟨(R u71 Z312 71),Z4141,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1418,(R u100 Z2267 100),(R u57 Z3111 57)⟩,⟨Z580,Z1579,(R Z2404 u43 43),Z3328⟩,⟨(R (R Z892 u66 66) u81 81),(R u100 Z1848 100),Z2592,Z3710⟩,⟨(R (R Z1295 u18 18) u58 58),(R u121 Z2098 121),(R u121 Z2934 121),Z4024⟩⟩,⟨⟨⟨Z448,(R (R Z4164 u56 56) u120 120),Z448,Z448⟩,(R u93 (R Z1478 u85 85) 93),Z2326,Z3187⟩,⟨(R u70 Z664 70),Z1636,(R u107 Z2427 107),Z3384⟩,⟨Z978,(R (R Z1904 u69 69) u117 117),Z2649,Z3776⟩,⟨Z1354,(R Z2142 u58 58),(R u121 Z2977 121),Z4045⟩⟩,⟨⟨Z480,(R u93 Z1514 93),Z2348,(R Z3233 u64 64)⟩,⟨(R u71 Z714 71),(R u100 Z1720 100),Z2473,Z3545⟩,⟨(R u70 Z1097 70),(R u70 Z1947 70),(R u53 (R Z2721 u49 49) 53),Z3835⟩,⟨Z1380,(R u107 Z2205 107),(R u121 (R u107 Z3028 107) 121),Z4068⟩⟩,⟨⟨Z550,(R (R Z1558 u23 23) u29 29),Z2372,Z3293⟩,⟨(R Z760 u8 8),(R u107 (R u100 Z1777 100) 107),(R (R (R Z2566 u18 18) u49 49) u58 58),Z3610⟩,⟨Z1191,(R u71 Z1997 71),Z2823,Z3876⟩,⟨Z1402,(R u107 (R u100 Z2251 100) 107),Z3089,Z4101⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R Z4119 u56 56) u120 120),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,Z1407,(R u107 Z2256 107),Z3096⟩,⟨Z561,Z1565,Z2379,Z3302⟩,⟨Z777,(R u107 Z1786 107),Z2577,Z3616⟩,⟨(R (R Z1214 u72 72) u120 120),(R u71 Z2004 71),(R (R Z2854 u117 117) u120 120),Z3881⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4147,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1423,Z2299,(R u121 Z3137 121)⟩,⟨Z619,(R Z1612 u64 64),(R u107 Z2413 107),Z3339⟩,⟨Z931,(R u53 Z1860 53),(R Z2619 u19 19),Z3737⟩,⟨Z1317,(R u121 Z2107 121),(R u121 Z2939 121),Z4030⟩⟩,⟨⟨Z457,Z1494,Z2332,Z3200⟩,⟨(R u70 Z674 70),(R u65 Z1673 65),(R Z2459 u64 64),Z3415⟩,⟨Z990,(R u6 Z1920 6),(R u100 Z2676 100),Z3786⟩,⟨Z1369,Z2158,(R u121 Z2982 121),Z4052⟩⟩,⟨⟨Z506,Z1520,Z2359,Z3241⟩,⟨(R u71 Z726 71),Z1727,Z2485,Z3568⟩,⟨(R Z1105 u85 85),Z1958,Z2770,Z3859⟩,⟨Z1385,(R u107 Z2218 107),(R u121 (R u107 Z3039 107) 121),Z4074⟩⟩⟩,⟨⟨⟨⟨(R (R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8) u22 22),Z4132,(R (R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8) u22 22),(R (R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8) u22 22)⟩,Z1411,(R u100 Z2260 100),Z3101⟩,⟨Z567,Z1570,Z2384,(R Z3311 u120 120)⟩,⟨(R Z787 u72 72),(R u100 Z1833 100),Z2581,Z3635⟩,⟨(R u121 (R u93 Z1255 93) 121),(R u100 Z2042 100),(R u57 Z2921 57),Z3886⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4152,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u93 Z1455 93),Z2307,(R u121 (R u93 Z3150 93) 121)⟩,⟨(R u6 Z641 6),Z1619,Z2418,Z3372⟩,⟨(R (R Z947 u67 67) u81 81),Z1880,Z2641,Z3757⟩,⟨Z1321,Z2122,(R u121 Z2943 121),Z4035⟩⟩,⟨⟨Z466,(R (R Z1505 u22 22) u29 29),Z2339,Z3207⟩,⟨Z682,(R u65 Z1682 65),Z2463,Z3437⟩,⟨Z997,(R u6 Z1925 6),(R u100 Z2683 100),Z3792⟩,⟨Z1373,Z2165,(R u57 Z3001 57),Z4057⟩⟩,⟨⟨(R u107 Z516 107),Z1526,Z2363,Z3258⟩,⟨(R u71 Z732 71),Z1736,(R u121 Z2522 121),Z3574⟩,⟨(R u71 Z1153 71),(R u7 Z1976 7),(R (R Z2801 u117 117) u120 120),Z3863⟩,⟨Z1389,(R u107 Z2222 107),(R (R Z3073 u58 58) u64 64),Z4093⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4138,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1415,(R u100 Z2264 100),Z3105⟩,⟨Z577,(R u93 Z1575 93),Z2392,(R Z3315 u120 120)⟩,⟨Z884,(R u100 Z1841 100),Z2589,Z3696⟩,⟨(R (R (R Z1291 u18 18) u25 25) u58 58),(R u57 Z2070 57),(R u121 Z2931 121),Z4019⟩⟩,⟨⟨⟨Z437,Z4157,Z437,Z437⟩,(R u93 (R Z1475 u85 85) 93),Z2323,(R (R Z3181 u58 58) u64 64)⟩,⟨(R u6 Z651 6),Z1626,Z2422,Z3378⟩,⟨(R (R Z973 u18 18) u19 19),(R (R Z1901 u69 69) u117 117),Z2645,Z3762⟩,⟨(R (R Z1346 u19 19) u25 25),(R Z2138 u58 58),(R u121 Z2974 121),Z4041⟩⟩,⟨⟨(R Z472 u66 66),(R u93 Z1511 93),Z2343,Z3211⟩,⟨(R u7 Z703 7),Z1693,Z2469,Z3509⟩,⟨Z1002,(R u70 Z1941 70),(R u100 Z2693 100),Z3824⟩,⟨Z1377,Z2169,(R u57 Z3014 57),Z4062⟩⟩,⟨⟨Z528,Z1544,Z2368,Z3262⟩,⟨Z752,(R u100 Z1773 100),(R (R (R Z2563 u18 18) u49 49) u58 58),Z3598⟩,⟨(R (R (R (R Z1186 u8 8) u22 22) u23 23) u56 56),(R u71 Z1991 71),Z2806,Z3873⟩,⟨Z1393,Z2239,Z3083,(R (R Z4098 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u71 Z313 71),(R (R Z4143 u56 56) u120 120),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1419,Z2268,(R u57 (R u53 Z3116 53) 57)⟩,⟨(R (R (R Z601 u5 5) u9 9) u29 29),Z1585,(R u107 Z2409 107),Z3331⟩,⟨(R (R Z894 u66 66) u81 81),(R u100 Z1849 100),Z2593,Z3713⟩,⟨Z1307,(R u121 Z2100 121),(R u121 Z2935 121),Z4025⟩⟩,⟨⟨⟨Z450,Z4165,Z450,Z450⟩,(R u93 (R Z1479 u85 85) 93),Z2327,Z3192⟩,⟨(R u70 Z667 70),Z1637,Z2432,Z3385⟩,⟨Z980,Z1905,Z2651,Z3778⟩,⟨Z1355,(R Z2143 u58 58),(R u121 Z2978 121),Z4046⟩⟩,⟨⟨(R (R (R Z496 u3 3) u9 9) u43 43),(R u93 Z1516 93),Z2351,(R Z3234 u64 64)⟩,⟨(R u71 Z717 71),(R u100 Z1721 100),Z2475,Z3550⟩,⟨(R u70 Z1099 70),(R u70 Z1949 70),Z2753,Z3837⟩,⟨Z1381,(R u107 Z2213 107),(R u121 Z3029 121),Z4069⟩⟩,⟨⟨Z554,(R u93 Z1561 93),Z2374,Z3294⟩,⟨Z766,(R u100 Z1778 100),Z2568,Z3611⟩,⟨Z1194,(R u71 Z1999 71),(R (R Z2831 u23 23) u56 56),Z3877⟩,⟨Z1403,(R u107 Z2252 107),Z3090,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u100 Z187 100),Z4120,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1408,(R u107 (R u100 Z2257 100) 107),Z3097⟩,⟨Z564,Z1566,Z2380,Z3303⟩,⟨Z781,(R u107 Z1789 107),Z2578,Z3619⟩,⟨(R u121 Z1246 121),Z2005,(R (R Z2855 u117 117) u120 120),Z3882⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R Z4149 u56 56) u120 120),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1425,Z2301,(R u121 (R u93 Z3138 93) 121)⟩,⟨(R u93 Z622 93),(R Z1613 u64 64),(R u107 Z2414 107),Z3341⟩,⟨Z933,(R u53 Z1866 53),(R (R Z2620 u19 19) u49 49),Z3739⟩,⟨Z1318,(R u121 Z2109 121),(R u121 Z2940 121),Z4031⟩⟩,⟨⟨Z459,Z1497,Z2335,Z3204⟩,⟨(R u70 Z676 70),(R u65 Z1675 65),(R Z2460 u64 64),Z3425⟩,⟨Z991,(R u6 Z1921 6),Z2677,Z3787⟩,⟨Z1370,Z2160,Z2998,Z4054⟩⟩,⟨⟨(R u107 Z507 107),Z1522,Z2360,Z3245⟩,⟨(R u71 Z727 71),(R u100 Z1730 100),Z2486,Z3569⟩,⟨(R u71 Z1142 71),(R u7 Z1967 7),Z2796,Z3860⟩,⟨Z1386,(R u107 Z2219 107),(R u121 Z3040 121),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4133,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1412,Z2261,Z3102⟩,⟨Z569,(R u93 Z1571 93),Z2385,(R Z3312 u120 120)⟩,⟨(R Z789 u72 72),(R u100 Z1835 100),Z2583,Z3645⟩,⟨(R u121 Z1258 121),(R u100 Z2048 100),(R u57 Z2924 57),Z4015⟩⟩,⟨⟨⟨Z417,(R (R Z4154 u56 56) u120 120),Z417,Z417⟩,(R u93 Z1457 93),Z2309,Z3158⟩,⟨(R u6 Z647 6),Z1620,(R u107 Z2419 107),Z3373⟩,⟨(R (R Z948 u67 67) u81 81),Z1883,Z2642,Z3758⟩,⟨Z1322,Z2126,(R u121 Z2944 121),Z4037⟩⟩,⟨⟨(R Z468 u66 66),(R u93 Z1508 93),Z2340,Z3208⟩,⟨(R u7 Z694 7),(R u65 Z1684 65),Z2464,Z3439⟩,⟨Z998,(R u70 Z1935 70),(R u100 Z2687 100),Z3803⟩,⟨Z1374,Z2166,(R u57 Z3003 57),(R (R Z4059 u56 56) u120 120)⟩⟩,⟨⟨(R u107 Z519 107),Z1533,Z2365,Z3259⟩,⟨Z746,(R Z1744 u66 66),(R u121 Z2528 121),Z3575⟩,⟨(R u71 Z1155 71),(R u7 Z1977 7),(R (R Z2802 u117 117) u120 120),Z3864⟩,⟨Z1390,Z2223,(R (R Z3074 u58 58) u64 64),Z4094⟩⟩⟩,⟨⟨⟨⟨(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u23 23),Z4139,(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u23 23),(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u23 23)⟩,Z1416,Z2265,(R u57 Z3106 57)⟩,⟨Z578,(R u93 Z1576 93),Z2396,(R Z3316 u120 120)⟩,⟨Z886,(R u100 Z1846 100),Z2590,Z3707⟩,⟨(R (R Z1292 u25 25) u58 58),(R u121 (R u107 Z2093 107) 121),(R u121 Z2932 121),Z4021⟩⟩,⟨⟨⟨Z440,(R (R Z4162 u56 56) u120 120),Z440,Z440⟩,(R u93 (R Z1476 u85 85) 93),Z2324,(R (R Z3184 u58 58) u64 64)⟩,⟨(R u6 Z653 6),Z1634,Z2424,Z3380⟩,⟨(R (R Z975 u18 18) u19 19),(R (R Z1902 u69 69) u117 117),Z2646,Z3763⟩,⟨(R Z1347 u19 19),(R Z2140 u58 58),(R u121 Z2975 121),Z4042⟩⟩,⟨⟨(R Z473 u66 66),(R u93 Z1512 93),Z2345,Z3231⟩,⟨(R u7 Z704 7),Z1710,Z2470,Z3512⟩,⟨Z1003,(R u70 Z1944 70),(R Z2695 u120 120),Z3830⟩,⟨Z1378,(R u107 Z2202 107),(R u121 Z3026 121),Z4064⟩⟩,⟨⟨Z531,Z1553,Z2369,Z3263⟩,⟨Z755,(R u107 (R u100 Z1774 100) 107),(R (R Z2564 u18 18) u49 49),Z3599⟩,⟨(R (R (R (R Z1187 u8 8) u22 22) u23 23) u56 56),(R u71 Z1993 71),(R u53 Z2817 53),Z3874⟩,⟨Z1394,Z2242,Z3085,Z4099⟩⟩⟩,⟨⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4144,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1420,(R u100 Z2269 100),(R u57 Z3117 57)⟩,⟨(R u93 Z612 93),Z1587,Z2410,Z3333⟩,⟨(R (R Z895 u66 66) u81 81),(R u100 Z1850 100),(R Z2615 u49 49),Z3715⟩,⟨Z1309,(R u121 (R u107 Z2102 107) 121),(R u121 Z2936 121),Z4026⟩⟩,⟨⟨⟨Z451,Z4166,Z451,Z451⟩,(R u93 (R Z1480 u85 85) 93),Z2328,Z3196⟩,⟨(R u70 Z668 70),Z1638,Z2435,Z3386⟩,⟨Z981,(R u6 Z1912 6),Z2656,Z3780⟩,⟨Z1356,Z2154,(R u121 Z2979 121),Z4047⟩⟩,⟨⟨Z501,(R u93 Z1517 93),Z2356,(R Z3236 u64 64)⟩,⟨(R u71 Z720 71),(R u100 Z1722 100),Z2482,Z3563⟩,⟨(R u70 Z1100 70),(R u70 Z1950 70),(R u53 Z2758 53),Z3840⟩,⟨Z1382,(R u107 Z2214 107),(R u121 Z3036 121),Z4070⟩⟩,⟨⟨Z555,(R u93 Z1562 93),Z2376,Z3296⟩,⟨Z771,(R u107 (R u100 Z1780 100) 107),Z2570,Z3613⟩,⟨Z1200,(R u71 Z2000 71),Z2849,Z3878⟩,⟨Z1404,(R u107 Z2253 107),Z3091,Z4115⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458785 ok2458785)
