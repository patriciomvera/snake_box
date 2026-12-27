import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2223197 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 13872528070709319761976) (lf 548869) (lf 548869)) (node (lf 127005875314855) (lf 1187845) (lf 127005875314855) (lf 127005875314855)) (lf 106115691372703) (lf 1558297154291458122)) (node (node (lf 1433735) (lf 70927023808625) (lf 1433735) (lf 1433735)) (node (lf 15906250925) (lf 17046683655) (lf 15906250925) (lf 15906250925)) (lf 13758963909) (lf 122610245099679)) (node (node (lf 84628054252200188107210772) (lf 3293455) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685090981) (lf 123157516910646) (lf 12685090981) (lf 12685090981)) (lf 13893198019) (lf 62129454243941)) (node (node (lf 12819112095) (lf 3342673) (lf 12819112095) (lf 12819112095)) (node (lf 1414164371881811994) (lf 136354877866086) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 8855446076609906933904) (lf 1135039063399170220))) (node (node (node (lf 565253) (lf 17114816731) (lf 565253) (lf 565253)) (node (lf 89464347826474012186542088) (lf 14362386518) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9371806279240076607646) (lf 68725987057755)) (node (node (lf 1812127763) (lf 141304359002361) (lf 1812127763) (lf 1812127763)) (node (lf 16040468655) (lf 14630469649) (lf 16040468655) (lf 16040468655)) (lf 127008023060679) (lf 106389051217826615441096736)) (node (node (lf 50031738740763) (lf 3211553) (lf 50031738740763) (lf 50031738740763)) (node (lf 11437260579666835849238) (lf 138550948364346) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 15906480331) (lf 66528037642313)) (node (node (lf 53330676293657) (lf 3490145) (lf 53330676293657) (lf 53330676293657)) (lf 9224218816401005428890) (lf 12617996333166656798742) (lf 132507192058063))) (node (node (node (lf 79790579942186610048679940) (lf 141304224653501) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6789194545579406164104) (lf 17046741118) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744825) (lf 139103322218701)) (node (node (lf 1253525) (lf 141303956250817) (lf 1253525) (lf 1253525)) (node (lf 62126769446953) (lf 92369177608216) (lf 62126769446953) (lf 62126769446953)) (lf 99135164195684672269221896) (lf 9445746397716005126304)) (node (node (lf 981886983818403986) (lf 3506487) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 66524279136297) (lf 126457259802696) (lf 66524279136297) (lf 66524279136297)) (lf 6375989319) (lf 1080992019110232232)) (node (node (lf 2886000675) (lf 3441009) (lf 2886000675) (lf 2886000675)) (lf 139100906021037) (lf 66526426882121) (lf 62129856716849))) (node (node (node (lf 1286277) (lf 141304358985951) (lf 1286277) (lf 1286277)) (node (lf 837765199746654370) (lf 14362001415) (lf 837765199746654370) (lf 837765199746654370)) (lf 4765294659) (lf 52232909938719)) (node (node (lf 118208171548823) (lf 3514795) (lf 118208171548823) (lf 118208171548823)) (node (lf 8855301943827363070096) (lf 105564391079976) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 7969930299079227113608) (lf 13208364209916567142438)) (node (node (lf 14832378013) (lf 3522881) (lf 14832378013) (lf 14832378013)) (node (lf 136901614297241) (lf 131956025983066) (lf 136901614297241) (lf 136901614297241)) (lf 62128917192783) (lf 1126030764565676202)) (node (node (lf 11611218085) (lf 3391869) (lf 11611218085) (lf 11611218085)) (lf 35738356211743) (lf 15101272265) (lf 9445818464107210014928)))) (node (node (node (node (lf 1597573) (lf 136904835801273) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 10201636888) (lf 127005875364007) (lf 127005875364007)) (lf 105015911309487) (lf 122610379350219)) (node (node (lf 1695919) (lf 70927023743041) (lf 1695919) (lf 1695919)) (node (lf 8707709976289488486564) (lf 11274616849) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56629748359235) (lf 140202699579551)) (node (node (lf 101715094462613) (lf 3162391) (lf 101715094462613) (lf 101715094462613)) (node (lf 103366442500260) (lf 136351656640566) (lf 103366442500260) (lf 103366442500260)) (lf 1679437) (lf 66528037642343)) (node (node (lf 14966579355) (lf 3473751) (lf 14966579355) (lf 14966579355)) (node (lf 105016045559979) (lf 138554572243056) (lf 105016045559979) (lf 105016045559979)) (lf 14564237461) (lf 62129856897071))) (node (node (node (lf 1613957) (lf 16846119099) (lf 1613957) (lf 1613957)) (node (lf 92919941079177) (lf 15033475168) (lf 92919941079177) (lf 92919941079177)) (lf 35738222010417) (lf 12839492372788972978204)) (node (node (lf 12013707411) (lf 141304358969585) (lf 12013707411) (lf 12013707411)) (node (lf 12819226791) (lf 819217) (lf 12819226791) (lf 12819226791)) (lf 127008023109831) (lf 106390194929469984315408416)) (node (node (lf 102815008792731) (lf 3424553) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015642841239) (lf 119859653066816) (lf 105015642841239) (lf 105015642841239)) (lf 14832738501) (lf 136905372803303)) (node (node (lf 123705863954585) (lf 3391845) (lf 123705863954585) (lf 123705863954585)) (lf 35738222026781) (lf 1540282755446259734) (lf 17114718439))) (node (node (node (lf 6198790635083801870468) (lf 1153060609606910140) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118009301034107016) (lf 10200743943) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197728441) (lf 9298167940976811278492)) (node (node (lf 47830433718291) (lf 9482761497348356702400) (lf 47830433718291) (lf 47830433718291)) (node (lf 106114751783085) (lf 109961363914776) (lf 106114751783085) (lf 106114751783085)) (lf 114912455614661) (lf 15504007363)) (node (node (lf 4093878299) (lf 3440955) (lf 4093878299) (lf 4093878299)) (node (lf 66524816023577) (lf 139651399532616) (lf 66524816023577) (lf 66524816023577)) (lf 14027448519) (lf 16040960203)) (node (node (lf 11476983971) (lf 3539313) (lf 11476983971) (lf 11476983971)) (lf 16980123837) (lf 53332287234073) (lf 111225898279995991999184944))) (node (node (node (lf 1679517) (lf 141304358756543) (lf 1679517) (lf 1679517)) (node (lf 4094009387) (lf 15033171975) (lf 4094009387) (lf 4094009387)) (lf 13624713411) (lf 69825364418591)) (node (node (lf 118209782145171) (lf 3227913) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466515) (lf 123156577386536) (lf 1466515) (lf 1466515)) (lf 8560262142083443753096) (lf 128108608643239)) (node (node (lf 8117414157133615939732) (lf 3227975) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12416524441) (lf 15033204832) (lf 12416524441) (lf 12416524441)) (lf 62128917192777) (lf 68727060930661)) (node (node (lf 56627600613411) (lf 3359103) (lf 56627600613411) (lf 56627600613411)) (lf 34638576148511) (lf 14564270233) (lf 9445818464106941382832)))) (node (node (node (node (lf 1335443) (lf 136904768684216) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 12214902838) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200551866527) (lf 122610245001371)) (node (node (lf 270353) (lf 70926889590849) (lf 270353) (lf 270353)) (node (lf 7449485359) (lf 12482723857) (lf 7449485359) (lf 7449485359)) (lf 56630687883331) (lf 9371954918371161129118)) (node (node (lf 7969714099905612644488) (lf 3473689) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103366442385556) (lf 109963645616186) (lf 103366442385556) (lf 103366442385556)) (lf 7315497035) (lf 66527500754985)) (node (node (lf 8191210140627843104918) (lf 3391835) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 103916399583387) (lf 139654889193596) (lf 103916399583387) (lf 103916399583387)) (lf 14765719700) (lf 69826438291503))) (node (node (node (lf 319495) (lf 68726792364093) (lf 319495) (lf 319495)) (node (lf 128105521160359) (lf 15436128358) (lf 128105521160359) (lf 128105521160359)) (lf 96718788228421268288241696) (lf 14832853197)) (node (node (lf 801725406134829203) (lf 141304358772929) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 1450033) (lf 16107044881) (lf 1450033) (lf 1450033)) (lf 8486466157489772093574) (lf 141302345490649)) (node (node (lf 120409073885339) (lf 3195179) (lf 120409073885339) (lf 120409073885339)) (node (lf 828762948696850582) (lf 131954281152576) (lf 828762948696850582) (lf 828762948696850582)) (lf 1695823) (lf 136904835915945)) (node (node (lf 123708011454617) (lf 3457383) (lf 123708011454617) (lf 123708011454617)) (lf 11658900736126696652828) (lf 122060287959190) (lf 17114718383))) (node (node (node (lf 368657) (lf 2089087) (lf 368657) (lf 368657)) (node (lf 102816082665643) (lf 12214255623) (lf 102816082665643) (lf 102816082665643)) (lf 141300197630113) (lf 69825498701915)) (node (node (lf 47830836371475) (lf 3219847) (lf 47830836371475) (lf 47830836371475)) (node (lf 106114751766697) (lf 10201366552) (lf 106114751766697) (lf 106114751766697)) (lf 128107132035271) (lf 7315693605)) (node (node (lf 4093878293) (lf 3309885) (lf 4093878293) (lf 4093878293)) (node (lf 12416639145) (lf 126458199326806) (lf 12416639145) (lf 12416639145)) (lf 14966972619) (lf 15906463915)) (node (node (lf 15235113123) (lf 3424633) (lf 15235113123) (lf 15235113123)) (lf 16980091037) (lf 14564384969) (lf 111225898279994892218925104))) (node (node (node (lf 385041) (lf 1153061709118554302) (lf 385041) (lf 385041)) (node (lf 7315267629) (lf 15435874311) (lf 7315267629) (lf 7315267629)) (lf 15235375299) (lf 123710025195679)) (node (node (lf 7896026202252887867526) (lf 3244301) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12550824099) (lf 136350717116456) (lf 12550824099) (lf 12550824099)) (lf 1486237360290619458) (lf 131407143297191)) (node (node (lf 4228128799) (lf 3457353) (lf 4228128799) (lf 4228128799)) (node (lf 136902151184553) (lf 138553498501216) (lf 136902151184553) (lf 136902151184553)) (lf 132505178595533) (lf 13429788191944442740780)) (node (node (lf 30239724199971) (lf 3473791) (lf 30239724199971) (lf 30239724199971)) (lf 69823216672815) (lf 136904298930329) (lf 1859763)))) (node (node (node (node (lf 1089541) (lf 2072827) (lf 1089541) (lf 1089541)) (node (lf 57727112241161) (lf 12885991488) (lf 57727112241161) (lf 57727112241161)) (lf 9371810785588751548590) (lf 1126020867820175514)) (node (node (lf 1319057) (lf 70926621089889) (lf 1319057) (lf 1319057)) (node (lf 7449600047) (lf 13422362641) (lf 7449600047) (lf 7449600047)) (lf 118210990497987) (lf 53332690051105)) (node (node (lf 1269787) (lf 3244315) (lf 1269787) (lf 1269787)) (node (lf 34638307581975) (lf 12483067962) (lf 34638307581975) (lf 34638307581975)) (lf 7315628109) (lf 62129454227497)) (node (node (lf 53330676293663) (lf 3375457) (lf 53330676293663) (lf 53330676293663)) (lf 7010609527555859234970) (lf 1761367) (lf 17114734831))) (node (node (node (lf 1368199) (lf 141304224768189) (lf 1368199) (lf 1368199)) (node (lf 128104447385737) (lf 16644087928) (lf 128104447385737) (lf 128104447385737)) (lf 106115691421881) (lf 139103053766813)) (node (node (lf 10268876947) (lf 141304224686305) (lf 10268876947) (lf 10268876947)) (node (lf 62126769446959) (lf 16912449553) (lf 62126769446959) (lf 62126769446959)) (lf 57729796874311) (lf 141302345441441)) (node (node (lf 120409073868947) (lf 3359031) (lf 120409073868947) (lf 120409073868947)) (node (lf 35737953558569) (lf 117661166649416) (lf 35737953558569) (lf 35737953558569)) (lf 7449747535) (lf 132506789159081)) (node (node (lf 8265006124671624741008) (lf 3285391) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 139101174472891) (lf 1777753) (lf 1974385))) (node (node (node (lf 9887797121271134814212) (lf 1720445434923302974) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12550774955) (lf 12885426183) (lf 12550774955) (lf 12550774955)) (lf 9445602264933595480224) (lf 53332690001951)) (node (node (lf 87421443301523) (lf 3326211) (lf 87421443301523) (lf 87421443301523)) (node (lf 7084346957107568115856) (lf 138548666662936) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128107132035269) (lf 61029808136231)) (node (node (lf 12684861595) (lf 3408193) (lf 12684861595) (lf 12684861595)) (node (lf 106115288719513) (lf 139652339056726) (lf 106115288719513) (lf 106115288719513)) (lf 16040845519) (lf 15235375275)) (node (node (lf 10773096719422698307588) (lf 3539321) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 35738356244527) (lf 123709622509721) (lf 141303419363537))) (node (node (node (lf 1302673) (lf 2105473) (lf 1302673) (lf 1302673)) (node (lf 12684992683) (lf 16643981319) (lf 12684992683) (lf 12684992683)) (lf 55530505183301) (lf 140202833862863)) (node (node (lf 31338296188951) (lf 3162383) (lf 31338296188951) (lf 31338296188951)) (node (lf 12416606357) (lf 105565330604086) (lf 12416606357) (lf 12416606357)) (lf 120410282221763) (lf 1044962122311188646)) (node (node (lf 6375858207) (lf 3195211) (lf 6375858207) (lf 6375858207)) (node (lf 1531963) (lf 16643981412) (lf 1531963) (lf 1531963)) (lf 132506252353737) (lf 16980484301)) (node (node (lf 100616656707747) (lf 1105925) (lf 100616656707747) (lf 100616656707747)) (lf 106115691405487) (lf 52233044189259) (lf 1024101))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 141303956185305) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100617059360931) (lf 1089553) (lf 100617059360931) (lf 100617059360931)) (lf 140200686117047) (lf 1558297154291458074)) (node (node (lf 1695879) (lf 70927023808609) (lf 1695879) (lf 1695879)) (node (lf 12684992677) (lf 17046757502) (lf 12684992677) (lf 12684992677)) (lf 918844288368394372) (lf 140202699612367)) (node (node (lf 84628054252196339615170568) (lf 3326223) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12685090965) (lf 12214632502) (lf 12685090965) (lf 12685090965)) (lf 14698537163) (lf 66527500755045)) (node (node (lf 14966595743) (lf 3359063) (lf 14966595743) (lf 14966595743)) (node (lf 11584834534455803985946) (lf 138553901154406) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 8855446076609772716176) (lf 1957999))) (node (node (node (lf 1122437) (lf 17114816699) (lf 1122437) (lf 1122437)) (node (lf 89464347826477860678582280) (lf 14630469637) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1581121) (lf 53332555816989)) (node (node (lf 1234000593027235859) (lf 141304359002353) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 11745452199) (lf 14630920282) (lf 11745452199) (lf 11745452199)) (lf 118211393151171) (lf 106390194929471084095537184)) (node (node (lf 50031738707987) (lf 3277089) (lf 50031738707987) (lf 50031738707987)) (node (lf 1396149973036613654) (lf 139650460008506) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 14027432133) (lf 66528037642281)) (node (node (lf 87045020344130017658339344) (lf 3514795) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 9224227823600260169882) (lf 1540282755513507862) (lf 132507192058031))) (node (node (node (lf 79791760533807327459983364) (lf 141304224522429) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560081976655523119240) (lf 1187847) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744817) (lf 139103322218653)) (node (node (lf 1286293) (lf 141303956119745) (lf 1286293) (lf 1286293)) (node (lf 91880723694654925561987088) (lf 100065759117336) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 99135754527523827993837576) (lf 9445746397715736690848)) (node (node (lf 981886983952621714) (lf 3522871) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 66524279136281) (lf 131954818023496) (lf 66524279136281) (lf 66524279136281)) (lf 7449731143) (lf 1117020816129196200)) (node (node (lf 11208532131) (lf 3457393) (lf 11208532131) (lf 11208532131)) (lf 139100906021021) (lf 48934106505241) (lf 62129722499121))) (node (node (node (lf 1417349) (lf 141304358985919) (lf 1417349) (lf 1417349)) (node (lf 1417261) (lf 14362402902) (lf 1417261) (lf 1417261)) (lf 5033730115) (lf 69825364451407)) (node (node (lf 118209782161559) (lf 3547567) (lf 118209782161559) (lf 118209782161559)) (node (lf 1499315) (lf 109962437656616) (lf 1499315) (lf 1499315)) (lf 8560226109437932765320) (lf 1612349146650951718)) (node (node (lf 12684861589) (lf 3547567) (lf 12684861589) (lf 12684861589)) (node (lf 12953526441) (lf 136354072559706) (lf 12953526441) (lf 12953526441)) (lf 53331750395977) (lf 1126029664382959786)) (node (node (lf 774711505958748292) (lf 3416479) (lf 774711505958748292) (lf 774711505958748292)) (lf 69823350956087) (lf 16711950553) (lf 9445818464107210014896)))) (node (node (node (node (lf 1204359) (lf 140754200363224) (lf 1204359) (lf 1204359)) (node (lf 6715398561535624495238) (lf 11274616837) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 105015911309471) (lf 138003676373211)) (node (node (lf 927837191354318982) (lf 70927023611969) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288719403) (lf 11275477032) (lf 3288719403) (lf 3288719403)) (lf 47834058006599) (lf 9371954918371161194702)) (node (node (lf 119307280507029) (lf 3277079) (lf 119307280507029) (lf 119307280507029)) (node (lf 103366442500244) (lf 138550679928886) (lf 103366442500244) (lf 103366442500244)) (lf 5436448843) (lf 62129454243913)) (node (node (lf 12819095703) (lf 3490135) (lf 12819095703) (lf 12819095703)) (node (lf 105016045559963) (lf 139654083887216) (lf 105016045559963) (lf 105016045559963)) (lf 14832672917) (lf 69826572574799))) (node (node (node (lf 1105927) (lf 2072701) (lf 1105927) (lf 1105927)) (node (lf 128104447402149) (lf 819205) (lf 128104447402149) (lf 128104447402149)) (lf 35737953509409) (lf 15101305051)) (node (node (lf 10403111059) (lf 141304358969569) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 1187940) (lf 16040452263) (lf 16040452263)) (lf 7896134315035445444742) (lf 123710025212113)) (node (node (lf 120407194837147) (lf 3457321) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015642742935) (lf 123158187999296) (lf 105015642742935) (lf 105015642742935)) (lf 15906480325) (lf 132506789404873)) (node (node (lf 106113677893785) (lf 3424613) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311931) (lf 122610110881991) (lf 16040911055))) (node (node (node (lf 7379382255801213173892) (lf 1153060609606779068) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1400875) (lf 10201653272) (lf 1400875) (lf 1400875)) (lf 141300197728433) (lf 1826911)) (node (node (lf 30238650343447) (lf 3162371) (lf 30238650343447) (lf 30238650343447)) (node (lf 106114751783081) (lf 117657945423896) (lf 106114751783081) (lf 106114751783081)) (lf 119310502125765) (lf 15504007331)) (node (node (lf 6241361947) (lf 3506491) (lf 6241361947) (lf 6241361947)) (node (lf 66524279021593) (lf 119861129461846) (lf 66524279021593) (lf 66524279021593)) (lf 14966989007) (lf 16040960171)) (node (node (lf 12013854883) (lf 3252619) (lf 12013854883) (lf 12013854883)) (lf 139101174472877) (lf 66526963769369) (lf 111225344864161882050265136))) (node (node (node (lf 1679533) (lf 140204578693311) (lf 1679533) (lf 1679533)) (node (lf 7315234859) (lf 15033491552) (lf 7315234859) (lf 7315234859)) (lf 15235326147) (lf 123710025195735)) (node (node (lf 118209782210711) (lf 3326217) (lf 118209782210711) (lf 118209782210711)) (node (lf 12550856883) (lf 11275108392) (lf 12550856883) (lf 12550856883)) (lf 1663051) (lf 131407277777095)) (node (node (lf 1302559) (lf 3342663) (lf 1302559) (lf 1302559)) (node (lf 16711622825) (lf 126458870415456) (lf 16711622825) (lf 16711622825)) (lf 101553310987325458780586000) (lf 62129722662989)) (node (node (lf 30239724216359) (lf 3383707) (lf 30239724216359) (lf 30239724216359)) (lf 69823216705591) (lf 16711884953) (lf 9445818463007429755056)))) (node (node (node (node (lf 1597587) (lf 1153058409375531192) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 12482723845) (lf 1384489) (lf 1384489)) (lf 140200551833775) (lf 1126021967399051466)) (node (node (lf 401425) (lf 70926889525345) (lf 401425) (lf 401425)) (node (lf 3154468903) (lf 12483436602) (lf 3154468903) (lf 3154468903)) (lf 56630687948871) (lf 9371954918370892693662)) (node (node (lf 7969822186296669536392) (lf 3490073) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1499191) (lf 117660227125306) (lf 1499191) (lf 1499191)) (lf 6241787981) (lf 57731273269289)) (node (node (lf 1318945) (lf 3440987) (lf 1318945) (lf 1318945)) (lf 105015911276699) (lf 14497120404) (lf 13503521126143398363182))) (node (node (node (lf 581639) (lf 14020102025498287898684) (lf 581639) (lf 581639)) (node (lf 128104447402121) (lf 16107044869) (lf 128104447402121) (lf 128104447402121)) (lf 96718788228421268288176160) (lf 16980353243)) (node (node (lf 1220629) (lf 141304224751857) (lf 1220629) (lf 1220629)) (node (lf 62125695688749) (lf 16107315312) (lf 62125695688749) (lf 62125695688749)) (lf 8486466157489704943750) (lf 123710025179297)) (node (node (lf 102815008776339) (lf 3260715) (lf 102815008776339) (lf 102815008776339)) (node (lf 855785096552431766) (lf 136352327729216) (lf 855785096552431766) (lf 855785096552431766)) (lf 5436465227) (lf 128108608430249)) (node (node (lf 7084274890716363292816) (lf 3506535) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 12953559227) (lf 118761685827734) (lf 140203773452495))) (node (node (node (lf 630801) (lf 69826438225983) (lf 630801) (lf 630801)) (node (lf 11745468587) (lf 12214919222) (lf 11745468587) (lf 11745468587)) (lf 7121298999747529801888) (lf 53332690034719)) (node (node (lf 47832446984211) (lf 3227907) (lf 47832446984211) (lf 47832446984211)) (node (lf 132503030833321) (lf 126454038577176) (lf 132503030833321) (lf 132503030833321)) (lf 128107668906183) (lf 59930162274341)) (node (node (lf 6241624093) (lf 3277119) (lf 6241624093) (lf 6241624093)) (node (lf 12416639129) (lf 131955757547606) (lf 12416639129) (lf 12416639129)) (lf 16040714443) (lf 16040878283)) (node (node (lf 8338730055520019054755) (lf 3449251) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9298023808194401632412) (lf 16711885015) (lf 141303419363565))) (node (node (node (lf 647185) (lf 1153061709118423230) (lf 647185) (lf 647185)) (node (lf 7315365933) (lf 15436144742) (lf 7315365933) (lf 7315365933)) (lf 1017924579749298371) (lf 123710025162959)) (node (node (lf 7896026205551489900678) (lf 3260685) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12550824083) (lf 138549740404776) (lf 12550824083) (lf 12550824083)) (lf 113813212455107) (lf 1071984270166999238)) (node (node (lf 2080595991) (lf 3490121) (lf 2080595991) (lf 2080595991)) (node (lf 136902151184537) (lf 139653010145376) (lf 136902151184537) (lf 136902151184537)) (lf 123709085556937) (lf 16980517101)) (node (node (lf 56628003266595) (lf 3506559) (lf 56628003266595) (lf 56628003266595)) (lf 69823216672799) (lf 136903761928345) (lf 16779067570)))) (node (node (node (node (lf 73733) (lf 16980599003) (lf 73733) (lf 73733)) (node (lf 57727649128457) (lf 13422362629) (lf 57727649128457) (lf 57727649128457)) (lf 9371810785588751548574) (lf 1126021967331803290)) (node (node (lf 1450129) (lf 70926621089857) (lf 1450129) (lf 1450129)) (node (lf 11879702699) (lf 13422960712) (lf 11879702699) (lf 11879702699)) (lf 127007083520195) (lf 53332689952801)) (node (node (lf 50029859676187) (lf 3277083) (lf 50029859676187) (lf 50029859676187)) (node (lf 1396149973103861798) (lf 126456320278586) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 14027432139) (lf 66527500738633)) (node (node (lf 35736342732825) (lf 3408225) (lf 35736342732825) (lf 35736342732825)) (lf 9224227824150620029098) (lf 52232775720983) (lf 16175194319))) (node (node (node (lf 1630343) (lf 139105067180253) (lf 1630343) (lf 1630343)) (node (lf 101716705222793) (lf 16912449541) (lf 101716705222793) (lf 101716705222793)) (lf 141300197744829) (lf 15101305037)) (node (node (lf 1220755) (lf 141304224686273) (lf 1220755) (lf 1220755)) (node (lf 35737416605737) (lf 16912621692) (lf 35737416605737) (lf 35737416605737)) (lf 44535120453641) (lf 9445746397716005191888)) (node (node (lf 837756402579759250) (lf 3408183) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35737953558553) (lf 119860189937736) (lf 35737953558553) (lf 35737953558553)) (lf 5302214727) (lf 136904835670185)) (node (node (lf 8265006124671490523280) (lf 3309935) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 12685107373) (lf 53332287348809) (lf 70926084202605))) (node (node (node (lf 1286289) (lf 14093889002892771967038) (lf 1286289) (lf 1286289)) (node (lf 11745452195) (lf 12886007872) (lf 11745452195) (lf 11745452195)) (lf 9445602264933327044768) (lf 69825498701903)) (node (node (lf 100615582834835) (lf 3350935) (lf 100615582834835) (lf 100615582834835)) (node (lf 8855234388183685070992) (lf 139648178307096) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128107668906181) (lf 1612349146718330950)) (node (node (lf 14832345243) (lf 3440961) (lf 14832345243) (lf 14832345243)) (node (lf 136902151184567) (lf 123159932829786) (lf 136902151184567) (lf 136902151184567)) (lf 8781650092566125297862) (lf 1126030764565872842)) (node (node (lf 95119098552483) (lf 3187075) (lf 95119098552483) (lf 95119098552483)) (lf 35738356244511) (lf 136903762043081) (lf 141303419363505))) (node (node (node (lf 1433745) (lf 70927023841393) (lf 1433745) (lf 1433745)) (node (lf 15906218155) (lf 16644104312) (lf 15906218155) (lf 15906218155)) (lf 11953940561512599404548) (lf 140202833862815)) (node (node (lf 48930482233367) (lf 3211535) (lf 48930482233367) (lf 48930482233367)) (node (lf 12685041829) (lf 109963377180726) (lf 12685041829) (lf 12685041829)) (lf 13758980291) (lf 1071984270166769830)) (node (node (lf 86441664369572614550798358) (lf 3342667) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 34638710399003) (lf 16912449636) (lf 34638710399003) (lf 34638710399003)) (lf 8265082710607389065360) (lf 16980484269)) (node (node (lf 127004935774371) (lf 1089543) (lf 127004935774371) (lf 127004935774371)) (lf 106115691405471) (lf 52233044189211) (lf 2039929))))) (node (node (node (node (node (lf 1204357) (lf 141303956185273) (lf 1204357) (lf 1204357)) (node (lf 127005338427555) (lf 1187973) (lf 127005338427555) (lf 127005338427555)) (lf 140200686117039) (lf 12765570287955624935450)) (node (node (lf 1433759) (lf 70927023808577) (lf 1433759) (lf 1433759)) (node (lf 15906218149) (lf 10200743953) (lf 15906218149) (lf 15906218149)) (lf 1630279) (lf 140202699612319)) (node (node (lf 84628054252200188107210760) (lf 3424531) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416491669) (lf 126456051843126) (lf 12416491669) (lf 12416491669)) (lf 14698504387) (lf 57731273498697)) (node (node (lf 10671579287) (lf 3408215) (lf 10671579287) (lf 10671579287)) (node (lf 1414163272302936090) (lf 139653412798566) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 14832836805) (lf 69826572574823))) (node (node (node (lf 1220741) (lf 2056411) (lf 1220741) (lf 1220741)) (node (lf 89464347826477860678565896) (lf 14630821978) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 35738356228129) (lf 68725987057741)) (node (node (lf 10134659219) (lf 141304359002337) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 15033171985) (lf 12819226795) (lf 12819226795)) (lf 127007486173379) (lf 106390194929471084095471648)) (node (node (lf 10404224882845128286226) (lf 3227941) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 105015777091735) (lf 109964048269376) (lf 105015777091735) (lf 105015777091735)) (lf 14832771277) (lf 62129453998121)) (node (node (lf 106113677910173) (lf 3539297) (lf 106113677910173) (lf 106113677910173)) (lf 1548349) (lf 1540279456911376406) (lf 140203907735759))) (node (node (node (lf 79791760605864921497911300) (lf 139104127525053) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118005452542083208) (lf 1105937) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197744801) (lf 16980353229)) (node (node (lf 1237015) (lf 9482770506746634698944) (lf 1237015) (lf 1237015)) (node (lf 91882494649641645491191824) (lf 102264782405656) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 99135754527527676485877768) (lf 9445746396616225063072)) (node (node (lf 1286173) (lf 3178809) (lf 1286173) (lf 1286173)) (node (lf 35737953443865) (lf 136352864600136) (lf 35737953443865) (lf 35737953443865)) (lf 7449862223) (lf 1117024664621220008)) (node (node (lf 11476967587) (lf 3482023) (lf 11476967587) (lf 11476967587)) (lf 12953559213) (lf 66526426882073) (lf 62129454063665))) (node (node (node (lf 1679493) (lf 141304358887647) (lf 1679493) (lf 1679493)) (node (lf 3288703019) (lf 14630469639) (lf 3288703019) (lf 3288703019)) (lf 5033746499) (lf 69825364451359)) (node (node (lf 100615985488019) (lf 3383707) (lf 100615985488019) (lf 100615985488019)) (node (lf 1532083) (lf 117659019165736) (lf 1532083) (lf 1532083)) (lf 8560262138234951729288) (lf 131407277777123)) (node (node (lf 14832345237) (lf 3178821) (lf 14832345237) (lf 14832345237)) (node (lf 12953526425) (lf 138553095848026) (lf 12953526425) (lf 12953526425)) (lf 62127843418185) (lf 1126030763894587562)) (node (node (lf 1368103) (lf 3441021) (lf 1368103) (lf 1368103)) (lf 69823350956079) (lf 15101272217) (lf 8892402629997261095088)))) (node (node (node (node (lf 1335431) (lf 140754200363192) (lf 1335431) (lf 1335431)) (node (lf 8486285992611741450374) (lf 11275378728) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200551866551) (lf 122610379350171)) (node (node (lf 1187857) (lf 70926889590897) (lf 1187857) (lf 1187857)) (node (lf 3288719399) (lf 12214255633) (lf 3288719399) (lf 3288719399)) (lf 56630151028807) (lf 8265145767599913156766)) (node (node (lf 101715631349909) (lf 3375385) (lf 101715631349909) (lf 101715631349909)) (node (lf 101167016476820) (lf 139650191573046) (lf 101167016476820) (lf 101167016476820)) (lf 5167996997) (lf 62129454243881)) (node (node (lf 14966579351) (lf 3539287) (lf 14966579351) (lf 14966579351)) (node (lf 103916399648939) (lf 138555109113976) (lf 103916399648939) (lf 103916399648939)) (lf 14765719748) (lf 69826572574767))) (node (node (node (lf 73735) (lf 8389501021) (lf 73735) (lf 73735)) (node (lf 101716705222823) (lf 1089636) (lf 101716705222823) (lf 101716705222823)) (lf 96716463925156082222497824) (lf 123709890977997)) (node (node (lf 12013723795) (lf 141304358969537) (lf 12013723795) (lf 12013723795)) (node (lf 16040583343) (lf 15435874321) (lf 16040583343) (lf 16040583343)) (lf 8486430125394151096454) (lf 141302345490653)) (node (node (lf 102814874558611) (lf 3506473) (lf 102814874558611) (lf 102814874558611)) (node (lf 855785096552530086) (lf 12885721152) (lf 855785096552530086) (lf 855785096552530086)) (lf 15906611405) (lf 132506789404841)) (node (node (lf 123705863938201) (lf 3359079) (lf 123705863938201) (lf 123705863938201)) (lf 68723839311917) (lf 122609976533143) (lf 16040911023))) (node (node (node (lf 7379454313395251101828) (lf 1139548160517701820) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 32438613270563) (lf 11274616839) (lf 32438613270563) (lf 32438613270563)) (lf 141300197728417) (lf 53332690034775)) (node (node (lf 47830836387863) (lf 3187075) (lf 47830836387863) (lf 47830836387863)) (node (lf 132503030849705) (lf 119856968712216) (lf 132503030849705) (lf 132503030849705)) (lf 128106595147973) (lf 1859779)) (node (node (lf 4093911069) (lf 3522875) (lf 4093911069) (lf 4093911069)) (node (lf 11511308765289750265880) (lf 123159664394326) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 16040730831) (lf 15906660555)) (node (node (lf 15235080355) (lf 3375481) (lf 15235080355) (lf 15235080355)) (lf 139101174472861) (lf 66526426767385) (lf 111225898279995991998988336))) (node (node (node (lf 918828892453732484) (lf 140203773386943) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3288703013) (lf 819207) (lf 3288703013) (lf 3288703013)) (lf 13624729795) (lf 123710025195727)) (node (node (lf 6715326495144419672198) (lf 3178765) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282388643) (lf 126455112319016) (lf 12282388643) (lf 12282388643)) (lf 1486230763086635074) (lf 128108608413863)) (node (node (lf 2214846491) (lf 3375433) (lf 2214846491) (lf 2214846491)) (node (lf 16711622809) (lf 131956428636256) (lf 16711622809) (lf 16711622809)) (lf 101553901283135817486237712) (lf 62129722662957)) (node (node (lf 56628003282983) (lf 3408255) (lf 56628003282983) (lf 56628003282983)) (lf 69823216705583) (lf 136904298930377) (lf 2056419)))) (node (node (node (node (lf 1597603) (lf 1153058409375531192) (lf 1597603) (lf 1597603)) (node (lf 22542605918217) (lf 12483338298) (lf 22542605918217) (lf 22542605918217)) (lf 140200551833759) (lf 1126021967399051418)) (node (node (lf 663569) (lf 70926889525313) (lf 663569) (lf 663569)) (node (lf 4228243495) (lf 12885426193) (lf 4228243495) (lf 4228243495)) (lf 98530627489893313900199942) (lf 9371950412022486253726)) (node (node (lf 7969822190145161576584) (lf 3522841) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 34638441930775) (lf 119859250413626) (lf 34638441930775) (lf 34638441930775)) (lf 7315529805) (lf 66528037642341)) (node (node (lf 35736342749209) (lf 3277149) (lf 35736342749209) (lf 35736342749209)) (lf 105015911211163) (lf 14765555860) (lf 13503584176538181550126))) (node (node (node (lf 1122439) (lf 141304224768237) (lf 1122439) (lf 1122439)) (node (lf 97318121808009) (lf 16107217008) (lf 97318121808009) (lf 97318121808009)) (lf 96718788228421268019740704) (lf 14832853149)) (node (node (lf 1243008891927830532) (lf 141304224751841) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 35737416622121) (lf 16643981329) (lf 35737416622121) (lf 35737416622121)) (lf 1646665) (lf 141302345490641)) (node (node (lf 120407194820755) (lf 3178801) (lf 120407194820755) (lf 120407194820755)) (node (lf 855784546461073558) (lf 138551351017536) (lf 855784546461073558) (lf 855784546461073558)) (lf 5436465223) (lf 136905372803273)) (node (node (lf 8264866511433774596240) (lf 3539303) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115557187757) (lf 999917878962077846) (lf 140203773452463))) (node (node (node (lf 630789) (lf 1720445434923434078) (lf 630789) (lf 630789)) (node (lf 102815948431523) (lf 12482723847) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933595545776) (lf 53332690001999)) (node (node (lf 47832447049751) (lf 3252619) (lf 47832447049751) (lf 47832447049751)) (node (lf 132504104607917) (lf 131951596797976) (lf 132504104607917) (lf 132504104607917)) (lf 119310502125705) (lf 13134568226422339960868)) (node (node (lf 10805813403) (lf 3350935) (lf 10805813403) (lf 10805813403)) (node (lf 16711622839) (lf 136353804124246) (lf 16711622839) (lf 16711622839)) (lf 14966972615) (lf 16040878251)) (node (node (lf 1351717) (lf 3473785) (lf 1351717) (lf 1351717)) (lf 1564735) (lf 14564384921) (lf 141303419363561))) (node (node (node (lf 647199) (lf 1153061708313116862) (lf 647199) (lf 647199)) (node (lf 11879686315) (lf 16107044871) (lf 11879686315) (lf 11879686315)) (lf 1613893) (lf 140202833862871)) (node (node (lf 7896026205551422750854) (lf 3293453) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12685090995) (lf 139649252048936) (lf 12685090995) (lf 12685090995)) (lf 120410416455883) (lf 1071984270166999206)) (node (node (lf 4228112411) (lf 3539273) (lf 4228112411) (lf 4228112411)) (node (lf 136901614182553) (lf 15435874404) (lf 136901614182553) (lf 136901614182553)) (lf 132505178579145) (lf 16175177933)) (node (node (lf 56628540137507) (lf 3539327) (lf 56628540137507) (lf 56628540137507)) (lf 96111964126363120197550110) (lf 9150593986187843141784) (lf 1024121)))) (node (node (node (node (lf 172037) (lf 16980598971) (lf 172037) (lf 172037)) (node (lf 89464347826477860678582308) (lf 13422862408) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9371810785588751483038) (lf 1810525)) (node (node (lf 1712273) (lf 70926620958785) (lf 1712273) (lf 1712273)) (node (lf 11879702695) (lf 14362001425) (lf 11879702695) (lf 11879702695)) (lf 118211393167559) (lf 53332555800657)) (node (node (lf 50031738724379) (lf 3440927) (lf 50031738724379) (lf 50031738724379)) (node (lf 1396149973103861782) (lf 131953878499386) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 13758980293) (lf 66527500738601)) (node (node (lf 53328528777241) (lf 3440993) (lf 53328528777241) (lf 53328528777241)) (lf 9224227824150620029082) (lf 52232641372183) (lf 16175194287))) (node (node (node (lf 1122313) (lf 139105067180221) (lf 1122313) (lf 1122313)) (node (lf 128105521225897) (lf 16912523388) (lf 128105521225897) (lf 128105521225897)) (lf 106115691389105) (lf 16980386013)) (node (node (lf 10537345173) (lf 141304224555201) (lf 10537345173) (lf 10537345173)) (node (lf 62125695672361) (lf 17046683665) (lf 62125695672361) (lf 62125695672361)) (lf 57729259986953) (lf 8302034753247350751392)) (node (node (lf 981871590655615122) (lf 3424567) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524816023607) (lf 123158724870216) (lf 66524816023607) (lf 66524816023607)) (lf 6375989323) (lf 1117024664621465800)) (node (node (lf 1335331) (lf 3342703) (lf 1335331) (lf 1335331)) (lf 12685107357) (lf 66526963769431) (lf 62129856946225))) (node (node (node (lf 1417361) (lf 14093889002892771967038) (lf 1417361) (lf 1417361)) (node (lf 12550791339) (lf 13422362631) (lf 12550791339) (lf 12550791339)) (lf 9445602263833815416992) (lf 69825498701855)) (node (node (lf 118207768879251) (lf 3449251) (lf 118207768879251) (lf 118207768879251)) (node (lf 8855301943827497320592) (lf 100066832859176) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128106595131529) (lf 1612349146718330918)) (node (node (lf 10805813397) (lf 3473729) (lf 10805813397) (lf 10805813397)) (node (lf 101717107875993) (lf 14630551642) (lf 101717107875993) (lf 101717107875993)) (lf 1712209) (lf 1126030764565872810)) (node (node (lf 11342749859) (lf 3219847) (lf 11342749859) (lf 11342749859)) (lf 69823350956091) (lf 119311441666201) (lf 141303419347177))) (node (node (node (lf 1695889) (lf 70927023841377) (lf 1695889) (lf 1695889)) (node (lf 11879686309) (lf 16912449543) (lf 11879686309) (lf 11879686309)) (lf 13490495683) (lf 122610245099727)) (node (node (lf 48932092846103) (lf 3244303) (lf 48932092846103) (lf 48932092846103)) (node (lf 12685041813) (lf 117659958689846) (lf 12685041813) (lf 12685041813)) (lf 14698520779) (lf 1071983720075411622)) (node (node (lf 10805829787) (lf 3178833) (lf 10805829787) (lf 10805829787)) (node (lf 11584834534455803985946) (lf 17046683748) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 8855378520966094717072) (lf 139104396091597)) (node (node (lf 100617059377319) (lf 1106053) (lf 100617059377319) (lf 100617059377319)) (lf 140200686117051) (lf 51133398212635) (lf 8121032793))))) (node (node (node (node (node (lf 1335429) (lf 141303956054201) (lf 1335429) (lf 1335429)) (node (lf 127005875298467) (lf 10200743941) (lf 127005875298467) (lf 127005875298467)) (lf 140200686117023) (lf 1558297154224209946)) (node (node (lf 1695903) (lf 70927023743073) (lf 1695903) (lf 1695903)) (node (lf 15906349229) (lf 10201735192) (lf 15906349229) (lf 15906349229)) (lf 47833655337027) (lf 140202699579599)) (node (node (lf 84628054252200188107194376) (lf 3227925) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12684927125) (lf 131953610063926) (lf 12684927125) (lf 12684927125)) (lf 981897982156300482) (lf 57731273498665)) (node (node (lf 12819095707) (lf 3424599) (lf 12819095707) (lf 12819095707)) (node (lf 1414164371814563866) (lf 136355548954736) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 14832836757) (lf 62129856897103))) (node (node (node (lf 1351813) (lf 2056379) (lf 1351813) (lf 1351813)) (node (lf 97318121824421) (lf 15033171973) (lf 97318121824421) (lf 97318121824421)) (lf 35738356162593) (lf 68725987057693)) (node (node (lf 10403094675) (lf 141304359002305) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 15033573472) (lf 16040452267) (lf 16040452267)) (lf 127008023044291) (lf 106390194929471083827036192)) (node (node (lf 10404368998033204142098) (lf 3375401) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 101717107859607) (lf 117660629778496) (lf 101717107859607) (lf 101717107859607)) (lf 15906513101) (lf 66527500509225)) (node (node (lf 106113677910169) (lf 3375461) (lf 106113677910169) (lf 106113677910169)) (lf 35738222026797) (lf 12617996333166656798742) (lf 140203907735727))) (node (node (node (lf 110512261243017) (lf 1153060609606910172) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034123400) (lf 1187975) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115557171361) (lf 16980353181)) (node (node (lf 30238247673875) (lf 9482770504547611443392) (lf 30238247673875) (lf 30238247673875)) (node (lf 97318524526761) (lf 105563317338136) (lf 97318524526761) (lf 97318524526761)) (lf 99135754527527676485861384) (lf 1892579)) (node (node (lf 2214830107) (lf 3391803) (lf 2214830107) (lf 2214830107)) (node (lf 66524816023593) (lf 138551887888456) (lf 66524816023593) (lf 66524816023593)) (lf 14027448523) (lf 16040960227)) (node (node (lf 15235063971) (lf 3506545) (lf 15235063971) (lf 15235063971)) (lf 12953559197) (lf 66526963769417) (lf 111225898279995991999184976))) (node (node (node (lf 1417373) (lf 141304358887615) (lf 1417373) (lf 1417373)) (node (lf 3020251173) (lf 14630838362) (lf 3020251173) (lf 3020251173)) (lf 13356277955) (lf 69825364418639)) (node (node (lf 118208171532435) (lf 3178761) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466531) (lf 119858042454056) (lf 1466531) (lf 1466531)) (lf 8560262142083443769480) (lf 128108608643271)) (node (node (lf 14832607389) (lf 3342661) (lf 14832607389) (lf 14832607389)) (node (lf 16711688377) (lf 139652607492186) (lf 16711688377) (lf 16711688377)) (lf 62128917192781) (lf 1941613)) (node (node (lf 30239321546787) (lf 3473789) (lf 30239321546787) (lf 30239321546787)) (lf 69823350956063) (lf 16711885001) (lf 9445818464107209818288)))) (node (node (node (node (lf 1597575) (lf 140754200232120) (lf 1597575) (lf 1597575)) (node (lf 8486322024707362447494) (lf 12214255621) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 140200551866543) (lf 121510733373595)) (node (node (lf 139273) (lf 70926889590881) (lf 139273) (lf 139273)) (node (lf 4228259887) (lf 12215001142) (lf 4228259887) (lf 4228259887)) (lf 56630687899719) (lf 9371954918371161194654)) (node (node (lf 6789122479188201341064) (lf 3424537) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103366039732372) (lf 105565599039546) (lf 103366039732372) (lf 103366039732372)) (lf 6241755211) (lf 66527500755017)) (node (node (lf 14966841503) (lf 3359067) (lf 14966841503) (lf 14966841503)) (node (lf 103916399648923) (lf 139654620758136) (lf 103916399648923) (lf 103916399648923)) (lf 120960776175764) (lf 69826438291535))) (node (node (node (lf 188423) (lf 8389500989) (lf 188423) (lf 188423)) (node (lf 128104984289447) (lf 15435874309) (lf 128104984289447) (lf 128104984289447)) (lf 96718788228421268288241712) (lf 139103322218715)) (node (node (lf 12013756563) (lf 141304358904001) (lf 12013756563) (lf 12013756563)) (node (lf 8781505959783715651750) (lf 15436226662) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8486466154191170060422) (lf 123710025179345)) (node (node (lf 120407060603027) (lf 3522857) (lf 120407060603027) (lf 120407060603027)) (node (lf 855785096552530070) (lf 126456722931776) (lf 855785096552530070) (lf 855785096552530070)) (lf 8707854109071898132676) (lf 136904835915977)) (node (node (lf 123708011454621) (lf 3424615) (lf 123708011454621) (lf 123708011454621)) (lf 11658900734477227884572) (lf 122060287959238) (lf 17114718415))) (node (node (node (lf 237585) (lf 1153060608667254972) (lf 237585) (lf 237585)) (node (lf 1342097980676988962) (lf 11275395112) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 141300197695649) (lf 53332690034767)) (node (node (lf 47832447000599) (lf 3195139) (lf 47832447000599) (lf 47832447000599)) (node (lf 132504104607919) (lf 123155503644696) (lf 132504104607919) (lf 132504104607919)) (lf 110514274869385) (lf 1859747)) (node (node (lf 6241394717) (lf 3277117) (lf 6241394717) (lf 6241394717)) (node (lf 12953526455) (lf 14362116182) (lf 12953526455) (lf 12953526455)) (lf 13893198023) (lf 15906660523)) (node (node (lf 12013887651) (lf 3408249) (lf 12013887651) (lf 12013887651)) (lf 16980091053) (lf 15101272279) (lf 111225898279995991730552880))) (node (node (node (lf 253969) (lf 1153061709118554334) (lf 253969) (lf 253969)) (node (lf 4094042157) (lf 1106020) (lf 4094042157) (lf 4094042157)) (lf 15235342531) (lf 140202833862875)) (node (node (lf 7895918115861830975622) (lf 3195149) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12282388627) (lf 131952670539816) (lf 12282388627) (lf 12282388627)) (lf 1486237360290627659) (lf 131407143526567)) (node (node (lf 2214846487) (lf 3424585) (lf 2214846487) (lf 2214846487)) (node (lf 106115288604825) (lf 136354475212896) (lf 106115288604825) (lf 106115288604825)) (lf 114912858317001) (lf 68727060930605)) (node (node (lf 56628540153895) (lf 3441023) (lf 56628540153895) (lf 56628540153895)) (lf 69823216705567) (lf 123709622395033) (lf 2056371)))) (node (node (node (node (lf 873787397950718084) (lf 17114833147) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786663433) (lf 12885426181) (lf 26940786663433) (lf 26940786663433)) (lf 7084410014100092207262) (lf 9224371956933029609626)) (node (node (lf 1187977) (lf 70926889394241) (lf 1187977) (lf 1187977)) (node (lf 7449468967) (lf 12886089792) (lf 7449468967) (lf 7449468967)) (lf 98531217821735768159698950) (lf 1843297)) (node (node (lf 7969822190145161560200) (lf 3195163) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 31339772698647) (lf 123157785346106) (lf 31339772698647) (lf 31339772698647)) (lf 7315497029) (lf 62129454227529)) (node (node (lf 53328528793625) (lf 3318163) (lf 53328528793625) (lf 53328528793625)) (lf 102816351084699) (lf 120960776175764) (lf 16175194343))) (node (node (node (lf 1237127) (lf 141304224768221) (lf 1237127) (lf 1237127)) (node (lf 128104984289445) (lf 16643981317) (lf 128104984289445) (lf 128104984289445)) (lf 96718788228420168508112928) (lf 139103053766861)) (node (node (lf 10268876947) (lf 141304224751809) (lf 10268876947) (lf 10268876947)) (node (lf 62125695688745) (lf 16644186232) (lf 62125695688745) (lf 62125695688745)) (lf 40136939708425) (lf 141302345474209)) (node (node (lf 120409073901723) (lf 3211569) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515577) (lf 139650862661696) (lf 1515577) (lf 1515577)) (lf 6376005711) (lf 136905372803241)) (node (node (lf 8265006124671624773776) (lf 3342701) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115557187741) (lf 122060220711062) (lf 9372026984762097385646))) (node (node (node (lf 630829) (lf 1720445434923434046) (lf 630829) (lf 630829)) (node (lf 11611234467) (lf 12483354682) (lf 11611234467) (lf 11611234467)) (lf 9445602264933595545760) (lf 69825498701911)) (node (node (lf 84022336846697872777953286) (lf 3285391) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132504104607913) (lf 136349643374616) (lf 132504104607913) (lf 132504104607913)) (lf 128106595147913) (lf 1892455)) (node (node (lf 10537361557) (lf 3375425) (lf 10537361557) (lf 10537361557)) (node (lf 106115288719529) (lf 138552827412566) (lf 106115288719529) (lf 106115288719529)) (lf 16040714439) (lf 16040681643)) (node (node (lf 55528357437477) (lf 3506553) (lf 55528357437477) (lf 55528357437477)) (lf 35738356244535) (lf 136904298930391) (lf 132507192074417))) (node (node (node (lf 9961593105864873607174) (lf 1148555359906676926) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11611234469) (lf 16107233392) (lf 11611234469) (lf 11611234469)) (lf 55530236715075) (lf 123710025162911)) (node (node (lf 1253401) (lf 3326221) (lf 1253401) (lf 1253401)) (node (lf 12416606373) (lf 102266795671606) (lf 12416606373) (lf 12416606373)) (lf 13893214411) (lf 8781695141208057757862)) (node (node (lf 4228112407) (lf 3162443) (lf 4228112407) (lf 4228112407)) (node (lf 9150449853405433495704) (lf 16107044964) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 132506252353741) (lf 16175177901)) (node (node (lf 56628540203047) (lf 57349) (lf 56628540203047) (lf 56628540203047)) (lf 106115691405495) (lf 1794139) (lf 991333)))) (node (node (node (node (lf 303109) (lf 2089211) (lf 303109) (lf 303109)) (node (lf 89464347790445215167578120) (lf 14362001413) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 9371810785588483047582) (lf 53332555817037)) (node (node (lf 1204243) (lf 70926084087873) (lf 1204243) (lf 1204243)) (node (lf 12819243183) (lf 14362484822) (lf 12819243183) (lf 12819243183)) (lf 127007486189767) (lf 106390194929471084095537232)) (node (node (lf 50029859659795) (lf 3522847) (lf 50029859659795) (lf 50029859659795)) (node (lf 1396146674501730326) (lf 136351925076026) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 14832738507) (lf 57731139051561)) (node (node (lf 53330676293661) (lf 3473761) (lf 53330676293661) (lf 53330676293661)) (lf 9224227824150619963546) (lf 1540282755513507910) (lf 140203907735783))) (node (node (node (lf 40134926082057) (lf 141304224653533) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160329) (lf 17046683653) (lf 128105521160329) (lf 128105521160329)) (lf 106115691389089) (lf 15101304989)) (node (node (lf 10537345173) (lf 141303956250849) (lf 10537345173) (lf 10537345173)) (node (lf 62126769446957) (lf 17046839422) (lf 62126769446957) (lf 62126769446957)) (lf 99135754527527676485877828) (lf 9445746397716005191840)) (node (node (lf 981886983952629915) (lf 3473719) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 31339772715033) (lf 13422592072) (lf 31339772715033) (lf 31339772715033)) (lf 7449731147) (lf 1117024664621465768)) (node (node (lf 2885984291) (lf 3375473) (lf 2885984291) (lf 2885984291)) (lf 16980091067) (lf 53332287348761) (lf 62129856913489))) (node (node (node (lf 1679505) (lf 1720444884026638398) (lf 1679505) (lf 1679505)) (node (lf 12550758563) (lf 13422878792) (lf 12550758563) (lf 12550758563)) (lf 1597507) (lf 69825364451415)) (node (node (lf 100615985504407) (lf 3482023) (lf 100615985504407) (lf 100615985504407)) (node (lf 8855301943827497287824) (lf 102265856147496) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 8560262142083443769540) (lf 1612345848116068390)) (node (node (lf 12684894365) (lf 3506497) (lf 12684894365) (lf 12684894365)) (node (lf 136901614297257) (lf 126458467762266) (lf 136901614297257) (lf 136901614297257)) (lf 53331750412361) (lf 1071986468854513834)) (node (node (lf 11611185315) (lf 3375485) (lf 11611185315) (lf 11611185315)) (lf 35738356211759) (lf 136903762043033) (lf 141303419314385))) (node (node (node (lf 1302663) (lf 70927023841345) (lf 1302663) (lf 1302663)) (node (lf 12685025453) (lf 16912539772) (lf 12685025453) (lf 12685025453)) (lf 13758931139) (lf 140202699612375)) (node (node (lf 48930482233353) (lf 3260687) (lf 48930482233353) (lf 48930482233353)) (node (lf 12013838485) (lf 119858981978166) (lf 12013838485) (lf 12013838485)) (lf 120410416439491) (lf 1908841)) (node (node (lf 10805829783) (lf 3211601) (lf 10805829783) (lf 10805829783)) (node (lf 1414164371881812010) (lf 131956831289446) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 8855446076609906966672) (lf 139104396091565)) (node (node (lf 127005338443943) (lf 139269) (lf 127005338443943) (lf 127005338443943)) (lf 106115691372719) (lf 52232909840411) (lf 8120901689))))))
set_option maxRecDepth 524288 in
private def p2223197 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bfc39d8a1b1853347c2478c29136534964068c830dfe1cec39b8a2f143628cc2478d238f0a1b6a690c5e3144d347e37f81e504021cec5178a1b091e1b7a68ec337134f269c4b689270042007c00d8c11194a079440686ff1a3a282c10f8c1b145e1cbc3948a1b145628cc26387c30da9306e010801b0bce306a68ec6ff0042006c641873b183628ba627cc4f10ad327e50b88b7193d346e2f18c4c9a331e1438086dc9a2f123c2cf4ca787ee329a68ac2010de9325e010801f003630441aa81e5101a1bfc64d8221192e286a65dc2eb081a32ea689c65710b1166e0678a0f018a16e42e285bf0b86166c07e8a37144e286c6528d0910f2230c45f88ab142e28cc51f885913d223944ab843505823322688c5570fd1343e3438d0d8f6621ba685c4a10de534261ea8c909a0f2154682cc471331340e154808a9a031aa467fc8dd133933f6394880a99a7334c6484cfb831e2ffa29cc53910a9326e00f801b0dfe1cec64d4cf98cd616c266bc5db19ad33de1b3880e999b16e462f85b3144e128466649a993c626a267ac77f00d933ce5e18926981730542508a2f03de282c6058371102133c64d1891299df216450d8c2913e533162e485cd144e230c51b4cc1998a28dc43c8cc1115222ac51d8a33144e17242b08a1b182a2ffc24284a10c9619fc5178a230f0e188435286e319db30244cc4ceb90161cd43978cdf146628bc3c2885699d3331451b85b9003e006c62f880b144e1bfc2e48a1b0e6a1cec5198a0b113e326611082c11256326421a4ce78e6a202a672c9f917fe202c32585b30aaa337c42c8ce390fe22244458a3b1466289c39a87290c7a12b4233858c9833172460c4c7790f231dc42c8a2f0c9612842da4ce197fe192c42c8cdf93de237449e831a99bb12042c64cdb927233664f58956996f2ffc407880b0c9632b465b4cc38b72330a66bcc0b101533362e48a1a9987202c6058a1b0b92330a605cc0b1999335646e89d099a716e443485b099a327444e9895a999f255c3258cac99971ca439b8ccb145d32de4938cb6999b28bc39d8ccb83de282a664ca0b198f1cec6264cc58b96330e62f8a26998322944508a270b9628da65fc18f083d151642c854510ad32f633f86149977208c1ce4cb987c60c6a48bc9dd122d32de65b836b141532de37f801f003607bc1128a2f05821ca45194bcb90e221cc3448bca996711fc6594cb586b622dc406801907920b8c608830908ba070c115827d03c532ce279847299631e644384ca386b6230c6514caf8b3e150c42a4cad91ca27a442c4cab87920d3c22b4ca9877e0e72653c2eb065d32961aa880e9947178c4074ca1916a327e51d8c9d8ff228aa64dc2211415326646f895c992f130c505848f040228ba64ac67919271ebc4374c9185c60d541974c8f91be24aa646c67d1917140c30d4c89915a3212643c47f0b1932161b38c7899071cc41b8880c9777209c5dd4c818f3e21c263fc645108d27864f189e098fb174c4084c7b86b627e41718c1118ca0aa410681c3061210ec63cc5d3101d31de43c88bf10ae1e145194c75915a31ce1b3880c98e31bfc38687131466286c45485db101531be41183fd177531b640d861498d7220c634c65110b1319e32585b098cb0b8c1a7832e98c70b5c22e4c618f061bd262fc6750b9e16c262ec0c518a9316e3cc886e98b318ac30a4c57879601b262ac2e306a20cc2629c8b7101d31462e98c4c989f311c4b64c4d86d62042625c8810f0a200442b8c49939a311e4f589e8988b2744621c9d31381310633f85b691af235c0934c3f891a1b6a61ec5e3101530ee17782ed002d30e645b8c3786b6203261ac7970de930ce2e9880a986328044fc835b066610041ff808a985f174c616c8b718570d6c4074c298986309e4708972984b20644244c238bce202a610ca370fee28aa60fc98713a627ba60ec3671182203260dca1b091e130a60cca1b182f128460ac5d10b65304e3cf87e892670f2422e48d79236235c499824e98230b8c1aa8330981f1ca445f880a981b0f244244c0b8942176c2d94c0993d626b2603c1670c92147c2968762980b22ac2f8880e980702ec2c84c01878a01b25f7c51f17dd2ffe2e985b097f3155c5fc4bfd84be1d925fdc7970ec92fe6156808a97ef22a44374bf58d96005a5f9c21d17e326b44f5892697df14844234bed871e18525f5c7a5114621ba5f4c0d501a62eca5f3c93f17cb27144d84be388221a2443b4be1873a063c30a4bdf827218525eec0cf06392f6e0f7831a97b31d3c3f94bd78e9621944244bd58d8e1fca5e9c63700d92f461e18bbe979f0bc41798016979b1d743b282870a4201b25e5c7b10f5e022a47dc8fb11df0164468c8d111dd232e465800297931b342828762978f000c02c88cb13b623b25e2c31b139a2f0e4f58938978326b436d4bbf8ef61de40364bbd8a061a0c3094bbb85ca0ecc1ce4ba78fe22e9a5dcc3eb10ad2ede25085ae976b13fc2394bb383ea07dc5d8c00300ee233c4ee88fa975f23ec03b4bad93d627325d5c46b08d21d6a5d4c0e30b652e9e10086f8974b20fc2ca4ba38176164a5d0c1dd06192e7e0608592973b2be45cdc34715b92e665cc8b4d0b8e2ce25ccc5bd0b822cf25cbcb9716f22e043808b86972f2e5c5ba870916ed2e5e381871516fd2e565a785bd16d12e4e09d800500d9) (q (ReplayFast.packedGroup 6 0x34966928b410e3e2bb2692c7050e0e2b8a690c81710362e3c3288b6297a718e45e94d1f8806205c4394d1d87920c2a684c49f0de533d63cf86f299df17542d94ceb8f2e1bca674c72b0de933960b0852d19e9338e2c584e899c3078466bc2d1049125c64e2897099a71e843794ccd87d6344a665c36d1019332636386f2998b17ac4074cc383ca0cc2660c8e51306167a65bc5eb102132d63cc8bf69943195c64ec3e310b1326e2f58c629933195c6898c97983e167a638c9d3130d318e1b6880e985327ac4c14c2185060c324a9c2c104490fd603b83f511fe26e44a946e183ca1b8260dc773108d286e3bf83cf109124ae1e883cf125527fe24786da8a7302ec09c80b08a6f14dc29c49a78b160c3a4b9c36318c524ae3be806c92070b945ea48db8596114a2cec2e507660c22000c0011841130618c843481f701dc46d89028003031426080cf141e167419b800101f203ec68f8a171a3a239440780f713d234846488403147e10041ea82e314021a5c689887d14760f2465a830b02ba06d246fc5690d4d03ee46f8879192230441ea80fb142e230c45688c1144e28fc51986571a2627a447289990d4e15a449540fb868a282c1008a2f01f60f5443c8c9d147622cc4508a33147e27fc495c5e71435237e19b88110dfe21e44fc80210036324460882e307aa0aa446f8a0b068a285c46188ad118210ec5138a3f14660c2468981c313d20834472872f12da31c246fc6ff0042006c6638731143630a4517459d8982033c50780c50002326464d892b142e0d6c40686ff0036007446f81070326007c6328c11134e0f5420181e511ca28fc65a89ad1a4a28ec5058221125a23844b98c1b145e1ca43978a33143621ec2ce492b92560684690492b803a006c08388df9222237c4958971192d327e32686028b3b008400d8927125a239447089e912e621642ce84c2993732945074c9981f6283c64c81a1193d326643c801d0036041c48688e513d2326450b88ad147e34246894c9980360074083890f11ba256c48688e513d2324443c83d50862344c51f88a1081a28ec1d58a1298f71fc43ae459b8272186a260ca1f0002031426080f90b36174c627c337101d166e2e9859a93ff008400d85690e161e1462784c68b3721e42cd8a17118623045138a330b36285c19b802100362ffc2d9864b1022121437f89ff143615a426186a718ef33fc4b749ff8e5e1cec505833f18f6283a2cdca0113f20cec1a28a0f1416324460881fd0b6616c42aa818f0115130650f85d30982166c67b8a168b37130450f8001018a007400d8bff0b66192c407855518ee237c48881070342289c62f8a3f0b360f8c4ff4c7790161bfc2d984850042006c49589710986286c6528c9b19ae283a2cdc485101627e4671859a9863119c256459b90161bfc010801b0b3633ba4ffc355141d166e405872f0e7632945178a0b141e07bc67544c1943e174c2cd8a1f0002031463b8a17118228cc4568a3f116e28ec4618a2710f228044fc802100362ffc2d9864b090a15544ff8a1b0ad213044b788dd133a1a7c30e86210b1a288c2338681095a022c64c8a0f041230c264cc9f900320fac5098bcf10522f524ffcbff0b661554242864b094227fc5174c7790f2287c00080c5003a006c63b8a3f115622845138a3b0342041c48788dd133a2ffc325867f0d4618845114c778b360f5406283e31922283a46ac78f10a9166e43c8a1f000203142cd8a17118622b44608a27147e28cc2e988d5143615a4010801b17fe16cc3258485098232b44b649f7904a1fca46acbff182a192c2aa885913d227bc47288dd124e24f44fb88d5141d166e50f85d310f20004010801d0036166c51f88ab1152289c51981a1020e243c48888dd11be256c4b884350582282c6268cc70dfe31c650d8569098d30661aa88108b37287c00080c50b362ffa605ccad1219166e3258879003a006c42c89e911ca243408381a101f73284513400181f6166c0004bf18792212a5e5cbcb13b100060008c2097970884497c8e3125d000650f80fd0b7203140008a17179633da371c7850dc52f2e2dc8879118622b44608cc5144e28fc5198a1b1832305424e8bff145e121432589ff8f0a21544f489ef11ca237449389af13ee283c60586e119361c344088371141527de1ad8c311022079464d48d598160c6a000c001141e23544fb492993a624a24fbc5b9194923560008a0f143e03f40628d0911aa334c51f4969831e0aa420e48d598220d542dc88110dfe079443c801f003634a45058221124e23944f48c6710b1000650f8a0113f2000446a83d507ae0f8c5098a3f10462f2a46ac0fd01f6031446a8a3f198633a246ac0fd0b72031440588d5111228cc6658ce491ab03f42dc80c5196e16e467240018196287c07e80fb0b7203144ff800113ee31dc18c83e307be28fc6608ccd115622a403b8a2f144e28cc47e85c911aa286c4b484951992007c00d8c710582087c5f886de98ef21e42dc8c77147e333445588a9145e289c51985c91436332400f801b18e207bc64c4c7790f216e400f801b1a52282c6708a2f1832289c45f8a33058210d44ab895b11ca23744f4892918ee08943928a1a99c334a4505887903de3382694c5b9198e286c51585c9144e22d43fc8a3a9a4f1df467a4d1f866e008400d834514163044100880d145e) (ReplayFast.packedGroup 6 0x1e0c14c8dc900ee1bfc47f88011372109449181a289770ca455f8651018a16e404e809b013201e4523861d150e12ec54f80f30b46260c4c589eb134626644f98913156e24e443c888b1a662a5c1ad845b08ba0f54422885f0f061f9a49cc09b0132344c35183d503422a5c45b8dfe9227026c04c88831a261a8c1ea81a1152e0f241a784528977174c70a44899a0a1a8a194c5b911ca187440b83290ba217542e98a9b150e2adc64689390c9e194c25d886f09121ea455744bb937621e445188a710022acc54b89d10ad20684680448993762a1c40b80c510e621bc1ea87830912347c54b81a1113a20044ea89d113ae27144e989a31362267448986db0d5212ec0824489818a290c0468079148e280454780ed013e0c7449f89c513621b7436d8489176524e64dd8a87102e031404c8079148e37b454b8d1f114e2a3c6a2887310de1fcc1ea878318260c74557893f127227144f589b113321b746eb81ef15662a2c1e4897298271b946094ded834222743518dd999fe2002646cded1bb22a3c68f8a96982726ec6098ab31132375c4ce89d313a220045fac34b191a2a2a4ddc6ff0e1e1c845578c1315650ca654f864d1c26347c54b8a9f102e03142dc85a3130627ac4cc89cd1376386443983290fe62fd470b8a8697eb16e42f485eb01b62a6c55b8bf5113a20043878aae9c3316e443c88a30d3e1a8c55981a10ad22a1c2f48a9a9a3f229c68f4e1783421a8c43c889f10de1e6455949bb933216e419b89bb152e385c54381a106920d143518ab7151621e444f880d0e6e2aca70bc5eb1c2b377455b4e13953e193406285b900f2291c07985e90bd6168c54d8ab7130627ac4cc8dd71b2b36545594e11934626826fbc079148e03046fb4e0f85ca0e6a706c25f0745366e0628d9b1331382e5438e098132025c1b685eb1bc1381e2f585e3150e2a9c702c1a11b3a380e6fe86a29c0322b404d8099080637fe1ad845a9bfb30a44cc4dfb8f3235d2472cdeb11ca01f403c86330c7a1a326fcc079148e04246fbc0a501d937d63e38df393d237c64f589be9bdf0b941ce4ded8132025c19b8343150e17546f0c0c1022d23964728de11bd72aec3fc8aaa9bd31e14557882717a9379e405881106b623126f2c099012e038c6f1c3610229378603e80790c6618f43484ddf8e622a2a4ddc09b0132229c4dd4dd7913215a42e3869e9b9f0f5443848e59bae2acc02d805f0cea19fc3248817154e18746ee8ab71142174c407880b066e1bfc555836b18c60d5467b8a8b150e2a3c54b81a1113e0b044728aaf1b7e2a6c6e785690b922124354876711c323844d048e5858207bc6f088e5124e255c4df821d086a1b441ea8ddf0f91378649c89ad06361b741ea8ddf8f0621c26eec7f71555376e05d830e9bb3026404b8337067a0d245478a8701c6175408a4dd780b6017c33a867f0c9236564518d949bab038c6774dd381820dda6e8c1a1150d373e02f8a0505ea0c0c3f9859308d6120a3aac755074537362ef8c629b972a4c54782eb0739372604e809b0fd220fc3f24dc7813a026c4598dc58e521fa246ec9af11ba27bc42a4dc380f6017400a86cd0eca1fcc17582609b830bb41304dbf813a025c6dec4a10e5e176c2734dbb8bb620426dcc1a10d4536de37f873b1b6b2a2c6d9c1ef0db936c62b4869e9b5f27bc49ec9d3127936b64f78dab93a626ba6d4c09d01361dcc3f54da78f061d6a6d2c6c70eb523866b688e1138d368e4c589a312812fd65238a050d922fd267fccff13a1368616082229b3f30a44e64d9d819e168a6cdc8e51306168a6cbc81f00f60174438886f1092211c6cb838904c2073c6ccc1d10fe5365e03e805f0ec21d7430484710a0d10e6407843900f601e41df8ca5082d365604e809b0f32364e3b987e69b230dac1b38a8b152e227c6c7c2c10f91363604d809706be350a6c5c88b1941362631986129b0f0d7c1984d8586d62032646c09b012e0cdc1a18c8c9b07081c37e4d81840e1be26bfc1a111bd35f640e881b15262a8c634c3dd18d135ee40b88a3109135e640b88a3108d258640b884691c7238c4b04d778cae21526bac82310e135ce2b488930fa135c61aa82e3061135be2b487c69adb227c2b487d09ad70d2c4004d698c3a16526b3c477090e130a6b2c64b0c25358e0678d6187ae0c726afc099012e01e452380c1061a043c17482e301e9357630e84750b29356e0f786de9ab31ca4459880c9aaf24e44f5890c9aab0efc20e4c439886243a6a9c81d0735233e4ee88ce91f723ec03b4d51819e16926a7c48f0ad21f1c4df8bc193d62f026a6c19907c210d2609c09d0136228c6094d4b8e661bca476c8ed00b132361238201151d2336399834b1515232e46688ca9377100c22d4901904a32323c9c0770f2624044cb89ba90b722241ee885a92ef276c4bb4d4983860c9c1864c7f9176351c62b877d18fd351e42588490c8e349a6a2c0ad01d9350e100824698af0f3462b4d418f46081437a4d3f86ae0cb269ecbef0a0d34ee4378873080e2fe2669c4a919a534e600a84a70de61be43d1820a9a5334a469c8ae30e322cfa69cc7250e2e2baa69bc7a30fd134d65a4871f16f934a66948b769a672acc4438abe9a63287438f8a2c9a5b34b43bf877d17a601b4697c3cd109534b6423884907962f4a695c5d316b134a65a1871f15dd))) (q (ReplayFast.packedGroup 6 0xfc59e4e47895615242ab87e49c8b191c322806c9c871904321806c8893112421d832c9c83063c20e4e3f904220a45914e3d96ce208c58a4e3b8a4e15ea21cc3c9087138e619c8e3787ae0c6a71ac7371b0938ce19c8e1783de385c36d4d038072340a718c7a7081e21c2717c0250052164a716c5db19cd38ae2e985909c5314944234e27882a1a244394e2594f6022a711c18b0b6d38860ac861891f3276c47c4e1f96c6179c59d492b945a24aa70ec0250052165270dc79f1565386620683349c2f2f9c18d48fd916e23f26fcc8a11a6537a6454880a9bcb0b043e84dd185d61fca4d5c9d31355243e4e9890e82ef05dc3198dea92e725cc4f84dc3915a203a6e0c8c119f936fe4608cf69b6f1d6430d496f93a625ba6dac5d1176d36c649e831c9b5302ec185494392c6250a6c8c7590745016e03c805b19c702bc09d4c3b940a291c61d4ca18026129c07685b697b30b8c3f94177955605dc4f4c7f7156d2686451879f1a6523765f2898888730efc20b41779bd618f4553817711ca187446e89a1157e34cc3cc8ab30872227c5ec44399a66205c43987a90f0627a43b38439109127a65578ab310161bfc40789e91942274c4e08d90994326bc6528db7151d27a655986ff15361d042b4837106ea1f1c54b8a87138606842e489c5133e1aa24d0cdeb103237ac31e8aa71546194446e81770c3a26845598bcf19fa2abc6508a97111621544f789e913a627ac4d789991b5236c45478ce3101d36c637f87371b69338e1b0880b150e1cd40d08a9b0b921a8a650c8dd11fa37aa5e7c09d01362f3a4d0c9a117b323f454b49a1910e2a8c32889a1074a329454783e3193a27a44f58957101e0cdc218842f03420b045438375151526865518651155621243b389a107aa0f8c1ee8a8f15260bac5ec839a9343221c04e809719422abc38087851342216424289f1138a270c3e387c90ad20b0454d8a8b0e76139a650c887101e202c19b86ff0e5e1cc454d8a8b058235b44df89c313d627144f4895d1a26327421a8a9f151e06846f28a8691bb37ac31e8aa7155605dc55188e5140a017c43c8843106e20fc45088b3116e2afc5598a970ca2237454f8bff1b82385c2d7848513422abc6df84a70906164c1aa8df893431c046918dad10b1237646e8deb0c7a2a9c55188a1157e194445b8a9711662acc41b884310f205dc04e8099012e18744d08ca113de27b44f489d313c627ac4c3899112ae180c08c8dc31abe2a6c6d884850b52167c06285bf150e0454088880519c536c643c809d0132025c27084e70b161cec54582c1086a201408b8dd09abf16ec6d84ca1954619446898ca110aa0f745478a9305d637a24d0c651134123766f5863d154e2a8c4508abf0ca222dc54b88b3156620fc41b884310f205dc472861d066e385c54f88dd1abe2a6c2dd85690d3e26864cd89a113c6268c4c889f30c06344c08c8dc29abf0cdc04e8099012e1384273858b0e76045c5458345150d237655584851abe2abc380878511ba348a6afc33700ba2814523807d10221cbc39884ab151600541a281e31abe2a1a70bcdc10b5e204437f84851546194403e805f10b227bc4e989af1a462abc25386eb0dce141c3ad4e138ff22aea703c09d01361d9c6eec7970fc9372e41387f29b9317344004dc387aa0f8c1ee8dca9b3f367c4004dc187aa01e402d83e307ba2a3c54982eb073a04f405585b09b2712142cf4d33902e21ba680c9c5138532363858c5b8b76123c2b484be975b0b943f94a43914e30324e8cdd71bfa167a4ddc2e90fe50ca61ee885682ef05dc19485e3156d24e63c2848f1267325c42a4913819e0cec6ce83e31217368c18e48fd813602641b3893286530ca40bb44b991fa01da212c7a910dd0ca63fa863d157505de2dc8aa311ca026404b805b00be187455386490b0e0ca449c810f0baa17a42f58337153e2a6c55b864d02ee2afc4dd8425100222741b28a96884b205c4e889d3133a375c4898ab282ef17ac55b85d5153e19342f48a9b01ee16e430e8425110605dc55987211bb2375a0bbc8830c3a16e432684b91a2605dc42a82990f06290c0468dc90dfe20044e789cd13c627ac4c889830c02180c2cf853b014201dc47f8bad137222ec4858a97193a035a25cc9ef13d2274c4f5898713a226642cf880109721a7a5d6c8830b72027404d8bad0dfe20044e889d313de21545e7c7831b252eb604e809b0fd21e0c55588550e3627a45d6880092732a9c2dc88e50c3a2a1c6ee8ab70bce174c54d8a9f0c9a24e45e78c5b116616e404e809b155e123c2cf898b134627cc6c988b3157e027404d80990f06215442f877311160f543f58a971012116a62dc7971b8d2f3e55f864d00f601745028a47156634cc2b4869f133a266c4d089d313c6268c4c3899113e636742cf860110aa2a3c24784eb0f062abc40c86c71b861fcc3b28bcf1b8124e62e98a9f0bce2a6c2dc8817114221bc3c18799156624e43d48aaf1827123c4d8c59f131225ce4e289b10db524e62e98a9f0bce2a6c2dc86ff0e161c944068aaf1516320c1af8a97151e227c70349139146316a25dc46509d90ca60628329157e12ec212c6510b72290c046861d01ee17542f485eb153e2a6c55b88830b4626144c1898b13c627ac4d18991133227344f986031bae1a8c34f8d1310aa2acc0a3816d0a6e) (q (ReplayFast.packedGroup 6 0x3b763ea87dd0eb53b6e36687f29db306340774ed79b460c7a76aced51dae171c2e68ace9daf2cf42e58ac89dab2dbc56b85c916893b4e24084e09d5711f42704d2d9d5634b2768c18d01e93b3e36486f29d9b1c643918b789d970b9c3f981c706113b26185831105ce078a026c09700993b1e7628add06762b02762c34506722b0a761cb690b962b42760cb690c422d7275fcacd019e2bfa755ceab169a17145674ebd9d7619242c64ebb8b2605942c64a7f91ca18c453f4eb981d20cba75bc2db050209d43ae4eab8b7a172c5654e6b93ba16f45044d7d92f218844ee4d3988d211fc6254a7b80220ba453d4d2d96de2d542df8ad69a47009c0128310995300ec01c86fc98971d6c52d878095071c045764a7f8c1218d452d806c94f702ec53bc30d061629ce14181e294df141427e860909061632535c5e714cf1cbc4084a6387ae0ce42174a5f8a0a11ca52dc75b04f61d9252bc1a1068a10da529c3d7067207bc18d8cdb085d293e45d8eaa9497222c6be4a478d9234e2522c709189528f640d8d2c944b21f46bb4a0d8e02348a00bca35002d28265108a4493f328644fc49eb942227aa4f1ca3d13c5277651489dc93b728e44ed49d39482274a4e5ca1d139526e650489b8934728c44d14991945a26424c7ca0d131d262e50a898a92f328944bc4963903a32a2045ca05011525565028962929b280c4aa4035804600d2015c9fb0055006600c894c93fb0a6c735404d80460132024c0230091012e011804a8087023c0214041811e0102022c08f0089010e0168042808300b40204045805a0112045c9fd0115003e007808a801b0034045400b8016022a00bca77002d2916531801693f3296c00b49eb94a6005a4f1ca7f002d2776535801693b729ec00b49d39506005a4e5ca5f002d26e65258016934729cc00b499194de005a4c7ca4f002d262e52b801692f3299c00b4963948e005a4aaca45002d0206040801680ff01fc00b403b8076005a01cc039002d00d601a8016805700ac00b494d93f2005a041c083002d00de01b801680b3255402c400392aa000a475c95511d501de4dc807691b326e446c48d39396234a492c9cb1249241e4e5890691d3272c474494793ba25e2498c9dd126124264ed89088147274c051491f93c6264248ec9e3128d24564f5898e82f7258c0bd490592c6253247fc963122923de4d1898a82f7247c0bd48f3923a05ea051c905014501de47f807680b323dc02c48f191e2016246cc8f300b1000e46c800291a7234c0014bfd8d9e209c5fe4e63904e398a69cc00f1a712fa60178be897af20645eb4bb380622eca672c09919c9391e01d8e469943003c6504d3b807634ea696c8bb1a5931ee4138c7a9a930bb46a44d979142365a743c3751d0d39561768e5499530b946544d418d963502162c09305892fee3638bfa834702440d142c381260b0a0ecc01f03b1035e01780d6892b00cc24a44978066125a2b5c0950ad52fae40b8bea977b20945de40438036010a020c01b008102d600e80b48adb02542b64045803601125f6c7ef17d93ad640f8bd49d1322dc7444eb386ce1672735c09b1d6538ee04e8e3a996b207c65a4c31807630c26c6c7311b19351601b8d448b0302742c044b3807612ca255c03b095512be01d84ae896300ec25844ad807612b2026c03500992f8e4118be28b0702742c1457b813a15ea2bfc09d0afd15f604e857c85b7026c16d42d981360b6216fc09b05bd0b8604d82e0836702640d941b9813206e2024c035009106ee04c81ba809700d402541b5813206d25fcc03b17f103b601b80ec81df00dc07740f3806e03ca078c03701e1083e01c820e841700e410540f5806e03d216ec09b05b906de04c81b6842300e4108420d807208325e4c8251791120e014848283c7009c0f14e3f813239aa71ece3f1c793ace13a82dc9d630bac72f4eaf8a061d8a756c4a90df93aae40e83b919ca1172754c5590a961fa2753c7e30a9a1faa744c81d1d113a961ea88569d47140c36387ab0eb53a86281855a9d3f1e7c6ba4e9d9a0a1a9a74dc047022d3a660c4839c99cb2124672884a9d2f1dd43bb806c9d2b2efc4244e9384b20e6a47cc8f900ed11ee26284c708c211ea748c299052e0c6a4cbc65d10b123d602c899711e93a3e32f859e9d1b1f8c29387e89beb21ec2b48df51aed271635389c3938627144cf48cf919e000a49bc64b0b6d2346161805911a224da63dcc7b07353a2e147828d06353a261dc88489d0f1cec2f988149d0b1cec4064e838f5221c2740c7a90de939fe0e581c9073539f624286f29cf718743514e79983e367273bc5f3102139d613b839a9ce71ea443b4cc98f0633220fac1f50db9204e39d85db102539c624c85ae9cdf19fc43b4e6d921a0412735c17d02aa06d2734c7371019261e4e989870b4537c63e389ad9be226b24d7c9ef0f0a1c044d74e678e762042732c50108e5398e1d1839b02b22f32730c8250eb9397e100832c935f274c4d786dc9cbb1c646c74e5b87d60e0272ccbb910ae395e1ee8af89cab081c19a4cfb8c66212c66cc6150c260a1c0ac8bef00d9242e067890b1c9d106e0c58cfa8833106c042841893070cec0d08d9d086233644c14e538cd22162728cdf5177136063658d809c9f033c2e185a49c9b25cc42b4e4b935e274c4f788569c93040c08081a115d2) (ReplayFast.packedGroup 6 0x3b440879065830606da831cdf910e60ab420b818b0302043a830c88b0cae3bb282fc89f1abd41762e78590a0b70db482cc0c10615415e2d288dd91ba1b7a82ac1ef019e123c389803f1c9e26244c68c8f11fe250c1118105084e0c82829cfd7098941461e783d100d9413e5f786331096211c1e083c30a5601b2826c1310c31412e2bc84e6a093119c2595047819e2b6a822c39d04f20e8a821c3ab14a5410616087230f9d0f8641387f301520bc401d4295863a0a541f088f8a037222442d8df31cb9111e31e884710960a1c80d806d0a4e1aec3628447207f060c0d9501b82be058c80d503d904610341cd503b954e003400589dc99d71b1c675503986aa0cb20bcc03302f140de2e985ae82f323bc0bc50358d0e1ecc43b4541830a03b20bcc54102f22eba14ac31d052a0c7a819c20106be0912600cf1518013c063f787f11e013f9e2408fe691ab003400780368cc7198c46a50318b661554618502f8b9a170c5aa502d812a023c2638a98a057197c5a750299172212a813c63d0c562d92499c78b091624ca812c71515d5408e4618f2aa043041480fc8ff131940764618c2aa03722d431e85970d8a1afc2a58523101613642be5019899a405e2338482a02b18ac2c8491192223df2809c46d0a9e12aa808cdab13fd403e4be856a87973ccc32183caa01b34043e3500b812a024c3e7500787da1e3442b5003a00e400a804c025005218f42cb50078132027447286c4a00b18f42c843cb9e663a541e58e42a007026404e86c29d2b206474a50018e5220427ffc3451f5d125e2e484969ffb15a42e48f77049e1a9c3138fcc9ff70af43e84ff985220a5c1114ff7868a068421a4ff583d21b727f9c58d1fe311a47f7c51d09053ea61ee8fa89fdb23a44784feb91c626927f4cfd7097d145e2b385170f8d121e243859e9fcf17442c64fe58baa16427f1c6330b213f8628e861892e71e3c246897311a93f7e15e876f0f913f7637f88109fb7025478b4fd98b4e3f5e614896c94cf17cc5334de381c6177c6f14bb78bb62eda7eac91513313f4e40c884c9fa30f7442c4fcf8d4e3da47e6c19711f53f2e77786189247248c3094fc985de1fca7e3c6231f8d053e2dd85691abe053c3534fc7823a180a7e2c6030a1e181a7e1c6c7103218cc3f9861305de0bb42828ca89f8300fc26149238312186203bc1a300ee248a7dfc2ed1f7b1b3c3f94fbb8d4e144c3514fb9818a040a7dbc91d12b1125e01f84c5092e131a7a1c033005a3d0c52e4fb5808213127a6c78d1e993ece1f783ed175d3ec62af848b09893ebe1ee8faa9f5b146c2bd4fab87563ea60d084309f4f058408b4fa582e602840934fa3801a263a7b3c00d13b5099e70886a2849f18947b341bf837e099c1274fa18abe1a9a7cfc5d30bd62b2a00ec01d003600040814f9d904a18527cdc0a10b4532be3338cae9f33199c64b88d48a6f196c29b4f978e56342a7cac1c904c1319e49d89ed063a21640628c669f272cdc1eb8b0c9f23177425085b29f1f081c2548f7e9f1b023c04982249f1733544a445378a6e1a7a7c4c6c71cc13e1e2ed8f409f0b1e145974d2f903618e46974f7b86e63dea7c1c6cf04ae3982710c81b1c413e060678ac09eff003c00580389efb00fc2634f3b8ed6159c3e34cd99036212c66c88469c433ccc31b86391e7533ee482838097df206c319884b108e0a1c70e8cfb1c42058c0368bef0c32029c7774e21850e18cc70e881b0b2216542f3852b090601b42348e20920b24144fa4f7b8bbe203a7bccb6b0f0a2db2488c97112213dde2b485c90d3d3dd632580c517fd125e23084969ee731247754f71955a29c447d4f6f8e4e2cfa7b6c5d51ed7038c2d84f698c3e3d9e2b1869e9ecb0b042174f6381c60cba7b0c2c114ad3d7e708869e9ebb37f46af4f5b983e21527acc8e313e93d5e1b988149eab0fac18e4f5393da21527a8c55709553d3e1608d6c9e9b0adc3e74f4b8fe20cba51cca39156e3cf27a4c72910193d1e2f58f4586c2203a5e3c123178d3cae2f58f2a9e8715a42624f418e5e202a79fc09501221a9a79ec8191e66191c3228f3b977e3ce662b88489e6f17cc4074f3596d22d3c3268b5c95472a8c007800b001a25e2529c2c114a53cae1b9880e824b3cac0924f339032211c42583cd177d3cc6176820c9e5f14ac29488469e5b068c46c89228007000c4b54f2b922e2eba794cbaf128e13b2792cf251e4e2d6c32f8b4c9e4f194432b8b4a9e4b2dcc5ac864d16cd34866908b6e9e47094c3b04f218b26119c2d94f1f8d0e1a240074f1d8a9615542734f1b87ae0eac2174f1995c21c645984e6384be398a78bc5670ac223ea78ac0c3078e0c2a789c0cf0b4d3c467888add06962b0a788c34306822b02787c18902793c365b9862116cd3c2e0c181b49e130a9c15581d29e0f081437e4f059d2e1d6a781c0890aa23c063b28a5b04c13bfe38e8dec9dfb15542a884729df701fc041868c9df300ec01b85b29def063407945818a96160277ac5c31b393bce0d086a49ddb395c7764ef187ba0fac57c4e5790b23bac72b4eef831204ea776cb0f193a2bda775c3eb10b13ba62b4803f0989356e57a8b851ab62c32773c68b0ab21a44042818d0f6e1bac2d94ee58ab21edc771c0850d253b86013802506191a3e36782e70fe51a2e34780870d153b7e041807f0d25)))) (q (q (ReplayFast.packedGroup 6 0xf541eb83e300c2262c5208a291046068444f8873086e3874325826712bd28560048007000a42747948a190012001c0028023004a009c186836b131e268400b82c106da26e418783a5211a2844067831d127a256c216842f03422254514900913c526860048005000e008c0128027061a0db44dc8e2f100e0c3c2dc908d1e52286450889a114820f8c50e89e3077e419c5108a1520c628a432f89790c5e206c60d4a1d80120014003909d143a38bc32b8db0943b3ca450c887f14220f8c0048005000e008c0128027061a0db44dc830f074a38bc2dc908d193a27bc4fa8c7111c610c40d08a290bae367451049a19c5e008c0128027061a201c7948a1914220024003800513420f541eb8dfb131526860048005000e42740048005000e26844d18023004a009c186836d13720dac4c78e2f0b7242347948a191422426451485ed20aa287284cc009000a001c5088023004a009c186908d06da26e484c90bd8c9632d24d0ce2f134236c62f18a28934328448468e2f00460094013830d20ce28840048005000e0db44dc80cf100e43046d8895b061e0e947948a19034210c444b89e3217a2682860cf29143228440048007000a0f541eb8e9f131542fe1df830e80c30014004800714223ca450c83d713160f8c52088231156018285ec64b213142ee4598cfc8def1b1c37b50b9858242de2b487cea16b17542c94fed9fda0102045c2ad083d01867948a191422008c0308009000e00141ea83d710e621c44c586790cf619bc04550b384ba103c1d150b190322f52857ccd10861199e333848b0b3d42b60bf80f4a1571cc440850a984ba0e8a787c6551f41022e787808b054e0e8a853c81d109542960818d57063d428e10586fc87e70fcc065831ca14318cc2ca509f8ca2216430183d502320e724a7c8d9129d42768338a08942b28541f58657213140262f19008a137250c18f50998b7e418a848c81f10dd422e06a85a29e53002400380052116276c0048007000a4244794509797860c7a84ac5b70ba212b2849c48f1c9d422e0118025004e422a848c023004a009c847c3c9061d423601183371dc1422e1b3830c87df0fbc4cb4d3b914e34ea844c64d1abd053621a814d085d421e4528d32a10b17742d85083871a0982840cf2913b524ce3338932a0ff19bc439507d8c9a417a83dc8bd109541e60fe83ff066541c63fb89da9e531fd44f14eb793d60f74175898a9c3b187470e40238012001c002802313b61fdc5164d67831e06241cf4d31918633da691c7f117271bcc37c87a3041528d607081b69463177c502c375101d0196160821c8047419c032802293f71b0440186bc8dc30b0453140658bc638ba014c6f30df21eb4105402380520094011859280c7045c089817f036d008e2dc806500c629045108a29000a001c004907913c6008c70e861d0c66179c2f58979143a26e437089fb1346123c68b898518e2247c4ce89ef0c0213ac5188887146a281443c880c940b1fbc3f886ff140a26c2518c7ef0fe2357c42a8a35140b1e0c501c7730eb527ee0118a0313f600240038005140a1bfc3948731145a005c4c788870ad2357c499803f133a266c4cc896f18e2247c6238f7d1ace168c3008d1310aa11e406682991e51281601187f10012001c002880d0de621e44598783002e21546828d5e8dc328840028009000e41e44f18063148226e40328a290046018425584af010e02242a78557036a1b841758f008dc31fbc3f88009000e0014508891313f222dc64183c9101a11743948eb680cb28840318a4114520014003800920f2278c0118e2f0bd616e44dc82e306ce28444898a1880c70b940028007001241e44f188a10fde019443887a9000a001c004907913c622843f7806510e21e0c5108e1d00c628a401189a3140a063471785e70b7217ac50e89b91a2e26344a186e1142228c4067833706d60c7c0f7898e8dc316e450e8d1713122f942478b93101a0ccc37f86e09727287424785b90012001c002835f131e34c44d84a059442002400280071c3a41e44f1806311421fbc03288710ab241c2032ca211c3a0014003800920f2278c031818f00ca18cc346406590da1fbc3f880071e05018e6fc87a90fde22844398d23143237e451480230c3a00240038005134638bc2f385b9143a345c638899d20be1e6451a40238fde002400380050c96195c3268a4112f222846fc8873055a008c208839320f6022a011cdf90fde228443982ad140a018c0308065004610540458b9320f7154c30d40238fde22844398d231bf20ab420b8023030e21243a4861a9a470ff420180231a4541e63fc8a2ca0ef0ff483ac8ad10e541ce3b48016a0e31ec40454d2386ce348a837c1930d4541b63d58f00a0d7154430c4023879201840048007000a0bd40118a31137141a63d88870a0cf174c7174a31914228545088009000e0014691880f079216e450c83d7067628c432590630ba62822831c0cf063a250447b8d9c9da33fac2184a319422348c1e48a19067628541eb83a51142203440788170012001c0028df910e60ab451884171452021c0c58ed11412176c2db86eb09593b460d0833b019e0c7449e895b0862227c65a8a349463175c2f68a21143a033c18e894111ee393c24787a914611ace0dd81b30d66060443940239142203c40b80250046001460290630bbe) (q (ReplayFast.packedGroup 6 0x1fbc253868d0c32016e172805a8e13059c0ad839e871f264477d838f0bce41c21c7c005007200ec3f88f730df2268c77d85b913221c243f789cb071e212c43c90d113b633bc2f585e3116622dc4508a091372277400b89f913a6123c2b481a10cae283467686a6871f0014384838f1e2e16544aa90829ee73bec384838f0fde435c2f388031e2e3dcc425508382c62efa7b9c2fd0b293c5e29584829df700141c78955177e1c2475bc0c30b21333e32f88548e1300141c78955107e21143238e94871f001401b803b199e005c1c7861d0c7a277475b89db11321c2486490cf13ae384477d8a090b6e30543258dd713953bee0028eb713b6333c00b8709071e18f44ee88992192433c4eb8e11139a30a462380830c8a15fc319897912aa3914131861d006e00ec01a802b129a00642cc864d1df640246eb86a30d3e272c0c9816f1ee63ce44dc81a1033a36744fc8f1713d60bac68f898b200e274a79cc5e902213ade1c7863d13ba1914667801712aa3ce44fc8cef113e3adc5044cef800a33ba75bc005071e191c03f863d12aa191479c81b713f227740418ccf0afe18cc4bc861d002e1fbc01b803b006a193484189cb1ee6179c273873b131e0b0408889b9034216fc1a286a3134a238c21b8ff7074a3adc42488a113a53ce600287ef116e3ce2841c005071e18cc4bc863d13ba193430e8ccf002e1fc401c803b12aa16ec2b48d5f133a267c6388d011a2e268c37c86fd0dfe1cc43c187cf131e0b044fc88b71e790e3e00280810fde21345f6838f0fe2020c17e85950ec63f2e28e850697db09e48414a4f84fe0b72384c0050fe200e401d86ff0e12293a1c7c00500fe1fbc4268bed12aa0bf42ca838f20a20f4428e8fca871f00143f783c1071e0f0c30c851d00d9348e158824299df174c77c4ccf800a1fbc03f80370076020c4aa8c7f21aa27e44ee90dd108e21346bc887911660e944e989db1d6e348c5f6869319de26e41a481a1199e10c25f6c7ef0c2a2fb40acc1590275348e00289550fde31fc4fc89d31d6e43244ee8039007600d44bc865110b227bc66a90cf0dfe0b8c17d82f5048a348c4c8870313453ade1f18eb6a1bb43744c850df84f21d8a86ec00512aa39143f783cf1a8e22cc83850d58fde18f445c8846a19f20043fa89e3035e0b8c4fc833d13d5432600290ce9ee7162c2c384e09af709dc1304c25800a43520d7c1af116e435a527c6f9134506be0028a4f079202044aa81af1af60d8c61282da9af706bc1e48d7b21921fbc7b950c9800a2554184827d1c8935ee00289551e6506be00283c912aa3a5400281af079201fc040843f08ba0d3c6bd8f73a03621226bdc81721b910fe1e4843f02c205744258d2f8fde0c2a0d7ca4f002e0f2422a8459066e0d9c1b18365069e276c4c789b913d61c8c6bd81611a5e06bc0aa90c9109625e44ee8963102e172c4c589d3100219447b94d7b800a0f244aa8e94949f00141e489551176293c612c0671d29293e0028a4f069e0d8c61288bb079201fc04089551af6213c4258d270fde205c40e81e308420c3c0ae84589af70014527834f06ca255461288bb079201fc0408e4321b6116480d8d7b1092437640e8420a1b705840da4c2591760f2416a8c2499cb056c09e4c25a03600144aa8e45109d293e002895511760f2403f8039006e020452782d705aa30940028d2703c63b2418481650fde212a527c00511760f24527845508ba436c6728d270fde057418550db9af621243f78331084143663638a20a037406c86bd0d113b543563c187851952268a80dc00512aa2efc1e888192036228486a50d386160c3c1b581e2a037001401b8039182227ac4aa8bbf07a21dcc00b877b10321d9c03f8081006a274c869841f13f20b74444901b21ae0c2c184816502ae078c4258963048e22d44c586ff0e621cec4ee89a313961e142b48e50a1af0f441b581e301860c3a80dc0050ece1dcc00b877b12aa2efc86989f913a60f444c888190102020c17290d713160be41b5898f21b2212c7218bd313ba25e469e86511e021e0c80d50d9907e201c2c850d7800a1dcc3bd808108460b744aa8bbf07a2206486b883f0186001401c80351d92091c4018590a1af0f4486ac6471095434e00283d1103201fc01c8037010243444ed8c1106ce22dc425816102ca115c18582e5084143463fb8990a19f16e477c8e6a879700141e550cd8cae1a7a4b0c8a512c1432e2b9852ea19321e4440888d1136274c4f189f9102e2fc21e5c8bd0795431e1ab8332a18b033c08050c38e6a17b440550c18bda3d0284ec675196928b639b88148cc3061407741d78e2a2002012c4ad0b6d00260668008804704841ed817a801319842d140078576075c10e4005800a00240038023145a00941aa9070a13303ac19a508d82fe116a661c0c51985419e32f85a2a0c7178c455880ea067197c42c50098c9a168a794c7f913c53b8624790569c5f207c4384e1d916e2032011c0231dc136c639890329483184c2ac875a94531ebc341887694431ea437e4a1d853e0b7250cc8770faa21ca50ac1b30d852846154820c934327844ac426784c21d92030c8af080621c2012c0251459009e5e18bda804b0024003800520e238bc2dc908d1e5228645088023004a00240038005004e0c34187836b06da201c1d2898f1372268400b82c1142a) (ReplayFast.packedGroup 6 0x315461d88e5113e224c8b08a969877016c55f87671c0e365c55d48e580b62afc40f81e51f1e1bd43988a8b1bd62a9c54d85690dfa01f46f28a97115a321443784ab11ca3b6a0ebcdeb154e233454d856903ca3e3c02d8abf18aa1bf424286f518762a3c8b585c912de335426281d7007e377c55b4c5580b61ea455f4c3b80b62afc3d488cd15361fdc55b8d8d151600fc38f805b157e380454b8deb154e17240f28f8f0dfa1bd42428729156615a444f915b098a192c4b78df913822aec3b48de49443100c69f48cd83ca458c5479165156e23346f58aa71f1e016c55f8ce91566459455b88990b96075c4e689d91852238c510849b22da30ec062833507aa100c54b81a1086a0b0462a8a8a94433e3c02d8a21157d458e7c7805b157e07946748ab31bd62a9c8b5916922c6250c4ec916703af172c44c81d6a2d3016c55f8f8f03ca033c8b4516380b62afc8b59162a2db121425085a5153d45ae19d833f06862a5c54590d7156d458e0f29162a2d32a7c2508a20a2c70c741ea9162a2cb3e3c02d9165157d458e7c7805b157e458c8b3cab722cb1cbc74051639f1e016c55f8ce9156637ac55385cb1132075c4e68c29103e1ea443b86fd0c9612142508f13153d33a63cf8ce880b727a402d8a970ff2458647e8aba9ef730ac7bd80eca2bf36b442e515d903223128adc71f007e0d140d082c10ad21a9c4ce899f125225bc68082251efa1b4c6b64e099c1227a28acc5eb2001455e39a8c18a2ab09c413984368a33146428a86a89f43196c7d0515386aa29aa8a8c1e3061140e632888549c170b8c81c405b80b6384a703c76915661ca47034a4b8386078a02dc81900b602661718f8f0fe5016e54780991516016c5e78aaf149627a26e3c76d11d92f3e19c870703de1b744da89431971292e709805b151e0264545833907c637ac553888b1c12215c54389ef13ea068449e88e317ba10d454f82c10ba642ec5594987930e27ba02dce13151e026454583e31bd62a9c445878300b627d447187f7156e292c5578dc715660b047fb8e0a94971e1455988b3179d016e6f58aa7151e384c525817700f201ec03e8deb154e453c551888b193a192c02d514f9116194464e4df788da12b204cc9e901322acc71a88b31c2502664f48a8f1bd62a9c70a8a9b0ad237dc54f85bb229e2a1c2f583750131453e32b83e3111645360d08cad229726643534df782ee017c87685d31c56120c2338df70b6538562f38cc697eb195c2df8bdd1b463c4a466c8cd17e937ae70a8deaa29340444f7514797862f726e5c2e51b95451632f8d16a2871edc7305141802204ea89fc03f1b413dfe15c8f7e9e630cbc7988332a27b1d9c3ad4dc5880621ca04dc09d01361e7c6e2513b818a3242334c0cd0cd2168a89cc3571cbd32be6148c47195d44de09c9135905218520bdc3e702f544ce3928953807e0d144a9405b9f1e185402d87f2875b0eb4217500385ca0c3a70ad003116a3852898c5050c25400e555900313d144be03d80791b1a10e2801c5e3200544b637e86f304621d12895c3e317b910ae2158d6ca253065c351512788de12b2892c46f0965448e452884a8f7b1d9c3de884d074a10ba7c7cf8f1c29448609c83a0a23b1fc41ab832e9f87238c7b04f8f9f1e05dc02f911d0d9e3f0a88fcbe513e2289288ec5e7223216527c7c1770b1a11ac2c886cf1f1d446e09c8618a23311ac241511788d63c5a056c0ad0fe5026604c809700f2443a88ac2eb1b950fc61f8878d10b9444e6148666a223079437c510f822e045405280f4a21b0f5442c510b9852345a884c0c10b21441e1fb910702ae2eea883c34f06150f361e68bbea20b1cdc881c35f1019383e1df8e0e9d07207c7415101910221527f7cbab1fdd43fe4fa88e3085d3ede1988a11065d3c6e44a8f1a94c70f5c5318fb706fd43f6413825f0ec543de186830902c643da87dc2e5061243e61dd83bd00d943de143806c937b03ec4de50f585e20bcc4f550f38e623132878c36b06da0122877c5c3182543b62e9858c9f2f14b40b3806c8df70b9482c41758942305c7cb86fb1d9e03743658038824b181c300817502960492875c81d1096211c1e18c7ea1d320645df83d11095439e0ff86f4a1cb205c4538d0f21c2435434490e3880e21ca870c8a7102e43763da840510e1435e4568c82a1ab2a3c006800b001e27aa868cdb5182e063407650cf85ce0ba467750c9966a2c8471b8b0a80430ba436382e719520b8c1728f010a4211b437986fd04161cb43c0401f8042007c36a50838176030c09e506ba0d61852838ca87001a003c00589b8a0a3413c18d831d03de033c569504f97b62d427e1c6cd1f1f02ec4aa4f7f857e23ea002c005209d30060028c009ee7001482848d5800a235274ac0051d293cf60028f3c87c300141f04447800a111a66cc00519b138860028e209e6700147c74f05800a3dfa77dc0051f853be60028f329cc700147314081800a020276fc0051dbd3a5e0028f0494ff001453f407f800a01fa01bc005006d020e00280828073001401c4e45800a3be201dc005007532a60028ca89c8700147224d47800a390a693c0051d2d33b60028d4698ff00146934c57800a31fa5e9c00518ad28f60028a3c97a300145e9406d800a01b25e6c00517992efe0028bbe93bb00145e848e588da1a5c472807900fa))) (q (q (ReplayFast.packedGroup 6 0x398e02d8e629d2f016c74b400d80b60032005c05b0015003e02d800e9e3f016c78f4e4380b6390a6a3c05b1a8d349e02d8d269257016c4954ced80b633b263fc05b18fd315e02d8c5697a7016c5e94a3d80b628f25e8c05b17a1012602d80488097016c0254bf980b62fe2036c05b00d92f3602d8bcc977f016c5df49dd80b62772672c3a10736061c67251c9893e1bda8e3cb6520662e428e2c05b154e002c007800d00761bda674c79f19d21bcc24f8aaaa38720643b98760a383016c31a863100d946fe3268d16a37b03048ddc1610b2146e61a485c5100130060608c00a36f016c7b98849236b0a141874f6780b6003c7b351b3904a1d6a712c05b0d061a1471251b190e23ae419a51af8a5614b42ca51ad97160f8c59851ab8b5a3bda8d4cb0103de2daa726c7850e1639328d3c6bf0d8614942be4e2d917e38b287cc05b21f1300602d9059061a30048d2c2832347059c1e951a1850e0a14188519f817a0d94764519d80b62efc3ae4fa380b6003c7d14eff80b60cc437c8eff0de9466e2a9861b1882184c8ccc15b1f51223644688911661465e2d89195814a03b274cc18f1d31464e1f183eb166a3acc590455f891a157c26251918fe21be476782ab0415463e7f485a4a31b16442ca85e10905462e02d863b0c7e01b28c4c89f05823fdc56c836d0e3210bc1d28ab914fa28ec0f791890df62c828c4c89f1a9a10bc0a6831b074e24fc6808be50dbe1b742a187891fb62ebc3e8876b11dd461e42e91859b5a1b728afc78522be34628c1c6310c314606444917f87c621728bec05b0016003c80d517b8ec61d6c15382609317016c006800b001e262a8bcc75b0ec21b3c8bbc2a504c145d602d86370c723dcc74a50e980b643a44235173961e221458f4e2180b622dc7105171936623dc2dd86571a2d45be0f787130dbd28b61b888c1145945b62a7846d0a0d45ae39886f4a2d303a419a5167802603ba8b2c7b510ed3ea60c28fa8a2c705740d95161855a0a943ae512f82620e82895c49d0b5d43f66828d12a167159423c84bea14f1e94437509b8e721faa073c0e700fd08ee02d823b009141e61f5832281b3036403f50618afa1aea69fc1fd1a7d41560cc8fdaa08307ec122503d8bae16ba48ac55515551e4e623891510b2215430082990a7e1e4a7ffc0cf20ad3ec60c584169f5f186c309815b02753eae58e876916313ea6055813a9f2b0cec1eb8df69f1f1c143808b4291ab016c00588d48a8f1b6c383870115dd146e2a3851b0afd3dc60fe832c9eaf063475c4f0f882641a2783c68719253c1602d800d001e002c4f14f03853e091a77fc18b17f13ae61558aa69d4703ac2d84aa780b62a9a709c5c31c253a6e21190609c1f0d1c7074e31867644aa6f6c5cb1bd9386e1778eb88f7b016c0ab806c8f771eec3de49838b7e260a709c33920a9383e2e58efe9c13222c7ff4e0791163ea2700c8971f5d37de44b8faa80ef024403b4d3988d634e2517ca2f1ee137b61a48dec919b22544664deb8b763c3a6efc89b2081365e2dd8fb09b2b15647814a7f8c1629fa514c8251451363641390b29af71b2c7834d09904638c2681c81d1c1d330e36790fc997b20947514c8586ae41e2630c5cf20093156175903c988b0a8c7ca4bed8a9e37da0e7c1cf17d930ee0e28d7a8a8302ac2a04abf80b60034005800f13452aee02d800d0016003c4fc4ab79a122aca330c0ab0cc12ace02d800b001e00346544aaf95e208045c04aab80b6340a553c00d1e092a7e1dc90a695370d3c201832c952f0fac18d4a93890a1b7a547c81917b12a2e4878929020a330c1104a8790722312500c6510c421a7a4f4cc45100125562dd8d16929f195c47ec5a7183e344a472c2e301c60d4c198405b80b62aaa466c3ab0dc1204e0608369061910e641187f287c3072c10543af83ca3182139c3551019075e84d89b482f323047ab4177915a3caa04ec5bd2011026e0e281e281330efc4264097929e0eba046c5e90b2101f6060830e80f707e4196405d86d217a40608e9a80b7016c7048a8680b7016c55f87f90fee2aec55b817700be2a5c02e8d9480f30ff4438405d9bd62a9c44f81a100b62afc40b81771142211c425807d074a1d9c02e8aaf0e0201ec03c83bf15260264547843907ae21c4218878312b6257449e8d0117ba39743e38a9f151615a41b58813153501f640b8f8f07922a5c19d8bd9151d017e40b88a717e101764f4807d153605dc02d8abf1f1e027404b807b00ba017c397809b0bce202c27484e7114211f43c0881f0f521d7437a8f9507c2164203ec1d702ee016c55f805d00be12d446688e515661fdc55b88fd152e0234545873102f21e047c7807b00ba01f402f881f0f521d743ad86f50de611b40fd8f95095625542838139197905e63fb8ab703ae23344728ab311fa2a5c0468a8b02ee016c55f88a1102e212c8978e82811b37ac553889f034215a42e4808d14020d1401f82c122b6088c4968c8f125233c4613895d1382041c7be84c514ae3fdc3e887cf02a211e4139829902f126f64568e8291fb384c3fb88fd156d239602d8abf013627a2466c05b157e1c6c38b8ab71566026e454809a83af016c55f8f8f03ca233454d81d70dfe1c5c70d86f483af07947c78c550dea075c39489e883af075c4f44795937a1e520ebcab303ae27046f58aa7119a) (ReplayFast.packedGroup 6 0x300a986cb7926171fe45c6530996060d0c568530780d645e2982c2ad1e4645e2981c00b0aa2446e414911aa603481c6edc2e91bb54ade17192b68b07160c2ad52ff96361e1458e52fd9f52185a827cafd209e2b92965d207061d4a6694c92cb112a2cda00ec01d140d4bee0448416a5f30b8c18652f78b9e4bb297ac617257a1642979c34f14ed4bc64608c2aa5df19f4007800b1c894bb62d885af11aa03a4251803aa5d716446089109017603ba974c0bb01014b9e58c8b2d16fa2bac5b48ad1259f4b3c7e852e588ce12aa947d28f1662225c5b652e386d20c2a851c73121454b860058016a5bf0b8c68e52bd814e4af296ecb89166a227c5b8529ba5362e445c4888716e14b6e034806b07a54b5e5c88b8911122cd2925d24b1f3a4b5c00652d98b5612aa7cec18f030e3e7296bc6cf104a458296ac2c116594b4e1ff832525a3231440752c38fda4b0a967cf591c114b36207841100194b2e43d9298a593216442b92a30f0a4a92963d1ef15854b160c781870c2d4b0e3f781d2a5831054209800ca4971b3c41285030eb6492c30952bf85da4adc06181df00d94af60ab813aa573154495c4b9997322d145aa85bb16dd4aee37e81cb0fe546a68d48ae88c2f209430b52b98ab246ca95bd207256b0d3c18452b389b613342d752b18fea1fdc5bd52af86ca4162956cb8f25571fdc5be52a986d647b2953cb9116ae195c5b85291a5222d3a952cb6b0cae2d42951cb8b16a6195c5b652a18d961fca94fcf5923dd4a765bf848f16854a6e94d8b8b10fa2db294dc87b11262dca94ccb8b10fe2cc294bcb550cae2dba94acb9516f14a4e42688470772231a948c65716d14a3e44a889316554a361e1806c984b30943c286c713454a2e3fa8f04a5133c14943c7f9132144be17288290eba1dd469390f9225d4a160c280ab01e933d631a8e2a8ec31fb43948cf48ebf1d843f6875ea2632094898524f801a493a85fc2e5217d4a0e3cd879d11a9482e0369207241541060ee9040a50314a4903527f8c9a16f42cf527d8fe60b9c174803a9ce7207c739527b8fe20c324f4c721068e0b044f4527985d20b9c92e52778baa442293ac5d520aa03042c885291c863dcc939c1e106213fb60cf81a11fd9415606090b4978f415421a49e99136171c4f48d6c823b04745e34f6591360d1c7b25271894233aa937cdb5182e1a2434388d482eb1cac0ba526d8d961b244f5526b902e228c8fc526985de0bb41c7521b95b22e247748b70a2d31a2434391690412486c3f882ed24ba1bf290dc209066a486c2d68d7aa2d30bbc005820922d1176607185d90b6144ae2e8912aa4cf33546e452638d62498a932c61d0b192e9e399849b174d498e356858ca10f19e48435261902e1fca92fc00f094648628e4c7b323914976253803aa437426419a91692436489492a8036a133105484c525b83422dca928d24b24a1496636586fd0f421e8c0065247895210041ff9246a4af38443535255894e1bf2929c3f7073947ae0749224a053211c8f59028a4a3063c2ac82ad249f002c00789d2a49b0634921524b8ab2063c156800ca48b4914198524988022aac171834f07fe23541985247801a48e2922c6fd24871eb43d588d4a4832cdc44d8b8aa47f1fa43f0828105b1249649288f0a47b1a2407586f10b6d22be3cf88af10e948ee17183511cbd48e625384a9001600ea91bc00f00160034504523585c60d449045233a38a2acc37385b6a4632c9c44e8b4ca45f0ea47ed44f389e6156c2918472a45b239c0224e6f904239ba668c5cb0e4633448f7522b848e091413e82dca453207c3d78876a44f0b8c1a88f70a44b1b2c364803697970d2c01f8bcb10010b6e13e82daa447152425552218bca462c2c8521f84124876209832ca4371ecc3da88d4a4333c7c2db4cd199a2200290bc79d059a1f9241dc52d107622dc90b845908aa05841b9806d04f60e7c1cd8e3f02fa0bcc317813ca42f14b441d828100da1c2414d877305b548561b8845508ae0b440b0806ca4272064908c7610eb60744130520f880e21c2906cd0910e21e9446a520b817a0c2a904c2010661481e1e383c500d9481671590ed02c614ac03652038c2a184c09884fd00d948066658c630be61d028ffc82707823a4a891c63d102e448a8fec73b0bce0d7c40851fba3f62b1c19e8ac2a3f70d241a18af893072d5456b8b63170e2ccc58f8b0916de0f5c326889f130540fe362903f0d7547e667691eb23e947de2f387351bd147d642488470c8a3dca8f9c36720c547c63978e1ca3df227c8f75185a30a21528f7c2c11fed47b60ee8308a3d71df47b951e98bc634c28f3c7f9169d3d4637a8f510df1479645b8f3ca3c70f5c1bf425b84b600328f0c63d12c1477e4538f3ca3bb1ed443851db8fbe1afa8ecc3a1030e04f21dbc3b7076a01b28ebc3c323ab0f0403651d38782390a875c8a321d5374e1848dd3061d47461fb832ca39f0ce40f38cb8a39b04f40368187078209541cd51cb977e2132388c79b0f3a002a046c0b901190f361e68aeb0e222dd21e6c7030e3a2bb202dc05b07993e5e02d8f96a1e3016c87850f780b643da87dc05b21f543ae02d90ea9a77016c69d43cb80b60f2a002c05b00093dce02d8f729d2b016c74a4f3d80b63cf2223c05b088d336602d8cd897df016c5f74f3380b63cca77cc05b1df1)) (q (ReplayFast.packedGroup 6 0x2baa388d081103618cc388892309fa4dbe7b9884c8e234204319881b0e22213442393130d6240549ae84fd1ee54dae95587f726314d3636780a48e234204319881b0e224d349b5873c814b029401b534da10218cc40d8711078632f49b987452626136c266934d26de1a4a9c2c37714ed4e0e3ad82a70ec54e0658c8bb916054dfe9bf8785160e3bac58e537f96363bac5825287801a4a1a9bec75f011209829bdc7b11e454de60ed81d2a6af02143db9356a6b3209430985030b224c4c9ac9377810a1eda9bac13500fd4dce4128733197a1b1c7f884831fc246cc8c180690f5a0624750536fa6de39ca9b8cf8300d94dbe3638cbd1d061a1443290d91cc20a8c559534d8d8e32f42d78c170d0223549218e610dfa094c62253078f6a07fc37e474383c20c2239cc7f916051c461e18825210218cc6bc8743260e1ce4034851d1fc218649ae8923109a315c32581191dde02ac6718c1b074a1c449a688790ebe092c956838326db2c7c3fb8b1887073bc472b890507051d0e3a18825210218cc9b5c84d26d312047b95367961e0f8c57b53658b6602947225357825604d49ab806ca6c72f3c86a5361966e2c9c6bb8b2aa6bf16cc3f980e90d9e00da9aec613269e18623a1cff10e861e5c36391b2a6b7311419a5359904a185498987bd014e4d5e7c1807ea6ab2d5c5c18d17168d4d4e1eb8b0a84070cbc1968037040623529a8cf591c0d4d3e0c492bca69b4d343a18351264e08ac199534d8fe61ba419a485f9b5a217a9a5cacb0b822b229a4cb2107d62c2a856c11714f642b4089533b89b6136435d531f8c2e1af40be92f499f3173c67c531996320f745964fe19fe2120c29486129d5f2c841ee8b349d43002c09d475387ae2cb21e1c7531fc20f0a2cdc36706150f0e1e185291d424d1c3a988292032120c31991c109b21cbc12c8eaf26761fc4367859b0c1e4c7a2cdc8290ebe0ab498c85590b36020a757c40f082222447575341a06e4d042d953478e6a120a7f0c46b08d220a43b1916117560e5430d818f1fc14d162078683001d4d0e12c8762a60f1ce42414eaf9d5e4c1a9a0c67d11a94cfe3f982f305e23912991c7f10d9e4c8a447c88f16e22e3444e8b349d434c941e148918d061ebc750488f911e2ccc44b8b6e911f223c4488b2aa67b19fc2d74f9d85ca3e7299dc82922c2096473087630a061eda99cc18b11a94cde2ac87b6a66b28945895333915a33da98dc00b26354cc63f9868f05d201fa7f7c825002614147f7532da65a4cbc5b6888916554cbe443888b16614cb65b98b8b113e2cda995c88511022cc296bc2e705d2391294cd29925ad4ca60b28167061d49460439250a64f0d4497c531d9626033c5625301855a21ba969cce30c35492e171830ea21f2dbc5c3889f166533461a48cd0911b443c4468b87112a2cca887cb35171a226c5c44a1186a64be23a9c3c3104a1d4c0c78609260a28445d58fe18ab2003a508c82507861d4c3049305031e4704757862b263a14a45088693083a3b7c2ac875f18764c02508c633031e1a0c9834753a63a20941e1852920323f8426d84dd09b218ac31a858b0c66470423e875326562844992910f010e02140c5818726323e0c03f82e90161443e20c91c108420ab47c1932906e63cac222910e9423209499690810e761cbc96982ad26321074757850324960d6c508861b1f520cc2969cea11f064b4c924841ca5a720948b0930501024b4c993532d904a3efc9904eaf904a095c00686cf1d5d4cae319873521014ca6412932908414bce17192f2a643062c0c3807f05de02c23a9c3c3104a3f8423e91c10c66162c26c84dd09b64c7429490190ea6101c20293210f5e4b0600693068ea74704319882525824c9439d932b055a105c0c3861b0d1e1d4c4dd807ea657470431a862b104a3e0c4378805265629ec03f532b904a06dc20b811726534584982808101e64c9e3f8860f01614c963199080a64702c403f52c1882a104c99087af25824c1a990cea11f064c1a7f0c5291fe2120c31a861b00263f8298ec825078614a480c931d031e182433e9305001e235460a8482a63b0f0c29490190b0a16ba98ad20706154c3e4628ca4a61b4c345b8888b16694c3643f887d165549460448420a4970bb41778082a1034ac49864fef8c36056c7f0c18702753e7687c830e87873fbc4128f9d109a0f041e1838b1fc201b27ced3211f3a3fbc98e930f2606492c37f908108fa3ca67948990a1033e74981864b104a0f547f893150c321e0c2ac9251072a003c3b189cb21021b1c55f885f13de36ac4ff8cef246d4c867ce8fef263a4c3c9818825249621a443686831756211c944530f9fde209492582ad054a458498793150fe204e427e931fa1f20e8298ecf9d1fde2094925913117be1854040899101060e2c42687f91e094c6639a872f0f6d4c56412875f072a1862987c2ad17560202840c00b21014bbe0c386149fdf20947ce930f1fde21344239313087621a420e4fefa61e3e74412931325de004c005906b0ab24af49888feea5df4c3c9258f9d262a108420e931909b611f497780831dbe328c98dd2b11ecd4c664128ff10c3204ec0348067262f44648bd5315a61e492c7ce8bbd001e4c1e00592889fdf3fbc9838482a627184c30a8ff1257a4c4626d8590a61f492c41282ad260a2eac7f7808109b6) (ReplayFast.packedGroup 6 0x2f2495c878304b209e413a8693031a060c0889401266b4cd45c58b7316b22df45a48b3715ea2b6c2dd915aa66b4cd44f98e1126b22dc45a38b571abe2e22a00c459100a114a9ffd3fd1cea47049a08ee527fd4fee73a860d0c160f0c9fd53ff9cea18243058bab0ebe096426653fd8c5639d29fdc4cd27d641141798edea6834fb473a86090a520f0c39a9347203244642c293fd27f61a049eb9340a7fb22a49ee53fb9cea4fb429487350c5618cc8e0858b0b0a1cdc0269119268e1ca4304860b0c9618741e186ff17562f2495c8edd0f061f5c12c827904ee1a4c0c68183022211649d48311066e3a4c9fccb9127ef1fe45be4e93a66a27bc4f9893d1b5638449c593f11d264fd65b893f38ff22da29f8cb1115c62d0457d8e3916493a4e2dd89ff0d463a4c59742a7854e0a8c37e51dd8d061a148ee800ea7df226459853eda64a39d29f5c2f104aa0e8a9f4c60d0c164f9e1d1825923814f9609d92bd02b2019c86951db8bc6476a9f1c68127c3174c9a053df96d2224c5bb429b87360a6c22a53dd90421a0c34288710f4e003a9edc82514814f669868b9116e6225c59b53d7904a4e0a995c7ef06a20c2a8edd1db0d7939d64128e749a7f1fbc69f4e759cea11ac2348a408ea71d4c58c5241a4822e3c5c38889166549069959240910b22145c78b3311162dba442d3d7110a220c59553d796e6227459b51d5909a11fc8ea53d5a60e1d129e9d0f907354f4658483e316654f3e5968c9d16052e765ce833d06822b829e6c54b0ab21f9a520c92314824e0c00753cb915234229e4ce451dbd4f1e1cb8762a2871d8c1cb87f29bf722a46fd4d918fe220a43088d90871b0bcc1c68081228538361788e0ca78b20a430986150a3a04c403653c3878221329d6c5550ab21bf29becb8515ea2d245ac8b0d166e384c56d51ada35a2c1a88dcb2f07c62c12749c1a115a539d6266882907860b9474985290b16470487c8e751f393a4e26682e5105202649d68e9309b616244048ff1061a1fcc88d81c71e513a4e2c884cd10520f0c7498ff11052164405d937c9d27030c1728e92a7830b941d992aea75b1334414809921013a4e24090f91d2601b29bec09926f94dfe0ea86d4a6fb330c79452b38ad2123c8c74711a3664e0c3db44cd8e22133440d8633108e200c4268f730a3a4d747f144cd8e2213343978ff1090601a42948f830e624acc2c4880914ee2094950466da6fe03ba266c66d0e2222442668735268e3fc4034806b0a524acc2e988250c2618644918eef0d260044044879b274d3b8e0448ee2899b19b43888891099a3fc4241806900d614a495985d3104a184c30c89231dca3bbc349801126f94e9e130875ea56719c42c84f838fde4e9a266cf8309021c4439d8367240e29ec266858b23820c440ef8f289f072244336871125361cec26d88c5194a460c9df93ad1f064aca9dfcb8316f62e245798b3516164ef63c28bcea5674a6c8c192b3275b4a6c462920126b31fe497352b3a54a4eb44d14f838c964aca266c48109b61644061806d017613343368891104a4d647c1868f26c93e0e76f8ee51f05460e8c18b908cdb1c4431585e3202a19b439793b8a7770824196466d8e22178c80a862b0cda1cd49dc466d8e22178c80a862b0cda4ee67f88671904a4d72336c7110bc6405405d862b0902224441286710cda1a3c04092c0a76f4a745a953b396462e145c58af5166e294c58652fd87d62fd619f8bf4a5eb15f4043854b25e9460e5918b8517162bd459b904316193a8697e85b091231c441e188211d4222443978ff1090601a429493a726ba1fcc2c886e527653a8638888a117dd22461e187111d42136c99988909d4320847f884831fc201a429491830d0a1a0c9ae8ea10b221ec49d9c80310e122461e187111122208439a9347115228647f88069230621c434286830f4e3a82448c82111223fc4241874100d214a496d836b274e4d741854891a0fe4b7441084db0e7622445908b7b16e22e0c5c48af3166a4ecc2c593a9161638e49dac3d7067224f44ad9188a767164434780bb13c5224639d8821134622442c593a9275a4ec63fc8b74a75b4eb49d7c7f916ed4eb63fc93ab95d62cb48218b02a7530b8c1aa92f90fe6071c53b49a38ff22c62448c73b09b2133426d88210b22224434780bb014a263c040807f13f2268c00b8c912086435296ed28f25b94e9e30c892319c541fe41088ab20fd43f65b78b9916aa43f486653a596de2d145c78b9916aa4a5c6898c1f1a2d4e363c28328a67b38e49c6893e9c7307bc71c4e6fa67a39bc2ab84aca747037c46a53a19eb20ca2934d2690fe54e7e7e88f8510a94d2e9a5902f0b8a2ce29cecb1107ba2c929cdc5e522114e6655388d5066502ae05580369f273e4c591539796360f74597537f831a4dfa9cac3e3161d4a5e94b8b8ea6ff061430b5361a6fe215299ad36106522c8499a8b16948320942818a408593094c16482889f0b3e14598535785c60d4418446718cda209433893570c2919b641285030cda184a9c9ceb906653fa62b4848f1fd225529c8cb6b13fe2cf29c7cb511b3a2b4a1becb1716562c041eb837c84e31f3c13887c6a71b2f948b7538b96262bf459383d7209d4e2657d8d1716094e1e79f8aa4924b2c7c5788b81170e2ccc8218b0883b324940ec537396620f5c58352d5a5aa))))) (q (q (q (ReplayFast.packedGroup 6 0x4d4145c68f00fd05b62178431051605b446b546389fa1d6aa30c1e126ad517e4588dc4a8bb0a1c187519b9162438a785c50314b5134e4108873055a208478584d317f2466c46a545b979a09e41e954598302062c08a5073801600348398990a8af0d8c0ee8310a62b0d8c98a5455880a101c782545385a2114a989d3132895163e95e858ea88f511c5c05451891e4cf25efc82108222f7c03f544f82fa4af2a26c6150b2a061c95e544b8c2a4af42ca53419042140c73a9341177950862819420a893228c3cc8d329ceb349c73a54479c722c22906c2eb081a48348d84a19801a003c4c840258cfe286401254458b2a29dc18681df238150fe5968b69169e2c0ca1f8ad0a8872cd45b88b0b16ae50fc56c4a19904250dc26991dd14321e9c99c47a5810e02243d2841710e90096410867f286e477450c87a71e160092a20c41310e13c2e33f88210316061c785861aa87f06848624f0b89a63c2aa1ec40f1cc60202520c6cd0a0a29026dbc1391b6e4482a1ad435210143d603390f4a8770be476d543986d2045c11c8310a86f208433f886ea86b228c8ba5311969a2d5c5898df7164d1f7e06e8036875b42043ef873d075a4c42a19d35d0b294c46319881b21d2231c1e4884d177e1dec98843ad8fbe1cf41d69080a86327bc49e8e308c732efc31c881b13ba212a2a6c51b0afe15343ad542f85460724108542d8272020aa15c505010150a6141827f0481509e3bd89fd058e46743b194258aa61eda1d6c5e1202a030c317881b177e0b54426881b0c5e43a47b988410ae60eb2a11c57f09c145d640d917521d1508652d9402a50346848e0438da83a03049ac838d238144062ee9055220211f496b5101a0aa507494092ae98933124880538d97122cd49c68b20a83f05740af830a9ce339c496b4fad8ff22d5a3f3c7e71f5a1d7aa0ec5e922110e368d0838c99871dd4661541b90961f744265419854a0e72128c2510735505e40d94158c66306a81dc00f2075504e693879d1e4550461b181e104811f7e840877305aa206c31988470fbe503e1d6936e80f70bb403d54098eee5022a06c3bb03c20b94184540b8082131a661c4fd1985500e4129402a8130eec169825903c20a224bfcf73109515b64bf856c9cc71b3c1788e6297bf0bcc5ef54078f1e124c36d54059eb23f422b6cbaf0ada06643525403a382480a988d1c121ea030c98853eb85ca43e49f553ff8122024c21a4fa380163e8a2bac5750a5d4a369f591ff25194fae412839d073604c49f553fd818a0402101c34f05c6127424c92491c36080a52fc6cd14bd4fb60f687910db94fae12c806ca7cf00cc01886de875b13f429742bb85760eb204dc277013540a640d862f117240a29f1c8b9109d4f762e7858ca7af03a424c803aa7a7492419753d1868e0d24560537d817616529acc5e9173d036e06d8036a68f02f418844d38b6e134c2d8534182b6186a7dac8e91f694cd603690f5818643d2806c5692019446e42c8855235a1e1488d43b5876a09ec1cd525385d6494a95cd3d1171d482e8e08614a3bb1a0c85351b3968e123c5ab4bd187822f428a1c40b08120032890c2f322411c4628284732366155c38850f5a38216527d4c6150c2604c427c806c97bf04e49f38bde9ef70d949054f6780163d9a2e0c00d001e002c91b85c113953c8617590f49e172fb42db4025801e23540124e758a061e6c8d944cd8b1a165406085f4858b23e449a82c485ab209416a43c386ce29da16ac38d05aa0f0c739838d27da1cbc398804d1cea14a431a8ff105aa186c2668fa90b1616142418013027605f40889019206e18ac31991c10e5218741e18bab17921e0c13c827528024a6c99a92a70ff24a445be44cd871a4fb473a85290e5e44647f882d509993a4e00781370c3522467788f92871b0b5473a83c30b1647049f6838d104221cc4028e9311222f2413c827706213a4e73a8529071a20841e191c10b16183a266d1430c350e36412838c88b30784186438d85aa39d422c8635071a1334009846908d6186c09d80870e210e3673a8459078647041c682591791116641284588c1f3e74172827727a511669f687351fe20b5430d8e750a52406481b8737009a44649a3862b0c6647042c586350b0a18741e186ff17562f249eb93431dba1e0c3cd87d704f209dc0078fa902fa500408893d9194a0c4419b845926b21fe4948937c88b34f645b88b571722195c749438d905218cc8e0838d0fe21b3c82281391e510e36414934304b2183c28193eb208a0e341cf42d5a57221e49f68e750c1614a41e185850b1618cc315845905aa19fc34093d925364d1c0098f7b1e41116643c872f0e52120c8ee929a85ab39d43158633238218d42c293ed257221e4306860b0a520f0c16a880f27ba4b740bb83711e161d0423e84cd26820edc13a8458a7bb4f749a342d59cea18ac31991c1257221e49f686090c1614a41e193d925360b5439a9119279a1a4c0c190df08b14ae695c867f0cd639d4306860b078616148e093e308fa133482293eb05e64f229f1ce7527da4ae43048529203244649eb93e2a7f74ebc5c45341876e0e7a95cd2b91cea4704342868307861834304860b268222449bd800ea68341143f89342a57339d431993fd1cea47049fd847d27da4ffc398804d08d6162c2c293410c16192c30e83c31756) (q (ReplayFast.packedGroup 6 0x53162f994c38e763bc2749c5051d2550f641487b104ba50f436685050ec9530642c885507aa1e0c7314e778e6a39da943c00b001e4a1aa5fcfad169d52f639c8b0aa977307c77554b9867232e2a5bc9a3164152d63fc8b2ca9670924122829d0421355e0d0833b1ac6355c8624e8586d63a12a58cad1160652be6ce8da31ac552b617780eea86f104ca1b5451a8a22d5aa55c1e51c1526b63808e5d135a36caa54c12f02d1529e38589fe9c771fa43f1ce3b0fc5529691b9069880a41a2a51c405286f22a43d388709397002c007800d13950a462118290a3130ce48c452cf913e4b3a964c8512591473600891cc9f3317247cc4447916a111a7f6c0911fd9334644c8cd0a2d3104c8b44bcb8e4e2f2a41dc83b1d11467e1e3919ea8471c144ff4fa990523ea2991c6cd264549d61b49274a7b714149ed52059f2e4812787c81f1e1d43a640c90e8888b0ef42224d0f8f5250dc363881f1d06343c43786892845286e45c8a1b1a8e306aa47c7a9103e22ac437866f0d8e19e4438818f28472aac37e8ab3054a1d948b0852122d94b3e00d948e9ffb224c7fe4c998b763262960c03528454a4e43e92cea39b47340a0515b903a4a4a7ccc89f22b5111e2f184468927124c7cc42c581260b128eac81d23a90a6e1fc829aa577003c9604fed80363fb28b4c7b522d148ce36592ba979717345e5484591aa48ca41dc845107546de03591b6a33f019c8cf5073801e41ca906c82324194d063419340a7db1c1c9f64e9390523a4a307c06b0c1d4bbe0c792eea407209c90150b38e2e42ca8c8c015232145f6006917c940321f45004ce98e5633a2002c81b00093a6e1bc8e9aa827019ca094f0b904a3c2aa1ec7b12879466e33d919aa8230b44a0853db8d9a4f6a9a1c8272685477641091dca6074c0c89b4fef9fde44c29bdc81f26f54d160c79344a5530b9c9545205850e48128dfc8191835360e3658d828bb319d42ec519d8b7646fa783c81f1e0d441e40c919c888b0b8c883443f888a10fa69dc8171a753cce1048f3291230de4448546b8c6616329f7d46b27dd34fe1ff8d3ea24320a48904e0d904e383296fc34f25bd4d2e3fd934aa5b3155496c4099903a02627e5c4691f953e5e1438f9683e723bc4768baf03e6232aa50c091012610daa4fc07b03f2104c915549d8cb2066435141f38f1207cc36e538fa71e2c129ebc5db0b624f5c2d754778bbe2042753c7eb1d4e15ea6fbcb3716e62b6c7c98b0d15ea51dc6fb444b88960922a4dd49b0e261c2c577549b96861c345715499961638e45795497983e3332a4ac8ad1019524e2f88375102952463b387c6a91f379415f8feca9034e0ca40548d89ce13a482485572917235c43b5489958e0f5c56154879bee521666d8d638676358a8c1d2992305520e0bf81b29de30dd4408453795ea3d5456e429183423bc44ad899d13de381c21a85370d520fbc72c83a707520a442b188faa90330ec3b143ad8e262baa09ac135075a206c5f786331006164430a858d02ae2efc16a4f458be63d12a07c81b281d51f68b889fea82b2da45b98ae916024ef4595531f903622cca0a43ad875a4b9a97ad2f5263d44ee1ea913aa6ef002c4c8507597121e145c84ecb96ee1e145be4e33810e4dda70bc52d0f012fd61738ecb0fe60734a1447118b0e0c421d6c711026a0dac39d8bf5104a0eb47f88fe105aa184c23f87810b1646821d6c1350e762094a3a836b21ea0eb4a408459a6fa0ba405d845923810eb64128a5f075a12c2388d47d026a2fd43a0871110421bfc3478e1705aa120423e8781050e0a146ed8f289c2f208434785e728fe4d642c68593009218c405d94231fde297c43b84850f0641d496e8e3327562c845798ad9166a2c2c19f83d71c2d4eae3fc93ab163138ce58e8aef160e2cc49b98e32a84700ec0419422a7034e045be471197ea1d04412871105aa120423e8781050e0a146ed94818d1e3ca2388cbf5026a1d042f393590b2602ec2c691c128fe20943478f290d9a3b6c7f785050e220be417e861b0502203c71f8453118951f6a3e8134a8ff18ac2f1858ca8fb0b8c1aa88250d1e51b476d873b1fc23ca49be80bb2382078497c52e1801a4b82a3dc0f3016151e60528a76a8df09f413f830e9433002c50c4dc5915a371297ec1d501664be25facbf525cf2dd43fc8b8297eb04d465a8bf527f146663fc8b9097eb209409a8cb50e6e1cd49738b21168e4664a3a8b7116ae123c97e887927b22bcc412946d1e562c2c9a48bf515b14bf62478b7115e651b4a378b0aa5cf209409a8cb50e6a1cdc026919928ea4bf49ec87f925224b9ca3690aca8ef336c71c50ad81820db42f590aca5fb04d439a882528ea466439b88c10ff22cfc58c8aeb16d22d3c247946d1e562c0c97e8ad0a8eb174c31654738be23d12a38c1c3007132662478c98a8df33346d6916e8c5b18b42d8546d86aa1a3c17193a90fe63edc36680a4a89f12b40c591db802603b28ccc62b18b2178c8ed944f0b2118b62d78bed233113d631684f50c2551465908b4715e62cd4a288b0a99b318cc66c546b913622745b653efa7de2caaa34c62b0c25466630991990c3531b6898937518d9519e58e8adf1b1e2c3aa32cb7f26272cc45838e3915dd4bee319944a91af021c97d43ad810e004c27f813b0c3504d684083ad104218cc9898c6d2262) (ReplayFast.packedGroup 6 0x21bc33792dd10d9262e3c192cc90db0f5433f8683298e38648389237157e002c81d8fa31d8e06840678017058207bca6484348c5b18b42f1866f026a202a316cbef09fe009496e84d310421a3c4c5886d1f6243c479b804889a72084619867f10de174c269862c93172084439887114521a143d88f0515762afc0058fa3001e262c86a9043002d21b6410868f17de009427f88d71f62179c40581350d0a21b420b82a523ba16342c88d3925d147768e086310c1229fc2bf875f0fe244942708f97050a269a7d8c4ff11ae12c401284ff10421d0440590e310de3fbc3d88fe1082e3ec4a269331030e161c99150e390421a3c27f868510da105c15290e323ba48367f894510ebd477652f937d0101438e8e0860914fe161c3af87f1050a5172012d4db196a1a1401291f723ba013487193cb241a537c70c89cb157e3e8c85681d720e1438e410879910e232d434291dd282e438c20992baa1c732d433791f710421e6443891dd09fe438c152829f0fce349c87a94519fe2445c3b253938bd6281299ac36b281900960128c32a1c720845fb88710d0a105a83bcb2f158e2c9c5928ae103ae2be27d7d451170537c688b82d499170014a3544ff904222b487184ff21ba322c649c00f00162a9c0069548991720843418d0c89ff22b44108c8b09fe438c456882120d2002a27fc4ff115a3cf436786cd1e5113fe45690e309fe2084834800d19171a0c64944ff90421fcc87188ad09fe02bc410906900161a0c64544ffa1c620846f88683010613fc83b8fae9be320843f994a321c605dc45693931e7a41a40078abf1e0a33bc00b8a092a9a2a9c01a898f06e2370ca4a906320e6179c37f903b1396224c2b48df10f0621c41fe8f01282213f47f893349be337c44ff554da1aa05dc838800f19de2824aa681d7139555362f393329dd316fc3868ee8a727438c45688211b8a100c1ad867f10e23b649c954a3a1c605dc456882123ba47dca518e69001a3e8c46a800f0016272c838803b27c22824aa68abf1e62075c4f54f3188060d6c79841d7891e07bc19f80cf03ae45baaa6c7292a99438e45688210d0a438a873c7ad21cd556e2559522aab308041af8eff1cbd555e45a880aaaab2c4458e872515bd554ea90846d2a4555463d68764aa9f0c6c583554d8f3e4712aa5cb3515e62d1c5b88f9915b135ee00a800d09561ed46bd554980764362aa3c36d14cd13561b584d4aa8b1b1ca955543a83e06daaa0c40f22c954fe292857eaa7b1ecc25286f2986f230461b553b966a0f8c58555398aaa1564379553785e24a82a9ac2a1053a1bd2357c6af0d6a202a625cca90a0a312aa99c37314cd54c62a9854f1b0554be12a83a0aa5b548c5558bf90de954ae01c803b0df12ed62528bb4aa5322dc641552789364642a92c3e319bd45fe32b917e89ab204426a82469d630d7c758517f992e45faa91c6f91d721bca55bc7ab156d54862a9854f0de5155e37a85570df14b363d78411081e4b34a638e19001e28640058abf1e0a3e8c00b8769112a26b27b8c36d18092f467b888d517a1524e45f873729253dc61af8f70a5074a0c693875eaa3f544456c551d877e212aa8dc70d1b1d54662b9903e9a4b07bc3c28cde875b34941d68b3ea9b32d3c59f8b751606536457543ad875a2dd2a8bc2d904ea09fc1cd55158ff22c825e8c2eb06be2f44555832eaa2722d431c55118ff22b42709cb5717062d1c56c8af31c262c2aa87c085010e3a4aa72c3fd10e50ffe0438bde859f0b3c1ff94e4aa1b01a40338780aa170aac3b25509945629b455488fa9cd30dc44608e68a9d3038c1b094e91ec50b3616681fd048d541e5c894992a0b36bc7764df79bee2c8aa81cb1716562c0471c8ae8a9332c84a4c8b34a8331cdca7c51ab90520b943f98fbd007604e46db86812356002c05883030fd750641d047e18fd61f8415082d89f7b0bc47de550183aa090aa76c5af0b622fb4a7647db8fb6091aa7fc4e709ca148c2bf5465a8ca2c72a7ecb2d160638e45754bcf961e2b7c58c8bcf15ed51de1b69476a72b0c747aa9394a9f71ceca7cc37528ed53de1f38fdaa9e753cc60854f5962242e456f54f395563242a78caa72455526ea4d8b7f15da1c945a04f7185d610247b854ef9a0224faa76c5410c3553ae1508246a9d32aac19854e7806e00e419854e588b611540af81b499bf337c42b54e381360e6a90acb7d1d96289241dd2151075537e9e588a923ba48dca68c82929a1536e4548e34a25f103403d4cc385ca20a4367825f29be44bc3cd800d026e0e8466190f89b6f04e44148db729b6186aa70d3d910a9537e3ce825d225d537659b81a115b5448604d81e305064482a6dc4fd21f15366247916ea993336c19050b78e1642da790cd8d1452532455f4e19954e003c46a90d51e4238627dac9711f6a12e2a6bcd8d1452532455d54d587be0ae421a54d38ad2534a8bfc65722fd534e7bf87ce8923124436d4ee9891e3ba2916d22d0209534634294cf882221ca3e1c6590d4d0a3e14787c3175e05c435340d181a2234a0cec19d0d45361e0cc86a697a30bac6c346398c722f42a66c033005e00c482b4bd19052211c5e88848a9973c14a1ec41129914dde9bb94c914323636a1e82f302723632a64c1371c1a2f7a9bbc40f259a1044007937697bf02143428e9317bd531e20784111575))) (q (ReplayFast.packedGroup 6 0x1b3c7cb8ddb13b52746885896c817318cc850946b14be4d742fa84fd017202fc0408bbf26e121a6012867f0cde2e64325858f1dba21a430e87f513a13b7631988698cde009433f8b990b1e192c2668475172e21a43fb8b77167e2da47f48b4e90d31fdc5ba441790ca21a43198685104236349818fbd082e0e3c930928d1b221de43af861907222132749c1e104851c3e5ba8b3f169e1c3c4ff4e6f8db212fa6bdc2d303c2092267cc04d021d336e381870f167d31660cc8f7e9897030418849d197062d5c5a3848f13a12ace9f7910e8b1f312c2c7867f2892211601290808b1f312c33f8e73108a3fbc4108fe1156618ac67c8c590b9e062c2c748458f521b1c33f88212a8250845f1884498972084625862b0cde31645de91311ce6061c2558aab21b1312e3d486c71d2620846258e7310de3fbc7f08ab3268212ac86c86f315560aa439687dd030e1054730920b04ae082a559ce731042513441087a910de39cc3638025238218cc78592d71192101c5594c4b8f521b1c01286830d0a336c53f8c4b1af648cc9664d7b8f521b1c4108d7b0a0a12ac86c8aab05463a0c3ee875c9af71b1caa88edd054a3a0a625c6830d0a35ec36387a914fe336c749802510424cc42558e6f00261414625861900d23bba998d3d52a4539be25584671cde51aa991c721167d4ba638b8b78a5cb1b24365807ea5af1ed48b2886f080a232266cc8a519b148ce76784670999428e5808e37165527465c48b7116ae27445a34e6fa5b2119c236935d2141336e341868515652ed63648bb5001d072e364953c81531c6c38e8ae2804b02a4012872f10421b1c3d48eb50de61bd424d81cb137600e227fcb7116162d5c5798b2115b20b046b18cdb1fed1356a448ac481530094054867f0ba640dc25392d71d6902a601284ff1042135436387a925d239bc341868501522acc97282a728a21d72737c7a90d8e20847398e6f1fde12ac86c86f324660aa485140a9a5d2009475a87a90d8e2084341868514fe35ec559859526ba02a4a1552e9804a3a4e75a87a90d8e20847de8d8d05e6186c65484171d254b3634186852ab54a060ff86f6a3770b947ce83bb04ee0e828c4c1a115a141262368ece9e6f0f5ca4291ee9e4312ac3794e6f8f66522a70cc8a91e9136de5c48f2116612f7eaa58b7a94df1e7c5fb4a298d92020a26ac0251042134c36387a91d6a3f246e88ca90a0a3c0452d8f0f286e47044508d392865134e17692a087ff0804915402590420ffc012867f09a63efc9eb44d3804a19fc81b85d307fe2084a3a840d1ba211bc737402587fe20840128459a3fa51b2199c1a115890b1e82494fe804b00941aa83fe804b0b1c41083ff004a1164199946c88b30ffc410946d1042009445483ff09a60b1c26a881114523efc17184591db6539a514cfe10b0a44c226ac741066604d2163c02507fe134c45488210bd60d844088741026a1a0c342886910ca29bc9cc907f03fa0b1c8e044d3862620842068d8d1f7a28a426a43338d061a14434939903fa0ccc19682ef1db1105e3418685001d0ffe01288a1082e134c4108d8d1f7a0ffc782861b9042186a269c41710423ef417287f31db6134c3fc93768c371a0c3d785032842186c366942c8c5b06dc0ae91ba89ab2f7c70c44d38d0636dc0414417a1c63cdc09a802511522284455887909fe208420b85d317fe40dca3a8811018a121419b84d316422e0c5c48b3516e22c2c56c8b7b07ae0684380831d127e24f45f2895b0dbe47bc21a81e515e60ac426a44d3a96a385426993ab2761105e79b80251152228445584ff104218b45908b8317122cd45b88b0b15b22d5c1eb81a1067616fc6b180cf128224f4678895b16f604148c4803d082e2bca316c62d1c2a179c79b8135004a22a445584ff10420124a46851b0c2618c42bf88d7145118b627f94b5004a22ac454804b1e6e21e427f88210c5a105e20b8821026a0dac940808524561a3c1085281904221dc09a8a291e0753c475c94ea882f04d41b58417010a061c915920b17ea084220bc8d7082e2aac7814f37a1c63cda163c253058e0aba8eec0b90b25438e2f5910901820db494085eb06da2e7c16a8810a0ff4d742c84f37804a19fc32588a1115613fc79b5011891e242a79bcf371f6352d459a4f379e6e2c845b88b0b15b22d5c2df94ae9e6f268c9f995110e723e544ad893d1ac6479a316cf21275618b2790cad5160e2db45a98b1d131752147ca462d95a62bb45a88b1b160a521446644d395aa2c1c5b68b1d28ca336c7ca40258c5a00945f784d31e1e0d7c40681350d061a1495d40258c5a4e4c742802509fe2084a6886391b1a3ef44c5907f10e621c451494d71e424b7481d864b0cfe1e0c00590711396003c0d085c9246e005c385856920222674353498b90423ef46c6863929a218b49c98e85004a13fc4c593352805262e325867f0d0619bc9a294c71c322afc0059071246e272c81d92dd002e16fc0d0848f0ad23c4c436cdfd0d4d134e2698bef0c5a009427f88210d1e3a141b58d85101e418c37f813525ba1a0c34284b121c621c43c187b11e0a2afc005800f246e272c81d90731a9e005a316c82128da20843168fbd1b1a18e4a68802509fe0b9476d920110da41fc4388a2929ae3c8496e87831c323c140058fa326ee41cc4d6801690db3634a6888211316) (q (ReplayFast.packedGroup 6 0x51ac7218843106e20fc3a187f117ea2ffc2d98ee717da1d6a5fad42d21da390c39885d30e7650f440288430e861fc40f09357106e012c5fa8ebb116e2284a0b8d45010a0844a138240a85b1cc4a1e88050e7640c4a1682e32892390c4218742a893174ca1e88a1116e1cec4028731206203a407594490b5e0b8c45a8e2b0186512c7b9944d8e8601b2a25c2e30a5611fc16a809929ce1a4403d80891c81512680c8467186200ec322852b011201ec04c841ca063174c818543d8ba650d61b5880ea06340c45ff542d8ba65084a15c087031a30c481b5421a32a03b42c880130c8a120aa0bc737116630ca9f7c0cf0b7e40228eec5eb23b94f5e424884b27ab1dec7214dc78ed6371a9e1c84b0ef6351a849cc7121254eae4b68c292339411e2f1955699cf52bc58649218bd6411c69541a39182339a0cec623033905be2b4814f0d4e05bc03b81a3124223bc3b682b30fa1135e26b804ca733207442488470782351a9a2cf9723e94d06398880ca6630b8c1b0905b1e8e03042f58813102208ac11c832d08924cc408b5151a7f60b8c1b0864d268a17ac6318879114222dc5c58b3122a227bc638934126ef416c06088431ee64dc62408596a2a321647e8885507aa2c743c18e6323fe0efc8a853458bd64d129a9c6c70e6255629a2d4c516860d844088c6321561bfc43c88a116fe4a745c59345131232645f283d529561b7a9a2c2e306c253145a1919d0b762dfc80480c524114d061aa82e30d2e01345a185bb20120314648811526635164aa15325988a542a991c18d034d03d62f480f486df1fc423940f581ea0dbc02386938182044a346c7f916b9069e34680250d2503d688080f505c617a40608593262a14a4a0e40f58bd2017406081a70b26507407a852926450b2e0ff82cb048d4c8e1749314a63f022404282cb048e2aac229531ba40e49cc03652fb83ba07e412252e9802603d272fc7ef0fda397c1008efe856b0ad41ec8ff6800b43d40618069000a3dcc403830aa37b0d9c78a4bf381860db42f591bd022d196619c81ef17e636ca32ac3c9116e2122320c8b51092211c25ec6411ee512de5868b3715b60cec0d080cf0d2e2af45408a3f263e2e2c99692e925f62c8c6b18d57295e24ec4a0893d0166195432c89a919e223dc708895b020a1694a6a91ef086212e45d78af5074a0544474836b104201141888519097a12dc0ea86d516f94bee98f8b8b10362b6c0d083bf0c6645d442692fb26160dac4038af51fc647bc059895b121e0402985c2e5061643ec061828500d94bee40d83bf0c661de442652e990360f547c98963077e04c431991caa5c31a5c2cc8b671e4a18847024e3d8166274c080901f2011274e71e80bb175a54dc36489d28fa733b43e9884ca5af009458a52cd90ca219c0c8417182e205bc18e528da83a2b42263c03d098d48f619d8ad6a4671fdc5bb521f801e4b828e4c40d10e5443e570834b158d442e3da886e93430eac46689a1106542663988d8489ff2c849a984fe9b03081c6c088050659422e23684aaa10b48f484c5025965e2d0485c8aec9a47079469184349fdf03848424fe9aa062daa78ccb0117360c72777c78919b13b760e4820a9b1b070c1084cdb8d9629da5e3c14d178d33660fb86dc8ea71d4c5814c6d83422b2238ecc59170e1c745bb4c599d9a40945784bbd8e2a2e1c5bb871b16851c5638a92e916892e6e58b8b0107ae2caa38ac715264529fe32c908a91930cf45cd4821a7fe3dfc47783a7085d1a161d388ee8d0712ac37e467f8d8e1cc4873466f99b62d0438d8b748c233c64596460986aa0b8c90f413b8ad2122c6b68c590d4d02368518b16804b0094a1a808c825f08048e440b989921f92046c08d0cde3fa2046c0b9004a04ec240808d14fe4204008863318da2ef2046c0b90276120401288210cfe1a0c3428a7f00220ba405d800b0f622ef44648609011a3bdc0588611025e01b47918287050a376a304d1c10c12105c7914bbd817602e4410863323be4dbc7b9808d037252a45df4a7f817204ec240847d004a4204410863326de1a3c80d4845a9fa2dd238ec71d15dd18e65bb8b6915a22bac96a8a571659105e7cb91b4827704ec3198844851728643fb8f668277105c4108bbd2262184c30a84fd21ea4df4036813b0c720a2ca254639804a208409b8a7f263504ee0428d8d0275105e42288210c66428420b935d09fa43d45df936e882f105c31c4251881e0942620c1971fb52326209922710e24bcc46449dba6de3dcc8da461b893611ca271c73f0092138a2c7c6c90d96020205cc0250b1e02e466c90808b1f0094992858f004a186c04380b9104244c46208edc8c3700947778b790c3602e441089db2615186e77780251b1a186ca1e8f669fd333644224f0b96222c64a118b129ddf02e441087f51e161a3c77792b09e1702e441094031b1a186c53f94ca9ddf18cc63689da9dbb3f84266461b8f5e140c5fe861a988320848988615095a06146204e25969a508c5b44a7f8c661dec9e149db8c664bec8988fe08173009405c8925a3be4202434c475099902e63378025017221e44478633237e2aca05cc025286a009433f866f1732163c34184b10c9620844348b451c4a2dbc5c08b55170e36343d8848f0e1615a44e884bf08ea297c05c88c9171a3c3c49284cd2382182453f8f2303c2) (ReplayFast.packedGroup 6 0x2e4e5958ae914122b3a514cacd16522b9c504c3451c9127e67868b9093a72d345ab8621169526e605a8355124229ec3948c190ba6456417180ef29e60cc43d08207007212947674921816a241e39482e30d8e556215dc18b1c1502d639480b5189a174c15d446199d6129c93e42bb816a1ca462685eb016a0dac6ac82bb29790c8e3fc8b0a85771ca460e8c3d016a536c1b58d591c6a21e49fa832308c20dac30e8e15266a012c82089211372241c59a8621165244dc15d49b98c3a2b643108acd1f5244dc4dc49218c3a2d5c3108b4b1f5244dc50449078c3a1f6c31087e106f30de44e98b67278a16523edcb91254e0bea230cc3d016a0dac6ac93f50e5231342dc8e3506d63564a6d8c1d1c2a012c23087db17222d6456d883d93162c8a3edd51f0fb61f9658987e1a862362a3edd4bf0a73362c6d78d6288c321e45638b37164e2c3c32b80cf199a27bc49e8c710fb641e2191c729183a30f405a94db06d638d443c8c4d0b72192c77b8461158e2cdc59380cf1c2a012c82085391f263bb44f7893d18e20c8c3edcf1303ca12143ed86f688c33bdc3948c1d187a02d4a6d836b1ab24fd42308b9116b22b6c19d8e150096410429c8f93290e2c8a230c64b1c6a21e464e8c3d29b63b8c34587291c6a21e41b58d59183a1184a8f45398d160b9441487f30d9214e476f446193ea238c4f7893d07c6187419d81a11c6210c498883a505ca20a49548e990fe6069c9818a2885f750c464e40b58c3a30f43948c1d107a02d40128e19115237a43cf91f7066e0db461985b9042e0bec5958b01159e2cf45a68461131a250c6b18b1710464f2c74f8bf7247e10442a581a688c3393c6ce84850c961d8453742fb804a188434642f5852a23b210bcad915e62dc459a8b0b16ca2d1c5ab81a127de00fc0679020816b187441e8c3d0e5230749ec80b520020cdc1b6846105ea2b645798b3516162e440d08217148e433c71590ed016602ec0618e4521a21b2c6a092a1168e3fc46698f050b9200fc3f0810716ca2434623914e842f2e440d083e3254e2d5c65685bf019e344c4ab890d13de10d4082893d042e0c8217ac61d016a1184800836d0e52307461e883d27b2188417d82f51e4a2d9c57f8b4b159a2ca4a21943110b10bd630e80b508c2189c312862105f60bd42c6847d24f90bd6230900106da0cdc3948c1d187a20f49ec87e50b1a0bd493e86c918350bd63948c1d002a350417a858c8fcb2d9c57f8b4b159a2ca42df80a285f7187405a900106da1ca460e82fa8fc320a43408ea088c31ca4a4442fb948e38ac87680bb1c8a43446a082f59e2e120c035852305b2377205ac729183a30f430e883d27b216e42f585d30bce0bd417d87e127ea179c2f585b9016a2cdc5868af51a562b6c5a489211d8e068401f8105121a2f0c6b18b231c7a400a05ac6211bb6174c2f580b5158e2be45708b2716520cfc067865705763bb458789ef127a3d5215dc2e510521fcc95086c913f102d63108ddb0ba617ac76380b515fa2b745618aff24da195c9498af710522eb205ac6250c4e179c2e985eb0b72028c8f34003807e0684487893d12de04148e784c51efa125c06384610005028e1f18d8b0cae27bc4f989f5121e24f46388e1111c6007479f8e311582292456491cf0576121c478890711a602d40698f9b01451f869ec8ad915e62dc459a8b0b17224a9c5ab8b472326068419d803f019e32b473642fb8ba6179c3948c3d05f600543648b9303c6129403582850af61e5c3f242fb8d8e3d4452581c304fa0a147238b9285eb179c2e9872905ea201c3f0830705f60a0c53b8cdb149600547a847e18d8e1ca460e8c3d0c3a20f42dc85eb0ba60bd44038a7b0fc202cc60582fd0bce1fcc80f862121763a9c93e8f24a03f2cac5808b73159e2d347638825019e2d6c833901f1c9142ee394861d05ea201c53d87e105fa1fcc60e8c3d107a16e42f585d30166302c3108ea70c9644c47924ea78ba617ac3fd88251ad32d9c57f8acd1652510c19d94d098172b6459a8b0b17220cec60547e1861a49ec17385951726119ca9542f58bce30f43948c1d101a0c0c17a8d690fc23c5c88b80151837119c5c947e18fc201aca378ea68fc31f842918ea7223254d416c483d8e5230746ac90bb1166179c60d94d7079e0c0c41e8f730fc2148c2ca54d79166306c3f7884f0efe31fc3be80c30b2a434c00a8482a9a316e470f8b6716962b345948ae71d7e00fc4458cad034239b2244c489229d49f63948ceb0d8e209493e54cb9032286a61ec729117e30f29b3c3a10736061c0454f939f2622449b354c9961e21fc59054c79d7e2d2aa21caff07c62ca2605d3d91616464c9538c0b288552a65658b4d1b722c9aa51c891063534dea9a8d36a91b2e4459b8b73161a2d649708adaa9170eac41953218b124c82a44c80b117e42ec9fa47e58dea1f94a9a820aa90b1cdc62654758cea1aea618d0311862021c8ca4967972241d442a496592ca259c47c80590a8609c2510c1fd1441057e0af817d036d517687c848120a95166580865115fd2fd62e98bf51899512e4ab8c4712b624f47768f75272950862d985af031a5082a24d42b232950f658e8b19141a2c6aa16ce5926ce215a5fad27517e9509e30e90eca82f0bc4a974ee788de1fca5fac731287a201439d88b51142505c2e9942d21da)))) (q (q (ReplayFast.packedGroup 6 0x45490f800b001a003c2dc85c11c8a48dc01d80350b8616fc4e58e6d20750456005800d001e16e47229237022a272c34a85c30d2741c42dc800f001a002c01a88d50d251a5608a89cb0b72003c006800b1c8a48dc2e1907106da170208ac7b90b8216e4006800f001600ec01a81150d2a2014a7f955725751a56007800d00163ca42dc800d001e002c01d80350d2a3bdc7358f7322453bde2e0800f001a002c08a88d50076305491b903b0b7e0db483846958b7217046458f41157e3a147d1800f001a002c4c8880b11aa00ec60a9237249e1a543c28ef7207616fc8388f2b1e8a4d8c55d4ef78c7a4cec2c641158b82045455d91e525750456007800d0016170446a8aa7022a27ae60889ea822b003c006800b0b8226445358abf0b72204439d8fa306720b040f7811520e23bdc9de924e9def1704006800f001600ec46a9063182a40ec2df9236822b108c2e085b9001e0034005803511aa0454089819302ba06dc831924f197222241f18ee9927a256c21a4e6d8e6a412a0d6c0bf035a04424b0d1230c7a0a1c4b04e6b8ae63b4a2e0c00d0016003c2dc8e451ece0034005800f246e170473585c520e2507431e928a97bf2aec81d83cb13c50ea6242916e85230dac05140b596e239b45858ee907522f7c3949001052202d42c84bdf8dae2bcc2cc8b3515b20cec5c883e316e229f451d8b89118a47bc6198f8712b61bfc5a38bdf0b9215a432d80029dd30dac76fd48525a13a9e247917114193a662aa849d29d90ea65b88e6d1706174c9ec8b7b1d320b944138fbd1db60ea44f180bb1d43164c74fc5291c553a665798707161607bca8394990c9624fc81b8be515250ea62e990f9104e3ef41d489e285232dc473685d310220dac1488a470b2614a4938848285231ca41b580b581760cdc14880b5004a47dc6f485b90ba6178c1b3821685231b2436589e2816b2c2c5c88af3066e2b640598ab914fa28ec05a8c3d183a0be45b893d9166a39b40d090d10fe62d1c2e4803f020e24344878c470522453c590882916c936366c682489cdb1a5c336cb5727b219b2727c18d1807300c0774e4997d21b7a1cfc39f0fde0e62723cc7f0186318269bc957188e216495642d99c760b6491f47e39a6e54d43d187e29c7b16b40c69522946b0f54a5541178ba60db45f980c11452044c08b88b71469378e1b682e31bc63d8c0c095429c131fe45b24ddd8e620b8c91a91eb2ab11b0e35d86c302c206ca6d2cf9702ce1b34294846921be01b26b4caa1004a2af26acc6570c9a2c340128afe9a83208ca724cad9192171c4004ca99ebe27ca60dc8870f0a40e2605d3ab1dd12e4e160870b0ad200fc0d086a9133a267c494896f1a02368426286d9216d2a2e3c2870b14f7447c4ff4a298bd62fcc87190552212248629486488af7178c80a42d98af601ac16c4907903e36921d4c2e5002202ec1d485930b22434c294883d80ce1922342c85910aa3bb41ea878305ca1b1c4138e631db626ec6544461a7de2b421d4d1211bb50de61d4868482b31ca42304147972219445b240a39ab230f49fa814722b229ac0258729014635ec80085d31ab2386461e8c1d02b23c9495385f72382479c3258657166e2c3456d8379107905660a390010ba64564394880d10f216e46ac8e19007230f460e81590cda241c9fb466d8cda2b62483c729183a30f401c8e191ab240042dc880d10f245642e9814702b2241c351892113ef27bc63889b98ff2168c56880cf160524867768d131242510c414890292433ec48a78920920f1ca460e8999188e1fe49e7415996b22c9c57e94a91a0a32720a3c9070147356461e93f50ff61ca460e8c3d0072400470c8d59101a21e48ac8a6b0ba629ec0ac80a305c63c942dc89b9169e2c9c5728f9f167252a41a2803f03421c7c0a349b98e5230746ac8fb10ff61ca460e8c3d0072400470c8d59101a21e48ac8a6b0ba629ec0ac80a31e4a16e44dc89f70d460684a8f49f785c626744cc890f18e2311c42c83d51c16324410380c514ee419c0598a2893730b8c57a8d3515b62d241a281a1007e1a8c0a3c99d121e2a2c97e8106814716e4a4693f51e4a16e46b480a3164e2bf4a548d05229d028e7928fb11d8e085c4dc8c710b3e12144fb89ed13e6247c70886010c061a8c34f850b028e06840518ac293ef53846c5878324da1bca4dcc99d13de1a8c6c5892183422b0a3edcb2b16022b3c6b18b1682b340048ac8729187a24843cb81588cdb2cd43ed8b0a8b1f3e4c5b98b37161a2e445ac8adb16463b1ca43415994f6174c535866d0b1e1bd4379952b28e24b6425582e725420c24043830d105205642c386168cdb174c00a86c91d9e1bd423384a521ea19b40d389b90fde0b9496949b994f651143f9858710524f9430b466d94f6174c042820b05c619b42c39444924329ec80085d314d61ca43cb90490b1e5484790458f8d964b942c78083238900e605a835505c6248453d89b925ca27dc01c4a099c122c62336c66d258a324201cc0b506aa248453d89b925ca1ca460c85d314d645646ac8e1905c630f460e8f2513a627e45048eff0816081c01c8a77018633ac3cb8d2708da1d7c04d8c4504f20c22504c27310f230642dc82e306aa382c64882070072031453b80b3141224346238c2910aa169c3c184851d9d28265148b930c422b645798a091669) (q (ReplayFast.packedGroup 6 0x186261ac2010e5a30d23d1c7370bd644140258d8d048d1e863d187a1002d39d632f8b6492031cfca9f84e882b7240428188250cfa184c0ad87ab0d8e32f452d8e75177e385a61ac6c718693ce658d8b2f160a358c5694f2995a21c645604f2196d21c645744f0d96ba1c645734f0596f61c645794ef7903e45e443b4ee7a1da38ac3f98ff11cdb0b949ae4e6b86a63d8a62fc88f102e221250ad47518be19d431f80eb142939162c68591090238a6061806c9bb703046ccc5e52009365e8198c1f20cd325e32f8c97206530063f7910920aa14a46004d7d966e0094594412f8826105409780169aef31143b24cef8d121a1c00b4ce5a38250ca64ac85505322162649c5bd0d45309664a801697bf197c3424abf9156202a55dcb0716061c045824aa78bae555a551c415002d286640c86439096190c74a4693969e2cb4a588b1889cb235c438855910e50b1e40c82c689670d9c62942c795461b5c16380c3143201ac05d905b0afe12cc34984e50e8601247738eaa89cb1b5c16380bb01862864035857f09661a4c77384e48967416c00a92a903be12cc024830909c2139c2c5880510952a8e36b82c70186286405d80891db61a4c95481df06120d9c16f877b1b320a2250cce4300da21344f5c52b0b19139623e90f109ca201474a42c7a0b60014185830f1fc616442c990f11c86191c23e91b703be201434982c7010e04fca3d49e38112107a42ec5b10bb6449a2e0c3550615001642e88a1000a170445b83bf103a278c2e0801105ca0efc40e8963014e183c86949e38026004417280bb1bb60c2c869835500d60a1413b91bb26ce04cc20f80891397141c3af4995a3de2b424a6c5bf1c0917064a680990b8202644c8ceb7177d170642e83bf100e17024c7cad316fe2dac6bf8b4092f316342c8852b0f79253617283bf103a18cc67288d584b2390a42ec3bf103a212c46a863310b923561df881d10960b940088e9500ce0594869485d877e2074424884b05ca339413d8e428c5b0efc316469585ca04f43f5841f1bdd1a4e041808100fe002a314c2e5077e20743144655977e0262316c36d0df518a68ec8d028b831de498540058c66026417285c1000a2efa2e0c6330132135e7f184bb81862efa249c5d309421cbc6da84799e3a53fa16ec8190ca90a3e0d085c90d5108cea3b85df1bc62394071823309ae16d2145c6cf04b61d720d7c28105b905be0d79398824b197c09284bb0b3d045640c877928c5006613a8242802f002c145400f8f061d7a006c89911bd002e007800d0016170400b801902de045492741af93ba4f0a0b7c019001a002c00785c1002e05bc55d889f112a40ec4f1881722fa19020b7c019001a002c00785c1002e06bc782889323e640ea08ac887111221ec5ef4019801a002c007801920764a1c4f188192036190203ac1ef19bd00ee67888f7020a168c0c9864b234d00d6833865f1eb500ae32f8938803300ac4e585e7001e0034005802b1396006434b85c1250e278c4508817006a43a42c5838f236e390a01ac03b006a4b0427087791c51006601589cb001a002c00785c1002e493c03a8abf0f0a002c006800f0b8200ac4e58075157e005c00c8701143101d63979544803339ac91b924f0cae21544f78dab1cd648dc2488657001a002c0078115129a006446a8aa710aa124c4f78c710b461b745f489ea805739ac91b800d0016003c2e0801700562afc3858075249e1e14a3e4075801a002c00785c1002e00ac55f870b0ad239ac34b81a7246e04540128aa30c9a46744c48c711a02267434f861d1afa207c4f188a11bf2211c3c1949080570034005800f0056263c398954480570034005800f00762a9c01590d9249d00ae03a803f001a002c00785c1002e264438b85691cd648dc08a894d003200ac32b8c2502de0a3c7be84791aee27c44f98d011c2209c43e7814f0d4e0adc7e6428f8cae1c5c2b4896d12e225bc623899f138221740a782711e761f3c3e388ef051d05be889896d1b2d01d6006800f0016170400b89910e2e15a47359237022a253400c8c93249e195c612816f00ea444c2458999137e25b4859814f1f4242e41388f2c82df39ac91b8657001a003c00585c1002e309442a800d0016003c2e0801713221c5c2b48e6b246e04544a68019005627bc4f889f318e2340470890b904e23cec3e3814f0d3e05bc83988d920ce265431445c1801e00340058cef001a003c005803b006a39144e585c120761cd434a8abb0d26435491b81a70bce47dc272924f083e120473689790c5a3bdc007800d001600d446a858b1e721f848384ef7904a18542c893eb257939b6007800d001639144e580350076170481d8695157647dc92792371cda1a4c86a914f13de31c49f790ad20e139b6006800f001600ec01a8e451396170481d87350d2a2aec34990d5022a179c8fb8cef09ce493c91b855d07c6222c32b94c5229a41c2722c69321aa002c006800f19de48dc72290711cda3e8c0eb8abf0e5200ec6754e6d8e6e39b4927869515761a4c86a87e120763bc645f85e306d62052722c5eb1c8a1cdc7784e458016003400785eb1c8a1a4c01a90ac9cdb003c006800b11524a1c4f1881723f139ae007800d001633ba34ac00f001a002c0d792888347179c0d1469391aa2a9c60845c18bda39b208ac5c1022a41c41b68693022b) (ReplayFast.packedGroup 6 0x488a76cc32f065a3b64008820ca45f16bc2d99421031a46542c95223903247e290fc61d1df1339e5918adb19ce2cda8f9c3eb17b947c659483dd162902c6058807ea3b321c40c78d328f4f005c0d387a717ed03960c78870806f039401b502b86d60c2a71ed02b16b92ede2ed872f09422edc2ac8e3c80f3208c4568078a3970b941df881d217e0e8405381570c5141868d3806902c24182167c085059d32ae171832f195605fc79f51c58806205c68f919b10e219e41508016a357197c7e851939c82107489ac6bd010e15f210dc1a1219e31a410d9134a2fb18f49f1516b87b20f6c1d3922ea1a320648e550cf87ba31a47fbcf591fed2386470883a9da3068419d8ed09d2b384441d4c4185ce43424e1c64d1c09246e1b49346923341f44e190b891b30cfc03a48d38d46310434f42dd9e6a1a4a126c8b707923be416e8e950ef6433a093c38106fe3e6c09389191236234c12688d8943322d450c5159916a20643204ca999523f42320c6411a8e0a1c50c4e279e0e3c3c71380169b47033c19f8d9d1b463d526d6cdad1b653e9e3d59248817b02f47d3447988f216ba85dc725217531b66368b249c0b227c702514d831e069a89bc889065144d64f7890f020d44861b391f0a23f033c76b93ee995b0b9c174807e8e4f22743938caca0e719e483950b98e4a42e286fc559034d435641d81a10bf21a9a47ec657018a23f2868c7ef05ca0ba48bd846900fd433e0b283671d0a3b2285dd0b91be60ca2854c73129f13b46768883aa0e719ec00b49ff93fe36b466742f385e601fa688c4ab244634427b1c0150d963d42791c811101e1cd44624969912e16fc970479b8f361e7400b423385c60d847b188e512d208ca759c8b528e53ab645a884693c7021c4f14e9985ca0e825f3cbe71b651a563ae85530ec519ae3d58eac883f209c172866b17aa107a335c15b104e0b9412e87eb0736102415685410cd60c3c18585d30d2921763ae87650a42141a34ac089104e0b947de87f30b66078c6bb86cd235601ac2838f228cd70b9441387eb04ba0e6c2048541081e021405381570d2a174c76d8bff0cd63ef49e4441f904e0b9420f83090616026c1cd83a1030e3a6400b441f82b6209c172835520e6026c12f830f0fe61b3403f80a5014e0e7420f8017031e21740d2441f810e3acc20f5073904e0e6c1d0901b030e150400b8eb38d0e3c1c40385b09d33029c0ab813d0ba619f4a36919682b7209c1728eb307660d9c04d830b07360e3c1d083f707f2005c05381570a8204f42e985b302b63a62684c86f10e234240c780169d7f167c2d2864d1d7d41c687c83030b2241b62948592a097209c20490a8a09302fc0b38590a0830b0438c821ca077021c044841c9ebb3d748ce44bda1d212f450c5039818a3042810cb470ff22cfa80fce0916b9406e1d0839b030e107a801c785199d3f364f7914e97af2f5c6b34fa98f5e005a41dc89f10753e8e5b98b37265a2e2c41dc569051d0ede1db88b71075354e1dc8d529ecf18ac89a4f5fa26244dc03f496792ce2e0a7adcb85166e2c3457a8e3916453d1617183551f6e02140c5820d1c153cfea0f81b49e132c047758b168f5b2cbc7398b3683b748ac0428f028033076c00c937889bf05fc0b442af8936096e23e84de840b005c102825b0f5a0aba75cc6cb040a3c2437a4ba38d92129c2d786731c790e662418ba300fd0956035825521f20e6271ec5b31c7a16ba73cd34b16aa2b5c2e18b449c47005c6c6c6770b6205fc35e463f818618fc2c84d479a8e43a2105c01704164eb26bbc28503c5335ea9c95228e971b1c3d48d7721b1099e36380890f56099a225d25d0952005c1d983fb026637ba210cb7d16d219445ae401f803e28aa1c7c3fb0735089e1fd801683ff497437e8aab034b063c71140818d8e005caa9906c8043008402d87790101020e45b8c728103008402d852b0a5a4df404081fb03ba1b2c0e9874b22d64202040c0810042016c295852100fe1b2430d81ff01820c1c025908106c61cc42258c72810300841b1830b061202ec0ee807f01061cc4840407f80fe0202041c36300420c240ee830b0176416402d852b0a5a148436484730b1a121492e85b91d6a420463987f30bc6556443c8827104a3c949fc94bf01062b3c5808b1729763c4a041c59f18e227bc42c93490ff226e458194971631016e1b18f15240e5132010c05b004102060418081002d016e398805b01862efc8404155971e2b5c5b18b09163e2d5432f8e791dd5008602d82ff05ce030c5df80c101761b1c1b1952b02aa008403682d10492012c24d861b0e921bca0aac52b08fa01b40258cd680431b1c873806b0a420084239861b0de2012c122405b8d8e0554873805b235e06920ffc36306164c547cb8d8c834b0d8c8d093150f021e5c010405b82aa0d8c8d086c710322efc02d87791c863474188945726160ba41c78c3b0b2a11f423394510df21eac1138eb9034a05a40c3845282ab0d8c8d081ff02aa3d6c8ef8bbf00b61de472192df062205a4985823708a6061c21041ff8e5a0d8c8d087ad03fe3d148d086c70ef2390c37e90190b2905563968f3f06c6005c3d58f5b10322efc02d843f1a3a0554a2b8def05d20e3c2808f009eb71cb41b191a11e8b385c6c687809e7f0d8c8d081a5177e4c6c70b8d8d8a561652095c8250256))) (q (q (ReplayFast.packedGroup 6 0x215a7b6c64b0cae3db458951298cba44a2a55c8a5184a3c3c8398872a2e7108ca6491731112528e4598b1ca9373a0c40f88d726221092a4bc719058235340a68bc711f2371c6f254918d921b2c05249e58dce449a4efc7ed13ca277c49e8c4717720ebc83c548d80fe02c2a44c819210115f61ae8e5e8a9315f42a486730b5d521e242864b0b5d418e831947d8ba6069aa3dc8a1102e21c2374c6e9040e26eaa3ccb710ad22e220f9d3e703e527462dd89d0a8eb227ca69421b9116086aa25c31328952f1e44f8bc6842f4eac10b5171a2e22e428bfc88b22fd51ce44f94f492a7526c4a953898b324e221dbc5bf076d4a2e444928aa19f222c8674081802a0202654c88b19513b4644f8ed09233227c48c4b93913e2e4a6a7c70b1a9d4d7e05d935e92d31f844b453318626528a6c0c2ed1b0142e66569478a0971ea4998472784261c9a634c88b18d100362e3800c9ddf227c85c4d578b7e355a5d0c2e71741095617882549cd71c047774ba785d6412a483c2e31cd50bbe3d4890682832e9c05dc2ed028101fe05d807e825b04b403f4133826601fa074c0e900fd02de05b807e827304e403f40af815e01fa053c0a700fd0506177807e813f027c03f40138026050209ec0130279050e009814281e3004c078401180220502a38c0110279518e008814281db004407640ef802203ba4a9caed15a62d045bf8953165d01961a2806497270d145c9545d84f21d7aa2bc363078d51465b28b710c9a2d5a4b3c14712cd5136326856921121a9c31093c8a88b2d845b38b5f16762a2c5a5543397122e445c18b65168e2b645ab939f8b8600aa97fc855273e4bfaa18cb8316ca41d45a389ff16ad508606e8ad49a4b2b9c6928b5ea83f54ec5c853f7960a2bb459786e116353c7e78f85aea7cb33bca67800aa7c7207c456906910de21cc3d7840700154f265b88b3503422b629e2c8ad185502b605680f0a787384c59a49c38b7e270a9c7cb0b15e62d5c56c81d7168d4e269c793890b46345c0678ac8984b207c787841518494eb69d5893d18e24e2c68b8f38a7573b1c5638ae1067e2be2821d04315f94e6658b8b0116562b3ca578b4ca0872d5c5a88b1315ca410c5934e0596862cf459c8ac9164a381457d538d903e22ac9be8411081e30929bec8ab103e21cc43893798f6241ca4ddc9bb1db601fa9b1cb7f16362d7c5768ad3165e2dac16090cea69719445af51a797222c845858b5715e6368c56c515188ba454422b50e7970652646d791a6854f0a9caa84fc9904a3f247df807e84cf20942818266956f439c55b5237a46e2c4270dce1b00f601fa8b8c78516e22d5c5a39171294d0bce17882f2956f2adc00b534781864342314c1651c8618cc05d82770c514cee296845708aa0584140806c8467166434b864d04664a8a998c6c714b61d2a912c3c9004221228eec7a9241d46b63f88331039a3eda8a8c29f05b53e4640b80c100be0d948fa91a11c8518d623f8472873302fc31a8590846700945b040dd8bd603042c9823301ba3dac1cc80c106da17ac7c887ef05ce4424626807f0a5245446d28310a2a3078411c911b97e601b27c8c0c106da17ac40990591742078403f847f209201b21ccc5eb0022004c8ee91090a520e627b5c04d215a2ea65d48dcc9423030450840dd81ba08cc2f5836110223d1c3a093fb116a4cc272acff11a723c5c3ad4233846609349fd4233a75e08ca316c2e528ba4162119cb3101ba2e2472a8b5329f62bbc6e694770c5a21e445088b504662e2c5b68b0706723dac3258651026a2d827b5cb8b16fe2c1c8d6911b1b5e2f6a72acb8913bb166459885f30c5a277458e8879114222d45c592a31fa227bc49e937701ba2dfc17194c5262527762f98c62878320749eb83c113ba390c42340dd81ba326c45a93fa81bb2db4aa380dd16a6342c871804d16c245448564bf98bd618cc7f180bf21a1082e40b86c70f523a0ca478425249e4764207820b034e15445fe45df88063a0a06ec5df0e5e3e445db80dd2449177e2ef8c6321e601345d4c36d0bbe442408b86b78d6e37820b7c81d02dd07fe1b085df1ed62ea42548bf9031e07fc3f894e897f3386c72a41ff8bbe2ea42548f6b031e53a45fc82ed05de07fa1e3c3c708a549763768e0a9cab49742d68e54a623063ca965303903e51b2713c81f1c4d4bf65fa92d080c7030403152e58bce3c8a970c73706e228b446082d70bce1e8c0448e3aa5b3067c35352d38ba65212968c5d31866442e4088371118936a63f88da92215110e6a18443247535665808d5915f9342e2f5837521552ede5db8d0a8fd31bd411687e8a58b060c22b52c18fe20ba617382e8a57b117422a818121b541962d8906502213d3e59b8b7315ea3d3c5a452bb86be42aa885c6c90d9601fa2c0c5810c252e861b58ba09d9f129c7674e8986ea4d0254fc8731a1a442c2088016876f1a9c6fe8d9c8553228454f8e8907fa14b41db420f8552083a945c7852a494a261f18074a50f22dc77c51a7a71a2e0a0d9c1b320c306048d341b3a34e41840d950a78d0e429a93ecb89166a2b645b8883b168d49ee3d787b1002d0ba617182e924ba00a2938c827267d49b6255846d002a3c0476d524f8d8e3a0c3d48425031e069c2728d950aaa360a223c8b30bc6111c4075237958a172458b5223891e237468b48b39166) (ReplayFast.packedGroup 6 0x30446c6841d054a490c3af468384ce1a0c3f2c8b5296d1a66347807e8d072bdc06882670bc6303c30e90c11016203c58886ff0e620cdc56f8f6b1a622b1418c8b13263a170c2c68475007e18fc2c8903f0166157448881028633178c69890ed0c7e40fc291854884cf099c58e803901a1099e58b861d01a21a0c59186990632189430f8b21162a206c36387e50ef6290457b8fbf24d2099c898850520fe248ca3e4a41962e1a0c59186990632187c58a862516422fbc3f2884117f22b1406886c71c422c3c40d87b90c3a046c3f08adf1626361c77347e5962e1a0c591869906321894590861f162a206c284861d26dd046e5918b1701a21cc468592fd02351a6630e80d1028a189c3118b21162a206c3638bbf0fe62904656468381a22c5c0128b150c422c84450861d102e211c425920523be493a219c5e71e810c662198b0f06322c8445b921e863310cc5878b170c3a188458a8683063217ac2c893b90b191a0e068847b86ce29aa18ccac5162e188458a87e515be1ee430e80d114262a4452a8b112aaa48dc01f8cbd15ee0cfc18c8b13263a11ec3c186c70d3216540598671214a141428181e50d051a660688b170c422c5436388250fe61e0c41587b91a7232b218cc33f007e15a4443861d1c5643b405984751efa25b44ba8971188e23fc497899f020e040c34c83f110aa21643c583191ffa0af41114cbd962e188458a861d197a38ac9dc90ec997b2c5c3108b150c3a034436388251f923efc89885051b2a248c0d347e588662c3c58b80d106e21cc46418d0b14d638740258b210c422c5422180d10e620dc45358d0b00960b2c70e8b2110a21ee497e8b13246e2c5c57b931d004211ec3c186c7104a32f493686f288f7195c4c38a24886721443dc8b1701a210cc588872f08f62b146c38adf23fa4bf43f28af69b0f2c5c56287b901a229ac109804909262c4c3f0835515ed25963638e7d0b3d11eeaa380d088672c5c443856922963db4219847b2302361a23dc88714262a4452a943d163110ce25a8b170f72034423d8d0b2aaa3db4443856915be37943b382c12296108c428861d14262a4452a89a511c6524c7a388c516322064a1e884d07ce06641d2843288f73db48a58b17096a108c42887b901a22b14025923708f61cc497e8b130fc22bdc1af88318cfe0ffa23dc569096a221c3dc8a131522295456f955528e6379401f878d106226944ba8d87098a50f44b2847a90630d1416081a111c6295c8aa8831012d3db658b8569096a221c3dc861d01a227044e3896f1c2246047b68ac503421a9c32586571626174c876903708ea43cc2429555097d3db625a8b1701a2342c2f5804d29260d847b686a703263782a49c0d11a163daa8c0c4b5162e034491b85bb1a162c4c0268ba8a2972c5c8a58b1915be1e2c32d84b501a21c5ca398f99137e2b14623918115ee07fc58985bb2225452e58b865b0ad212d444388510f7203443988d0b25fa2b1491b8b130342444c8a54d878cba361aa1ec7170ad23dfca3a87d10f1a23e46e34bb78e5e2eda0a0c14126a54d1665687f28be317c463142df84ae0a24961829d05bd3096612937ca2e703a48184f0b8c422f3a743cdfd2339380e45491049bab22ac40b8446980b041408380c5016640c42c94bcf8c9a380c8ce40d196320344a6880d1103e2c64a8a8b1ba7ae4d1487449a3902e52aa478c897113e524a34ed01528fe18ac9dc435986be3b7a068cb191d0e2c8c58d8b1d13461e1459080d1162a0d6434e8b1317ea533a34ecb1b0f0a0d645f788b5162e2c647538b1123fa533a1accbef116a2c5c7108b0f16362bdc5e790e317ea046e3f28ac481a3268c59091e516462c6c4d18b2101a223c458b86510bee2c743c28b190e02284c5488a55161e45cc1ac89ef13da27c46d5891f1a0250f479d84851e16301456f8bcf28ce0b049f68dd50eda1f3c58985610d3a1244300860309da25ec02c811b01f53c2e5918b170b72268c5908b1d0f0a2b1491b85bf16262fd481b8c15179e012407586910a962064755935e81a32c8c4d18b2101a22c5c478cb1b163a1e141e588f1146322d440c844691e32c6c7598a31179d03464d18b2123ca2c8c3288b1b163a1e14443885513de36ac49e89a316422c6458780d1158a53245fa8b131e1638c48fe8af681a32c6458e8b1b13462c8459186510f0a221c42a89ef1b5627c468089f31c22535c3118b0f287a12143808f3b18e2284c5488a55180a2b7c5e7946705824fb47fa8dd50eda1f3c5898fdb11e2402424880d0a9af2c3c58d8b230f0a1c044438f3b14262a4452a86a30d3e06840cf81990ac22b147bf8c050f922b7c3b693ed1fb5528e45084bca927528c590542d8bd605e2743c8b32a2930165878b2322e628c458b90e3162a2c6c459835913de31c45fa8b13233a53145884a31961e2c6ca498b1d180a2c8c8b9878513462c8475988b5285a28c474389ef1b563c2a602c3751809116e38589fe86b3194497f41b183620d6422d540fa5ae2c8a2c0c81926de503c27e8580a9a732b418754d19142545235ac5db198e01247c38dbd0e5e128423c86b52079533e40d946ca9932c743c2917315be1c6416084231426295442a89ef13e227cc4fa8dab1a02384447193ed28ce1f3c0ce91ef0eda53daa5dc7c90f9a1c842b54e5387ce394aa58c78d07ca)) (q (ReplayFast.packedGroup 6 0x34c427080ff2032119c035863b0a46417403f86410ce619dc2d689e5095a53cc39882e11b96106410246418bae18fc6988bff290627ea270c5d718c651dc88490550d5a18ec80c903682df22d40b742ad83de4a2a07fc81f01fe4de427080ff0bc622ac43982ad196a3ea4043906089c303fc9bc93e329464e3445585e3157e1bfc7b68f4101fe1e0c44a8003184a1fe4268cb3516162e0c5798be71c7106ce156933881ff178c4558d751a623dc465280ff09a219d443a903d03661e942d88c3d289d134644a84d11156178c65294a30645134607f88ab0bc6203c1b58abf194a3dc46988d75112a1344a4780030e822d045a88b2f15a6170c85e94ae89a31b5c3a088b30ff23eba07fd37d1156178c65288950ff2424443580ff0c822c2a07fc8ab0bc62afc39788950ff2424443580ff0c822e0a07fc8ab1ee2430c3fc80ff1baa2e2207fc8ab1aea178c6988ca5157e1bfc407872f1ee2134419b87f9212241cc152886b11ae0f5432590f1004a1b0c0f79051127e250449e8c8f17ca23dc4ad86df090a190459a8b5715b20b040328da1019e07542d180ff085a0e9435584e11d563f2c6568765061e1b3c03f46ab8d5613642c646c39156178c407836b16362bca268c8ab0bc619d443a903d0b6213440c586c2836721d446b81b29aeb208c6ba886f081e41ca607c817210e4764a208016912b4e34a518b7b0bc634c45968c0f16ee22549be88ab101e0dac5758ca516063dc4568800311ae0eac4668a5312b62dd449e90c11ac606cc33a8b4e981f22ac2f1880f06d62bac6528b031ee22b4460790c316ea2cfc0eb909d169d3db62f6873b157d3cc63988d149dcf1b1c88a4dc59b1e1f5e6f98cce859f1ca4460835b059e100c7988dc50fde0cb476c820d10ea03bc3eb908c9b8b3714030855926453a8e23a9426902b22fc2f188149d3f33bc8958fef002d39f61b48062932f0f9c4cb425b8932096a732c673225534fe33b8ea29a1314a488c4cb386a6416263bc8a92796208c85393e4973f174c60c4b1585aa51fa56fc8c11e8e50b439b8f6a9557174c6df4a9f9152208c54f854b1a1129ce839886e8657360c074832b0d921bf2533c7a115561bda251c2e300b634fc3f6835718ca01ec07580e9002e128c6594a2586aa028a4f3cdaf199927863c1803492230b8c9e9418592220614a3849118156061409e48f183be0c3a169c2d3213520e62948482906f206462b46658cca0f9c42c483386c2299a3f2cd0f1d06100c92744478bb63e1c25088c308f201241b890aa87eb1b1c7e440d1916a111a001c0d107ea000c260cd0b04cf551c7b54003a96e4564001411ba316165a001c00306ce2c3c1b590f1066e0fd457b811b163a22cca5b411b958a2c5c0d088f115be099c06887b90582046c58984931622555491b803f107626744d2890f1252238c08284c11b41046e3f089c3281d000e56283f515ee099c06880a314d62c7458887e5162e48dc08d880f2682174c56f8b1310662c3c00189c325ad20ce79e94b6823703445358b1101462c743f28b170ad248dc56283f515ee099c43c883315be1cc487985d3162620dc591811b219a195c587899d133222dc6388c4716423c4c5128485199120de13380d1004a435c58a89c3161d20ce0688a6b0fca48dc58b8b1101462c7456282670e4a20cc45088ad16422c3c1608fab11c120ce1fa80d114d62c440518b1d000622dca5b400396462bdc19f8725162e15a406886d7142629545878f930fc247bc8a5800312b51f962f187e5101d0fd613380d105c60d540518a6b163a0fd423a80df106e16240618cbd21e6329456f955510f23fc44888d71074a20e45908fab1066279c680881f104a2c8c58a89e119464b6c1e9946721ee09e4007491181a20d541fa88370b12329443c8a6b014643ccaaa8adf1832037c23a8b1d05c6099c488828505aa2c543f289e11cf924461fa88370b12329443c80d106aa29ac05190f32aaa2b7c60c858b197a030c06f8475163a0b8c133806d1496078c295847f065a290416a8863162a2c8c48889e1958a2c4458b92370ad219447be8c771eed20de068835514d6037c02583f501460b8c18592f9050620dc2e98a4114e61cc484c923b1a86110c50e483786aa4be4171830b050629ac87981e3002a290474f848281bf0d5453582e31a1617ac7a380c11422416c026811305062fcc6f080df00da11340db88b525b50fd61fa85eb173d0fd6068835514d62c440518b1d05c60c4c1338a9114aa2b1441b85b90bc6174c58b8b1313c229042ca80b3197a01fc3f68e1d04022b7c7328c91018a459c0b583f51cfb3ad459143f5807e221c32b8f77133a26644878c472226040c6898c95068a0fd2732c0d106aa028c58e826707aa0cac732841508022c8c587932f1a26341441d4e6581a253cc2528e649c3b0d54171832d1822062c8b34a4186aa0b8c1038a4093c303441aa8a6b1622028c58e85e3162e15a42e98b130b720b8c133858706164be41d282832382390c58a8b210c9a224c34f899b13c23eac419483781a2329458c858d0b2632f441b95149b1b462c0ef82572585361e1a28da0997b0b8c26987f317f31b2403f4a41865a3044341c18b01dd099e13385e30d061f94652491185c6178c60c872f21da3fc482e8ca511560d54651807f09063c5c1038523065a) (ReplayFast.packedGroup 6 0x10e24282e3161a0ce4656845f096a16642ed8e710b6612540c6896b1a8a23ac07b836d008639dc6d08b8a858f093459b8b850b0212f45b98af51c462c3419c82c71d722b6c7a08f5b1bee3e4c49e8b9112b63d3e45991ef17153d0625e8581049a0b1c75c85db000a3c8c777d071083d3ae62ed836d1b9a4ddc79142c7a7f216042f38e23049a2e1425e88b3000a4cb416383a52765339e56d8b59161a2cdc5b98f2512d2339c0028b909c4709342c084bd06aa4b946e0c81928d914962928ed2849b160412693f8973f03bc85c45818b0219c68f293f88b034fe459b8b9f15b612f45b98b490ce22bd44598b8b16fa3e647928b4915ea2dcc5c58b3716fa3e6432588190e4a18cc6e086130ece3fc42c04dc196922dcc57a8b371c463d3a5cfcb9f1ed5356e5df91d497533ae499649f993f24f625cfc04d097a018c2f58d5a93f322cc9964671809a2ea43384109821240c2338caf516922b6c01f84bd16e617242e98671173e16cc81b80c50c96370459b81a11a6a243c4ce88df11664f64351861d13f243b44128ff1111a41fa46fcb7317164cb446f4dc18ba6356e61588b727f134d60d0834502092e7e3388b9f094e02ec5ea881927f12e7e3388b9f1d5a1d02435c82728d919c62e9886b0ce240dc2d98c09831a4654750467190d62bd469a8adb161a0cfc5a4803f097a19c460490ed0c8a4fe2604c4850ba62dcc5a48adb0b9211d429484c31c5625d44b880b3186223fc4cf8103020e03140d085b1166e192c6e08eef171519c624285d316e62d2456d85c90c3a43b471584751fe230c423380b3098625d447f810703422cdc36392710ce24a1c4fc486b840a21ac30e901721d908162e990370b660634102486b95ea34d456d8b0d067e174c5a4803f097a2dcc2e484851d5a2e2c2b484c512da25d44b88c0911fe267c6ad886b094e120c2c980b3020603142d8864b1ddf3ddc43c8eb99e7a4a6a756c8b327f11b1605b8590897b12f445a93f8897b12f49fc420f85ca3b6c36289bb04be398c10781d28d8b0b94367907100fe0c3a26cc75d0ec6154c283410d8bda18f442790050b1a058c26c903f021a1b123ebc7f915d511763eb87ce88170e6c2058409002d115645f90c2819b03340648bb0887f22dc1b383c908aa11740c0843f0369388e6ae89c69bf30e947b04dd59046000a097c12f2475339e56d85bf19cd36c66fc931128f50b865b88b471616514456c93c905c10bd6067833b05e936462dd944c9abb0d1401f8725034217242b48cf1184e38440838f7d107602cc6ae4d8d86c232da50ecdb11e6208041af8d430fe20cb413e8a1c9afb15546fc4d7580fe0c2a684c373196d336e3f886cb0d9201fc66d4cf598ea2df2679c5d31c5634242c94cc39142202a4a6c64d129932f606281190161307e03f8a768cd3394c60f8668995733cc6d04c258d921b2c03f476f8e4a0af43b78d7297e7170c6d14be19c863e5c14092bc974f033401147b7a4ae257a200c2e319561edc2008f3e9727170c833414f8b9219340a78fce962b4fbc585406386da17ac5f98062957f17245c949fb8bc62c5440849e5997a4ea23a6c8251f7e1d34175888d1db626be8e0813904b20eec1d0474d8e9a18cc9fd474d904a3efc3a68edb0d9a44c42828f831b2a248c7368cf50af6069a3a6c82501761fcc4d7874d20fe4d742f389df8b2a46bc24149af904a26bc75693fa935f0fd44128fbf27f6533c03f8e15214222ae1fa88251f7e00947f884831fc245cc0358ee51dc64e9a446c82505d63b6c4464895a0ea2e0a446c825222a3efc7af8139174e1864835801725de3642435cfa316911fae2b48a008fb31f643f586150c32154400b47d9826e2f823dbc3c922a20c22361c6c311191e963fb8b2c8def193432b8d7c8d8720ac94c80ff251d1aae4d79002864f305c25084e7064e1f6437b467790521fca33ac48f0b863c4a339c82927d6330c27e87750c6218649ed81388c830b94414857b0c563d9c9509131014d170617185c08baf02cc7dc45ad90324dba256cadd15f63bbc57c440f90de21c42078cee8643079486c42e18ad20eda16fcda1212e249a00cc1fb003106be27085d7035e30cc4078319194a0dac31d874104aa406437384a70dda0b842c942558bae40f42d98677040b46548ed84830b2506be2eb863f09c2012c0d7903d0b6619cc33b86ad24c6005c82e919506aa0b8c60c82050e8208249dd949103661bf2102c1fd244e0a7c12081e103ba01b423f80e8835f22d443c85d71a62138407f8485035e30644088c4d066e081412a863b05be43e420f42dfa97a000c7c9918321ce3ec481093fb0756512c72693f684ab43b4618905c840b175c0d78811174612a4656820521da4174241830500fe148c75c8e22840b175c5d18cad189a34a44088337183222d443c863f1a62138407f861d0c561ab431d918b17fe120c06281850b260c0c182807f232e4a8420d825500063e4c6c681e505be1d9c9fc8fb127f6547ca5e832113be24fca458c8f168e44fc57941af8bae13840258805040a498c2c9858d231606bc69f84ad0e821b9c2d644ad85c61d0ca1481fd03f24bda0d7d47f0c7645b42eb918b01fe2014698804b232e021c04289e50b5a1d0425681e1002a084412087b7035e27f43af45ad894e1bb4170ccad00fe36343f942058bae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f2a25ec07300e201bc029804f00a21fe4a8443af8d8e1e5c730875f0a3a45b4675410b9552301c558810b075e2a5444d889f11123eac55a43af8216301c55891e5156a22644408a728217042c10987f7156a479454a83af066e0d1425e8811150a17cc36943af8fee2ad48f28a95180e2ac438c881901260244002915915222a941d7843529420f741d286a51ad10ebe08586c70126023c4ad895d1252340411183af20151a960028a910126024404a86a50ece1f444e089c91252238c7c6843503aa0f5c3ab46a5800a2a440488095109a212430e88a1008619441ee86a51fd64ffa621c51f0ec5301e4598d2a82171f2c7718ab522b21f2c08582130e5e1b4e02691e5152a0d1436947cb80a2014c037807100e6013c3a4ccdd2a11042e028805300de01c4039804f2a12084c7718ab50e5e2a64026810b0e9233723abcd7115191d262dc84b322b22a942e486d380c62a12085cee3156a1cbc54c872915620144029806f00e201cc02795090dfe024c047809502160794111892d191e24a4708895d13821b4c55c87690fa235cc36191e915491b4e049809123ca2c6c54a8879114222d421a900b270e214c021410b9dc62ad43978a990e522ac4028805300de01c4039804f2a121bfc3638093011e0254085892d1252309c4e084c5090a1bf43c187cb20161da4216c87916362ae2085cee3156a1cbc54c872915620144029806f00e201cc02795090dfe084c7c681d502162a3421686d303aa310c18746d38e5e1ca455886ff195a1b4c4b8899f0ff22ae450c8aa5163621e44508803270e010c6bd8fa88da70b945488cad0fde2a64363808f012a40b426284750da6121437e90d908e6010c3c187491ca221e443d8849157110b637f872f153207540858a8d0d8e023c04a8ce70fde0b9465682fd152210b481684c508ea121452f86fd08e616542c985e30e921d5c40191f5180d10b61d2897511c610b454a83c919b910b6049809107ae10b2673c6ff0e5e07543948ab118860c344028b1b19bb1fe455c4c439532075408586c70126023c04880950166337481684c50da6121437e8f6b0f062a143e58c43020d3376059808f012225d447f810719b9042e049808f012202541718d711c160d5460883a507aa062c18680c519ce1214262897511fe238c082842d150a2a540858449185529ce55e8a7315493b8e028805300de01c4039804f0fee54226fec47d0b2535ee36384a70dfa16bc92685b29ab70f2c54a4d2b8fee2ad2673c6c7248933760608a84997f0b944dd4bef96c23a3c5a94b6796ca3a3c5ab492181b602c2455ccad00b519c6036918b19b912f645a880c808712f40214081808651fc31585e31fe2209483f951327f1010e021808121e62df44908b850ce22e2c040804304261c048cc8e1523ca20645a488ab1ee251ac7f886130c3241fc772813117fa356c09c48ab96b2123c5c58b730ad216ec59b8a81157a2d9c79288ab233a26c40cc81a113121e243c38fb49243010c5fa93f891bf0dd406090592212438c2c99049124119c60218081290912de1e08bee810319c402184b70e62179c2f5804b0ba60dac1489099118a19fc363800510320ffc3f98ce7195a3dc404044b78ce212da455c8ab16e512de5b985eb15b62cdc0d08b850bce2d2469585d30b7232fc45984b711572d9c792919d1bfa237a25bccbf11662c6c40c85e7000a17ac69585b916e63dc434784b705c63b6c03f85c10b2a21044554cbf96e617ac56d8b37034227e45c285e7169234ac2dc804317223c2c5b38f71197e23146bd8b0d1316424c591899d266a480c32588de9af7209417182731f7e3b6c3f9807f1be2165265fcb730b7234ac2f38b4913f217ac56d8b3703422e145c88f0b16ce3dc4021836b00961cdc65f82e325f622344128edb0fe601fc815859525b6446265fc0430e6e179c2f5804b06d635ec5b985b91a562d244fc8adb166e06845c28f0b16ce3dc42e98b0d13162c8c90186731dc632fa834c8c52131020628289230101418628282f2a07b11d42cb5017815616da7f7c0e9016129ce40f88b191621ea45394bb194f228dc5d84dcf903e1d7c1258dcf06fd3f3e74193e31f9354e49884fb996a6224c5a64faf912621ec7d5cabd01fe2a92539d06914e53ea632b8a9c9ee300947b84fa383c20b8c1868f859db601fa7b8cb7d0c6646627b6c5610c9e1a7a7b3c2e317a907ce0ce80c903e53d7e23e80e89e9f0f248684f419b6a305c0c680ec9d730b8c95a4ead8fbe02c26d2c923034e184a58dc8191635058e2c885931b4a120a095c16702c604ac28280b09c974eec9d1832e89b3005436784d89c47206c319884c9bef4fb43c883e51c9528fea5f8e3d0cbe38224eed3f508421fe40a348eb918643022c7cb610ca22db22c0cad516622c1c6b18b5280eb2b8457c8b2f1f0a01d2267c4cf022112565778ad5160e368c5a942c7904e0bcc3f940438b02010c24a82c722424fe224ad5471d5a1ad2163c5810086454c02184bd0b02551c6738adb16e62d642df872f049a1b1c33b84b70b1d093617195271959010e5be8581097a2dcc57a8abd147e2a045c28707049a2cdc16382e305ca2c347ad8f9303de0ce449f893d1a02323c5f2895b000e1b7c6d9854300862d6424a8adb1e9e163a24ac3390be60db46318f231cee21e44ee8e6b292d) (q (ReplayFast.packedGroup 6 0xa6e41183b305ca350414d8cee871b1c0c5368749071a2a0453680310ff21e1468c8a7d17ca22dc00289f114b244dc52a438d94da228425b41a9979a097ca2d4179871a05e454081a914da1c043828a7523ee29721c6ca79071a06a20bcc1a902f20e3453c4179806605e4532802f0cbe16a44c48be50dc6237653a88b30fd106a60bc8a65006200bc01981a914f2205446e85a8902b197c326804301fe29a20bcc1790e0706a453c438d8e0629b20bcc179071a1fa653e87f914d90e362f188b5191505e60128a81071a29a432b87e9131226346388be5128626744f786e314ea22cc53e817910fa292468985bf07aa20545288c3714b23f440d080030d4618744464815804a2a04018802f20f219cc00141798bd6363452881791b162962371c03100661b8a3f4c025150229a43e5c6570eaf00bc01985a8871b06a453c8a6d071a1d2653a88b3096f1fe453e438d94da06a453c838d14d21fe48ac8a7c871b00cc01886ff0dbe26cc47b8c27035229e436b802f096e53342d485bf0c9a2924532836d07191a964438854896f29742dd8f4283531fdc5364113818201742f9804706d206a465682e325d2044a216c2e3040248ec1a892351dfe52441854129969e2b446a88b028217209c208839d073604a45df82591c86213204ac25f04b204cc09484fb00d9024e04280870816406a048cb6111662d8a047ce7516ad01ce5dc8d5910a901be4bd84ec80a701bc685805280df1cc436387a900e63cc486b80ff10f24b74a4d8f49153e1fa2029c7310d8e1ea4039867f21ae3cc437a81fb00de207c07f8025011e014c5ab8b71166a514458585bf295e0242029c08f01fe1cc43d490d70d8e3cc437a867f03f601bc012881f00a62ca45ad8b4b15fe262c048ccbf0005014e04780ff0e621ea486b86c71e621bcc24286f50cfe07ec037802500a6356457c8b0115fa18840d085bf0d4626746388ebe80a7435ca5a808f0676024402987310cfe1ea436386f503f601bc07f8b4d011e033c379848503ca3b5c2d24091811e1cc43d486c70dea19fc0fd806f00e618844a694be811f1cc43d486c72a3e01ce3798d7d1b6101c65b88b65166a2c2c56c89c316ad01be36387a90de633bc91c841b1ce5014e2dc90f280a33854810401b809e006c01688fa809f1f2c7718ab501262a8402790e31509013e3528a9d1dc62ad40498aa1096e22d45528a191c422a546b488b3156210b4037807100a201cc0278053012228bc0858a890b7e1f849c38a8d133e023c8fe870b1531024e3528a9d085a01bc038805100e6013c0298091145e3b8c55a810b151202545428093157a03fc4508aa51d0a16fc54c8e871535024e7718ab511662ac4037807100a201cc0278053012228bc0498701155102567718ab511662ac40858a8906ea17ac04a8abd1fba024a04acee3156a17ac0858a8911422812049c6a5153a10b4037807100a201cc0278053012228bc049809515251a967718ab502162a24039807100de014c027805117ea1d22216c6a508591b4e43c8b1a8d4b3b8c55a810b15121b4c7d78a9515620dc439b86a5154a21f4a4a8abc8d4b3b8c55a810b15121b4c54a8faf15621cdc1b8881481233b8c55a810b15121cc404888791b090246352810b15123b8c55a87310eae2a7462685b915722a9404883d524762a341f586c71b962a4255ccee3156a042c54487311a351d5e0858a891dc62ad43988c4d1dc6174c55a40918122025450c8e9d1a251a960858a891dc62ad43988091012a2af407f8aa50d4a1d5c55c88a11d122034542835f151a30cc54e8a19076d1d5e55e8ee3156a301c70c8756980f3b8c55a810b06d62a223abcd691dc62ad455e80ff154a18843d48757152a2af43528ee3156a03fc5528d6902162a243988d0b14d631f4542804b153a253450e8a8c8eaf2af47718ab50216435c54446a59dc62ad407f8aa502162a2435290d715291a967718ab50d4a225c3ab4aad825a01b254dcaa50c9a4e1a50cc64d0cae35a2047cd0112e2402c3c1810b1512023c04a8785155a080436386fd1a2a121439984c5153117ce060881303c2488225ec2eb23a10c6617183c9256904361718a9a82172aa469584bd157217cc55283cb097a2ae42f98aa5116a042c2f18c8b154201bc038805100e6013c0298a2f11662ac407f8abd0f0a18f4086870d0126025454a86a508ba2a7427083188be712f455c88b3156217cc50c8d688be71a5c0868a9900de01c40288073009e014c0858a2f097a2ae44598ab1042630bc5428c0b180e2a742e984b3152a1a9455f8d5d0c3a257c71585f3268d30be02685eb00c630b47b54c07821a2a6425e8ab911662ac4037807100a201cc0278053021628bc605833f068a2a745468c2f1529043625e8ab9021a2af4553c8a1163504360868aa5097a2ae44598ab11433221c554806f00e20144039804f00a6042c51784bd157222cc55887850e1a402c4df8c47138236ac68c8db303ca2a347528e0a821b17b425e8ab9116a301c54e880f154e0f2c50c92050219301e07f8abd097a2ae445a810b19162a84037807100a201cc0278053145e22cc55887850e1a024c04a845d1112356a549c78508b929ce54985b2939323047a4484988fa16323abcab911662ac2369c89710fe3eaa352c889113e3eaa2f9c3a50792528454a410b8216) (ReplayFast.packedGroup 6 0x4dbc04c8b190ff6046409f8011002606140428189030e02bc03f85910b2a16e424087bd255a35e45de88f516061d4c19e890587023e2c40048f597b23d2c43b833506a21bbc10643b18fee13ac95883b11542009440d86331c46184c4238619074a192c43c811916fa02641e487bd96322cb498c8381120a3f422b3c3dd19f50ec695887f7154a2d743b987790fee2ddc8ba8841004a2df451584eb0c66206c30c81190c26192c3fa87fb15522da4463842315620a1403689790f7a051409885b925be2c6458183eb1dd627b44f9891d1c220e1c1c082690762254447a85670a1e1a7a558c64b0c66206c01287fb06323d3c06190f50262135c84783110b7232b419b83630bda119c23e874523212aa68ba86331036184c35884d6954b21e48ba8aa18fee2d7254fc2e505c64d2246dc4210b9e2d3a306c62b25e917163c18f8887f702241ab924911b50a1e56885c5169d04de41491c10c6218341dd91bb282e01fa095c12b1052543c28286cd1246470412c9343050e359a095c13710520094179812b2416411412c83fb0776024a095c2f31052063c0c693e9124620a409b839d208a13f4706812b00d9217e198832f03ca217a54ec8290272186254dcb6f16aa4a5c326802516c51f6641487d895332cb43f08b6892d32d6c4b48b28952b1e146838f7695272d7c5ad8b3b15be16ec2478705159a3c4c53d89890f062f94970916f15cd01be02c806e95231f6c5a64a8d9e722d42544c30706060922542c83b15951e8e3d18b3890bf0f5442f4a8184da0b1253ecb7711662dea53cc7371de129d60eb8b3e82df05bc575485f90be1b72538d14910a9013e0278bb083e7013c0f940cd809e3cb2016c02d009e033217ac04f005a0bd20a7c02d009e053a536c02d009e50f2534c04f005a525a1bcc04f06f12996016916a94c3013c6e348d3805a234a093c02d009e049a3cac04f005a1e52092c04f005a049252ec04f1c91076602781d8904300b44104a59805a2f1a09dc04f005a04ea52ac04f259d2946016804f28e9234602788d0949b00b40278f7e858b00b4162456d805a013c2b6411d805a013c08e4793805a013c3c94097809e025a14ac04f005a0a52524c02d009e3ff2517c02d009e3eca03bc02d00ed28b60168fda919f00b446748cb805a232a50cc02d009e2eba25cc02d009e12e247cc04f005a23e207dc02d009e03ea47ac04f11e90166027805891df013c47748ed809e23b2502c04f17d123ee0278bb291bb0a1487b4889a7ea3ec444494be89af18cc26b936e91131f84a8f4815867e1f5a37bcb2b0dee2c9a3d1cb250fc22b223cecdab18e219d4a118ad085af23049708a2d06e20b5c3ce85e70f451fa61d9838e8f9716e48848d2c815302a47b78aea838b071c0e28c4309b112ae0e381c3002a0cc4196818b207654b492c872b09551d5e0c394628d070cc4341832c8e93462c714918c8e07462c2f08e448dc7062486f423196022be444f8897160e22cc585422b995a0b8c37e8ecf07c208c411583108bdb4db45cb85a1100227346239361255916865cb8b8717022bc45c78b090f0a07bc1f5918689871ccc3638ab6896f06142d9447b8792467c86842df88f60f142f482de88f717a406081ff1ef612042c9438d86fe0e1c0a48fa485bf07fc9574179995a17a40bc41ff995a05e60608dfc82df1fe457940338e4235ba018c2eb077e32ca016c02d0e0500be4538817244900b60168c2903fe2984017803300622a040128a65102a16a2018c03114d200b461481ff0f962982018c17914e205bc52e872f0bda555c3f4402d805a29640bc8a7102de11ec52e402d921a05bc52e81ff14c205e453882df14a200c4534802d2a8e2922016c02d005e068419d85bf020900c616f892702f229c40b78a5d006200b42f69547187a331c7638a75149a368438c8a6c85bf05e4538816f22a6297210fc5e7183105be0ff8a6102f229c4018802d11ba05bc2dd85c314d22924811838d1a16296452682c105be249c6d0821f067207545088a5085bf07fc530816f0b86292425b8a8105be197c8718a6485bf30a40ff875714c105be0ff8a61096e2a0446e84b502f229c4017803305be29246858a4d0e4a05bc53486571fb23d0a0b7c7e911ba12dc54082df1492408c52c88890bd607fc530802f1d6622d40b78c8b1f26365c53242df896e2a040ff8a61005a00cc16f865f0cae2994534947f08ea0e342618975125e16821c6c5e311ba1c941c68a4c85bf07fc53088dd096a00bc01985a71312323c4b885a105be29a22d0c8dd02f229c4018802d23d2178c52c90f3149a0d143928da0896f237425a81ff14c200bc019802501fe299453488150b7616844c4897105bf3d0c38b8a6c83ff12dc52c82df14921b8c526834502f229c40ff8f8714ba29b438f8031005a174c67e8a75035e36845348d5d12591b8e0bc8a7103fe1cc461944b78ba607fc67b42df9b9a07fe536817914e200c4016802f0fd222cc45b8a7514b21b1c5db8a5d0e2e12dc0ff90a914a2293419c82de896f1fa44598a7514da05e453886c7176e297438b88b714b212dc534802d005e29242e481a11e8625d447f8d35020a293419d8ddd14a1111e3979533088d12de45a87e8871b05e48798a7082f31c0c1c6817914c200c40178c3318f21bfc19b93e7136a250c18f835514a1))) (q (ReplayFast.packedGroup 6 0x108446d88bd0b1a1aec2958549099216ba019c3cb0fee00cc58184bb25bd00ce3fb805f16fa2ddc440927715a21fec1a1803310b229144f78b7519aa09a2019c7f724ee2b441a18b6900be2df45bb88810ece1fec1ea83eb1632207417289631a060ed471f89790ba22cfc5de8569100227544e68d01188e00cc3e887831d960ac45ba8bbf29821d3c12e83c7089644b21c2c6ff177a2e5c93784a10f6a4a020d6c26f012d02be0d6800900221dcc40c87f7165a02bc1c287fb12fe231c2e7863f177d0e1693587f724ee2b441a487fb16ee226c0578f7322462da40d089910ba22cfc5de8dc919fe0032057c7f716ee226c29593dd015d06b63fb8b2d001249dc00883b10bee17e40d685ff070a24ac7b98b77113617321c2c8170fee49dc56883490ff6448c4258b6910f2228c5bb89910ba22cfc5de83851b9117fe32585990842236c82e858d1a7e16bc8b184670d7a132478b41ad876217fc32587f7165a002493b8599002217dc0d687c1102e20d421088db20ba16c435f817f232d1f061d885f70fee212c3e088a3143610823e0c84b10f20ec42fc800900221f043e2c5d113211f063fb8b7724ee2b441a487fb167e2ef46e489d71c2220ec5b484bb20b917363fb8b7724ee2b441a487fb0a563f9c2c68b3f177a173c6e48b69070b3a544eb41ad8fee49dc5688b2d06921fec1d2892b077e3dcc5bb8b190ea63f9c44d8381167e2ef4933894880130ec42fb87f70ff6002471e8f35255a04164b088a51a8d00263fb8b4f00220ec43fd8009103a0b941df884b10f2041445e8c5700be4abc5b48b9516ee2df456881ad16060d0c06793ef006a23dc76589d716ea09a64008219804231620d6c445177d0416004881d077e212c43c82e50fee2d3c008876707621fec596877316ee06b4956912316d22e54134838515a204145818c5519761034330832f066a0d4473f82a31d6a0832082c1a1067a033c9f783b7131a23dc2b488ff1286275c0828295063e46e4473821900890e161df82e50b9906b63b987f7165a20741df884b10f20b942e687f716ee2d3c3fd8ad1050e244c58181ad10aa00d44f780c519aa0e148dc41ad90a23b2c5ba86c71ba100263fb87fb035a4ab440b805f165a002443c889b23f22dda004cb1b0fee1fec0d692ad00be00443b383b1108222944518b69172a1f0425d80088f831fdc5bb8b2d169e31c466a9009018a0f6ca0e8ad10d260d2421343db96ee1fec59f8bbd1a2e27a44008b7515d60cf491a8b0280131fdc5a78b7704d22cb458c8a2b07621fec4ad8993133a27047e387c50a1615a459f87c107b62734614928d00120d240d08a4d0f991f063fb8569167e2cb451587c1283a2b441a481a10f9b10d453284368f8b2ddc515869f0d4e187c0c981a103322b4452687d1177a017462c43db8fee2c641d889931f8e27044ce8949169e2ddc1348b2d14561fec0198b3f0f9a142c1ed87c90dfe2e5c62c842d0d2610a60bc92e287b71f14526880107b6048421483808f9b1a7c35387cd0c3e1ede0cc8a4c84d31fdc596853f0a7614cc2cf898918e234044ce80330f9a1a9c59f92d50326068402e8ad0835b1fdc58c8b4f00221d9c51584bb21d21dcc5df887910822ddc15989ef13e224a46388d010f6e06b4134853f0a7614cc2cf87fd0f8d06b63fb8b4f08be1194656859f0b520c3c18585b90ffe1ff45ca8287018a07541b481ad07962bac96a803d04491ede3fb8011097643a443c82b313e638444f6891f10822efc5a783b10a1e3f1408c81690326324c5b486b90c7d0ace58c88591dd64c6496f8b0284d305141d884ed12f625dc4a3805912fa28bc81989ed13e227cc48e8d011c220acc1c3826907010ace08c81210bfa05a407d81930f1a0acc64994ba8b9b0304a0e8595061e4b8c135cf17050a00540f14011903202641d885f70fee1fec423884d26de21e41d283c9165a00442fc85ff04d649dc7f38ad1167e17341a487b716d210846bc8b77177a376441d47b78fee2c643fd91e114362df45de9319120909ae71e8f3523c24ab2008c7f7109a0f24596884710f24dbc04c8b190ff600443a99319255a22946bc80af04d51c3e2f48596884f1fec6388cd5201220040628385972e48d462c426b8fee2d3c5b483d50a120e943fd84eb17b21f2c135941d09022b442ca852f03420c0c2ae86a71b363d2a135c7fb0f961fdc5a78b7716d20f6c1ec83d507622cfc5de84cd0ad211d43878949132626744e08fc720fa1a9c2fe8427070a35b43e7826b0a7e5422387c96f19aa316c4008b75066e48ec66d40af96ee2da43fd927715a23b0c0d083491fce2cfc5de8dd9001900461d885f700221fdc42683c9165a0f441d2884710f24dbc04c8b190ff613ac3db8b7d1fa227bc4f68dab123a0dfc12587630ebe1b1c07387f10d9a1e0c03f80b1015e16549418481118e417438747b7876217dc00887f7109a0f2459683a5108e21e49b78099163222946bc8b690fee2ddc3fd84eb0f6e11fc2408cad167e2ef42e387bd15a203044a88801066e0d1c19e830d15d62c0c0ee892092a30ec44e789d7123a38441c085fd1bad1ef60d08349215e37223dbc7f70b1a165429785b90182157456881a106921edc21840e78d9e1d8a057ccad00fe164405885b901ce00dc06c869280231fdc42683c9165a0f441d2884710f2) (q (ReplayFast.packedGroup 6 0x33d432b89331b3a0edc6388197133a27bc1278a0107e213bc4a38a18875b21e42b688c5004a3b0209bc7f90a7a2c0c84086ff15d615241b3836d15a204dc5bb8d290d861c342f38b7510161ad4a5f8159004a03fc760856c82b352fc36187f916ee2cb4581908116fa2314718893d12b627bc46693cf0006192c3208e3c826f1fe4840854906da2b441b38b2d066e2bac29e8b030dfe00e45ba83ad03de179c22a91f716d22df454c8cb9169e24f44ad8eef141100e63fc836d15a20d9c59690f115d62c0c01c8c3d16d2225c2b68b4f1866174c52388a916fa05646da84a1182e3d04325818d1e3a4d9494986911c5604dc00141598ff20d9c1b68ad1007230f45968b69112e15b45a78c3311522df40d08b3f0b9205645ae8421091115b65b48b2d15322534021802516b9152637f88110bce0eb40518d288a7b420437f8355183231f42f394bf0a7a0eb45128d288a7b1fe437f8c190bce2cfc6c6804b15a2178c2dc827310f20d540f38b770e162dd4221883083cf1fe45b482911cd2536c5ba8b2d16fa068464c8f0b07aa4c643398b5c81ab26744cd8c71123e168c65e8602809f0c6c18e81e703d6034c06a804e8a234ca432444c983423bcc351850b0a661724477856c88972b545a98b61160e18844a6442796721c4c5a843db967a2ba43928b6c878f453c6d78cb8876300245c683b1078e2e0a1a1c80b117e0d0a1e3cb7b0e021c1438393fb168e2bcc2f39484876300245c68b7b0762179c5a3871f0e2e2bcc14893fa87631bfc8798c1910223c141b6836727f630f41a1cde901690b862cc82e0868307ec7b140098fea1fdc0048b7a85673a4466c426b8a7614cc26241f188262a8a0b9c5cf14290546061859480bb15a439089f113e6340470887c704e2375c7b487710c4601644db4045902e290a019c53f0a7626c2008c0bf02d100261d885f70fee1fec51580090c3a1914721863d1ee6098c5b48045169e3cd45ca8151165a227400880c100662ddc0b98993133a180c82f8c93293a1a7c1358119167e064c0cf8a2d255a05e402e881719662bac62c88c923762c0c0f588010ea62f120b9c7f700662ddc00880090c7a2da40a88b2d113a01145ca83b10bee3cd45a786451ee618743fd8cd502e6247c4cd905f19262cfc0c9817900ba32cc62c88c9100105ce15988170fee01145a780090c7a2e541d885f71e6a31c42d180c50b3e119429d8cd5127a00cc00880c101ee2da40a88b2d113a390c13186451ee6191c30e84eb0c0604647cd91bb16323f1c0b9851107b605e45df82ef25c632cc422417382e628ac08e950911da242406b833d03e238da159c7f7001218f4019815104d62df2019c01101821fdc004863d16d20544596889d008a2e541d885f71e6a2d3c72182630c8a1874515926b10322df40198b19056632a44f789ed0a1614cc638891f0b3e3f1c232806e80231fdc004863d16d20544596889d008a2e541d885f71e6a2d3c3228f730c3a2b440088349129a26744cd89991606247c62382e3068249ac40c8b7d213e31a458c4341884e2dda0a8c0090c7a1fdc0228b95076217dc79a8b4f16d2390c13186451ee6187451587fb106e2ddc44c834115a20f1c5be81510686112c58143439132033c9f78343006a31c440087bf133a43321e3cad116d222643fd8817114e30341408285257a0c6419b8363160631646cf93ee868300243228f731c8613ac9e080c1255e0d943f887ef234202bea408310808b1fdc004863d16d2390c13186450c3a0ec42fb87fb015e2ddc022809723be2df41e380c1220249d496f8b3f177a2bac581834107690f1e3fb8b6916ee226451587fb15a23b0c0a883c708970b8c02d8aeb18b235aa1e3cad116ee1fec581834310022ef45cb8c591b6a305c02d8385831a35120a8c9cd13ae311c7088c95033a234a04bc63d1c86192c21088171a3e229c69d8c0d1f2221cc2db85af034a0a146a28587211d01163fb80af16ee002431e8b691c86098c3228f730c8e18741d885f70ff62cb41e3864b0a7a10843298817070a011404b80c1216a17542d785b108ce1f7c65688f0812f1fdc5968aeb068e2ddc96a87fb070a2da444c8a2b0fea2b4476181a119a220041ea89d513ae276443b8d0119e238446ae88e30f061f243548b3f0c7214442e88a65012e05449fe85b0808b1fdc5b48899042649d40f08ad11d864d5c1a481a110022c0c4eb89d919e23844471883b29aa2cfc47c85d11ce2239c2d8830f008a175a1e3c7f7165a2ddc5b485f70ff609ac95683c715a237b41c2c38518b10f1e40b87f70ff6030485a927515d631641a383b5167e3a7c0bc847d010a09443f9830f027e071c75643b59132375c2e38dd884d71fec4288269918e2c6a057c7f7001218f45b486451ee6390c30e83b10bee13ac9358b7d0842220c41b8b2d103200cc58c8fd113de27cc49e8cd51c2200442ea80af24ea0b8c0ff8aeb0e4e2cfa057c0c11632504c057890725c60c3ca7e827717f62dd2008c01116d102be20e8419207639040758bd50b6216dc3f985d1224d00ce3fb8b6911060b94019910d23fd00ce3fb8b6913da27cc48f8e110c0604648dd80c100232b447618db880130ec42fb8011001202bc019877d18fe315c06187ef0b224b2c98a85950ba209aa019c7f700be49dc134803307963b0a134c5990c96) (ReplayFast.packedGroup 6 0x1fcc17c80c1195a420400484eb085a0084168936f0492162c30d804a885b2b5c1718b0905ca2c7c578824d05d20f8473c8b55153643846d18b8e809f0ce40048b4516aa2dbc54d90fd1b1614cc4f7893d18e2013a1d8c00916122e3c2758b33257238c449e89ef24823274819864b0c262d8a193d1f510f22c245c7884d01320f247768b33257227bc19c893d18e2199c027c487009d0ad620b8e4282eb0f2483d41538ef61d2206ac0d51b7104de0d38017260221ca097cb69165a2a6444f81a100860edc0128f34824f04dc37f800907622de40a98b55024e2e3c012926b16c62e1c5de8b971d9a316438b802f02ea04bc584941d0436448c2f088a51ee60f44a8c421b80122d5456b80cf16660cec5b78a9b156634b40d093ef076e263429988ff12860a54916417596661874322863d1ee62dbc559842d04322c244a68ad6824f04dc1d8800902a62d545bc8a370dfe13ac42881751666049c5788c590e0e1c7c5c38b81168a09340a5821b0c3a18cc3238e430c7a2d8c1318b6f110a2a6c19384cb163e3f444f689f313ea247c70888e31f8e0ad49ac8ad6856b0ad426444cb80122d8c7b984eb103a132c08c91cd0c06247c4f68d8b1a262c241ea8dd117f2183a265d417237601fc24ac6c90c350c9e00481370762086c0938c59170e191c63f84eb16f22bc438f8b4502963dcc37f8707170209344d3809b075d086e09b84eb00120ec40938c59170e2de4578871f168a052c7b98707170205d459981530dfe086c7e9824d0efe31fc061830f03c6292c3658e4509961be210dc3b116f22bc438f8b4518b22e1c10d815118fd086e711917d01322d8c5b78b1f283a16543e58ad701660d1410d414b8c8a1df42408574824f002409b83b102ea2ccc0a98b7909d60c9c1d283bf1ee60f441e78b1f0a121914244812702962ef424085e10ae640fc420852e8297002456b81370c8a2d5437f84eb0efa40a450d87030aee2d8c3f68b451cf214bc32f870508fe244c5c08b0904023d42093c00915ae2ccc1ee885116aa28dc5b78885153634b40d08d130cd227bc4f689f318e22474708859f07021a8c23285fd0296049a244c0c116660f74322885116aa376c3e5859516de221454d847f1a2632b44f789ed102631c448e81dd0b4632f41c04327801204dc1d881751666054c5aa8b790dfe0c9c24480c106d208649718d2f06222d143f88cad143607843828e43170213343e984670de512260048b55026e1bfc56b8429168a39e43828b81085a2c243f0891316de197c8148b628853002427584290bc22dbc3f08b0905c60d443a1830b1c86030c2c48c7f0aea01b2214c42922fa2dbc3f08b0905c60d443a18e431c8910a63bf8c7f1c863ada193c3b11666214437f8bbd172e4904216948916124ae410c8ad70fc238c45b7893d0c7a17844f7884d20662d8c3bc84d6843303042144175826e0ec4004815316aa1bfc27583c902ea08645b1883710324f5c1e58b87172e21e462c842d0d8e03d40108b0915ae34b43ad80cf13c108661e483b11c4628f45c38219172d0b4e1e48021244a213c3f7864500b505d61e48b79177a2d1462b88bb0e3e1c143f78af11702016c0108645109d054e004813707622de42448b8724d64ab40ba8b450e3e1c145788b8102a62c6a166c33b07ba06844458c6913de27d449e88e3086a10c474581ad86f228620a9c13724ea012c0048ad7168a49ac51b882b0dfe13ac43c88b911762dbc29e8ed5166606841668b0925720cec64e89ef13e627d449e8e1111c60fcc18d86a31f423eec21a8431051a054c50c837903590b3691d9235085a03ac1a882cd1aa905d609b83b1001212245c3926b255a2de437f85d105a62bc43838b811b6a128460b818d0f42335c0ba87ed19b601248fc8c57064e0dda169c13700122e1c37f8495170215242e8863d0af2391c45c82d31c89152600484eb16de14f40a48b1a8a7b2dbc32586511a4236245b1414980122e1c2e884ef018631fc0a48fe70b590526004927515ae2e1c45d8b33034221e49358a370c3a18cc721884316c6098c0f0935716124ae419d8c67193a0f1c48f89f313ea07dc3018e1111c613240a4843089df16442c98e43108611f40f094d2892b17446da84a1182e063466b94910fda1fc42c8859323f2390c42181e1134d12261d887b918b21c545cb8db5182e063426143b190561bfc4598005208e020c00183b118662fd42e98c7d28ee21e44508d290c22306419b80430d6a0f7455d944b091229f45b4899515d51226244871915051226577870716fd0ec637f8083208e22cc1d884890bce17ac7c78d2900960dac6c288a100861254277871716da2cc45a98b7f0fc220c458344ef967a2c9459c8b410fc220c457d449595921c5ca1044898762001400186ff0106411c4598cc31022313460c804306da184424a84891e52508224acae50e322d4a244c48916da08cc2df849489131c6479087e115b90ec637f8083208e20ac53e8b4f0762330c4088c4d18322df41b68f2907e32a6458143b18dfe020c596904716d220ac53e889f000a000c45985b90bce17ac59f8d2915a215a46c281a111422df432b8e9d1fa104de37f83b10ff2420429e8b03026e0dac70a8d85189a31f465b8b3f0b72178ca5f8ad1049e39a4a6d8a9916f9093e3fc8b6910f242045bb8569075a)))) (q (q (ReplayFast.packedGroup 6 0x4bc07f80431c62244c4a0864b1c7a00ec32084f50c1904be5b48569025d0bee3fc8b3f165a2bac56881af05f501ce014872906ce076c9fd836d0e621cbc0938b7b15b22cd45798b4700e606bc299407380520d9c394807303b74a6407f92dc80e70db456c80290e5e2d1ca5f85c306aa2c2c067873115e60d9c59a8b7b0e524fec09384eb0a6603fc021941f1226365c3638dcb011e409c83f4029824e10b40ed80731016204460c90f310f20cdc1b3836d049e134c56c86a115e62cd45858b7b27f62d1c29980ff035e507ca5f890b0d8e1a3c24280288a672dc4a3c8d5d138e24b46f286d12265134e9fd88790ff22b445758b2d052a1ad40d78b3f05f72da46ae8569138e257c6f2882f0c710a563fc8b0315a252fc0ac80ff07590856a5f8b7b15b22c2c59a8af3042a03fc021808f05f5085656c8b0b019e2cd45b28a3b024e2dc40389451279216fc9f78623076e26144c6855d0a6626a447f894309d234d418f829508ea085453086d4849f0db41b390f3183200e41a141598ff22b440ac8aea80e710b40ed8557101a21e405185e70bd6012c2e994bf0bc616e427580730b0a16242e288c509a6093c3048da50c261b1ca9c4609808652fc792860919b62eb48d3424f8ff22cfc568824f1605182656c8b0b16ca033c6cb9349153e0ecc81544d389a6110c97945c58aae028c9fd85e70bd6012c0128c75078a18241ff89e48aaf17ac2e985e30bce16e41b3835506d60b2c01c866d004a085a165c35506ce174ca5f85eb0bc6179c9fd92dd078a009404086e10ff20fc45684073885a179c2f5804b03b62034051887927f601cc165802518ea0f1430483fe878b174ca5f85eb0bc6179c17087f91d822b442b68b02859710b42f185d309d601cc2f383410bd6012c40680a303b623141658021078a3c94a5f85b90d8e1fcc656836f090a167c63889ef1b4e1afa1e2d0f50d8e1d8c6e589bb1f0630ec0e7871080e7076c21680a327f6203443c85d3297e17ac2f185e70b7213ac4f28cdb0aae1fcc5d682e7000600a424286ef008623143788ce51b4a0f142c383112342026c2e2807313de31c4094859f0ff24a9a378d4bf1e4a167c8d38c710ff23b044ce8b691abe2cfa377c5d3297e17ac2f185e70b72009463a82e105bb1fe416e46e1918a09cc33646c38f561d9235fc0432536215235eca9915a10a2642682891c85076e21681db0baf0db465b41db83b6175c350c24d17a9175e21681db0d421fcc65685d705ce00a423386bd0b2a030c17e90d08d7b10b40ed86a10fe61af417c858710211af63228f7309d610b40ed86a10fe632b42eb82e70052119c00285931636201c41f80ae8d770b04470423384662d4a350c7f10d961b2466d807f0d4219147218483236e201c2c946a18b2216544038f17108d155e04487f307c2155a308c0050c66184c33986c70d1e36520edc42d000a13ac5fa8e150682076c30886330c261b1c6ca4611885a22cc70a808303b600142eb8d85114221e46268bf5208e1eac30841db885a3614450804310f238540258c4d0b720dac5fa8083000a175c82388b3024e13ac3398f250c223bb434981db13de1bbc37889ab0fe632b41b7847508fe16242c28f7326de0c443b3937e8ce718cc6d24611808616e40018f251dda4e644f789f3127a31c4708858112ca17fe5658b271afe2ce22ebc42d1166363461c800513ca38546c2923b246a012c450903b036628722e6c8871ca116b69d58b6d167a428c5678b2b15d200fc655457996062be45838ac315ba35647cc8afa8aef47cc18d8a07158e2b3456081e503d61b8416086f5074e1e0c52c845c88c32d742308b028aeb34044c4442d8d8e10b206acad716aa01fc7b9830f03c635dc8db89db1c4621e430e863d16c62dbc54d8d2d01a9132e36486cb0fe20d4c06d920919b510b6840800909d61fcc1728cad099610b417b82ff0aee2d541748c6103c2390c9b780210ae915de84087f3099610b417385790aee4dbc0108d768aef42043f984cb085a13ac2bb4579a1021fcc17184cb1ee6152421682ff05ee32b417284eb0aea15de7218277050a1d8a2bacf730b2a4dbc4bf846723421bcc3e9874b118d1526004854889970b8c656800909d6191423f85950b1a0dbc30d80c105fa129c56b85f516aa286c8918574885b1fcc1718cad210200247b9842d0dea1be43c1848508ce126c2538b550a9200245aa8b4505c62c241728b1f16f228dc0938b6f153613345cc859f0c3a18cc7218985131231c45b18263123e25c44ce8fc70c0604842658b3318ae2e1c2b48d5f216613143508879019a0b4c01f8af08997167c638899d22fe417c5c7926b170d10b68408f7300121fcc1718b0905ca2c7c65684eb024e07942658311066e10b45aa8ecf094e0ba4630878306de0d8c1b48b6f08fa2ccc5a2922f1c6e161449f936f12fe1f4c680876710f235bc5c3442d8fe60b8c8408009085a152631e8a1b2736448c0ba83b115ad10b60f2854916660d941b1842c8a93166454d8b6f066e0b8c58482e5163e32b471b8941127a23dc4f78e9b171e00945b193ef15ae05e41b48b991b264642265c0090fe60b8c58482e5163e32b42759081016603040618ad700da15245aa857716de132c6ab8b328aef0b8c31e8a1b12c215d60ba83b08a93129c1b7847d0b1248ba265c0c300da) (q (ReplayFast.packedGroup 6 0x7d60048029170242045bc8af1161207645b7806b024e13ac0608ad7067e07d45c7926b170e2494599837705ce26d40a242e797022c240f7892f12860194a2381d521f62c7a0fac00900522e040f7802f16c6049c2758651028a0f1c5f28b3313e2315c5c387850d49076631e8a1b02ea25845c38b33277a2e3a0a2cdb30f06296a027c127001250748848b450b7217545aa8a9b244500ee035883c805f42042758633005e02648268bbe805f00248ba887909d618cc309864b0c3204640128b8f163e00bc42683a507922ccc2b38fd0805f18cc275935d0b2a11d400491750c2615e43588b6f163e21e45bc864b0c3204640128b8f00522e0451b81270ece21043b990d1170e231c0a2878525be215458485a113de27b44f883eb0b9a084c4d58dab123a34041c0850b0daa07d43e4826f03b100a601484eb0076013c017872f1012200c39885e30ba62794173832705ca0ec409791f5087e2fc41408e42876332b4404873119b6174c2f1880321ba0f841d886fd241e21bc2529062876332b437587b306de04dc23f8407240e4b14439432799b61fca173c02f00521cc4027803b13ca202466d85e30e52200c39782e705ca001433b92dd078a4fea173c5d30bc62c6c96e93fb025e00941e2402f809e00ec0148127001213ac56b802f0b9e17441698b6f168a2f543f882e5195a0b8c58f836f161242042c2858908fe3dcc9b7897f28361d9c43c8b870e8a008459988c706764c1c11592190f0603146b794ef1ac1055617392a081ab0774993402fa10200245aa804f007613ac0178589184a1fcc65682e305fa186c2a485f4805f3d9c840800916aa013c56b803b005200bc399872d0bea18f40ba85490b2a0ec47b9852b23c100be840804f007600a406a802f0bea286c3a2402f80122d540278ad71612420401d85b900521cac26d85e1170e16548508b6f0c3a390c017884316c6270c172860f0616110459940d580122d540279081007616e401491f922ea47d43a284db0b2a0ad4172802e809f00ec2f590810076179400485eb0baa2a6c2f485b90052013c06a815503ff0f24010884c82ab00a4004803b0b7217ac2ea85e90bca2a6c275804f01aa1cb406081550d8e1fcc1728cad0b2a119c8254155971e231c4bf884b074a0efc2448b1e81ab2d145aa8af10e8a49ac8fc8c5728361f7419383cf077e0d4c1718a110956078a027c0c1001218743228e431ee613d4578874524d6315c5c788851666013c58480af85c632ca027c3e3009d00ee0148009007602bc06a80c11fc62d8c0aa8b091b3244242c98b6f0c8a390c7b9901917aa1fc40ff84f515e21d1493591f918ae1f545c78b330dfa0ce40f283c689eb0da4939415589962f6206ac03b0052002406a8b5505a616cc0aa82e323d61fca0aac0290076002406a8b5505a602bc0aa922e85a71b9c27a41558076002406a8b551b6a305c0c68d4517a90356004803b15ae02bc01484eb0b3203546968e790c7a286c0ba8733170e2ccc578834505823d9c5848155163e15e41eb8d6316c624f44ad89ef05a60e947b983d1085e15cc43c903e85a7002401d80af0c7a05d4321912310f22f7c5c74155877e152206ac9030b32002401d8ad709d602bc58f857916c60354584802f02aa2ccca578a9b0cbe04145c7415597e2017c0aa402f80122c2458f859915ae18f454d94af166615d457882d3005e055643c81548aeb1664004863d153652bc5998da30aaf477c5c740d5801200ec27580af0af22d8c58f85750b322b5c01482e30dd2155c30e86451c8618f47b98b6f15364024638899d13de518406a832d069e2ccc0d08c690d462e3c9358ab28aaf155c91d92350316300a2abc2e300521ba406a83350fe652442c8432580fe164206ac009007602bc275857905c600a437480d50aae0c940c58cdb01de26ea2abc2e30aad03561718661246a0cd419880d5069e2cca2bcc63320fd15d6004803b15ae033c7b38b088aaf1fcc36586c9291903560c38757027e050c03480d482b31b1c36140afa10200ee01484eb0e5e1cc4394803b015e05644f28f6a82b3336c0ac89e50fe632b4253836f08fe08120acc80f10f2336ca5f89e50aae03fc8f4804302b2507c9d58ad916162cd45a387f3175a242c06785c3195a12146cb891306de2d94325847f0c19155e4f293fb101e21e466d8557052a2eb427f8b348aaf279466d9333025e0b9433b83b30b3a0c2c04d8e990fd2420a097c043297e000c09787f915b22d1c95385c3234d04be5688aeb16062cfc9488bf2815f00a43978731009a00ec40788b50966018c66d855713ca13ac308800511421ca443c812f0ece1fcc656913d0dd60dbc23f8f7326de162c057412f80863c9402684b300c6001400184eb1dda27bc4f8893d1a021604097878314b61d6c7218990825f10b4093812f0f8e2b3c2b48ac88aaf27943f99279245d00ee0148805163600ea27ad2790fe504be0978b6d16a608cc5988b430b7652ba097c12f16722cec59f8ae3164a2cf49f785751cb904be0938073025e2d345a58b2715ca3e642fc86ba885b15e4580412f8b86033c0978b2b165235bc2ba9008825f358c49f8d011ade363c5744073960604bc5a7403b86da0d541b38029100a0cdc39487310e5e049c27593fb03b601cc3fc8ad115d62c0c5968b3f007e0beca5f80cf0b86) (ReplayFast.packedGroup 6 0x7445a2873d00963b5441d899d134a243c49e88e304760b9458f83d71a4638da11dc30f0fe602cc2c38101245e031489386870b61074672181e123ea210c32285d1078e13bc2bf858b05021d0c3f9823f00fe0744144823d047613a211fc5d108de096c11f8eaa850332b424c836e84d30024840804f00be0114599815316de086c56b81a102ea1ee4007802f16c613ac426936f01320e941348b4509023f9c2978b55153634b44c1855d0ade0b8c1a881f10d4e0cbc4ce80c518e24022134c05f21022134004821b15ae013c0228b3302a62dbc0ba87b9001e00bc5b180291702049c25a85c90e7a012c122899d133e36ac68082690dba42dc0f282b104860c0412342698012013c0178b6302a62dbc0ba908100be0114599821b15ae1724122899b123a026458f884d079e0e9400784eb0f06484c3af9179244e092c8f18b088437420402f91f50012054c5b7800f005e2d8c0148b81024e49d45aa81d9283a2d148ce898912e221a462d41d98182390c42184f480bf054c027800f2102086c1b1805f114e076210dc7670012054c5b78175001e2de4840802f16c600a45c081271666086c060836924ea46845aa8a9b1c8650745a28b990ad2123c8ce898918e22744680899d098a42cc6b68a550d4d086e84093d500122ccc13484b502a6003c840802f16c60a0423e8481195a3dcc3e280090f72084c10d8b0906a212ec185428189761652134c00915ae1d9c0a98b6f02ea1ee40078b79210200bc5b18029024e2d1439e804b1daa15a4122899d133e26ac68087c71ada1e0c1588b1b177e1dec0618ba50ece11d488b920d0daa372c6229500848b15a486a4153809e0414840404f82ea1ee40079081001200bc5b180291702049c5c7878504d218f40278b3302a612d44ff873d16aa31842e792750b1a18fc56b804b0502213418183071512091414e8a4e850314ac7b9806d03c251841408b0904860cec0f2928a82a7002484082690c7a13ac5a285e1050a1de42c6847d02a50a1631e936f0902432a134c7b9210209a40048b6f171e003c5bc908100522e041e48285043249d45a28ea716a90a1684083c9001200a45c08b8f16f21e140ba802f16c62dbc328885513de36ac506848513e23404007812709d62b5c15a884d0ece35bc5a2877911560a1402d42b5801213ac30e8645152a22ac02d8b45050b11f41b741d99f222f820bac6d3210105163c28dc4801f00245789081001e0f2402781450c3a390c131855700122dbc8408c57170e2de40178b6300522e0451b812709d61e1429e888710aa27bc4f689f11b56247c6808db3141a3fd43018f3b1612119408c811d24a62c7a0a2c0092102003c62b8b8707920514578805f109a2e3c0ec8b090632071c6bb404f8c7a05d2007c14500122bc45bc9081005e2d8c0148b81024e2ccc007804f171e0a14425884d10f21d9c15a8b87118e1e14a8d8dc5138226fc5aa8dab188e173c506948710a90ad68408285109a0b9c63f80c30b2a16442e89116850b00245c78b330fe242040178b6300522e041d283bf163e0f741428b6f18d227bc4f6893d123a511c1c0811916363efc36688c700fe3fbc173428596662e3c1df8b1f07ba0e9450d8ddb170e490456b8785058244dc1a290fe809f42040828009210249ac5c3800f166605145b78ab3009e1fc457890811f7e1b3403f859514ee0d4c56b8285074a3dcc7b0848112be35745a24285909a35dc187404f801e00240a287f115e200a45c08b0903de013c1bb86cf0d9a307a007c009166605143f88af1210200a45c0812709d61914721863d1ee60c9c9358b8715660b0415a8b091ba6075404d8285001e196215ac009210249ac5c3863d16de19147b9861d028a1fc4578802f16c600a45c084eb19662b5c0d08abf168a0f8415a8a9b0d46266c4d2891f11c6180c7b091ef02320dec65d8b1e856b42043228f730fe232cc024926b0c7a174415a43e1a10219147b987f119660124935863d0b7234b415ac2b50b1624041e3c68722550ad63228f731c861fc418791b7056a164c0ef809b08fa03a42d888650ebd0c9e00490810c7a2dbc3228f730c3a2ccc0a287f115e200bc5b18029170213ac5c788850a7a0c9c1e38ad703420d1435185b91a5a3b541d88b090fe23efc366807f01d24d7c05885b1093a062434843c7996641645848337076307bc1e3414597b20512193c99b1332247c623909f1fa22c7a173c0091666420450d88850ee607d68408a1b00122e3c0148b8109d64dbc04c814b163e0f749d2414580122bc4840802f16c600a45c08b0903de051472181f5170e49ac50d8c57171e2dbc0278b3327560f1a0fad081028a390c004802917022bc458481ef09d607645c7805f166607d43c18b1b0eb622944208bbf009e030c1bb8ec883eb0b040048b0916f242040148b81024e36cc32c89b51b561b444a189c12a36511c43c951d163d07660048029170207bc5bc87851a3226d45f2894313e20764a5c8b3283b3420400484eb02ea2fc429e887910a905160048b0915e22de4840802f16c600a45c081d916de07d41738b3318ae2e1c0a28be513e20c9c60d8b8e864f00244538a3885cf00240148b8121022de458481d916de07bc0178b6306720f1c5c7926b170e05144da892f12864104a2381d5217e2c7a0a2c00900522e0409384eb0289))) (q (q (ReplayFast.packedGroup 6 0x46546a290d282a722a45fb82d90a9648fa073c0e703a20c4c7628423042600240078029024e13ac97381ef02a624ec49f891d17ca36cc36f8783090a07cc3bb87751a4e030c0fa820f01fe22a465a91f710e21394102914c841f07d400184230626010c1f1820f0fe232b43b2836f049611f41bf820507564f0a107c1f51db6083c7cb9205231a16442f3812e841f434c18781c701361d920fac2e517fa43e486941f388460c4c3ad875f0fe21b34367824b013601fc1878a77074a07cc02183e306fe000c12e820f1f3a0e24a8b880710123a320f9c3a50ebe22a46e788710712000a0a9c1ef1c722f6c65c800307aa37ec02140e783a20c4c76284230012003c014812709d6076c9fd82c102a64b9c0f7928b0086009407f83c503e61d8c073875f0fe21b3403f87830b22164c32c852903aa14420f9c31308463b140f7928b008600941e280ff04261d9c0f98b7b135a1e0c3b287f10d9a1b3c03f8d77061e3e5c2c841f38ece108c10987f91d822b444d0856d000652fc902841e82a700249fd82c1001e108c0ed821306260744014824b043607d40a9800304f61e040f98e170a564efc876804301fe13fa10dc2130136092c9fd82c10846076c3f886cd0d9e01fc1878a77074a298c001907110120b2a0a9c009001e108c0ed8213062600a409384eb0eb607d43c1800309a2092c2118213062607d40018153058207ca0fac2e504be26ea0f9c3ab14c50746004800f005203420e2c1ef244503462f5836d018232dc06885910b2614a40e89207038a4c6a0e8c0c101a22e842f594c30b22164c294911913760b941b68cb721c607448c5816309e9074601d8649234607160b0943881a30db42f58c6301a24fec45f8dbf1cee0676026806281a30db465b85eb0182438c3dc874102f241641868a77050601542cb8e17038901561b68cb70902137488d4009801e00a400480458bd6318c02f9159185e07648844009801e47944598029024e03440228b6d16622dfc0028b1b000621e4450804307ba00240ce8aef00aa24fc5f286df03de51b4583419d91662fd470a8b5319322d0a02ad46d28c9002600788b3008a2c6c450804300522dfc00491e51662001400183dd10f20344a1084850db2015c577834500463f444f7893d28da553a011c64b206e4a8a004c00f1166011458d88a1008621e4002800300522dfc8f28b31284228cc0688b6d024e002419489ef13da27cc4fa8dab123e384436e86db03ca14ec232805715de054c0f6874d18220244062858f0342008c02a405791662fd470a93b680ab28644a384f109da3f1c02b850f0991011600780d1005201141ea91e5000a2c6c00188791142010c448939726320f743c28e0b03ca34645f289f110aa1bdc5fa946c808b003c06891e50052049c2758005163621e44508043033a1e1442b89ef127a36ac36e81e500aa01145fa946d282901165a680450fb638541aa806f8292304202ac00f1636228402184eb0052479443c819d0f0a049c42b89ef1b561b6c24286dd03ca27d447189f31c2231c449e81d100de01545948b27158e16fc9f7803520722be2037c00501a218cc2bc86730c2616e42f3903b0c9617fc705938880ab00a40078b1b1142010c43c84eb23ca06743c2885713de24f44fa88e3024e36ac36d848503a2119429d89f11a0227b448f80050006034479281f3159a2b4450380551f8e3cec1d3806e83e7003c0688b1b114200a4021887909d647940ce878510ae27bc49e89f511c6049c6d586db090a074479286dd03ca27cc7088c71000a000c0f98e15043632642df81f51676317401a421b967208662e485fe83eb16fc9c441f38f0a215c4fa88e323de068409389ef1b561b6c232853b13e638444f88d0115d6282c5738ae51e7601542df8ba7074e07cc01a41d1963622840218879000a000c8f288b317ea174c2d9946d018a4eac03a9395258e14da0cec005000603444598b2f16d606749648c690ba615e45af419d95a62dac45989f313ea384447191ef15da2fd470a8b51254a16fc4c74055824e27bc4f68dab123a1b7436d837f070214ec23282930382048c0908a19128e233c02a84ec82eb51748bc415396fe2c1c5778be7262505267058e1d03162e7a02fce150bce22cc900804f82f24dda022d391169900be14688d0801f00240178b6300522e042759081001e01145c3926b143647e462b8b8f16de2ccc328804f02963dcc10c8ad7085205245aa404f801200bc5b19081008a2e1c9358b8f14362dbc3288c57166647e443c800f009e0e941df884310822c7c0fa83dd1fa249d44f689f315ae3b5448e8e1103420e042fe86a2809f42040048045170e47e443c8c57143649ac00780291702013c060927525c64e9417192b8809f049c004802f16c642040228b8724d62e3c50d8b6f0ca247e443c802917022d144b98c571666003c56b8ed5009e054c584805f1f99054e1a894610616390c0618c7f1099017e6d5893d00122ccc0d08b8f0ca228dc0938b092572453c19d82b313e627d41f98e1111c628647dd819d086210d413788ee809f2ccc0d08b630ca228dc17282e3163e3bb458489ef13e60cec49e8e1107e63eec1664045801e4204004802f16c600a427587b902ea013c0a98b6f00be47d40228b3304362b5c0d082690c3a390c42181e128c22c2419d89c316aa) (ReplayFast.packedGroup 6 0x16cc1028c090b5d04a62e48f7d12da25c4623899f1402259a07dc8190011003e00488190ba600241aa8c19194a00a4075800f27f606bc0948b4701f64b9c3a0818f10c2218c03d922725d9063e2e98ca510f200243f787ed09d6010c462805b09460f5421d8e4d26564aa4242863500fd03ee2e98127001200a40718ad916f6329443c93fb1bba05bc2998b35278a2dc42e494790b32209c412800316ca051c07d89ef13e625bc7088f7d1eee11d493240fb808605bc36b85c927f60d5409386bf200e0fbc42c853f143203ec1ea894712d6382c24b820712e242e44cf845f1ed213b2094c00f035e4fec00485d30052038c6528879024e1fe45688b3f16d217242b481291bba05bc17d803f278a010c413882500062d742108a01133a266c4cf899912de247c6808c4704d63df47e38f4d0ede0fbc286950882534fec43c800925ce207c073c7f9167e002402188250435003e00485d3005203146528c190e5209ec55592d3115205bc02680431bc6003c3fc8ad1167e2da4596803f0b920d1469a890f12b63804019c827000500a62d88c11192216cc0c78914801f174c56c8b4716e22cd49e4803f0b920d146028009121a311c4138825000631a45b24009824e00a4007800903a200cc09494bd04b60a7411f8281168e2b645b885c906aa4b9ca5f80e700864a9c91181e51c16304470e824507aa42e464c88791c69039e70180e6847f0024094825b168e074456c829d16e2172401994bd05c6003c1aa802925ce049c9fd82b5004a2d9414994bf047e46740f28c71021a26740ed8d90852700240078129006652f41718292856b2d1ca3c93fb16e22dec51d92e70086225494d91710ba631f463c87f30e822314109842300b6142415a89dd16ca259c54a89ef13e2188c017cdab1a023464138802f216d0ad66f886310b190a76004825b16f604a45a38033297a00a4973800f024e13ac07f85e31a6209ec021889503b606bc7d689ff2862409c80a888d26b9096e0048033297a0b8c007802925ce04a40e8812709d61fe45688b3f04b60a745b480ff0bc606bc69880431d9652fc0ed89ff21de2d743259468853b4fec3fc8b3f25ce1a5c449829d004a2d747608293297e0ace7439088853b4fec3fc8b3f25ce010c54594bf05271fcc67982858d1e3e1212dc7f915a24b9c12d804304f62da42e4826f297e0a06969946c84f7178c45f8ca484df21f4134c657193228d4911425b86aa380c4548c7901cd09161768682847f2e0c5a38b5728a2488a0adc0bb01d23eda094c00f006600240948b0b23fa00a4a364129801e00cc01487f908b22c0a073c2e306aa1fcc9d491ad01ce040603f8f4522cd039e07781cd057501cea1590308067003c0ad80090066076c073831303a200a49fd92e702de0dac70a81010ff22cb45688b3f067601cc2e98c7d035e3b7c5b48025034217245ae8245133a269448788e304763e5411e80030b261a3c1728f8480e72cb419d831300e652fc07f901107c6010a080c00f0012039c0b78e1506d600a4973803302b60c4c0e88ad9166a2d1c19d810101fe06bca0f9011297d04060048b3503a22b6419d8b4701ce05bc01492e702b64fec00781db062613ac5b893c90b9204a40128b65078a0b84122881116ae2674487823b0076385c11e85930166040406285b317fe1554893938319dd08f62949019040908ee71590ed01664ff481841299dbe174c8b8403382b6039c18981d10012003c0148127084647a41b393fb25ce05bc70a812915b22dc45a3803300864a6c8b885d3047653b4340864b152a187471590ed232a40c211dc02902b6002444a929b001e010c9fd8b710ad22dec0e88ad914764b9c073812716ca27744b38a9513de27c428786231b56340473590b704e22342019c00916e2074456c8b470b92056c9fd856900524b9c0078127004a22b45b28c79297e46cca2880cf27de415c8c78033136231c40fb84630a1a13b43c1897b00f221c407d800307aa065c09088f282534b9c9fd91e90ff24f7c5688b69167e172411d94bf091e2a2c094804318e200944ce8f351d823dda11dc7f9167e47a45b48ad127be174c99980431d96086ca76864b10aa2a544f8882d2019086e3fc8b6908423b0454a415b81ce0024007815b1cd205ba0adc0e703a20024007815b062652fc0b78a7929b6010c33687f90d79056e0738009001e174ca42816e81cf0744004800f0052039c0ad81f50ff22cb4107c1a315564b9c5688a75297d07d656c8b351706068c5a381d715562d5a0adc0e703a2084c004800f0052049c0fa820f15b22cd45c1833f03de056c5ab80cf03ae0c7c5a3893f0bce2f946d993331129056e1898c890086225466f815b2691083e07387f9165a1fe40fa821303a200240078029041e322402192e703de2b44765833f19be0fac0ad8002841f002401492e7042600240078029024e083c46188ad0ff24fd4a5f8ecb1b5a4852107c20f0bce33da107c74118e507d6004800f03ea1fe49fd889310f6010c07f8b6883eb003c00481db10f20744014812715b22e0c0f78cf70b72174c2f391b31ffe2d5a0f9d2e703de0c4c7628423042607cc4da89431c720c7c0018c77297e4f0c067951083e722a497381ef0626084c6d986df0f0612145fb8871031e07cc9e187f929b107ce2e9820518ee16cc03592db01da)) (q (ReplayFast.packedGroup 6 0x2d9400288a1116e000c0218f2519522ca211fc68d16362d9211ec8b51c11086e7a68df3200d085e1f58485129d085657f94431a4907466d594a6836700140014027867647bc0138956834f10947e48e82831f15a40c0c86d12a905260448085034d049e2a885552095003e3c2845a80130024007948880cb0cfc5ed400f80122064004800f0bce049c70a816f02921cbc39a92e727f6019499991e900861e1441289dd03021afc6d694bc8303002400781490e6a4fec39792e70bce019499980430f0a0d9c3f78f1523d233dc70a812713ba1afc4f78dab0dba1b6c0f2848508924abc75c80490302149432441819822382c0c585e71c8a163497581df1ebd0196004881f0302003c0a4873503b600249fd872f25ce38540b785e7024e010c7d8818f2a3e0d1415694bd06aa3c8c381806b00ca01be0f2806e831f1fbc82d8c6301820db45438c2124410606004800f0bce086c0c0951f06da18b46004181801e052439a81db00124fec39792e71c2a05bc2f387ef024e13ac0218fb1068a0ab4a5e835500523c8c07587031cca005c035806503ca382c0d982a511ba1d7a032c7850dba26d45f2892f13e2019419481d521f6000a0a4c009001e38542f387ed10163064408833706da43c41b38149176e074424285b30b5e139c78e8861031a1abc34891950c1638aa0a4c009001e179c408836721e20db419b880b10f2306470a814906864fec4128214829352fca5e87f9029211548fb823d008505263fc8b2d297e547ca5e887902de0eb414a80ff25ce010c7659288801f0024007818e81f71fe47608b2d16ba225c0d08bce81f32bec5648b39167a262c5924033a7ea52fc81085bb05ba085a007c0091032052407d8009006608fc0268a2506aa003c3f787ed09d6408407c85e3203a203c1278a4114ee01fc70e86ed08e6162c23f818104d20cbc8b38e4f226909a6004803306aa003c0a4823f009a03ec81080f90bc64074407824f0fde290453b818100fe1fb42758e1d0dda11cc23f858b041228944288827232506063f79163030205fc197424f8d6e442207cd4bf06aa214400487ef27ea195c07c85eb1e8e32cc031844d1bc103e6a5f93f50b762894135929b001208fc0b783550fde1fb409384eb1482547c53b803f00fe38740f286ed08e611d42c4847f1efa203c4b6897512e22314614892f133e4adc2d186a703aa03e411040fb801200cc0a4823f144a0d54428800f0fde363460c82731482178c07d88c5049e10ec19780c50cc20f0c2dc80090fda049c27585870b1201fc1348473297e4084a8f816f090a168c135803f20a5093e5208009047e28941aa87ef0fda13ac2cd8eb90b1201fc2398e1d094a08244889249002e0b6c0bf84528293002440c8033029209cc43c8c190bc616e40078127049d09a632586171e49096e8868e0a849f52fc9fa92e704d240820a4c03306aa003c09380fb049e096c39b94bf27ea4b9c32b902112aa16ec638922313de07947058c1107aa216443c8cc50291096e0048825049e03ec007812710a24a6ca5f93f527f64b9c81094310f0a29ea127c0fb0066003c00485e3203a09ec0ed882527f64b9c3c2885100121fbc09394bf0e824b9c8109431147e17cc8779510846f22cc1aa8319116e10fc11b8400847f0d7c3988e5e8067002440c8032841f22dc7954033841e00cc00485eb0fde237c7b5420f806600243f785f31ed500ce007803301f652fa019c009103200ca0fac93d23e500ce12d824f047e2144007800903ea00cc2f18d31052627bc4138f93041e1fe48e34293819e24f46388e31164a2e4c594420f8bc634c471e86930b862cfa019c23f0066083a12dc8250011083e1078b70849f03eca8f4033806608fe07d94bc8067002440c8033047e1a5c1078b46806708fc32b8697001e00242dd80fb03ea083c56c8d9d18e227bc019423f801e002411f881916ad08fe00791e6841f083c3fc823d9532547a107c7f90012003c107823c80673334019423d8ff24feca8f94bf27ea4a4459f85690b8626e4638899d140220945ae420f86ce39a4051820f02dd07d60fa87f910fa21fc5b485e31a622cb20fac87903ea178c698880b166a076c39487371c2507d643c885125362dc44fc8e3511163074579872903e9086e40f8008831f207c02140e7a89240c2007c0e7047e086c00785d3031e06bc242825b18f221e411e8043049e12cc0b794bd2a3e40849fa8009024e09ac140c33f007e1724262896d188e2f0c0198eeb1eea3d52135d3fb28f215a49f9424f849e08f612d8c7910f208f410d81af01ce08fc00785d30012049c40b933302de4fec269826a84b7086c0d780e7047e0024093836704b6205c0b793fb03b60bec135cb4716f62b642998b3484b70d9c127c21b035e039c11f800f0ba6049c99680fb27f60bec05a423d8012003c11f818f090a086c073874118fa0cdc1b3881903a1039e004881f0ba6002411f800f21e61fbc0c78c4d047a30c42c6861d06d631e443c8bf525ce086c0d793fb0086014476f951f27ea039c02d8a950c62051a11ec5d31c5608f42c9423f8ba600243f784e1047e2fd446f423f801e3daa10dc00f043650647b5421ba5a622cc555800f0ba64eac0c7848503a24004394824e83a305bca5e8009024e4b9c0f786df136a250c18d882729321fe43a9418f8ba6) (ReplayFast.packedGroup 6 0x2d1c5bd871716e22b642e49479078e09a43e389c71c2220ec353861d0c96039c8769037103e3efc233917284d303fc0128767103e09a43d787b1002e33bc039903721da2fb4893803b0d1e372c8bd4269903e1d9c07f802504d209ac2e983e0878f03fc40f8783004a174c134803b1c2e0f1c1f0c5290a3e164c3ad868f0d9a01fa1e3c0ff103e1e0c012826b84d6446472a43c596e251440c08b56875b2e0c5a3819d075a0f1430e8b83033a2dec5c480ff004a1b1c02987a9103e552c72a90ed28a10eb656c80ff16e2009414d88ad0f52207c1d68989078d0f161e28b82878f4374438886f080633bc58593ef16ad0f160ce8ad9168e03fc5b8802505361ea440f83ad1312267c93e88ad191201e45ab87e516290eb60298af3007e2e245bd871701fe2dc42e49479191e25c4262848521b2079410b8d87166906760ce8177166906760ce83ad016f0f1467986cd0d9e02da1e2c81f078a3954039927a878b207c07f802504d643b4035851f1c2e1d6c9c187af19de005c0708bfe875b2d1c5c4819d17061c2c07f8b71084651e4012829b16ae46cc2dd919d131225c4262803d00c5067607f84231a1606721bdca8516710da626e8596846708cc5b64327904a51b2180c729052200e601c80a285ef0f541eb8dd510e50b2641191c8848f2dac0d58b50846b2ba40d58ae483974fcc8f381ab8cae193402180250535025e4578a6f0fda101420380170e521d8467489c9039610f4688405d96620cf45834011903220dc8f28f3d0796477c1e4835d00ba20fc5df87790ef6030c96f809708f6246c1b292750356004445592850b2a043c234823528ae49440c386730285025e061873d0096025c2ca91170906119c23480151aee16441b1805b0bea0b242288247264a0842164c169263e150478093370b6d025e76a80c310f24b2c18885950b2232b419b8363089e119c2fa81690bda150449b405d86ba0f2479e8879064e477c1e591e5106e2064711884d04ae390c04b827704a60c6410882a11daa012ca0892ad00ba4d844f78cd5074e3c44400405d9e4a0c0402e42a186ca312a04bc3c910322134721861d1c463cf443c91df23ca0f2c41b80970fe232b43ae87630f0638cc2348553002e458416482a105fe0bdc2c984530b72064c86d85d51e4a0da442a92ac86d327bc4f98dab1c221a8c182cb3d1c4a2daa04bc3c9103221343228e430c8e477c1ae8e2304ae3cf443c83270796479441b92af00b63b541b4830525964b7c68e81d5066e0dbc24185930bea025c1bd830126c227bc66a8801074f168458f43019ef20c042c7437b971e2d245c28adb15ea2c340f78bca86df206476d4097a55a017602e80bd16dd017676a861d00ba2e1c5a28b8115ae2d8c3288a9480bb20ac3fb8b77012e2d745158b3f00ba4e02182c07f0d9a1d743b18e330aa606d400b82c905420c14229436987922064426825723be3cf441b84411a3a01fc366875d0ec64584a12435d8792477c1e58f3d23ca20dc172835d06d2456c721825923fe472c22086291a390da61728f3d177e1de478a80c300b6110485f809b1a050d7640c863321a204c482690610fb10c9e8f2883717790c063c2934a85db02cc81e42e78c8e31fa170c6451c8618cc40e91d7239a505a12bc6451c8618cc40c825709b10b7643c888f18be33b2166c35d01b60cc2165c2bb0b7a02f63fb8b68808f011c1b480bd1cf90aee3fb8b4e856b0a6c3fb8b62853702443468aa716c9085e9f188ad103e31d41b39333042e179c3a08e83080e049c83141a98d9e06a210bc367115a03fc6378d4105361b8c03c4091a03e013c8ac8b5a809f2d743fd804f01223822027cb5d009e382210ac0df1ed5013e8f286971652085457f804f000a0ad2027c21715ce0d1456685eb1e8e013c61742b5808647c4001821515fe085c5738b290582221c7868b5d14460ad45af87851bee0ca44f889f51a02238ca8d87cf0eda296215ac2171032279210acb290086221c10b8ae706260ce41f18215000a099c0018acd1e6e47bca258b4a855b23e45308de484e7265c7ac8d4c847b174c987421796ba085c566939304e608f45ad4273842e2b3414e873716c2342c5af837504e62d7415680431d4e1fe45a58bf516c90ab610b8acd16ba4e4c4508e0884d343b471590311caa34e49a640418ad216ec24786a713a213140cc804111d212e210bcb5d042e2c6c704423f8f0638ba10bc0f706d638540258217047e0a44398923b0886350c14f83fe847f2d745af823f16960ad4704423f84d22d7210bce1501ee08fc30e8217055a2d2c073d0ed01ce38aa156cb5d06d609cc10b8b5f0e0a2bfc15685c91c2a21e411f8a23056a2d943128627057622b4a6d8b2916c2068484985690ed226744e08deb1ae61f0c52642bb8b321a5c5ae80431e4a25a45499444856b1fec04888a1056a010a10bcaff01ee0dac13982ad0e6231f45a594c7042e2d9400288a1116e000c02185391651085e5ae829116c21c5c39885c910f21da402980431bea1e0c3638dcb0de6085c00142b5855a2d747538b3b04e647f41b88aff0fc22ca2156cb5d16b608f42f19434853b0dd465b42738ff62cec70f8e6684d7174c8768ebb0c9108fe5ae823f04d32fd4704423f96ba08fc4598e08847f08fc5ae823d16c22d2c11f8e1516762d6c2dd85690d1a))))) (q (q (q (ReplayFast.packedGroup 6 0x40842f3805900c200bc0248af3009e2dec5c48b830e0222545b8896713de36ac2a38db31a32121458581e5182a16bc61580eb0d220b8c2a584491d563b4c2e092bf01d1009e0178af3000e013c5c18b8900c22b645c884b5286606bc5b8947913ba009a02cc02f009e01840038059096a50cc3a085d3035e23144054059805e2bcc0038b7b17222e0c0278b351bee2e2416080910e0222540308ad91476023c2a38ff500b22d5c51f900308ba0514a03849113ea145401680350b7e15ac4be88f91196047c0ca817a811f2e445c18df717120b04380889517ca36ac4f889c112ce198c3328e5d0f9e23e43b5900e80b3001c5c890210bce018456c802f15e62cd41a28b8905824efc024804f01222dec5c18701112a28ec24285af0c9621544f889f51a02238c72e87cf0eda1dac2ae85351d564d7c41380031d5e433c0a6856b00b22602017ce15005e013c03080072866174c0d78359016900be1098007009e02445bd8b8917061c0444a806115b22e4451d842306e201c45a39433035e2dc4a3c89dd12ce2a544f789f10c46187c01740718bce399a027c007009e40842f38071011e3a1439d910a811f2bcc03880071722013c81085e716f62e245c18701112a018456c8825064e1a3c58580b5067e07bc6d989b512862a5c59082e51db601fc1e14071809e4084a3f847d0af6209434c404f96f62e245c18701000e22540308ad9096a013c9fa81af0c5651fc5ab8ff10b8620946b28c12809f12d45c18061000e1a5c02785d300e201cc3a08de680e7174c97e8359104a3efc047917305aa01cc23f9019240a54340da83fb27c1023e876863105c6016a038c007096a2e0c34b804f0ba6018456c85c9171215a45bd8b9101ce18743188205090a28344d98e110d3e192c41294ec80c317ac030808f00e2237a047c0611a161fbc0684071800e0184685939310f20a7439b86ff06ea53145c884e1286220944fd947f222e1fca030c0971706001c03880611e8e21e41b085eb1722438c17180c1142229dc0ef81c311ca30447058b57011e03141ea91c713de31c42d491b325ca015408d409780e201847a383611b1a17ac003872f0e52013412788c480e301846c680710e5e4f0410a407180c2328c5b885eb25e2363437f8f4706c2001c5c88b83112a438c17180c120b2051c53b84491a92217a030caf316f6001c5c88b0b04ce2e0c0f7806120463cac5b8887911822e2468c8be513e2438c4b3406184ce175c0038b911ed61cd49df404fa2e22e22013c04f0e4a04a47518a94800f01848fb8061000e087c03085e7000e313404b8007101622b459a81f315b22e0c5858b7b17121c04013806101fe2dc4012829b15e6012403881ef08f206a4242841f0dbe0e947e189b483e7025c40f80d0812f018404b80071066531401286c70f52207c37a86f3093e126c42e815385463b7204bc097115a2cd44548b89004e001c03080ff16e2009414d8ad927921ad4a288b570b7e38542f38a6b15e601241268c19066e2c2c27f93ef076e208c4c6855d11fe238c27490c523de3d8424080b307aa0e94a718f9c812f10cc030402790f2001c6118060800f018439d8af30e5e2e0c04b8b0b03de1cd45c48b7b0dfe03fc5b88025053628ec0a98b3503b60ce4013945116ae001c030881f0e5e0342013c061103e1cbc068802683532c2c59a833903de000c9da90c8804f01842ed80270e762bcc04b8b0b02a62cd419c873517120b040ed872f170607bc37f80ff16e24f240f9878303522cd4585800321920f5c77441a9903e107c1728be3074a0ef421b81a912b629dc6d5919514e507ce56c8af3166a2c2c5c18db309a226d459088e31bf2107a013c0610e762bcc04b8b0b02a62cd419c873517120b040ed881f0e5e2e0c0f780ff16e220140f9920115b24f2410687b1004e33bc17b420d966a21c420783d51dd243220f9c0610e76025c0a9873503b6207c3978b8316f62e2437f8025053603fc068807196ae51445798b0b166a0ce40f78b711476001e56c93c900e24fbc1db86230a2626244c68561191e250c00382f482a7018439d8af30e5e2e0c04b8b0b03de03fc5b88025053622b46448b5702a6370c6278373223e2b620a9c5e700c1048e0e1820c812f0184397873b2605018640f812329b601840f981231152054c116809719023864a2a843d1d5108b60f9812311522e0c4068c3706e64e3a0a9c06101fe07cc091822d047e4f0ca1b879902a508fe09188a9199508b607f879f14de05240a9406181fe2dc45a381f316ae16ec0129451024622a437f87370e522bcc5c193552366488c4c689b103ca07bc47f87831616018459a8355182203141168cc515b108b601f8d3483e7048c3cc881f03e503b607691db217107ce0918c89033a2cd445480ff17ee429c4388cef03e20a7c5858e3b0dfe1cdc5798dcd03e5067645480ff0e521e7c70c8cfd033a08b43f68bf7214e1a242d58a66845b334c37a87e31c7608b416c419d91521e7c67e8c8110ea16ac3b0412384d2322413488ad033a2dec1d68b89168e1c5c07f8b7115b21724012829b147651445ab90ef233a488c3c18787047e26144c480790806247c4b880031616316c23b80090c0e048409188fa84d30eb407f8b71168e067456c85c928f200940ed93c9078a03fc0ce93c903b62cd41d686d71712) (q (ReplayFast.packedGroup 6 0x2c2c0f9872f01a2179c6618afd161a001457b8f931fee3a6a0f9c1ed160e063c56e8b030e722c2c5808af903522b0c57d842d1f32174c32585b11a8a42c20f6c8b306022c2a0d9c6c7160221e4118887d1f9e2c320c7c18f03e606cc70a8afa8367063c84c818f03da07ac6ac81a915862c0457e85bf03ee15a439c8b0b2a522be40d086a71332311c4508b0d1d3606ca0f6c18f03da014c58641f783d6063c43c8c83046107b60c781ed03e70a4458341ed90a207ac0c787310f724bf20c7c18f160207ae39c804e83d34794585418fa97a06a45618bf515fa16fc34b8d5911662c1c58291e515f206340d08e15031e2bea0ebcc53297906a60d482671ed6017ca5e41a99606326c2f5910903b20c8a0c6caf90462013c07f887f161905ee28288250d8e44c42ca8d9508ce0a9c00b417590f2223c559888518be0b748df8cb11c8609e413f82e70c8e05ec012818d11ae1e640ba910708e234f20c6c1f1279a2faa0bdd1d321d5057643c91f91bb6317a0a7d3d1221d051e0fb83df063505162b1869b06f210c2094c1d716e9047ea90908a81cb22a427280e50f4d046e2308b4e82071cbc7c385db094222a423c40eda2d233ba05ac4a9065616da04bc043005e4d8203ccb2b27b23f42037c079115a0d6c16484bd194e15647ab406182ba06ea027c007116a17c45188006805f111c4628f86804f1e340f58cde800f001c027802700c2179c0d187350685001e027802700c22d1c03785d315560d0c39b8b4700de009c5558af3009e2c2c0178b8303de018456c833f168e01bc07385d3000e2e4459a80b5197218ec49f825517ca0ea2037c04f161600bc5c1806115b22d5c03781d715e501be027802700c2001c73487370686178c336404f804e013c13d8b70809f009c0308ad9009e16e42e49157168d013e34b802f1706001c0138061009e21e49ec910525e230dc0d1835b0ba61bfc8d992a7012e26245f2806f0dbd025e2cf8b56809f1a5c0178b83004e018456c8b7b000e025c5ab85d325e22cd49e4835915e61c1c1a2804f168e040c01f81e501da26cc4da8cf1125e041c11080b306aa075497c40ed80c22b642e98697000e009c978835915e6013c59a8345005e2e0c5bd870727922e4436f84850b5e192c0768fd110d62c82027c5d3009d040e04b8b570ba61a5c003802725e20d640818147005e0c9a081c06115b2009c04b8b570ba64bc459a8697000e0d645798345279200bc5c8825b01db27bc4f9890f1c2239ec11d4097805e2e0c04b85e7000e2e442cc91b30206079407641039822382c1ea88fc81db00bc5c18b7b012e179c5a38705000e2e4432b9222812f001c5c886570b3200bc5c18027012e266466091572365025e0308ad9004e4bc459a8697000e0d645798345005e2e0c5bd870727922e4432b85990d4618740278b47236600fc660890d12da041c1768fc0809f455c013402f804e00bc5128b0a805f009c3948313183a009c61e872900c2001c1a185d30cd9009e0038027253647a494c402780c2001c013802f0ba6013c39892bb25a230cc5d181af1e8236d460b80a50d5a1642027c02f0ba6009c03080070092013c06881af012e02d2068c4931b6a36f439786ae812f174c00381af261d013e0308027005e025c014c35b0092013c0d785d305c6336c01480eb1e7e03440768fa7065503b62e980eb01a216bc17191bd06b631f461593bb1b02005c0748efd08fe4adc903806d04fa5002068d2471e66382a04bc02f004e0184024804f035e2dc45a3947917123c1457985d315b2001c5c88b0b06ce31f4048848505020b4a048c5af0b660634076404f91d6124a017c02f23d22e240278f0515e6001c5ab802700c22b6459a83450122279452082e306aa29dc53580b300fe2d1c70e803f0b8607946d08927125a311c6788103018a0cbc1ea8825238d02460178b57004e1b1c6e58007283e2c2c59a8b9100c22b640018d63127a27bc8198685238e409c325857b104a44c40aa807e809f00bc2f190f3004d00be5ab802700c22b645b885bf005e2bcc398804f19060dc4038804b01222c2c0678097076636a46e5409796161cc40038b9100064d24666894f13de121449e90790d8e4442048c3710e62110a027c061000e2314881866c805f001c9538027171201845bd8213005e2314219954a805f084c00392a716e22d5c013806115b22e4401787830d8e013c41289e516160cfc0678059164204ac16385051a721d9412e8bb480b3279c7aa404f804e001c5c88b57254e00bc3638b890f161e343c1821300c22b645b885bf16f628ec048868b009e2c2c1ad8a6b168e51e402c8b67201212140628d8325e6244403f808f8a0213cc2c140598e3226246388d01133a053c3b68ffa809f2d5c00380910d8e084c0308ad916e216fc9538b910626033c8d38d97104e0f547318cbe805f018456c802f1616033c5b885bf130e001c42a8b90805f2e245bd871900c22b645b885bf000e2e440138a3b06b629ac5a39479005e2154a3c8b8916f61c6456c89ef12de3df490d8475090a297c1fa402f8b7e0244667845d126627cc15e82b71c22053a013cb8900c22b645bd8007172228ec5c188950e02013c048802f15e601640138b5720061aac4f781ed03de07a46d58b0b280e1244651802d16e216fc01a402780b247a40038b91004e) (ReplayFast.packedGroup 6 0x10a0fbc7a316790616328829d1ea5059e59393ef158d04ae56093ef15c902fe0e58ef51699029e0f5829d0c42112c4cd80508117174c0da85930906119c10240518d3e1a8c2b48c6c8017209c3f88268800b02fc005808b104e3ef4095823b014e04cc93d879b02ce0014307918a800b010c0288127000a183c0fb8889118a326a0b3c00b104e3ef4095823b026649ec02180a7017e014409381850b2a16442f185e7090601ac00281f7111104ae413800b011609aa05fc00b0116209c0288fbd0256059c05f812d043d02fe2e98ebb00ce01a4366847d08d2119c10293830b6616bc1cc80bf24423c7c07085590d21087e413825c82cf04ac4138fbd0016022c0b3806d036a087c135c23b04bb0bcc3aa82c68477209c1728eda843f209c0538edb0d9a13ec9e341678116174c09583bb04b2209c1cd839f0fe20bcc9a18bc908da12da095c00b0e8e372a005c2e5001503ce29689ea81b3209c11d40ab8b1a3af4296821e8017022c73188271db6002c19280050bce178c2e985b90116398c4138edb0016061413589bb0d8e02ac0958007177603ea005c08b104e09ac1ce8e6313761b1c76d80ab0256097412c81671c86462c03680070a5203cc00582a7016206d42c980d90b72179c07d808b17750a9e0458e63104e3e12079c08b1cc602ac12c882704d60e740b3806d1db60144043869901e602c2135c0ab104e022c7318edb04b2029c1c890d28257097412c88270256500c8e080170aa241ac54e83971db502ae0458e63104e02ac1728edb014e0e8a055c26b015609f6296851f0ebd02ae045882704d61c24055426b904e0ada055c08b104e183c036408b904e01440558393072a061c76d826b0272029c09682a701160adc15a827d177e19144f189ca856b209c055839504d60e4c76d80a700a2061c153808b056e04b409c82b513c603fc32484f7235e1d7a15bc5910b2a179c90642b5854e014441380ab072a0e4c76d826b0272029c096818701160e2c15a875f235e46d403642b58a0e3f2c28f8594854f209c055839304d63b6c053838b0b3509ae4138fbc83cf13ac30040f3836a03cc2f5906d030906d62e98ea08157209c1728edb01560ecc34c859a8157209c1728edb00a23ef46e586990162062c055808b036a09641c490d2836b209c74c875f235e43e2045d27b011502ae41387591d3243e428f851d0b290146175805110523b6c4468fbf135d01be003951f297e079c8104051854e001c028882300de103417581b506be0cbc8978eb123fa03fc76d826b0156036c0528cbb056a0aa42c842b582ce19242948593055316e407dd3f52a3e52fc97380fb20410a9e028827d91420f020dac05110460bac75a946c830b17ac362405180a20014003417f82fe06d2028c18500a109ae17588271db63ef4074405184d6014441581eb00864c3413e89dd1f624fd446286211e8e54440d082a7297e16fc351899d133231c4623906722764b22153c051105609f411e429d923e0a6e31082818012180213ec05110560d54972827d222909fe87c930a84fb209c1758edb04d60144367869928da33cc815868b095e43e413e803717a21e6c27b85710ab509f61758c91071602c2135c051105628940c288c52132209c4f240519dce328c3fc882b008607ac1758b2d10fe21ac13d8b7716ea010c8fe80510be606bc568939f297d09a6366874f025a0e82133c003163d096e0218b8e844b1c8c112424f81824b8a11fc2c1113a172c0d08cd11ec20e9453287d10d521d9c30e884c84630f0441f823084772134118c8d518f508b68708cee844f229c3d48d3284031b1c100866b249244e486380bb01d6490c92a421f8a3e1d6a106c3b9103a229c1fe8d4110e22f5c86f420b84e20b0a0fbc3b305ca0c3c185836303c507ce36786cd0eb215442a790171d3107b632382e083d70ad45ae41e990920c920ebcc29090e123c5e085a70f0e2972063cf5507e6031c47d409584ba096404a801709ee140455641b387f2089a0c2c3f718ca11140c28bba83530d3c171924908a63cfc0bf8910834f321c192404781ea17a4023941c831f1fdc5814137826e2c0a0c6c6c7103e069a09bc1270fee2c22093d4bd024e2a9c58641278e722c2c4598b07009e2c04428812728b2221c0f480050365049e39c8b0b0c66206c09385e728d6120426b41278e722c2c4598b07009e049c0d480e703e5049e581818d15f6063c56e81ed160e075c57c8137024e06a456185d3083606bc58087391aba3e64585895f0c9648bc8f788190d8e39cc253933f1f2506360c7872f03d622cc0c641eb83521ad409b41d783ae04de0f5818f026e07dc39c8b0b1142082a0fbc137024e101c4de41b395f22c340c78add03522b0c57b8f93253e395a09bc73916162c340d981371ab22c040c78add03522b0c00281f322422be47c9929f1dd907ce3dc818f0352479421641b3831e2c1c4598729031b00e45854137826e2c1c459872903662c2a09bcb01110e2c34093820d1616205c0c6887923b9049e0f68b0703e621e40c6820d1616013c0fb8b01110e2c3440b81370552049c686420d90f6224c58680ff160107de0f9818d03da2c1c585804f21ca2c044438b0c83e707cc0f4c73903d105ee736817a83af0d9c2e981d683e707ac0f68b07031e2b7457c82c1035201245618b010e72))) (q (ReplayFast.packedGroup 6 0x506007814102c22db20a0c00f16d205040218215169a00140018b2b07ba27e4102807915d20d1451387b905823c8412a94b10a8a394c9648a1911f209744ad89c1029a20845308de50aca29ac59e425d842a003c0a089f9008600140018b2b07ba2d3412a88590396001c79287b92592192c1948783040a03dc49e8efb0fb5095603c800f1e422cac57480050006050402182c1042a2d341ee89f9040a0d1407b89ef13ea24a449e88e30fb610bc1d285c11ae2075410e81e51822387412280a4842b0014001800f1656050402183dd13f2081403c8ae9068a289c5b4821516d61c1c6fb825516da3de4160913713de27c44fa8dab1a02238c506951b0f9e10d40a68a610a6a065447c4255801e22cc02785db1e45085600780050006050403c820501ee028c35a83db042a16b40f285d318f2022c6bd88c510321a6210ac00f0146050403c8c7922ba27920a0c00f028104061718a7702023eda03cc00f042a01e2111c00f17ea174c76f421597ea4fd203cc00f00f2058645993f480f3003c03c8141a7e6059203cc079000a000c021800f16560f744fc92c913de36ac7bc814123fa0c120a0c079001e2d3410280f7000a2e6c3ed893d13de050402189f92591050610280f7000a003c5a687db128223dc0938165017e385459e407980a6003c5a6820501ee001400180430282001c0e5807913de24f43ed8a2520d105060078b4d008600140018b2b07ba27e4398820501ee1b1c40c82150282130c20c87db015a24f44f7903306523f440f587831992192c37a849b03f64dd40c8861502c206ea10ac8190cfe1b1c459800f169a010c4fc8731040a03dc59580050006012c1a082230fb624f44f78329042a1fca111c73106be0ffa10ac6c7000a1e0c664811f1e0108160078acf0446342c0078255042a2b3c11194c511662cac002800316d6081402189f907ba3de496489ef1b560c1212ac22317ea085211dc81711420882111c215001e2b3c02fcc2f2a8e017a110cd0f249d085610a8006843f36342f5800f000a018c0608a11009a17048d28368842b003c9f94205801e2b3c4509393114222cc36b920083eb3e645ba41af8f0a42ea065c2c1000a000c3fd91ef14ae0f541ee83a50756382c12d8d71000e048c155947a809f22cc97388b3009a003c51480050006001c0278c791152010c065832701ff1fe45968b6915d62b4421092928197013c63c88a9001e032c093404f8b32003c1aa8127014e032a007c00501fe013c415800f10f208140ed8c3d14f211542f18b2f15c22c94407833706da0d540938f9317b641dc49f80e717ca18ec8b7848504a904262478c96801f0014001804f01fe010c2f1800f187a22fc53c880b101e0cdc13d836d024e3e4c0848055127a27bc72b864b026a1fe471e4055800a000c09390511eaa3e049c5400f80aa003c027882b1c2a06bca5f400f80aa178c0028e150d3a0014001804f105603fc02185e300aa43cc7d88e15204207ac0b785c328421fe40078b7482df0f7481989ef18e220ac81091452761015602794b5043e07d402a8d29035e0014001804f105603fc02183dd0442088c0f5821506aa0b8c06f8a4114ee01fc70e81e523ce40cc4f7816f2042547c494913e842b088c0f58005000603fc027804303ea087c11083dd00aa06bc415812723ce40cc4f782150526547a111c00500aa178c34e41f5809e52d402a804f105605bc002804f0bc60cdc408874110560ce41a2812701be547a02ac5e3009e20ac00281f51f621f5c19c8345024e547c1718a11196603048d2828300aa165a0fac04f105603fc02181f514d63ec4002800327f608861d583dd0fae1fe41608b75085e3b2c9d041f583ea087e9d7804e83eb03fc0028355024e0db4001804f1056010c10f91e70ff205bc0fa8b2c843f00140018355024e013c41580ff0086512c7d888cd0fad07d63fc88cd15a207d44ad4109917e31e453c8e2d187a013c4158313021218ec7b58255090a4b9c415800500061fe40b79021267a2cb2065c31301963dac9d540cb93f2010c1898f6b11660014a25831301ce1874a8f87b9000a000c1f580cb16562c9457085c90e2607bc032803f19be24fc4a087910f1e323c7088221044644a454040cb9166001c00280031f2a4fd2053c31301fe032c05b8ae5014e0b5c07240a7862602dc0538197a3ca52fa053c313016e032c57280a727262284a5f40a796a603fc5a68b27167200941898acb0b92029c0b2caa7000d029e44f81cb014d02de40f80ff004a001464480e5032e2fd405b80e70076022c70b81650c92147c34786990d9a45ea05bcbf5016d04262e9859121da042407340cb8196192c10980ff06260014001881f27c632d40cb8233169a2c9c0e5889f14a6087c00340cb842603fc18980050006207c06580e5032e2d345938b53113e294c821821f874a22849eb41978ba6039440f8741198631f405b808b28761a62072c81f01fe001465a88a90f32039478388710ba633bc152829f241a1f9c75d8d268197207c0f78213000a000c01281eb01fe0c4c21191e5115a05dc644800715962ce44e98b4d084e0cfc01f80cb032e1ee43cc920f10e252941ea8531209e24fc6478be50446088413682c51ff21b720cbcb4d1f722d4c7bb829d1335032e0cb80cb07d2048418f893d11e5081607f804f10fe) (q (ReplayFast.packedGroup 6 0x1440f2861d048a382c1928fa300fe00dc81d917710063c0c15b40579636228402188b32842015c5a9874d0b7e2fba065c8190c963c9c7f08699214102b63c292ff13de27cc0e88e11015901be00280030086009c03c800f024e3e4c3d192c913de27c44f989f5127a340470888e30b022a343c2870b00de1e74056c219159501be03c800f000a000c0d5865b0cba1bdc9488a1f15963cec08d4061800a000c0278b1b1142010c43c88b3008a009c03c800f1b82049c9d58f9300c61e8c03a8235046606bc123404f804e003c02789f903b6536c072404f809e0184022802700de02b406580e5a6060392065c0ad000e01e401281eb0c42003c0e58027000a000c07d80cb194a049c07c8db71eba029a07dc079165e2bb45a08b7f03ea2b4a065c5b900f218840658b2716723e7c5a98abf15c9032e03c8621001e072c01380fb16862b245928ae31c0a01447f580ca81f701e43108f5d1e162cc40d09420815b001c012800f004e0dac154880e80df001c007804f039601840028003008a009c03c804301f60dac76f8e3511123ec4a5f85b925fe4084093816f13e607ac708874d1516263a027c061004e31e4619836b009e1d02030c007008a009c007887900c22314056806f0446013a037c00710f2018400788c5008a03ec0568edf0b7201ba07dc007001e072c013804500c60c9c05bc0ff000d018e02180051f264eac03140559b5e0152056c043000a009c007833706d60d540278f930396018ea82805480c321e40038045004e01e40078005000600940f588a900c20dac1aa80b701f236dc82181cb1b2216ec9d6899c80c322a40138061015a174c03140ad903e0014408874103c2077405585930b223fc42948e17262d02ae17f8f8480c7009402280270b72001c00780fa80c3001c0128045004e003c03085b90ba603ea030c8a9103e00940228027001e001408180610186018c6b88309016e1fc465680ad0026034469c80aa81a34b3493d40638186207c012800525b60bf41e98edb21ee09e426c807e808b003c002836d008a207c0318cb70bd6030466288a101a2013411c810386224b6c0b140d1818217ac1b68cb7001e018c002817909ba416418691a50b2d017e0cf87b6808b009c02f804506da003c2f58ede80bf003c068805f043d03461b680d1020639dc7b54103804e003c462920081a3009c0224039800a000c125815301360dfc92a83a5195a0c22019c5af070a16ca013c027007222cc0028bf50ba6037c35a82550d8e20647b387f3245e1bb417440278072003c00287fb020600e401382e3006629043638819137500ce00280de804f0014019803901a22b9401380df1595009e593807911662d4c44f80050006049c19c83dd004e0b04139885123de433c4ad895912ae24a449e891d188e4cc47aa8bb90a8a1b1c0f2878314321bd448b89310e5e0e3459c81bf2265046e19d81a1113e53540d68e0681a300e484c88a1008643cc2dc8731116600cc03c800501be38541a080d10c963c9c40d86330d8e26ec8988cac81a3012c3988b2700f22d4c44f8005000617fc4cc8c471dd6216c0938783143900e6019800723ce046c39880d106aa00e407685d318f227942d7886324b900e601c800f047a034608d87310dfe00e4068800f028223146e681db000e0bec9fd40ff80860014001800f01fd0506068811b0e6201340078063023605044028d0e8283046c39885d30122207c169411b98a200e408a86c705d23ad208ac00f118a30ca01cc00705221ca4512803881a3551c39780d10d6a06746dd40d1aa8e001c70a8a6b086603441aa8294820708ec12d403381a200cc0128043001e27e400280df00f206ac2cc80030d8e20947b381550fe6049c72b8cad13de27cc49e8e110b02014c30e86331abe231421981f680a71414412892302f500ce068800f000a04540198879044227e2019c103024e07ac00280df00f206ac2cc800300662c6c45080431f2633344f789ed13e227cc49e8c71123e3404708858102364fbc7e38ac7140e014c3d185bb1ed2199c53f8a6c80a707ac081812700f200140018ccd13de31c49f789f511c624f436380df1c2a1cbc9d58f290aed00ce08a8103000a037c2cc800f000e00cc0298295044100ce081800501be166400788c5213210cc01941158206001406f8599001e207c40c88c5213210cc09741038d8e001406f8599001e000c1718a4126a626ec75a8819008603fc00340df81be1302068c19d014501e6007800500062cac10280f700f22ba40a0816116da03445a68355024e1f6c49e895b119a001c553814106aa049c007816116da00140018b2b00f22ba410280f701a22d343ed893d12b6233400389ef1736010c4fc8eeb17724b24792878310321b1c8ba8115100e135a068c16101a221e458d81da81a30014001814106aa049c007807915d22cac0b08b6d0ff6034412d810316d6294c1d5816482071fec068825b0282003c10280f700f20124081835501160be475a40d182820d54093800f00f22ba4595816116da08141a280d116d646a494540d182820d540938215000e003c0028161040a03dc03c8049000603441ed85ad03ca09562e986c71af620649a24215800a000c007807915d22cac0b08b6d058208141a2944b1e3505860078160833b22cc0038355060105368fb819d009d) (ReplayFast.packedGroup 6 0x27cc4b78d011c22157c7ef8a48805f01c402b80730086508400791e9005e2b3c4438785000e025c0c281ea816f27b4053c91f050100be01582130dae015c01184b5001e1d04684402b801e47a41b38023096a00bc0158f9f19ee12cc40894bf2a3e030408b81b5009a08e490382a0812f438ca8f402b805e01cc02180572842003c8f48023005607ac71090e3000e2a2c567402b8dae00bc03980b70086015ca10800f23d2008c0158879116e24e42dd93f4805701cc02180572842003c8f480231e5633dc56785b9110e00aa039c02300ae508400791e906ce00940f588ad02ee4ccc0388c79159e3e7c00381cb112618847ae402f81ee1b5c00791e906ce008c25a809700e622b463a80a718f2049c572810d05c6100c11791bd005d01ce04b86d700ae003c1b38023096a01c4a5f8c7d0e82003c36b809701ee010c03894bf00ae47a494d8007016e008c25a93f5017e01cc0f58621017102fe07b86d700ae008c25a80e70c3a02e654a93fa816f003c8f48367016e388445b8c791e4902de325800f23d20d9c0028007039631f409a89dc812f03dc00791e906ce008c00280030b32170c24780b70086025c1ea83eb024e0b8c705832f03ca03142d28c7113de02fc00381cb00ae003c8f4929b0086008c49c8b6d0172032e3829222817f003c8f48237010502e602b9215000d02de01185c3001e47a42cc8071000e072c68b8985004a07ac48f829b0147003c8f4807127e9025e01185c30b32015c00791e9012e2db4051939f127207ac0e580ad9c42001a051c85100ae003c8f48078812f214402b800f23d2008c64c807990f22ea203ac327024d015e0078367014622cc973800f155622cca5f8057001e36fc2dc8c1d0dfe47a445980071556072c1b380a3004612d456f88c11c6a01d40938101048a079491140758046003c55591e9116612d456f88c11c6a0014189812e80af003c1b380a3004612d456f88c11c6a307455591e9059e049c02b807515a204a45754057801e008c25a8adf155647a460e88c11c6a0b3c09383670146015a03ac8b30ff2001a037c0bf159d019643c800f23ca177c94d4063845a089a01dc227000d00be007835b065e05fc6ff4023801e00ec03181a30bce01bc0218075005e38548f484b322024a6c024802300f202b47058c91012e03ac10190370e9a0192056c2e31c2a003c88080490bce33dc924843b225612742a5859b182a3b4c75592bf0149025e007878506ce31f437f8e0b192207940758203206e192c8c24079801e179c25981a3005e4b9a032c6910112152c0918ed3256d008e00781a3005e179c25980072762010c0028003024e0fac00781a30bce12cc8f491012a3e001c94d8e1500461f5c3c288d88047010c0028003024e0fac00781a306ce31f437f85e7096647a4880951f2536385457781ef00ca24fc49e8be513de1b7c04b8485004500be00788eb1f0e22dc0174075a97e01c68f2800e80df003c0cb8c89001d00ee007803b00de47a459e406f8bce003c1b3800f101e314c46193f480771664007869700760d6c03181a30bce29ac6168c2b278a21e4021807503d601c403780dc80e3166400785e706b601c453593c518560b8c0d18101048a070c0e492b71ae201ac21d832f01de38cc13e8e4480eb003c2f3835b000a01c45358c2b05c6204487181350202052476c8245038610ec6b8406f800e06143c292e680c7018c007403b8b32003c01d820f2042003c68485eb0e7642b406084dd0b2500ee007806f007647942f3800f0346049c99980070d2e001400180432536547c067881500b100ee093806f000a000c0d5800f0ff62b8c01d8ac9019e0cfc03a81eb2012368c4c6825b128622b45ee831f07aa07bc7418b4080eb003c0028003004a3884040800710fa0162037c00f06e201c4031cb3f0ff201868f2800680af029c5a8405580760154565403b8b7600ea02ac5c91671011601281ea807716fc5644037a3122cb2013cd0510b1003e02b8027006e011470a803b00c2011401b8e15275600ec013800f000a22cc58d88791142010c7c980552591018603c800f000a001c0e58061004a07ac8fb862103b636dc821806313260a02031c12700f20014001893d18e22a3409593ef1c722b1a030c00f039627e4031403b806e179c70a8045004e003c002800300ae013c01d88b3029a001c02189f9016e209476d868f064a1a648e085930eee51bc03789ef127a0184973406f8e6a00140018eed1cb2192c3c180b9206d01863fc94fc80af00dc70a8027001e0d54a36930310324b9201dc045006e179c0278e150076207c40c8825016d013e6568e7109320e1460a403b806e179c34781e91c2a003c76d86990b2629dc02780570076105c01282d50229015e00291a321a5013e0028127008a00dc70a93ab0092179c0138079001e2c6c3198879114220140f580431f2611e4328936300ea121497f83b113de2bbc5758dab141900de0228027009e22cc40c803717ea1a3c3a0946d011631f4a1d807e806f00140278b1b1142010c43c8819116601140138079001e01bc1718edb01964bfc4f98e11006e2cbc5a08b510b76263a01bc079004e013c030804511662c6c43c88a100de0014021836b10320b8c76d80cb25fe27bc638805713e638440258785015a2b249ce8b39167e16fc8af8f8f10be)))) (q (q (ReplayFast.packedGroup 6 0x7dc00b41f1831204fa0c3c219269e07aa0adc3bf05ca01f2090c37f070e0de40908a188113104c913808501120b8c02287b105161fcc36680e902b60cd41518d030ebe087c034851f027e213418180b081db33bc17180451c4e3b6c7df869901d202c447a85b7030e07c420688670a9e04fc0338ef6816b07c43d980ed01690886076903510ee4594842801682771b1c40f8bd88227171c44e87211002275c708800d0332044c30e856925b201147b489d911c6273461489d51a02214493f848b027629443ca82990f75006e2b485c71136377c3e387cf0572006c24682210ca612e4474822300be068428b940a84471aa428c86231499006e2b4889b0f9e0ae41388ddf0b8e131425f85171fda003435486530c9e188c00d42218ad21a9c7b4805e83a7232404b8339017d05ce44f81d281ff008c07f415d8bb205ca049c0df02b9013e2e8804e80d701ac4ed40478126011a009c5f7002504f62fb813c828717dc0a1421f8bee141a09fc5f7027d086e2fb868a83d718640f542198c2607aa098c13103d5085e31981ea842b13e40f5420f8c6e07aa104c68103d5081631781ea8407140c0f541f78cfa07aa0fac50503d507b627e81ea83b7206c0f541d3867229a20e8c7f1045503fe07f943e830316ec0c041cda46602420b7c16f0d2505760ae94a88397045c31c404f82f2013a0e4c89d0f79070e0f891b0837f178433841b581760b32089c7210769024e2f78112805b0e3c0494001800200b20d7c06b237500ee343803a835b206450141ab8d9249520d1c2eb081506767cb933a832f207c82541858fe231020bfc8a5238905ee40b91d882ef0d8c98d41759046094204ac25f012905be143807080bb017404841658c8a3f9a0b1c2f103d905864528c0e82bb48c4041414d9d8601c20a0c0c3005d000e001815c8273000c0ba413580061c72099c003153504be001853c8257000c9c2412980060e9a093c0030f95048e0018bbc823f000c73c411b800634da08bc0031565045600184e2821b000ca23410380064ae2080c003099903fe001929481f7000c95640f98006374a079c003173103ae0018aae81cf000c81740e580063b5206fc0031a5903760018376817f000c57840b980062dba056c003146d029e0018b328147000c463409780062c22048c003170d023e0018b448117000c2fa408380062d52040c00315ad01d60018b8080e7000c39e407180062de2037c0030e890196001873e80c3000c5cb40578d8e449a02ac0031a5a011c5cc404380fe010a029cb69006e1aa2021c3251072164a01dc49d0bba16ba01cc11f0de500be2c885950ba23c5a015c149242100a62758604804b000c8404023800647ec584923d1665003e839945e800f000c3d28b32800b37441758005016204e4099801708120cbc19a82090546102c00390950b61001e34885cf20e1001617581cd22860cd2001c7fb001e015c015800304b6435c10b40038072049c00791e5000e001401580df005200bc02b91e90046000c42883eb253621644f78c7100de00ec01c812700ae003c8f291e910a24a6c017800500060fac42c89f31c2227bc6388007004a07ac011862127de357ca10403b8072049c02b800f23ca47a4428929b005e001400183eb10b227cc7088007004a07ac01580df0052008c25a8b4d16a601543f54039801e479401494bf004a07ac00791e5000e028c310802f0072029c4c24039800a00ac06f8029004612d4051805500721e0c520800f06ce0b8c9a991e914ee01fc01286c71376207c345804303d6015c7479067090a031404789108073003c8f491e527ea00940f5800f23ca001c002802b01be00a43638a4105c626ec40f804300ae47a40328184804b009401184b5010200a400791e900762d34002802b01be2b3c2e180571c42001c94d802f007227dc784403b80ae003c71091e9004a4a6c01184b50102001401580df009600a41b3800300a650845a980390076049c8e080cf00b20cfc577873119c1014e01c80230ad2001401580df005212d402a8057001e38848f48025253602040178003024e3bac4f98e110d3e187401dc00500561b1c41287f302aa014c6564039805620947b3402b801e018401593b08053003c2e984b3000e00ac9d8800f0ba64ccc021836718f221e463e802f00ae008c25a80050006037c8798cdb0052049c045809107d63bac06182d30dd6129c37689ed0fde01fc48e803903a6077c03680f304fa3fcc3af402f801e0d9c002864b005e00ec2e98c7d206e4ccc021865103d604d441282d28077192c015800f23d2072c123803b00e100be325802b001e47a41b387fb16d601cc12d88ad044e31e4017407390a201c400791e90ba612cc9fa4071801e47a40e580ad1e4900be0e580068057015c01184b50dae00ac1098741004600ac38986d700ae003c8f4836718ea31cc0418c7d008621e400381cb00e200bc7bc8a70805f008c038800f23d2020c003836718fa072c63a86d7102216e46398879008600ac3898057000a2a2c01789ef04de4d82017c02300e2123c00791e90106001c1b38c7d039620442dc8c75008600bc01582130dae015c638867500ea2fba038c00f23d2020c003836718fa072c63a88110b7231cc43c80430056008c017803f0e26015c002800316a6287c5a687850ad2215410d89ef13e2) (q (ReplayFast.packedGroup 6 0x93205bcff120aa0472014c81905ca09640d79367023200a48e140b5818202e404b809926de21347f2826700da0e9404181331d3601644f789ed13e627d4069893d18e2247470888e30636396c1bf8431085e07040cf8265023a05b203dd26b0206096ca6580b90ee6025c0538003010201ec30e8217229e194405b409f8ee6095c58d88431c860b94a0480f90c5204aa03dc097103202649b7884d04ce0e94703895912ae24746238381229e04640f681ea80d70b9485f8c250871015693b80c124d6205c172815b049e01ac525806f1ec6078a018c0b90122023c09180e50ad227146b740238f36470a001c0230006015401840478c8a022c07181a68057022c2c8400380561914023800305c60cdc50880c1015e01ec0ee859508fe036c058815f021e08a40da407b8046001c1a387f715d501b6240870e80bb028c58d40479bb6008c023805586921e92023c02300631fdc568402b8046000c17183371ee602bc1858309018601b40f0814e80471b4c00182e3066e00ac0628047142202bc141802314960cc2011c0470182000c0578a110506390c7f2808307a23dcc01880f7005603141718313042650740ee834d0b2a251423f8909013e02c406b816b027e008a023c0a700060b8c19b8081068a02fc08b80471ee601b4061830a808f0cdc00180a701020d1405f81171c860b8c02e830b016a16542c883bf0a56099c023804523c20154045405d8006029c0408345017e0cdc01580c505c601743f6833103f23e1202eca8f0005011e0538345017e096c1ee8047010601ec02e404784b6023c00180a7005603141a280bf246a01d407e8109004500ae0538003008e00ac05f83450102284406080af0bd20a0c7b98e4326e100ae19b8003014e011c06a825b022e390ca0e82e3016a030c0df806d02ca020c07180df00fe00ac10a81db0296061c051951c81ab045c72182e3016a030c036816505c6045c72180b5102e50740718f84816b0c2c9b48594808f000c171808f008e49ac091809101aa02fc08b8e4324c202d406092750be6132c2ca8083017203cc03a8475256502d6001804701aa02fc9358817008a029c1718337009603ac05a805500e6527c7c240eb8006035405f926b0246023c041811f0272079477080ea82730cdc00180e300960b8c93081171c8649ac198832d243a062c915916700e61b9419281610115038e0fc824481ab029c00182e304260d140408a11015e0a0c0f181c724c1011e053800305c60cdc023808300f6076c3f9805d017e336c8d6834501c6020202ec21703b6000c171833724ea012c09c83bf1ee601742ca80d51fe211fc0748219066207f40fb405d85c60c1c0c3805d042a01fa09cc00305c61fcc19b830b047a212c42680c308d631fc2c685cf014501ee00180a700aa030c060808100960d1405f81171c86195403d4117879e518203dc0a70006015406190d1014e000c02a80c101020d1405f82e3066e0c1c02e836f00fd01760fc807b066209040c5829f08390156171833725f20c2c14183bf1ee60f447218fe50b221654040847f068a02fc06a8e1b01d24c8409f80b0808f096c0538003066e1664011802b01e6376c08f402b85c6365c1ea83dd04ce20741df8def06160c240ab862921a1008e2cc80a7066e076c10b8023018603040408345017e00ac023818721a207b47b940478186085c0ed83bf281a0814425823d00da148423f9263043100ae060821703b6022c0808ff1030e07aca0689790131008e10b81db0b32000c1718337061601ac2c88595077e3dcc7f8852b03d6086442381890d62437c0154003866e008c06081d324ea011c6ed824700aa09bc72185951fe2000c0c780a7012e020c133813907ae017412d825f1b2e4a14119405d831e04e401181d324ea011c04780831bb602e40538003018209bc721859508ea0154134926b0b460174091898918e234044b8899d191a09b403a40038006045a09cc02303a603041378e430b2a09cc7b9847f195a031419b830d03ba02c408c83a524ea376c02a8269048e011c04b80b90106023c1338139062a097c12d804524d60174091838104d6252a139c0c50046074c93a8047018209bc72185951fe2376c02a8269066e091c6979059109632b443c846704be063c12d8071012e020c04783170196065c03a426f879e13d2136c08f0ad2011484486a70c3a10ac2ca87671fe20bba135c569184e384484486a70c3a064c2ca810f08ea131a0c7c18f000d09a609986f7067a356212fc851066e008c12381d31bb649d40608007031e025c0998c9d13da2474133825f1a5e13d4721884b109a1dcc051425f874a3dcc72d86450232165423f8cad061a07740584247877e1bea0d6d275008e03043cb8b1b0d8e06b40ec8246831f0cf40c741d383a62e74053415587920554426425d8f0e30fa0cdc19b149909562c885950d62147410c425188fa1252123cff10b29009e30e82170ca2009c7bb423d995a47b403f423b8fe21b3c3668d7484731fbc0f582190312338a0aac021017e0cfc0aa80811aee0a82105c569041642da11bc1ed043108d640b88b0826304c40f5423383b607aa117c6c9094e11ca102c205013108b635385fb070108863008fd50d4502d605a822084570fac133411d811e02e4056808301e6121c7b4811c8447076c0c341f78412) (ReplayFast.packedGroup 6 0x2c0458b808d16d6151406340999c86191c58d863d01461dec12b807f016e021c366858b01ca1ee440c82170c3a002400180990056032c1718bd5005212c44e78473123e079a065c63d042e086c72186471636028c05b81bb013e03c420c8013032102de36688190f363a5c883850104a6005a04cc0e516e62cf45958b4d159e2da438d91b90cbe19a44e68c29228a1e4a028c0090006005493581230c7a039440089d71c2227345e1804b042e187403580a715220144326837b0ded01ae93588170c8e390c10b82e502c605d4314807f00d603e40398211048609d474c8d03082204f201fc30f03be00fa034c6451c86058c02a40198096309491784a7195a01fc0ef80f90e5a0062033c651255500fe01f830e80ab0b947ce803f83c204aa015c64d0ca22d6200ac819002a015401f802b0d9a2f6202ac015224649dc0808819109a1dcc091800900060054891927701e620044e68c29008a015405e87f7167e2d3c8ce8b7480ab20644268f1708ce3fc402a81968057448c02290d10186206401f807b0056165436684670fe6026490c80850372050c0b44015903221343b990d1018601a458d80a300ce0b8c187830b06a200546bb40679032213458d87730146376c86880c318c2019c0348009000602dc2c88595231a1ae435891171fe205a410c8dcb0246047c40089cd188e050c0428261241a1e0c3fb9380814f160458e403798d640cc5a640319f2631ac32889ef13da27cc08d890f127a247c708801d0fee0a045688b3f160600dc58c861f1f4238dc1f98431086a0de41468a18805319bc40040098006029c01482e31636206400483a5077e3dcc421884100621204056cedb0d321652036c3dd26a2344a020c0c100d900c603880ad011e00c4022926b1346024409180b90ad20224041813301e604ec03a82b3091e467406581810c4626c44c48c71052e06840cc87871a0226741568040811320641718eb5011100c640c8b1b04b600c4a6580e32736020c048808f01023d9c03a939f03da061c12a40e390320b8c1428c608063099c12d83dd103202e40188083011e3d9c64c8074806302e412d881905c649dc76d86990b2a02047f88e07025e5012004c031001218f42f0863f21a1002601480af0102206458d82e3014e02e40d080e3008a039c30e883f1d6a022409980088113022407640e790320b8c42690d10ef6030c187830b06a21a3c0f140e3805202bc04080a70172068401888191636096c0518773109a095c30e82170c8e1944002800981be0024110400585c6174476d869926be03a424e8005016207c42d840318052206417180a7000600c4071863d109a43443bd877901860c3c185835103c6005600a918c81c7024404780af0102206458d82e3014e02e40518edb007e187472194611d6a02fc55f8074807f206442690d11e2e0542018c08f015e020440c94cb24d61dcc05c80e504b621340d0861d042e390c32894610d4602fc4ce8999007e243c623810718d22164059826707aa183a014c0291bb600a431e80310bc207a405b83cf07a206fa05bc015195a4344061830f0616077406e403181022c6c01488a50206096c31e8819012e023c01880c321a20efc7b980390106039c0678d9700fb07b40c340398b9e1a3c0d34031811e229412d863d18c2020c07380cf1b2e40142ca86b11fe20862014c02901222c6c0388097014e02b400180b90146011401880c1016e18747218645108620fc0ec8263017e04d4160803902f217a403e8eb50b26075413b807508fa19640f787830f121e1c10e875f191e24a410f895d1382154491483d502e500e605f80450122023c03780d701060acc48c80750f061b1c01c82ee81af41542ea8ff10906119c9bd8f1e816f030405c809116363f9404180b71ee60f3c420806d011e16540c280d681b70bbc3d4803881af01142ca8eb508ea01d48ce8fd7191902dea0e8819109a1d9c868806701823f9404181330172024404b80ad011e048c0798569016e035c656859508be11d47f88467032e01d46a7848f24461e1c502918e81af0304127807d03c600544ef40b7811e03047f2808305ca01541278075038a02fa018c0291636028c02280b90122206404b80a700060204018861d1c86210c41f89c3010602dc02787f301a608ec0f080dc816f025c02280810122270c04180b704ce0f5c0d08819011e012c41d89a511c647bc21a80bf05620784144825319de034c65680d51ce6328425381a481ab01cca17824281a73b6c34c830e816f2064172810b02ea09646e5927b002e07cc3af403180522c6c0518819012e029c001807b04ce00c405b85d10d1e07a205bc0810106037c09994ae816b05040278eda80630114133809707ae02e404081a10122023c072856900620e942188ed112b2257c48e8e11045900c640c809721a2213406187670b2a11d488b8f171fe2119c0cb859100ea022c3f980310c9616dc04cc54109be3512018c0910172023c2b480e502461a9c018899d127a25bc737831a80f720641df82e5013243443bc827f018603747ce81dd00161fca014c8191636025c0538003299649ac3b980b904b6040c03d80c1016a187410b8e430c8e210c0ec914f0ca2098c05f89ef13da27cc49e8c71123a247c70891cf0052099c08686c70f2e441c3ad824b04ee0e1c07c80b70e56))) (q (q (ReplayFast.packedGroup 6 0x141df80090006006c07d80e5000e00c405e401b802a039458d80a3000a3dcc3bc8819077e3e4c32283d1074a002400181ed030e08e410c81eb0b2a164432581890232148c045879b004645040fb8e97049604ac90b86c70dfe00a44e789d9123a238c1be801b000e0e0c1998430802b00141e883cf037e001400994cb1ee62064322850907a20efc0048003024600e47c9811f1002273c4e689d7123a311c5e18cf1014e007400a9033148a007c3638b50802b2cdc56d80151619007e42b854520661e0c3c68b2716262f341258120802720647b98645077e07b40c3801280372d2459b81c915b500565918d6316b1004e0ed86450b2a095479740058012000c00a8b1b000a030405785e902f20c3c12781d50136006c022926b2246004c30e8e430c8e191441f81df0b263ad423e801f00763a7c10f937a803f04d402282cb1002273c4e6891f178630a400f8fe92716027406280b10232327a00fc135059620044ea8c8f1032042c74c81b7250a04443fb803d16ee2bac96a82248037001400a8179049e0304187809b0bd202bc58d8009000601ac009863d042e390c3238645107e028c0ef8593005a11f400d83cd003e1f7c05881f1027e16d40be84ce803f0b2c40089cd188e2f0c01b8f5a80371cac1d74013802a5074002c8191636005400f863d1c86191441f801305c651845ea8049000a49ac044926100ca034c13b803f003604542c284e6803744942a7801a807f15fc28d801b8f5e1d7a002c0030012007c31e881900260b8c5ea8e4328c201444eb8e11139a311c4e7891f163620fc12b8647042e187400a80050036010c32f80690c021e0c275875f04ee034a009c01f163620fc12b863d0c8e06ec3228e43042e187440c80150012000c0398055007e1fc4656804f08be004c06580df01e249ac0688137220e1d6c125827704a614042368311002e03740b58d4b00c220044e789cd13ae24745e18c2919e2384454880a7151a00740b38f6d00f638dc1eb8d6111f602841c3407b958a4fbc5894073803e2c6c41f82570c7a191c3228819002a002400180b30b0e01fc366807b24d615340438073009e1fca039c06101be20044eb8cf100e5021e36687a909360abc88386fd0e66054a03dc01f1636085c31e861d0012028c04f8f930fee2da45be805318d5007e40c80090006213486887670ee6030c043912300f60b8c187830b1db60d4401781350136037c4008c55139e27544eb89d91352340470888e3003e1fdc5688b2d16d22ddc575823f163101ee043912321a2030c40c884d0ee60054004800300f602d40938595026e11f46568eb500c21fdc4008ad1169e1d4c8a389cc810f43440618819109a1dcc58d8015014617848024085aa620562039c7f701fd01ae1ea8d031f25014e4f6891f00a501a666788550ca22d32029c7f7050219445b44051879a2004026c7f70299010e5b98b3716fa2b6c57a802b1c1d006e5a6802b012500663fb80fb15a20fc45a740158012000c00a861d0c7a085c72186450ef60064935812300360304057826f01ae01bc0798801139a275c5e18e1100861fc4172804d01b64fc4a329089271501360468fe903ca3a02021c0151c86006c00c8eb50012000c93581230c7a1dec32280d701e620044ea8be5018209bc05787f729b1006e00c80151c861dec12b88190c7a006c17180891db6022c021401b809a000c00a863d01ca002400c926b024620044eb8cf1003a38444e68bc313aa2f944b88c8f1a02191c0dd804b1c861dec12b88191636085c30e8069007e1fc4656801300a201ac0438073013202140b58689042202dc74980dd28ca0c440ea827712a61d743c193f1095a3db42b480531cd623e400d8db3126a082a05bc9cd1786214415882750eba1e0c43380d1018a04dc18e84d5016e2c946b08b10816f275468080b7166242dc3d640b793ae38444e68bc31ac220ec58e40998fe2351493d925f04a6441a043ccad0fe21ea4253910704a60742035c08d1e32079406280d1220e06ac4fe827701aa3fa2028c08b01e2164c0688baa809b00240018015003249ac091863d01ca20044eb8e11139a2f0c4ea8be51a02012c721877b04ae206430e858700fe1b345ec806b00a21fcc055922f05f2121423684a70eb601cc3c194b3039a4fc47f48569204a151c0294019802a390c58d86450c8e085c31e80090006028c00c80c1015e09bc054804d005a021c82a85d5090602dc0709064810f3e4c079880100cf2734623803701f500b640c82e523fe09640d7802d13c604f410f802280332c6c00a863d0146390c3bd82571032191c10b801900ce0264171830f13763b6c13b80e90162031c02bc1f1027e16dc0438056818f0b8c40c802d034607cc0114099802a0064033863d0c8e039458d80a31c86085c30e8009000601a401f8f93195a02dc042816b017a026401489cd13ae27646238bc319e238444718c6b003a2d2459b8b7d15b62c345c28b230e3637b414781470c9e051450c4099995a1e5c25381d080cf390c3bd82571032191431e808b0b26010c88c8ff101964d0ca40924a80330054721877b04ae206403f86cd17b2005404c8e430ef6095c03f845f0b0e18f40728b1b0146085c30e80090006027c00c8f93005227344eb8c47178633c4708801d018e019c63594dd0d45031e7c98b73159e) (ReplayFast.packedGroup 6 0xc1008030806f466c5108c85036252b200bc003114e0d5c2018d1f102e21c42ac8e271e1e49ec77c932303060674197911d08ae073c3b1851f17a50016001822700c6438411a88a7102e1ea40c686c7041a05ec39980170aaa00146ca400d801a008e8ef8002801b003407d4021869e0b8c0108022806701bc96090b08063000c1e483631b5220640ff87f3268a191432384a702ee161c019402d8c3a4342006d233001a000c18c83c9001201e440c802d0fee05345688031026a2bac011802906962dd494888010f0a3122018c00d00064b7c1e494610186390c868402180424924725402d80060f24057800c8057000c1e480c3042e4342014c81900060c6496f801102ca4afc0554023869e0b8c010924903524eec16d40218d8e026c34a80851aed007e10b847d03ea088c2ca400d801a000c00ec2df1032000c1b283c9255e0304150823b0022004c6568ec9013601bc8c8877b0ec64b0480940139032000c79e801103b207fa006d2331032004c0068f11026a002403c87f716d22c0c0a68b1910020fac4e68a45188e2dd47758c6b25221b1c3f98cad258207d4253806f045e136c0194019842e000c1dc8819109a434409881f504061d4417981b31aa50036004804d0032085c00d800c8033004c00680090032006c30e80528037000c1e483630476206486880c3268a11f42ca401980060f241b1823b10320054004807900d200dc3c1885326c21ccc01081ff0eb6191c322851b02ee22ac2c382ae802b000c0b2804f00b5004e1ae80028017000c1dc80d91cc608c4868800b103a004c6a9839d012a0944096401385e6126c6a5400d8006004440c804b0246002403c83c906c60d740ff861d042e390c323864505a250440f081770492161c376922f001a27344eb8c471c2201a401b83d510a6514c8378f08801b1fdc984880080130f2c00140078c9620641078236800b43643d481fb00de1bca001c6d3000600240028f73079e0f4432280130182010493b800724d6376c00682e314220d4c00a80c50576048c0798801139a30a4022809d017900561978331082a292c0db8229021d00360048003000a3dcc32280130082001c935812324ee376c079880113ae38444e68c291786275468089cf123e011407b8509077e005450b8b0f164e2c945988b2b0dee2be493f85691f8e00340b8848b00ee03347488270802b002400180051ee619140098041000e49ac09192771bb603cc40089d517ca27341df80191736006c00a8afd07ae2c4a00acc29102e0114326801507ae283c57d919d0225006600480051ee6191400992770576000c00283a500123dcc32280130082001c935812324ee376c079880113b2238c218842f139a30a45e180450a1202f40cf819924fe006415c82bf0fee54242458b3e80331214aa7832125390056022864d102e284c58e8af71622075c0894007800e00147b986450012004c93b804101820f3c1df83a500060054079801d05c60d4c00f89cd13b2311c61488e31636028c00c802d07aa008c015832f018a0274014402d81e600dc2188b4916b22dcc0c9919d20122e140628c3519f100a65ac8fd11625008e5b983dd162d007e17180291002132c37f80a90afa1fca00ec0051ee619140098041001249dc00a80f3079e0efc0018f931636028c00c8067005220040d680a880331de440c864503da08640f5814903121e6c90940159bb6004e0028f73002a004c022801902ca007a00cc0051ee6191400980150032120440b82e30159006600280150026006406f926b1ee60e940048003024620044ec88e3003a1fdc0e5401d86a2011a00cc81705c63dcc32283d1114a4784295852702ba40fc35986c10cf219ec0e1916701de02942ca4013800e004c0028f73003205941df83a50012000c3fb80fb15a22da45a7806d1631006600a8005003a006400fc2e307a20efc40c8fbf1db61a643f980e900ae02c200cc015003a006417180051ee60f3c1df81db0fe61df432281ed0d9e3b6c10c80e9041207dc011930526b5007600980e5002a00147b986450a120efc1d280090006022c0d381bd005a00e44e68c47185200745928b37158e2cac5878b270dee00dc1f6809d195e121c000401d939a30a462389cf123e0394018801f007601a41ee801d0a863a3c589403b96462d245ac8b7307b2193493f809d090e122c00040398052200410386ff1ec500c64e689d9188e238c00f803724b610c2016c64503b601f42c8401980ba004e00283d1079e06fca658005077e002400c936b0025007e5658ac523562b6a00ec3e707ca0f7450c8b13128e419c06481248033038c00a4013800a3dcc0918509074a0024001811f100227344eb89d9188e33c4471801d002600640168031003e2cdc8198b26803f10bc00f8430806320044e68c470a8a03ea016cacb20662b6a00fc195033500665c5903316a500560028f73077e002400a8045003200b40b2801f017900b60028f730032005493583bf074a0024001802d0fee1d4a016c1230a1204dc016800701ca20044eb8cf1003a276447189cd178627545f28971085e10c47b282b9057e02f40d08199033e017c7f68ac9145a0974262831b15a61214190402d96da2d0c59881c915a9007e3fb8b4f0c9a05ba00dd373163900660828015800a3dcc00480150036059400c401b802a)) (q (ReplayFast.packedGroup 4 0x20400281330ca2001c097802b042e4dbc0fa802e8013000c41b801c800b008c0018837001a096c03c835d04ce000404b8eeb13de24f4002812907d602fc19f8bdd1eaa020c0628c170065000600188370046003412d82e3000a000c18c92df079201e403881350122206401080750f0a000401480828003000c1e480b9000a02fc2cc865710aa27bc6388dab27da3fd42489407255e00ac06f80810002419a002c003106e003400a80030016001412d8817114e005c201817f006e003a002c00d0122001403a87850016018400a800300123cf41e588790266004400c801f017621544f78dab0dba0794009877900b5004e00c801f0176085c0018f3d103211244264011802a003400183cb02663cf443c8005012201d400583570106400c4f6891f05020f241718f150059002e00680030016477c12d400b801a001400480750122000c3c280f5002a000c1e58f3d10f2025c04180df0102033c01a8217003500260088002800b001440c8f66800b004c00680970012000c002825b00f203d440c80b9002a020c00180df0102033c00582170032055402c82668017005404180351b2e1e0c1ea83eb0016099a009c0130012001403c800d04b6023c04b80b9010220640068091000607fc1ae822b004d00560018031005200540084031a4ea) (ReplayFast.packedGroup 0 0x9400183cb0006000401188371032003405c825b0012)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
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
  intro h58 h90 h105 h106 h114 h117 h123
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u42 := (R u106 Z2117 106)
  have u53 := (R u117 Z2700 117)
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
  have good : Claims4 f s2223197 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3077 u59 59),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z933,Z3900,Z933,Z933⟩,Z1566,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨(R u71 Z309 71),Z3269,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1099 70),Z3977,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u106 Z1730 106),Z2421⟩,⟨⟨Z550,Z3388,Z550,Z550⟩,⟨(R u90 Z1306 90),Z4069,(R u90 Z1306 90),(R u90 Z1306 90)⟩,(R u117 Z1890 117),Z2648⟩,⟨⟨(R u71 Z720 71),Z3696,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R (R Z1451 u25 25) u61 61),Z4155,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2062,(R Z2805 u114 114)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u121 Z3143 121),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z975,Z3920,Z975,Z975⟩,Z1586,Z2332⟩,⟨⟨(R u1 Z379 1),Z3291,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1146 71),Z3997,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1780,Z2457⟩,⟨⟨Z596,Z3470,Z596,Z596⟩,⟨(R Z1347 u59 59),Z4088,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1941 70),Z2664⟩,⟨⟨Z758,Z3762,Z758,Z758⟩,Z1479,(R Z2192 u41 41),Z2838⟩⟩,⟨⟨⟨Z162,Z3199,Z162,Z162⟩,⟨Z998,Z3938,Z998,Z998⟩,Z1620,Z2369⟩,⟨⟨(R u106 (R u90 Z463 90) 106),Z3308,(R u106 (R u90 Z463 90) 106),(R u106 (R u90 Z463 90) 106)⟩,⟨Z1181,Z4015,Z1181,Z1181⟩,Z1821,Z2485⟩,⟨⟨(R Z631 u69 69),Z3578,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1384,Z4107,Z1384,Z1384⟩,(R u7 Z1976 7),(R Z2696 u114 114)⟩,⟨⟨(R u1 Z804 1),Z3828,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1516,Z2231,Z2869⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3240,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1051 u69 69),Z3959,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1644 1),Z2395⟩,⟨⟨Z507,Z3337,Z507,Z507⟩,⟨Z1215,Z4035,Z1215,Z1215⟩,Z1847,(R Z2619 u59 59)⟩,⟨⟨(R u70 Z674 70),Z3619,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1411,Z4136,Z1411,Z1411⟩,Z2019,(R u117 Z2750 117)⟩,⟨⟨(R u90 Z882 90),Z3874,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1540,(R u106 Z2260 106),Z2906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3098,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z942,Z3904,Z942,Z942⟩,Z1571,Z2304⟩,⟨⟨(R u71 Z313 71),Z3273,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1105,Z3981,Z1105,Z1105⟩,Z1749,Z2427⟩,⟨⟨Z556,Z3422,Z556,Z556⟩,⟨(R (R u90 Z1317 90) u122 122),Z4074,(R (R u90 Z1317 90) u122 122),(R (R u90 Z1317 90) u122 122)⟩,Z1905,Z2652⟩,⟨⟨(R u71 Z727 71),Z3721,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1456,Z4163,Z1456,Z1456⟩,(R u106 Z2158 106),Z2813⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u121 Z3150 121),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z980,Z3924,Z980,Z980⟩,Z1598,(R Z2354 u42 42)⟩,⟨⟨(R u65 Z402 65),Z3295,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1153 71),(R Z4001 u114 114),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1789,Z2461⟩,⟨⟨Z609,Z3510,Z609,Z609⟩,⟨Z1360,Z4093,Z1360,Z1360⟩,(R u70 Z1949 70),Z2678⟩,⟨⟨Z772,Z3776,Z772,Z772⟩,Z1484,(R (R Z2196 u41 41) u59 59),(R u117 Z2843 117)⟩⟩,⟨⟨⟨Z188,(R Z3206 u122 122),Z188,Z188⟩,⟨Z1003,Z3943,Z1003,Z1003⟩,Z1626,Z2379⟩,⟨⟨Z478,Z3316,Z478,Z478⟩,⟨Z1191,Z4020,Z1191,Z1191⟩,Z1826,(R u121 Z2528 121)⟩,⟨⟨(R u6 Z641 6),Z3593,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1394,Z4112,Z1394,Z1394⟩,(R u71 Z1991 71),(R u117 Z2729 117)⟩,⟨⟨(R u65 Z830 65),Z3832,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u90 Z1520 90),Z2241,Z2881⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3247,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1065 6),Z3963,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1673 65),Z2401⟩,⟨⟨Z516,Z3353,Z516,Z516⟩,⟨(R u121 (R u90 Z1252 90) 121),Z4040,(R u121 (R u90 Z1252 90) 121),(R u121 (R u90 Z1252 90) 121)⟩,Z1851,Z2624⟩,⟨⟨Z682,Z3645,Z682,Z682⟩,⟨(R u90 Z1415 90),(R Z4140 u114 114),(R u90 Z1415 90),(R u90 Z1415 90)⟩,Z2028,Z2764⟩,⟨⟨Z902,Z3880,Z902,Z902⟩,Z1546,(R u106 Z2264 106),Z2910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3102 u122 122) u123 123),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z950,Z3910,Z950,Z950⟩,Z1576,Z2317⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3277,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1120 7),Z3987,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1760,Z2432⟩,⟨⟨Z575,Z3436,Z575,Z575⟩,⟨(R (R u90 Z1321 90) u122 122),Z4078,(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,(R u6 Z1915 6),Z2656⟩,⟨⟨Z735,Z3735,Z735,Z735⟩,⟨Z1462,Z4167,Z1462,Z1462⟩,(R (R u106 (R Z2166 u105 105) 106) u122 122),Z2824⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3178,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z986,Z3928,Z986,Z986⟩,Z1610,(R u106 Z2360 106)⟩,⟨⟨(R Z417 u105 105),Z3300,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1163,Z4007,Z1163,Z1163⟩,Z1797,Z2467⟩,⟨⟨Z616,Z3519,Z616,Z616⟩,⟨(R Z1372 u123 123),Z4098,(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z1958,Z2682⟩,⟨⟨Z784,Z3789,Z784,Z784⟩,(R Z1507 u26 26),(R (R Z2219 u105 105) u123 123),(R u117 Z2847 117)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3211,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1032,Z3949,Z1032,Z1032⟩,Z1633,Z2385⟩,⟨⟨Z487,Z3320,Z487,Z487⟩,⟨Z1200,(R Z4025 u114 114),Z1200,Z1200⟩,Z1831,(R u58 Z2559 58)⟩,⟨⟨(R u6 Z650 6),Z3603,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u90 Z1403 90),Z4126,(R u90 Z1403 90),(R u90 Z1403 90)⟩,(R u71 Z1999 71),(R u117 Z2736 117)⟩,⟨⟨(R u65 Z837 65),Z3860,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u90 Z1526 90),(R u106 Z2251 106),Z2885⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3259 u123 123),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1073 6),Z3967,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1685 65),Z2412⟩,⟨⟨Z524,Z3375,Z524,Z524⟩,⟨(R u121 Z1260 121),Z4045,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R (R Z1878 u5 5) u53 53),Z2639⟩,⟨⟨(R u7 Z694 7),Z3656,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1419,Z4145,Z1419,Z1419⟩,Z2040,(R Z2778 u53 53)⟩,⟨⟨Z909,Z3884,Z909,Z909⟩,Z1552,Z2268,(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u121 (R u117 Z3136 117) 121),Z35,Z35⟩,⟨Z961,Z3914,Z961,Z961⟩,Z1582,(R Z2327 u105 105)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3281,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1130 7),Z3991,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1774,Z2439⟩,⟨⟨Z580,Z3445,Z580,Z580⟩,⟨Z1339,(R Z4083 u114 114),Z1339,Z1339⟩,(R u6 Z1925 6),Z2660⟩,⟨⟨Z749,Z3758,Z749,Z749⟩,Z1475,Z2170,(R u117 Z2834 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3188,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z993,Z3934,Z993,Z993⟩,Z1614,Z2365⟩,⟨⟨(R u106 Z451 106),Z3304,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨Z1172,Z4011,Z1172,Z1172⟩,Z1805,Z2480⟩,⟨⟨Z625,Z3572,Z625,Z625⟩,⟨Z1380,Z4103,Z1380,Z1380⟩,(R u7 Z1968 7),Z2692⟩,⟨⟨Z790,Z3823,Z790,Z790⟩,Z1511,Z2223,Z2859⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3234 u59 59) u61 61),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u117 Z1039 117),Z3953,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1637,Z2389⟩,⟨⟨Z501,Z3327,Z501,Z501⟩,⟨Z1210,Z4030,Z1210,Z1210⟩,Z1837,Z2613⟩,⟨⟨(R u70 Z667 70),Z3615,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1407,Z4131,Z1407,Z1407⟩,(R u71 Z2004 71),(R u117 Z2745 117)⟩,⟨⟨(R Z866 u26 26),Z3864,(R Z866 u26 26),(R Z866 u26 26)⟩,Z1536,Z2256,Z2893⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3264,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1091 70),Z3973,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1705,Z2416⟩,⟨⟨Z533,Z3382,Z533,Z533⟩,⟨(R u90 Z1298 90),Z4064,(R u90 Z1298 90),(R u90 Z1298 90)⟩,Z1883,(R Z2644 u123 123)⟩,⟨⟨(R u7 Z706 7),Z3663,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1428,(R Z4150 u114 114),Z1428,Z1428⟩,Z2054,(R u117 Z2787 117)⟩,⟨⟨Z926,Z3896,Z926,Z926⟩,Z1562,Z2278,(R u58 (R u57 Z2951 57) 58)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3095,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z935,Z3901,Z935,Z935⟩,Z1567,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨(R u71 Z310 71),Z3270,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1100 70),Z3978,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1742 u114 114),Z2422⟩,⟨⟨Z551,Z3390,Z551,Z551⟩,⟨(R u90 Z1307 90),(R Z4070 u114 114),(R u90 Z1307 90),(R u90 Z1307 90)⟩,(R u117 Z1892 117),Z2649⟩,⟨⟨(R u71 Z721 71),Z3716,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1452 u61 61),Z4156,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2063,Z2806⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u121 Z3144 121),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z976,Z3921,Z976,Z976⟩,Z1587,Z2333⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3292,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u71 Z1148 71),Z3998,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1783,Z2458⟩,⟨⟨Z599,Z3472,Z599,Z599⟩,⟨(R (R Z1348 u25 25) u59 59),Z4089,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u70 Z1944 70),Z2665⟩,⟨⟨Z760,Z3763,Z760,Z760⟩,Z1480,(R (R Z2193 u41 41) u59 59),Z2839⟩⟩,⟨⟨⟨Z163,Z3200,Z163,Z163⟩,⟨Z1000,Z3940,Z1000,Z1000⟩,Z1622,Z2371⟩,⟨⟨(R u106 (R u90 Z466 90) 106),Z3309,(R u106 (R u90 Z466 90) 106),(R u106 (R u90 Z466 90) 106)⟩,⟨Z1184,Z4017,Z1184,Z1184⟩,Z1823,Z2486⟩,⟨⟨(R Z632 u69 69),Z3579,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1385,Z4109,Z1385,Z1385⟩,(R u7 Z1977 7),(R Z2697 u114 114)⟩,⟨⟨(R u65 Z821 65),Z3829,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1517,Z2232,Z2875⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3241,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1057,Z3960,Z1057,Z1057⟩,(R u1 Z1647 1),Z2396⟩,⟨⟨Z510,Z3339,Z510,Z510⟩,⟨(R u121 (R u90 Z1246 90) 121),Z4036,(R u121 (R u90 Z1246 90) 121),(R u121 (R u90 Z1246 90) 121)⟩,Z1848,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u70 Z676 70),Z3620,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u90 Z1412 90),Z4137,(R u90 Z1412 90),(R u90 Z1412 90)⟩,Z2022,(R u117 Z2751 117)⟩,⟨⟨(R Z894 u114 114),Z3875,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1541,(R u106 Z2261 106),Z2907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3099 u122 122) u123 123),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z945,Z3905,Z945,Z945⟩,Z1572,Z2305⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3274,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1113 7),Z3982,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1751,Z2429⟩,⟨⟨Z557,Z3427,Z557,Z557⟩,⟨(R (R u90 Z1318 90) u122 122),Z4075,(R (R u90 Z1318 90) u122 122),(R (R u90 Z1318 90) u122 122)⟩,(R u6 Z1909 6),Z2653⟩,⟨⟨(R u71 Z729 71),Z3722,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1457,Z4164,Z1457,Z1457⟩,(R u106 Z2161 106),Z2814⟩⟩,⟨⟨⟨Z88,Z3158,Z88,Z88⟩,⟨Z981,(R Z3925 u114 114),Z981,Z981⟩,Z1604,(R u106 Z2356 106)⟩,⟨⟨(R u65 Z405 65),Z3296,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1155 71),(R Z4002 u114 114),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1794,Z2463⟩,⟨⟨Z610,Z3512,Z610,Z610⟩,⟨Z1365,Z4094,Z1365,Z1365⟩,(R u70 Z1950 70),Z2679⟩,⟨⟨Z777,Z3778,Z777,Z777⟩,Z1485,Z2201,(R u117 Z2844 117)⟩⟩,⟨⟨⟨Z189,(R Z3207 u122 122),Z189,Z189⟩,⟨Z1004,Z3944,Z1004,Z1004⟩,Z1628,Z2382⟩,⟨⟨Z480,Z3317,Z480,Z480⟩,⟨Z1194,Z4022,Z1194,Z1194⟩,Z1827,(R u121 Z2529 121)⟩,⟨⟨(R u6 Z642 6),Z3595,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1395,Z4123,Z1395,Z1395⟩,(R u71 Z1993 71),(R u117 Z2730 117)⟩,⟨⟨(R u65 Z832 65),Z3854,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1522,Z2242,Z2882⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3253,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1067 6),Z3964,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1676 65),Z2409⟩,⟨⟨Z519,Z3359,Z519,Z519⟩,⟨(R u121 Z1255 121),(R Z4041 u114 114),(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1852,Z2626⟩,⟨⟨Z686,Z3651,Z686,Z686⟩,⟨(R u90 Z1416 90),Z4141,(R u90 Z1416 90),(R u90 Z1416 90)⟩,Z2033,Z2765⟩,⟨⟨Z903,Z3881,Z903,Z903⟩,Z1547,(R u106 Z2265 106),Z2911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3103 u123 123),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z951,Z3911,Z951,Z951⟩,Z1578,(R Z2323 u105 105)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3278,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1122 7),Z3988,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1763,Z2433⟩,⟨⟨Z577,Z3437,Z577,Z577⟩,⟨Z1322,Z4080,Z1322,Z1322⟩,(R u6 Z1920 6),Z2657⟩,⟨⟨Z739,Z3737,Z739,Z739⟩,Z1466,(R (R u106 (R Z2167 u105 105) 106) u122 122),(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3182 u61 61),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z987,Z3931,Z987,Z987⟩,Z1611,(R u106 Z2361 106)⟩,⟨⟨Z421,Z3301,Z421,Z421⟩,⟨Z1167,Z4008,Z1167,Z1167⟩,Z1798,Z2468⟩,⟨⟨Z618,Z3522,Z618,Z618⟩,⟨(R Z1373 u123 123),Z4099,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1962 7),Z2683⟩,⟨⟨Z786,Z3791,Z786,Z786⟩,(R u90 Z1508 90),(R (R Z2220 u105 105) u123 123),Z2849⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3231,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u117 Z1034 117),Z3950,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1634,Z2386⟩,⟨⟨Z490,Z3321,Z490,Z490⟩,⟨Z1202,Z4026,Z1202,Z1202⟩,Z1833,Z2560⟩,⟨⟨(R u6 Z653 6),Z3610,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u90 Z1404 90),Z4128,(R u90 Z1404 90),(R u90 Z1404 90)⟩,(R u71 Z2000 71),(R u117 Z2738 117)⟩,⟨⟨Z840,Z3861,Z840,Z840⟩,Z1531,(R u106 Z2252 106),Z2887⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3260 u123 123),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1077 6),Z3968,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1687 u105 105),Z2413⟩,⟨⟨Z525,Z3376,Z525,Z525⟩,⟨(R u121 Z1261 121),Z4046,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1879,(R Z2641 u123 123)⟩,⟨⟨(R u7 Z697 7),Z3658,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1420,Z4146,Z1420,Z1420⟩,Z2048,(R u117 Z2781 117)⟩,⟨⟨Z911,Z3885,Z911,Z911⟩,Z1553,Z2269,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u121 Z3137 121),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z970,Z3915,Z970,Z970⟩,Z1583,(R Z2328 u105 105)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3282,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1139 71),Z3992,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1775,Z2444⟩,⟨⟨Z584,Z3446,Z584,Z584⟩,⟨(R (R Z1344 u25 25) u59 59),Z4084,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u70 Z1935 70),Z2661⟩,⟨⟨Z751,Z3759,Z751,Z751⟩,Z1476,Z2177,(R u117 Z2835 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3192,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z994,Z3935,Z994,Z994⟩,Z1617,(R u106 Z2366 106)⟩,⟨⟨(R u106 (R u90 Z457 90) 106),Z3305,(R u106 (R u90 Z457 90) 106),(R u106 (R u90 Z457 90) 106)⟩,⟨Z1174,Z4012,Z1174,Z1174⟩,Z1806,Z2482⟩,⟨⟨(R Z627 u69 69),Z3574,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1381,Z4104,Z1381,Z1381⟩,(R u7 Z1971 7),Z2693⟩,⟨⟨Z791,Z3824,Z791,Z791⟩,(R u90 Z1512 90),Z2228,Z2861⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3235 u61 61),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u117 Z1043 117),Z3954,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1638,Z2390⟩,⟨⟨Z503,Z3328,Z503,Z503⟩,⟨Z1212,Z4031,Z1212,Z1212⟩,Z1839,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u70 Z668 70),Z3616,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1408,Z4132,Z1408,Z1408⟩,Z2005,(R u117 Z2747 117)⟩,⟨⟨Z872,Z3866,Z872,Z872⟩,Z1537,Z2257,Z2894⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3266,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1093 70),Z3974,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1718 u42 42),Z2418⟩,⟨⟨Z534,Z3384,Z534,Z534⟩,⟨(R u90 Z1300 90),Z4065,(R u90 Z1300 90),(R u90 Z1300 90)⟩,(R u117 Z1884 117),(R Z2645 u123 123)⟩,⟨⟨Z709,Z3670,Z709,Z709⟩,⟨Z1431,(R Z4151 u114 114),Z1431,Z1431⟩,Z2059,(R u117 Z2788 117)⟩,⟨⟨Z928,Z3897,Z928,Z928⟩,Z1563,Z2280,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3096,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z937,Z3902,Z937,Z937⟩,Z1569,(R Z2300 u61 61)⟩,⟨⟨(R u71 Z311 71),Z3271,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1102 70),Z3979,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1746,Z2424⟩,⟨⟨Z552,Z3405,Z552,Z552⟩,⟨(R u90 Z1309 90),Z4071,(R u90 Z1309 90),(R u90 Z1309 90)⟩,(R u117 Z1895 117),Z2650⟩,⟨⟨(R u71 Z723 71),Z3718,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R (R Z1453 u25 25) u61 61),Z4157,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,(R u106 Z2154 106),Z2811⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u121 (R u117 Z3148 117) 121),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z977,Z3922,Z977,Z977⟩,Z1593,Z2343⟩,⟨⟨(R u65 Z396 65),Z3293,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1150 71),Z3999,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1784,Z2459⟩,⟨⟨(R Z601 u5 5),Z3491,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1354,Z4090,Z1354,Z1354⟩,(R u70 Z1946 70),Z2666⟩,⟨⟨Z768,Z3764,Z768,Z768⟩,Z1481,(R (R Z2194 u41 41) u59 59),Z2840⟩⟩,⟨⟨⟨Z164,Z3204,Z164,Z164⟩,⟨Z1001,Z3941,Z1001,Z1001⟩,Z1623,(R u106 Z2372 106)⟩,⟨⟨Z474,Z3314,Z474,Z474⟩,⟨Z1187,Z4018,Z1187,Z1187⟩,Z1824,Z2487⟩,⟨⟨Z633,Z3581,Z633,Z633⟩,⟨Z1392,Z4110,Z1392,Z1392⟩,(R u7 Z1978 7),(R Z2699 u114 114)⟩,⟨⟨(R u65 Z824 65),Z3830,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u90 Z1518 90),Z2233,Z2878⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3245,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1060 6),Z3961,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1653 1),Z2398⟩,⟨⟨Z512,Z3341,Z512,Z512⟩,⟨(R u121 (R u90 Z1249 90) 121),Z4038,(R u121 (R u90 Z1249 90) 121),(R u121 (R u90 Z1249 90) 121)⟩,Z1849,Z2621⟩,⟨⟨(R u70 Z677 70),Z3632,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u90 Z1413 90),Z4138,(R u90 Z1413 90),(R u90 Z1413 90)⟩,Z2023,(R u117 Z2752 117)⟩,⟨⟨Z898,Z3876,Z898,Z898⟩,Z1543,(R u106 Z2262 106),Z2908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3100 u122 122) u123 123),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z947,Z3906,Z947,Z947⟩,Z1573,Z2306⟩,⟨⟨Z315,Z3275,Z315,Z315⟩,⟨(R u7 Z1116 7),Z3985,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1752,Z2430⟩,⟨⟨Z565,Z3432,Z565,Z565⟩,⟨(R (R u90 Z1319 90) u122 122),Z4076,(R (R u90 Z1319 90) u122 122),(R (R u90 Z1319 90) u122 122)⟩,(R u6 Z1912 6),Z2654⟩,⟨⟨(R u71 Z730 71),Z3724,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1459,Z4165,Z1459,Z1459⟩,(R (R u106 (R Z2164 u105 105) 106) u122 122),Z2815⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u58 Z3175 58),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z982,(R Z3926 u114 114),Z982,Z982⟩,Z1608,Z2357⟩,⟨⟨(R u65 Z408 65),Z3297,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1156 71),Z4003,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1795,Z2464⟩,⟨⟨Z612,Z3514,Z612,Z612⟩,⟨(R Z1370 u123 123),(R Z4095 u114 114),(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u70 Z1951 70),Z2680⟩,⟨⟨Z778,Z3784,Z778,Z778⟩,Z1496,Z2214,(R u117 Z2845 117)⟩⟩,⟨⟨⟨Z190,(R Z3209 u122 122),Z190,Z190⟩,⟨Z1009,Z3945,Z1009,Z1009⟩,Z1629,Z2383⟩,⟨⟨Z481,Z3318,Z481,Z481⟩,⟨Z1196,Z4023,Z1196,Z1196⟩,Z1828,(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨(R u6 Z647 6),Z3596,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1399 u26 26),Z4124,(R Z1399 u26 26),(R Z1399 u26 26)⟩,(R u71 Z1994 71),(R u117 Z2732 117)⟩,⟨⟨(R u65 Z834 65),Z3858,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1523,Z2243,Z2883⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3257,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1069 6),(R Z3965 u114 114),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1679 65),Z2410⟩,⟨⟨Z521,Z3372,Z521,Z521⟩,⟨(R u121 Z1257 121),Z4042,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R (R Z1875 u5 5) u53 53),Z2630⟩,⟨⟨(R u7 Z688 7),Z3652,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u90 Z1417 90),Z4143,(R u90 Z1417 90),(R u90 Z1417 90)⟩,Z2034,Z2766⟩,⟨⟨Z905,Z3882,Z905,Z905⟩,Z1549,Z2266,(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3104 u122 122),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z954,Z3912,Z954,Z954⟩,Z1579,(R Z2325 u105 105)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3279,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1127 7),Z3989,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1768,Z2434⟩,⟨⟨Z578,Z3439,Z578,Z578⟩,⟨Z1328,Z4081,Z1328,Z1328⟩,(R u6 Z1921 6),Z2658⟩,⟨⟨Z745,Z3746,Z745,Z745⟩,Z1468,(R (R u106 (R Z2168 u105 105) 106) u122 122),(R Z2832 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3186,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z989,Z3932,Z989,Z989⟩,Z1612,(R u106 Z2362 106)⟩,⟨⟨(R (R Z447 u26 26) u42 42),Z3302,(R (R Z447 u26 26) u42 42),(R (R Z447 u26 26) u42 42)⟩,⟨Z1168,Z4009,Z1168,Z1168⟩,Z1799,Z2469⟩,⟨⟨Z619,Z3545,Z619,Z619⟩,⟨(R Z1374 u123 123),Z4100,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u7 Z1965 7),Z2690⟩,⟨⟨Z787,Z3792,Z787,Z787⟩,Z1509,(R Z2221 u123 123),Z2850⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R Z3232 u59 59) u61 61),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1035,Z3951,Z1035,Z1035⟩,Z1635,Z2387⟩,⟨⟨Z493,Z3322,Z493,Z493⟩,⟨Z1204,Z4028,Z1204,Z1204⟩,Z1834,(R Z2564 u49 49)⟩,⟨⟨(R u70 Z661 70),Z3613,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u90 Z1405 90),Z4129,(R u90 Z1405 90),(R u90 Z1405 90)⟩,(R u71 Z2002 71),(R u117 Z2739 117)⟩,⟨⟨Z845,Z3862,Z845,Z845⟩,Z1534,(R u106 Z2253 106),Z2890⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z3262 u123 123),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1086 70),Z3971,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1693,Z2414⟩,⟨⟨Z526,Z3378,Z526,Z526⟩,⟨(R u90 Z1296 90),Z4047,(R u90 Z1296 90),(R u90 Z1296 90)⟩,Z1880,(R Z2642 u123 123)⟩,⟨⟨(R u7 Z700 7),Z3660,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1421,(R Z4147 u114 114),Z1421,Z1421⟩,Z2049,(R u117 Z2782 117)⟩,⟨⟨Z913,Z3886,Z913,Z913⟩,Z1555,Z2274,(R u58 (R u57 Z2947 57) 58)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u121 Z3138 121),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z973,Z3916,Z973,Z973⟩,Z1584,Z2329⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3283,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1142 71),Z3995,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1777,Z2446⟩,⟨⟨Z590,Z3463,Z590,Z590⟩,⟨(R (R Z1345 u25 25) u59 59),Z4086,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u70 Z1938 70),Z2662⟩,⟨⟨Z752,Z3760,Z752,Z752⟩,Z1477,Z2188,(R u117 Z2836 117)⟩⟩,⟨⟨⟨Z141,Z3193,Z141,Z141⟩,⟨Z995,Z3936,Z995,Z995⟩,Z1618,(R u106 Z2367 106)⟩,⟨⟨(R u90 Z459 90),Z3306,(R u90 Z459 90),(R u90 Z459 90)⟩,⟨Z1176,Z4013,Z1176,Z1176⟩,Z1809,Z2483⟩,⟨⟨(R Z628 u69 69),Z3575,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1382,Z4105,Z1382,Z1382⟩,(R u7 Z1973 7),(R Z2694 u114 114)⟩,⟨⟨Z792,Z3825,Z792,Z792⟩,(R u90 Z1513 90),Z2229,Z2863⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3236 u59 59),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u117 Z1045 117),Z3955,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1639,Z2392⟩,⟨⟨Z504,Z3333,Z504,Z504⟩,⟨Z1213,Z4033,Z1213,Z1213⟩,Z1841,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u70 Z670 70),Z3617,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1409,(R Z4133 u114 114),Z1409,Z1409⟩,Z2011,(R u117 Z2748 117)⟩,⟨⟨(R u90 Z873 90),Z3868,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1538,Z2258,Z2896⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3267,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1095 70),Z3975,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u106 Z1721 106),Z2419⟩,⟨⟨Z537,Z3385,Z537,Z537⟩,⟨(R u90 Z1301 90),Z4067,(R u90 Z1301 90),(R u90 Z1301 90)⟩,(R u117 Z1886 117),(R Z2646 u123 123)⟩,⟨⟨(R u71 Z714 71),Z3689,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1449 u25 25),(R Z4152 u114 114),(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2060,Z2793⟩,⟨⟨Z929,Z3898,Z929,Z929⟩,Z1564,Z2285,(R u58 Z3066 58)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3097,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z939,Z3903,Z939,Z939⟩,Z1570,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨(R u71 Z312 71),Z3272,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1103 70),Z3980,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1748,Z2425⟩,⟨⟨Z553,Z3415,Z553,Z553⟩,⟨(R u90 Z1312 90),Z4073,(R u90 Z1312 90),(R u90 Z1312 90)⟩,(R Z1900 u69 69),Z2651⟩,⟨⟨(R u71 Z726 71),Z3719,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R (R Z1454 u25 25) u61 61),Z4162,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,(R u106 Z2156 106),Z2812⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u121 (R u117 Z3149 117) 121),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z978,Z3923,Z978,Z978⟩,Z1595,Z2345⟩,⟨⟨(R u65 Z399 65),Z3294,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1152 71),Z4000,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1786,Z2460⟩,⟨⟨(R Z602 u5 5),Z3508,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1356,Z4092,Z1356,Z1356⟩,(R u70 Z1947 70),Z2667⟩,⟨⟨Z771,Z3775,Z771,Z771⟩,Z1483,(R Z2195 u59 59),Z2841⟩⟩,⟨⟨⟨Z187,(R Z3205 u122 122),Z187,Z187⟩,⟨Z1002,Z3942,Z1002,Z1002⟩,Z1625,(R u106 Z2374 106)⟩,⟨⟨Z477,Z3315,Z477,Z477⟩,⟨Z1190,Z4019,Z1190,Z1190⟩,Z1825,(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨(R u6 Z635 6),Z3591,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1393,Z4111,Z1393,Z1393⟩,(R u71 Z1988 71),(R u117 Z2727 117)⟩,⟨⟨(R u65 Z828 65),Z3831,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u90 Z1519 90),Z2240,Z2880⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3246,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1063 6),Z3962,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1670 65),Z2399⟩,⟨⟨Z513,Z3351,Z513,Z513⟩,⟨(R u121 (R u90 Z1251 90) 121),Z4039,(R u121 (R u90 Z1251 90) 121),(R u121 (R u90 Z1251 90) 121)⟩,Z1850,Z2623⟩,⟨⟨(R u70 Z679 70),Z3641,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u90 Z1414 90),Z4139,(R u90 Z1414 90),(R u90 Z1414 90)⟩,Z2025,Z2753⟩,⟨⟨Z900,Z3877,Z900,Z900⟩,Z1544,(R u106 Z2263 106),Z2909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3101 u122 122) u123 123),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z949,Z3909,Z949,Z949⟩,Z1575,Z2311⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3276,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1118 7),Z3986,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1754,Z2431⟩,⟨⟨Z574,Z3434,Z574,Z574⟩,⟨(R (R u90 Z1320 90) u122 122),Z4077,(R (R u90 Z1320 90) u122 122),(R (R u90 Z1320 90) u122 122)⟩,(R u6 Z1914 6),Z2655⟩,⟨⟨(R u71 Z732 71),Z3733,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1460,Z4166,Z1460,Z1460⟩,(R u106 (R Z2165 u105 105) 106),Z2823⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u58 Z3176 58),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z984,Z3927,Z984,Z984⟩,Z1609,Z2358⟩,⟨⟨(R u65 Z411 65),Z3299,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1158,Z4004,Z1158,Z1158⟩,Z1796,Z2466⟩,⟨⟨Z613,Z3515,Z613,Z613⟩,⟨(R Z1371 u123 123),Z4096,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z1952,Z2681⟩,⟨⟨Z781,Z3787,Z781,Z781⟩,(R Z1506 u26 26),(R (R Z2217 u105 105) u123 123),(R u117 Z2846 117)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3210 u122 122),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3946,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1632,Z2384⟩,⟨⟨Z484,Z3319,Z484,Z484⟩,⟨Z1198,Z4024,Z1198,Z1198⟩,Z1829,(R u121 (R u117 Z2532 117) 121)⟩,⟨⟨(R u6 Z648 6),Z3602,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u90 Z1402 90),(R Z4125 u114 114),(R u90 Z1402 90),(R u90 Z1402 90)⟩,(R u71 Z1997 71),(R u117 Z2733 117)⟩,⟨⟨(R u65 Z835 65),Z3859,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u90 Z1525 90),(R u106 Z2250 106),Z2884⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3258 u123 123),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1071 6),(R Z3966 u114 114),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1682 65),Z2411⟩,⟨⟨Z522,Z3373,Z522,Z522⟩,⟨(R u121 Z1258 121),Z4044,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R (R Z1876 u5 5) u53 53),Z2633⟩,⟨⟨(R u7 Z691 7),Z3654,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1418,Z4144,Z1418,Z1418⟩,Z2038,Z2768⟩,⟨⟨Z907,Z3883,Z907,Z907⟩,Z1550,Z2267,(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z3132 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z957,Z3913,Z957,Z957⟩,Z1581,Z2326⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3280,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1129 7),Z3990,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1772,Z2435⟩,⟨⟨Z579,Z3443,Z579,Z579⟩,⟨Z1330,Z4082,Z1330,Z1330⟩,(R u6 Z1924 6),Z2659⟩,⟨⟨Z746,Z3756,Z746,Z746⟩,Z1471,(R (R u106 Z2169 106) u122 122),(R u117 Z2833 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3187,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z990,Z3933,Z990,Z990⟩,Z1613,Z2363⟩,⟨⟨(R u90 Z450 90),Z3303,(R u90 Z450 90),(R u90 Z450 90)⟩,⟨Z1170,Z4010,Z1170,Z1170⟩,Z1803,Z2477⟩,⟨⟨Z622,Z3546,Z622,Z622⟩,⟨Z1375,Z4101,Z1375,Z1375⟩,(R u7 Z1967 7),Z2691⟩,⟨⟨Z789,Z3817,Z789,Z789⟩,Z1510,(R (R Z2222 u105 105) u123 123),Z2857⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3233 u59 59) u61 61),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u117 Z1037 117),Z3952,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1636,Z2388⟩,⟨⟨Z495,Z3324,Z495,Z495⟩,⟨Z1207,Z4029,Z1207,Z1207⟩,Z1835,Z2594⟩,⟨⟨(R u70 Z664 70),Z3614,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1406,Z4130,Z1406,Z1406⟩,(R u71 Z2003 71),(R u117 Z2742 117)⟩,⟨⟨Z858,Z3863,Z858,Z858⟩,Z1535,Z2255,Z2892⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3263 u123 123),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1089 70),Z3972,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1696,Z2415⟩,⟨⟨Z527,Z3380,Z527,Z527⟩,⟨(R u90 Z1297 90),Z4063,(R u90 Z1297 90),(R u90 Z1297 90)⟩,(R u117 Z1881 117),Z2643⟩,⟨⟨(R u7 Z703 7),Z3661,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1426,(R Z4149 u114 114),Z1426,Z1426⟩,Z2051,(R u117 Z2783 117)⟩,⟨⟨Z916,Z3895,Z916,Z916⟩,Z1561,Z2276,(R u58 (R u57 Z2948 57) 58)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u121 (R u117 Z3142 117) 121),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z974,Z3919,Z974,Z974⟩,Z1585,Z2331⟩,⟨⟨Z368,Z3284,Z368,Z368⟩,⟨(R u71 Z1144 71),Z3996,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1778,Z2456⟩,⟨⟨Z593,Z3467,Z593,Z593⟩,⟨(R (R Z1346 u25 25) u59 59),Z4087,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u70 Z1940 70),Z2663⟩,⟨⟨Z755,Z3761,Z755,Z755⟩,Z1478,(R (R Z2191 u41 41) u59 59),Z2837⟩⟩,⟨⟨⟨Z161,Z3198,Z161,Z161⟩,⟨Z997,Z3937,Z997,Z997⟩,Z1619,(R u106 Z2368 106)⟩,⟨⟨(R u106 Z460 106),Z3307,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨Z1178,Z4014,Z1178,Z1178⟩,Z1820,Z2484⟩,⟨⟨(R Z630 u69 69),Z3577,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1383,(R Z4106 u114 114),Z1383,Z1383⟩,(R u7 Z1974 7),(R Z2695 u114 114)⟩,⟨⟨(R u1 Z798 1),Z3826,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u90 Z1514 90),Z2230,Z2865⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3237 u59 59) u61 61),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u117 Z1048 117),Z3956,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1640,Z2394⟩,⟨⟨Z506,Z3335,Z506,Z506⟩,⟨Z1214,Z4034,Z1214,Z1214⟩,Z1846,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u70 Z673 70),Z3618,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1410,Z4134,Z1410,Z1410⟩,Z2016,(R u117 Z2749 117)⟩,⟨⟨(R u90 Z876 90),Z3873,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1539,Z2259,Z2902⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3268,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1097 70),Z3976,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u106 Z1724 106),Z2420⟩,⟨⟨Z545,Z3386,Z545,Z545⟩,⟨(R u90 Z1303 90),Z4068,(R u90 Z1303 90),(R u90 Z1303 90)⟩,Z1889,Z2647⟩,⟨⟨(R u71 Z717 71),Z3690,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R (R Z1450 u25 25) u61 61),Z4154,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2061,Z2794⟩,⟨⟨Z931,Z3899,Z931,Z931⟩,Z1565,Z2291,(R u58 Z3068 58)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223197 ok2223197)
