import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s1836905 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 119858042454056) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3154468903) (lf 8781650092566125297862) (lf 140203907735783)) (node (node (lf 117108525670547) (lf 131954818023496) (lf 117108525670547) (lf 117108525670547)) (lf 35737953443865) (lf 1794139) (lf 16712081601)) (node (lf 12684894365) (lf 140200551866527) (lf 12986944728738600452128) (lf 3375433)) (node (lf 56628540137507) (lf 127007486173379) (lf 128108608659657) (lf 12885991488))) (node (node (node (lf 1351813) (lf 15301640244) (lf 1351813) (lf 1351813)) (lf 35737416605737) (lf 121510330671253) (lf 13577312605488510992432)) (node (node (lf 118209782161559) (lf 125358687682646) (lf 118209782161559) (lf 118209782161559)) (lf 103916399648939) (lf 1810525) (lf 3227913)) (node (lf 14966579351) (lf 106115691389105) (lf 15772442819) (lf 3318163)) (node (lf 8486322024707295297670) (lf 128106595131529) (lf 61030076604459) (lf 11275395112))) (node (node (node (lf 1417373) (lf 131953610063926) (lf 1417373) (lf 1417373)) (lf 12550824099) (lf 118761685827734) (lf 1024101)) (node (node (lf 84628054252200188107194376) (lf 131956428636256) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 68723570860061) (lf 1008927827197264028) (lf 3162407)) (node (lf 2885984291) (lf 13624729795) (lf 1892455) (lf 3457387)) (node (lf 58827831894059) (lf 129207314800843) (lf 1941613) (lf 1015815))) (node (node (node (lf 663569) (lf 117660629778496) (lf 663569) (lf 663569)) (lf 105015642742935) (lf 136903762043093) (lf 210015244632158)) (node (node (lf 120407060603027) (lf 136355146301546) (lf 120407060603027) (lf 120407060603027)) (lf 35738356211743) (lf 123710025162911) (lf 3506487)) (node (lf 55528357437477) (lf 8412670172895966150788) (lf 1071983720075411622) (lf 3473789)) (node (lf 4094042157) (lf 14832738501) (lf 132507057823917) (lf 117657945423896)))) (node (node (node (node (lf 1204359) (lf 128654135607336) (lf 1204359) (lf 1204359)) (lf 12819243183) (lf 62127843418185) (lf 131407411994831)) (node (node (lf 954848892909928580) (lf 117661971955796) (lf 954848892909928580) (lf 954848892909928580)) (lf 136901614297257) (lf 1558297154291458122) (lf 139654621561024)) (node (lf 14832607389) (lf 9371810785588751548590) (lf 15101321433) (lf 3539273)) (node (lf 100616656707747) (lf 8486430125394151096454) (lf 136904835915977) (lf 14362386518))) (node (node (node (lf 581639) (lf 16643981364) (lf 581639) (lf 581639)) (lf 91880723694654925561987088) (lf 120960574849172) (lf 16175194349)) (node (node (lf 118209782210711) (lf 136353804124246) (lf 118209782210711) (lf 118209782210711)) (lf 105015911276699) (lf 53332555816989) (lf 3260685)) (node (lf 53328528793625) (lf 12953575585) (lf 59930162274341) (lf 3473761)) (node (lf 89464347826474012186542088) (lf 8560262142083443753096) (lf 131407546245323) (lf 12483354682))) (node (node (node (lf 9961593105864873607174) (lf 109963645616186) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11363464596172608667668) (lf 48934106603593) (lf 827445)) (node (node (lf 101715094446217) (lf 126459138850916) (lf 101715094446217) (lf 101715094446217)) (lf 68723839311917) (lf 69825498701915) (lf 3457321)) (node (lf 11476967587) (lf 55531042054213) (lf 1612345848116068390) (lf 3441009)) (node (lf 102815948431523) (lf 1053962173263995074) (lf 62129722712109) (lf 1187892))) (node (node (node (lf 1712273) (lf 126456722931776) (lf 1712273) (lf 1712273)) (lf 855785096552431766) (lf 119311441666201) (lf 1720444884026638398)) (node (node (lf 120409073901723) (lf 139654083887216) (lf 120409073901723) (lf 120409073901723)) (lf 106115691405495) (lf 140202699612367) (lf 3277117)) (node (lf 125905424130211) (lf 47834058006599) (lf 57731273498665) (lf 3383707)) (node (lf 11611234469) (lf 5302214727) (lf 1080994217999302828) (lf 126454038577176)))) (node (node (node (node (lf 1597587) (lf 12214255668) (lf 1597587) (lf 1597587)) (lf 16040452267) (lf 132505178579145) (lf 140203773452495)) (node (node (lf 30238650343447) (lf 126458065109076) (lf 30238650343447) (lf 30238650343447)) (lf 136901614182553) (lf 121510733373595) (lf 3195139)) (node (lf 10805829787) (lf 9371806279240076607646) (lf 8302034753247350751392) (lf 3359063)) (node (lf 127005875314855) (lf 1646665) (lf 132506789388489) (lf 15436128358))) (node (node (node (lf 1630343) (lf 105565330604086) (lf 1630343) (lf 1630343)) (lf 106114751766697) (lf 1540282755513507862) (lf 16175145137)) (node (node (lf 7896026205551422750854) (lf 125358956118106) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 855787295844221082) (lf 68725987057693) (lf 3375385)) (node (lf 53330676293661) (lf 12953460897) (lf 130307766132933) (lf 3359079)) (node (lf 128104447402121) (lf 58829979607107) (lf 131407411962027) (lf 14228185172))) (node (node (node (lf 1695879) (lf 125356808634426) (lf 1695879) (lf 1695879)) (lf 1396149973103861782) (lf 66526426882121) (lf 16712016057)) (node (node (lf 7969822190145161560200) (lf 15301836900) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115557187741) (lf 52232909938767) (lf 3178801)) (node (lf 12013854883) (lf 117111747289283) (lf 128108608643239) (lf 3252619)) (node (lf 129204361715875) (lf 6241787981) (lf 62129722662957) (lf 1187964))) (node (node (node (lf 12013707411) (lf 139650862661696) (lf 12013707411) (lf 12013707411)) (lf 31339772813353) (lf 123709622493337) (lf 140203773386943)) (node (lf 1286173) (lf 106115691372719) (lf 9371954918371161194702) (lf 3440961)) (node (lf 1026913085091496068) (lf 56630687948871) (lf 57731273269289) (lf 3506559)) (node (lf 15906250925) (lf 14966989007) (lf 62129856929839) (lf 139648178307096)))) (node (node (node (node (lf 303109) (lf 14227767348) (lf 303109) (lf 303109)) (lf 8781505959783715651750) (lf 8855446076609772716176) (lf 9372026984762097385646)) (node (node (lf 47832447049751) (lf 14228095060) (lf 47832447049751) (lf 47832447049751)) (lf 1414164371881811994) (lf 122060556427418) (lf 3482023)) (node (lf 10671579287) (lf 11806208975238779568176) (lf 15369789603) (lf 3539287)) (node (lf 127005875364007) (lf 99135754527527676485877768) (lf 136905372803273) (lf 1015813))) (node (node (node (lf 6198790635083801870468) (lf 123157516910646) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8855301943827497287824) (lf 122609976533143) (lf 1024121)) (node (node (lf 48929945346057) (lf 139652607492186) (lf 48929945346057) (lf 48929945346057)) (lf 1548349) (lf 121510733455565) (lf 3522841)) (node (lf 8265006124671624773776) (lf 5033746499) (lf 1062977070778040484) (lf 3506535)) (node (lf 8560118005452542083208) (lf 129206375243971) (lf 1071986469458690218) (lf 15436144742))) (node (node (node (lf 927837191354318982) (lf 12483264570) (lf 927837191354318982) (lf 927837191354318982)) (lf 105015777091763) (lf 48933972287513) (lf 8389501021)) (node (node (lf 50031738707987) (lf 136354877866086) (lf 50031738707987) (lf 50031738707987)) (lf 1564735) (lf 123710025195727) (lf 3359031)) (node (lf 8338730055520019054755) (lf 125908377247941) (lf 1071984270166999238) (lf 3375485)) (node (lf 1053937981860438178) (lf 15906480331) (lf 132507057873069) (lf 102264782405656))) (node (node (node (lf 801725406134829203) (lf 123158724870216) (lf 801725406134829203) (lf 801725406134829203)) (lf 31339772715033) (lf 136904298930377) (lf 17114800321)) (node (lf 10537361557) (lf 105015911309487) (lf 9371954918370892693662) (lf 3547567)) (node (lf 56627600613411) (lf 118211393167559) (lf 66528037642313) (lf 425989)) (node (lf 8707709976289488486564) (lf 16040714443) (lf 69826438324327) (lf 105564391079976))))) (node (node (node (node (node (lf 1204357) (lf 123156577386536) (lf 1204357) (lf 1204357)) (lf 7449468967) (lf 1712209) (lf 132507192058063)) (node (node (lf 117108525703317) (lf 136352864600136) (lf 117108525703317) (lf 117108525703317)) (lf 106115288719529) (lf 52233044189259) (lf 16711950529)) (node (lf 14832378013) (lf 140200551833775) (lf 12986944728738332016672) (lf 3424585)) (node (lf 56628540203047) (lf 127008023044291) (lf 128108608659625) (lf 13422362629))) (node (node (node (lf 1613957) (lf 15435874356) (lf 1613957) (lf 1613957)) (lf 62125695672361) (lf 120960776315076) (lf 13577312605488510795824)) (node (node (lf 100615985488019) (lf 126458199326806) (lf 100615985488019) (lf 100615985488019)) (lf 103916399648923) (lf 53332555817045) (lf 3178765)) (node (lf 14966841503) (lf 12953575609) (lf 15772442787) (lf 3375457)) (node (lf 1384489) (lf 8560262142083443769540) (lf 1630363545496281162) (lf 425991))) (node (node (node (lf 1679517) (lf 12214829110) (lf 1679517) (lf 1679517)) (lf 12550824083) (lf 122060220711062) (lf 1024085)) (node (node (lf 88520954929301) (lf 136354475212896) (lf 88520954929301) (lf 88520954929301)) (lf 35738221977645) (lf 1008927826794610844) (lf 3375401)) (node (lf 2886000675) (lf 15235342531) (lf 61029808136231) (lf 3285391)) (node (lf 10994520702001000833058) (lf 129207314768067) (lf 62129722712165) (lf 1106044))) (node (node (node (lf 1187977) (lf 119859653066816) (lf 1187977) (lf 1187977)) (lf 855785096552530086) (lf 119311441764505) (lf 210015244632126)) (node (node (lf 120409073885339) (lf 15704490090) (lf 120409073885339) (lf 120409073885339)) (lf 69823350956087) (lf 122610245099727) (lf 3522871)) (node (lf 88255274378863047984037892) (lf 1630279) (lf 1908841) (lf 3506557)) (node (lf 7315267629) (lf 15906480325) (lf 1080994218402152652) (lf 119856968712216)))) (node (node (node (node (lf 1335431) (lf 131952670539816) (lf 1335431) (lf 1335431)) (lf 16040468655) (lf 62128917192777) (lf 131407411994799)) (node (node (lf 1237015) (lf 119860995244116) (lf 1237015) (lf 1237015)) (lf 136901614297241) (lf 1558297154291458074) (lf 139654084690112)) (node (lf 8117414157133615939732) (lf 9371810785588751548574) (lf 15101321377) (lf 3162443)) (node (lf 127004935774371) (lf 8486466154191170060422) (lf 136904835915945) (lf 15033171973))) (node (node (node (lf 1122439) (lf 1015860) (lf 1122439) (lf 1122439)) (lf 91882494582086001678942224) (lf 990910679573102740) (lf 16175194345)) (node (node (lf 6715326495144419672198) (lf 14362312790) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105015911211163) (lf 68725718605909) (lf 3162383)) (node (lf 53330676293663) (lf 12953559225) (lf 128108474425541) (lf 3490145)) (node (lf 89464347826477860678582280) (lf 1663051) (lf 131407546245291) (lf 12886007872))) (node (node (node (lf 1302673) (lf 117660227125306) (lf 1302673) (lf 1302673)) (lf 1499191) (lf 48934106603545) (lf 696373)) (node (node (lf 7969714099905612644488) (lf 128658162139236) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 68723839311901) (lf 53332690001999) (lf 3506473)) (node (lf 12013838499) (lf 97926681115943859833552900) (lf 13208364209916567142438) (lf 3457393)) (node (lf 129204227498147) (lf 5436448843) (lf 68726792478821) (lf 12215001142))) (node (node (node (lf 1204243) (lf 128655746220096) (lf 1204243) (lf 1204243)) (lf 855784546461073558) (lf 136903762043033) (lf 17114718431)) (node (node (lf 120409073868947) (lf 16644014200) (lf 120409073868947) (lf 120409073868947)) (lf 106115691405487) (lf 140202699612319) (lf 3350935)) (node (lf 125905692565667) (lf 56630151028807) (lf 66528037642343) (lf 3408255)) (node (lf 12684992683) (lf 7449862223) (lf 1957999) (lf 128653061865496)))) (node (node (node (node (lf 1597603) (lf 12482723892) (lf 1597603) (lf 1597603)) (lf 12819226791) (lf 8265082710607389065360) (lf 140203773452463)) (node (node (lf 47830836387863) (lf 128657088397396) (lf 47830836387863) (lf 47830836387863)) (lf 864792845495894168) (lf 122610245001371) (lf 3219847)) (node (lf 10805829783) (lf 1581121) (lf 15504023779) (lf 3424599)) (node (lf 100617059360931) (lf 57729796874311) (lf 136904835899593) (lf 15704563818))) (node (node (node (lf 1122313) (lf 109963377180726) (lf 1122313) (lf 1122313)) (lf 132503030833321) (lf 1540279456911376406) (lf 8892402629997261095088)) (node (node (lf 1253401) (lf 126458467762266) (lf 1253401) (lf 1253401)) (lf 855787295844155546) (lf 123709890978005) (lf 3424537)) (node (lf 53330676293657) (lf 7121298999747529801888) (lf 128108474179749) (lf 3408231)) (node (lf 101716168319113) (lf 12175256455500821782594) (lf 131407411765419) (lf 14362402902))) (node (node (node (lf 1433759) (lf 126456320278586) (lf 1433759) (lf 1433759)) (lf 1396146674501730326) (lf 48934106505241) (lf 16711884985)) (node (node (lf 1269787) (lf 139653278580836) (lf 1269787) (lf 1269787)) (lf 105565801365676) (lf 69825364451415) (lf 3211569)) (node (lf 15235080355) (lf 125908377182403) (lf 131407277777095) (lf 3449251)) (node (lf 129205167055019) (lf 14027432139) (lf 68727060930605) (lf 92369177608216))) (node (node (node (lf 10403111059) (lf 116561655005256) (lf 10403111059) (lf 10403111059)) (lf 31339772813337) (lf 136903762026697) (lf 140203706269886)) (node (lf 6241394717) (lf 106115691372703) (lf 8265145767599913156766) (lf 3473729)) (node (lf 1026915284114751620) (lf 98531217821735768159698950) (lf 62129454227529) (lf 3539327)) (node (lf 12684992677) (lf 16040730831) (lf 69826572574823) (lf 11274715176)))) (node (node (node (node (lf 565253) (lf 14362001460) (lf 565253) (lf 565253)) (lf 1450033) (lf 1744981) (lf 1974385)) (node (node (lf 100615582834835) (lf 139652204838996) (lf 100615582834835) (lf 100615582834835)) (lf 1414164371814563866) (lf 999920078253801626) (lf 3514795)) (node (lf 12819095707) (lf 11806208975238779568160) (lf 15772475619) (lf 3359067)) (node (lf 6715398561535624495238) (lf 99135754527527676485861384) (lf 136905372803241) (lf 1089660))) (node (node (node (lf 7379382255801213173892) (lf 125356540198966) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12550856883) (lf 122060287959238) (lf 991333)) (node (node (lf 84628054252200188107210772) (lf 125359358771296) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 35738222026805) (lf 121510733455517) (lf 3162395)) (node (lf 8265006124671624741008) (lf 13356277955) (lf 1044961022799544484) (lf 3539303)) (node (lf 8560118009301034123400) (lf 129207314784459) (lf 1071986469458493610) (lf 15704580202))) (node (node (node (lf 139273) (lf 139650460008506) (lf 139273) (lf 139273)) (lf 101717107957927) (lf 53332287234073) (lf 8389369917)) (node (node (lf 10404368998033204142098) (lf 15436054630) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35738356244535) (lf 123710025195679) (lf 3408183)) (node (lf 1351717) (lf 7822338331541218279556) (lf 1071984270166999206) (lf 3391869)) (node (lf 1053944579064430763) (lf 14027432133) (lf 130307900350669) (lf 105563317338136))) (node (node (node (lf 1220629) (lf 125357748158536) (lf 1220629) (lf 1220629)) (lf 35737953542185) (lf 136904298930329) (lf 17114734785)) (node (lf 12684861595) (lf 105015911309471) (lf 1843297) (lf 3178821)) (node (lf 56628003282983) (lf 127007486189767) (lf 62129453998121) (lf 1089588)) (node (lf 3288719399) (lf 14966972615) (lf 140203907735787) (lf 109962437656616))))) (node (node (node (node (node (lf 1335429) (lf 125355600674856) (lf 1335429) (lf 1335429)) (lf 7449600047) (lf 53331750412361) (lf 132507192058031)) (node (node (lf 702645114753925252) (lf 13422788680) (lf 702645114753925252) (lf 702645114753925252)) (lf 106115288719513) (lf 51133398212635) (lf 139654621692128)) (node (lf 12684861589) (lf 140200551833759) (lf 12986944727638820388896) (lf 3457353)) (node (lf 88859811084653856798556166) (lf 127008023109831) (lf 136905372803303) (lf 13422862408))) (node (node (node (lf 73735) (lf 15704342580) (lf 73735) (lf 73735)) (lf 62126769446957) (lf 120960776315028) (lf 13577312605488242360368)) (node (node (lf 118208171532435) (lf 128657222615126) (lf 118208171532435) (lf 118208171532435)) (lf 103916399583387) (lf 53332555817037) (lf 3195149)) (node (lf 8191210140627843104918) (lf 106115691323553) (lf 8634112179769926238370) (lf 3408225)) (node (lf 57727649128485) (lf 8560262138234951729288) (lf 1630363545496281130) (lf 1105972))) (node (node (node (lf 1679533) (lf 139650191573046) (lf 1679533) (lf 1679533)) (lf 837769598262853778) (lf 1777753) (lf 1024053)) (node (node (lf 119307280507029) (lf 15033401440) (lf 119307280507029) (lf 119307280507029)) (lf 35738221977629) (lf 1826911) (lf 3408169)) (node (lf 1306066984232058915) (lf 1017924579749298371) (lf 1612349146718330950) (lf 3375473)) (node (lf 96218878664867) (lf 981897982156300482) (lf 68727060930667) (lf 17046757502))) (node (node (node (lf 1319057) (lf 123158187999296) (lf 1319057) (lf 1319057)) (lf 855785096552530070) (lf 136904298930391) (lf 210015244501054)) (node (node (lf 102815008776339) (lf 136355548954736) (lf 102815008776339) (lf 102815008776339)) (lf 69823350956063) (lf 140202699612375) (lf 3359035)) (node (lf 88255274414894044026257412) (lf 47833655337027) (lf 62129454243941) (lf 3539325)) (node (lf 7315234853) (lf 15906611405) (lf 1080994218402152620) (lf 123155503644696)))) (node (node (node (node (lf 1597575) (lf 11275305000) (lf 1597575) (lf 1597575)) (lf 11745452199) (lf 101553310987325458780586000) (lf 140203773485263)) (node (node (lf 30238247673875) (lf 123159530176596) (lf 30238247673875) (lf 30238247673875)) (lf 136902151184553) (lf 122610379350219) (lf 3162371)) (node (lf 4228112411) (lf 9371810785588751483038) (lf 15101305041) (lf 3178833)) (node (lf 100617059377319) (lf 8486466157489772093574) (lf 128108608430249) (lf 15033475168))) (node (node (node (lf 1237127) (lf 17046683700) (lf 1237127) (lf 1237127)) (lf 97318524526761) (lf 1761367) (lf 16175194289)) (node (node (lf 7895918115861830975622) (lf 139652339056726) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 102816351084699) (lf 53332555767885) (lf 3211535)) (node (lf 35736342732825) (lf 12953559201) (lf 130307497681093) (lf 3514795)) (node (lf 89464347826477860678565896) (lf 58829979623499) (lf 130307900137643) (lf 13422362631))) (node (node (node (lf 1302663) (lf 119859250413626) (lf 1302663) (lf 1302663)) (lf 34638307581975) (lf 53332287348809) (lf 2039929)) (node (node (lf 7969822186296669536392) (lf 131956697071716) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 95507501207548606221221916) (lf 69825498701911) (lf 3522857)) (node (lf 15235063971) (lf 117111478853827) (lf 1612349146650951718) (lf 3482023)) (node (lf 129205167038635) (lf 5167996997) (lf 68727060930661) (lf 13422362641))) (node (node (node (lf 10134659219) (lf 131954281152576) (lf 10134659219) (lf 10134659219)) (lf 1515577) (lf 123709622493385) (lf 17114718399)) (node (node (lf 837756402579759250) (lf 139654620758136) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115691405471) (lf 140202699579599) (lf 3375425)) (node (lf 125905692598437) (lf 56630687899719) (lf 62129454243913) (lf 3441023)) (node (lf 15906218155) (lf 14027448523) (lf 62129856929895) (lf 131951596797976)))) (node (node (node (node (lf 873787397950718084) (lf 12885426228) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040452263) (lf 8855378520966094717072) (lf 8855513644349823500462)) (node (node (lf 47832447000599) (lf 131955623329876) (lf 47832447000599) (lf 47832447000599)) (lf 1531963) (lf 122060556427466) (lf 3326211)) (node (lf 12819112095) (lf 35738356162593) (lf 15772459235) (lf 3473751)) (node (lf 127005338427555) (lf 99135754527527676485877828) (lf 136904835899561) (lf 16107217008))) (node (node (node (lf 40134926082057) (lf 117659958689846) (lf 40134926082057) (lf 40134926082057)) (lf 132504104607917) (lf 12617996333166656798742) (lf 1859763)) (node (node (lf 18143619768341) (lf 131956025983066) (lf 18143619768341) (lf 18143619768341)) (lf 846779546229620890) (lf 123709890977997) (lf 3473689)) (node (lf 106113677910169) (lf 4765294659) (lf 130307497435301) (lf 3424615)) (node (lf 128105521160357) (lf 120410416455883) (lf 129207851638955) (lf 15033491552))) (node (node (node (lf 1695903) (lf 128655343566906) (lf 1695903) (lf 1695903)) (lf 11437260579666835849238) (lf 53332287332425) (lf 136904835801273)) (node (node (lf 50031738724379) (lf 128658296356966) (lf 50031738724379) (lf 50031738724379)) (lf 105565801365660) (lf 52232909938719) (lf 3309873)) (node (lf 12013887651) (lf 117111747322053) (lf 131407277777063) (lf 3187075)) (node (lf 129205167022243) (lf 13758980293) (lf 132507057873125) (lf 10200973336))) (node (node (node (lf 12013723795) (lf 117661166649416) (lf 12013723795) (lf 12013723795)) (lf 35737953558569) (lf 119311307448473) (lf 17114800369)) (node (lf 6241361941) (lf 140200686117047) (lf 9371954918371161194654) (lf 3506497)) (node (lf 1368103) (lf 118210990497987) (lf 62129454227497) (lf 10201636888)) (node (lf 15906218149) (lf 13893198023) (lf 62129856897071) (lf 100066832859176)))) (node (node (node (node (lf 1122437) (lf 14630469684) (lf 1122437) (lf 1122437)) (lf 62125695688745) (lf 121510599237829) (lf 62129856946281)) (node (node (lf 118207768879251) (lf 119861129461846) (lf 118207768879251) (lf 118207768879251)) (lf 105016045559987) (lf 120960977551514) (lf 3547567)) (node (lf 14966579355) (lf 11806208975238511067168) (lf 15504007363) (lf 3391835)) (node (lf 8486285992611741450374) (lf 128106595147973) (lf 136904835670185) (lf 17046741118))) (node (node (node (lf 7379454313395251101828) (lf 126456051843126) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12282388643) (lf 999917878962077846) (lf 991317)) (node (node (lf 84628054252196339615170568) (lf 126458870415456) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 68723839311931) (lf 123709890928845) (lf 3391779)) (node (lf 8265006124671490523280) (lf 13624713411) (lf 1062975421309026468) (lf 3391851)) (node (lf 8560118009301034107016) (lf 120410416439491) (lf 1062978719843958954) (lf 16107233392))) (node (node (node (lf 270353) (lf 109964048269376) (lf 270353) (lf 270353)) (lf 101717107859607) (lf 123709622509781) (lf 1711436585126035516)) (node (node (lf 120407194837147) (lf 139653412798566) (lf 120407194837147) (lf 120407194837147)) (lf 69823350956091) (lf 123710025162959) (lf 3424567)) (node (lf 29139809902627) (lf 8412634141899923931268) (lf 1044962122311188646) (lf 3416479)) (node (lf 1053944579064422562) (lf 14832771277) (lf 130307900350637) (lf 109961363914776))) (node (node (node (lf 29138736029715) (lf 126457259802696) (lf 29138736029715) (lf 29138736029715)) (lf 35737953542169) (lf 136903761928345) (lf 17114603713)) (node (lf 14832345243) (lf 140200551866551) (lf 12986944728738600517712) (lf 3162439)) (node (lf 56628540153895) (lf 127008023060679) (lf 132506789404901) (lf 12214902838)) (node (lf 4228259887) (lf 16040714439) (lf 132507192090831) (lf 116559507521576))))) (node (node (node (node (node (lf 1597573) (lf 126455112319016) (lf 1597573) (lf 1597573)) (lf 11879702695) (lf 53331750395977) (lf 140203773485287)) (node (node (lf 954846693886673028) (lf 139651399532616) (lf 954846693886673028) (lf 954846693886673028)) (lf 136902151184567) (lf 52232909840411) (lf 139654621692096)) (node (lf 14832345237) (lf 7084410014100092207262) (lf 15101321437) (lf 3490121)) (node (lf 96218610196643) (lf 7896134315035445444742) (lf 132506789404841) (lf 14228168788))) (node (node (node (lf 319495) (lf 16107044916) (lf 319495) (lf 319495)) (lf 62126769446953) (lf 118761551593620) (lf 13577312604388730732592)) (node (node (lf 118209782145171) (lf 131955757547606) (lf 118209782145171) (lf 118209782145171)) (lf 105015911276715) (lf 68725987057755) (lf 3244301)) (node (lf 1318945) (lf 12953575601) (lf 1876069) (lf 3440993)) (node (lf 89464347826477860678582308) (lf 8560262142083443769480) (lf 1630363545428901930) (lf 12214919222))) (node (node (node (lf 918828892453732484) (lf 105565599039546) (lf 918828892453732484) (lf 918828892453732484)) (lf 3557072917) (lf 53332287348821) (lf 827477)) (node (node (lf 101715631349911) (lf 139653010145376) (lf 101715631349911) (lf 101715631349911)) (lf 68723839311925) (lf 53332690034775) (lf 3424553)) (node (lf 11208532131) (lf 1613893) (lf 1612349146718330918) (lf 3408241)) (node (lf 129204361732267) (lf 1053955576194228418) (lf 62129722712141) (lf 426001))) (node (node (node (lf 1450129) (lf 125357211287616) (lf 1450129) (lf 1450129)) (lf 828762948696850582) (lf 136903762043081) (lf 1720444884026638398)) (node (node (lf 120407194820755) (lf 16107143280) (lf 120407194820755) (lf 120407194820755)) (lf 69823216705591) (lf 122610245099679) (lf 3391803)) (node (lf 95119098552483) (lf 56629748359235) (lf 57731273498697) (lf 3359103)) (node (lf 11879686315) (lf 5436465227) (lf 1080994218401956012) (lf 125354526933016)))) (node (node (node (node (lf 1335443) (lf 139649252048936) (lf 1335443) (lf 1335443)) (lf 12819226795) (lf 101553901283135817486237712) (lf 140203773485231)) (node (node (lf 47830433718291) (lf 125358553464916) (lf 47830433718291) (lf 47830433718291)) (lf 136902151184537) (lf 122610379350171) (lf 3187075)) (node (lf 4228112407) (lf 9371810785588483047582) (lf 15101304993) (lf 3211601)) (node (lf 127005338443943) (lf 8486466157489704943750) (lf 136905372803301) (lf 15301910628))) (node (node (node (lf 1368199) (lf 102266795671606) (lf 1368199) (lf 1368199)) (lf 106114751783081) (lf 1540282755513507910) (lf 16175177961)) (node (node (lf 7896026202252887867526) (lf 123159932829786) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 855787295844221098) (lf 68725987057749) (lf 3293455)) (node (lf 53328528777241) (lf 12953526433) (lf 125909316706469) (lf 3539297)) (node (lf 101716168335525) (lf 58829979639883) (lf 131407411962059) (lf 13422878792))) (node (node (node (lf 1433735) (lf 123157785346106) (lf 1433735) (lf 1433735)) (lf 1396149973103861798) (lf 53332287348761) (lf 16712016089)) (node (node (lf 7969822190145161576584) (lf 136354743648356) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115557187757) (lf 69825498701855) (lf 3162411)) (node (lf 11476983971) (lf 125907571876035) (lf 128108608643271) (lf 3506545)) (node (lf 102816082649251) (lf 7315497035) (lf 62129722662989) (lf 1015825))) (node (node (node (lf 10403094675) (lf 12885917760) (lf 10403094675) (lf 10403094675)) (lf 35737953558581) (lf 136904298930389) (lf 17114587327)) (node (node (lf 981871590655615122) (lf 17046683772) (lf 981871590655615122) (lf 981871590655615122)) (lf 140200686117051) (lf 140202699579551) (lf 3408193)) (node (lf 774711505958748292) (lf 56630687883331) (lf 62129454243881) (lf 3473791)) (node (lf 11879686309) (lf 14027448519) (lf 69826572574827) (lf 10201563160)))) (node (node (node (node (lf 73733) (lf 13422362676) (lf 73733) (lf 73733)) (lf 16040583343) (lf 8855446076609906966672) (lf 9372026984762365821102)) (node (node (lf 47832446984211) (lf 136353669906516) (lf 47832446984211) (lf 47832446984211)) (lf 1414164371881812010) (lf 999920078253801626) (lf 3449251)) (node (lf 14966595743) (lf 35737953509409) (lf 15369789635) (lf 3490135)) (node (lf 127005875298467) (lf 99135754527523827993837576) (lf 128108474212521) (lf 16644087928))) (node (node (node (lf 79790579942186610048679940) (lf 119858981978166) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8855301943827497320592) (lf 122610110881991) (lf 1851570)) (node (node (lf 18143619768329) (lf 14630748250) (lf 18143619768329) (lf 18143619768329)) (lf 855786745484361882) (lf 123709890977949) (lf 3490073)) (node (lf 7084274890716363292816) (lf 5033730115) (lf 1062977070778040516) (lf 3457383)) (node (lf 8560081976655523119240) (lf 120410282221763) (lf 1071986469458690250) (lf 15301927012))) (node (node (node (lf 1695919) (lf 131953878499386) (lf 1695919) (lf 1695919)) (lf 1396149973036613654) (lf 53332287332377) (lf 136904768684216)) (node (node (lf 50031738740763) (lf 131956831289446) (lf 50031738740763) (lf 50031738740763)) (lf 105565801250972) (lf 123710025195735) (lf 3391797)) (node (lf 15235113123) (lf 125908377215173) (lf 131407143297191) (lf 3219847)) (node (lf 837765199746654370) (lf 14832738507) (lf 132507057873101) (lf 100065759117336))) (node (node (node (lf 12013756563) (lf 119860189937736) (lf 12013756563) (lf 12013756563)) (lf 35737953558553) (lf 136903762026649) (lf 17114800353)) (node (lf 10805813403) (lf 140200686117023) (lf 9371954918371161129118) (lf 3522881)) (node (lf 30239321546787) (lf 127007083520195) (lf 57731139051561) (lf 11275378728)) (node (lf 15906349229) (lf 14966972619) (lf 69826572574799) (lf 102265856147496)))) (node (node (node (node (lf 1220741) (lf 15033172020) (lf 1220741) (lf 1220741)) (lf 62126769446959) (lf 119311307415701) (lf 13577312605488510992464)) (node (node (lf 118208171548823) (lf 123159664394326) (lf 118208171548823) (lf 118208171548823)) (lf 105016045559963) (lf 122060489179290) (lf 3383707)) (node (lf 12819095703) (lf 11806208974138999439392) (lf 15504007331) (lf 3490139)) (node (lf 8486322024707362447494) (lf 128107668906181) (lf 8855486620552901755048) (lf 10201653272))) (node (node (node (lf 9887797121271134814212) (lf 128655075131446) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12282388627) (lf 122060287959190) (lf 991285)) (node (node (lf 84628054252200188107210760) (lf 128657893703776) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 68723570860085) (lf 123709890928797) (lf 3178789)) (node (lf 2617548835) (lf 15235326147) (lf 1062977070777794724) (lf 3441003)) (node (lf 58827831877675) (lf 129206509461699) (lf 1071985919098699946) (lf 16644104312))) (node (node (node (lf 401425) (lf 116561118134336) (lf 401425) (lf 401425)) (lf 105015642841239) (lf 119311441764553) (lf 2089087)) (node (node (lf 102814874558611) (lf 131957099724906) (lf 102814874558611) (lf 102814874558611)) (lf 35738356211759) (lf 140202833862871) (lf 3473719)) (node (lf 29140078370853) (lf 8412670170696942895236) (lf 1071984270166769830) (lf 3441021)) (node (lf 3020251173) (lf 15906513101) (lf 132507057823949) (lf 116558433779736))) (node (node (node (lf 117108257235091) (lf 128656283091016) (lf 117108257235091) (lf 117108257235091)) (lf 31339638497305) (lf 8265118743802991411352) (lf 16712081633)) (node (lf 10805813397) (lf 140200551866543) (lf 12986944728738600517664) (lf 3342663)) (node (lf 56628003266595) (lf 118211393151171) (lf 136904835916005) (lf 12483338298)) (node (lf 7449485359) (lf 16040845519) (lf 132507192090799) (lf 117659019165736))))))
set_option maxRecDepth 524288 in
private def p1836905 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x222033c0670471019603281368277019409d4039805600e209ec065027900ee015803a86c300c449440ab805a02aa056c02d015902be01680ae833f00bc0cf419b805e066a058c02d01610d6e011835a846f019c11b413980ca04e20d0c02f03410676017819c86bb008c1b0417380460d72010c02102e505c6010817082df00840b74a2187aa288216ac02305a9298e2ca865694c308ec51e4a5f826609f418d4a5d808a0b5a52dc3c1092929661e085bc94af0e142b04a558ece198a3a6c3c10a3618242db4401878210023a0c74d0e81294e0ba83630ab91cf60b681bc8d571d7439e45d78bae176402342058d560122101c2050406093a267c4cf0cc92946269842e9117129c4454973868e0e523a5c74b0e9a1ca2349c09504e6094c3708434845308a401f86930da507f64b982ae83f707f40fd824e949f05440a782ae949b191440c4a4b86c61562524c1810a8d291e2fc8660948b07541574a4386ea1102520c4e50ce527ae30f873193d61cc251fc3bf068925be3ad8746921f0adc15780fb121d17962f0896e8bc7178c02285e48dfb1d5437e4a3d8322098a2bac575139128ee1738298947323f43318a3785ba20c251ac19704d527ee04a89fb14650c2e08f812312650c261858053061128ce04a84530865285e50b866294630e1c1f783fd0c6506d610881d8836706d40d983a8945f102c2f6856d0b8a187a516c855057a21aa497c92f004614ea515c27514530b6c1274a1d82fa28742a2495d805e2572513c58f0a7d289623084249447047c22146ab8eaa1aaa510c33d078d287e17e826a943b247c1274627844e189a50dc23b0c6d1d4e3b686b38ea61aca50bca170edd1c0e3a987029433117c47d46e38df21b8a50bc7370a89285632686848b6b16d415b4a1380ee03b2508c42f0a8a283e39b8714941b281437949d9889a2762505c5eb0b6d28262bf855a940f1464490814b0a7928163a6874a94071134500c36d08160e524ffc59112d927f616e866292ff17cc1b6897f0cc127ee370825093f315f429b49f793aa0942395c72d0e55270600880eb138127d61a989f38a6e154c1a249f18266272c4f7c4ff13db1c4439147678ece27ae3b4874493d318642db47d18fa219143e449e78516033a4f2c5ed0a891a6e34d872a8e6b02844ca45258a4a18da2d8c5b1056d1a5e39a86970eda19824f1c57f0c312786233865693bf04cc27f49dd82fa151a4edc45513b3102c27e49d785c6255c4c249d58eda1b763a986dc93a71db44e8c7530e69273e28d85b68d3726dc34d874e8dc31c5c39686e08a4b003c0088524939b089c0d549cb812a10c24e4c2270c41271e14489a2938b17bc33049c38512099a4e0c3c7093d252e16e894a8def1dcc18d869d8d3a1bda4dfc36d137b17e42a249bb899a19824dcc40b0c3d26de2058626936b17e42a349b3812a26c616d8250935f12841a384288db31b643b486b08d5b1ab402449ad8a8e26ae4ba83949353187c482c7450ed22412351c2bb06351a3e351803e8d1b1a3c346470b8eaa1c2a16ac33d07aa0d82169c2d500820b4a4d3c0750155269614189a3832206ea4d0c3df07b614da4cfc605032a156a4c9c385132526761f0835a932f265c4ce87fb0aea21ea4cec57b0ae620124cbc9971199266e289853a933309fc01a80c0932f22042bb880a8ad315a443e8577100d15a62b385690ff5265623184408e0b1d3438249938c0615624c8c5c10a6d263e28580ce931b0b9c4b1498b85c6198a4c4c17504cd261e266898585c619924c1c36d130313344b1897f927610ba389c7530e251c463b4871092fb089c0d6456b8ad625ee1b6854492f3145431b4977857e0a624bac7310ed21c024b9c6350b7125c619d83888d3f1a7c3b3866492df177c02346cd8d3a1b32363c7530d8d25b61ab853692d717cc2a2496986da10ba4a8c2e912a1259e0c8855a92cb08ec17e82b092c71334332496186fa15624afc66112861c8a4aec21300b11b5e3ae86d692b7135c21f4959920e1b0a35bc72d0d6d15362fc854c92af1db434b86dd049d255636c87690dd91aee3aa86ba87d719941f5866292a70b8c127495184760992364c7370a8d1a6634c86c8929f0f0424f475b8eba1d6a4a6c4610cad252e26486649293131421f494792861c024a2c3530845250e3b4876692831394221493f927e1de2372c69f0dc924fe3228798927b0df449c46cb8d961c1e34d870692771c4c3a9876c89a317e4331437189a20dc4217493988be110249bc7690e6124d608484c107ae0f942de493388c210fa498c53b0a720f8c2f08046925f14ec29c83e306b524a61fe8928925b184c1fe80589257062c2c5855c9253085c02c4927834e249639887690d85248e15184989243146431b491f8dbe1cde3a68736923b0c04277867292370424158491981d6126248bc09504a124560be824e9227146c31b49118a7a14dc2ca816e921f16e42df81f707b2011a356c6ad0d4b00fc349c6930d4924362f685468d1b1a34000490b8a420f0c2de4909800200fc34687550d45241e3b486d8920b1cc42a2490387822406274849491ff18d447948fd85ce198a47dc37d08751d5e1de83448d23000402486910eae1ab247cc6ad009123de19f833d0b6d23d6050844091e706442ae48f186a6109a025c01f00de03e4076804b008d) (q (ReplayFast.packedGroup 6 0xa240dc499d8c6a267258ec00b001a00b258dc44107f6104a4fcc35913f12c66036801e962f12cc45b4b1589661092589c9d112f52c4627084dd15492c3e502861e9593144c564446d88da12cc4844b0d8b0a195a563c281158d0d2e22d834a959f08f45674b0b850204cc18e4b09867a2c1e1ea8172960b2b342144ac38b022b0a350c4730ba500fe350803e96071a743974b0186ca10ba57fc45f08452bf6231842495f711f43c24af98a7214f42c9835a8ba70d5c21342238446174c3104af788c22bd62bf865695e716244b04af1814609923c8c47d0f21279e050846b13cd1d5611f823d0ea923ee23388fa8d731ae43914aef85ba29ee15d8a7a95db0b743324aeb88e62422574ca25159a1262569cad309292b9e2ea853695cb1df42de4ae3847e18da56bc4a915ad2b8616e8adf8576297a079c44d08162764079850295bb10242e3861e95b708f456cc5230c6d2b5e06a848a95ab00d41cb4ad3823a12721e8c50307a213fa568c1990ac12b3e0c98262959b03e4037801e959703e4214434b806a0e641a5839a959316044b04405880a0da41cc4ac785ba2b1615e813306351f263e48009001a002c38b488b895e222a561c51312d92b060058720957b118c55e4abf880a140a55ec0a104ca2654134823d047e108c19d802e957718d42ad4ab986ae14fa484c357084505760ae8908956f209c2f98822956b20942f788269567144c5398383125d2ac64ab86629293053c0eb46db8db61dac128866501162522557c87105b62112234c46906fa1102556c197070a2a92555c5f310d1069630f81a50c452aa623383a8954f148c0e585b8954b0034004802e8b4f16941e785a6954714542ee853c954300d41cd4a9f8a2615f429c44ad87ee2882203c4ad080d2a76205845b09f92a6e262808b12650d2e19a834a9533102c2f7861e952f118c0bdc0a1087d05e60bd81790d2112962528407880e13f254ac53b0a6e07d40b74a93934208e2548c0a104c92a3e0be89b4951b237c205887e95170d1c0ad899a9513066c0098147125d2a1e4f689d8950b2a14446844910f12a16223844d10e52a0e49d866095031a743b94a7f86da284253ec58f0a7129ee113827b063129e6173825094ef1dac3304a7587fa0e1a539c5130afe1562538c353068929be289853694db0fbc11c477b8c6a099206cc0d912111bfe113877a8003000437f46c982fa1b22535c81d098e206a534c1c70b75299e27684ef001929961f883fb074d28de16d82bd0631243e0ea890e946b025421a4a318bca011c1ac853c93eb084410a815893e706542b049a78bae16da4cfc05707ee26762df878103ad25c6018802d088125ae3f687e9145e1f72495c1330a011ee649587b8925b0b741738830925719943fa8a36925317b42d147b9908e261441745cb8f72237c2e588cc8097001c28a879700951fd617386648aa7102c01a839889eb13c41ff84f700a6048430c8553088113c627a805509e11f16028804d09f11f0e29086368f7f048405640638a3a156200ec06300391ef63dd87f504ee1f4a3ddc28104ea1f5a3dcc5c50b9a232a025c51506a60f0c21485b70f0212742ed804a8f6f22ec25388b08f6b1f8c04a88368f67004c0aa83c50b7d1ec63d784c108451ebe213810708451e5e3e884b90f2d1eae05382648f530cf41a8879c8f4f173441047a5848a00b401782688f43010c076479f806200bc2b0479d8b6e1e042f4477d82921df23cdc7d5051620423cbc48d09761e04023479587860eec246817308451e4e23987918b12195a3c7c2db04ea0c623c6c833047a08fc38d478987860d123c3c4730f0b164c32b47818b6e07b42df477f82660a0418f477d83d205ba3bdc2db04ea05f4127877792aa0c623bac56512d500563ca80148ed31e243d2475d8f0e1e823aac7810f3d1d463be87688e871e6c3ae472d8f1a1d52390c7970ea11c7e3ce87428e3b1e4c396471b8f0a1c8238bc77b0e3d1be63ba871c8dd71e4438d405b8f1e1c5a02cc7770df100ae3bf86ea803b00740154039803a00e201dc01d007500de02d8025006d003600680588017002c02c40098012016200ac7bd00291e963d980148f431ec400a479f8f5600523b4c7a700291d763e180148eab1ed400a47518f7e00523a1c7c500291cb63dd80148e431ebc00a471f8f4a005238ec79f00291c6e3dc80148e2f1edc00a46f98f420052375c7a90029013e0278014809b013400a403180620052017c02f002901460288014805b00b400a40018dd60002024c72100911a563a186948d431d4435046cf8eaa1b3a360c7550d8105163ae81448dcf1d7438e46bd8eba1b9a35cc7690e351abe37c86b88d531cb438f46a78e5a1c5a0a2c6bd028901263578048807f1a9c01f46958d5200fa000c695000115ae28e89f48a4b14744f94419806228c220bc0770a4910362f6856a86e708f451a422b8a3e267a0b2c0311259017e02f822a803300640b241638032058a0c2c02703090d2e01483728037006c1a5406180c2103220ac51f125500de00b8036881f01842074413806225c2011c02313390e3e01689a6871b00c41c7438780620e1a1c5c03107150e26018838c86bf00c41c4403d80460d7a015c02b007901a60348418847301a4209413780d2105a042c0690829007e00f8084810f007c0434089803e) (ReplayFast.packedGroup 6 0xdec2af4c418fa22a94004800d001600c42af4c3f8fa212ec25c8046987b131c4b44c3b82061092560c7d1001a2b0261cc8e905c621b261bc2e304a1285e2f9856d142d247e4f2891f04a12f963e882670aba2f942ad4c3592de187a619c0fd17e930c603680aa985f18d42ae8063185b08540cd44bd8fa212f425f80469857191c44c4c29897212720ebc5bd0b6e08440eb4c278fa2002c004800d005530962db85bb0a46308e10781d69843190c40c4c1f8fa20d5c48485370a761ebc1f281f5008d30761468a6318051a9e39c86a7089a13344b44c1b899a25fa60cc17d0ae21522507c36d08a62d045078434982f0fd41a083c4982b1f441dd8047096e037424c4c13814e09aa4fac16913e9304612182410e2d303e309867297eb04645fa406581fe0192606c5c51049302e0918c06981315f42ad4c0782361262602c5f91049300e410864110551b0636086be9803137427087c8814b02940264bff85ce095a5feca050c412fee232843a97f30f5c1e34b8f902a204c15e8b8e97ef127c24a80fd01d92fd603980ec97e7205440887d510262b1613b82db15892e463e880091639222e4138b91104512ae445888d095622ba1e9c3ed07a604da5f8c18d04c52fbe08282d697db0a2415b814f03392fae17b830110de0aec42c4be98fa2002c00680090e852f9e10481ba97cb047c1b04bc5842a2a963e88aa4977b1f442778a67001600243e5802f005a09aa12ac45304a92eb613b8bbc93f315fc4fc4ab384e6245a3d5c23f0f5511463e880f9008d095613a825482f3009c0bc440d88a210324fccac915651ea619f87a88f6718d43d944cb889a132a2efc5df13f1101e22a8406880b1134202499f87fe267a5a0c56d168127ce28f89f29743148c5d04b818c0e2e02593c23b164d29c628b8a70929308344a44b8387ea2f12296c52d175905260a48b82964301cc5904be3874a0fbc1d44b7b80e62dea5f0c7d100120034005879e92bb1f444ae4aa580162a925efc28b15f5093e173824e93570b8c0be8b948af3090431b440d8af210341b689aa97bb132425384fc93d7102c2b685ed13d62d025edc77d0b71271626689c497b308ec17e826297af11344b44bd5801e007a54cc57b15312f4e15e878e97a30b8c5ca4bcf82a2066a5e6c35315291ba6374873a88eb11d421249598312098a2bbc25312b206a2294c65304c906b62bb8035050204cc113840b0a061c9c39486c70e0628140d68aa10a5226da5e5c5d10d1d2f2639d86e312a529562f78a550ae92f1e2648984978b0d041af4bc389a625a23d4c3530f512f0630c85b896230a2c32b421f843e2c424bec57b006a0a044be4991868e26425dfc3c3092923ce2c188f2977b0b8c48b4bbb8022007a18bc317136d2ee61a1835e871b0d0c1c64bb781d60ad25dac33f06b92ece2b689b8976303ac24e4baf867e05ca5d6c33f17152eae03a8636975319143e44ba782ea15725d2c0d1019e01b40584b2d874e2cb41d44ba38b86168a583c8f7160d0016133800504c92e860ea85bc973f090412187508d531aa43b84b9d88a629fa5cdc46108452e661f28109008d2e5e0c7855a8f971f2c0058009001a1d42514c86f10b228a44214b39967212625cac26f049d2e4e40b8827103615b41b68a11172317b44124b8f8fe6208c4088827102a1bfc4094023873e008a588c2250d59000e0018b10963b000c58e4b3380062cca55ec00315792ab60018aac954b000c5524a31800628c2487c003121d013e001804e8f8b000c3e249a78006269a3cbc0030f2d0136001804c805b000c01647a580061e92028c00300a100be001802e92e3000c4b84031800600c23cfc0030f3d179600185e48baf000c2eb4931800624c2488c0031221011e0018046971b042407e82b297170f8c0b94b8989a619825c2c00317092e1e1ea83c4970b11844b84b8383d2075a5c0c51b0ac10a0e14182e914c12dfe141826896fb025405d423987e208e25bdc11901591356263842e8443139c21f4093812613542184161844205840d34b79815209aa4c4c08b13112dde269843096eb022c16c826496e7134c3324b71898e10c258fc58b163d2dbe24a83ff0b6d2db630684e90ce52dae1048236800f18ac339400584260672001c0050006001c5b4cb510e2d2d9e3ad86ee96cb089c5b1c40b0c492d8623184268b0f161c2ad403f83a60ada01bc03f006d2d7e10b830e96bb074c17f82b6813309bc170809904a105760af815c8d4709bc16d86a296b717bc3314abf8b16195a265c4cb157d1b6605e86d904a52d660be8b5786da1a4a5aac9070e452d4e0cd8560969b191438b43b3866e0eca374c6e304a51a564838252859b1a5437482cc8e432d343904b518c8a1d0a5a7c4c713b12d3631c8742969718f43904b49824604741594b478e0e1bd25a2c5590aba18140cd4b43871e01541af478f844e1e3a5a0c36d13c92cfe0898138967b25a44f689da9677192438b4b3987ee1272581cb0306352cde08b8138966b11742124b338bba176c0234b318866283c2a44b2f92ea0e6212ac17d012a0db42b8803514661c5438c86990d5e1b8c0d580bf062a0952596c33b071907ae15881eb056d2cae15e86fe825b0b2c096831e96532c542598acd09321e5424e4b2785fa0aba592c46108752c8e3988620964304640554b1f8322))) (q (ReplayFast.packedGroup 6 0x3262414c0530026003c0b980431051329e5408ac6993310942068c80905303b464045cb8b9620a446848978a4632420edc14d0026076c44785190a66225c64a800b01d2048c24b8a21077607541ad85b90b02164430c4c958482084c0e7c1cf02b1225e17f8301001520a647185c311cd076e41481db0b26225a648c217041e16e259ec645171d076e009835d05aa0ed402181da9053004c1ad804307aa076c1dac1230236125a0edc00f01da12720a6c14d03b60ed41cf8055001e2ce4212840d81f203b21dac14d076a20a420649bf8b1e250664b89218c8a2396411881b103e20b441388170d4e224a414c05500ae0c44318c5190c6119f62c7863f8c7e19ee32288288c6308f431b440d80aa0534009800f02e6010c0768b38876b076c0a6805700aa003c2748903092a2ce41da83f507f203b407c840d08970e7c212440d80260d1c0b98519084a18c433d86970c9e18dc11e83070cfa112c47288eb110a22ac47188c511b6102c20648e58c72236444188e11152230c5a088ad8e6228ba449c823103620945a088168d2f15840a886368cf7146431b823d0cf60c1a318c9410c6e118c11e838e83b7004c44785190a66076c1da849b95f2225a225c8e50c72239a044c0cd019e03fc04441db911e14cc28c814d00ae0154009800f12020c44186823d0c62225c57c828700860114076849b098a138c26c83ff0b6e076c0ac817504c2010c2c98595003a163c0078563192e3254044844b019a111434b444b88961a5e456864311261a5c44848ad967a22b2318c23d0a66146402b80130e9a16040cb835b02b201140ed43a191de238c34b88da829b0904490814d0026233c2cc817307aa240424a84e3098a2e842c2859905b2158c61586650eda274462388851156238c4df88da8643311c650414d848224841208c911932326c59c829f01c60aac318800f0642138c1fb84d9174232941cf83a10b3a0d54212814d008d32966238c97910a325c4734ca38c822332190c2411922326459c829f01c60aac009800f092a0ed41fa8173008e2c941cf83a10b3a10940a6c321029a18da650c8d10c9220aa64fc8ef115613344624c9d917a1334451432591d2229c26688c08643015c02a81f900ce0c8419282e9174a007a64dc51f0c6d3266647888e992f23bc45588e3118a236c3538b40967b231c443889b11ba12bc59e4c9591d2235c34b88de9927235c1b68880833f067c0ac4c2b91a61924416488f911e30ac4684c8d8c96226244bcc8d0c72190c44b463f91d618fc4154631848224842748c9105de09040078b3905560a7c07184950c6e0ed40a68baf0b3a18c2447c6410c86223a225cc9308961f7c227888c8897111c22587e49927227c44484570fc132464678c8f8a3215e2646c8eb0c7b18f444c48298c7220a2467c8cf0c7718fc31d48cf919e19044754c8b97d2190402d49a7808e0eec4d34c89823e046415b40b1823201cc0584c8789762892642c6451059320e0688a6300392ee62898441087e0fec5dc4c7189c213740058c7099032ce4510849c98ff181c3394c6f8a26160c0b4892e93232814382861f13220e5260ac43b087e0e1404f8b90806f04c40998036977b144c2c1855a81b3035406c4b79943224f427784ed17212c7604e807894af144c2c08c1e88871fbc47385531189080610084ef09da19bc3358443177a18d45f0444389de13b4221819914ae18d411e8c750ac1295e0cc826b16f210e44f94443847e00240cc8c12840308040078c6f08860c0c1828c40888731bc11f86730aae304a100c2010ce630541b98c750885153e017826a84030c0c182866d14ae31042a780510a3a080413085608a9f2c742a74c7d847a0132142c0a1050a09a263dc4270f5e007a062c429018a108a284c50918f523fe2c6837711fd31ee283842298f312f42128c67003d0806006837f0401310e3088c428b0f18042c34c75870600c260ac0a918292de65bc826b182630546328c7500592de61828b7898ef0b1c18d48f38a2623ca63ac3830ac131ce17482b098e30024006871e98df029c2214c6d8786075a620c383070a00240184a57832e147c005861114ad153e6208be10a9e110a5fec5c517f908de0dd81b903de08da635c60d0ce531a602383590845319e02180ff010a1442632c51f0a3a00b2631c471097a1092630c1990606098a60ac6110c262e42100ca670885077e17e867282c7136c60a413f827e08040ef816292bf257c2804c5f82a2052c0db4c5d8322099a318c05700aa011c07783c10c5e019c2f181f88c5f18c431781f88d8328945cd810507c6011a0c2c499092a038c1dd804682c70614360816298b70a2c1448038981f167423982890cad26d61818c0e8d2f17e434b89b498b319244504c57844e2c2a62ac641114129d62ad8a750ab9314e322881a83a307440054c518ac2156c2c08386989f0b441678046989b0eb43564c4b85d2098a0bbc27502ee254a624c1c9055d18ee31d8820988f19045ccc64510411f463e88b9880071f440014b1d8fa22c72599c7d116652ab63e88aac94631f44518490f8fa2243a4d3c7d1134d002e3e8800a80131f44004400d8fa20032533c7d114cd17963e885e48baf1f442eb41658fa20592498c7d1126100e63e8803880771f4401d43618fa20d82023c7d1008d3116340886e9887) (q (ReplayFast.packedGroup 6 0x127a177c2ff05de019c14e86368557163c2cc8172853f127c155829f0c5d1d7619f833d0b7a324447b82ab093e048c3ae493985fe13a400647518ea2127a3fbc1cd0b791c8645284cd117d1c7e2718b90829b048c0a646718c6e090c1208970880309040b8434f915620ac4218ab30fdd0c46274860d08010bde272843a85eb32440e685b90b7a0f0430c429d854e0a740fc41d780560f8416c83210a5614cc0eb8c9105ee0d3c31f858f0afe164c57c8421187e0bd4188830b0936191449c449b905a209c41188170c7a206a186c84f105e1fdc42d88131092214c42587d902fa13342268b5685eb324439086370e3e0bd4186434f8026034c4cf81230019008e20e802285ef075c190852b192214cc01583e10ce2034c31f858f0afe165457c84bb187e18dc4bb834f05ee1c7c24d434f860e278c3228beb069d278e5c7882a92ef0c1417a823d061b08fc1864671891a19c42db44b78966308224dc2451426253c00440d380220f0c06941d78642075c194c3531841097e25b804683af075c01583210a56126c2598357084210744bb863f0afe26fc09184e30c6e0d7c220825f071e0c241478329190525de33781d78056075c008833d01a524e644288ab11b6239c31e88ee83af0c84015849b096610740eb867d0c7e15fc1ab82d9137e10ec1b18939110a236c4738a1711dd24e66428645104e208c50b88168cfb19f419041d78056126c25d83210a5605340eb863f0c6e284c24f8a2100ae19e418349039126209a467c8e3110a22ac46d8b4111cd126e19085330a5600ac1f0849a9113056402747c597522fa20ebc30303ae0bd431b475d87fe0032390cadb0c751c7e0e5800b0a46296231dc11f0236013411f807888972cf442c886f10560eee15d834e86bb0afc15e8814869f2164421886f11b6239c37f880c85eb08f411f805083af0534510800901a7034c24f414d80aa046c510849e81a703f408d80ec8057053417a802b064214ac64881d706a6302c1dd834f19320144069858f0afe18641ae43bb869e19c41aec5b9054e18da1a7c499055225e20ebc2f5064214ac648802b029a0eec0918c9903ae164c1a78b4a83af0eec091802b05ea0c842958c910896053444481d707fe00341ae80d288970c84295802b05ea0eec33885b9054e25e21ddc02b05ea05345df89190eb90ed659d805a873f191441342d58b32162430c41d78b760aac24e402b83ae0b541a9814d18160bd42958c910056267c004830d97521d0a069c0090e4100ae64882d90932125418680d301da0f040158041184616e43a185eb0cda1c7c3e489770d7a1dac331435d8b1e278a16ac2f503ae14ac648814d06ba048c4cf800d05aa164c0918cb486bb0bd40eb852b192205345df8c070eba0c3652d800885ab222465f835a83af0d740a682f505aa302c1da81d70022002459c83ff03b6112c1dd41d786ba053417a82d51816233c18681d7073e0d3465480510f8a1a0c31d41d796121274076804300822ebc0eb48cf86ba053417a8c0b120600340048c8a87772c1c6128172876b125424c8b0903b6112a1aec14d05ea0b546058057042e083c1048cbd11ee2c1c1dd804f073e0e7421281db00da126449c866f09f2233c2ce81710d0618e216ac2d5076a32f41ae8495133e0ffc5da8c25808a30921aec2d506ba127265fc04503ad32f610b8a6918490bd619082f50a5632043a8c2a90c6d1c763a8871f0e3a005402c86eb081a32ee4e984d09647089c2f685c5164532d600680091695326600483f71761164648c8cb309290bd62c88cbb0642053417a8c2106a60d5c31f857f19320c4402b804f14420d7c65a8cbd0d0613e265eca2508c201b42204cb58afe32bc5928ca788de26fa64cc57f05e21a0c4df84611952329a55ac8e31086236c547880c91c33214477489b956a20b2444c3d5067a0d6a344c8530be6215a17acc810b220bd4190852b029a18dc03b82448d0f230445e88bf107210344014591997632d4186814d06120c84295859106a62b8c027463981020b4c0fc80468b2332f42628cb506420b642c8858f0afe164c31c8687113223bc45588e7110a236c224897e8d0f190c44d8873112a2224448863d86da285a31cc4d70d15164665a8cbd06421a242958cbb061a085c10980571932158416c85630b22238431c863c8b23164434346398c722382344c4d70d1132f665d8cb5061a015c510849491c323b4470888311522364268836d13a626f265ac66f19691d763a186430eb92d2e5a5875c9977015451083b499730aec14c4c219842192e44c864b105530863228c20996f015c1834cb5864214ac0a686370932125403b8cb295831f1419f86368c7718ec5604cb394420cf40284cb18d0618fa657ccab092d30166028822995b238c421882b1156236c3f785f9156627543344cab83b61092654c4e3001a00244b84ca7887e10ec5c880a706fe00c264cc39d16a532566538aec96a70cec1c3490d91c617e446d482982e207e23d0c58b16a510360be890c86bb003400487a106b9076e037840c829b0534605800b03b60c8428c85331929076e0a681db1816002c1078217105214642dc8c990c9e18fa5acc88511c6236c45588e70fde225c4214a0f91ae202c44088410fda2d644534897812a283a21bc437070d20a644b81db00a620a41cf8c99801e) (ReplayFast.packedGroup 6 0x16c30c889716d118660158023120a18644bb86190056008c482863f07ee16d45848589054218da30cc02b0046241431f852b0afe2dbc15089788927016c31f80230b1e1664584862a80b7008c01588bb00b60e7648c8b6885ab186416a857f1611016e33e802b004622ec31f84930cee0e7427288970e5a1bac3b480150e2e25d402d499f855a16f24bac3470ac614ac2ca859312f2286c02c871b173e102c226836d02fa0e5438089370a91124e0158023117625d4249897797620ed2249c4930562090c1da49758cfa00ac01188bb0c7e14ac2bf8b6f13d2124c15882b30486074c02687c492af163c190462b893a0a9431585ba920b2e8424981ce8b6b18d424985b49177090452242a184860a840278bc0839f09040e7489789d6090c0758b5d1931221e0eb86608e9b125424c83d501c6011a1cec74d0056267c303839d14820e1a409c51f0af11c7e12081c58a3e071431ec195001514ce0be89ac866328044ba88ce80b7192402d432d98722102186c86905c620f20fccb3b1069073e0ea82b683971db44e888ce838b073c00541358b6e2b0430c40cf8c8222ea01ec19904c5008e190863f0b26165400e857f0b1e14cc295803d0ac630840678023084230fc259830d199a2384317830f0c7a0a3c06880cd065a0cc409a809d03f225c40e281cb0e3e075c1b187f0861f216446d88e7101a20ac421830f02fa17cc47e827112ad18f640982e78c8a209c41187f30faa20440be85f304f20b9c4ab88fc8c5f238431e8c530c8a18bc40b844d103d1fc63228817104e208c40f8825120a28ba186c4b30b1e1a2a067cc2106b218fc2c985950afe163c295803d0ac60c340678977194e1092067c0cf088a118423788e10c5e231446d888511ce306c455462f98a6191440b88271046306c40f40cf999a033c21242579102229c41387ed08a6283a067cb6f0c5e1264262835f019e2ed4220875d01161d442f587f111b620344778843061e05f433089d504ad1fc664286610eda274432288230db31fcc4ee8810819f2dbc3178499098a01ec00e868309f2045c09086d9051e033a36cccbf0db2231446d888511561fc447746d9997e314c32286d9102e208c40f87f1889a25fa36cc8dd101e221c41688450fe205f401a8271012a114c36c430d98420d6431f85930b2a15fc2c785330a5600f42b1830d112e2cf417788ee994f10046408a2100aa076a4bbc5930afe118465348978a563332186cb6f06be0c3423089770d150c36666889708ee11bc18689e30c8a0eea44bcccd16de0b4c2b184250c5e1264262863700e209140aa85b90bd6186410581f9008e020c44b88db101a23bc437884302fa1eec4eb489798a6225c3dc876d0dba333c4248b1310a5333e32288230fe620545158810999b18dc665c23d047e2ea43a143f1810a01541f88cae999321ac41f88d50dfe20224f4cac116de27a244bc85b11ba23a440788711656211201ec63f112e15fc2c48b0902e600f41f084010c9e109244bc8970641331e4648649104521463208850912f18fc33c889690ab2124429885510ad32fe44088c1114e209c2268a0e912f18fc29586370b2a163c6628897105632fc1dd489797522cf242ac84b0fb220bc44b8854998b2164409c6451025330e004800b04890eee1dd886e998317cc4fe4b4b94562d2c36f4a2b82fa28aa65fc23d047e1d0a17bc2f714820ff41af4a0191b622ac47388c5140222125abc35d16ae204a65eca8113f932d65768aab0cc132964168c9190262bb440a42ef956a274c1774c8b954a2e441344c7d87f60d7a612c6451045308e2e286208c7b239c46d88ab110a0c3c31e407380e600b2606cc0d104d2abe557885a892f048424b4c078e0a2a82423c2e3108d125e08c8496954f2a9c3304beb8c8a23f44084b6f87822dba444c1d111112aae555886c8c5f18bc0ed4bb580aa18bc2738498975308f411f8b4c89b30f0426c8494911316e45e288890c312e3e45189cb0fd1078e31281e30c3d2d5e163884696971cdc60c4b3b906625a441e4b078a462be6036802c958316dc10885bc954f2a9c2f988410fea215a553c8530fea20f20c3c18702b1296e0b381588c5f014c30c862e94b3014c30c4a13847e31f24cfcc7f0a361d34275866b170216e41068be092ef135c21d483b8c8220ea49cc645103d223e42382e3105d1d76220806d12e11d4629181d10b711c7629181cb0b7918be06e80e70c5e011a200c49508021272317caa7009917e645588db12d22212200c11d03b50ca60cc826a861f2164173884285df216446d88e3108617e447e4111892e14440888cae853f2c240b983e109290a7642c82dd10dd08d65f9881e80570bbc194802a83af075c2f985ef11a9075e46b85f911bd00ae0eb82ef0eba053419f833b067a004c31f802b111e12cc20e834d046a0bd414e800d0e3e329450d87a10c6e0ffc317429d85d61a2a11ac63f05de004c2cd81710056223c61f81d70c7e0bbc19f8a1b0eba053419e833b0cea12cc200830f046a107438f801300220a74560829e8803166c104863708020a7217ac9390ea10bbe31f81d700560f84155871d064214ac299857f0b2a2be461f82ef05e91c7601583e10c7e0aac0eb83210a5614cc2ca8af9187e0bbc2b182d90afe165450d86370486090438e471f964a1c7c220462f8552)))) (q (q (ReplayFast.packedGroup 6 0xde00b80368d2f147c34b4c67820e319a638cafb190531be28a8c9c989310846534c2f802631ba5e0c013185d11c62388bc0889311244b44c3d8c1e3122069c0d3177d1b060fb86c0970f0f942f349f58a3227d2556c44d187923e60cc8aac80b70a5402d47d18626337a21bc3fb086d137e26f8c7087670f341d945df8a26177a2fac33d170d151e0fb87d082ff1a9434788f902fe1a320c4c95903120c0c11b417f8bea05fc2a34ce58306151a671c4cd148d22262ea8888971f2e3c41e4b6f88ce10fc5b7843a956711ac32b46bb95be255455940db8d76036a405cce30ae215b44054ce3910215bc3fd4b11907228ac401447b88f62c42670c6450fa9337e66082770fa9052656081490b793376651867299b7040c0924cd9829614e2669c955136709dc4d94cc184de09cc3ed4cb399a623025cfc0cf11892e561488656900b15c440248a1973e2282551c8210fe615d440a4a55802232cc24f4903814e001233ec5c314a918be31783f1984a236a088c3f1022118be33e863f064216543178cd9172a18fc19080071842335433e859319822a8c32288ad904e207c40b8903115a2092551c63f064233640038c210a2a18dc3278423084e30fc0388aa302d6091266cc63f0642001c6108cd50cfa164c3178cc10b2a158c33c8cd910b2239c442880d115620ac462886f08160db422682bb044e335c23b8423084e30fc03f8cdb119e238c4e885ed0e92189266dcb05154605ac3a14cd98c7e0c840038c2119aa19f42c98cc10ac62ea432288171036222c65bc36d0fe12ea628a8b05175218da5caccb710551dde3bb8b9499af239c11388c50fde110c5a3cb470efd18be31f83210b2618bc6688c208c5f18fc1908593000e19f46108cd5137e18bc28a8b05199932de33c83bb877621620d0c2130341324e47385f311dd233646685f311a5296602a8a5896970f942f4486d93a232dc015454990ae229c4058881192621045a5886c81db1524076838899ab12cc23784229983330431f4cd3900620e45958864965f2cbc2a24cc18c9e3302668c4611981333e0a3802e9983330421f4cc9802202aa660c43b170630ca65fcc05105932de36e89d112f60f52619c4951866127a4b7c2bd139225bc32e4cb387f20f1a41fc86d108228ac405480991aa21ac41f8a2b1011328e02a8cb6877b0c0c33940ed80aa00441de80ed093d28b65168cc88c2b01540298614960b2c142ee8aa303d307a44854b0587862efc582890e993b12ec61f8b33154607a42dc4c9987821e02639c30109860132444c5151111309e1eb849e857f1f2415f8c2698db2b7c4154bb7829214f23a6c3c1176d123e247874c96fb21bc462884311561fbc0998b7c98930bfc280804e82af14841e18156987302740164c1b880210a2608c76d0dba2eb237bc6f709a12ff6075805097930f0c0274bc181062c525dbc78103092c76075824316392ed6473886f198221625cfc6411155083e10782b092b308f44ac402984760ba46278028963b01fc58e47898a4622243c4800a921f004c2908c6c8f1317fc3a8470f8a420f0c3c0440f8e1e103a280c5230482243a261c2430985103e47c840f025614020c2cc3f030900a615882af01c600a205dc08b0175152629087888053073402340278052009c2a44b6f814e0dd40184a8d93fa089c5fe876e91bf237c45f8a8d0c3d2d464e989dc89b7136c24c4b0f8e821dba582c49f01fa2cca04dc09b00592a3e4ba8c3f160901f603e8178800f14c400349ad989e26b2522c40b161d0cb63328661065a17cc1864a0f83ae198a500ca05145d27a64e888cf0c8a240a4d6c23b18e525de61f8b3892eb30fc24c471b8e362402496c88506da22aa390c17d17922a3a34fc9430d3e327426887209247090c5db490587860d142db889787fa04d2261c0eb123207ac158849f187e097c08483d7098516be3be85af02dd12d611d8b9e84bf12d412f4889878217f42db474d83d630fa38dc3bd00a11bae0f982d68b5f07cc15945338a2e1464016443d800e18fc150c57f0641072600680e9093d001e0038c2080b724b4557402b8ffe228c4ee8834804719144124007864216bc0e4802b0c7e19cc2f5800700b612cc20e83470ac616542c9835305560bdc01182410476090c5cf80150ed21c6c375872d00b21134205836d0a650726190863f00b612cc33e8c3f083a16bc015852b0b260d4c01181c90e9a03ac4a0843d04820aaa0e4c7f7039a12441e081c903d60a84159443d806200b421e474d893e07240f58243196518ae65188e68c330e7c47345af98420c8402d8c3f0056123c155835300460724249c24316a23042199c65106650f5642487fb10fa20cc515885c85ab08441068560839309040e482b680b7016c61082a586a60c820cfc86b130a20fa0abcad316de2b04006405b8c7e008c02d815705aa125424c85910e9a248c51082a5193607cc02b83210a5616540cf43b58d4e25ea16ac02302ae016c256849d05460c84155c52b0c6d067e50d819e82af016c011802b02ae16443a682411891055e1558241055e055c31b42ab895a07165d88b6880b718fc011802b00b6124c48c84950932061449180e9054a07cc0e286730b5e18da0e2c3d505560f0401182d50a46071444442d587aa0aac1e0804f05aa16e429583b4892700ac01189050926) (q (ReplayFast.packedGroup 6 0x2f1467b41f999460c1c4ae8be6836319d433b867909ca13a4275866f0cd607e43a884771056236c47388c511562fa41dd829119ce2e5432b88d1110a102c1b685c311c61e542ba84bb187e2cdc11681b1174908b60e3822d04311d463a883210b260e8a3a8c4770d760c8428a86370f2e109403f8083048a2ccc3a84575880210920fcc67903f20c7e659886e83f319e433b8675098a1394335831f0aea14543cb8aeb03f2216447388c510861fbc45588850266113c4d9840b16aa140a0fcc6790cee1314272866b063e15d428a879715d607e445e889f1072213c3f2887905b609dc1b689fa83f319dc33a84e50fda19e4262866b063e15d428a879715d6201c33b867509ca1fb433c84c50cd60c7c2ba85150f2e2bac67081f9158a1bc436e89b318a507e60998833106a102c22985030e4e1c4c0fc45758aea320c43745758f7a216446288430fde22ac22785748f7b21443de80ce900f212c429882f109234b43ec47bd9a2220ec56286f10dba26cc62a431f89d2139426286750cee19e4190831f0b2a0e8c3de8b58874711cc5758357183e12e41c6813707451ef633b867509ca1aee32287bc8a93210c16d86ba863f00e4420885516b2152418f8a2d0bda201c434484188e6164c5758b2d097204da3f6c7ed108223044538857107b334c56245658b96159446d48078fd2201c4518853107a334c5e94d2d889e04cc1b6840b146a34ae4f685028d77216443788c510861fbc41586bb115532ce322881498ef2c242dd852d961214b42df456591ce15944684b638e622d924aac25112aa31da4d4c7f90dd220c24b5c52d087922b61a98a950caa31ea436c96b0fc91ef64568822863f21545ac8549145a171443682bd0f7a0c7a436c86910ca2d8c43045498a92235a18fc80b145a171443687e9100e22f4434822702660c7a436ca2d101632cc4368749145e26a442e4d298bc610f24a7c4e9129d154e227856f0aa51ba61b6817d04f202543748c18972f182c5cb4d27870e34321adc92f152a05bc022835a97cb06441448be5147934962e085370b95348e30585be835b21bc4068885118a06b43f749f38026002c1c3861313e5335e437880d19ae2212690c6dd1a0133a6029804d0486082a115c22b0015309e43782e310852c3e4158bd110dd27061fd83ff0ab1082e67482b6840f082c103855a84230834108855a8bb307342ec85b8923303ac4e0891894bb010c52e49c1984e27022d1cd0d12ba0d842ad40318b462c3c331402f805e00c42ae475787021d5a530c28914c134362ae8bc50ab110562c58387082a343268fc3f907ea156268ac55b07fa1572686c387005e15725f8c9ab172234524d5c28917e123a61fa83a291bb34443f7480f8ade27223bbc8db11de239c437880d1086238c68689d308190b1e46e88e910e22114416880f058e089c0be87768d93236c47788e7108626ac4068c930dbe15bc36440518a2e1464028480599d633d22b4c56910f620144644d1d812a1f6a68dc81b0c8a22aa68cc0131529345e28a81cd166616f268ac23b0512270c4ae82649a2707d429b83d9008d344632087e69a1f15b465d454f991e08ec50d85170a66153a0fac53b03ea14da686c1d71315342e45588db110a1fbc40682551085341668280e90986073c0264d0580a601540e44ce78522298a48ec055123a0c04673861499f7236c406884302fa0e82548c0a1051633cc5484b11909e2c444324ad98b36240a107c20f056926ae46d882b10de20344d588428af310fc21d809d06ea14cc2bc8970815302a45c84a4392e202ac52146f791b623143f7886f1086238c099827705c61bda332c24115b10c360cf830d0cc9115e21d843f19f60de4682445588aa21cc22b87dc88ab115422d87de99f310ec21f8b8319f134263ea86450fdd067e523819e9a0f210c1edc64510210e9e1d383a507b604da423c25114f2211a2cec59d12070a44559408992060222552caa5046d202e40588d7100e15ec43e4d0596422fe624f8bf90931017627184e7001601725f8c23b05f22fc265dccbb1379340e13782750fe53406137825099ff1cc42064cfd82da14e267dc43b087e0d0467ccb21093d33de10581ba99eb07dc16b4cf392ba099a469c8d3119a26ea678c3c1093933be1478afa8acb21bc4718843101a17b42b24ced85fa2562639c4eb18e533ae0218cea93d7239c44289eb11c533ae02085e696c727ac42e44af895e27c250fc7311391169e29e843d0a71070e0e185a68f9715b45b144b5954a00345c887cb096a287a674c1eb03b130f62058c3c9323102c4c84c3d843e18922a9c36d0aa528362c78ae6863f1884506831e8ccf04bc27f43158eda1d2439385030cce0c5431249c38476270a5aecc3d048603ac5ae4ce781d2073c66fc05309d607246394ca988fa2e562ce8b9483930f0c0e44c3d8c1e074c61e8521194f0f0c2df4bed847609945f6826a993b11e43c24c838c82219a573c51515cd15d64e586e1136515962b285750e6227724d4c8330dfe1fea2e1c5650bda170c4d443df87be04da4dfc57f137d2a362f78a8c835b116c0d64903801e240a02ec4e7195100de02e80368acf159c4bd440d8ade1032360c5470d81304e11f8c12937f164c4df48ad8a8222b23bbc26f0eed260e226898285eb0c0417a4903847e240a390c27b0e41) (ReplayFast.packedGroup 6 0x16e2025c6070a3631fc02580d3070e2e042ac869704261e82027c03d001a005448986070a3613a4275879713e62f84214840100e22f22006c0151226181c28d866516ba090c38b879f001a072201ec009002a19e401e83210a2615fc31b804f00a20d4c033804b17f22d4c69380770aba014c20a8bce80cf13a42758d2680a307d429d8c3f029610a40388244809f005428986370afe204c121802f06a607d429d8537152a30fc0d7874d0852161c675801e809b063c2af403d802a00f419085130afe2bd41a98637083a320403b802f02a234545a9855c807b005433a803d0642144c2bf81f50a6e30fc21485e707b21002025c61119b900f600a867910260c84289857f15ea18dc0fa847704862a5461f8a8f0cea19ac01d8bbd0e3613ac0c78aa48013005404c80090a36181c5718a1b0f3e0f0c3c08675187e1ea460d4009802a026401e828b05120024289857f15c622b40174009807a00540048b09009601342748b53009e12e43298574809f05cc5d7800d0c262b42026c549053e147431b825b0ca21572025cb09002a02641258a1b0a3a2ebc14f84b909d213ac5d8804f09690026144828b0096194c00a809902e2108c2138c7b09722b3411f806d009a13a4275800906060ca2026c0110cf22fe402b867503ba019c2f1863880970a2c17e823b0ca6108c63d848f098500f600a809901da00ec01e85130afe2b8c017835300962a5201ec01501da00f4584804d083a320424a8ad312022dec3278b531a1a19bc3bd404d961a34a432b403d802a03b4026803b00a201a427484eb0c9e19bc3358c8b03322aec01e4069802a026433c89b50c9e19d42f1805900ce0b4c0348a8e81db005423b80e795ea0c8204cc23d193501a60ee882880b3064411b4051802a195c2138c7b047e2b8c036855104cd013617e8a1b0476147c1328c6116f6082a00ac051002a13940268b6f0c620c82026c01509ca2c94230805119a20bf450d834305ed005602886750cee005419084730f0a164c1ab8c5b17c60e8a019cb7b04d5005602886750cee19e400a88db11ce21bc46288ab110a0db4226856d006603d456d8859009a1454073882b15c60aec3a18cd706a62c141448098809b005401980f510b219dc46288ab110a113446d836d00a219d433c818d00b20a2404c804c80b3239c46d88850ada21bc66b82bb105500ce33b8015118a19d447388850816236c2b688ab089a0db433c886f00a2238c46789eb066217b44e885cb068e2cbc3a480e700662d9440685950512012e04c82f4802b014412586750cee19e435d830715b60c8428a80e70c6e2b8c02582890ca2096440588ad152a2db40278a130eaa1e3400a80590df21cb43b48347057e11342058227168e2a82025c32100a21aec28a8ae30c6e2b6c18380690cde19ac02587a480d314540288ae315b60c1c5d483531699013633a8051060e06341168657009a0a7c20e8bbe809b19e40288675060e0634116803b031219dc5478045008201a4076838b06220f4c20b8a1315e201321e9c30506062a92116c59f013218ba0c6c051060e19d423b828b0cae167c31784e909d619bc3358795191615d40c6822d187d0c1e12582fd16ba19945b6830684f709ec3e942f5951e05b40de81f10a7d039e02884770516195c0038423084e01fc073862f09d213ac337848d0712322c5388acf009d039e17e854e813313a4275866f191606341348263047e1efa006c4e909d60032028c6750cee19e407382f510de231407a805109ca118459283630132115c5ca85790ac9026647388db11c617b44428cf90ada102c4f289d10e92187c5b285cb19ce2032028c0e705ea03d433a8677013211cc028832081eb2d7433286490e2e2fa204cc67705ea231433a88e7110a102c46d856d115611341b688430cf221bc3e087cf0f32233c4f588e30e721cec4e885cb0b8e17242f686b70e561b8c3a48b2f16ca20ac01b880d04de026428284cb0e9a2df407a8c3c85eb039c33a83d309ca1184499891d0f7a0bd422b857906410bd607383d309ca24cc33a891d0f7a2c941b184610cee33e45c18b1d0642323c673853312e2202c17a8a410bd61fc23decb5d0cca1c5c5c8454986760a7a1e9c0e70cea19dc190854908e601462c98357183e0e8c274805101d6127c1e988e88a93039c1908c8f0d7619142a446bb8cea19dc35d474d88ee339a398c731101d1c5e274860d07821d3424f852117f915263248b5d0a921f2429084e90c1a1d3209cc13901fe30ea324c05519bd15265ae8c730e2e1f24075894e860f337c25a41b1902e192443d40e78cea19e40d8862f01ce11dc32b82910895039e0d8862f01ce11846688457064207e628a8c1e81cf19dc33c80e703b721642a4886e81cf039c1908473036218bc33a86770cf22bac1ab83a3183e12e421380551946145402881db14aa19ca073c03b036218bc33a867906421ef40fc8673060e185428a863701ce127c4ba85a919f90c1e0d886790c5e00ec19087bd03f219cc33a86770d7614545b6860f198618da0fccca303f2046c4ba816d060e14542ee8538860f046c0a68bf90a2e07d20fccca3060e25740fc82090ca606dc0b68975187e32aa3dec6750cf22cf2073c51501ba039c5998cd904891d460088013048a1f0a20bc6730c5e170c5b683f9093e105c5fb45c3954a))) (q (q (ReplayFast.packedGroup 6 0x15ec5b2490f86c623ca480c65f0d1523a64e28767153102f604581c280fb09fc05f80bd025201f2241c3790266120c28148ad8a2a175453e488f8b16240a438c7670cc1215e581837890ab25ec4e98b8890a7004c28f8a7490a311cc0fc48478a2a14dc29c81490efa17d41fc85b8848714543328979152a090c1a98b68908b00f454a48418cae1664345483b9a2a157453a8b531a311556009800f199e155429c45fd8bfa17fc3e2482f88ce10fa1ecc5b90b7e0f641e247b5885e10cc26387b4807f0be401f4829870a2704592480f950e2ab2403c5f317111fb63b68bc68f9713bc3e2474b8e9613f23e4c8270faa207c40a881706f3102c1bc4449902e112440d47bf89763082305c46f0f2e10944a285c381022da21cec06d18f508de5df839c83cf08dc02985c282cf059c0f38a5a84331f140ca81d10c1608623dcc51d07061e8621d84dd0f1f11043c7843a8f2f12f463446238e96188a3bac2ed0f89158663a85610eea257230bc55b1a2a185a3bac12314451bde06e849c8c07181430187c48da7134c45b46d1802231ea367c14703350c165b9893b16ed0c0e438800910c50966181830504b21f1208fc9490b7d00be183802f032223cc1b0811f04ce0e0c5094611987e306a2c1c57b0d321c144e68a53072d141622789f087c70f8c21144d1884610941f18450874f11841be8589143229941d343798266116c28242c5808a05ba161c5830a2615720f3c1e7036d0ae60be8ab083872ddc2698a82833f134c4bf4183898e27c20c0c64b064223143cb886f0fde04cc421827711de0b8c3e787991056184414a868b0c36163c32b829303461e8446d82b90dba2c3c68081810306022c49984c506f2238c48686f7033e1b6c16182c50ee61aac34e831d00be1b4436986cf03861a921bcc58f141a07e42be42b991b620ac3f7884305c61bc43b68a5f178e134415c88b711c61ee41bc46a786da1a9c3ba47bd8cae166c34547b98616139c68243798f720de43328be903a6248c63d8a43015615f21bcc3fb06f233e23dcc43b0882139c2718b2117220e3c10747b3884e0f8451247a18b0a09b434087a108c219fc3d98675084e184401e83208f431a043d047b38d021e94136867f0cea184423086370ce201c41528c7a8f4b144c19047a18cea1e5c33f88c48f3f1a04149479789f60cd619a88aa8f2b027c04e822b00591e3e21c81211a1902a62898a73185a1572017c8f3070606442c185131a2a0c1c609802f047a0dcc4fa80a88f1b0a24531477b899a131c4228009106d1da651284270eab0d64260455388c22e6c212857d0cce30c4273843a8a9315242a94543844e15b420580350266141439387290d8e1c0c50289cd0732150c3e547438be60ed62b683b48e7b01a466a473594e60e0c56485130afe27e40a381af06b51cb62378b148e370104260471791de132445b43358fde21bc19a88428e23227c45584a711390cd64778c9f06691be66088986866b30444c241778a3a1be2000c03502661acc36e8703017e05dc1cc8aa10696023419a80008df30cec5a246bb8e062a8202dcaaf00b6223a34bc7b511391a4641b82e310c519be3f0889f13be218215fc3310c060afa336c2bd0cb9199e2be841300aa30c2324c28b152e2af40508735047a0fec1858cf28c7307ac5f782b08c6726141718d210ed9184647788c50fde210c415886f10b22b842e3c6ed12861bc436e87b91536211a2c6c579186115f62308b1b126515e602a812108262c922b2c42718f601b4008893318fa11022afc095089e2dc2066c47701a203342158103167d15462e78bca8a931c043888aac8a67051c53a452d86c629ca1b5c36706d61a42254c4a90ccd12ae25588b7118a128c44c445988aa21e422c87e489e727243b38a3889d7144c4b388f305e60d821a2c635068913a6279800909f108be0c7822f037513961ab87ae899709d40be892713b912d6322881c88af054431a8d150ab6182c2d48ad30015105e335866d0249105621d844109da13bc03a802d1722183c3d944018c1a181c1af41e983d2243a1fac63f00d22e6c61043bd8c1e0ef21e9c16d12610e8e15e8bd316ce19721c5cb6313b90da60748bf88687178431943318a2615f42ac4329962222f2100c24b04010c460a7819a844b08942e48620860f06445de42f782661f7201bc03707350bd62898c0885ab144c62842bf8afe144c68640098012308214fc51b0b162e5a07ac40b06d226dc07a8502809b1634026425b8272032a12cc191188507260e4849e845b0764593421f841a0aba0c9c303032608f413542138b9a20aa0eec5810a2607d20e4c3f506822fe208dc615023619ca0ccc5130c6d063628a81f4831308c439e404f809e20aa0b8c51902d614e207ac12b043d03b6462885918da21ba069c5131a3e288429b8ceb1a2501de473880d139221ba034c5310879019e47388e317462342028c85d10661e3c3fd404f90b232e44374009801218fa025c81f104e26dc40b403d8a260d4c6478637048600ba00ac18f177900260048015001b11cc52b83208013005400484e512662c941c28383001a00f428d8c7f06160a842d1403d98660f1c5fc804317e9003600a84e5164a0e0c1c284611026003448c89708013005433c8009007a146c303800d009613a4275804f17c22d4c16a8a730a5a) (ReplayFast.packedGroup 6 0x4ee22a84591119042e451856f0ffd0346533843a819b231443781330fdd012e59985150096033431b8461047a08fc3d783531709033633b805d0baa02c4066847701a103de3278a94819b175433b804b0162017406685310cae0a2c06840cd809619e4058801d0cee2ccc07b80830516033207bc0b101ed04064dc89c910b903de2ea867700ba034668d80d112721914413881d10461fcc3ea8549102d034647388db116e203446288850a921fba025c04b0163164c428404b80ba2ccc2ed8515009618dc23087af0afa0d4c03a8b85082a055460b84010b7d012e68d85150baa2ccc02e86770cf2012c23b8083003a170407b847101a2022c058865104860b4c080810b0ebe278c25083bb022b2d5c32e41018e261b741ea8329089a2dc440088b3109a20dc515886281ef14542ea8b3300ba19dc33c804b08ee020c61d404b8b82346c12b80af009604ec08080f7022a045c33985ab05662cf2057cbab015d012e12b804b04aa130c42e42558ef6095c2498255098e22f440186e90fc9095640088b304aa1f8a12bcd0b10dd012e12b801d0926118c22b8715140a012c261c86913521f6a025c64500961fca249c87910ee1f74419885d094e11d6227818288e3020c23b80ca88c7111422684530fca020c0654457971e2cec2188969012a1f72228c4bf0c15091641a88ab1146212c3ff8b2b10c101460288848823f11cc61040e1994631aa06ec4d3106a0b8c43040878ca61442040c7130f69017631f851500ba30842ee849308a210dc61f808700122ccc2bf8aeb0c6e047c22b824501c202044ba8425190e037427c443795c62b6c5b442d594462afa08fc3c10c12047c68a40dd9666037437b84990b5210dc539405d801217540438a150baa186404385dd166601746108009187e020c21c847508ee118c44188ed11b2230c3a188a880bb0174610418791f6212202ec0090baa021c24985dd1666170461f845105aa1a140c3846100ba2ba20c3c3f1001223845758009076a061c23843b58be60ed446242d58bba124c2288c3f001217540438b3300ae1a14575835f05aa130c26cc8ef118a236c64983b591560ed444244c3984a17742498451166630fc5758009010e17042388187190911c642d8849109e1d0c42542d588c2321c2a98adb0eb9061e2f98aeb030e1dbc502864512722ecc40b41878cc223f4262849915d203843bd863116d1021e043863e82c705a40c3400b9842130c2ee825f1666145426c81630dee11c400541638bba097c26c84c30026058c2d685a900160654285842308ba0b52285c51500d214d422b81588987177412f849316661454610846d09b211445b480e1010212742148b3502c601a4693445187860d4c30840878bba097c2498b330a2a021c07084990c6e01c4341850b05a6042a043c5dd04be021c3058c20810f021c2ee85db08a21cb4610447183a2348a043c5dd04be2ccc24e84990b52131426b8631184211c439685dd04be136424980090baa021c5758cd516a629cc34188e100b6126c553805b0eda191436e834e8927308459980e30bba30fc24e83c3092325e4234c2410925099e31a826702a60012044c0a1051600740444439810612ec212437396121ea45c585b686c313041eb83e50b6e225c27a433393aa2452192c477184102762c4846910ae02746324285984220a433883830f1d075e0098383015105ee33c84f680db0a2c235817b11ea0e14036812303ae18d4548406d8f5601b20ebc46b11ea0e140bd812315220d8411e823f0ac101b663a843906e5007e00488e11842195c034842700121cf42c7868b0f0e298c2b181d7003e01b431789bf098a01742b282f111ea0a141b181750fe20e82036c2e912a201b42a7401f803e0b3e49c88c4803f30840348423084e1ebc00f80c38046238a00fc0090b1e075c6108c3f00d2158c1f886d9059e1cdc3be81f303de05ac3b788870cc6131416c862f09860acc199801f16d2124406182af068a24cc1b187f1192d0b3e004858f03ae01a42b18c210db21cdc4e8876f0e9228844438663098a0b6431784c3059e323c00f8b690a2e14f40f88333018624cc64b8875145e0c9236cc1d7156a191436c4355987e108c2128c8106aa1142509c4731081258e5ba8962937b291c50989bc947312cc26b890315d128b6230865714470a343454a21899a221a509c4c513670d8c59240218b160a24010427d93661f5c408827d106127e640a82e310591dee41c877b106927d623b8291157d0886235809f0441215e42b896080432c7c4d181ef004127ce1448abe93e3081c0db40638706018a18acb13062927b628189ed1395083e15a820f03b127ae2a088150fe620b455b82e30571226e322889a84f727ac3ed827b0fa927ae4f5827f04fa1fe24f5c81505021fca4efcadf14f61f4a4e9c8e710de1fbc4628379110926d6306860f0f8913d621d8441024213d427b83f70b6d26ce3e88cc11029261e2648a46875f0ebc626497f8faa206c65f8b9c91f71f6422d884e81471ba440d407980f22da2016c0a30059215e233858906fa23ec1ff878e8097089c30d88170af6012a34dc69b06f109de099827710ad25c640d8a6b099a0024416495d86c62572354c6a909110bde17b885c92bb17ac539494f8a3205ba493c5c9037e1692491c363058524760ba883a9233)) (q (ReplayFast.packedGroup 6 0x265c41385f718ae102c00040e7984211bc073416b85261f5432f8155102a1fcc38f816b104e198c3b78773140a1a7462b881f08ca2bd4410821315451c7e40888151a06197c0aa87f310460ae4408467d8cbe213a0b5c2930f962c320b3c16b0a3200ec0558055082615fc57a8539052607c462f818b02cd094601d80a5014e01d413e867d11c2022c128897906c6191440b882702aa209468788228cfb15fc2898af51882081c149818f077b05b40db425191ce08fc42182510dba1db41de866316b6236c2f588e318822ccc5344651986233240b9842682e3028419040c78cfa2092050c61908ca19dc67380a10d06195c23d826d0ca2144c3d087b9070a021442680c70942141c25e843f013e30e43e2817102d606542e0871f141233142f5885109e7205c40a87f3105615ec4b740c78cee119432b85130f721e841c2826d08f61a0c6738a25018e020c03f84e10f2e1f140b8816b032a170438f8a09198a17ac4288817102a1fcc416857b09e5214602d8cc50c8a23bc437880d1086130c53d484d81421194673847b0ca2144c3dc835b125e052c31b484b820a0aca063c465087e031c043465188ca195c13686830cee212a050c46519ce00743418651109a0284428485583da0aca428c57f0cee0952427c8151046204468189ea909b263c21f484b8d92191441189eb102121265918b408147204440b87d501461fca042c9a1010920f619d8a9490672a2441d47e582ea28223b3c58b12cd133e4e4876717110b9617284ce8fb30f845d747cb88c230823dec461051615923dac43d19a91e56201895e89db13b43e544e389ce138c3e242f393aa2632178c383070a1e5208cc2f105e61f12008c0110232003a008c073023200423c4c78918711e461458790805f0a24017443780ba10dc0f485388f570de42c18728886f146c21b400180021bc23aec28113991cf623b8bba8c4f15ec31346f78b8a23a236cc437177e0f0c4e08ad309d11a26525842e8d0b051c0b746678b12215a2c1c281006a144c34c8583151625f2044c46b011119262c9896c8bb715942e3c3530a9b029c2be43df898a257a09bc35707be04dc4b6853f008a253a21aca470eda1c4c4e88435131215322d4c4a70aa515862be84268aa7131c4f78aac8a9f0a243de45438292169a28fc4770cad1476665897889af106c61044978a3a147c57c445d88ba256c26b84b3092e32ba29ac45f183d142e462840b11cd05fe4be83791005009e013817e89f325fc41144c38496171a044c06d01110ed61da88ee882b002420a4447888e2602231c44f13d905de0048904823b004c0bb411b823a046a072c0e519d100fe11d803e88b3181c4e740ef91fe332a06fc0df16d103960728b68814f029c5b4407f80fe2da2075c0eb16d101c60388b6880eb01d45b4406f80de2da2035c06b16d1004600880ee801f003c07740ab801e02aa056c00f01590f6e1408542877b23bc649823f0cc50cb63b389b8847b060c31f41db80ae014c27483bc833f22dc46284c71155060e610804b8096165402e8b330bb6175428a80b10306240c23085650f1a0d4c2be819f145a12fc59a866718621384592419f8c6e2d0c20a418380961d3402580b100ba17540c1868308de1e3433b8159047a23820c1c04b016201742ea81830f1a11141ed867902b2067c0ed88b4833f0cb40cf43db8096060c3c684450a2a286c058805d0baa170430c82cf1a36115c26383db080211560e8888487b71c9c39287130eb617e425381148307012c058805d0baa060c22283db0c320b3c68d845508af207432288b688ab131c22b87130e4e100424988848803131c2058b4f0a06129c06643db8306111402580b100ba175433c83db1182067e45788bd10f2227c0cf88c687b7175402e804b016219e40ac8183088a0cb60ed88b5117222cc43b87431139076e3228827105a208c40b819f1035060e02580b100ba17540c18c1d0cf219140ac4183859e175402e861916661ebc1a9804b016212440ed8b57030620d438888750fc22184425818785b609da0c1cce119660f6c41e884d030e1f64253818285a720744088817103e206c40a87d5094e116c0c142c7894e0de211ecc53047a0cb43b6871308ae338422981d18c8a205a0acc8e711de236c45b88850fde22ac229819e81631654428404b984202c420085d500960b1c16985c10a2a202c50d815911b6324c5da876700ed056628a85d5166601741638c2108b2286c20082d30bba1154228815903a111566298463047b134c25a41d1801e11bc25f8b3508aa19245928c7901fe0fbc0434159858e08f428a85d51666308422c8a1b097e100416984c508c611545cd84e109ba14d42be81d104ba0562231c80b18a6118c3b689d10c8a208c55b897b102d118e3308cb50d11116620085d500961a2a200c5d51666012c1638c2105a601742e082870d0602c440584550802236c45b8c93110a215445544019016100222ac4610f5e14c432b42d380962382163cc21016217541638683009601742e0880b08aa239c47788db116e324c44282d3118911564058c8508031914413881d156e205c40f82d3899221c44dc42c78096175412ac255047e19140aa42558d920b1c12a8aab10d220543fc883104e20ae212ac3db1a0619144f58822847f309c477415593f22042025c04b1841) (ReplayFast.packedGroup 6 0x24470459181d60ad21e9cc3f09760f4a256c591095a1272348cad309d212522f3c53703ea179a26dc4b301d2136a2ffc07f084d0f16009852307890b9e173830e838f17fc2dc81c7134d0376330866301ba1a42383c7f9106221a455582b88dc311a431b46cb8a26247235bc35309211a560bf883a817f04cc14080be8d1311842b246518f3e2bd231ec461164a110409086508c4f17ac504461d80fe10921fcc645061d0f162dc85bd07f20f12199c65f0496208c40d881d02aa1fcc1998b72821717c4610402b821600aa2f8c5ef19de1a2a2f7c7870d160a3401c81368b9b113450844ef8b260d5c4a680c916c112d6277874e892f005433b85ef190a17bc00a867711dd09660068c2081df096414480ef1479122e33c886a802b173400a82d3184202746234401826e3282181c00911dd0b4e2e6801519420436610809d88e6295a00ac0151a3602742f586950c32173400a8497001204341698303118a22140cf850b089a32842898a7306c610bc38a83850e0a18744b98d24870b22dc46287150e2628143938627169e20344fa84aa860724e40e885eb0c32173424b8009096a113426384a7169e1c9c389842f0c8a19041b18a7310410b4e431886510ba21bc2fb8303089a2d3c3938713085e19041b18a7310cd043630c809d092e0024086801505a6084e46288851086067c3f780cd04250b4e04e8015092e0434004864505a5098e2268400821b308424b8009013a00542e686190d2a17ac26f803b04c60e1443c887f10ba1eb43c187cd0fba21d43fd8877110a17c42278133044e0a0426385c5094e13fc392872f0eb61b9c34e865d09161224585812d059204341d74385859e02742f586950b9a125c26f803b04c6002400a8619081618f41c287eb0fa61f843f187ef089a10042e286e10e5118f604e831e870b116c30c840b0bd61a542e684df0076098c004801502660e143ff8801098e140c39387130f4a002440084c70d110e1630c845b0816173434a85eb006a0a041c284ef0e9e172c31344ef850200d42bd813308b6102c35b87070e560304550837900f626ba1c2c57b0a2629cc2ad836302ea0e1226fc28b0a3d098e58f876703220a244d1863504c607bc5b54497813a1a2a0bfc53b028e2a52061c28f0a3d005600a809d8bde19e447040158d2a1ba461085cd0f4a0052031c461144a1f6421340158d2a005404e85cd0bd615642ad8063126613bc31e84ec80c7173434a85eb00c6156c04e825d01862be40c582928187118400a85cd0d2a17ac0318671198a2bcc2ad8677001202740618619144a109c25083e1098205cc675853902b606bc0bf87ef0fb61f5c3e985c5074505fe18f817f118a2214406845b0f5505fe2e282bd0cda1d7c3b187650d8e1cac34e817f00a1005604e85cd0d2a17ac03185ef11de1a2c2328c21092e0c842898a730ab620a404284df126609743658b15166a12f400a8167084d1b2e12e8af91862051c089899b0842021a26fc4e109be18f647c818f0525125e4b0893d1432125c2838b34870b0e6436589cc81cf2f3c31b409d8b9a02742f783851856039c34543858bd6173404e8291003a1a5403183210a2629cc2ad838502d6027c31e8c388e3f19143f945ef8c32197c2f7889b11c51ba64a68c208dc3281431346d988ee04e403f80ca8d3720743ea88110abe1b8448b4695854217322fbc863094e21ba2f6c45b07b517362e68645111514ae29584268b9b236c47385ed11c508de11d87c3046d16d664988da846f286c56d823701d600fc24e8b390f8a302c2da458988ca2fec22084e11991075e2bf81d6895f15fc537422f851202640c8868b045e008428986d90c2d11e62298bc280472b3431c401588c20054011894515f2109200ac461087e11e41ab835306b215f45dc8015084a01c40cc40158afe141c260868b008233ac276866b0a7200540b7447988c210fc21187af0792195c28384c1008a0f941ee89110a7e2ee40d9816e879311842bf85930ac9008e01184270f5e2eec57c42518c8a031a011c35306b20f2403a8357094209441cf8023033224e461286450f92205c500872884a30d4c1ab8677097a12fc283825116490c0e26384cd060504de1ab859308e60ea41d283ef026d118e1b684531469096e04a8363174e2ffa126ca950a7614dc0a38629141105ae04e80e708d62bd4289843f09de13b43358a0903321cd40ca807104b5039e33f80a0818f18fc000c2931022205468187f301ce031c40d816b000220b20b5c7d5102a05ac40b8035001219dc33a881d103e209c099845b044e15ec23184611032128c3e487270e5e1acc363869d017e27341268c5688c719d44138677103e002440e8af5104220ac2e684a70d35031e40888150faa05ac40b84d71032031c00486770cea207440f8827098e04cc109c40b08c5031e3ea8811102a05ac40b8453012a20b40aa86f9103e0c14237867f103a2bd44138b29018e20820b5c5890f26195c40c844508ce11e440d881f12e212bc41540e798421fcc4088293102a340c601882302fa1f543c388170ae200d4374881b08c215944a6857d0b1e022c41389cd0d2a1b0a000c29318420004411867d06421e1c2c7894d0145000661082930faa204440a8d030cbe05543f987790f4615043c9881701ce207c37c845b103605ac2308af5161a))))) (q (q (q (ReplayFast.packedGroup 6 0x3084222847308de118423b8885125a15c42b6880d11ce1a04032813f8cea0cd2032c68111562314144867511de327c4c1829d047625e421a88e2805b0c841db88eb0ac60eac610882b005a1d3408c89f30f3e002c027c67f0cea0602005cc2107560edc475882b0232295c442879f10de2bd413689f310861d343f7851311ce0cbc477868b047e114402788ab0152025422989fb060a18cc1b188b7162e1314538872d001633540a682fb00c9013e6108513076e23ac1d5882b02321e7c3a68af504da295c473832f0d1627cc11f88ef10861fbc0d185270a8228e43dc86db116e1b5c35e8671009d02d60f883bc809f21bc41583b711d6308442c84c3009e0aec14b86a3090e18cc4eb80b5027e0922197c86f076e23ac4f988431842002433b8081116e033447183b1075a0e1c45588290f1e0e0c338885905760cbc3514387885a084a08ccc210e9a1fbc222847308de118445582bf11ce046442181e7001219e410941e791560254139851311de327c4e587190e261b8c3b682530cc205d43134119984211bc3a6847308c20afc455803b088a144c1448767032223cc58f85eb07fa286c3d081e702da046433c861116fe23bc05e88b6857f00ec28986810cea0cd44e3862d0ecd02a60c58852805b20ac2898563184220341e3847308c2221441d857b02fe239c1a9841f070e29cc01686290aa900b615f80a90c76332c0168528870f20346108473110a11dc3f7803508c222ac23788c5088a0d8c1c380570932066c665868110de194c33a88ef193e10bc38c87130d5e1db44b180be893305d445588c5032e210c34984cd0606067a1e3c82b0a26158c6108af5078e19fc34086750bbe0274462886f11de00741268353028e1064198855b02ea29b41a18499008e065c421829317a210e436e87ed116d1266477886f0cfe23144158c21084a05bc5188c3f01fa040c38b825d10860a4c319808b08e10976665825d00f10d0e020834303de24c220ccc21049a0d4c04e85df0cfe144c31486050c062a7c20c8a75199a1b3a20ccc21144a0fb40b780a5008224cc27384c0828f30841268353013a22142ef86750d0219fc406882b0a260f3454f82390c06051c41d830b07d20fb60a58c9a87d3308457c807f00e209ac32841478bd601ec47788c51842051c2ab8af900fe11043f780cd193e116c4cc87530cc108e654f85130662156c0a3816f15f207bc1a18419047210fa1e6c5131842179431480830b86156c0cb8650849b144c12643c7901a3084473857b14ae22121dbc64d0c7d0cbe421886f10b20b6c3cc86f10dde1b7435e8a29052e0a640df814301b1080e1018ce481e30fa41f3839880d70d641a9804700d603c43f342fb98420114021879685db14542db41118a4616f200dc3cd003501962598111078e0fb402a8511065e0192088c4b30221072644288e711b615b4471892d197632c414e414d81d612b2074c4e303922c92072c3210c7e03a40298c8f029a30fc4ba8ad30246063421480e5076e0f0c02381d9020a2d22072cc8f092203920c6c353092232020a6c0e9031a0d4c2348491029a07aa0c6cc8f01d206340f5863503ea16542d7853d03ee21520c6c00909b603a409182fb05da0c2c24c818d0afe164c2c7859514b231bc490877686d306641c18468831b01540fa818d0a2e0da2095c5170a32164206dc1310256036c34742e785ce33123f3c68d0d1d1f8e13a89148fc324343eb4479903620743ea8479102d1f6615a8cc48f8f19f432286c88f4721f445188b30fd2025422981c2875f1f1c3d183ae80fb1f1c03e45518f8e15420aec7c70f4605721b5c7a30f8e0daa07ac7c70f4603d2013c7c7004d08a63e38228859b1f1c166440f8f461f1c20740d98f461f1c06c468d8f461a32102c7c70f460812024c7a30f8e0122352c7c70d491a3e3e3868e82f31f1c0bc45678df21f52000c6450001118e3b689d10e26118c2b387e68faf203442188db110a24b42b88a1c8f9f004422047c1924a27323d1c7c10c8a1e8a3bdc357183e17fe28c85170bfd1b4e4b8881e8d5b305c3ce46978da622aa040c08113ea308214fc619115621bc0cf88850a160e1421740818b16146c303829f0ece156c0c586ad02ea15641b186770012342404088ab118a22dc42187d91055020668486770b16181c33c851b0ece15641b1855b02ea0a7c0c586ad0012020443188af113a1a5c41b881d02661f5c3e784c505b231fa040cd090cee162c30386790a361d9c2ac83630ab60a7c0c586ad00121f843bd8831107220d42538133089e13fc04087268fc334242c5851b0c0e0a7c33c855b03161ab40ba855906c619dc3f0886510c21f6440a47e18cee0b3c684858b0c0e146c2ad829f03161ab4253847518a51f6626387d7889e1a4a3e4c8c5116e21bc42187ef08ea22aa356c51b0c0e15642768c4118fe0c2c610402589da305200bc7c7002e009435645a9889a16a23e3c7c90f8d1f3e137895489cb117c27247cd8476312a09cc477152e279c08b81388f9704dc6104589870616223e4c6450f9d1eb641e8bc084bf14841e181570fee097a3d2cc3f0d21114629b853906b205a40b68451008d182e0b4816d0c1514961a08629067614922d3c5150b4d1e861a98ccc8f3f0a34531476586da10d2247cc3f091e07ac59089328ec70d345dd84268e6b) (q (ReplayFast.packedGroup 6 0x18fc03b876d0e4e1bc46628119052a04a4322812f0c321a040f08814825f308404e8645102e129c289817f06a6120427d8b4f103606644148ccd179e0544408805300ea2f4c499817b102904a619085130c7e01dc378811902fe0d1c14a8cc50eda1d24610882b0452186409487ef09be030c421886f05b629ea094c4fb0c7e308404e88850a161e640ba8513005a0eac13f803508b62a8438486af0d9a06a40d5815b048e057c10e853913321704094812f075e238c2ee89490b7e17ac0d24229998a1a0443781e1929619d447041198642308404e851307561d340c881e11056002c08c8681009d0786610874d09f619145f987d5102e20443cf86790d02116c230825d11c101de31f807703c208a414ac71f101908a6662876d0642144c50483cd0bd61d7c3a4873f005a0a5400586190c8a129c3bc8825181a19b432e83ad124e169461182c1038208a214ac58707250786190863f0a2628242f5876d09020eac14a83b7078e0784340858711c2286c06e41e198420c843a6876d0a2628241e685eb0ebe1d24393802d0016186432284a70ef21f544b88825181a206c32e844f09520eb461181e1065e0b3203bc63f0eda0c842898a09079a0eac0d183c700ed0f362f5860707250f1e2898c21076e0ef604e883a876f144c610846103f619c203bc3210c7e144c50485eb0eda01dc30c8601072501de190863f0a2628242f5876d090201dc1c9c8e109920da203bc61b03460c8431f8513141217ac01683ab1842184c1c3883b06ae349433c861b03461d7c3a48077139217dc08a4387984211844a6819903f6009433c8ccb05250da633088e0863b102c3a589b886370084607803a85970b2c40a40598a26271c103805885f73084172c53706a61b82165c8110ace206a164c6230a0508d60648426830313bc09b402d864200b40c0867a83f70e0c5384181875600b40c082fb18421d343228563102a1f5411a867f103e04cc024844508e6118440b881b12e207fc408867511c207ec27f85030942129c1c9881d085e1c4c3b689bb192217ac11b8307180907fe37c8505105a129c004881c83f71c9c391871312862f5c4dd88230bd60c1a02fc64512e2206c610874d0faa2054099865b16ae141419784ff10222074391823b0e6a250c4bc8a1b1376144c602404998421d3432287d5102a19fc40f81330c361de40d186570f1a19d4136881102aa238437c881b00921b7461b808b126613144c287710ee61cac34e831d063607ec16482cb0cb604cc49584ff07960f9c22d86a5081d0126378876d063a0c6c172866307d607fc16480490daa017a11acc2103021d3401686450faa0eac17d8815104e08d433b846f11c21e3440881550662206c1b484bf097a141c21f843b16321a84213881702ce0d4c2b680750332208a1b4c46f104e1d342b189090c16289401d88170ada208c289882906d230040c789f086d310fc6338b1886630eac6108bad0dba1db44c28b73098a20742598494846b30843a686450faa205440f8901105a002440e84a7046a206c227832e846b19146108563120220b4413874d08c225343c68235102e0d5c57f84e5036607c211acc2108c2191440f8009103a129c3ea88150ac615b41bc88230e5e144c414869d0f1e0da411a432f98421d343ea8133103625c423a84ff10221c9c6078713102e2ab4217890f10450bee610874d0c8a158c14686810d061e7c3c3894d0cf211144708817104e1f542b688230a2608c4141c81104bb207c40d882712e2102c4e587130e4e1db45ee89bb103a17ac00a805d0b6d08c62898c21051a253440d867911c21d343c3803b0f3e11144e38191060e0a0c27582310f4218445bf85eb017a20720c0c02d0c8a30840c0847304ba1a0414b425d98420604239802d0c8a09744708675052d09760c0802d0c8a2054610864508e611bc23084770fe6207c40b87d5018e25c42b88c95104633140f9c5131435060601686451842060433f825d0fe6209c2b781f284bb060433f802d0c8a0a5a0c0c02d0c8a0eac0c08297075600b40c086451842158c33a88e10d020bec1a983590cae1fcc40f8817102a15c4411851301821064198855b14da0d0c023819782ea09b46108425097603f440e82391022065c12e4239978e27544a940c18d02205440b881f0fe6308433a88e106a60d6432b826d079a2a7c11c85eb07da01ec610807f15f21f54099845b006a030435889430cc2131421f897085f7158c14b87f3102e0934162c57110450a5e3f988170af6209a0c0c645184206040f9c09d104506063228563103e1fcc2b78827049202c63228675105a1a0440a87f318420d5c4848c1f084e1ebc61f86350a2e146403785e5093e01fc55c84c50faa1df40f98c950fb100b62b183b707563084475802d11b60c840c080b1101a15c42b7888511ce0d5c33a867f0d022b9c47788c5121a0a5c4848c1f084e128428b851900de127c03f84c5007203343ca83a8852f22141db88eb0cfe092661083571212307c3d785190bca13041628ab88163158c32b88db064230843a6878d0f3e210c437804f11ce15b444283570162109c21187af183e2b3458c86350366011c0b68ab9100a07b415a885905b607c433b846d0a1223bc4178697195907c62f78009098106ce1ab83e507ba06cc55c4181876e23ac01688db0642) (ReplayFast.packedGroup 6 0xc8414980c70b1e1e1c4a6864504ad00060d1863f00160eac00083210a2a060c57288ac80030c8431f80b304961eec005802d0756308428a81830b6e19242f580010fde236c473888502fa277401a87c080030c4c0d1824b000102ce31f800b005a0eac61080b308ee0c84673829502220a2c14781550cea18640a88645102a1e6c4f18227191e056c28a81830dc21fdc1a9891082b7208c412888b19fe308a0a8c63f184211dc016800b0642055433a86190012339c088828b051e0544167829510de236c421817b092e06ac113888509960d5c2c98aeb02b614fc0488b868357186424b838a82f718fc088828b1086002c46d828f10de0554610802d064211dc6738151059e0a541d58515030616dc32485eb0bf622141c5861882ab002c31f802d0642308423b8ce702220a2c1478151059e0a5405983ab11c209542c781550c8a21bc46d88430e42238c28a88ad0306090c0a4415591c209b440a88230f3605540be81451562115c2f58cbf00ba0bb20a8c6770cfe0952094c6451819044631f800b06420eac08881510942308428f858f0c3211dc3c38ce702f619dc28780a111c231c43e38631025201fc31b8a1b14e233141c4805707fa26740e484970c8a30342794187902a133c40d41519842002c31f832108ee25140a8807f0222147c2c78ce7030d040624b810113d21d220c3c519199a323c2254151835618fa088c63f00160c841d581870356002c31f8321184211dc1d58187128a19e4341851f0b1e1e1c041807f0a3205440238359173625040c1811117422b045db4151805a002c31f8321184211dc1d58187128a01fc28c867911c21a0c167851f0b1e18643c38ce70846333464780690a620c3c22b871d07f2303424b88251046054440b41ab984211dc21241878d0605ee610847702f6041c2108187008a0f9450381a580fe145c48841878982011c00f8d17006505ee610851f08ee31c4213810300d21d520afc15f06a61ef20afc7bd0c6215320a8c32d130d051e2058482828b05f411c41298a2e026c1334091808a1c6a046c03502fa09e401685770352024404686c50d8624dc4838c1913ba080c2d0814506d5045e02e85a68067145402e8542801718fc150800a805f0bf40198964801718fc1908513005e0b3c094867f028e19140058259022d051e31f8c210642027431f8c21005e0b3c23781290642144c0a3878d199a20ec1a9817e828f308431f802f059e1a0c40a8129103619dc47083210a2620440aa83310faa1d3408bc117107504a631f802f059e19dc4708c210d060c8428983ab08c2253429a81fb076e09b46668cc50cfe05c422e805b0526115c228831f0016170415e864510221b6c3ad86bd022a121451d402f8642144c31f802d0756308427d802f08ae002431b81290cce2384230894d03f620a41db85750f1e09b46668a93187e0d8c0fa83470842051c50485eb02a20f4c20c4151998a13ec19085131842186416a868b052a030c0a888850fde210c22d8ad5128e23f20a8c64519c22fac40b876f08b626420a3c321076e331461081fb0a2605d40a8855700ea0d0c3c08933092e13141b4876d0dba093c68341298642144c610802f08ae18dc00484fb0c7e0eac094809d11c2057c3a68191028e0b5400584450c8a1f54141881682bf308404e851302fe0d4c03b8ccd179d051e1908c21013a13ec3a68681032219d415f88e1025f191416541298642144c31f83ab18422824094809d14ea18a42b541298642144c2ae8d15005e13ec31f83ab1842017c0058645103a002434885f1187e2d4c0fa405f8a260ef4610402f8642144c31f8c21005e017c1de805f0c7e00bc1908513022f308404e817f06a601dc6668bcf1936066a065c6090b7d01de02b80531a4d017e1d5863f00be1c4c0178077090213ec1908513184211840cc81fb199a032c0a88bcf00e208443b48d23008233ac3428538819730841d5832103f6144c31f8ccd1052066402f8713005e01dc24084fb1412032c029861309ee1a2c49980c3071d032e190863f0a2628242f58c2107560edc29a805f0e2600bc03b8619090200b41c388e10c2e132433088470ede170450289b908a901de24084fb0642144c610809d003a01dc230894d033207ec41483b70cea1a043c78ccd05260c24178893309ee014c08b8bcf019611c41f4814b126101de1908c21013a120427d8513107605fc03b88851156067c226842f06c629cc10a87a101cd04661908147083101de610809d003a13ec32284a70d02205c40a897110361134217843106c6022c53985eb0c02238433087710e5613fc09381330faa11dc06080ca805f017c38984fb064218fc1d58c210e9a01dc6628129013a1a0401782bf0c8a129c08c87d4805f0c846108461005e0124027412998420c843a685130756002c30c8645094e1f5408c8461005e14d43cf8811102e0d740c388148233206c227855f065e2044118881480ef3084190863f0e9a017c389851307560edc03b800b0c8a206c3ea855f1436204203bcc2106421d3427d8513013a1a0433a82bf11c2191450d82ca80bf13ec19085130c7e0eac61087270ebe01dc04e8119076e04a43a682fb007a170429d81af14c611140978681057e017c253865c825f0c8400586190c8a129c40b8b4f103504a61908c210a2600f40bf41198642))) (q (ReplayFast.packedGroup 6 0x35406b81c1037e0eba059c6410f6e219c45881330aa501f61a386ba80f7165419040658b1a15f2024c7f5153629e2001c8290316063c00187c5005b02944994005868e12842114001864200040028d0680171d243a289d1128626f2002c631009202cc31f800b005a0eac610807b000a0a1c144829500ca01f428b80b701e219dc33f861901ee056466a8b15189212cc0a640f78c8a205c412881b1046212440a40f1859e02e40048675092e186408081290fde236c44288ab033e2e7205cc2cf11c202e432287ef11b62214455890d193e2e7205bc63f0ca6001203ec289184233341a980b70caa2a52032cc210a2a060c66685b714e20ff41c440059842002c31f80b3009201ec01680050b2a019428a81830f4214da032cc210f1a11bc167807d1282019432280b9902e25c427c406598421e34237844511b62214496806480fb30843c6846f059e111400486750cf2115c24b807d11b62214455819f14fd01f632284a7065e2052002cc21001618fc05980b9000a145c1a980f6800b02cc610800b0c7e012403d8ccb000a022c666851500fa02e205dc2b7041a082a03ec63f184211bc22280490166002c0168295059e01f43228817104625c45c9867509f101f602480b3001600b43cc87ef11b62214455892d105600d42198b310e2a1c6438286af072e101419b807c8173308432b80b7199633341558005073a14aa05bcc2101630d4c368407b88c2176a030c3530ac9012600080b30c7e002c1d58c2108e601244218c0f00720c843c283570b260a1c1d483a5002e100c1ba8b9b00f618c4250850d16de231406687cb04921314181890d12bd012631f800100160eac1908645184211cc3c283570b2620443c68c5b0752005c5cd87af0a1a0f743e582cf0162130200bc357074a0ea41f7838d183d0006059863f001630841258001002e0c8414a8595009211cc3c281f906ae307c3cf8aeb092e1ebc2138635063e12840d98047159a2c640f8816d0cee11b42838ab911c2115c49985c1100a07b41718d1b1712134c15a876b195a1d6c08a4049802e186419080b30c7e002c01683ab00c2191441187d5102e02dc40d836d14661c5439b8049112502de0308645102e02cc3ea863f0642000414a8595002e1864125800b005a0eac61084610aca25343cf83530afa0234136807b011630c424b8c0d144a128405183630876131428382cf08b60c72051c645104a125c41187f1123e19dc4fc40618c7e0c8400082950b2a005c30c824b0166002c01683ab18421fbc46d882b04e6018423085650f3e0d4c2be808b00f6238c0518b2506c6104c48f83fd05b219cc11f40a3984218fc030824b001602cc23085650afa02346188a25094202ac1d5832100020a542ca835300f6238c00b849701161e7c43788851056236c3f787990c3200b426285070c6623144e9830308b60c7439388b701220f3c2e489d1076201ae524806a811b15e42be407b8a2a060c24881490a710186442800b11b602cc3f78321002e18fc01683ab115624b451987150e6e233c024c97b0a2a060c505401b944a2e6c03d80bb0af9005e31f8681049602cc31f80170cfe0b3c09f80198c8a20543ea881b12e207fa00bc3210c7e30842308001049602cc2c7804f00920a52000c63f0002005c62286450d02205200bc001016618fc005802d0756005c00c87ef10de236c13c817d003622ac04a82530dbe1cdc4ee86790b69006e125801b184100660008645102a005c12580b30c7e002c1d58c210032006e2308679064214540c185b70c6e04d452c838f07fa110200cc6450016208c32280b3034600e4125863f005a1a0c33c80190f96028a00cc641173e22844668b5111a5005e30c8321005a18fc24b801713ba1cec371817d000202cc0058c2100321fbc437827904a6022c04a88ab1266131433c83a0803300b431f8497002e27744e88749000202cc0d18039001600643ed87eb0d061f2c4364019805a125c4ee89d10e92088c39d86e302fa09e448a8253127e043c00d886b0b8a308c30f821d07960f9c10286bf0e1a0064347401b82fa00b424b89dd0e761b8c13c8253012a022c39c872b0346308400d86590b8a229434189330f9622fc2628a9d10fd006e016849713ba1cec3718279122a05f4129810f127e27443a482230346187c31083cb07ce087410286bf0e1a1a3c00c86830f96237a00cc3e7079605f401689dd0e761b8c13c8253012a24fc04586450a4e1b3439c872b0e661aac0d18c210b4a006404681a9017202dc03084fb00361f2c262893310e9006e25884fe8033050400c40178c7e125c00080b3034600e4005802d1842106c46d886911aa235c3f48cc70c82171434187cb117a21f4205803508b626e43a487030e260e641cd80f10672006c37d86fd0e160d2c2af83b2800302cc0d180390c7e002c01680010222125c0a8801711b6235446b87e90b8a27243a2874f12861cac096898b11c104b646b80090cee22cc3e588bd058e21f200bc02d00160004088863f092e0544059824b0f76068c01c817d13ba1cec371891512a60b8416f88e10cee1f2c30c89dd13a21d2439d86cd02fa092c3dd8227139a27242658625079e07941f38017025a142c442412d93a21d2439d869d184604b43f541518c56331c2e58a1f13b90446005863f0166092c0d183131842) (q (ReplayFast.packedGroup 6 0x20ac34b8632800b002433b8005001a3284033806b009a00b433c87c9184202fe57d847d06ae08d400b406b89422bac2554067809a328401680050cee00244f084670cf230841ab8c1f121204fc2ff81b305250136650802d000a19dc33a804d13c20a2462d882b026e3232026c00519422f7c006802d184211cc6078039002d0036002800d005a1e446548067009a3082033c0090a36181c2ad855906f60ddc1ec820d0621013600286750cee0324650400d800a0034610837d0cea19dc5928b79074e19ac0268038801b001433b800900ce003425540678cee002433c8675005a00143e480ef184200e4200402d800a006e2c98320800b19d40024015806a02fa002c679005a19dc4628885000a1fbc22d850b0012033403580090cee001400d8c21019a21bc016854111ce22144688573118a1fbc22d850b08ae005407b861f0e8e1d3c355872b06f2140c0a384a1098a019c0328b9b164a2b6c19d854c81ef11842e580f70c1a183c3e2808d0ac903de2e586770012054407b846102c9005633b80150bd611840a8815d02cb0f842b2415d8cee00542f5800901ef04fc5d7837280d723140cf80f7115500b64738885000a006c46885730cee23143f7845b0a16002422b867910de00b447184970b96187c3a3874f0d561cac0a38ba2805b00b425088db1842001400d88d111ce19dc004851b0102181c0d683731736067a016c8db11ce2214002801b11a215cc33b88c5005a125c2e58a450cee0014035402d800a006c3f788850cee00b4035c7290cf2274a016c081101a00d447388d10ae619dc462845b0a161a64382839906c62e040ba86790eba21ba002c15d18422214473806b11b615b433b88c50012001424b802d033e22ac49685cc805b01ac46d8005092e2214473856d062619dc28588c502ca00b4088880d0716210a0b2c49711ce172c30f87470d560004033400580d600140b2806382d2018c290852300fd05a60b48373011a26d20b4c677001204fc5cd804507ae2d2c2db8ac10c1a13b43e2809f12650596002847700d60c4c33b8009005a044428a8183105618dc1dd8469048201d61a9894501222442002c477110a239c03588db0ada19dc462800908ae22ac55687150e261c143938a03000a2d3a035cc2100d60c8200dc8e7005a20344428677118a00243f7845b0cf221bc066801b0afe01ac25587aa80370a0433b88c5110a116c473857b0a16002422b88db07b6152425084ab1156006c5cd86b5068e301a035c02d101a2214473857b0cee142c415857f0a26231403588ab107611340ba817f068e01d43f7803504fe2a8438486cd139a057633c886e80eb15fc289806b005a20ec0bf835300ee05d433b88c5110a22ac226800908ae067c40688e70af6142c41587990cf2147c26f886f04da210c36782270a7217044db829f070a1d243a7836516e21b1c3958097034e03cc252815c80d720ac2bf8513005a007433b8461105219e43c7886f06c60e0c3388cc5057601ac0b58025187206543098a0880d7203444288e70af623143f7845b19ad00b661086790b2a19dc035802d0a2619d404080d3095e349447382d319d60792016c009005a22ac33b819f118a22142ca81410fde116c33c81dc80d7002401688ab0cee067c46288850b2a05043f7845b0cf20d4c0ee802d0b2a05042898164805b19dc46288850b2a05043f7845b0cf203344a68461051219d4285806b0a06274c26284a112662e6c21280651632144c0408ceb005901ae44286770b2a19d428588e7129a20ac144884308c219e40a080cd0fde21bc39387290e5e1acc38189d1140a1a743518859022a238c0d7849715ba187c0f185c100d612bc2b2406b991e221433b86750a16253413688c508b600243cc8347007a0e5400d88db06ce0244035402d8b2a05041a9853902d207bc230802d0afa01d431b41ef8cee231444287ef08b619e4004819f115605940eec5f90e261c9c33b88c50012115c33a826311cd059600488ab0cf2165433b867514ea059447341af8b2a050433c8677110a239c004856d11b6144c0ee835306b207bc6758539005a11844558a7502cb0644109402d82d2144c2ca8657035e29d450482c30cd600b40b241ef910a239c2b688db0a2616540f780470b8233f20eec88511ce15b446d85130bce349402181ee81932b0c1ab8787026e11cc0ee803901922e1c21541ef892e239c2b188850af615b440688db0cf2034c61081e583ca19dc4628885081600240a0803b0fde033422d81ef033e22ac164821b138e084a0f7c5130cee00240fd84610ed207b6038863683cb19dc0048c2f015205042308bd50ed1015e02b867283c3204c289857f1089072607d8010838314540c18538837f1914369401980320b3a0ddc001006106e626684c711c206ae0048456835330d4336418f917a230440187310d0d062e60b835f07fa16da0bdc37f147d05661ab85ff13fd05560dc81ef037505465cd8a250afa0dcc3d48b0680cb2e6c0328a248133026418d41418522147a09fc46117361ebc260412d8a2a15fc248894506a60d840838b610791045628a85950102012c172411197be11ac3c6801d02720222087cc210b2611cc1ab8017075214345cd41018a2a286a07bcd2b17ad03c61a2846880af015c02984e881af144c299853881ab2b5c35c84a8816f) (ReplayFast.packedGroup 6 0x1242055c59500961454228407d88de12cc66a818d128a323c075406d847619844bc8c0480c322f446088030ade22fc24b85c5031d015607f813c809f119433b88e117f61104262808b13ee19a201fc5d7039a03ac2dd803f07821f12026c2f314f100360a9821f03390016190800d009a013c030857f0a263084002847b0e9a20ec0bf835300ee039a002c061009e015433f88e70a2615fc437804d11560034442800511de1fbc229806d101a160c379807d10562bbc50d885880fb01840278c2100aa01b4237829315e901b602688ab001a22143f7845300c2013c610846f15ea015433f88e70a2615fc00288ef08a20a24421823f069e025436e83050eda22dc5ad805d11c50186002805500c208fc006804d11b624b4027888500da23ba030c00d009a236c496804f00aa0014477888500c20a74036c67f142e239a030c8db009e0134455800d000a23bc03084570cfe239c4038101039501866108cd5096e0d4c11b86310299013e02a804d11560034442800511de231464f844d009e0cd403688db125a018411d897911c6243421a8ce305121db4406857116250186026800500aa013c3f78c9f10de0184477406d80aa013c002804d066a1fbc64f886f11de144c50d8061998a0a7457687730d3a03b2027c04f00c2210c26f8c2080d7144c5f2896711e614946654061809e018440681411841018602a886f04ea068c125804f118a0134006800511de018446d851310761a2c1268175023a08e403b88b710661b3c23b84391261018602a886f04ea068c00288ef05c6092c026800d0a8201843eb87e10bd6145411e8bdb11590156026800d000a015446d868300d501563418681009a22ac0068885118a1134055880d00fa210c2bf800500da115c47788e70af6029402a80c30fde157c04a871503861c142f5852d088502ae03e88430a2615fc002806d08ae23bc02688ab001a2214340879f0d06239c22288c5014a015406187ef1056157c13980950e32070c37185eb0fca094a052c7270e461c4c4a18a5112ba2e2203ec5130afe00140368457009a22ac47782870cae1a0c222807d09d6259c0c880858bd602f4134407d8afe195c192800d0afe195c289804d08fe1e84289857f0d2901b602688ab001a221400288ef18421a0c462804f018600ec3f7806d11b6144c340850b010a021c406807d143610da03ec8e70af6113447189c511d21db403e8d24810f0a1c3418189187e08ba042c84300da236c6108683009e030c3f78005009a22ac0068885118a11340f3882a80db1a0c026800d000a01ae3408061876a239a027c04d001a00142c7857f09b2239a026c04d0d0220ac646804d00c201ac2c7851313261184027878f07063332035c04d00c20034035858f0cfe231400288ef08d601b45598681108609b4437807508ae08e40ba811905e901d603681d708d61a042c785131326007433f82210f1e08ac17886d906b50186035880d009a163c33f88c5001a221400288ef11b615c4030846b15661a04415826d051621bc4218721028a238c45b85150baa222461084390442071c3e24061809a1a04026858f001a0184610815f129901ae026858f15b21a0403082890dd1018602784610c950156462889909561c5c4ed404d98420134341800511ce00344428461009a1e7c406857b11de01544a680c3050e0cac191806b0c6e01d40f0806108d101d646287ef08b6210c4a6826d000a239c406857b08c223bc66282e710521e3c1b1844300931c044a18907009101ae31a85170a3214542898bb905de01cc158405588c2003402a85170a322ee457c852a80ab15fc002804d08c2239c006805500d6060c03a835306b210f40c584f480eb15fc473804d000a0154035818308c21e7c4778b9b0f5e14f41b081e90a3a0c3a035c8db118a003444284610f3e20342bd800511de238c177800b15320a1c66686310b82007c03a40558c6e15fc00288c511ce00344428461009a1e7c406857b143611a41a98565051e015467d801f0e2d015631b846906a615fc230812d00ba05da026c0050d160014026857f0b2a1b24026857f001a05c431885c707910136035863100d6239c0068171009a253423080a512662c9405580550226021404384bd02ce07d2052c94d0076141c26e84e100ca1f1410882070526317c0b1406b91ce00340b8804d08c201ac2838a25128a07b2035c8e7001a05c4026894d126601ac1448bcd014d01ae59289330116239c0068171009a2534136886f08c200144778843047e01ac3dc80a515f2310459a8211097e03243b686dd1a0220aa064cb5b0cc6238c2f58b330b7101ae00288ef0b6a27dc331404d929a0034442800511de1454289815f11c6236c032823f0ada141c4d98cba801b00142c9800d08ce00b4026868b18420d5c60f84270a12145c28c8af9126501366108005001a119c01685930cfe01345ef80cd13c2316c46288ef013a0d5c48481f90c622aa4250890d16de100c1ef404d801a164c0028467005a013c3bd8c20801b0434002802d001a013464e806798b6043a026c11f000a00342c9884118b620ac00b8c8c801b236c00288ef1086003423e8ca919de2bec40686c910de09b40be867f118a08e445b8c21087217940ac400d800a0034016c6830d02042a006c84311561fbc04a800511de21bc19a8c2108da)))) (q (q (ReplayFast.packedGroup 6 0x2cc23b80af0cf213c415681d3014e10a405c85b707720efc0238cdb0f8902e60068501014e10a4005809b0c6a00440e6802908d21a0c0598477015e19e427882ad03a616b41f280f1008e040c09287c50702060c3408b4a814f026c05384688167029c056c4230f620f941eb85b6814f1a043d44095812a338204dc00512f2311a014c1d3039a03940c28c3f0f8a0fdc59c81c5055a1f0a008c00d0a0200440148635194e11a2014c7c301d60ada008c00d0a0200a4008803f8f8601bc15b4011802200a4006863508d216fc19e842308ee2eec566884a802300a4006800b1a0e12845c6809b008e00fc0fb85d716660abc1598005098218d40088acd0cee16fc3568683132a238432289f9015900fe28081fd0b72313c31a852100de18e2014c03f0052026e1f283d70b7500a6006803f171a00a201fc425085211cc35b8c768053011c01486e10bb21ea4214842708de1302014c515005d003600682a912f20c82007c815102e24643f9400d801a002c01f80290f86148415380a70616003c2df833d06820efc5cd8b250136141c27b40a780521f0c1538521007e003422b800b000a02cc2df85eb001e0c0447080a701ba1dac37380b90942251419040b98002191424484d3103502ce0028029007e003416c833d077e026c47080a708461284056c3ab08ae191440d84d30d522dca053c00b000a341c23784770031026e18082ff0f8901ee40d880f102d015e2488320807f00a4002811f0f8614841df82a70b7a032c0c18c4680531244017402388c21eca007c9b516bd0036006811f19e20f0425c8c3f093e313c0e68123056a18d464c400d800a0394004800b16be003c24e83c30019003e0028c3f0e1e00362488c46801730840058009001a08dc25984b9007e00a4345400d800a311c0058009000a308403e823b0c6e144c0078023001a0a2c0af80b88047003462d828b050e002c11d8c210c6e11cc1aa80410ec60c8428c85130ba6164c0758023002e0be4074400d801e002c11d8c210c6e002402b878708e61e4c32b83550b3201142f187b514260ba43e68c4f0019015e610800b047618dc02b800f06421464289851704ce007c57c807b083a053203dc00b0476308431b85190a2e03ac0078009085212e425d89ad0d16179451386eb01d9015e2378cd512d6195a017cc470009003e00580050012238461080e50476303c1448bf1001e0b64174807b09be195c4a6803b088a11bc0df868b005e317434f87230136128461f866f046606f4320816d00ae21ea04dc00f1842303c144800b00f6253411d80e517e2137c01d802f0c6e270c0a98b3901c604f4075405791921d94465402f84c22dec0aa8976801f26ac144800b047618dc4ac820b01d6145c190400b8476002c17e800f051226ac6768265005e082c008804101f608b2017c005001619e417e823b001e0a241328c2119da298460786770f860454085807301362be44b28057005e109202bc10909820f84213802f888a2e7c46e88a1198e02cc0d8400f801e00bc00586790cee024405382fd04762c9c4b280fd002209ac106819d12260762007c02f001619d417e86790cee024402b8813014e259408d80fd001d029e08482d680af22ec29181d5126900be00582fd0cf2015c01788bb039e03ec67a80c8805f3084005823b00ae1f0c17e86790cee18dc05d891312f2008c0668a25085211cc0ed8baf033a2974017405780160bf433b8c21047602b431b810100ae029c19f8b9a80af015c0398b7b067e031202bc2b703d6082c0da80568203002c610823b05fa19e433b82650516194c06640ad801619d417e823b102602b41358193149e2fb407d811b001d02b6005867505fa19e4610823b02022f6414580230242289405641218c2a04840ef4101829e293c0e482b68017002c00240bb88ee187204cc9f50131002e0058c4702020a1c4a887cd05d208ec09f86370a2e01cc05d413f829e293c15b8c8905a2003a085c23b0f861994053406d8dce129c085400b988e002c345800b028e308409f806d127104fe2c783570f0e11cc62d80171552104409f406d91c2115c264858f028e30840368289129a0542036cc210b1e137c0a381570d1215f4045806d0eda00563598645102a1fcc3ea881708b60052036c8e108ae13240a3864500d9055e0a388e108ae13240a8c6451842163c26f882300da24ec23c40b98c8a02e414a82c508a9051e0f98c46801719040058b99184211bc4f981e080173084341846f11c2115c3228c470f1a19fc033880b102a208c55b88270fe604041138c0d104a1884005818682872e243b78a050c8a2a8a0a0c85f0ffa2254446887307b61f7a09ec637067e04c6211873d085104b622f85d281b7173c2e8813101b6154414d81430d1904ae1ff8a5909ed039e2cb80e68247085c09183ff0f89047e1758774823b165c0fc41198b02144c1ab899b152a052c0cc409d813a18fa089c0e502ae11a407582b71672074c3e2410f8f0e00b4149403d807a1d5c234410d8b360502085c001091103de30784ec81df05bc55c40ed8a3218d43be816f02560242066c023084a033421340e782da2ae2066c3e1098203f448d403f8476039433285fd046e1f0c3df803f187d012e1ac835306ae002402585150c6e062c20a406780ce1e1a064c1d5117629741e240bd91e2) (q (ReplayFast.packedGroup 6 0x203c0218040802f11cc2c980168087089c2b7800b1a0e0014008800d0c8a056a020c00700221fec3e98593017d00fe3218004806300140058d0705c60c4c01f876d0dba00c46108645001a311c0058d0705c60c4c00380111046303433f881f0fc60b2c3a687f2807f00440058007001a283c186867f037d00c60058d0705c6004400686450002197c65f80311049001e19080071841004e09d80050956190c0a08890800f118400380130a2e0d4c4a287af00821d3454a85930b1e028401f8427008a02b40d2403f8e9a0044006800509820024470801f051e00fa020c4610162001e6478006807f004400586450cf9001e01f846908c200340218af9084a001c0208109041d001e0218af9000e11842138c3908d2002c02382ab08c2253414986830ed1011e2308011001a002c683879f000a1da432286770cfe209465f89f911c230340dd4007808630e457c812d007611842128427007e11a4008800d0016001c00f848f01d218dc0d08323041214bc0db8292808700fc2348461002200340058933088201e41fd85c300fe0d7c3c383570b261424021800906aa17c408785e101cd010e4848091098206cc05680ee807f11840088c8f00de01cc0968560807b20a418585a2805f144c06b883b00ee066a008c321002207846104029899201b453b40118b1630844fa800d00221a0c14686810cf225343c98abf11c200ec190851301a606240148637007a1e92014c00d000a125c22b8c53088a002c04a8d0680230044610858b08c20c84289828480471184011842702e60cec31e401989fa13fc20582f6802330844fa800b04fa162c0068d07002219dc237867f11c2125c00c80dd0eda1b740178513013a114401d8ceb0f2e02d40ba80b88033308403e8320802330844fa800b1a0e0064002400d9842015c008800d0f861484156803f0b7a0cf40148b8d159500a600887c3055a148401f85bd067a0ee4332802900861304098404380221f0c1568521007e16f419e846f084e01545dd403f80221f0c156800d007e2e345998320807f00441528429084603e439e401180220034062803f0b560acc0fb854700860d441a986290bd1010e2148423020a1cf201fc00d002203143e18665008602040238427085211bc23b803e808f0d440538046807f11cc222802908ae001401f81bf0016148405787c3002217ac00684a1083a1304048891107722b04078836307fa0e2430388e1013e049c330876d0ee21c4c3958a5109fe227a040c665001a00440628029008614845dd847700aa026c0e6804706a2020204dc521056616f449a833d084500a6014890a810719140024055807e00442f5825f1a3611dc0058d0700aa020c681826f0135020e22b867711c21a0c00284770016341c32280830666026e6738c02810719dc4708683000a19fc4fa839f03c21e9c0a140558d060c7a021c00d002203142908665007e17ac0058d0700aa0414083808301fe0acc08980af03a616cc002809b069a0d4c19d841f008619dc47080b30f8a0494262867f026a1a0c330827d0eda1b7405c81750aba162c12840b992a6094c68e886081670ffc1f985108087010c04fc005037e17ac68388e109e204943e286090cc21e8c45084630361026e0068011018a1f0c01f80f10f5e0ff4237847307121f1430380b880ab003400880c500aa0cf42d98b8d085101560068011018a00fc02a84730136116430683890175026e01f800b001a0044062852100aa11dc057846f0cca16f401484570f862b0468384f1013610a41a9800511c211dc22285eb1142025604a81c28137107408180f1024a0ff43e24055817a0c82021c417136900fe008800d0016199402a803f0086037c062404388c21ebc02080430a420d341a9833d067618f45608441087610e40418c6301a2027c1ff84f6807f01543328011001a00fc0238023013602cc062c4690b621b82059c66500aa00fc0238023013600442f587c30a420d441dc8b9b01e205ec4888ac118522eec25e836306ea0e0c3e2809f1266131407b88e10256198456c876d0ad227442a28cc6813701bc3e185210772267a01fc0550cca118400681cd0136108c512803f014f18d4234833d0fed026e006846100aa0734022809b03d618d423487f712160d0426085070875026e006846100aa029c151809a814f073415782b30c6a11a43fb890b06821f3a02ac461002200342d586c105660154599802e80ab01045c684d0802300440e6809b0c6a11a402a8461014e02b402382a50f5d02b61f283e2814f16dc47b83b90f5e011a02ac011013611a431a800d0a02073402a88f7010324441904055813611a4062833b0022074c05987c5014e0ab431a800d0a0200a40e6800b015a10a4211846f08e611dc1c480af17760154092804309e219d404080c90bd102b604d8469018a0cec00881d301661f141568635001a140401481cd001612f41f280ad008e11cc23b8103071202bc09284f10cea02045a580c98c9e1eb2062c0110b5a026c23480bb94e20c8205cc4f1024902ce00885ad013611a405987a901e20e040c183208167175419040a78022026c15684690c6a0034280802903a6002c33c868309e202cc23b80af014e107c5dd804301fe04943e283bf0b6e03c41c081830d021e72053c00b013618d400685010022073401484690d06) (ReplayFast.packedGroup 6 0x205440d88270da6205c226856d0816008c4708ab70629008e006881b00061b4c0048457009e001200ac017002a006660789f500760a24006858b00b2026200bc019002e00bc004845707e2010c00284a7000606fc0068619064219145ef807a802f004401c8019001a001c66280830046238419082dd002e126a011c02b0086020c3ea844f0266003441387f30032208c2b78779037209ec01c8007198a002422b804101aa005c41080230de21bd4363871313a21cac1b8809309aa10c41e8836f011e009c0bc81608047089c0218007198a008c3bf402b807200640068007198a228c40d88610ffe229c01588e10082005c62c4019803200be00680468033006408c832080330a8402184df0032346c2268054801f1fcc40b87d5104e12d40074019801a002422b80430006001430c81bf094e00640368724801b19d40068585000a001c66280430006238402b8321184200043228295013a205416e80611a0e031c13a84770a3e09341a980c1005e01d436d8afd08ae1b9c25084c9091100be04e8513107600bc0cb85e480c3015c6108321001a161428987a10499015e0028643149a00342c2805700d6026202bc00d13ea2384003800500c2010a006c007000a010c610867511c20034086805700c3341c13e8061098619145f94061825e010a02bc00311c2001c0028cc50086153c60784610c8a2054411881710360b744c1400d92ae000c33a88e11842001402183210c8a0a544118057098a13240df893308ae11840068aeb0a6a04b41ab84bb0bfe2c6202bc81511c2010c0038cc5194a32543b687d50dba147c515879a80ab113c3ee404f8086129c40786188097001c66286f10dde1b7437389b115361222023c0030d15011649c8004805700ac5774043800a000c49c404180060b3c1f88d1b08aa010404187d48083002422b81330b520012018c011085a0fc40058d07001a1864009c00908ae0fc400e8003002604e400280830fe6207c40b87d5094e17b2009c009001a000c044801280470af400240158106208a006c005184a000c008800d059d00466598004801b0c840028c210cea23842c7894d04da001c662800305ba004426f8d07001a191414a8cbf05710046002871f000a3084344857d011619d44708d09000e331456380150de1000e610867f08de001c66280050cee2384008802306421e342ca874d1a0e016c13e80310986191440a8a370436010401d80430a2616242288003016a06dc25e860a808700440118005000e19dc470846f06421e3402d8d070e9a09f401886450082205c4138ab710461a24055804f0ada15f41b1808b0145010652b811d156e30340dd88248063314c002402386420044237867711c20014003878d0e9a341c02d827d0046115c5b9876d0dba191448b87d4804711bc0038b150966335430581171891004623780050cee23840038cc500460c8418f80110c8a186438f8297151a209428a8031162a12cc08b89450c6e052c0384031844e19dc470842d000e331400282bd05ba115c5b987730d3a0c641368af50935004600286190e3e001418f80230c8a0a5c40d817104f619dc4708005000e33145468011104900ae2f98cbc80470c84002867711c2027432280670cf9004633f832102e214540038cc50cee2384002864516ae1fcc40b881519c2209c14b8035044e0b7418c86f10dda1b1c4a189cd13fa05d42f58a09156d0036006826d12ae2532006c00511c2191400683210fe6205440f85d5141a05142be808d06a61e2422b400d800a191412580c6801719e4005824b002200343ff8009000e008c28a81830b2a070429b81490bea0fdc070402384960044450800d8cf2118433a800d00560194018802308421592018c46100961a22015c74d00c500460058007198a002422b8677002219d424b802b10fe1e0c43c8881000a129c2e2867910ba0b6c15e866d0ec21d643a086e51252169405b8298805719e433a84970cee002422b824b000e33140028cb3005622fc3c58803118200c425080650e9a033a018c5c50ada0af416d81a90cda10243af87610eb2274450286e514922794112829906ce0362015c005094e001424b8031005615b430c403182520012015c007198a19b43b08a0513721862008c8750cea19dc44f88a50012001c6628497114e15b4205867910c2001438885c50351002e33c802b001613140be81a30cee092c0038cc500222c9400283630cea125c405854b0e7627443718749107e0ca41ea8a2f101100ae00581a30cee092c33c800d002306fc002400b8346092c003800b0cf219d40068245114d00360038461001a14540c1804b0c6e109c29e814b0ea201c2006c6750b3e253403182928017001433b89390016002422b86750c3201b4399840d0915002e0038cc5057a1bfc33a8618800f0014322800b102a1a0c003868100162052003c00b102a19e40028643000e00440068c03103217c4472400b80220fc401888e10cea308401888e10cee002422b8007002200340058497000a06fc6238041114a227c453806d0e661d1c0158a2f008621d2020c03111c2002433b8c21000a311c00684970022002c020874d0086186418984930ada32da021c59508e62bac3c3835703661ec2020c03111c2002422b8677184200146238007037e0044006800b1a0e018425384750c32))) (q (q (ReplayFast.packedGroup 5 0xb3c041881b10461d0c4134015800e045c02e81e90a39004e00782cf00060014004800b072213ec49080031842002c1c8800108c20044190801f00d20a3c2b2401180060024470800109f6308400380c3129a28b414382e68007001461280110006238400080050d02115c30c85f30051004600086830089002e0058003000200b4190400f8d060002006c8e100020a1c340842d13e627d42c581910152111401d89a50042021c1938307010a115a005c1d10009000e33c80018022020c005800f1a0e00043e8800d002a2082000c00f1a0e000440d80030da6001c66282db0016010c0098821002e238465282cb13ae1db43a68ca902ea1c4c40c8a85089210bc4918822802f000440d800b001e010c004869b002b1d3401f8818801b003c68380011036000c369800d104e002c0d18043000e1f446548817081615cc226801511c23294353876d0ede1dc44118703140a1cac4fa850310320c5c1a484070ba200da00ac00b1952205c00080148027000440d800f1a0e001c66282db0016010c00988e100121a6c6548817002b191c40c89f50046208a009c00f1a0e000440d80030da600344138779000e331416d800b00860b2c64889d7009a32a43b6876b0ede1dc404b88170e261af4502872b08161a9c4ec8573089a2c040798503104627d440c84a3088e101c06d80f480170c840038cc500162384007800100b6341c00680430026205443087f9131a09c43b687070dba15fc127817500bd004e00588e1184200040078d07001a000c68180830da619f44eb809d0afe1b2a005cc210002003c00680430006001c00484570c32002c190809d000a2d5c0df84a700da1bbc3928051169e314a005c3f1001a001c0078541167a0012000cc2100220004216800f1a0e003400180130a82002c345401381060c84006800310461a2c0d5857f00261fcc00780c700020074230851310521e3c1c1803d001a209c0018d070086001c66280050d16129c012816b0746014c1038c3904323032009c001102e0034413800f1a0e001c66282db0086000c4478a2d000a1f54004845716ae129c13b4001800e3314017800908ae003c683804318420004009859d000a342413e84a7063e012c56240139842003c00680030036253414981810641003e26b8015005e08041f8800f0026020c40c4013802a11843c68320801f005400b8391001a010c0018007198a007400988e1184204e400c85f300220b7400789fd1502277a00cc00d0c31004e00b83910a8200540068011002600c444a401798420c84006801508c2000c3c68111007204dc22a4015984200340218003002e303c00c80150106) (ReplayFast.packedGroup 2 0x42bf851300160e4434180c3000a19e447080091a0e0a1c57a84450d02003438f86450c321bdc2058825002a115c0528bdc801306fc001800b000e33143fa876d0dba1c4c322881b103e1f54226825b1469000e00086810006001c009800f00120b3c008862f064200cc24683f48013000c00488e10016)) (q (ReplayFast.packedGroup 1 0x1a0433c800511c2002457b8461145a20a413682870c321e3c68383630c8a0b3c67087f3052e102c22d803500920e62004c0010d060b3c0028c530006) (ReplayFast.packedGroup 0 0x63f18420014623800300160e440008007198a15fc28986830186))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1836905 : (runProg 6 (evenMask 217) (s1836905,get4 s1836905 0) p1836905).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h90 h105 h123 h125 h126 h128
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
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
  have good : Claims4 f s1836905 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4039,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1122 7),Z2005,Z2837⟩,⟨⟨Z454,Z4109,Z454,Z454⟩,Z1392,Z2276,(R u128 Z3308 128)⟩,⟨(R u70 Z673 70),Z1576,(R Z2459 u64 64),Z3652⟩,⟨Z913,Z1784,Z2676,Z3914⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4056 u90 90),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1174,Z2161,(R Z2881 u64 64)⟩,⟨⟨Z510,Z4125,Z510,Z510⟩,Z1459,Z2329,Z3353⟩,⟨(R u71 Z730 71),Z1618,(R u121 Z2531 121),Z3756⟩,⟨Z950,Z1841,Z2716,Z3946⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4073,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u121 Z1260 121),(R (R Z2220 u105 105) u123 123),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z553,Z4143,Z553,Z553⟩,Z1491,(R Z2379 u126 126),Z3498⟩,⟨(R u1 Z798 1),(R u65 Z1679 65),Z2594,Z3806⟩,⟨Z1019,Z1892,Z2753,(R Z3975 u126 126)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4092,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1365,Z2252,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z613,Z4159,Z613,Z613⟩,Z1540,Z2415,Z3578⟩,⟨Z858,Z1744,(R Z2646 u123 123),Z3877⟩,⟨(R u6 Z1071 6),(R u70 Z1949 70),Z2792,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4043,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1144 71),Z2023,Z2844⟩,⟨⟨(R Z472 u90 90),Z4113,(R Z472 u90 90),(R Z472 u90 90)⟩,Z1410,(R (R Z2297 u41 41) u61 61),(R u128 (R Z3313 u126 126) 128)⟩,⟨(R u70 Z679 70),Z1582,(R u128 Z2467 128),Z3660⟩,⟨Z926,Z1795,Z2681,Z3920⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4060 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1184,(R (R Z2168 u105 105) u122 122),(R u128 Z2887 128)⟩,⟨⟨Z519,Z4129,Z519,Z519⟩,Z1466,Z2333,Z3376⟩,⟨Z746,(R u128 Z1623 128),Z2560,Z3761⟩,⟨Z975,Z1851,Z2729,Z3952⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4078,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1290 u25 25),Z2225,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z567,Z4147,Z567,Z567⟩,Z1496,Z2385,Z3512⟩,⟨(R u65 Z824 65),Z1707,(R (R Z2618 u49 49) u59 59),Z3828⟩,⟨Z1035,(R Z1903 u69 69),Z2757,(R Z3984 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4096,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1373 u123 123),Z2258,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z622,Z4164,Z622,Z622⟩,Z1561,Z2422,Z3602⟩,⟨Z875,Z1751,Z2651,Z3881⟩,⟨(R u70 Z1089 70),(R u7 Z1971 7),(R Z2805 u126 126),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4048 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1152 71),Z2049,Z2849⟩,⟨⟨Z480,Z4117,Z480,Z480⟩,Z1421,Z2311,Z3319⟩,⟨(R u71 Z714 71),Z1586,Z2483,Z3716⟩,⟨Z933,Z1799,Z2685,Z3928⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4064,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1200,(R (R Z2193 u41 41) u59 59),(R u128 Z2903 128)⟩,⟨⟨Z526,Z4133,Z526,Z526⟩,(R Z1477 u125 125),Z2345,Z3432⟩,⟨Z755,(R u128 Z1633 128),Z2579,Z3784⟩,⟨Z987,Z1869,Z2739,Z3958⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4083,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1345 u25 25) u59 59),Z2231,(R u128 Z3096 128)⟩,⟨⟨Z579,(R Z4151 u126 126),Z579,Z579⟩,Z1510,Z2393,Z3545⟩,⟨(R u65 Z832 65),Z1724,Z2624,Z3854⟩,⟨Z1043,(R u6 Z1920 6),Z2766,(R Z4012 u126 126)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4101,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1377,Z2262,Z3257⟩,⟨Z633,Z1565,Z2429,Z3616⟩,⟨(R Z895 u90 90),Z1763,Z2657,Z3885⟩,⟨(R u70 Z1099 70),(R u71 Z1993 71),Z2810,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4052 u90 90),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1158,Z2063,Z2857⟩,⟨⟨Z493,(R Z4121 u126 126),Z493,Z493⟩,(R (R Z1451 u25 25) u61 61),(R (R Z2325 u105 105) u125 125),Z3335⟩,⟨(R u71 Z723 71),(R Z1609 u64 64),(R u121 Z2523 121),Z3724⟩,⟨Z942,Z1824,Z2690,(R Z3935 u126 126)⟩⟩,⟨⟨⟨Z188,Z4069,Z188,Z188⟩,Z1214,Z2214,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z536,Z4139,Z536,Z536⟩,Z1481,Z2360,Z3439⟩,⟨Z789,(R u1 Z1653 1),(R Z2589 u122 122),Z3791⟩,⟨Z1001,Z1884,(R Z2748 u125 125),Z3968⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4088 u126 126),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1349,Z2238,(R u58 Z3175 58)⟩,⟨⟨Z599,Z4155,Z599,Z599⟩,Z1534,Z2410,Z3572⟩,⟨Z840,Z1736,(R Z2641 u123 123),Z3873⟩,⟨(R Z1053 u69 69),(R u70 Z1941 70),Z2783,Z4018⟩⟩,⟨⟨⟨(R Z417 u105 105),Z4105,(R Z417 u105 105),(R Z417 u105 105)⟩,Z1383,Z2266,(R u128 Z3297 128)⟩,⟨(R u70 Z664 70),Z1571,Z2433,Z3620⟩,⟨Z902,Z1777,Z2664,(R Z3907 u90 90)⟩,⟨Z1105,(R u71 Z2000 71),Z2817,Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4040,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1129 7),Z2011,Z2838⟩,⟨⟨Z460,Z4110,Z460,Z460⟩,Z1406,Z2278,(R u128 Z3309 128)⟩,⟨(R u70 Z674 70),Z1578,(R Z2460 u64 64),Z3654⟩,⟨Z916,Z1786,Z2677,Z3915⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4057 u90 90),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1176,(R (R Z2164 u105 105) u122 122),(R Z2883 u64 64)⟩,⟨⟨Z512,Z4126,Z512,Z512⟩,Z1460,Z2330,Z3372⟩,⟨(R u71 Z732 71),(R u128 Z1620 128),(R u121 Z2532 121),Z3758⟩,⟨Z951,Z1846,(R (R Z2721 u49 49) u61 61),(R Z3947 u90 90)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4075 u126 126),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u121 Z1261 121),(R (R Z2222 u105 105) u123 123),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z554,Z4144,Z554,Z554⟩,Z1492,(R Z2381 u126 126),Z3508⟩,⟨(R u1 Z804 1),(R u65 Z1682 65),Z2613,Z3823⟩,⟨(R Z1025 u5 5),Z1895,Z2754,(R Z3976 u126 126)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4093,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1370 u123 123),Z2253,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z616,(R Z4160 u126 126),Z616,Z616⟩,Z1541,Z2419,Z3579⟩,⟨Z868,Z1746,Z2647,Z3878⟩,⟨(R u6 Z1073 6),(R u70 Z1950 70),(R Z2800 u126 126),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4044,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1146 71),Z2028,Z2845⟩,⟨⟨Z474,Z4114,Z474,Z474⟩,Z1411,(R (R Z2299 u41 41) u61 61),(R u128 (R Z3314 u126 126) 128)⟩,⟨Z682,Z1583,(R u128 Z2471 128),Z3661⟩,⟨Z928,Z1796,Z2682,Z3923⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4061 u90 90) u126 126),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1186,(R Z2169 u122 122),(R u128 Z2890 128)⟩,⟨⟨Z521,(R Z4130 u126 126),Z521,Z521⟩,Z1468,Z2335,Z3382⟩,⟨Z749,(R u128 Z1626 128),Z2570,Z3762⟩,⟨Z976,Z1852,Z2730,Z3954⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4080,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1322,Z2227,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z575,Z4148,Z575,Z575⟩,Z1497,Z2387,Z3514⟩,⟨(R u65 Z826 65),Z1718,(R Z2619 u59 59),Z3829⟩,⟨Z1037,(R u6 Z1909 6),Z2758,Z3986⟩⟩,⟨⟨⟨Z368,Z4097,Z368,Z368⟩,(R Z1374 u123 123),Z2259,(R u128 Z3245 128)⟩,⟨⟨Z625,(R Z4165 u126 126),Z625,Z625⟩,Z1562,Z2424,Z3613⟩,⟨Z878,Z1752,Z2652,Z3882⟩,⟨(R u70 Z1091 70),(R u7 Z1978 7),Z2806,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4049 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1153 71),Z2059,Z2850⟩,⟨⟨Z481,Z4118,Z481,Z481⟩,(R Z1422 u90 90),Z2317,Z3320⟩,⟨(R u71 Z717 71),Z1587,(R u121 Z2516 121),Z3719⟩,⟨Z935,Z1805,Z2687,Z3930⟩⟩,⟨⟨⟨Z141,Z4065,Z141,Z141⟩,Z1202,(R (R Z2194 u41 41) u59 59),Z2908⟩,⟨⟨Z527,Z4134,Z527,Z527⟩,(R Z1478 u125 125),Z2356,Z3434⟩,⟨Z758,Z1634,Z2583,Z3786⟩,⟨Z991,(R Z1874 u5 5),Z2742,Z3960⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4084,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1346 u25 25) u59 59),Z2232,(R u128 Z3097 128)⟩,⟨⟨Z580,Z4152,Z580,Z580⟩,(R (R Z1529 u90 90) u126 126),Z2394,Z3546⟩,⟨(R u65 Z834 65),Z1727,Z2626,Z3861⟩,⟨Z1045,(R u70 Z1935 70),Z2768,Z4015⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4102,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1378,Z2263,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u6 Z648 6),Z1566,Z2430,Z3617⟩,⟨(R Z896 u90 90),Z1772,Z2659,Z3886⟩,⟨(R u70 Z1100 70),(R u71 Z1994 71),Z2811,(R Z4032 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4053 u90 90),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1163,Z2117,Z2859⟩,⟨⟨Z503,Z4122,Z503,Z503⟩,(R (R Z1454 u25 25) u61 61),(R Z2326 u125 125),Z3337⟩,⟨(R u71 Z726 71),(R Z1610 u64 64),(R u121 Z2525 121),Z3733⟩,⟨Z945,Z1825,Z2691,(R Z3936 u126 126)⟩⟩,⟨⟨⟨Z189,Z4070,Z189,Z189⟩,(R u121 Z1255 121),(R (R Z2217 u105 105) u123 123),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z550,Z4140,Z550,Z550⟩,Z1482,Z2362,Z3441⟩,⟨Z790,(R u65 Z1670 65),(R Z2591 u122 122),Z3792⟩,⟨Z1002,Z1886,(R Z2750 u125 125),Z3970⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4089,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1350,Z2241,(R u58 Z3177 58)⟩,⟨⟨(R Z602 u5 5),(R Z4156 u126 126),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1535,Z2412,Z3574⟩,⟨Z845,Z1741,(R Z2642 u123 123),Z3874⟩,⟨(R Z1054 u69 69),(R u70 Z1944 70),Z2785,Z4019⟩⟩,⟨⟨⟨Z421,Z4106,Z421,Z421⟩,Z1386,Z2268,(R u128 Z3299 128)⟩,⟨(R u70 Z667 70),Z1572,Z2435,Z3632⟩,⟨Z905,Z1778,Z2666,(R Z3908 u90 90)⟩,⟨(R u7 Z1116 7),(R u71 Z2002 71),Z2834,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4041,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1130 7),Z2016,Z2839⟩,⟨⟨(R Z468 u90 90),(R Z4111 u126 126),(R Z468 u90 90),(R Z468 u90 90)⟩,Z1407,Z2285,(R u128 (R Z3311 u126 126) 128)⟩,⟨(R u70 Z676 70),Z1579,(R Z2461 u64 64),Z3656⟩,⟨Z921,Z1789,Z2678,Z3916⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4058 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1178,(R (R Z2166 u105 105) u122 122),(R Z2884 u64 64)⟩,⟨⟨Z513,Z4127,Z513,Z513⟩,Z1462,Z2331,Z3373⟩,⟨Z735,Z1621,Z2537,Z3759⟩,⟨Z964,Z1849,(R (R Z2722 u49 49) u61 61),(R Z3948 u90 90)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4076,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1263 u90 90),Z2223,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z557,(R Z4145 u126 126),Z557,Z557⟩,Z1493,Z2382,Z3509⟩,⟨(R (R Z814 u25 25) u49 49),(R Z1687 u105 105),(R (R Z2615 u49 49) u59 59),Z3826⟩,⟨Z1031,(R Z1900 u69 69),Z2755,Z3978⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4094,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1371 u123 123),Z2255,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z618,Z4162,Z618,Z618⟩,Z1544,Z2420,Z3589⟩,⟨Z870,Z1748,Z2648,Z3879⟩,⟨(R u6 Z1076 6),(R u70 Z1951 70),(R Z2801 u126 126),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4046 u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1148 71),Z2033,Z2846⟩,⟨⟨Z477,Z4115,Z477,Z477⟩,Z1419,Z2304,Z3317⟩,⟨(R u7 Z700 7),Z1584,(R u128 Z2475 128),Z3689⟩,⟨Z929,Z1797,Z2683,Z3924⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4062 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1190,Z2170,(R u128 Z2894 128)⟩,⟨⟨Z522,Z4131,Z522,Z522⟩,Z1471,Z2340,Z3384⟩,⟨Z751,(R u128 Z1629 128),Z2573,Z3763⟩,⟨Z977,Z1860,Z2736,Z3955⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4081,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1339,Z2228,Z3052⟩,⟨⟨Z577,Z4149,Z577,Z577⟩,Z1502,Z2388,Z3515⟩,⟨(R u65 Z828 65),Z1721,(R (R Z2620 u49 49) u59 59),Z3830⟩,⟨Z1039,(R u6 Z1912 6),Z2764,Z3991⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4098,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1375,Z2260,(R u128 Z3246 128)⟩,⟨⟨(R Z627 u69 69),Z4166,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1563,Z2425,Z3614⟩,⟨Z884,Z1754,Z2653,Z3883⟩,⟨(R u70 Z1093 70),(R u71 Z1988 71),Z2807,Z4028⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4050 u90 90),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1155 71),Z2060,Z2855⟩,⟨⟨Z484,Z4119,Z484,Z484⟩,Z1428,(R (R Z2323 u105 105) u125 125),Z3327⟩,⟨(R u71 Z720 71),Z1595,(R u121 Z2519 121),Z3721⟩,⟨Z937,Z1820,Z2688,Z3932⟩⟩,⟨⟨⟨Z161,Z4067,Z161,Z161⟩,Z1204,(R Z2195 u59 59),(R u121 Z2943 121)⟩,⟨⟨Z528,Z4136,Z528,Z528⟩,(R Z1479 u125 125),Z2357,Z3436⟩,⟨Z771,(R u1 Z1644 1),Z2586,Z3787⟩,⟨Z992,Z1880,Z2745,Z3964⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4085,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1347 u59 59),Z2234,Z3098⟩,⟨⟨Z590,Z4153,Z590,Z590⟩,(R (R Z1530 u90 90) u126 126),Z2395,Z3550⟩,⟨(R u65 Z835 65),Z1730,Z2627,Z3866⟩,⟨Z1048,(R u70 Z1938 70),Z2780,(R Z4016 u90 90)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4103,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1380,Z2264,(R u128 Z3295 128)⟩,⟨(R u6 Z651 6),Z1567,Z2431,Z3618⟩,⟨Z898,Z1774,Z2660,Z3904⟩,⟨(R u70 Z1102 70),(R u71 Z1997 71),Z2813,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4054 u90 90),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1170,Z2154,Z2860⟩,⟨⟨Z504,Z4123,Z504,Z504⟩,Z1455,(R (R Z2327 u105 105) u125 125),Z3339⟩,⟨(R u71 Z727 71),(R Z1612 u64 64),(R u121 Z2528 121),Z3735⟩,⟨Z947,Z1828,Z2693,Z3938⟩⟩,⟨⟨⟨Z190,Z4071,Z190,Z190⟩,(R u121 Z1257 121),(R Z2218 u105 105),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z551,Z4141,Z551,Z551⟩,Z1485,Z2366,Z3479⟩,⟨Z791,(R u65 Z1673 65),(R Z2592 u122 122),Z3803⟩,⟨Z1003,Z1889,(R Z2751 u125 125),Z3972⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4090,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1356,Z2250,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z610,Z4157,Z610,Z610⟩,Z1538,Z2413,Z3575⟩,⟨Z847,Z1742,(R Z2644 u123 123),Z3875⟩,⟨(R Z1056 u69 69),(R u70 Z1946 70),Z2786,Z4020⟩⟩,⟨⟨⟨Z424,Z4107,Z424,Z424⟩,Z1387,Z2269,(R u128 Z3300 128)⟩,⟨(R u70 Z668 70),Z1573,(R Z2456 u64 64),Z3642⟩,⟨Z907,Z1780,Z2674,Z3910⟩,⟨(R u7 Z1118 7),(R u71 Z2003 71),Z2835,Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4042,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1142 71),Z2022,Z2843⟩,⟨⟨(R Z471 u90 90),Z4112,(R Z471 u90 90),(R Z471 u90 90)⟩,Z1408,Z2291,(R u128 (R Z3312 u126 126) 128)⟩,⟨(R u70 Z677 70),Z1581,(R u128 Z2464 128),Z3658⟩,⟨Z925,Z1794,Z2680,Z3918⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4059 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1181,(R (R Z2167 u105 105) u122 122),(R Z2885 u64 64)⟩,⟨⟨Z516,Z4128,Z516,Z516⟩,Z1465,Z2332,Z3375⟩,⟨Z739,(R u128 Z1622 128),Z2541,Z3760⟩,⟨Z973,Z1850,(R (R Z2726 u49 49) u61 61),Z3950⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4077,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u58 Z1289 58),Z2224,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z559,Z4146,Z559,Z559⟩,Z1494,Z2383,Z3510⟩,⟨(R u65 Z821 65),Z1693,(R (R Z2616 u49 49) u59 59),Z3827⟩,⟨Z1034,(R Z1901 u69 69),Z2756,(R Z3983 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4095,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1372 u123 123),Z2257,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z619,(R Z4163 u126 126),Z619,Z619⟩,Z1547,Z2421,Z3591⟩,⟨Z872,Z1749,Z2650,Z3880⟩,⟨(R u70 Z1086 70),(R u7 Z1962 7),(R Z2803 u126 126),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4047,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1150 71),Z2034,Z2847⟩,⟨⟨Z478,Z4116,Z478,Z478⟩,Z1420,Z2306,Z3318⟩,⟨(R u7 Z703 7),Z1585,(R u128 Z2477 128),Z3690⟩,⟨Z931,Z1798,Z2684,Z3926⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4063,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1194,(R (R Z2191 u41 41) u59 59),(R u128 Z2896 128)⟩,⟨⟨Z524,Z4132,Z524,Z524⟩,(R Z1476 u125 125),Z2341,Z3388⟩,⟨Z752,(R u128 Z1632 128),Z2577,Z3764⟩,⟨Z979,Z1866,Z2738,Z3956⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4082,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1344 u25 25) u59 59),Z2230,(R u128 Z3095 128)⟩,⟨⟨Z578,Z4150,Z578,Z578⟩,Z1509,Z2392,Z3517⟩,⟨(R u65 Z830 65),Z1722,Z2623,Z3831⟩,⟨Z1041,(R u6 Z1915 6),Z2765,(R Z4011 u126 126)⟩⟩,⟨⟨⟨(R u65 Z399 65),(R Z4100 u126 126),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1376,Z2261,(R u128 Z3247 128)⟩,⟨⟨(R Z628 u69 69),(R Z4167 u126 126),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1564,Z2427,Z3615⟩,⟨(R Z892 u90 90),Z1760,Z2654,Z3884⟩,⟨(R u70 Z1095 70),(R u71 Z1991 71),Z2808,(R Z4030 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4051 u90 90),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1156 71),Z2061,Z2856⟩,⟨⟨Z490,Z4120,Z490,Z490⟩,(R (R Z1450 u25 25) u61 61),(R Z2324 u105 105),Z3333⟩,⟨(R u71 Z721 71),Z1604,(R u121 Z2522 121),Z3722⟩,⟨Z939,Z1823,Z2689,Z3934⟩⟩,⟨⟨⟨Z162,Z4068,Z162,Z162⟩,Z1213,Z2201,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z532,(R Z4138 u126 126),Z532,Z532⟩,(R Z1480 u125 125),Z2359,Z3437⟩,⟨Z786,(R u1 Z1647 1),(R Z2588 u122 122),Z3789⟩,⟨Z1000,Z1883,(R Z2747 u125 125),Z3966⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4086,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1348 u25 25) u59 59),Z2236,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z596,Z4154,Z596,Z596⟩,(R (R Z1533 u90 90) u126 126),Z2409,Z3564⟩,⟨(R u65 Z837 65),Z1733,Z2639,Z3868⟩,⟨(R Z1051 u69 69),(R u70 Z1940 70),Z2782,Z4017⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4104,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1381,Z2265,(R u128 Z3296 128)⟩,⟨(R u70 Z661 70),Z1570,Z2432,Z3619⟩,⟨Z900,Z1775,Z2663,Z3906⟩,⟨(R u70 Z1103 70),(R u71 Z1999 71),Z2814,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4055 u90 90),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1172,Z2158,(R Z2880 u64 64)⟩,⟨⟨Z507,Z4124,Z507,Z507⟩,Z1457,(R (R Z2328 u105 105) u125 125),Z3341⟩,⟨(R u71 Z729 71),(R Z1613 u64 64),(R u121 Z2529 121),Z3739⟩,⟨Z949,Z1839,Z2696,Z3944⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4072,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u121 Z1258 121),(R (R Z2219 u105 105) u123 123),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z552,Z4142,Z552,Z552⟩,Z1488,Z2368,Z3488⟩,⟨(R u1 Z795 1),(R u65 Z1676 65),(R Z2593 u122 122),Z3805⟩,⟨Z1013,Z1890,(R Z2752 u125 125),Z3974⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4091,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1360,Z2251,Z3211⟩,⟨⟨Z612,Z4158,Z612,Z612⟩,Z1539,Z2414,Z3577⟩,⟨Z856,Z1743,(R Z2645 u123 123),Z3876⟩,⟨(R u6 Z1063 6),(R u70 Z1947 70),Z2791,Z4021⟩⟩,⟨⟨⟨Z451,Z4108,Z451,Z451⟩,Z1389,Z2271,(R u128 Z3307 128)⟩,⟨(R u70 Z670 70),Z1575,(R Z2458 u64 64),Z3651⟩,⟨Z911,Z1783,Z2675,Z3912⟩,⟨(R u7 Z1120 7),(R u71 Z2004 71),Z2836,Z4038⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1836905 ok1836905)
