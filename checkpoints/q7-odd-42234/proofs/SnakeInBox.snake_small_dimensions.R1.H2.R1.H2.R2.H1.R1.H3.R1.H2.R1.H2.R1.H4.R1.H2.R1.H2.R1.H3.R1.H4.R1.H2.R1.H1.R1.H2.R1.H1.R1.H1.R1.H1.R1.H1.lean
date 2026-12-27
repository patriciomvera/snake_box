import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2292310 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 138553901154406) (lf 548883) (lf 548883)) (lf 12685090993) (lf 9445746397716005191840) (lf 9408965512754617893054)) (node (lf 10404368998033204142098) (lf 129207314800843) (lf 137454927306954) (lf 3277089)) (node (lf 6912598055) (lf 6107603027) (lf 141303419363565) (lf 3514795)) (node (lf 8120639513) (lf 68725718605909) (lf 9187586568371679461560) (lf 109963377180726))) (node (node (lf 1695903) (lf 6644342851) (lf 56631493189671) (lf 17249050849)) (node (lf 6241361941) (lf 15906480331) (lf 16980517101) (lf 3522869)) (node (lf 7315365933) (lf 121510330671253) (lf 974899) (lf 3309935)) (node (lf 1126004373065261210) (lf 121510733455565) (lf 16980599003) (lf 126456320278586))) (node (node (lf 117108525703317) (lf 56630151028807) (lf 7584161895) (lf 3482023)) (node (lf 6375612447) (lf 100949364644900102929465414) (lf 69826438324271) (lf 3227973)) (node (lf 7583703087) (lf 136903761928345) (lf 2040053) (lf 3506553)) (node (lf 138551150198940) (lf 1826911) (lf 139105067180253) (lf 119860995244116))) (node (node (lf 10330428896601853558792) (lf 119311039013061) (lf 16712016073) (lf 3326223)) (node (lf 14966841503) (lf 53331750395977) (lf 140203773485263) (lf 3473749)) (node (lf 93696104730989123407855654) (lf 122610245066955) (lf 17114783927) (lf 3506559)) (node (lf 17114325175) (lf 140202699612319) (lf 14093884496544365527102) (lf 123159932829786)))) (node (node (node (node (lf 1245321) (lf 138554169589866) (lf 1245321) (lf 1245321)) (lf 17248526513) (lf 7181492323) (lf 17249067261)) (node (lf 120409073901723) (lf 5167996997) (lf 62129722712109) (lf 3457321)) (node (lf 3288653833) (lf 6107586579) (lf 132507192074417) (lf 3359079)) (node (lf 136901614297241) (lf 53332555767885) (lf 8523849851) (lf 123157516910646))) (node (node (lf 1812111379) (lf 1613893) (lf 108203214782563847118569510) (lf 17248952545)) (node (lf 12684861595) (lf 14832738501) (lf 1135039063399416012) (lf 3473719)) (node (lf 7449485359) (lf 9002984002601856041108) (lf 811091) (lf 3482023)) (node (lf 1548349) (lf 139103053766813) (lf 17114816699) (lf 138550948364346))) (node (node (lf 1237015) (lf 15436677319) (lf 66528037642313) (lf 3227913)) (node (lf 4228112407) (lf 16040730831) (lf 132507192090855) (lf 3375433)) (node (lf 16107577518) (lf 1794139) (lf 2007253) (lf 3375485)) (node (lf 69823216705567) (lf 69825498701903) (lf 9445872513900345131228) (lf 131955623329876))) (node (node (lf 88520954912905) (lf 8560226109437932765320) (lf 61030211084363) (lf 3227927)) (node (lf 1297054836638056472) (lf 12396644407632502292552) (lf 9372026984762366017742) (lf 3391835)) (node (lf 135252682408119) (lf 9224371956933029675210) (lf 1693419988264484920) (lf 109961363914776)) (node (lf 140200551866551) (lf 1144037465621381278) (lf 141304358953183) (lf 136354072559706)))) (node (node (node (node (lf 147339658756124) (lf 139654083887216) (lf 147339658756124) (lf 147339658756124)) (lf 1153025970829459632) (lf 1941737) (lf 141304358904033)) (node (lf 2214830107) (lf 6241787981) (lf 68727060930605) (lf 3309867)) (node (lf 1333122668064718856) (lf 51132995624981) (lf 9445818464107210014928) (lf 3539303)) (node (lf 34638710399003) (lf 68725987057693) (lf 8523833451) (lf 136351656640566))) (node (node (lf 5570256915) (lf 1459208065542299714) (lf 135255904026855) (lf 3195139)) (node (lf 14832378013) (lf 1695823) (lf 69826572574823) (lf 3440955)) (node (lf 4228243495) (lf 136904298930389) (lf 2023669) (lf 3473779)) (node (lf 68723570860077) (lf 139103322218701) (lf 2072701) (lf 119860189937736))) (node (node (lf 1252030385236402194) (lf 44535120453641) (lf 16175145191) (lf 3260685)) (node (lf 10805829783) (lf 14966972615) (lf 140203907735783) (lf 3162443)) (node (lf 3959873587) (lf 51133398278171) (lf 8121147447) (lf 3473789)) (node (lf 11732696719070832476190) (lf 12913153249393756454942) (lf 9335178535360133824700) (lf 1785946))) (node (node (lf 6789122479188201341064) (lf 1663051) (lf 109412288176133265261609002) (lf 3490073)) (node (lf 10805829785) (lf 123709085556937) (lf 9372026984762097385646) (lf 3211615)) (node (lf 1515577) (lf 9224362949183415074970) (lf 141303956300009) (lf 123155503644696)) (node (lf 140200551833759) (lf 53332690051105) (lf 140204310388959) (lf 128657893703776)))) (node (node (node (lf 647199) (lf 1153024871049330848) (lf 134156258181316) (lf 141304224751841)) (node (lf 2214830101) (lf 7315628109) (lf 132507057873101) (lf 3391797)) (node (lf 1342130966160048171) (lf 1531274456545656852) (lf 9445818464106941382832) (lf 3457387)) (node (lf 94905178115550791936065562) (lf 123709890978005) (lf 8255266875) (lf 116560715481146))) (node (node (lf 1946361877) (lf 14295867589) (lf 135255904018630) (lf 3326211)) (node (lf 8117414157133615939732) (lf 7449731147) (lf 69826572574767) (lf 3277119)) (node (lf 16040468655) (lf 136903762026649) (lf 2023635) (lf 3408249)) (node (lf 12685107357) (lf 9298167940976811344076) (lf 1711436586065559612) (lf 131954818023496))) (node (node (lf 12215107735) (lf 12101532530700077006856) (lf 132506789404873) (lf 3211535)) (node (lf 12819095707) (lf 1712209) (lf 140203907735727) (lf 3211601)) (node (lf 1387141674337452052) (lf 104576584816600607743361050) (lf 17114800375) (lf 3383707)) (node (lf 12819325087) (lf 123710025195679) (lf 69826438225983) (lf 1966192))) (node (node (lf 50031738724379) (lf 12175256455500821782594) (lf 1126030764565946570) (lf 3244315)) (node (lf 15100813469) (lf 1080978823360118984) (lf 13577312605488510992464) (lf 3375457)) (node (lf 3825655833) (lf 53332555817037) (lf 141303956185305) (lf 136349643374616)) (node (lf 12819308705) (lf 1585320401457250336) (lf 9445881521099734106302) (lf 139653010145376))))) (node (node (node (node (node (lf 17314627602) (lf 139653412798566) (lf 17314627602) (lf 17314627602)) (lf 12685090977) (lf 9445746397716005126304) (lf 141304359002361)) (node (lf 102815008792731) (lf 119860593524939) (lf 1941613) (lf 3375401)) (node (lf 6912663591) (lf 5704933443) (lf 132507192107217) (lf 3162467)) (node (lf 8120639513) (lf 51133398294557) (lf 9445854497302006923448) (lf 116560447045686))) (node (node (lf 1695919) (lf 5033746499) (lf 108203214782563847118798918) (lf 141303956250849)) (node (lf 6241624093) (lf 14027432133) (lf 16175177933) (lf 3359031)) (node (lf 11068532865974057410602) (lf 9003002018649834406084) (lf 1007715) (lf 3408241)) (node (lf 1126004373065261210) (lf 139103053766869) (lf 16980598971) (lf 128655343566906))) (node (node (lf 10470228117) (lf 1468216364308684866) (lf 66527500755017) (lf 3514795)) (node (lf 2080595991) (lf 14027448523) (lf 69826438291535) (lf 3342661)) (node (lf 7583703085) (lf 1117015867454554264) (lf 16712114389) (lf 3539321)) (node (lf 1564735) (lf 53332690034767) (lf 141304224653501) (lf 123159530176596))) (node (node (lf 10330428900450345598984) (lf 128107668971721) (lf 136905372803273) (lf 3227925)) (node (lf 8191210140627843104918) (lf 62127843418185) (lf 140203773485231) (lf 3490133)) (node (lf 93696104730989123407855638) (lf 122610245066907) (lf 16577781943) (lf 3539327)) (node (lf 17114325167) (lf 1144037465621479630) (lf 14093884494345342271550) (lf 126458467762266)))) (node (node (node (node (lf 1638537) (lf 139653681234026) (lf 1638537) (lf 1638537)) (lf 17248526497) (lf 6913024067) (lf 141304358969585)) (node (lf 102265185861787) (lf 6241755211) (lf 68726792478797) (lf 3522857)) (node (lf 7046897713) (lf 14698586323) (lf 132507191877809) (lf 3408231)) (node (lf 16711622809) (lf 68725987057749) (lf 8389615723) (lf 126456051843126))) (node (node (lf 3422724115) (lf 46734143692867) (lf 108203214782563297027211302) (lf 9482770506747171700960)) (node (lf 14832345243) (lf 15906480325) (lf 1957999) (lf 3522871)) (node (lf 3154468903) (lf 9003002017000365523092) (lf 811059) (lf 3359091)) (node (lf 4094124077) (lf 123709890928845) (lf 16846250203) (lf 139650460008506))) (node (node (lf 30238247673875) (lf 15436726471) (lf 8121098345) (lf 3178765)) (node (lf 6375596055) (lf 13893198023) (lf 140203907735787) (lf 3424585)) (node (lf 450611) (lf 52233044189259) (lf 2023543) (lf 3391869)) (node (lf 69823216672815) (lf 69825498701855) (lf 9445872513900345131196) (lf 136353669906516))) (node (node (lf 119307817394325) (lf 8560262138234951729288) (lf 59930565173291) (lf 3277079)) (node (lf 1297089471455674396) (lf 114912858317001) (lf 9372026984762366017710) (lf 3440987)) (node (lf 1107989974287310998) (lf 8191345281055680184474) (lf 206716307161144) (lf 116558433779736)) (node (lf 140200551866543) (lf 1144036915530023070) (lf 141304358887647) (lf 138553095848026)))) (node (node (node (node (lf 1679517) (lf 138555109113976) (lf 1679517) (lf 1679517)) (lf 1153025970829459616) (lf 2007273) (lf 17249067249)) (node (lf 1946378261) (lf 7315529805) (lf 13429734148749316948012) (lf 3522861)) (node (lf 10920940896786848202760) (lf 1531274456545771588) (lf 9445818464107210014896) (lf 3359083)) (node (lf 33539064487979) (lf 68725718556749) (lf 8523833435) (lf 138550679928886))) (node (node (lf 1220629) (lf 1459212463857246274) (lf 130857454854342) (lf 3219847)) (node (lf 12684861589) (lf 6376005711) (lf 62129856897103) (lf 3522875)) (node (lf 7449468967) (lf 123709622493337) (lf 2056437) (lf 3506547)) (node (lf 68723570860061) (lf 139103322218653) (lf 68726792364093) (lf 123158724870216))) (node (node (lf 100615985504407) (lf 57729796874309) (lf 16712016103) (lf 3293453)) (node (lf 12819112095) (lf 16040714439) (lf 132507192058063) (lf 3195211)) (node (lf 4094058517) (lf 52232909840411) (lf 8523800679) (lf 3506557)) (node (lf 11732696719070564040734) (lf 12913288357382577569822) (lf 9445872510601273245884) (lf 1835104))) (node (node (lf 7969822190145161576584) (lf 58829979623499) (lf 109412288176132714901618730) (lf 3522841)) (node (lf 123705863954585) (lf 132506252353741) (lf 9372022478413690945710) (lf 3277151)) (node (lf 466999) (lf 9224371956382669815962) (lf 141303956299993) (lf 126454038577176)) (node (lf 9371806279240076607646) (lf 1585320401457348688) (lf 140204310388927) (lf 131956428636256)))) (node (node (node (lf 647215) (lf 4765294659) (lf 1892455) (lf 17249050873)) (node (lf 4093911069) (lf 14027432139) (lf 16980484331) (lf 3424565)) (node (lf 4094009387) (lf 119311307530389) (lf 9445818463007429755056) (lf 3309933)) (node (lf 94905178124557991190806554) (lf 123709890977997) (lf 8255135803) (lf 1523770))) (node (node (lf 5704458261) (lf 116561924391109) (lf 1908841) (lf 3350935)) (node (lf 1302559) (lf 6375989319) (lf 69826438324327) (lf 3309887)) (node (lf 16040583343) (lf 136904298930377) (lf 2056403) (lf 3424633)) (node (lf 16980091067) (lf 8265136760400524181660) (lf 14020088513050138345532) (lf 138551887888456))) (node (node (lf 1253401) (lf 119310502125765) (lf 136904835915977) (lf 3244303)) (node (lf 14966579355) (lf 53331750412361) (lf 140203773485287) (lf 3375445)) (node (lf 169328549183508) (lf 104576584825607806998102042) (lf 16712130791) (lf 3408255)) (node (lf 17114325179) (lf 140202833862863) (lf 14093884496544902529118) (lf 2031736))) (node (node (lf 50031738740763) (lf 12175328513094859710530) (lf 137454927315179) (lf 3277083)) (node (lf 15100813465) (lf 1080987069898670284) (lf 13577312605488510992432) (lf 3408225)) (node (lf 8120639543) (lf 68725987057755) (lf 9445854497302812360920) (lf 138548666662936)) (node (lf 17248542905) (lf 1585320401323032608) (lf 9445881521099733975230) (lf 128658296356966))))) (node (node (node (node (node (lf 4899151881) (lf 131957099724906) (lf 4899151881) (lf 4899151881)) (lf 17248526521) (lf 9445746397715736690848) (lf 141304359002353)) (node (lf 120407194837147) (lf 128656686547147) (lf 68727060930667) (lf 3408169)) (node (lf 56628540203047) (lf 5704933395) (lf 132507192107185) (lf 3195235)) (node (lf 12416639129) (lf 68725718605901) (lf 9445854496202495295672) (lf 1490998))) (node (node (lf 13825851550) (lf 5570617411) (lf 108203214782563847118798886) (lf 17249018097)) (node (lf 10805813403) (lf 14832771277) (lf 139104396091597) (lf 3408183)) (node (lf 3288719399) (lf 8117540287063797563540) (lf 1007699) (lf 3441009)) (node (lf 137451571470490) (lf 121510733455517) (lf 17114816747) (lf 131953878499386))) (node (node (lf 14228324501) (lf 127007486189767) (lf 8121032807) (lf 3547567)) (node (lf 4228112411) (lf 14027448519) (lf 69826438291503) (lf 3227975)) (node (lf 1369155862660497452) (lf 1117012018828214424) (lf 2072821) (lf 3187075)) (node (lf 69823216705591) (lf 69825498701915) (lf 141304224522429) (lf 126458065109076))) (node (node (lf 10330428900450345582600) (lf 8560262142083443769540) (lf 1117024664621465800) (lf 3277077)) (node (lf 1318945) (lf 62128917192781) (lf 140203773452495) (lf 3539285)) (node (lf 93696104703966975552176150) (lf 122610245001371) (lf 2039929) (lf 100065759117336)) (node (lf 17114325151) (lf 1008928926708908190) (lf 115457101795695841518534718) (lf 128657491050586)))) (node (node (node (node (lf 368669) (lf 136355548954736) (lf 368669) (lf 368669)) (lf 12416589985) (lf 7181459523) (lf 141304358969569)) (node (lf 119857371906203) (lf 7315497035) (lf 68726792478765) (lf 3162411)) (node (lf 1333096279248781320) (lf 14631469267) (lf 132507057660081) (lf 3424615)) (node (lf 136351858475160) (lf 53332555767837) (lf 8389615707) (lf 128655075131446))) (node (node (lf 1812127763) (lf 46734412128323) (lf 135805726941383) (lf 3162371)) (node (lf 10805813397) (lf 15906611405) (lf 62129856929895) (lf 3359035)) (node (lf 4228243499) (lf 9003002018649834291348) (lf 679987) (lf 3391859)) (node (lf 4094124061) (lf 139103322218709) (lf 16846250171) (lf 116561655005256))) (node (node (lf 30238650343447) (lf 1646665) (lf 7584161865) (lf 3195149)) (node (lf 6375858207) (lf 14966972619) (lf 132507192090831) (lf 3457353)) (node (lf 483379) (lf 52233044189211) (lf 8523817079) (lf 3416479)) (node (lf 69823216672799) (lf 69825364451407) (lf 9445872513900345000124) (lf 138552693194836))) (node (node (lf 101715094446217) (lf 8560262142083443769480) (lf 61030076801067) (lf 3375385)) (node (lf 10805829789) (lf 123709085573321) (lf 8855513644349823500462) (lf 3277149)) (node (lf 135252279746710) (lf 9224371956933029675162) (lf 1693419988264484920) (lf 1245208)) (node (lf 140200551866527) (lf 1843297) (lf 141304358887615) (lf 139652607492186)))) (node (node (node (node (lf 1671324) (lf 139654620758136) (lf 1671324) (lf 1671324)) (lf 1153025970829394080) (lf 1908933) (lf 17249067233)) (node (lf 4093878299) (lf 6241755205) (lf 16175177963) (lf 3178801)) (node (lf 58827831877675) (lf 1531274456545771540) (lf 8892402629997261095088) (lf 3391851)) (node (lf 94905178124558541550665770) (lf 68725718556701) (lf 8523833403) (lf 139650191573046))) (node (node (lf 1677893651) (lf 13758963909) (lf 135255501365446) (lf 3227907)) (node (lf 14832345237) (lf 7449747535) (lf 62129856897071) (lf 3162431)) (node (lf 7449600047) (lf 136903762026697) (lf 2007251) (lf 3252619)) (node (lf 8389107757) (lf 139103053717709) (lf 1711436586065690716) (lf 126457259802696))) (node (node (lf 10604445847) (lf 12101532530700077023300) (lf 15638257865) (lf 3326221)) (node (lf 14966595743) (lf 16040845519) (lf 132507192058031) (lf 3457359)) (node (lf 1387141674337452052) (lf 104576584825608357357961290) (lf 8523800631) (lf 3539325)) (node (lf 12819325111) (lf 123710025195727) (lf 2089087) (lf 1884262))) (node (node (lf 7969822190145161560200) (lf 58829979639883) (lf 138004750246123) (lf 3162395)) (node (lf 15100813471) (lf 132506252353737) (lf 1974385) (lf 3318163)) (node (lf 3825655833) (lf 1810525) (lf 136905775456473) (lf 128653061865496)) (node (lf 17248542909) (lf 1585320401457348640) (lf 140204310257855) (lf 136354475212896)))) (node (node (node (lf 148439304618014) (lf 5033730115) (lf 61029942616163) (lf 141304224686305)) (node (lf 6241394717) (lf 13758980293) (lf 15906726093) (lf 3473717)) (node (lf 7315234859) (lf 121510330785941) (lf 1007735) (lf 3342701)) (node (lf 104466222637210) (lf 139103322218715) (lf 17114833147) (lf 119859250413626))) (node (node (lf 5704491029) (lf 1630279) (lf 66528037642343) (lf 3416479)) (node (lf 2214846487) (lf 7449731143) (lf 61030076833839) (lf 3350935)) (node (lf 130854635831471) (lf 123709622395033) (lf 137455464251602) (lf 3449251)) (node (lf 139100906021021) (lf 9298167940976811344028) (lf 1711436585126035516) (lf 139651399532616))) (node (node (lf 18143619768329) (lf 119311039013063) (lf 16712081641) (lf 3260687)) (node (lf 12819095703) (lf 62127843434569) (lf 131407411994831) (lf 3391829)) (node (lf 169328817618964) (lf 122610379350171) (lf 16712130743) (lf 3441023)) (node (lf 12819292335) (lf 140202833862815) (lf 14093884496544902529086) (lf 2064508))) (node (node (lf 50031738707987) (lf 120410416455883) (lf 130857723322570) (lf 3178785)) (node (lf 1008894837821505688) (lf 1080987069898653896) (lf 13577312605488510795824) (lf 3440993)) (node (lf 466969) (lf 53332555816989) (lf 9445854497302812360888) (lf 139648178307096)) (node (lf 12819243169) (lf 9445746397716005191888) (lf 9445881521099197104318) (lf 131956831289446))))) (node (node (node (node (node (lf 145140366901257) (lf 136355146301546) (lf 145140366901257) (lf 145140366901257)) (lf 12685025441) (lf 9445746396616225063072) (lf 141304359002337)) (node (lf 120409073885339) (lf 1679437) (lf 62129722712141) (lf 3424553)) (node (lf 3825606695) (lf 6107586627) (lf 141303419363561) (lf 3342691)) (node (lf 16711622839) (lf 68725718605853) (lf 2056315) (lf 119858981978166))) (node (node (lf 1543675923) (lf 6644392003) (lf 108203214755541699262988326) (lf 17249018081)) (node (lf 10537361557) (lf 15906513101) (lf 16980484301) (lf 3424567)) (node (lf 4228259887) (lf 9003002018649834406036) (lf 1007667) (lf 3457393)) (node (lf 137451705688218) (lf 139103053766861) (lf 17114816731) (lf 136351925076026))) (node (node (lf 14228357269) (lf 13826064583) (lf 7047274569) (lf 3383707)) (node (lf 6375596059) (lf 14966989007) (lf 110620845065368920025317422) (lf 3342663)) (node (lf 16174686383) (lf 1117015867454455960) (lf 16980549845) (lf 3219847)) (node (lf 69823216705583) (lf 53332690034719) (lf 139104127525053) (lf 128657088397396))) (node (node (lf 101715094462613) (lf 7969930299079227113608) (lf 1925227) (lf 3211543)) (node (lf 53328528793625) (lf 62128917192777) (lf 140203773452463) (lf 3359067)) (node (lf 93696104730988573316399126) (lf 120410684874907) (lf 206716307161192) (lf 102264782405656)) (node (lf 105015911309471) (lf 1144037465621479582) (lf 141304358953199) (lf 131956025983066)))) (node (node (node (node (lf 630829) (lf 138554572243056) (lf 630829) (lf 630829)) (lf 855787295642878112) (lf 1594332549051342914) (lf 17249067257)) (node (lf 1286173) (lf 5436448837) (lf 68727060930637) (lf 3195179)) (node (lf 1333122668064800806) (lf 1744981) (lf 132506789224625) (lf 3457383)) (node (lf 1531963) (lf 68725987057741) (lf 8389615675) (lf 131953610063926))) (node (node (lf 5570224147) (lf 46734412161093) (lf 1108016365787996358) (lf 3187075)) (node (lf 12684894365) (lf 8707854109071898132676) (lf 69826572574827) (lf 3391803)) (node (lf 7449468971) (lf 123709622493385) (lf 13651140118577370775602) (lf 3424627)) (node (lf 8389107771) (lf 123709890928797) (lf 16846119099) (lf 1638472))) (node (node (lf 1252017190694215698) (lf 44535120453701) (lf 8121032777) (lf 3244301)) (node (lf 10805829787) (lf 16040714443) (lf 132507192090799) (lf 3490121)) (node (lf 417811) (lf 51133398278219) (lf 8121147495) (lf 3441021)) (node (lf 11732412989545260630046) (lf 69825364451359) (lf 9445872513899808129212) (lf 139652204838996))) (node (node (lf 119309428007061) (lf 8560262142083443753096) (lf 109412288176133265261609034) (lf 3408153)) (node (lf 123705863954589) (lf 132506252353743) (lf 9372026984762365821102) (lf 3162463)) (node (lf 135252682399894) (lf 9224371956933029609626) (lf 206716307046456) (lf 119856968712216)) (node (lf 140200551833775) (lf 53332690051153) (lf 140204578824383) (lf 126458870415456)))) (node (node (node (node (lf 385055) (lf 139654889193596) (lf 385055) (lf 385055)) (lf 1153025970560958624) (lf 1941701) (lf 141304224751857)) (node (lf 6241361947) (lf 7315497029) (lf 139104396091627) (lf 3375413)) (node (lf 1342104577880981547) (lf 1531270608053633044) (lf 9445818464107209818288) (lf 3441003)) (node (lf 94905178124558541550665754) (lf 105180088500219139439820828) (lf 8255266907) (lf 109963645616186))) (node (node (lf 5704425491) (lf 14295834821) (lf 1108016365787996358) (lf 3260675)) (node (lf 14832607389) (lf 5302214727) (lf 69826572574799) (lf 3211583)) (node (lf 12819243183) (lf 119311307448473) (lf 2056439) (lf 3375481)) (node (lf 8389107741) (lf 139103053717661) (lf 1711436586065690684) (lf 128656283091016))) (node (node (lf 12215058583) (lf 12101532530700077023240) (lf 136905372803303) (lf 3162383)) (node (lf 10671579287) (lf 8781650092566125297862) (lf 140203907735759) (lf 3178833)) (node (lf 169328817668146) (lf 104576584825608357357961242) (lf 7986798647) (lf 3359103)) (node (lf 12819325103) (lf 140202833862875) (lf 69826975227999) (lf 1917034))) (node (node (lf 1269787) (lf 58829979607107) (lf 131407546245323) (lf 3195163)) (node (lf 10805813401) (lf 1008921229322191048) (lf 62129856946257) (lf 3342687)) (node (lf 8120639543) (lf 53332555817045) (lf 136905775325369) (lf 131951596797976)) (node (lf 12819308721) (lf 12986944728738600452128) (lf 9445881521099734106334) (lf 138553498501216)))) (node (node (node (lf 1433759) (lf 5570601027) (lf 61029808365607) (lf 17249050865)) (node (lf 4093878293) (lf 14832738507) (lf 139104127639757) (lf 3506485)) (node (lf 7315267629) (lf 121510599237829) (lf 974931) (lf 3285391)) (node (lf 137451705696443) (lf 123709890977949) (lf 16980599019) (lf 123157785346106))) (node (node (lf 10182981046451145187346) (lf 56629748359235) (lf 62129454243913) (lf 3449251)) (node (lf 4228128799) (lf 7449862223) (lf 69826438324303) (lf 3547567)) (node (lf 1450033) (lf 136904298930329) (lf 16980582645) (lf 3473785)) (node (lf 16980091037) (lf 9298167940976811278492) (lf 141304224768237) (lf 1736788))) (node (node (lf 10330428900450345598996) (lf 128107668906183) (lf 16175145161) (lf 3293455)) (node (lf 14966579351) (lf 62128917192783) (lf 131407411994799) (lf 3424597)) (node (lf 1499191) (lf 121510733439179) (lf 17114783975) (lf 3473791)) (node (lf 12819292319) (lf 140202699612367) (lf 14093884496544902398014) (lf 2080894))) (node (node (lf 10404224882845128286226) (lf 129207314784459) (lf 137454793089226) (lf 3211553)) (node (lf 3691372583) (lf 1728595) (lf 13577312605488242360368) (lf 3490145)) (node (lf 991289) (lf 51133398294605) (lf 9445854497302812229816) (lf 102266795671606)) (node (lf 17248542897) (lf 8302034753247350751392) (lf 9445881518900173848766) (lf 136354877866086))))))
set_option maxRecDepth 524288 in
private def p2292310 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26fe3c285550fbd26f62a8878493770da40548861002926e61228434936f1d3c37e83910b72026c1fa49b58ac610d228ac247058a0b4c28a41e783ce21c2293c51d0a4e2486423856a87630ec449041f5840a07d40b449b385ce12b421f848509f105ae0ef805302d526c62d385af0f5526be3f685a90f3926b615382f68e5b1cb429749ab89b207ac2fc49a983e217ea4d3c1ef004926960a6814b0efd268e142836e8caf1d1432b49a18166238a4cfc1db0c0126760a681569337180c2ac8972933316242da49978b56233a4cac55d0a791b7e39e86de9327091c2174991895210624c7c33b048d26361238434930b26143af498b8c1e15fa365c73d0d9526260ea819e930f16bc0cf46ab8d7e1aaa4c2c70f0845260e2c885dc930312ac23d497f8c0a13442af897292f7164c4bd497d849609b24bdc56712f322442ed48d38ab6234a4bbc73b0bb525d6229843092e716742fb49718ebe13fc393c7290e4d25be2cf884a92db1154474496b8e7215ba32dc45f0a3517fe32d801c8bfb17f429b85fe92d3114420c496788a615f249bc4a1126d2596227856e92c7007432e871f12c31a0407449118c7e15ba380c60912211bfe38086fe92bf162c24285b48e271c4c238495d916616f24adc58f035e16e241bc003106e19f24acc4b10bb5255e295842492ab1a642ed49538b5a14f24a8c8b10df5253e2568409084525360a58156929701dc1ab493b8b2224ea4a4c49b08fd251e22489410c7e159a4a2c03b02b5250e081842492830b9c1f948a7820614bc21288a70e5924fe0b0889f8eba1a9e39e86a68e771d74386c73d0e191b7618a889f0db918fe31f873a927b169423d493b895e176a49cc5a1073a173249bc59d0c0a172a49ac59d0c0a1722499c4bb084524c62d485f8925f12ec21246a389062092336c6a30eb219b241ec5a3033d18c63a3863088e720f400e427988e611c41468278925b00e40ac464b8c960042495c3c1080524a601d83148c5f06042b5462d8c5e18b2390c56700761d043218314898f0074263865f0dea1c8245bc27704e620e2368c7450da11d5e185836c894b151c30f88e5121a129445b46478b1216e43a486470eae2082473c2f311cd249e15382a30831249626a843090c700541d88862924703e41d9840092430ecc00a491f8bee17ec0f28870923b0aa411d49198f5e0cec3e94915922a129c48c491b922a129448cc85f002a245e0df85cc922b217c2e4406582fa00140324913859e0b0c28c491183c216742fd490f848a10ba486c1bf0029242e0a381f291cb151c47249098a9a176a483c459086124163ae88c50acd1b3639486cc9207120c20c49018b6a1a6644787488c7b18f434c887491ff0c2c2d3853c91fb040c223811091f700740e786b98cba1c7c35c48cf861614f237bc2b3119d1bbe3a286ee8cc31bdc31dc01d0c76198247cc1af032d23de17383f891eb0ab400a48f38b5e14f2478c5530986176a477c5ab0a7923b60a5815a91d7128c00a468b82221916322868a8d0f1cf434348e9846e1062473c4a30a35239625085ca91c7129400a48e189a210c240dc81b0d35237e40d86de91bb11842c048db83aa05aa46cc2d30a31235e27285f68df3176c44786f88c7f18fc37e48d588ba15ea469c4570af523461e483f9119f0ad42ed48cd88c215ea465c74d0d3123261d583af00291a0e41986828ce31c0433846c5903212c439d86c510d5231e231857a885712ec21548c58c7e1cea33ac7450ce9224e2a38892918708dc19148c18bbe0afc2ee48bf803a020432c86778e8e19da45ec4b70bb522ee39f870f08491a2634e81110c83190434448b9876a0edc00a48b7876a172245ac5b911671ce4458c74d0e9522be313857a915b223c34b48ab830e07840b548a98b420db2453c63d0e1522961e285de914704443448641111122862558430913b0c2c44e489f8c7a1ce42b5489d87320db2350c6450d41226e39c86e38e9a1a640ad46438c861b8a44cc15b112f1b8c380869e912b1d3436e46c9911e1b22449c237075a0c8a448c737111f1d643ab488d8e761cf4392488b86f616e2444c73f0add221e36687290e7d22163ab86470e6e15aa441c1870af922060ca86ad8c8e1ab221bc4d1086d21fe30485c890fb061c2bf487b88a615ea367c6430d9d21e624d859f0b9521de19a857a8d8b1cf43ae456d8e6a1b120aac1550ada216e42d869890eb05340d781568e131d6438448738ab2183419f857e90c30a7c430487185a621a2437c4e705a60092436c55b0a7921ae2a685dc8e271d243ac871290d304ec01248678ab2182c2fb48658bd214f2431c4a70b91218615085c890bf0e9c1d4801490bb151429e485b8e9a1ce242cc03b0ee1215e354870f8e521c3a42ac105103f207c00148538066056a428c10302c1213e1ef8024909b11ec41584809097126c23d48498ad2211e39c88458c7a1a640ab484384fe0052420c4e3107f1384012483d8cb218ce00886330c9920ee25684248c5b18b400148398006004431687450c9520de3a2862c906b058439b88338eb21a8a418c4a7002920be13e8014905b07ac0cf482b85420052414c0870029127e24f8014904f0a041ef8368904b151c2e84823887a159a410c555038a177240fc01d0c621d1c32c481d8cb2007240dc63f0e9d206621e854f0ad1) (ReplayFast.packedGroup 6 0x22644944a7986060c143164a778af615fc43e818b0eca114c44f8772906f20dc0744a7594de1ba4184c3090c6929ce17384af09f129c612783f294df1034536c3070dd129ae07483fa94d31c3c0a684090dd20c241838a67084a12f440f4a678202207a4bcc9790ad1228645085da85c30b841f94a6581ca0852531c92705ed29760d58156945f040c4314a2b86120c1c03d881e8c6f09ec368864a8007000c3ee87df0c6e289451787bf0fb61f443e9830106ee05fc2b587390e6e1d0444a86e7111e1bfc18a83570bbe00ec03d8a2a9487158c21849618f8e24ec3e446378fbe15145128a2f0f7e1f443e98301029a0ddc5308a5d0fae290c3ae875b0ec21b7c36a86e70dfe0c54206835707ea00f401d80370c6e01ec4b04a6188ba114c23087d90faa1ebc37cc4b10df2250252fc73d02121e2252ec5450b3e126c2e485cb08320aa405b83ba910b00ec1bb83148007221400187dc913f1cf40e281730206227a001c0030fbd0ede2a483b6913f227c510400380061f4a525ca550bbd1b2e43e8784858305c44ce427583161612001ca25145e1f44525875d0ebe1d8437f87270e1a1b2c353814d0a920c3c1db87d705820c2418380030faa114c2ad81090af615f451c8785066a05c43b681c502c605843d7804d04e9000e0a6800302121e140e2888382e62142084c55d1105000e25d843b08ba118443187d90f5e0b9c00183f309fe1b0c1bc810904350b06353854914b21b543ea840d08a6156c2bd857d14720cd40b881870eda1ebc3c281c502c60584026804b04eb03fc31a8431086a17fc255823d04ea0b6c1604a5b838a058a52cc40909761ba452bc75b0bb529563ae8a538d362672528c2d3048d221644287dc949f112c257897a910b1f7c5128a2f0fb605fc4428a4b8a921cf42ed878509560edc3eb893b09761f6452587d4949b05fc2b54a4b894211442b184190a2210bc11b8239058a0bda524c55d0afd291e0a084fe948b07240e3847294871cf42ed893b0f0a12ec520c7d90aba061c3ea8a3f88ae15f251ec55d147928d62ad8a3490fb157443e4a3d831215fa51dc17102b128e62a18339146128de09f80e5042d28d622d857a876f167c51683b7076a127c519c90d0b9528c60c5857e945f16542cd87ec945b167c2e485cd037e127a515c1c7012119a633485fe945303a431c8680944f1f5c26d87d48dd719f4074409186020ddc1f983f50dee194434080e9012202641ab83150dbe1baa468c3f511a20e242394a258fbe1f4c511c3c50fa128860a88160943f1fd41bd87e8943b0b9416f847294371f5c3ec87d50b1612b42384a1982f6060c3b24a1781b6023250ac7f906f61fb224cc49908f5284e22c842e9423163c2c587a2941b26f42b3492f8b1a162c3f248638812154c49748238fe20dec3f247598e7a1e3c49d878c8e9b202c40888030e8f12b4237474581b6022a39ec555038a177a39ac2d509e20f9e00f83e887c70f9c01083e28e67163c2c487aa8e63037c02a47078fa20dec3e943298e5a1cbc38340b5865202d4191472b87421caa397c1af0b6d1cb62c6858f0f391cae1d280148e0f1c1c3ce858d0b691ca62a183350e3f116c2c047078f3e0dec3ce47058c42218a381c5a114191bd62a788228857154c21546bd8ac605ba008c6bd0021000e35e8002803b1bd400e46518e3e194231cc71f0c7118de38f86368c6b1cd431a46698e6a19a2331c7350cc5192639a8648881f1d1c20746d38e8e1b4a347c7470d1d19763a2865c8d6b1d1435a468d8e8a1a3236ac73d0da91ba63a6872c8dcf1d3437446af8e9a1aba349c7590d251afe3ac86e682471afc09146b38d7e1aca339c6bf0ce50b0639482c08a5f1ccc29746d58e5e14ba349c72b0a5d197e398852e881f1c14207465d8e06103a32ac707081d0b0636a82c082471a4c091401d8cbe0072328c65d0039004632a80108c9f193c00846398ca20042001c639000518de31b80028c6b18d40014a0f8b5a120235cc4b10d7121362d6884c91a31534468497b8a9a25ea506c61f1235282e2d6819e93e715544f9442b881210aa504c54d0ad126e622a89b882d706140b549238c42248a410c5951041209e2d58826940f162443549db8c36276a380c5610e0126c614e8284935f26c44d74a0588060ff407d83449407144c164851a93b7168c29f89da94030a0416b47198e521c623a5c74b0ad527de462856a8d371cf434d47158e9a1c52498c0a5042519662af89308c9b16244fd84bf003a19643a3864d13ee123424580108e971d2c39c49ff81b606824fec2f30805195e01a805e8933126400a42338cae007210dc25704b2086c11949fb872227e60db85b893ef16dc2da81b7036a0e3c00849f5826a04cc0b049f3839a27c61e585de807300e40db815893df02840ac465380221bd432949ed8b1627ae24285b693d30dec3e049e78a260a9c28c49e581f208524f1c5890b6d27862a289148c6318c400149df86f6257a360c7350d812776093812502c1218e2a2886293b706ec2e549d9814e011a4ebc58d13ab0dec2da474b8e9a1d2c2db49d385e20ffa35cc4b3096a007435c81d093a312ec2ed497b878a25ea4e7c1a902ad273631482f50a31272e27d85b7139322c439149c7846a1062426c1a7033e02a442649c5890611ea4e1c5ab08f527060a881c5032d)) (q (ReplayFast.packedGroup 6 0x1fe40a6818f0e662aac180817d0daa28941aa835700f201f403d8227106e0fd208fcabb0062063c001873302e605fc0be82b50d321f843c487f50ee2047c51287c30bbe0e043354a4b9162256a34cc18f0e66294c3f48ac7144a27a4525466b8d32256a15acabb02fa05fc0b98031031e000c39982b50fc21e243fa8771023e28943e1838112b61d24447854114bd0ad655d817d02fe05cc0b88031000619ac15a4ac78f0e047c3b742b5838e07240e1818f0e6616c44f4895b0e921d4c44786ff144a0ad24f4c38b13d12aee55d87d295871ce439b86af111e065c1a685de957700c400188750d421d544ad8aad86f61f42375c8d107ea08cc04c86ea94a70dec1e28a4b92b61a642ef4a3794a6256a440c17302fe05f43ca8815023e1df2061c0c3005a0202376c9f712b500c601887de80c7032405f8062806300c43e946b1829a06bc4ad85b7053222041cb80970142065c0ac869b0d610e5e1cb86390dd927de4fb874e806328dc0018031031e1ccc3df8a4b02e605fc0be866a883b0ac420e4a9382ba00a401f466b8fb6150c3354a4b869206bc52981af14961c6e38d814d035e27ec3a787490d361ab4549403993f6206c01c4a4987920f2c0a681af0e361d3c3a4869b0d5a223c0ac8197032a177401a88be8e370f241e5814d035e256c2db838f110218cc329881d0e3629242ee875d0eb61a6c3578ac7032d292626084b9092522060a68880883f1d4c37f83f485c30e3c1704031946e063c00187330062107c3df8543038a05f4335c66b0eca0ce4365441d883a0c9a520c5db0e871d7434d815c8cd7150c158887c8caf18cc12e881c88d7150422e8108883f000c0c78733146e2ab4018441d80660572018c0310e85103e0c38543149100c6550803085630ce43b6425d8792234437b838f14520fe2028c46b023100c6358874f0eba21d434e86970d3e1904338840f12b60e3c0d785b713f60d2402885db095606bc2db8483038e07140e483490c9a00c415888f1096e09742a1841d0f1a1e3c3c585ab08ae234c23c8511066a09fc17b441d8a8629021f8c6530e36124a12ec7830f8e15740c385ab04b900c60e381c90ca2207433d803084bb12ac15888f1096e1f143e48457085e144423c85830536097417b4051838e07140e4814d07920fc4328881d0cf619ac319811d033202040288656881f0d2443a869d0c821a5c3a7895b071e0dd40d785b713f61d7435881c703922b0c5658abb0062176a08fc55d147100c64ad838f035e16dc4fd81c703920534319864d023a047c0cc808100620004349840f083a107c0874acb838e07240a681af07820f2440e87bf0c660474246819900ee1d5c2d587d68e8706bc3a18a5394a61d3a3a1c1af14a621d435087430eba1ac40d785b712b60e3c1ba89fb038e07242b587cb1596176c32688070eba176c2558acd8906270a565c1c7039205340d783c107922074319811d091a066440380770b561d5a564c1c703922b22461c54911852b262b5873911962974319881d07922aea563c14d14ba056431c80290cf6020255dc75d0dfa19fc55d881c958b2a0442d856a95871d7437e867b0cea194433e83c915771bdc07483f8946f1f7c001818f0e6628dc55d87d288db05343a787490d361b543568197032a11b408c800d1583020401b815c9103297408e88810d2d2afe236811895770e2c4ad8749111e06bc0a686ad032a065c3a786df0bbe0f241e585dd025e1a6c0a68aaf0692194433d8081157300f40ae4aaf860a00dc18a4a37831e000c3998aaf146e1f4a32fc70f0cbd298601d815c946f2aac0be81710716256c3a986ff0ea21c9c0e281c314c21d942a081090876118422e84530ed21ddc3b982e7096228da530c7530dfe1d4439381c503862aec55c8341087629843d7845d0bb21f641738a3789fe28dc1fd4abd8a8221f255dc5410d952ae62a081090f092abe55787f5156f05fc55ac56b02fe06bc559c7391563232c4ce4aaf95562ab60bf87da856b0fd42ed83f301ca0ad410982330cfa070404780e895570e2c552c95b15471d3c550c69b10e923461e48aa08e8b151c2d083a30b9a0c2c3a289ba919b28741f946498fe612bc3f8463186060c143184051805a0142099c03b02fa053444d862e82530d04466410d954603a44684007829a15ac39c88cb02b600ec01b8a5d152a1cdc447873f0c821abc43585df07960f245528129025e04cc086819b021e020422786790c92001a554c1290266043a552c56b0e7222545524aa784421ba2552c2330bfe20743258a83045a18d418280370db908b6181822d062519a60b189f50cd2013a551c67d0cfe08cc5418aa18dee0fca54fc18b030e1d9254ec5a10752245a54dc5a110be173254cc4fb09f2050450e4a9788ba15f2370c7270dc12a560a681ad007a0562549c1590126065a548c0050225096600282588e8b06fc48688610e8a0dc2001c00313c21f7245fc12f117d26ee2d085cd13760db24f0c5a113c12a3e16689b0951b102c40f4a89879e0f345378a889517273c43c4a898c6220740e384c110d52a1e264842e94bf297c2ed845308ba2a163f784b10fe521e62a2887895070e341c48632950305fc52ec14d14b929fe1bc863294fb12c4410419186ee0c040a6817d007624a436d86e50d7e1a841ab819102b129ee0be88998076) (q (ReplayFast.packedGroup 6 0x177c0e381c90e7a001c523841d0006121c56781af15ba1d3c3a9869b0dfe0de41fa809912c50de656e87530dfe071c0e4837b15aa19443d8868106f12b762ca818f12b627ec194838f15b712445224acf8b2a2a7c0c581c514a61dba52ac003000e18943ec44878c4a06bc0be848714aa16542ef85db096e2b3a569c95b12a20fca565c37b12b5121e0be84870fcd10760038003148e2b4c565875d0eb61a6c45881af0616150c4ad8375029a1072565c5950bbe071c0e485db061618942a187d9096e0ac4565874f0ea61a6c37f81c7039206bc1138adb07220fd404cc14d0132057256dc96307ea2b661ba838f064e00cc4748632959706bc4ad89fb15952b5e2ad855d0f152b5619a872915921e2a569ca4702fa1bb40038a47000618942ca85db0fb212dc2ef8acf959e2b4634d817d10e92b3e0e381c90b2a05340be8039035e1d3c4ad8acb8b6e08cc1c784910c952b262ae88dd8a822372563c18b0ab6150438f4ac585ce12c427c471f86821c7a1bcc2e707f20de40744abb88b610c2394c55b0e512ad60be892d14ba18ca541c543066a11845414aab81ce11ca541c23714ff09bc20c826b054e29ee16282fa948f291c3ee4a6b8b560c2c2a1886c948f001c30d800292c3002c03a48e9829a06ac0ae48cd866a230a099c13306d1220624a8418800f1f6c0bf80068ddb2a843ae4007956a001a371c38b0dd9121e1bd8aa486f30b9c4a0809d07f1001e00387db0eba23145264007800e1f4a144c2e3090e13e2003c7db000e1f72099c0db06e104362b1853c800f001c099800306f2043414480028d330fe414883f486f30a240bf862f0e72232c49687410dfe1cfc36688810b2a176c2ef844b127612dc1bc88cb125a05343718033044e18cc143830b0a8e0e8c2d08699065504360bf810c917f167c42e4379838e072450e822707e618cc1ba8379050e1f94412c90d0d47167c55546998452071c0e48a1d04b208dc55d87b6821b112c2b487390e82232c37f8a810b2a176c25b85df038e0724086865103221a0452d41338fb61f7409981810ad61ce4003859511021a8c2ee8a250d5e0f042ca814d0b420e8c3ab80770336065c0d48825025e0f241e586988d4722040c0856b0e72232c39f8727000628940c0892d074616842ec83c9044e187c31987d9050e0b94225890d0d4613e21bec0a7008504ce00387dd0266000c1be8a24906f1ce401986e286fb05fc52687391196064439f87270d5e22041e083750b421d5c03b83ef07920f2c2ca814d06fa17740cb819b035204bc4128699903a1a3c25087d9095e04621bec2890896291a144c61f0fb106460a68a6a8267000c51287dd07820e8c2d0875700ee05fc526873911961d0437f86af11020f241e58595029a04cc2ee8197033606a40d6812f104a1944340883709421f62099c3c90796071c32886810c3e1f6441b81ad1339001e00387d2812305340ac8197032a00dc06388be801f089c52382910c65001e001800f000e16542ef81c70392176c048817d02661f343e587c10c5e187c44087390e821f2446586ff096e24b41138633143a0de41f941338b2a177c0c881330fd102462ca85df0bb602443e687cb0f8205fc30f87c9089612dc50482270e721d0446586ff150204341be8a7e821b16542ef81c70392176c25b86510d02053452d86eb035a0562048c5950bbe02441bb838d07121fa40bf8a4d118a2b22048c5950bbe071c0e485db029a23a440987e90c3e203449d84b7044e1b4c18080910dfa1bec36f86d50dce0c4c1aa8221051209ea003c3c507960f243f587c10fd204cc4408a4d0d32001c3a081c7044e1bfc3288a830d02187c07487e7143a0fea007c003001e23342ca85df038e07242ed8375021a05f453d87cd0f96168431788810c3e1ce43e48961119612dc496881d0c660a1c55dc90d1557151424d85d094f716542ed81331026187c406893b100e12ac52f410d8b2a177c0e381c90bb6053408687cd0f9605fc30f87c9089612dc50486510e721d0434088cb0dfe2a0452d8a6b835a27ba52dc0e9143a0fe2086c5950bb612ac1c6810d1026187c406893b14d504362ca85df038e0724440810c948f176411384f9053218ca466c7bf0fb60f241a488811506089c003400f8006003c52d85950bbe071c0e4817d148e1f343e5862f1102187c39c87410f92232c37f892d1199291e2ca85df0bb6053409988130c3e203425b8a47044d296e52d87be925b05340d6892c94b7165452d85dd0266204c30f880d026612ac2578a6b900e297e24d89c294b70f24113814d148f18c453d400f8b2a000c00785df0bb607240e384ab14b61f343e5817f0c3e1f244b0844b096e282411988c50cfa291a52dc8e90fb5291e37e83f501d2023c24f89c291d316542ef81c70392220434c810d949a1d0437f810c801f1efc001800f11d128de0d68ab891d30d243ed800782fe1654003400f946e23a40074a37918a29343ed48e98fb61a660bf856b10b62a52007c6fd0b2a1a6400787db02fe2b22440c17f15891a660e383c907961f7430f82330d321f6241bca1d14d51a6650e867d14d519ae0d885b7023a065215ac4b9148d089e0e481c71039047e0a88a5a80f71524474403188a210c2001c0030062047c03d87cf110206bc50a8a3680f728544ad87530dfe1d2435f874f0fda) (ReplayFast.packedGroup 6 0x71c0e48595029a064404b86970d5a223c0cc85db096e046400e86908d6716543b185df0eba2a840b986b28ec70714359c78f0c4e2af2297c52f001d13f601e8a44869b0f3c1e681af0b2a05344ad81b1069a0e141c381970c661acc40e87631459042e27c810b09f914be29787db035e05340bf8847148d227e2ca895b03621b861ca83931489190e1c28387148914be55b880c8513190c297411581f61002007c00f025e045414487dc8c63165440e82270c6119861858399064d0a263ec828906620cfc31383ed14aa1db40be8661038a24643df89850fae0f341e784af10421d7434d86a70dc203fc510466194aa0a24198833f0a7e189c2ca814d07da24643b687bf0f0a26143eb830102120f341e784af08a61f5420486930daa1a5c3ae8a2d0dc10ac633083d08513189c29f828902e61b2a144c6270a7e21ec144875d0d4e0ac40e28a2102061f5243dc55b10f50ac6313853f0d950a2652a86270a7e21f43eb84af10421e120d6c401080e0b1c17c4115801e04bc3ec87dd0a7e189c52a8a890c4e27843ae870d0ec61d7c3ad8a5504e614fc3138595029a24b408a83310f7e26143eb87d50602296208ac7270d5e16540a6887d149212bc08a87d5113e110452c840910c61e043c382b114ea04041448a690c9e28ac0e481ad032d29262ca8a48925b1c9c353869b14aa14fc3138595029a0fb42ad8453021215ec2be833f02e2297448c89850fae1e143b6844d14de12bc0e28163125a0a240258838951316543ac86f314b7114c0844a558c4e2a7a524c7fb113e1e32379c5db127612c43fd42738c4e0cec29f84610af614dc091c7050766245a007c12314aa1f643ee812f04e6003c3ed46e1903a113452e8a95156a1bcc370828880cb00ec032400f82fe291c39b888f0e72232c540873f0e4e112c2ca8a49095e177452d898502fe291c39b888f0e72232c540814d0e7e1c9c22587bf152a003a52dc3ad095e15140a689e10f5e1f4414483cd148a023c0d6892d0e0a05643b6853b00660ccc1934a49953e1f5a516c595038e1b3e25c85dc84e704bc13987da8d3f1b3c34f4079860201e2139ca9f02fe291c39b888f12761f5a091ca5502461f643ed82730fb9248e1d88a2c84e705fc5238739119604bc4918a951502053439b888f0e7e1c9c2258985001f0c042ca83cd0dce2a7c3eb84af1512177403e800f148a09cc1ac498593c21f42491c3c10f7e151419783ad046e248c191853b0e090dfe20486e8824716543ec812314921cdc447873d0bb61e4c25589848247296c3ed407986b60d5403e807906fe20e208ac1ab028604542448122946f053451b4a5b8b2a05fc5238737111e176c49d84ab14b52a7e2cf8879037e1c12379c651103a1bcc1e883010c6608bc1bf831295270aec12b4a5594aa04ba52dc96f0fad295631087dc9493204c407817f148f112c2b44985896220042b1897188aa10c2477c55b086118c625c81410c610e460d881b30c960e3c24785b483670e440d985b891d3061c0b4474385ce250417083f907222aaa0d8c1b10e3712442db46eb8ab62aea34ec45f00f5198e02e81128c6325c42ee446d8206288220fc41f12b509761f980c107f5013e013804e8443049c089412f80061f7a04cc1c9038e08cc36b8393072a291424384910286113417484fc807306bc2ca86970d42223c3aa85db12b616dc25b8393072a2b6a006c48f09f1000e00187d2800f22c43524003948e001c001800d0442165452981af007202641e583c90f7e0e2c4ad8749111e17740a687490d5a0654097801d0ca22074348867b0c6211b204cc1af0b2a05342ef875d0eb61a6c45886af12b627ec0cb866b071e0e2c3278663152500e62ca80990bbe05f42ca814d0072294c52442218c4a097437687bf029a06bc4ad874f0d361b7c1e481c70392165411385ff02ba00dc31886350daa088418945819036056212ec1c50b022a7c34e87530dfe16543a4888f0e9e1a6c0e381c904ba23a437586ed87161efa12ec69d0ea61bfc2ca8749111e176c0a681af0e9e1a6c376871b157216540e381c904ba258c1fa471b838a1e0c3e4876b0aba25043d6870786822372376c391071e0e2c52284b70f911a760e381c9035e16544ad89fb0b6e0e3c1c587c90922291431c84b70d02176c3b086ff14b516060be8aa30b2a05340be8039035e256c2db838f07161f24248841d948a12dc37685da86f30c2c51242b1898609044c288f081332b443ae400d800e291c0018099144a1894185841d06f21f641e483cb078a06bc2ca814d0562256c3a787490d361ab44478197032a177425c84af003a1944348867b07de0204006811887df00a447481188563150c15883c9079606bc2ca814d06ea0e3c1c8832700660fbc3a185dc87df06bc2ca84b9103a0fbc2db874f0e921d4c34d888f0dfe23a432b43ef892218ca1bcc2b10616150c0e285d9153e1f641bc895b0ea21c9c1f784850616150c3c287d70aba23ba1f7c54305620fbc27c82e70f0a2b243d744878286124427d43ef8876110456b858086f30fbc1c8838f0bb20f241138a4506f22b6220ec3c50c4a16540be87d9083a2a8c38d441d82fa2a942ec8595029a05f401c83c9071e0fbc1138a45156a0de60a184910d3a1c9c27e4099948e107404c875b11621c1c4ad409994aa16542ed84b1096e)))) (q (q (ReplayFast.packedGroup 6 0x172a592c3c506f60fca582c12716092c8e2d6847a927b136c49e4b1f8ac22c7a344c0050d122512590c5450b9122f62a683c9117921fe2ce887e93ef0e2c4cc854d13ed29ce2268a72963f07a40b44b1d861a14f258dc58f035e296a58cc03b02ea056258bc3c911e12c0e2af8b0291df114c47746878d0e044213ac62504e92c562ac860f14712c4e29f85c896230cdc1934b0f83b617e2586c14b02c9241e2af84d1120d1a0e0b2868302212c2e1c5899892a325444cc43fb85320a4c1fd4b098aea0c8a583c4970b912c1625c84fe960716a429e4b018352067a57fc3950b712bf62b081e10bf52bee25c81cb140d13162628a0692071d743ad86df11620c4c2da88df8452240a2e9c8df15410ace15982bf09f100e62a680388b9f174c29985ce81cf039c1fa4af98716257a4d9c9b307161c8c458895e95ef091c2194af580b201ca579c55313052bc62d6847e824f049c3674a17834e0c260548a16860f0ab435942e1860e0c2216dc3011241026e17083f307ea0b6c04d847295df07942fd4aed8c12167427381e30bf12bae17a8629080d1b2e18586cb0ead1b0613786c104d511b63ea879b0aae11b2574c0b70156068a573c33700852b9614e828295c702a404540fd815a0852058c0b101f92b860bb8551029621221a8c2b306a12b7e2af8438955304045548424924718844914add867615ea56dc33b14692b6619d8a5c8437189c10d4ad78c0a17e256ac0d700a92b4606b808c959f140c2014ac98a8e14f2560c2ef0a212af625589c295770da416a8478818302fc06085de8a0f180428385fa957300ec5504ab782de2ad60c280549557162c1bf4aa3870216342dc4aa186020e0418a4a8985ce13fa53bc38b12b529d615d842294df12bc4c14a698b461732336c0610cda059252ec62508c60b7252dc5810b6d295625f8232949315540e681630196177a522c02900fd1c6e0da871a948315540e6804d02c528de185832a94570e4c2da409181220e5a12bc33f04ad27fe0bb86e2883b0c0420e4873831621ca4f8c5390a7617da4cbc089034d25ce1ee85fa883b00ec20e49218ad2247e34987369177155c081817b1176291a48cc4ad0812229a44fc139029107262ca81c913e1225e304891e911b181c4b9485b87ae17ea423c6210b9920ee0d7874a8ed3072c4fa886a8ec703844ff47558b1212c44e546e184d629ec13746d983b6183c2fd46d78d261d22365c2cd06e11b2624e80148d830b1412546b3816e0052358c30111091a7e24a847a8cbb0bd4136464381560692318c537034d16160b080c90d71160e27c888d0ad104ae09581168a5f16a40f4819e89fb18cc1f7446b8aae20cc349816302c2102c025804d10a910760d78381081f056444b831487df0aec1a8c0cd10390d360b1813102c90c5e312846a85d3102441d42dd8b0614c42c24097812e2adc3ed425781f601d2127c3cd11e1089e0598042821713242184097838a0004097810b0c46025c235879284370cc42074097812e06fc29f8623121a0ec447185c90a6e188c22e857d0233080447340978a7e025a085c001025e042c08c87da838f08e44b4410b82161f720cbc2f3080d04660a6817f03522482085c545012f128404b409986020d5a04bc61d0762174a03ec03b0c5e216c0ac40398892159a007c39701420572000c00f025e14bc00087d9012e00e419f8331029a06bc3df80990e9e1a6c03e4099835e0534085869700f900e604c817300710266551809902161a5c43a410b92b60e542ca81b10726194c34881af0b6e12140a686ad111e0654516811881330fb45518595069a1ac204bc7d9000206bc0a683ed0bb2025c19f83310676065c0be876b0ed2042c44f844d0e9e1d443a4869b0e4e223c243809902ba123c27e4197829a06bc3df810b10ea1a843aa889e82170aec15989190eda11340028a610d3e095a04cc69b0dbe17640e381c90b2a042c37b8227013208cc36b81970602086c174844d090e28dc319421b851e0c4a0cbc1c9038e0ac204bc1c50073150401c40818aba265a01cc6270d9500663138a3880031654000833f06620cec3ec80190bbe1d7434d803910e9006600c803982fa1db200cc1c5029a06bc2ca80190e9e1d2434d888f0bb612c401c807d94c21db201cc5410f061f143138a5a803316540d785b7090a123c0d8895b0ec6211c2ca876b0f5a193c522844d000a1b0425b82dd0bb61b2410d4001835e16540a683ed0d6600e42ef875d0eb61b7c34d870d11621abc4ad85b7036206540cb848f090a025c31c86530c66192c550867b0d221b6403e83810032046453c8017097204ac36a8081000200dc32e8441085218c4174824f062d006600c801b07de020203ec173012e192c2ca814d07da0d4403e839680731acc01c85950e92223c2ed84b1083a07141a8c541145500e620e81c7038a06bc2ca814d12b616dc0d8848f090a00e41c386430ca6192c25b85410d22176c515875d0eb61abc08c819900fb01f41a8862d08161b5201cc1c50b2a06bc2db8485091e06c44ad841d038e072452083950dc200e431c86530cf61a442ca84b70bb61d6c357814d02322b040cc4a418b2a05341f683970142150451584b1148128ae56b817d0b2a189c53b441d954616540d785b7090a123c4ad81b10ec61072496c62710f9211e01c88748ec7) (q (ReplayFast.packedGroup 6 0xb141234b41866623241934b3987b22d32574c5490169170615685c115d2005252ac4c114a92966185875716820da2528c5990b2e1e722c1c44b0b0525de25d897710c50ede30d83b691ab188c46a48e188a6106244bc43114a210d20f3cb3911c21f7c2a688970fba0c2c3e881e70f36159439c88b10fbe06bc0a6895b012e296259cc8e10fbe153459c856a8327064c2384b3991c21f7c2a6817102ee1e1459c8567087611140b687d4967305dc3c281710a7205a2490c0010f35238629c89210e9e231447087d908962ce42b748e192421d3c46288e10ade14e459cc17102ee1e144b9c1e102d1248649089730fb205dc3c281e1167125ce44b87dd03ce1e6c18589730fa1248644b87dd06161f440f3879b12421f644b9cb73129b184c29d853916de136426b802503ca25ca490c30b0fa2079c3cd859b05fe24840f181e103ca1e140128151129a1f4c30a8b6f09ca13843ea891f0fad253644b87dd06161f440f38acb0f35248622588970fba0c2c3e881e70f36166c17f8b390f0a26f40a8892116e614ec29c861516de17ec16a83dd004a138c4a687d708121f5259cc8970fba0c2c3e881e70f361cbc3cd84850fae2ce45b9cacb0fa52ce629d85390c2a2dbc2fd8b3905aa1292470c5390876111447087d496e317340dfc1bf10612dbe29d853913e217e45b6c0e107b62dae0f18024912f0c2c3e881e70f36166c29d853905fe14d445c889716422dac3ec89350c3a1f7c2a6812e96d7079c3cd817f0a7622e429a82ff0a720c2c3e8859b112e17440d4899d11961ce45b3c44b0add225e0a6817f0942126c20887d90fae247c3ea8431086a2d9c2a689bd0fbe21bc0f886bd01be225a5b3c7d9089605fc00085690fbe1ce4465899d035218242e6491f8a9e102448f4ad18872291e2188455048d253629d85390e0b139c2fc44a587ba00920f3c30b0fa214ec0f387390e6e22c44478705148e1f7c2c9854d16ce06a44a681c30bba23042ef84a509560f3c3ee85b70b72120c14c838708f61f5c24684c108e525360f38737111e1c1452387df0a9a2d9c29d8ad103ce1ce44658737111e1c1452387df0a9a2d9c0d4830b02fe14ec29c81a7011a035c0b7894d0f092d9e185853b16ce067c0d28b6981b202325b3c30b0fa21f7c2c9853b16ce070c2ef83c106f223240d280d9014a2da40eb802496d30bbc314840296cf14ec0cf4a478a76291c0ed819e948f076c3828a470a760054568c0a9034d291e185853b0a72004c0e387d5088a2d9c0d48ae10f0a07a40b78ad1034d1c16185853b0a721f64523870496cf067c0d281ed01192d960dc8014948f112c0ed819f034e06a40dc808d15c2035c5234b6388aa243a50bc1bd0029212e29d884a8e0b1f640f38737111e1ce445887df0a9a285c3eb893b095e0de44c181c306161f442c9853b033e069c0d480a913d61c143ee4a4782de1e1250bc7df0a9a0c2c3e885930fb2079c39b888f0a7614e429a8a170386177425584b1141e11ec3ea849d169e10e250bc19f034e21340d480a9011a1b24010801f01ae2bc42788ae50d7a10643c2843b15c1129629d84a483cf285c21d84450faa14e421a843105a6091c5b181e7137a05fc29d896d033e069c0548a4711d61f625b1ca17088a1f5421d853916c310c421a81d910e1079e50b84450faa10ec29c89b50862079c50b84450faa0c2c29d86bd16bb067c0d380a915a1285e0bf830b0a7614e42b4854d0a9e26f43ef87d503d21af450b8b5d004a2d7e06b81a696bb14ec29c84e50c020b4421c4a1783d22d2c50b852e96b705dc3c2488b83aa05a242ac3490e5a222a182c303060a215241ac54f088a040c41a856888b3116426982450865247e48f881896b316ac23c4b57917212a25aac78902061fba5a9c53901692b3e2008405054a0be2132c45b04d209941a0800893ff1404567416d8ac605b421a89ff086127264e484f896a32d4440b858d0fd92d462c485930fd523d64078589102102d611b88c3083202d447a498b8ab2262a5a7c2cb05052d3613f8015073e02141b64b4b89ce1802522c0e114892d261c08998968f14cc23d4a4581b222a21acc0fb0809031e1ac8355018e29125a2c4d70bed254628c851305b2120c4a883f282cf07140a88166968716244cc855512a92d0613f8828967f223c35f85df0bb60d5409a82b9098d2cf629a853316770dcc1b480ab011527a64f487c307021f824a7c2c305360bea32fc65f129d2ce60f78b34966f13842fb4b3589c617e2561c13b09d927fe06e8870934f07c44d340798b3601e248cc44112310e462c7839080fb060403e49338aa627fa0e3c549038d13ae2a9893289d3029c00a43bd89d2008c27543b98772004c1de46578b12195a48cc557123100062ea800094b31654561483b8b1e20ea45dc445117519ae2c7866a94a7163c52940038baa000a4ffc59114b11d662ca8758883b053420e45518aa227fa0d9c58f0365071e25181c68363163c0d84933881224ca397c58f0e5d2bce25d8af2849f164c127471f8ab61c7a094c54102511cf62ca873c938316544e049ab8b5226aa599c4db15bd25b62a4896c90f7150443d411d8ab21f7a028c11d00a12cc613582c504dd243e4878024965f158429e4b2d8aba06243834a69837629a2510c1c514412cae21d84189653169429e4b278b46) (ReplayFast.packedGroup 6 0x299a625cbe308be30b417982ef1052268a60ec70f111e30745794c49905e00925f1c39b17c5311e570878a988b1ffc2758806959f15d42b88ace98871f543eb878502062e8a620c1030f05068e5b281a2922b14fc48a4c3f92be1f5a61ec72f0f3530ee3c4838b0f0530a661487f098732e5c6174c37828e085261ac7a9178a04ba382c55f0e0930ce16382d50a2d30c62ac85fa9357156430589aa985f2fac2ed4ad78a622b5a5f6c4d90c262fb24aacbeb12a91c4e2c584850e2627aa616c62914092ffe5ff87c898571c542384c2987161f1a60acc1500a90f9e01183e6984f26943d48801101e1e4c5f78103096220840b9893e984b0c2c5fa89bd1362308e0108ba8984316ac23f4c1f89c6009245dc8bb0f891bb637687dc97ff203c1c587f291772ffc400485b8ab2169c306885a81e303c40c645238a46163c3d087a511761dfa287c50f042d307625d84eb10c6176c09882bb019a0ac2443c16900ce05ba12cc88704b1304e24284fa8eb31d6460987a2983700043d24c1980021e8a60bc7a90f3e0e2c3cc4c1581be035c1b54c1187b230441b54bfd97fa176a609c93b0f4930460678402957716ac55d4c0f80822d0255dc281157530362d5828107aa0da255ac53902d22ad460141998b1e0662605c79b0dda256a604c3d70c223004603c4cb0bf924c60548930980b2f043c14c038a7205ba07ec0b301f91bb637687d2980326c45fc83df0bf92ffe1c587ee97fb2ff4258878f0e7a1e925fec7a10e7a1e2a5fdc95b0f49153e2af854e97f30b3c4d849798a9a25e20ccc1af03312fde042801497eb0da45f8837097e707143c14bf181b62ea25f7c7a9038a1e4a5f6c1470a2d2fae5f584b1095e1fea5f5c7fd09762012500c3df09c228025f4c0dd00491cee5de8815100e1ffc406873b0f212f9e49087de97cb256c3d3483582f620d248ac61b12292f8e1cf801497c31ebc3e987d70faa26cc3ec4bcb92b62f2c2da4bdf8f3200043e74bd780422f5a5eec95f0f452f6e09d85f683f707e40fd840497b3169c304891497af008c0f9473b97821cec5794bd58b720e2c3e389eb0f912ede2a68bb710292f4e3d3800110292f463d48001102d08ee14e823a979f1ea440b88130a9a0002236c46d0f092f363f987ef0fe22f043c44bcb8f4612143d24bc9901612144084bc7825e1eaa5e2c8170aa620025e1cb1b0f492f0608182e8977f27dc3cf45998b3216542c887a28b331eac2cc880a977b15343ff85531029284650887a90b3220225ddc54d0acd2ee65d687950aae200a5dbc54d0aaa1e425cac1eb03da00925c8cb9117292ed639985950f512ece2ee87d909621f525d8c13b08f52ebe0bf8568972b2e5440b4bad8aa615543c54bab81c203641b5c36b0a760dba5d4c0a701152e9e5cb8ba5825e1e6a47cc14d11f12e8e204842497431f1c20487c4973f204c40788090f2620042568b9d881222ea5cdc5a1121a17425ccc5a707be0dba5cbcb930fbd2e562c4859110112e4e2a987d4972316242c5880a971f2bc41de82d6971724142ef4b87837617425c1c7850aae1f525bfc14b02c12d8e2a687da91af157c46b42a384c20a8c11d4a8d810e02cc0d2446b88d61a4c0e58a8c96bf03745af405981ae01620b3c55502cd10de29b8457086d12662d6849886b318a41ac456b8a9a15aa599c101097a10920cbc629032d197e204865e944f077410b49bd86161b2c4d88370930b0e8c185854915362c8424d8831015202cc365837113620caa46fc4cd099e009243fc31310bb0c043e840b5865e02d22a7c4db0a9d095639386cd09f2237c12a456f819a0acc00e86bb03a515362a689bc8a9f1694300454d8a9615345bf854f09a200c22a7c54b0a9a2e0c2a7856f0ec70784300456f8ec6120c2a787d90a9615345bf8b830ade1f7424287d708f20b34599456f96fe153c2a5854512e21d8c24183c1144e1f4c3ec844b0a9a05fc3d7856f0e821bfc4a0837510fd1d8e2a5854d16fe1d8c3ee8aed16fe1f642a5854d07821d8c3ee8b870dfa289c3e9854f10ba079c3df89850f5e2d8c1f0830c90bb152c5c1876310ba1f724c2c94106ee18244c24763970e1d3c51387d30a9a2e0c5c58762970f1f64225884f82fe2e1a3b1c51d0e5e16dc4eb879b03521f443b1884e97171f64225854b0a9a05fc00f81ef0ade1ce4458872f0f362adc58f4a278a9e152c2a68b83144e2e2c1ed802503de18542fc4b33890a1f5c5238b329717152c30a85f6944f07c41ee86008a9f2e0c5bf854d0a961394273802503e22e2c2fd86150fb22e2c2a68b7f09ce139401280bb0a9e289c255844b02fe14743e987010fba12145c6856e816b152422a80b4971b1ce439f88b10e4e27ec38d8a98971715345bf84e709ca00940f880df0d792e0e2a685a50fae16a43cd859d0fba05fc5bf8b8309a21f645c2c44b090a2e243974b838a9a16a43cd859d0fba06bc2d287d702fe2dfc5c2843b17062e263a78b87918a15ba5c2cb7f0a9610c25c1c51d13d611443ec4b8188961fca5bfc54f0fa92df60f8802496e32dc443f4ad78b3a136456b4ac98b3a2b225bdc48514b515362a687de96f3051c09e4b7783be07740124b7583aa06825b9c4d5006121a616a80e110d1135626984d500492dbe26886130bf909b6004826c969b005411c83229147060c00288a2858b))) (q (ReplayFast.packedGroup 6 0x2ebc2dc81e501da06a4071820f0172019c02b41f183e205ac12583430012099c4a782fb054a0ef260ac7dd012210543ab84e109c62f6425582af0b4e10ec60285610bce17cc50685230e7222c40a48549061603c41ba809681e303c42dc4c058b4e15244674bfb89061b2423b85b5010a0dd41b54be584e21d1a3abc7dd0122169c15787630a9a10ec3ab8411141a1ce439f88b10e1e2f3461f87d8979b2f345ff88bb16f20e2c602429985321e843d284ad0f452f7656685b4882302442d3841108f5230e14084808eaf02442d38bd90a920c2c20a872b012f230c04b87568e8f10243a34bd9855e11925dec72b17392ec64ad8bdd17f51d8e2b0876296d715842fd813b16f914260f182d783ca009212fc2ed0042169c16b8b9906de097c05283fe8a0f15145ec44f789b2078c2fe42af8fb6024427b85a708220aba27bc0910a12024428383d708be0f841ef83c1082a10ec5d88b6b0fba15342b3879b0b1e1d0437f873911621bb427b4b6b96d61f72444c70f11112dae42f8a110a920f5c1f083df078215342b387390e8222c437f830b16d613dc1ba8a3706460d1c037806b00822ed60e0821289ef16d427b802509060b645f6485f8b4e1a7a284c5450942217a283c0910b4e10ec5da8507176217f428485fd09ae13642b08bbc97ab0db42018bc9819e02940454bbd8a9a159c39c88cb134a05fc0ab80f18352009410a80f104212ed60488bb10b4e070c2a6843b0ace1cdc4198afd16b611b234fc4cb0d3d2ec63098090975f18f460b4ba98eae28dc06c8ba8973b1d5c5d48a36971f0bac0124b79985220225a2c3d7073e2c4607c8402960f07ac42649358616169c2fb836d0a622ea4195485f90be24d227bc3f30e7512d60f283e10bf9097625a84f704ba207257fc37d13792af6296831495670c2c5884a59808219824f0c48f13a30e3c4cc4909912224224d7c39b05e20ff24d0c72503410dbe045836e91cb16841d1854711ca2c1c2e488e3134202a44de8a36932f16444e848c1829a1e6a424c14d0f3d1a3e5b2868e8e9b16d43978c168e77256c3cf47138b561c4a392c1d718991c4e3958a588d1f16ac0cf461d836e2bfa112c2bb044a090a1f7c61d0b9d025e51b833706f9024604880970b42205c40a8349135e2ef421d831081231f6c04b85a10b5e16ac2c38bbd08760d2404883ef100119ae3d084bb0f45045e5de8bd2812f045c04b89e10c422ef45d245178f4a20843c7446f80420f644d1439789420e7430e8b208323231437a4097812e045c0c8431182fe06bc559856885670acc15d87250e1a13aa14cc7a10f4a1e8c5ce877e812f045c04b8bbd1241025e08b80970323205c3d58bbd029a06bc40a817f0876212204bc117176a064424a84f50622204c3d38467177a025c1cb869b157a1e9c0a681af0bba1d6c45886af02ba2f9433589e301420a641f843978eba2af42ee4311822e064424a843b0f362ed45de8baf0e6e223c188422182020882188cabd012e21aa0c8c43b022e2ef41a4846f100620543d58bc7102e202c0a681af07da05fc0aa85690e7222c44658aab12b61cbc540831103220a641cb446f94222ef41a4846f1002204c1f7c809186a05fc1f683ef0ad111be04887da87df1cfc60e873681232ef42b38a11177a0d2439c87371162232c357888f0f3604bc4ad872f07da0a640d78097150205fc50385df1182064404841178822045a1f3cb6516e90ef60b78169030a30521aec7ad07161eca157c1170c26076c0d3808906ba00941ef82ae86bb13645bc42eb87be2d12163c4d70a2d0abe26b85fc84130054095c27f15e1045e08b854510be2e1a08bc46f022e2bc413f82811386005427880871762069a08bc46f177a063c5c88117102a205c4058803102212b42048bc908760824458871512be27ac38d874d08e2028c14586530d2204ac174870f0e7e2eba104c43b0e722eba09ec9010bb9045e21d846f027a119420a8117132e04f40d3819f06ba0d945b282af058e0bc41f38024822f10ec237813d132e045a09ecbeb17222ef4629873a822f10ec20a846f08ca104c5f58b91177a063c0cf81a7035202a400a8bd5027a1ffc4068813100e27ac24284090e9e1d244e587130e1a223c0a18141022e311461785dd0d1e0fba09ec1a908ca0ef41758025027a08241038263171d2f56185872b06562b9c1914b8f97222ef43ee843b0ace1ce445885b917aa2ffc4f587f084c72f8c13142eb88760baa39dc1c303aa1cea105c3fd04160ffa175cbbd05d609f45c7823d0faa159c39f870f09d61f5a131c40304c61002629c1c3120b24142ee446f88de13342678025011207640d34c51932e0092267c4cf1385313e5d8819e989b076401244cd850213345ac4c4b938611fc16784cf16720092237c46f0fbd30de0eb8c3688df11bc21d8bbd17220f043ed85670e6e1f5444785db14cf12ec3eb4695836a16e2237c7df1896299c3ed843b0fba2e445de87d506161cac1b482710fae159c39c8715081212ec237848d0ace1cdc447873f0e1e1ce445884bb09d6218c579848b0fa6176c09889fb09f9051611986950289312e5338549061610541cc889d06460cac199837c94cf117c21d8c4b0fbe2e445de87d50fb61f5c2b38737111e1cfc3878739112a12ec27588630fa6176c15d86ed0f7e1ebc1e58aaf047e) (q (ReplayFast.packedGroup 6 0x22c460589150fb9107e3cd8ba907be0f843df860f0b4e156420f818b004a078c2fc84e3122a1f743838be09477078c59a441f87c20f7c2d383c1122a053430785590fa61f7437680250eda06bc0f1803b12b6107c2fc874f01ca04e434d8a3b042d2ea63128bb30a962e5c17585a717512ece3cd8bb3025d29760c5834114b92ece2d383df17530f84012855903c6182c26c85f8854f0a9c17d4b9982e221d25bcc1950fb50e3601e838d0629193601e8314898313043264b3b8baa2de2451c44f1145276e1f68b3a92ef16444bb45c18b82276a599c441166522962a688a4953f13d454f41238a8a1884091446b8aae11aa59fc593167d2e3e5d68000970f2eb46134b79972e2eca16dc54d05b52d5e2ea8c3896a72e0c6214b4b8b5a06925a2c5a3170d1a260be8688933f16a44cf40dd81ba030a0aac54d02a92cf62a68bc68b0715342c14b3b8a9a000a4b0c70712c125de2a989769077153441d474b8a9a1d2a519c54514651b762a686dc9287155c4a14b398b5a313a190c32118492cce2ab8bc09637102459948a58b262292583c14d163501f62a6807c8dc7153437149478a9a251a390c54d0e4129661998a5895db18545a249978aa6265a1eec4e3160d07c61ee81f0953f106c5d44a9d8ac605a2175c5a705d506660a6819891f3163c47c4a8d8b5e2a3254dc2ad16ad29f62af8b4a949b14c45a9411f8aaa047a4cdc54d149918be2a6862e8ad315342b444f78c2613da14cc3d7053126162a18b788eaf16843ab43978b420e5a48dc5ad034d21ce2d0898490b7157c576483f8c422a7a36bc5451535171e36b895a897b12f40828ba2899b151441f436f892a13320cac1950c36065429f806706de04242e3436f8a7e16841ce836f1625171e2e38bb910b624845e3485b832a14fc30b883e8b8f065430185a10a7e216c54d875710e6171c519485b832a14fc301883f8b42246a36ac44708821ee2323c5590c1e15f20cac0670a820654084860f172e0c5c5f3456780021f7a1c9cb9704db189c0974195832a1f7403380c3134a09b43ea87bf0f361f643c2876d035e00ec0ba81590d2e223c419839314fa1f7a1c9c85b038611b2136c067018626941c987bf0f361e143ef876d038a06bc01d817502b21a5c419846c8497092c13643938c4e15642d381f109ee2e3a0cac79b032a159a028c4b1038a17743ad86af11621d740d78647072a0e4c0284195832a150403385590b4e183c61885f70afa070c0f181e5107e05c4255868d8faa1f642208bca832b1e6c0ca8567970604ba0cac6250ab2169c61884f705d60b5a028c71b0e5e192c33a868d00a1059e2d58495083208ec23f40c38c4e0cfc0c582dc80a31a9c0a889c10daa06540618051020a059a045c535167a159c009829f01160db2439c5a10c061d5c29f8a9b1862266c589849b1062159c56180a91731019e4398067122b168448a436f92720e742d08a9d121a21841538c1106dd2bbe09787a085130a241894a3d8b4e150c577487380ce15044398a3d0b4e2bbe2ac88ce90e7019c51e854116722bbc42d85a70ab218342fb84ab038610ec59d88730eca2f2e5c18c4310ae11b259dc06710b6169c2ac860d0bee138409d8b3a8ecb05cc0be8764967715640f8802496731f740338a3d16722cea577c5a715dd2f165e28bd0947b28f45cb8be6977b306c4084baf901e12c440b4ba997d612b44054b7986160e6419883229677019c2308a3d17c21efa59cc5a711190ff61fe82c305360be24e4c9c90b6922362ac860f186222342fb4aef8c1e2bf251ec45d00cd143e19f8a3c81bb188c231800b031603ec19f8073080a2bd406e850e956b03ec19f807315ea03741094a6797e61e624f5ca670fbd22ee3e384bb0f9d223627184e105ad210e18583a30a8e26ea3abc4a7074e2c8212fc5a70bee17f4298825e8be70d7c25a406780ce1f6a2f3c0851085159e16782848a470e8c5ce44138b4e181c1ce829906be104c29a8539127217ec57185231585104e14c839d0c0e169c2094523859e0daa209c36913760b3c2988ac30bf510463ea84ad0fb1019e033850701210ef635188a90152005214cc39d0c0e22344f88531137503be3c189290ec9019e15780910b4e019c077829904c62e7a14cc067055e03bc048843b0b4e0a64188c54d06210a66131829886bf008400f84ec84c7185457e425f87322ea20f8c61515dd03c629c819281df024420884e300ce0abc23281f1004a03bc3648477073e03c2077c5a708fe09fc00a80ef0c2a098a0f8c4e105022f8c12f419397c62ce41b440f1810a0daa033c41300ce1d5c1578091087603c456184ed03261f742a685670e7e1c3c39c88b1003e07c45d88ab5179907c62a685670e721c544588a110b4e2f2c1ba8bff11762de41b4848517c9064e3ab82af00ce03c4276801f082a02442d38bbc81e30abc03387570a9a02442d3843b00420b3c07885670e721f7438a88b1059e008450884ab03e20bfc5d88bff182e22ec5bc89eb08122aac242819283e3169c59d40f1882a0c2c5ce8373074a022a033c4130fba30543ab809109c6138425582af0876019c2b085e70be6148c5068739029222c40bf8baf01e1019e60a8bd90eae024427184e1095610542a682af0b4e10ec2b38739116200940f8852317f6052423f827f0a7a0d7c1b3801502fe) (ReplayFast.packedGroup 6 0xbde304884280d71cac035418989460092035c06b135e28f4157818907ae0c2c2d385490be208e41f083df004a0f5c1ef82f7082e13642d388650a2117c62a4830b146e0c8c5fa834700821a3a251c4d90c26051c4d6418980d626bc51e82af180a17c42f4853100d60f5c1ef830b14c6144425188eb07be169c0c4406b8e5601aa439c8c50ad501ae51e89af00d621cc3ed8c050ac22ad63cd87850fb22ad458c86f50fba1ce445889ed0fad2c663fd8af5900205dc5c24ab5835e1f7253ec1af100120a65dd86f508921ed2035ca3d0b4e1f6c0358239105226f2035ca3d135e0f5c1858c050ac217d42f48549146e0c8c1a3806f00d6084c0d48785060a2b82439c5490616169c43288728e8b18243a24a1b8e7215aa4ffc08b173927ae0f18a7c8c0f181c42149e58c26261a472c60511c926ce397879e935f157c602486789a2219a0f7c1ef0c01233e2a188ce931f169c1ef88d6930f078c38248778a86118443b495781fa010a455c5591155255630785a707c2079461849458a7e18642bd44df89be1202479c1eb0e09239e0f58a7c90e3235c5ca471f924a0092238c13908610bb6095845302561c7c176812b08e214d431384530ab610d44c7857a90571ee425787b68e3f156c0ca46f383161c7a176c12b08a60bb4095855b16c11b6621a887108611aae09d84ee85db0bb409584570ab6065409584570b5e156c4928c5085db04ac37982ec84cb091413242ed8db204ac2c085af05da1aac2a0845308320aa42ba46d98db204ac379c55b08a6065236cc12b08e2156c176836305fe16bc229898d17fe067c0d487d90fae1efc3ee89ed0e9e1b7c37689290ed919264aa877081df30ec07742ed82562ecc17644718b5e04ac2a0886c86c714fc30d8a6885db213426f8024859719243fc41fb859e0b2c217419588620b4c21a412b821e04ac1eb81950ab2169c36c412b8a82011e2b28047021e04ac23881d703b2189c19d8b7906c6075c0ec81fb05da0092125c33b0186092a238c10f02560cec2d784610186002423883d512fa0bc42ba44718676189c2d789af0ae9059e204847082c3040c258836e82571594023812b0b5e059c0ec81d7021e188c22e802505de0f541fe82cf02c2280c4758be301f227fa1fec2ef07aa14640fe8be30805059e0958167028e16bc087862308ba239c2ba416782560ff42d7810f0c4611740b384f305de0f54167816111ce280c5b289e511d505863118be308060da4106816087fb04ac2d7810f0c46117406183fd05e615d65b2819e87fb144425188eb17c62d9407c8087008a02e20c4c087050a0dc2095c565008e043c5f1810f0c4e29a40c488e9078204ac3ef8beb17222e5c18287d90de61d741b2c70d16a50d8e1ea8024844b062c07d8af4825706241b1812b16ca16bc29c822506ca06921b1c10f02562d940c488e90b5e002c1fe836306c214f21b1c12b16ca0894610804506c61b2407c80b887fb189c0c58ab48313043c313818917c614e42d7836d06d2021c11d868f0aea0ff2347c82b08310626087868f128a06240ea895711e50626087868f128a16bc0c4853d12af0bfc5c887850faa1f640a589190fad06262d781890a7925560a58b188d1f043c5f18955050204ac392868e92ab2bc4608836a831325540b48c0303122b524aac5af034d251630c839d14d124fe0ed85fa917725544cc46d591761f12355c2ad095116260ba89448b0314fc30d8c14899f111c517442b8752238a182c6d50ffa11343da42258b5e30846088370821f159438185af0faa043c2ac860f03b62f042fd8c1b17961f641ef86ed0fba2cd458f895f0f0a1d3c3868b3282c314e42be410f8fa61f7c48a87dd0b121efc3768b970faa1594381822509ea0c5c3c2814b060a27ac0b98103021e111c3d78a5d0eda00ec0b081a906de070c4c3436f927e17720b0c5810b71043e3ea8785020605cc3eb89eb02961f7c5cb8b5312ee1c2c38883cb079222c432286ab1616058424681cb028a043a182c45d0a8216bc1b78495099e059c01289c703b202240d142258fa61f7c48a87dd0b122e5c3ea818f0fb2255c3eb8409090a26cc4af874f0ea21d243868719111e286c49d8b3b025a0f2c1e485ff003a15b435d81cf02961a4c18282250855255e3ef89150fba16245cb88e902561e1434781c302e6255a60dc1db0c1e14fc60ac5c114d12c7e0c38b1e9823021c3644bff83161c1a095c49d025523a62ae81d511d1255e3ea81030fb22cec25884410eba1a9c386895702c12f2e2d78bca97f70f743ab49c78946271a5f9c01309510d062308340951310fc5444be589c2230a5ecc281141d1eee3c98b2d0f752f362a0845d11012f2e1f081ed0bf51d5e5ca8bb300491b5e36b8757142d2f062d785591356182c1758b95004a0f846184bb38112246a5d4c5df0bb6070c255884c96f30cec23082dc95eb0cfc57a4ad78676237252fc58f0b2a205a456c26108310d061a082dc8e07011c3ed456795ae1c0a20fc4e314bd01d65cb8000808f1e6c48a8b79083e1f741ec83d507ae0f040238b970acd011e0d787bf008e05343ef876d062e1e1439e88ad1631011e31380fb03160cfc52e800b15ea01d40128047028e077407e4b358fae28ec01249ad8a3226b4289441f8faa2de41e08ba9083e2e5c3cd87df0fb2165425885db0eb6))))) (q (q (q (ReplayFast.packedGroup 6 0x6240fa828109c2169c24041f5801e141c0d9818905fa089c1ee81f503c20ef414743dd801e141c0d983dc85af0b5c2a743bd8c26301a0facb7d0a9d06ce0c482fd036613843ab41b3844e0bf41fc8bd9004906263ed800f0a0e089c2d381b303122bf430983bc8313003c28383dd0366141c17e8227001e169c0ed87d503ea06221c8c1b50b7907d630985fb0bfa135c01280890c6106ce17e82270b4e119422184a303662bf43b184e503ea0e443f987a502fe1b8a1c8c2fd0366089c2d38afd08ca1d8c27281f50946110c28c82fd044e169c57e81f50fe21214244879e83eb07d401241b38946110c28383911422169c1138465036614661c58bb109db1d3c462899a83671e7c3c487f10fe606bc0bb81b28723089c2af899f09ca169c0ed83908947141c3ee4439806e056a0fac55f03ea10e2221c227001e141c17e87c30f9a1f1c00785a708ca1f2424284430f3212260bf883a8887110c4cd44658abe134430985f68887162c2af81db16de18043e484ab09ca1214225802501762e3221cc5a7011207b40d0442b810e20ba20fc4d10abe00c21fcc5a7011207b4318860087bf17ec46b82d6828712240a184fa87a71ce45dd439198a20bf6011800f05fa04ac273855915a10bf63ed85a7044e0f4c27181b1001e0e4417e83dd8f7e1f4c3ee879b0aa21e121e9c00f0722089c2d384f713d60ef60c487d48723089c157841f07210abe4bf82ae8723089c17b87010faa1f5c3ec843d0dea1cfc387841116a50bf611384f707220bf41ee800f03131f5c3ec86f5116606221c8c2270b4e239c3ea43218fde10f43f942fd837607ba157c5a709b20abc30282fd0bee27c409b85310a2610ac4dd42fd89b218142fe42f789ce157c21c8023148d089e1ef83e1044e0092131c4530869089e1318227001e04ac2ac84e312e90a3e3ea87dd0fb21bd439c88b11815089e13183dd001e089c381841f09c61f543cd86ed0fba0a3c42f87d8851f163c37a873911622f72131c00f0b4e098c095860f130d098e3ed822703c60f043e987d7051e159c26c8613028e0abc3ee89e70a2614642c5848303820b640b882630ad50a3e00787d7044e1f543ec86f50e7222c428381888383084410b8b65015e0702131c7390e8222c437f85b707f206a4532425f837620f2113c00f0782169c2af89e509ce216c3ed87d30fb21bb44a389710f5d0626376895f0fb9025e475869c801f003c11b872b001e169c0c48549012d06263958549001e28f447f85e90ac217d451b830b06460cdc0c48227015a06341094255900220ec3d042498e56025e185809683df169c41641d395c21e4a0d9c4850e95066614a828f07e5064e2af8ac883130c2c1918ae7146d01ae0f184e30bf9003e51e87db00d6169c34f806b0312003c2d3830b032601ac185800f0732209c60f800f0b4e0c2c0c4839906d201ac413827f05f206620d8c56103dd06664e18aed0d91003e007885f00d5003e17b8263135e062412f830b0b4e175412482fd004a02ec190868f17761ce445886af0fba003c3dc87b30f2e0e440d7895b0d6a0dd41b6807711f20664570812d03a5003e05d84ab00ce0c3c1a4879b0a921a3c5dd8739119622c400787d917761ce445881b30e821bfc39f872711960b9c0d884f90722123c37786330cfe0b9c12a824107a621d41fc818101d1003e4d987f310921cec2d9848f0922003a190c5a7135e0bdc131830b077a152459742fd85ee092413189af0312097c03585a70ec60ef401287dd0d1e2eec39c88b106161e6c397895b09060dd41908b58849301ac4d7830b104e0e8412482fd14010ef63da87fd0f4229f43c5844915c10c862f3836c84c70624035830b0b4e0e8c2a388a906d2179c13142f783121c4c035425f83120bdc12f868f17761ce445887dd00d6138c1ee89c3090630f2131c30b0746148c11c83bc84bf26bc0c4806b07ba138c2d387b50ffa1e8422482f70ec629f46234189947a1f6c51e83d7135e0f841ef825f055e062212fc2630d1e0f841ef802500d6097c5dd87450fba1e6c39c88b109c62b343974263935e0f841ef806b0b4e1ed43fe802508920f742718bbb0e8a1e8439c88b110022714397425f87be2fea037c0b3002901ae51e87db00de18542d3830b00d60e641b4889d135e28f413182af0642097c5fc8bd513fe0bcc5fb425f8c2a169c185839906d2097c2fe83fd136104561998114864318542d381db010e3024251426380de169c03582630c0e26bc19087dd0f361e1423287fb0f6e110c27644658f361f7423285f10d1f10f422187b88be31e6c276c1af15c1119657a87fc864318542d3830b07320da40ed85fd180217ec167853109da0c8c19581390666255a037ca3d0fb61cac4d78a3d08ca0abc18585a700d60db41b488430c262bf402c806f064226c4600854912260c9c0fb81fd068e002c038406f8c260c2c2d3806b06da01bc06c89ff126901be30988e50616169c1b685fd0bf614c45e489ff146e0c8c042837d00de2ed2251c5fb0a621a3a232c4650616169c035836d06d226bc17b84a30be22fe43b18ab48be326bc035884300ce28f42d385f0908711942d3830b00d60da41b684a3810e0224624446580d6169c1858369004626c400f84650a922e72232c5a7061601ac1b48023136228f427b836d135e021c2a484650d1d) (q (ReplayFast.packedGroup 6 0x2bfa058c2190422034c05843d787ae003c5c885990b0a0d8a1ebc3d70c0521964388c308c0724bc432880887af0f5c2a082a30b83180c53481db0b810f5e1eb880b0b2e1fb2449c53f0c3206f2252c3ed025e2f1c5de8797094a1e720dfc5cd037e1722444c1c514a52216401887380021e82437c7cf0f8a154c5ef48658b2e1faa3f2c7e50fe10ece2c683b28fcb1f1c3ba86b10fc9185e3b987e3110a1fba2d3c7d512ee1f5a28dca670f9d13ce358876c899b008400f84f2863f05343d542a394a21e8c2cd87e48367128422e86170a7e106412d8537036615ea12dc5a7164106ce0d9853f08ba128420c82290c2e13342e885870a6e16742d1857d02e2061c0c58201134a173c1ba831f123a096c4df83e1054622643df42a38ed61dd43b98409051106ce250845d0a7e185c28d8419124e28cc29b857b03660cc4151485f8b5215643078b0e8c7f117c4e34605855a0c1c3024039807218fc47b485d8c1215842ce870102d6210e39d85f8907b05a429b819e9077051c51343ef875a0fba24fc59f093d20be0bc882d82060dba381c6210b9d1ace38186b2904f156c40ac453112d12961e286f8886b0384147425b88ba156c13088d304b610d21edc3db09491d8e2ce81228eaf16743018745986217e41af873b85aa0a3a345c68b0e211c762ac860d0af504de1098219026e0522359c59f093621e43598b128e07167c4308948848f091c16288d887a70b9c1e946ef8a220bbc572847c8dc7062c1a046d7936a290c16984ee81a3034c068816e8d6b156c51f469d8a7611ec167847e8cbb11ec24082a1050518c602080b7064d18b6186886c8c0f0f145a14605834202ac00a458982961622300cb91185d174e2e98b488beb18a458845f3881629b22f8c8c91699145e28b88108bdb2d940ec8214865b100c20082f506890c961928535065917ae1228a128bd3183c08445e78c2a261a2f1c06b0e79146651788570a3104d62ed81350bbd0ece173837b13910abe2ac81f10c1a28ec01283db166d06f62d182af10620ecc0de85cc8bc3189c16e45d18936167c2decb210832169e1548a328b0b0e8c176451d8bc614742f04567972625643ea4551891a06d44f1454f891626620ccc1990625148e0818b7e8a3315340bd810314410aee47884c3057610a2283c52d0a5211144a185d910690dfe2cb837e893f127c2e844d98a76136227bc5a50bed139e2a1833505ad139619d84630cb913660ed81a0896b151c1d6832689470cbc44944938756274a244c7cf0716205a237c149041d1196004826e888712c448486f481bb157406180fb01ba08940108ace885725745dd429b916a15a204fc8b1112a16341808aa30b6a0c4c090809f052e192c008871d02a610ac14d86e888572254557862c882716a449f42ab8556243206fc0df00e50ff6198866083f707ec4c943f9942a205a1f4c7d3155a1f721f2c7df001e0f8642e87be87bb1e241e2878687af16442c987e487a7200c220879502062ee40b9814b0b6a27243a786a70b0a1e544018bb902062c321dec1c303390e762a18331115d0e5e198894485fb14dc44b42eb967a205211fc23f0482207a16bc625118d0b264f487eb0fee0ddc3e642af8b460ec42e4429b881a124a14cc0df051f0f9400783e88123003c04840358302053c01a815a84c3115420c41f585920b5420241ef88c20cd452641b1836610640118139036214420d9c4191406146c0d8c26114c50626397877e81e317ac2f680e2811702fc05e816280d721cc3ae4067909e1d72007c5a700ce06241eb860d001e04ac4c782af12aa0092033c0670b4e2f9403381f503120f5c03585a7004a03c40f840678fb61f5c0f7818907ae07d40d8898f00ce06cc0fa81b1131e1f540f7808b051e1f620d9c4d707fa17f20d8c7d703ea06c40d98299004a1f543c28409096a12ac5ad84451112250a14cc1b10312169c2af826383e200920d9c1b30049089e5b387d88417123c515408b83ea022c3ee41ef836207d40c483d70b4e07bc105802505d614e45f1836908560db2105c1ed011218c45e541ef83de06241eb85a703b617cc2fd85fd004a14e41678be306d107be0c483d70b4e157c4c785090bf5022e0c483d701161b5c1cb84128117082c0c4839d05320f5c2d3898f03de022c49c8ae306d621844d1420b83120f5c2d382270bf60e7452280d9175614d4430846e83df06241eb898f0b4e089c5ca85fa8363169c0c483d703ea06c4157800f03de1c0c0c483d7041613dc3ec420b8fae07d40c483d70b4e0abc13181ef04160a3e21e83d3116227b40d7879a841716c43d08af50f1507be3ed81f503120f5c0f585fd0b4e17ec0cf81a909b2158429c8263001e2d941cd83690536082c502833d05ae07bc3e4878f051e1dda16bc7c70f1a1dd4147c14b00f907be2c5848502fe07ba131c263051e1f720d8c02316d606c2157c55f09ce17da147c18907ae0a6415784e70825098e0fa818907ae169c0f588e70bf617f42b084d9173e089e29c853103120f5c1ce89ba83eb18540c441ef8e9606a40f741b38ac2169c1f089a8831306cc007818902560bf44aa84530ab2243c4378262836706240d9800f0256114c2ac81948367003c0c4812b08a615644c64189801e169c0c481b303ea1c0c26d88c3031206cc113800f03ea1c0c17e82d683eb) (ReplayFast.packedGroup 6 0x1c24d807d04aa2d442a08483011e04740b0838116921d443a48727111e1f543ec84b102be13ec0a0813d027e1dca09ec553049e000409e85db0313033447d41618ede04fe19f892c823b120c03e800700b215742a0803b0ba605f417c81178b5a2c72047cb51059216d45a887d90e92223c512856680b309543ef4007893601f412a8b51092a120c5dc8059011e047415780070906125403e849b04aa2d445dc8059011e047408b84610a82189c19d8b790af605c40f787d9027e1e1c3c181610f1504fe0a5813f0f7e1f540b0c381096204f209fc1610fc5023e02c8255093601f4364849d092a120c04783f917722d4408e813f000f200c3f687950f9e0e040a581730b6a001c428413f96a204741fc80f90c4e2ee4000813f0fc61f143d08b4916ca1d3c09b86df03162ae43b9413f96a2047409f818189621f6209fc62717722d442ee813d0eba0dd435381ad067e1d942918784823b2ee408e408f80b209545dc849b00fa2d4424a808f023b205c4008793175e137a047c255093612541828059177201f45a88483025e023c08e85df0eba1d6c3af86a711621c9c09f87ef0f12052c441413f93ae1f9c3f18ac50f61047603e8a24811f0f4c40b405980b2023c0e1825500fa126c24a8483040a2ee45a881891242101a077c6170f89016624a80ef060a002c04781c304aa2ee403e86c9093a126c24187d901ee062c02c811d03020704109813f035202cc12b8bc715de1d545e8418196a2189c164812f15de12943cf411d83162d9409b85710af20674274896080b3062c36480f701de002c04781c3093601f412a8b510a82127424a80c307720b2451283e1023a16b45b2805913b2068a08ecbb90a362f1c5e8890317f903be04781c304aa2ee42a0807d093612542418461040a03bc0618bc703022f42077c54103861184102808f04aa01f424d8495090603bc19d83dc81df023c0e18255177212540778205124204721eecbb907ba2f1a102c49d09c503be23085410936125424188dd0af60814313812f141603bc3cf43dd97722d440c08188811f023c157c46103de0cd411b8bff055d023e12a8bb9093601f45a886c9011e127424a8483060a0fe42768bc7170e0ca43a887490e4e223c5fe83dd019a17640e28517090e2a643cf44ed893a070c271cb6514150fe631383af066206b607c81ac87a72d4440887bd07f20f4c3fc44df829605cc416447788821f52226c5a51119095612a807d0b4a1564215c54116390d86307887c85f32c1c3ce42af80121b0212ac60f00e216942ac807d093612542418877060a09542fc84ab0fba1f643e987d107661eba12ac5590b4a28ec0f2802509c217dc166848080e3169415740598172016403841c98c1a16942ac8c310bf2138c1ed41899772205c3d488010ef62fbc3c98151175e20ba0c0c2c9144a0f845a8811717fa240c28d411796760b24480407d830201f45358116830301f408b85490616097c0c0800f092a2edc5f341818b56043208bc00f0936097c1b38483022e06040c488130f4e1f2c3bc81af029a00ec0be8a5a8313126c3ee84830936003c12f82f90302150403e83670b56062460b87990ece16d43a786df12520bfc436418989061cbc3a781810eda1b7c00782f9093604bc28f848304be06040e487bf071624a2077c255080e0d843bf8189025e1d3c36f80ee880f1eac3e7877d02fa00ec58343618aaa2f7c1b08b0b0e9e1a6c2c44255902e2f442aa879281df147c2aa80ee83931e7c3fb88490ee21f0c39781af0e9e1a6c5304181822e01f424a82f904be06ac0c087d283572b1c0078b6317a5060624d849505f2097c24187d9001e1f7c3ee83670dda1e6c5f387af089a0b9c4e485d715a5045e007849b092a159412f8bcf001e0be424d825f06ce120c276874c80fb003c24d849505f2097c364849d0906045c2a68407177a023c241842b03021bd439b888f0e7e1c9c39c88b1087a15341b3874d102e1fdc3d487cd175e28b40e484f90ef6053403e81ab143906063b9818104a910ae2a68aef090610f423b84df0f561fe424481af0855137e23b843d0aca18ac2a6836709061a3c0e184df02e204bc5df886e8d1f12c42a685dd032306443ae44df890603dc0e08213027e06a43aa44778aca2f3a203c5490e56101c23b8565001e2f3a23bc79b0a921cbc3a788c508ee1bd4317877288ef01045598828880f203c3fe87a50e5e1d3c462862f0eee0104559868f1775045e24a87d9080e003c24a825f0256045a203c00f0936125417c825f0b56120c08b800f172e22140078bc70fba1e6c2588477080e1d6a23bc30b104222d43c2440791621cba1b3ca5f0e661ea217cc495008a097c17c436180021d9a17cc00f032b2d8c5f34045808a15042d586c9093a13a404283fd0256156c229853d06ce065417c404597c6011429c830b02560d841b5847712e90d862d583d907aa0d8417cc4df004901162a08be30b561b241b8847711de04ac52c83fd0d9202b45f18c0d093a125402288cd06620be43138406916b15044ca4869923621a4507425f8d92021c5a5849d16c908960ea825e81bf150435983d681bb062c07d822501be0372457c80f0b1a23d400787e6915316b44ca460786f6181a094c60f0ab6114c0948896913b156c2a0896681c3038436c487189aa10ca2c2c9850732))) (q (ReplayFast.packedGroup 6 0x232c45881af029a0e4c3e087e307860144530876e80a3189c2a985410f82163c28780c30f0e11741f080510fcd0f0e2d882c912b50e4e465818f07260f0c22e83170f0609543e180c30ed612b60ba8874878717544374393916206bc551421f843e2a9a1c6cb890b690d8e00787de869f054c55e42df85be0f0c1f942f1912a22c430e852507190246048807a826704cc147836881231154048426d860e190a132c54514d106ae31c864f0cf618d410e80c681bf2d441768366811f037c08b81ab07ae1504047812b05da1e6c13687dd0fb214843df876d0fae06bc0be803b16f5023e3df80df022e06ac3ee87d90fae12140474117822e037c3ee411788c2150408b812b05da1bcc3cd826d0a3e14844df87bf0eda04240be8627069e1f4a08bc4610a8209942ad86f3022e061c178879b0f7e1db425687d085e316b446d870915aa12741f341178a82156c4df826d022e1e6a136c12f04da2b6a132c4610a821f7c00387090b5a1e6c5c784610a820e4c08441d785e208d413740df8e6609cc48a84610a821f7c30d858106c6174406f81090386075c0ec837509c628944df85e5004a1d743b086df0e1a1bfc3ec87d307e60b643df887f0452099423b473384e611842a0879b0c36042438ec9bf025d1c2620c8235059d09d622e8274859f11ec23f82cf0505181e19d8adb12f91596011801f07d506ae3ef81ab061e159430381ab0aca1f7c18784610a821bcc061812b13d21f8451187088c0f09343dd87eb0aaa0bb45e841ab88c206ac06186f50f8506ae3ef87d903e22cb41f686f503561e0c3e687c10f8e121430345658fbe09342a083010aca0f141bb86f30e121eec4048801029624ca384c7d9165a0f5c5d688bb090a1f5a2b2c3010fbe1f6459683d70aca1c241c0895f0e922b1c5d68bff0af61e14204814b0d251c2623080c30fed159623080c30fe106ae2b2812b05da06aa23bc47716a51bd60f78bff0de91c16313889c8deb00245414695890a27520f8c4ab03e2156c34a843089c7138c5f5469588a607c2347ca9f100518363c487f9059620822ddc48514e50d962a6844506fe25aa1b0c44f030615a21a7c38b1131080e2c984b7079a25e20f5c37b0d29072609782ed0f3504e642b81c080e318340e4855909be150438e813906c216a40388763087621ec00781ea83f31f5c208868c83d707ac0f8c4110fad07ae3ee879b07ae1f443eb87d90faa2d4c24281af0e160d943478715069e1d1a09cc60d0ab207242a0857f03f20f6c2dd81eb0272080c0cf413983f20f6c2dd885f027207ac306855903e2003c10a81b9011a069a0fcc0710c1a15640e485410afe21ec26f85f718622b0c0fc81f48b7707242a083610ab201c43b1860d0afe1c7421d887b07b61f740f185f909561e6c0b881af16a62ac43854365890a16ec1b2874e8d3b06a40d7819f0f35196609d8be8839319643cd8331067e003c3e887bf0eda07243c28175083a1bd20e4c1e1039119660ed81c88a5f1f8c3e2841d0ee512b60be841c83930cc419f860d0ab2003c3e887bf0eda1bd42a081c90fb211742be8171095a10743cd44ad8c1a16a44d5869c83930cc40e4833b0f5e1efc37a86590faa0cfc3b6843f0fae12143ea84ad001e1f441c083d700762a8436d86df0e121d3c2dd81a9035e1e6c2978b528deb1d8c3ee46598c1a19643ee859d0e0a1a761ed8c308cb319643cd833f0eda0cc43df800f0fa2183444e817108391a3e4d289190f09196630685a910ca23cc1ed462b830e15744b946018c460cc416e45e78702027a1c3c38713f1178646481148bb30c0439045d785de0b1a285c0f50c52142c17985ec858f184c16345138c52135456084d5004a051c28945cd867a2baa2ccc3db0bf9134630984d103b619622bdc55b0fa90d661ac8bed07b5130e47884c314e905b60b68168818303040754579977622cc30e457182ee052c5244567829605dc0db89ef0535155e2a687688a472db42fb42638c2a179c131451b830e178228cc2cd0869145e1148541083113b62a183351469138e25588ee89bf150446a44bd854e01ea25ac1ef10ed09d619c827488430cc452e8a3900160372155c619075a0cc42a185390a6e0c8c2e682ab16250fe62ab852b08420592131c3db0abe235c13142a387f20a8a252c7a906ce003c39644878b2a1e6a21cc3a30a8e2e6a203c3cb01820fd2073c3cb01cd027e44a809f15410fe60078598829f053c21c43dd896a0f4e02085f086df06cc3ab42f98baa180215dc55305750abe5d68bfc84af15541b742558aaa2222102c4450a3107062ab8850835b155c25e4047801e011a0b0c6c90d3904f62228568823b126c3ee40a580820ebc11b8324811f1f443ef81610ed9016605780a51695001e24e8255000e016410d808f174d0166003849b04aa127424a8059178a023e0c381d516ca20f202cc059000e095403e84950906023c596811d035a04f43bb81610fcd06b63f181610ee504f62a0807d093612542a98001027a0bfc18088a90f3904f62588553030e04f20b0c03b0ba504f6230855d16a2150456b8a250592240c2ed411d800e023c596855d04aa127424a886f0b5a061c1f38ad511b5023e02c800700fa0954364849d092a120c182808f0f921f1443787c10f5a12c41d987c3030e189c07c8b65026d023e24a830500b2) (q (ReplayFast.packedGroup 6 0x278c2da80a302360a2c3194125887a164425885531209029e20485910962154c092875f14de049c09680a71825049625887270e1e13ec0928862822f12c42a9873f0e6e1c9c447812709f504160da8ae0808b152418585af008a14f206ec48d0916192a053cc2b0e45027e0568041031a04da04dc17f06c5011e2ac804501ba2d440538a250fbe156c2a587d30faa0fa43ee81051162011c3ec809b12be1be43eb81170f5d026e2ac804501ba2d443ef87dd014e1f4c2a58a250ab61f5404d805b008e1f6425885db0ec21bfc3ae86a7020a22c41f487d103ea07bc3d7843f05ce052c4fd871b07660fdc2478a2902e6022a023c10501ba1f74053804507d21f442a584f5008e027c3df4047808e026e3b680a70fa601143e8809b020a225435881ef0f7d04162ac87df008a1f4405387d301ba1f740fa82550f36156c3ea8b51144a152c3ad8104813715643ef80450fa2029c3e980dd0fba07d412a879b0eda0fa42ad87d516a228942a587af013604164cb8ba90fad026e0ba814b0eba1d6c3b086a711621bfc52081eb0b72026c0e589f5020a095a0c0c6e711620b244af85b50b720d5c1aa8491091e025411182b70c6d054637a808e81bb03741eb85310c361aca06ec5310c3606cc0a880dd0d6607c20a8c61b03ea15643ef81c3038a138c3cd40dd8ab201140538a250fbe152c2f2875d0dbe03740a887d30d621f4206ec61b0f7e22e406e415183661f643b086ff0c36156402280a7144a03741ba87d30eda25040c583410f5d037629b8531037d029e0fa857b014e052c3d784470af6029c00580dd02a21db40fa81030d121eba099c10307c20f0c3e887af0eda0e041e7814b007600143368315009611ac36d40a78c4e1b8c05385590ab614c4004808f0676189c23182f515b21394099824b05a208342024151814e1efa042c0850fa903762ae833f01b9029e2ac81f503de15ec05381b30fba060422e860102e21f7c0a581c10d4a1aa4028870f0f3605440cd41818ab21f7c0fa81ef0af607143cd815103021c440cdc7af099e1f5a0c0c64503de1ebc05381f50aba188c210857b08ba18040b8876d000a23f20a8c0a708ba01142ad851f000e066a099c62308c60bd427289cd05a6181a053c55b0556029c0b8818b0faa15643ef81810ab615643ef804503de07d4081830516a214dc3ee87af0eda00140a582570386044434e88450d09029e2ac804505562d4431383310aba156c0f7800b01ba1f540f782dd087601140fa85590fbe152c08180a70fa21f643d7876d079e12c40bc800502661a2c212852b04ae072c11f804b0d0504ce0fa81030a961a2c21440a783de07d42ac87df0a9602160c081030bb61d74353870d084a10a429587af0eda05e412b8a4107f2072c025823e808f14c413a40458ab614c40238537010a26140a88045137a0cc41fe80a70a7214c42f84045810a04cc298855b02a214e46068047130a0ff42ac87df0a9614dc022823900de11ec2788b39124104ce2ad8531008e26140228239053d0216099855b0a62011c2ac87df0aba14dc29c872b05420afc20a89bd047200542748087010a0c9c3cd85730aee2e3c0d881f312610a8620b81330ab614c4023872b0a6e14e451b832306720df41b886cb05420a1215fc5390a622c2420c41338ab614c4023853900fa1cac55d8537026609fc00a85590a962e943898087086a246a0cdc531083208e414f8623066215642ad8539099a23242f88327151a02b40cd429f8a6e14e462582ce83eb15743c2419b83ea0fac20041518732011a08fc5ad15e20a7c167402f89020b3432e402d89da129200ec6af0a9a0544410873d038a047c2ab8a49057e19a400e802f005a1a4437489c10336046c55f402380462f5c237457d88961f62292c30106ee1b72291c0fb0b99148630f81c7121a22e42e7451f8c46001c3778bcc8a1f16341bd89d70b720d541ab8121051a02541f844ed8e5a166c3f544978b3e125c30f8b2110f2243414f894887df128448683ee87570eac0cb43dd866615241ee44e3837614dc2988a6909c318142e543d38a7214c419983d3168112b631286b488fb13b4375850112d90a7624a84c9053a2d1c440429d899211ec4e1847d0a6e0a745a78a8687870f343e8409180fa02421c9c03b0db90d862a48c0f11d5096612c83608103014404087da86c705cc3c8415d8b4a18542af84db0a4617e2040c17f0c79014602883631162256c0ae83930f0e06bc02880810fbe01c446585b105920ce43b781751339057602880810fbe01c41c988cb0b62292c164837b067205721c9c0510fbe163c0d783931162078430780710aba16e44f68823089a16942fc88ab09c20a621c9c0710aba150446588b1072611743058b990af90e4e3f98acb0fcd0206465854100a21f7c5cc898a80a3232c43a808100a20cc4313854302e215fc10d84b5001603743b2415d8f1212b43b840818102175418b8003937e000a040c15d01020e4c3f7408182ba02045d6800281031f640d7818f11622154028854313da0e4c3f180810ff50e4e2a9800282bb014437a882680a3232c45881af029a0144095855b07261efc53b83c30a821fcc4f6872f0fe2120c2d588e108fe057411d8bff10b10f0e3128317113a1e240c586488727189c028812b11962e6444e405191620f0c4658b990e0a) (ReplayFast.packedGroup 6 0x16c4187809300e2037c3ef80470c4e07dc3c281730faa26fc1878133010901260498071017a117406280750f36012409f876c80931f441c08301012a011c01d817d030e236c02483150dca19cc03080050f5d02f605e8092818b025418781be817b189c0844095861e024c03880470676137c047409381d6024c2a080950fb2117405e409581d61f4c27a80c50faa02543c28b83008a024c00787d10b1a0c041c5830f008e16c43078bff0f5e0c145f08941000e113408186fd0df60a743868181095610a2075c76d012a024c00787d10eca10743cd85a9001e0c3c023842a818b150404980c5008a003c3e8858d06021f4c1c584f30db61b7c35f874f06ae2a8c4ad807703521e6c26c8b02818b04a404940bd8316191a04ac62b0127025418b8092812b024c3e985b1061e037c1c58045012a04ac3e883e101de02f43ae875b018a1b7c45886e70fb216e457c835701d606a403b8b2d034216b43f240bd8fa6024c022809501de0c3c09583e10fbe2e4c2d880df07162d5c2ed810f0b7229dc0d480bc821f0c3c095874f0ea61b7c37f87d9128212c43da8b2d0c2d03be3e9838b0fbe16c418780df008a02540e18b3b0fb2023c075c7610dfe25043d740c5974e02561878047011e2052049c9bf061e024c0e487d0812715043e985b1061e037c1c58301012602542298902812b1f4c1c587df01261d6c45889990b620c3c06f83c506021b9c1aa828d0b7204841ab80950ec21bfc3ae870d018a03ac10e80110d8608c44a08a71164a1ff4287825309d503ae049875d0dbe1f4c180838b06250316049875d0dbe1d6c18087d307160c4c22e838b0fbe22c44cc84830a2d024e3e987df078a0c041a4810f0b620c3c06f838b018a024c189822902722f34075818b01de265c3f241398fbe2ee417c8ba9055d024e3e987df078a16c418780df008e114c4df88a080ff00a4049807e818b1f7c1e283010b620c3c06f838b0db6225436f86bf0df61d3c1aa8357133216e403b81a9018a15543c089410a1e11a40d7851d077a1e6a062c12106ae02541aa828d0bbe176c09a80c5057211ca087c7d3021e04e423184f50fbe0c3c09587d10b620ee45dc80df0a82050431280eb0382179c3ad41c1878a0c041c585db0956254410682010c7e00540e0848313ae174c3a480330d7e252c05c41c1915a144209cc30f011d043e22d87d30fbe16c418780df0716011c2a0808f008a26fc087879b05da0f8448188a081d715040238625152d02f6505879a80eb1f7c229807480cb1f7444987dd0f3601c448a853f124608ec3ef81b3008e019429683e1072e086c22980bc80cb1f740e0879b00ca269403881b30a7e248c3ef823b104e02f63eb87d90f0a1f543b2813880cb1f740e0879b00e224543e8853f12461f7c2ca823b0c320fb40d98109043610ec2298b970f5e1f5c3ec88c10eda1efc3ea8005007605f4204865f06fe1a4c120866f0e161a5c032806116362a5405e80ea8477186429f804703ef0cfc51841c184e61f7207fc4b901fe095a075c0eb0ca21a020dfc047102a04aa0a8c33502831504230810b008e0b5c0a8410b808e189c56e405189b610c2022c10b0fbe011451282ed0f360204391807d0fae01443ec8485011e1ebc53987d28217150402887d9008a01f43eb80470782003c30784130fa227a43df879b12be1d3c34d81af029a2984085818b0ed9014602280510baa2894176879b021f0c5c38e40518c4a011403e87d707ae0f043ef83e5001e07dc0df89e90faa1e6c2048317134a2e0c2e34045808e0f040228a250c1e104c3cd80510e161a940a68b1500fa1f5c25a810f03ee0c5c3ea8b830f0a1d9420481030382070c2fe84ab03221092087c045144a183c02383c108261e6c0d787d10a8601f43eb87d913da1d3c34d82c10217011c1e0860f08261e6c0d7807d0fae1f644f687490d5a1d4438c8485048e0144391870b0baa0f5c323889d08761f544e58b330e8e05042b7835311f10116007810b008a1e6a085c7df0a8601f43eb8081025e1c8c5cb89bf0fa6061c39484ad0f5e16ec3ec407d808e0f042268a250b56233c1e0844d144a011c087810b07821134512810f0b56150403e8453083211fc047823a856f12142c687170e9e1d1c1a585b4806f00dc01e88388217115c08541bf808e06fa155c23301b9091e02382aa837f16a42fd85f703da135c0df41f796de219c2998457086e241c25681f7048d08e62a3859f0936106411c8439059d0ace25b881c855712ac27b81f08543072c367429f808e254a135c41904de09ac49384a884d71064137826b093a29ea14cc2990d790a762d285f90a3211e2145c59d00e206cc0f081ee84eb0b4456f425591722d12125c4510539046e009811a847f24343814223894214820fac3c106d6289209cc1c5027107ce11b86c083df011c3a241b1836209ea09cc139166507ae30481e115fa217439886bc837f011c147802517b630c20dac8b9064906c6369881c8337158c44b41918f5e111c3ea416791921bd209bc307065504962d2847e823708e4083c0430655029e4888940814710f405184090b2212c42a982b30bb61d743ad870d0e2a108c15b8746814710f42a981911276028c4278716814710f40538125019a20742c884b10e8e059c051874f0ea21c34462872710c6282408384fa8147)))) (q (q (ReplayFast.packedGroup 6 0x11dc3ec4019802623a402c8b83000e0f5c29f81b3122a17042c081f10fbe28940e187d90bca1d7438684768027006400380130a860cc403085af0b0a1982030c0590faa1f44023805900ca004c1ce843b00e21f7c00388e90f0a1f5c517845d00c21f6200cc0650092016403888e90f0a052c5c1800707ae011c00c80c305da0f845d086d50f8a10ec453407380b2001c2d4860f03b607ba02cc1370f7e01243ee853f0265004e0178064800f004c3ee8007005f01243df4013800e0bb42d6853f0249001e1db802f000e01cc48d830b141602a403b80910fa20bfc00988e90fba11344df86c915e21f7c03e858d095609c41ad86e714ad00be003807312360c2c50580a9011a033c08f80910662189c2004013909a001e2a185ad008e04ec29e830b16d2004c1678725005e1374003402f8a8616b4023853d11d2076c4df830b076e2d443ef813b16d21c9405580590fa20bfc03b8a0f005e09c41618139144a0d6c373875b175104ee5a585430b5a011c29e87250372058208fc307023d04e619883fe826f011c00f88148267168c176862c824b011c58e4107936e1a64325402b87f62742013c02b004d03f62b18b7281e31ce439b88b1111e13042ed40ed8b3a182442d855f07bd038e0ea8a0a81b31094214840b0485034e304859d0a8a126c43c890d10c20492068c8b9016f15142ce860916e102d609888fa8167076c50540b189660972006c2e5001902be0e584c4815b0e3c245838c813f114444b409194160c2448d40838d76074203dc185107901be0c28a9c80db18a44fe823e80d3052c2ab40578a9a111458d8409098628bc5798189132d0156041819c80a30bf40cf40318102286a011c00f0fa1007e22a801f15d20cdc19a80b50a9208dc03d8023038e23ac0188b6300ae06344838459174a014429b85af01621c7c1f18083033a02bc071405180a209b4195405186fa01bc0d24043878228942d782488063158c22a807b004623ac00f8549046e24940188459004a2ddc07685010a0a03f409b82148047115400f8549046e01ec02184a7093620c445c832b00de02b40c980230ac614f436b85bf08e2077410a402388aa007c574833500f6010c41882370a9222e4195849b094e0cdc05a818d015a01bc1be88b9013e16fc0d2802305d62d8c04d828503ea1f6c03587588087115400f8ae9066e00242a4823700f6010c54d8bf3020d010e22a801f15d20cd405a823700f615240488043086210cc29b82450cb9010e23a84dd0a7a0a9c2168268803f08dc22a807b0a720c2c4b884ab0086007c02a8069036a0c94464816715360ab41df84db00a101a619a81e70fb5015600f80430a7208dc22a8971095626e429d807b0942071c475847d120e1c7c5b18051064a0cbc097879b01062d940d2405196c614ec241837511920c1c0558379025e06943d587a916861dfa00fc539046e11544b889b9061614ec03d84830266007c25084c9038e11f4483871f0a02140c282860301a201441378185001101465b18171065e04bc5bb85ed00da1ea200fc13302e2010c29c845513720c2c29d807b090601440048069066a0cbc5bb816f00aa2d7c00f80b3093607ac36b40b3805a1f74036c0d9143e2a943d340698a9208dc22a81b5064a23241354051830a04ca021c53908aa25c44dc807b063601a402880430082221c36489a70d55010e22a807b0a72152411b8971063601a4028831d137214ec004804306fa09bc05981a5097a211c5f984db0a360652034c23711d6140c020846480a30c6c11b84550a7601ec02880c5094e002409186e080a30c6c01984550a9208dc185853b0a7201ec241805104d600240368707008202dc36480d280a30c6c02880710281014629c845512e2227c18d830b0a7601ec05b805100d21274364806f008202b40c6820e80d30c6c29c8549046e11544b889b9061601ec2778bf31322159402181d700d2124a028c03308aa152411b807b0906014417b8bf31322010c493826f00d2034c1ed849281a7180c04d80d301b21e4440687e90fea201c34a814b1036056a06cc56b0e961ce40d488b1033e0ca2069c09b0f26204c0a5889b133502de18d831d0a9208dc22a8971137214ec03d80e10db204ec05b826f0012010404b86c903ca13ba05bc0d301b2196401984ab16c6026c24182d9124e140c17d806f0802069407889a5108e2f445e98583178502c64dc84550db2034c4b8813b0a9208dc03d853d016a2ba423a85ef066e13bc0e388eb0a021414058832b00de0862058c0b7016104ce22a812b8ac605b2094c7410dfe024c46888fa821f15844218afc82130c041bf40f383062a42077c0810e7103ae30881470a0a166206fc1e303ca037c01280f903fa0bbc47582c681bf078c0f2802505de0f6c3088403119201c43ff81e10f1605ec0f181e5004a0bbc30883db080a100c0ed87a1001e0ec440080810a5e1ce419e89650f6903164188041036902f622f8237065e0bd4232409590021fbc4eb874f118a18ba049c7410dfe1cdc4478406810b22542948ba106260c5410f822f006d01d61c7854e80e7150c14f40618aa616c4387870d0ebe0adc17c4027804e058a024c5410091014e079805300e5012603080470126137c19f80950092209c3c287af0faa1db40a5810303221a22030c095009203144138305012a) (q (ReplayFast.packedGroup 6 0xf1418085930e721cdc3a08093112a1b9c4478b3f0dfe05cc1898355026a093c10e81b082e70e240cc407f86022254373831500fe02620b7c54504ca05bc0b98830845f0c041c1864c82f302240b68178830308d40c0847e806700cc47641a194de070c0d040b5819a02d2115c467045619520d0c5a31062170c04381a0818b08dc19b80c4843f15340358216841f04fc0be82018402022446f419d80c20df40ce83228083021c0ce832b064601040304195876a151c09c813b032a083c193421b84061f7a0cac5470276065419342178bb60f143e9419d82fa2a3c0bc41958a8e04e409d819d032a0c8a108c3c50fbd083e09f819c841b03ec19983aa807f164c1e28978804f009c01f42098a9a229409d813902e2082448681bb090e177c1e0817b027e0832104c8a50a9a0824106c7d914de1f5a104c1710d4505a60ea8563156e05a2100c087093107fe0a4872483fb0a842ed83510bb907e6578813f16ca047400a41f782922bc20fac01b07a107ce25c82b283e30a844f982b30bb504760438b4a822304cc351817b027e2432021c01f172e00bc0bf8043025e15ac39f87370e1e223c3eb87df172e2fac2c8898316ae1f543ec80cd081210f4174811d026223ec0af84768087010c0f980bc808700bc004801f046e1524021832f03e6044421d87d70faa05fc2b48737111e1cfc387872700262e5c20481f1084608f413382d909f22044000805680871f5c3ea817f008507c625d81f0808704f45cb812f0fbe1cdc4478591008507ce251853b0245010e5ab80430f3507c6347881083df0bcc00a41ed8c52100c04682070cb507262a2863f039107ae17782d50a2107a617785f50029023e314816d01ea023a0f1c2ef02ce100a0a3c14700ca084201bc40d006d0776228887083b330dc01241d7839608ca0e9c1d916ca0194109403d807a103a0b0c16102c600520e4c3b1047d07063148147119200541ed80f9080106fe31485e0830f168c20c825b055217143218186837b06ec593416f826e09942e5816f142d06d653c80dc80ab114438f80550029014600f81c708a22d9402881d909aa21c4162851503fe1442028c451003e01420d9c4510335069609d810c81df05cc0d2406f80de158c22880ef112d069e0ba8014834b05bc00a419f8272172c2e4816f121906760bd8bf102f9065654789b1184605e205ec0bd0fb1064e225844f0f7102f63eb84850fb9029626d855f109622fa04bc0bd014a025a0c8c9a5037613820c6c54d171501ee0ea807a83172e5c57740a3890a028a0c4c34907d5061e1a483ba83070d24186418186920a0a0bec3710fa105ee1b487d082f30db43e8417787421f420bac3a50fa105ce1d487d0810f021c3e8408981121f420b8c3a30fa105be1d387d082db0f643e8416787aa1f420b1c39f0fa105861cd87d082a30e643e8414985021f420a0c27d0fa104fe13f87d082770c2c3e841398b421f4209bc5af0fa104ce2d587d0824b16c400989fa823f16c400985b880d305dc03440ff839603fa08ec553098502b62c580ac821f078408740f3889e03ca088c01f03e5029e22480a68217113c12c406f96ee01ba052c337014903be26985ea81af151449b40cf8afa00ba061c545037901ce190807281572e0403940a986d61f4204dc3730fa1024621e84248007000c04d408f80060cb2046c003185901f60018bd280ef000c5b1407380061fd2038c00306850196001818c80c3000c1a3405980060d12024c0030f95011e0018778808b03bc2b4402f80061f6a016c4450e41003e0f4856102de07a42d4800f16b9004e0098603001e2e42009c01316a200bc016884103da246c0018013005a1f442c68b51005e21040f6881301ae282c0d480470ac21e4c0228526808f000c0098b51005e00b43e8858d09b621040f68a0b0352200440984cb115e10f40b781d2808b000c0bd8812805f004c3e8858d0b0e047423d40138026003c1b3808704be0822009c00f06ce161c00982810e4a069a009c00f06ce161c009836b08fe0c1c5a54013801e21a41b340078292085a001c007000609344134007805e1efc3ea80070fbe18ac3c28003049a004a003cb93000e17541f68044800f001c31387d2800f1f4c01780070f36019404086a500e21f7c02387bf1472086c3b68785038a05d4236402f80921f74017861b0a7e019402386b305161e141b781c302e601243ee81b3000e07e2017c04900ca001c5d340038f5e000c02c804717fe11842a0864702e217a400389a50f7e17541f2802f0fba02dc1ba88990ed9000e02c80070f361f7c2a084610216000c18b808e80b31ebc0a8860f096901160038ba4802701c40af8007008e004c02c8b15008a1db43ee817903660dbc0e181f880b3004c1e0844c8033169434f40138026169408180070f36003c038815f008e0edc3078b150fba1db43d783e9032205e400c84cb0bf2070c23680810d49006600287d30fb2250434386fc802701c40af8007008e004c3ee81b303e20dbc0e1868d162a1d92009c7af0322040c003879b010205cc3428b150eda00140884007808e23a43c2800700b22e0c00980190fba012402280610c4a1efc3ea87d709ce28e4081819102e61ebc3b680050b4e1f7c42f84ab0d162e8a030c01300321f74022805911d2001c1eb81f100e61f7c5ab875d0e1a) (ReplayFast.packedGroup 6 0x22f206ac01305b5034e009812681a3004c38d40c580262342061c0130dd1030600989f2817f004c43540b980261bda05bc0130bb502ae00985dc814f001c40440a5800e1e4a050c0070f99027e0038800813b001c40b4099800e1f72047c0130b69021e00985b680ff16b403f813f0ae901fe09d8151026605ea03ec1370276080403e81ff02f901f62d680790402068a03cc13702ee083a036c013160901ae009848f070a0e32033c13702f1016654480d88087004c060403d836e0e5401e403f802606dc14d80a102a900e62a6856b0053179c39c401d82c2023a009c013000f01dc003801d00520fbc01f4029800e007410e83ad024614ec2a2811a803b00fc01780070c42030c00e89a5000612840e481230a6e027c0038123027220fc3eb82310051007600384a1024604e429b8621018620fc00e80fb030a05ac41d83b10462009403681eb08a205fc3eb879b029a00a61b287d4803b001c1d880070942072409181390ec618842e7823f05e601640f6819701ea081c6198188800f00bc01c8007092e187c2a284a1037a00a40688223008601ac00e40438f121fc43cf87f9040a1fba014c007092e187c2a284a1037a0a8c01c89a5003a000c01480b701ae107c11883750352243414382a90086106421d845f0ad21ce446586e9150205645d08085006e1eda021c7a306ca1e82014c0290fa6001c24b861f0a8a12840de82a30072269400e800300fa25a411487cf10161eac1bb830105120c4c20686db0dca1afc3508a81152a053c45b821100f100a63e980070c3e151425081bd003a125c01c8003078a276c0338799078a164c2b58737111e176c25f81350e721b9c1bb83010a4a02641aa8093005209dc40f4039805e010c3e984970c3e151425081bd003a00e4068822300d701ac3ef403980861f4c30f8545094206f403f845100721f7c4ed879a80ff1f4c24b861f0a8a12840de801d00fa16740c18b2e80fb05fc035880b063e1f3c401830106c901ae4ed866b0f4211144bd404380d61c042ce85610c1207842fc82d50532010a035c007044a01f2033c78d0bc61e8a00ec1390c3e007201fc007005d00760cf88e301de245a003c01d000e010c01f87d880871d8c304859d03c2158408785f901a60d7a01fc01d000e05fc2b5873f0e1e1ce446580b70a8a00fc02181990fad010e00e817f0c122a2a01fc6090b3a26940ed8190800f007405b83750ec60344304859d0046216c076803f03c2043c06a8007030a010c0bf82270e72225427987be808702ac0b8403f8fb200743b1885b01da010c0f28003007e15aa021c0250e7609d201fc01d004603443b180b706ea03b41e080a50fa61d0437f83f305ca0fd439f87270e722254304885b0abe00fc02d859d0bf212ac39d80bb0f7e08bc51487d7019e050a01fc003078201943e98947044e1d0437f87af07ea115407280e1000d00e62a286090b3a16f200ec7df003a08ec0ce401d8072010c02d8003007e019c40285910ad61ce439b88cb111e20cc00e80ef00d500763c7801d0f4901ae3c7814b000615140dd8b45106203dc04388530171019e001806b04761534097879b007203bc0dd854d007e000c01c80430a8a2d14418806701ee021c3c680b9029620dc5b34067834205ba01fc7d9007200fc4d2800316ce1ce446589cf01de1a8a01fc54501de047201cc7d9008608ec2a6812f007e00e40ca81bb00f500e601f803904761534097800300ce0f142a6856b0e6e223c49d878d00fe1f1a033c003013a00fe2c9803f017e0f1403380a7088615340718872817f08ec2a6812f01c61e7a01fc039047615340978003007e019c05383c50b2615ac221878b03e21f12053c49b0b3e15144b7826109ba0602033c19312de12ac4bd403f8006126c01c823b0a9a04bc2c985450f1202ac3cf814b01fe2d9c1018b450e721cfc39b81870e1e223c4198a490bfe18ec2b6803f049a11543f78b55150a036201fc14b04761f0c18085930a9a1ba43d9889511960c040a5849b0b2615145a2814f06ea06c4115831280731f6411d8111007e05fc01c403f8a9a0b2c0558067041100e6021805b0a8a00e400f80c5046e2fac595803e80730f142c98193007200fa04ec59304760b2c10f4039897212dc41584490072029c0c680bf013a258a021c23b008606762a6812f044a1e6a0cac54d1832293c3cf41718ee217643e141118b3e126c23d84ab047210ec0bf803f0479010e3ec8043143201862b5873911961e143b685890f7d010e50c8111008615ac4488111038a168c11d85450a9a01840ca813b02e2067419341958b26085c25787d6822308ec2a6859f093608e421d8a0d0e6e223c0ca847b09561cd4104813b02e20442104c593042d065611c843b0476283439b888f0a9a11540308241041205c40ca88248483126c2cf85931302085a11ec49b0a8a08ec2a6800104aa1e7a071c1bb01c507c62a6807f8e6e223c39c83c50b260ddc4f981f10cee01fa104c54702e204760dd811d093d071611d823d0f0a1e6c0e28208847b18343cf423b84761f7a079c13101e508ee31080c3045908c618087be845b1534490421d824614ec1ee41ab8602225418a8313155e1b9c2cb821d045a06aa10ec597060222543738aaf062a18d445b8679018d022e1e3808b07e906c62f986348333104423b417386ee))) (q (ReplayFast.packedGroup 6 0x8c400c803901be1fec3e2878b0702052c01e80410f6a2594227873901aa0204042848d006d010607d861305ea0cf42918359060e03ac10a4039804608c401c84450ad21ce41bf814b0f0900e600c87d6802b00b40108097002a1f543d787850eda040c4514015805a0074199894d06c208340e085d701f615243098509042a18c400a403182960d92016c099003a00b42688074805b1f5400e802300321f5c01084090ad61ce439f87370e8222c438788330f0a1bfc05e814b0fa6111458d81031286109c15e8178804b0e040164021805e026400e800f00e9007603b87df004200740128079049600c40174037870222c41c881aa8063026427a856b00721ce439b87c70f0622c444788330aa202f402b8040805308c401780990eda1efc1c08392804300840d98078804300dc03c862900de03f40ef84510052008429986bd02562b545ba811907cd00860ef80210ac618fc5b280548053007403c802500de13d43cd80990052011c20e8048804b01e40e380370c52009407a8031014e074c0178079004a029c2b587390e6e223c04c80650956014403440658042007c2288af680a31e14410879a8063007c22883d3112d009601b862900f2071c00e803100ca2d9402888eb075e03e461b8067004a14342fa82d103b9019603c8037003a00c4228807d00ca01e401b80870ad600ba043c62908a21ce445880990a26120c475808701f206a4109890b043101f600f819a80630f4c26a8451085e06fc1688188805300c42b580290f3101e601787df013a007401b84f5013201e42b5873900fa179c3df407d8ad61cdc447873f0e1e063c03e80f50c52125408888c9011224aa03cc09d0faa01e4050407d80fa1f52044c50b164501e646f84951645019e10c821503aa019200ec02f013e00dc04d807900ce0074314845109aa02ac07c80ae80cf114407d809301560584044816d00ce023405485390a1607ea055c62908a2135405580af91d607bc28840ab8c52058c0dc81e303b101e631481370a92071c09d8151015601e40868b6500ce1c940a380248157054409d862908a204541b0816d0a25029e00f81b2813f027c01740a5826e08d45b28988813f1f7c3ea809d013e02860c7856b0e7e1cdc38780b4813f12540fb872502ed0276017809b80ea0262049c1610a4501e60a8813b02ce05ec0a081e880eb01742b5406981021eaa02ec73901021e6a01bc077006e00ba02bc069029a295411983cd016d010606e864b070a023a01bc7d30132015c20d84f5008200dc2b5873900ea179c3e7403780ae2e9412580410ad61ce4458805d0f9e047440583e50dba047c047848b02a6048401b80c280bb15ac3eb805d01561e1202ec56b0e7222c409b81d501da2c0408f404180ae15ac39c88b10496017402089d70906014203ac37b0e821bfc39b888f078a02dc0938093018a03c42634041803e152409d813700a223ac0ba804080bb015c125856b003e11445e3819b0e7202043bf80ab0f45015e017807900ae200c3e7809d0ff204745e3856b088a055439c874102d604cc44a86ff024206a41a7809b101606d455540578fa601e4097805d0ad61cfc39b870f111e015c077809f02861114053856b09ea119c0968173014a052c087883480af01e4097805d0ad613d44fb80570e7222c41c5811f0352048444a87410dfe13d4092809b0faa1ce444a88b10716047c1a7812502421cdc44787410dfe031404980a100ea04240a440a18e7222c41c5811f0352057c09481371311015e2b5873911620e2c08f89f702421cdc44787410dfe031404988950e7e1c3c320812f0316111402b812507e20a5c1fd8313063214a401d8aa912c5017627a80a10f861f143cc84450ad21ce439f87370e8222c4320870f111e20cc37f812500ae050c3e381810f063104057814d020a2c34119864b028a19f41c7811302d60fec02e80e88303057c0948180813713d423383f105260a5c1f9831307820bfc180809a830702840408798830307540bb412d83aa13d4233817302ed043e0e1817680eb1ce44588b0b0716047c0908737111e1d0437f80c50126225438a82f1069e060c0a4840909762bcc55580ab00ea23ec18186d1025a043a0a4c38b07e21e3414b83fb015e0c6401d8962813704dc100809b029226820bbc201123501e603c802e80eb049403a817681571ce439b88b1111e049405540798fbe04bc3e9856b0f361cdc44780790ad61cdc39f870f0faa02d6447807d80ae1f5a03cc181027601f403c81a6814f029c51780b4830704943fd878b0157154403a80ab0c9504a639b888f078a0dec4528127025106061e2811082f3275c1bd808b055505de2a8864a816b2bcc4cb80b510c502ae06084c1016e02ac1e481d68027004c0fe417180260a8205ec013070d001e00380bc82df004c0c641078026041a034c01300d103c600980f08127004c0494129802604a2042c013010903fe00980fe80af004c02b4095800e025208bc013022d05ae009838c82b3004c3624155802615e20a6c0130ae1050e0098b16827f004c2b34139802617ca09ac013057504ce009829a824f004c09a41238026110a08ec0070911046e009820a8223004c5d4410f802609e207bc0130c3903be0038c3481db001c37640e5802625e2071c013123d0386009846a818f004c06340d78026) (q (ReplayFast.packedGroup 6 0x344319876d0f5e0014008800a8003001c00780610032000c1f6815f002a089c3a086710e6e223c39c88b10a9a00043b680cf0f7e008401d81550cfe0024021801d00be02fc06581f2801f001c0068015003e064c0128035003215ac39c88b101a21cdc419888f119615343b687850f5e052c5208171027e005a005c737111e1cfc320854d03e6207450380d301e5001e3ef8007002a00640058785019e003a005c015000e002c11387391162009403d81a915461efa005c1850006003400f83330016014c0b48024800f1f7c00d801900261e140038015032615a439c88cb0f0a000c19985490276054401983268027006400d800d003e1e14003c025002a089c39b888f0a9a20cc0a6873f0e4e1ce445880cf0f7e00840f9801309f2120c0fc8006804b0054116401b8a9a00540068921030a00aa007c14b0a9a15a401f87390e6e22c4447883301a2003a00bc005002e18cc24782e302d60a5408540178ad61cdc447873f0d9a15340f9881d00360392007c171029a003a008c3cf00c605ba004c67f0ad21d043388737111e153402180e502de017c06481f280070264004800d002e000c00c80110fa5005e0bf800d001200542b5873901021f6401b8011804615ac39c88b113ae120c4ef893d0fad00260bf80090fa615ac39b8833111e1ce445880150fbe009c3ec40098fa600b400680150fbe15ac39c80810012057c3a086ff0e6e223c39f872711621534094803103261f6406880d7004a1db401a8017002201b417387ae802f005c1e580e70e860d7201ac1370a920692018c01f08aa017403880a5026e1b841378a7f1662253c152853502f605f406d828e805b1f7c01687d30ad61cdc419888f0e7222c400c8027804e1e12016c56b0e7202043cd8185001a00ae2b1888a804f2bec0a68010804b035c06887670f2e0b9c15a801107961d0a008c0d1024a035c40e89e10c65003e101806b08e5003604c817f0faa01d400c800d001e206439c88b101a210f403580bd1196193c0c780250e6e20cc2a687df0f0a052c09c82e101c600ac3eb88410176193c31a814b0c72199431986b70cce153400888ed029e013c013834d03a100ae3ef87d703b62132007c18f004a003c3ef402590321ce445880bd087a01ac0688737111e1cfc38786e71196153405184b102b2080c05b80cd0c66192c327881d0cea1b4408b813105c20244295840b02ae056c13d85b3018d003601187df0032206439b888f00ea063c00683ed0a9a028c2588159016e070c1e0802b004a1efa015c07f0fad00960ac843d0962039406688190e7222c439b888f0e7e1c3c01281cb0562040c09a4025803a0086068811b01ee18ca00ec0cd0d6e1bc40fa81ce803702e454940118056193a006c099002200542a6801d143200343f787f300e61e245aa87711032052c1888105106a1ce439f8737007e22c4387883302ca013402586b91286102c31a864f091e023c1488582801b004400e8a1900420034011837b00361dcc04a844b062200e200dc011003a0034011837b0baa008450c802c801b008450c854d0fbe009409780310c5e006c22084b10246056439c873f02960f2c1e481cb11621c9c01f881d01a200343194021943200542a687fd0f1e00843bb8445027a052c08188350622041439c873f0e6e1d04462803f038622c4320870f10661bfc0b2804d006a1f7c011837b13ae04cc0d4803d015a282c402403d87e2194c0d68082806b040c2a6883302ca012c026888f106a111409a81cb01c208cc0a285070cc6041a015c0350c6900760088015003a00ac0398311006f003c3cf402b82fe158401180150ad61ce445887d913be1f5c014854903ce2ca200ec7df0a9a04bc00c87d302be1f5400dc17f0a9a110409e84b102b21ce439f873701ca22c4393870f111e0f2c1e480d1024a003401588fa8023026402d80150a9a007400180250baa008c01b87ef0fe601cc3c48b55027a01ac082814b106a0c4439c873f0e6e00fc09c87270c821c3c41986530022059435d86c701921ae40e8842900362774110824304a213fa01bc05b003a0094011800306f6006401b844b062205ac01cc1330f4212140d480b30ff500de00e805b004a0064011837b0baa000c016c441027a05ac099806b0e7e1cdc3a08491036e06bc393870f10661bfc32980110c661aec36380b105be11042a687850296040c41a808b01b207444ee8a88804b000c00a854d0fbe009454287ef0fe601cc3c48b5501ca04f40ac814b020a033439f8737039600fc387888f085204d427e806b056100960018025005a00c63c5814b16ce112c07f803f0e6e041444780c101ae11cc247838f02d500b6001854d088204f425881590e721cfc39b874101ca22c4393870f111e1bfc1e583c9024a034400686570057004406981310d8e0162012c003002a1ff43c7813d088a052c08188350e721cfc39b8741020a00fc0e681cb11621c3c44786ff026a258c40e802b0c65007600e800f02fe01d2010c7fd0f4a1114188401d82fe1f4c3ef856b0e7222c4092805b003203443ea856b0e6e223c06b87410dfe1cfc38787270a9a11042588123001a0f2c32b8011056a040436382e701b100663ec8015805e05fc03b802f0132007420f802d0042007400c8023002a00dc3ea8231004a00c43c240258f8e00943ba40378046) (ReplayFast.packedGroup 2 0xbc0bf8099001a000400182630b5205740118015000a001c39c8226800f0054458818307022ec2002c00d0002000c13185a9003e00143d7879b08920112002c0150f4a020439c81930ad1000604c817f0fbe001c0068001000a007c01440058002001c00a81930ad61ce43a088b10ce202f43ec821b00d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292310 : (runProg 6 (evenMask 217) (s2292310,get4 s2292310 0) p2292310).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h43 h44 h58 h64 h81 h82 h107 h114
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u83 := (R u82 (R u81 (R u65 Z821 65) 81) 82)
  have u85 := (R u82 (R u81 (R u65 Z824 65) 81) 82)
  have u89 := (R u82 (R u81 (R u65 Z826 65) 81) 82)
  have u113 := (R u82 (R u81 (R u65 Z828 65) 81) 82)
  have u18 := (R u82 Z845 82)
  have u84 := (R u114 (R u82 (R u81 Z875 81) 82) 114)
  have u86 := (R u114 (R u82 (R u81 Z878 81) 82) 114)
  have u90 := (R u114 (R u82 (R u81 Z880 81) 82) 114)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u20 := (R (R (R Z4038 u43 43) u84 84) u107 107)
  have u26 := (R (R (R Z4053 u43 43) u90 90) u107 107)
  have u96 := (R (R (R Z4092 u32 32) u43 43) u107 107)
  have good : Claims4 f s2292310 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4156,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u96 Z1624 96),Z2484,Z3263⟩,⟨(R Z602 u5 5),Z1892,(R (R Z2752 u85 85) u113 113),Z3472⟩,⟨(R u20 Z905 20),(R u57 Z2070 57),Z2887,Z3763⟩,⟨(R u26 Z1391 26),Z2335,Z3102,Z4065⟩⟩,⟨⟨(R u71 Z312 71),(R u1 Z1650 1),Z2610,(R u96 Z3306 96)⟩,⟨(R u6 Z651 6),(R u70 Z1941 70),(R u114 Z2790 114),Z3570⟩,⟨(R u6 Z1077 6),Z2161,(R u57 Z2922 57),Z3824⟩,⟨(R Z1477 u89 89),Z2360,(R u121 Z3137 121),Z4084⟩⟩,⟨⟨Z460,Z1752,(R u20 Z2654 20),Z3335⟩,⟨(R u7 Z695 7),Z1979,Z2821,Z3635⟩,⟨(R u20 Z1170 20),Z2269,(R u121 (R u114 Z2974 114) 121),Z3863⟩,⟨(R (R Z1532 u86 86) u90 90),Z2382,Z3192,Z4114⟩⟩,⟨⟨(R Z551 u44 44),Z1836,(R u114 Z2687 114),Z3390⟩,⟨(R u71 Z732 71),Z2022,Z2846,Z3712⟩,⟨Z1344,Z2313,(R u121 Z3038 121),Z3885⟩,⟨(R u96 Z1567 96),Z2424,(R Z3235 u64 64),Z4132⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z4160,(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,(R u96 Z1628 96),(R u57 Z2499 57),(R u96 Z3294 96)⟩,⟨Z622,(R u6 Z1912 6),Z2757,Z3512⟩,⟨(R u20 Z957 20),(R u57 Z2083 57),Z2892,Z3784⟩,⟨Z1411,Z2340,(R u57 Z3106 57),Z4069⟩⟩,⟨⟨(R u1 Z373 1),Z1693,Z2619,(R u96 Z3310 96)⟩,⟨(R u70 Z667 70),(R u70 Z1949 70),(R Z2803 u86 86),Z3577⟩,⟨(R u7 Z1120 7),Z2167,(R u57 Z2926 57),Z3830⟩,⟨Z1481,Z2365,(R u121 Z3144 121),Z4088⟩⟩,⟨⟨Z474,(R (R (R Z1796 u67 67) u97 97) u107 107),Z2664,Z3353⟩,⟨(R u7 Z703 7),(R u71 Z1994 71),Z2833,Z3652⟩,⟨(R (R (R Z1212 u72 72) u84 84) u86 86),Z2276,(R u121 (R u114 Z2980 114) 121),Z3873⟩,⟨Z1550,Z2390,Z3205,Z4119⟩⟩,⟨⟨Z564,Z1848,Z2703,Z3425⟩,⟨(R (R Z760 u8 8) u32 32),(R Z2033 u8 8),Z2853,Z3735⟩,⟨(R (R Z1370 u83 83) u89 89),Z2323,(R (R Z3074 u58 58) u64 64),Z4020⟩,⟨Z1573,(R Z2433 u107 107),Z3243,Z4137⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4164,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u96 Z1635 96),(R u114 (R u82 Z2580 82) 114),Z3298⟩,⟨(R u6 Z635 6),(R u6 Z1920 6),Z2768,Z3524⟩,⟨(R u20 (R Z975 u18 18) 20),Z2124,Z2906,Z3792⟩,⟨Z1431,Z2345,(R u57 Z3116 57),Z4074⟩⟩,⟨⟨(R u1 Z386 1),(R (R Z1716 u2 2) u50 50),(R (R Z2642 u83 83) u113 113),Z3319⟩,⟨(R u70 Z674 70),Z1958,Z2811,Z3593⟩,⟨(R u7 Z1127 7),Z2261,(R u121 Z2930 121),Z3839⟩,⟨Z1490,Z2369,Z3158,Z4104⟩⟩,⟨⟨(R (R Z500 u3 3) u43 43),Z1806,(R u114 Z2674 114),Z3376⟩,⟨(R u71 Z717 71),(R u71 Z2002 71),Z2837,Z3661⟩,⟨(R u57 Z1229 57),Z2283,(R u57 Z3003 57),Z3877⟩,⟨(R Z1558 u32 32),(R Z2404 u43 43),Z3209,(R (R Z4123 u43 43) u107 107)⟩⟩,⟨⟨Z574,Z1852,Z2722,Z3437⟩,⟨(R u96 Z771 96),Z2048,Z2857,Z3752⟩,⟨Z1375,Z2327,Z3083,Z4024⟩,⟨Z1579,Z2439,Z3254,Z4142⟩⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u96 Z1639 96),(R u114 (R Z2588 u113 113) 114),Z3302⟩,⟨(R u6 Z644 6),(R u6 Z1925 6),Z2782,Z3564⟩,⟨(R (R Z1027 u5 5) u17 17),(R (R Z2143 u44 44) u58 58),Z2910,Z3806⟩,⟨Z1453,Z2356,(R u57 Z3123 57),Z4079⟩⟩,⟨⟨(R u26 Z433 26),(R u114 Z1736 114),(R (R Z2646 u83 83) u113 113),Z3327⟩,⟨Z682,(R u7 Z1974 7),Z2815,Z3610⟩,⟨(R u71 Z1146 71),Z2265,(R u121 Z2937 121),Z3859⟩,⟨(R u96 Z1510 96),Z2376,(R (R Z3181 u58 58) u64 64),Z4109⟩⟩,⟨⟨(R (R (R Z526 u67 67) u73 73) u107 107),(R Z1825 u44 44),Z2679,Z3384⟩,⟨(R u71 Z726 71),Z2011,Z2841,Z3690⟩,⟨(R (R u26 Z1292 26) u58 58),Z2301,(R u121 Z3026 121),Z3881⟩,⟨(R u96 Z1563 96),Z2412,Z3231,(R (R Z4128 u43 43) u107 107)⟩⟩,⟨⟨Z590,(R Z1874 u5 5),(R Z2747 u113 113),Z3445⟩,⟨(R u96 Z781 96),(R Z2060 u72 72),(R Z2880 u64 64),Z3758⟩,⟨(R u20 Z1383 20),Z2331,Z3095,Z4029⟩,⟨(R u96 Z1619 96),(R (R Z2460 u44 44) u64 64),Z3259,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17),Z4157,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17)⟩,(R u96 Z1625 96),Z2485,Z3291⟩,⟨Z609,(R (R Z1900 u69 69) u97 97),Z2753,Z3508⟩,⟨(R u20 Z907 20),(R u57 Z2072 57),Z2888,Z3765⟩,⟨(R u20 Z1395 20),Z2336,Z3103,Z4066⟩⟩,⟨⟨(R u71 Z313 71),(R u1 Z1653 1),Z2615,Z3307⟩,⟨(R u6 Z653 6),(R u70 Z1944 70),(R u114 Z2791 114),Z3572⟩,⟨(R Z1079 u18 18),Z2164,(R u57 Z2923 57),Z3827⟩,⟨(R Z1478 u85 85),Z2361,(R u121 Z3138 121),Z4085⟩⟩,⟨⟨(R (R (R Z468 u66 66) u73 73) u90 90),(R (R Z1768 u3 3) u43 43),Z2655,Z3337⟩,⟨(R u7 Z697 7),(R u71 Z1988 71),Z2823,Z3641⟩,⟨(R u20 Z1176 20),(R Z2272 u107 107),(R u121 Z2975 121),Z3864⟩,⟨Z1534,Z2384,Z3199,Z4115⟩⟩,⟨⟨(R Z552 u44 44),Z1842,Z2690,Z3415⟩,⟨Z735,Z2023,Z2847,Z3713⟩,⟨Z1345,Z2315,(R u121 Z3040 121),Z3886⟩,⟨(R u96 Z1569 96),(R Z2429 u107 107),(R Z3236 u64 64),Z4134⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),Z4161,(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,(R u96 Z1629 96),(R u57 Z2502 57),Z3295⟩,⟨(R (R Z627 u69 69) u73 73),(R u6 Z1914 6),Z2761,Z3515⟩,⟨(R u20 Z969 20),(R u121 Z2096 121),Z2895,Z3786⟩,⟨(R u96 Z1420 96),Z2341,(R u57 Z3110 57),Z4071⟩⟩,⟨⟨(R u1 Z376 1),Z1695,Z2620,Z3311⟩,⟨(R u70 Z668 70),(R u70 Z1950 70),Z2806,Z3579⟩,⟨(R u7 Z1122 7),Z2168,(R u57 Z2927 57),Z3833⟩,⟨(R u26 Z1486 26),Z2366,(R u121 Z3148 121),Z4089⟩⟩,⟨⟨Z477,(R (R (R Z1798 u67 67) u97 97) u107 107),(R u20 Z2665 20),Z3372⟩,⟨(R u7 Z704 7),(R u71 Z1997 71),Z2834,Z3654⟩,⟨(R u57 (R u26 Z1220 26) 57),Z2278,Z2999,Z3874⟩,⟨Z1552,Z2392,Z3206,Z4120⟩⟩,⟨⟨Z566,Z1849,Z2707,Z3427⟩,⟨(R (R Z763 u8 8) u32 32),Z2038,Z2854,Z3737⟩,⟨(R Z1371 u89 89),Z2324,(R (R (R Z3075 u44 44) u58 58) u64 64),Z4021⟩,⟨Z1575,(R Z2434 u107 107),Z3245,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4165,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u96 Z1636 96),(R u114 (R u82 Z2582 82) 114),(R u96 Z3299 96)⟩,⟨(R u6 Z638 6),(R u6 Z1921 6),(R Z2776 u50 50),Z3534⟩,⟨(R u20 Z976 20),(R (R Z2138 u44 44) u58 58),Z2907,Z3801⟩,⟨Z1433,Z2346,(R u57 Z3117 57),Z4075⟩⟩,⟨⟨Z421,(R (R Z1718 u2 2) u50 50),(R (R Z2643 u83 83) u113 113),Z3320⟩,⟨(R u70 Z676 70),(R u7 Z1967 7),Z2812,Z3596⟩,⟨(R u7 Z1129 7),Z2262,(R u121 Z2931 121),Z3840⟩,⟨Z1491,Z2371,Z3178,Z4105⟩⟩,⟨⟨Z506,Z1811,(R u114 Z2675 114),Z3378⟩,⟨(R u71 Z720 71),(R u71 Z2003 71),Z2838,Z3663⟩,⟨(R u26 Z1275 26),Z2291,(R u57 Z3010 57),Z3878⟩,⟨(R Z1559 u32 32),(R Z2408 u43 43),Z3210,(R (R Z4124 u43 43) u107 107)⟩⟩,⟨⟨Z578,Z1860,Z2726,Z3439⟩,⟨Z772,Z2051,Z2858,Z3754⟩,⟨(R u26 (R u20 Z1377 20) 26),Z2328,Z3084,Z4026⟩,⟨Z1586,(R (R Z2456 u44 44) u64 64),Z3255,Z4143⟩⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u1 Z1644 1),Z2594,(R u96 Z3303 96)⟩,⟨(R u6 Z647 6),(R u70 Z1935 70),(R u114 Z2784 114),Z3566⟩,⟨(R u6 Z1065 6),Z2147,Z2911,Z3816⟩,⟨Z1454,Z2357,(R u57 Z3124 57),(R (R Z4080 u43 43) u107 107)⟩⟩,⟨⟨(R u26 Z437 26),(R (R Z1741 u66 66) u97 97),Z2647,Z3328⟩,⟨Z686,(R u7 Z1976 7),Z2817,Z3611⟩,⟨(R u71 Z1156 71),Z2266,(R u121 Z2940 121),Z3860⟩,⟨(R u96 Z1511 96),Z2377,(R Z3183 u58 58),Z4111⟩⟩,⟨⟨Z527,Z1827,Z2681,Z3385⟩,⟨(R u71 Z727 71),Z2016,Z2843,Z3707⟩,⟨(R (R u26 (R Z1293 u18 18) 26) u58 58),Z2302,(R u121 Z3027 121),Z3882⟩,⟨(R u96 Z1564 96),Z2416,(R Z3232 u64 64),(R (R Z4129 u43 43) u107 107)⟩⟩,⟨⟨Z596,(R Z1875 u5 5),(R (R Z2748 u85 85) u113 113),Z3446⟩,⟨(R u96 Z784 96),(R Z2061 u72 72),(R Z2881 u64 64),Z3759⟩,⟨(R u20 Z1384 20),Z2332,Z3099,Z4030⟩,⟨(R u96 Z1620 96),(R (R Z2461 u44 44) u64 64),Z3260,Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u20 Z161 20),Z4158,(R u20 Z161 20),(R u20 Z161 20)⟩,(R u96 Z1626 96),Z2486,Z3292⟩,⟨Z610,(R (R Z1901 u69 69) u97 97),Z2755,Z3509⟩,⟨Z916,(R u57 Z2074 57),Z2889,Z3767⟩,⟨(R u96 Z1407 96),Z2337,Z3104,(R (R Z4067 u43 43) u107 107)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u1 Z1655 1),Z2616,(R u96 Z3308 96)⟩,⟨(R u70 Z661 70),(R u70 Z1946 70),Z2793,Z3574⟩,⟨(R u7 Z1116 7),Z2165,(R u57 Z2924 57),Z3828⟩,⟨(R (R Z1479 u85 85) u89 89),Z2362,(R u121 Z3142 121),Z4086⟩⟩,⟨⟨(R (R (R Z471 u66 66) u73 73) u90 90),Z1778,(R u20 Z2656 20),Z3339⟩,⟨(R u7 Z700 7),(R u71 Z1991 71),Z2824,Z3645⟩,⟨(R (R Z1187 u8 8) u32 32),(R Z2273 u107 107),(R u121 (R u114 Z2977 114) 121),Z3866⟩,⟨Z1547,Z2385,Z3200,Z4117⟩⟩,⟨⟨(R Z553 u44 44),Z1846,(R Z2698 u84 84),Z3417⟩,⟨Z739,Z2025,Z2849,Z3715⟩,⟨Z1346,Z2317,Z3052,Z4017⟩,⟨(R u96 Z1570 96),(R Z2430 u107 107),Z3237,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4162,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u96 Z1630 96),(R u57 Z2505 57),Z3296⟩,⟨(R (R Z628 u69 69) u73 73),(R u6 Z1915 6),Z2762,Z3517⟩,⟨(R u20 (R Z972 u18 18) 20),(R (R (R Z2112 u73 73) u97 97) u107 107),Z2901,Z3787⟩,⟨(R (R Z1425 u84 84) u90 90),Z2342,(R u57 Z3111 57),Z4072⟩⟩,⟨⟨(R u1 Z379 1),Z1698,Z2637,Z3317⟩,⟨(R u70 Z670 70),(R u70 Z1951 70),Z2807,Z3589⟩,⟨(R u7 Z1124 7),Z2169,(R u57 Z2928 57),Z3835⟩,⟨(R u26 Z1487 26),Z2367,(R u121 Z3149 121),Z4102⟩⟩,⟨⟨Z480,Z1799,(R u20 Z2666 20),Z3373⟩,⟨(R u7 Z706 7),(R u71 Z1999 71),Z2835,Z3656⟩,⟨(R u57 (R u26 Z1223 26) 57),Z2280,(R u57 Z3000 57),Z3875⟩,⟨Z1553,Z2396,Z3207,Z4121⟩⟩,⟨⟨Z567,Z1850,Z2713,Z3432⟩,⟨(R u96 Z768 96),Z2042,Z2855,Z3746⟩,⟨(R (R Z1372 u83 83) u89 89),Z2325,(R (R Z3076 u44 44) u58 58),(R (R Z4022 u43 43) u107 107)⟩,⟨Z1576,Z2435,Z3246,Z4139⟩⟩⟩,⟨⟨⟨⟨(R (R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72) u86 86),Z4166,(R (R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72) u86 86),(R (R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72) u86 86)⟩,(R u96 Z1637 96),(R u114 (R u82 Z2583 82) 114),(R u96 Z3300 96)⟩,⟨(R u6 Z641 6),(R u6 Z1923 6),(R u114 Z2780 114),Z3545⟩,⟨Z1013,(R (R Z2140 u44 44) u58 58),Z2908,Z3803⟩,⟨Z1450,Z2348,(R u57 Z3118 57),Z4076⟩⟩,⟨⟨(R u26 Z424 26),(R u114 Z1731 114),(R (R Z2644 u83 83) u113 113),Z3321⟩,⟨(R u70 Z677 70),(R u7 Z1968 7),Z2813,Z3606⟩,⟨(R u7 Z1130 7),Z2263,(R u121 Z2933 121),Z3854⟩,⟨(R u26 Z1499 26),Z2372,(R (R Z3179 u58 58) u64 64),Z4107⟩⟩,⟨⟨(R (R (R Z522 u67 67) u73 73) u107 107),(R Z1820 u44 44),(R u114 Z2676 114),Z3380⟩,⟨(R u71 Z721 71),(R u71 Z2004 71),Z2839,Z3684⟩,⟨(R u26 (R Z1290 u18 18) 26),Z2297,(R u57 Z3012 57),Z3879⟩,⟨(R u96 Z1561 96),Z2410,Z3211,(R (R Z4126 u43 43) u107 107)⟩⟩,⟨⟨Z579,Z1866,Z2728,Z3441⟩,⟨(R u96 Z775 96),Z2054,Z2859,Z3756⟩,⟨(R u26 Z1378 26),Z2329,Z3086,Z4027⟩,⟨(R u96 Z1617 96),(R (R Z2458 u44 44) u64 64),Z3256,Z4144⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u1 Z1647 1),Z2595,Z3304⟩,⟨(R u6 Z648 6),(R u70 Z1938 70),(R u114 Z2785 114),Z3568⟩,⟨(R u6 Z1067 6),Z2150,(R u57 Z2919 57),Z3817⟩,⟨(R (R Z1475 u85 85) u89 89),Z2358,(R u121 Z3132 121),Z4081⟩⟩,⟨⟨(R u26 Z440 26),Z1746,Z2652,Z3331⟩,⟨(R u7 Z691 7),(R u7 Z1977 7),Z2819,Z3613⟩,⟨(R (R Z1158 u83 83) u85 85),Z2267,(R u121 (R (R Z2945 u89 89) u113 113) 121),Z3861⟩,⟨Z1517,Z2378,(R (R Z3184 u58 58) u64 64),Z4112⟩⟩,⟨⟨Z532,Z1830,(R u114 Z2684 114),Z3386⟩,⟨(R u71 Z729 71),Z2017,Z2844,Z3708⟩,⟨(R (R u26 (R Z1294 u18 18) 26) u58 58),Z2306,(R u121 Z3029 121),Z3883⟩,⟨(R u96 Z1565 96),Z2418,(R Z3233 u64 64),(R (R Z4130 u43 43) u107 107)⟩⟩,⟨⟨Z599,Z1880,(R (R Z2749 u85 85) u113 113),Z3469⟩,⟨(R Z787 u72 72),(R Z2063 u72 72),(R Z2883 u64 64),Z3760⟩,⟨(R u26 (R u20 Z1389 20) 26),Z2333,Z3100,Z4031⟩,⟨(R u96 Z1621 96),Z2482,Z3261,Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4159,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u96 Z1627 96),Z2487,Z3293⟩,⟨Z616,Z1905,Z2756,Z3510⟩,⟨(R u20 Z956 20),(R u57 Z2081 57),Z2890,Z3774⟩,⟨(R u96 Z1408 96),Z2339,Z3105,Z4068⟩⟩,⟨⟨(R u1 Z370 1),(R u1 Z1659 1),Z2618,(R u96 Z3309 96)⟩,⟨(R u70 Z664 70),(R u70 Z1947 70),(R u114 Z2796 114),Z3575⟩,⟨(R u7 Z1118 7),Z2166,(R u57 Z2925 57),Z3829⟩,⟨(R (R Z1480 u85 85) u89 89),Z2363,(R u121 Z3143 121),Z4087⟩⟩,⟨⟨(R (R (R Z472 u66 66) u73 73) u90 90),(R (R (R Z1794 u67 67) u97 97) u107 107),(R u20 Z2657 20),Z3341⟩,⟨(R u7 Z701 7),(R u71 Z1993 71),Z2829,Z3651⟩,⟨(R u96 Z1198 96),(R Z2274 u107 107),(R u121 Z2978 121),Z3868⟩,⟨Z1549,Z2386,Z3204,Z4118⟩⟩,⟨⟨Z556,Z1847,Z2700,Z3424⟩,⟨Z746,Z2028,Z2850,Z3733⟩,⟨Z1348,Z2320,(R (R (R Z3073 u44 44) u58 58) u64 64),Z4018⟩,⟨Z1572,(R Z2431 u107 107),Z3242,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4163,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u96 Z1634 96),(R (R Z2511 u17 17) u50 50),(R u96 Z3297 96)⟩,⟨Z633,(R u6 Z1918 6),Z2767,Z3519⟩,⟨(R u20 (R Z973 u18 18) 20),Z2117,Z2904,Z3789⟩,⟨Z1428,Z2343,(R u57 Z3112 57),Z4073⟩⟩,⟨⟨(R u1 Z383 1),Z1704,(R Z2641 u113 113),Z3318⟩,⟨(R u70 Z673 70),Z1952,Z2808,Z3591⟩,⟨(R u7 Z1126 7),Z2260,(R (R u57 Z2929 57) u58 58),Z3837⟩,⟨(R u26 Z1488 26),Z2368,(R u121 Z3150 121),(R (R Z4103 u43 43) u107 107)⟩⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z1800,(R u20 Z2667 20),Z3375⟩,⟨(R u71 Z714 71),(R u71 Z2000 71),Z2836,Z3658⟩,⟨(R u57 (R u26 Z1226 26) 57),Z2281,(R u57 Z3001 57),Z3876⟩,⟨(R Z1555 u32 32),Z2398,Z3208,Z4122⟩⟩,⟨⟨Z569,Z1851,Z2721,Z3433⟩,⟨Z769,Z2045,Z2856,Z3750⟩,⟨(R (R Z1374 u83 83) u89 89),Z2326,(R (R (R Z3078 u44 44) u58 58) u64 64),Z4023⟩,⟨Z1578,Z2437,Z3252,Z4141⟩⟩⟩,⟨⟨⟨⟨(R u7 Z295 7),Z4167,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u96 Z1638 96),(R u114 (R u82 Z2586 82) 114),Z3301⟩,⟨(R u6 Z642 6),(R u6 Z1924 6),Z2781,Z3563⟩,⟨(R (R Z1025 u5 5) u17 17),(R (R Z2141 u44 44) u58 58),Z2909,Z3805⟩,⟨Z1451,Z2351,(R u57 Z3122 57),Z4078⟩⟩,⟨⟨(R u26 Z431 26),(R u114 Z1733 114),(R Z2645 u83 83),Z3323⟩,⟨(R u70 Z679 70),(R u7 Z1971 7),Z2814,Z3608⟩,⟨(R u71 Z1144 71),Z2264,(R u121 Z2935 121),Z3858⟩,⟨(R u26 Z1500 26),Z2374,(R (R Z3180 u58 58) u64 64),Z4108⟩⟩,⟨⟨(R (R (R Z524 u67 67) u73 73) u107 107),(R Z1824 u44 44),Z2678,Z3382⟩,⟨(R u71 Z723 71),Z2005,Z2840,Z3689⟩,⟨(R (R u26 (R Z1291 u18 18) 26) u58 58),Z2299,(R u57 Z3014 57),Z3880⟩,⟨(R u96 Z1562 96),Z2411,Z3228,(R (R Z4127 u43 43) u107 107)⟩⟩,⟨⟨Z580,Z1869,Z2729,Z3443⟩,⟨(R u96 Z777 96),(R Z2059 u72 72),Z2862,Z3757⟩,⟨(R u26 Z1379 26),Z2330,Z3088,Z4028⟩,⟨(R u96 Z1618 96),(R Z2459 u64 64),Z3258,Z4145⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u1 Z1649 1),Z2607,(R u96 Z3305 96)⟩,⟨(R u6 Z650 6),(R u70 Z1940 70),Z2787,Z3569⟩,⟨(R u6 Z1073 6),Z2154,(R u57 Z2921 57),Z3823⟩,⟨(R (R Z1476 u85 85) u89 89),Z2359,(R u121 Z3136 121),Z4082⟩⟩,⟨⟨(R Z443 u2 2),Z1749,Z2653,Z3333⟩,⟨(R u7 Z694 7),(R u7 Z1978 7),Z2820,Z3620⟩,⟨Z1163,Z2268,(R u121 Z2973 121),Z3862⟩,⟨(R u96 Z1523 96),Z2379,Z3186,(R (R Z4113 u43 43) u107 107)⟩⟩,⟨⟨(R Z550 u44 44),Z1833,(R u114 Z2685 114),Z3388⟩,⟨(R u71 Z730 71),Z2019,Z2845,Z3710⟩,⟨Z1322,Z2307,(R u121 Z3036 121),Z3884⟩,⟨(R u96 Z1566 96),Z2422,(R Z3234 u64 64),(R (R Z4131 u43 43) u107 107)⟩⟩,⟨⟨(R Z601 u5 5),Z1886,(R (R Z2751 u85 85) u113 113),Z3470⟩,⟨(R u20 Z903 20),Z2064,(R Z2884 u64 64),Z3762⟩,⟨(R u26 (R u20 Z1390 20) 26),Z2334,Z3101,Z4063⟩,⟨(R u96 Z1622 96),Z2483,Z3262,Z4155⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292310 ok2292310)
