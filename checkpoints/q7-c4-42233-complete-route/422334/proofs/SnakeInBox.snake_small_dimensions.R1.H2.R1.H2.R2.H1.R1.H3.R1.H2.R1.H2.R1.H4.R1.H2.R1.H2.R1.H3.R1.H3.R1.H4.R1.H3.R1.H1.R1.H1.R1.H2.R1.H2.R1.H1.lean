import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1831831 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3244301) (lf 286739) (lf 286739)) (node (lf 128104447402121) (lf 131954818023496) (lf 128104447402121) (lf 128104447402121)) (lf 13624729795) (lf 123709890961617)) (node (node (lf 87421443301523) (lf 3424567) (lf 87421443301523) (lf 87421443301523)) (lf 62126769446959) (lf 8560262142083443769480) (lf 13282160193960349040712)) (node (node (lf 10805813397) (lf 3539301) (lf 10805813397) (lf 10805813397)) (lf 35737953558569) (lf 62127843418185) (lf 9298226494919463764140)) (node (node (lf 29139809902627) (lf 105564391079976) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971885) (lf 12765570287405265141786) (lf 17248887001))) (node (node (node (lf 147339658756124) (lf 3162391) (lf 147339658756124) (lf 147339658756124)) (node (lf 10994736874783114616866) (lf 138552827412566) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 47833655337027) (lf 7181459523)) (node (node (lf 18143619768341) (lf 3506497) (lf 18143619768341) (lf 18143619768341)) (lf 1080969475564863656) (lf 129206509461699) (lf 16175145129)) (node (node (lf 6375858207) (lf 3408241) (lf 6375858207) (lf 6375858207)) (lf 106115288703145) (lf 6107619411) (lf 7449927759)) (node (node (lf 125906229502117) (lf 117659824472116) (lf 125906229502117) (lf 125906229502117)) (lf 4228341815) (lf 139103322218701) (lf 138554170359994))) (node (node (node (lf 5570207763) (lf 3178785) (lf 5570207763) (lf 5570207763)) (node (lf 11611234469) (lf 128658296356966) (lf 11611234469) (lf 11611234469)) (lf 127008023060679) (lf 129757943210148)) (node (node (lf 7969822190145161560200) (lf 3162443) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 93091568025198314593337364) (lf 14027432133) (lf 68727060930667)) (node (node (lf 53330676293663) (lf 3375485) (lf 53330676293663) (lf 53330676293663)) (lf 11584834534455804051482) (lf 119311441649815) (lf 62129856946225)) (node (node (lf 10847144912193109418018) (lf 126456051843126) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 35738356260913) (lf 6376087631) (lf 25636487230))) (node (node (node (lf 85772108734610) (lf 3260715) (lf 85772108734610) (lf 85772108734610)) (lf 7449468967) (lf 99135754527527676485861384) (lf 130857454854342)) (node (node (lf 120407194820755) (lf 3490139) (lf 120407194820755) (lf 120407194820755)) (lf 11437260579666835947542) (lf 100949364644900102929465414) (lf 132507057873125)) (node (node (lf 1008911880453079196) (lf 100065759117336) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 68723839311917) (lf 14564384921) (lf 9445818464107210014896)) (node (node (lf 31339370061863) (lf 1572928) (lf 31339370061863) (lf 31339370061863)) (lf 141300197728441) (lf 53332690051161) (lf 3162371)))) (node (node (node (node (lf 1597587) (lf 3162383) (lf 1597587) (lf 1597587)) (node (lf 6789194545579406164104) (lf 1835104) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55530505183301) (lf 9445746397716005191888)) (node (node (lf 118208171548823) (lf 3359035) (lf 118208171548823) (lf 118208171548823)) (lf 62126769446953) (lf 58829040083011) (lf 128108608659625)) (node (node (lf 14832345237) (lf 3457383) (lf 14832345237) (lf 14832345237)) (lf 35737953542169) (lf 12396716465226540220488) (lf 7584211051)) (node (node (lf 55528357437477) (lf 119858042454056) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808194401697948) (lf 999920078253801626) (lf 17181769944))) (node (node (node (lf 13691617436) (lf 3293463) (lf 13691617436) (lf 13691617436)) (node (lf 1053944579064430763) (lf 128657491050586) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 56630687899719) (lf 59930162274341)) (node (node (lf 84628054252200188107210772) (lf 3195205) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 3557187603) (lf 1679437) (lf 59930565173323)) (node (node (lf 12819112095) (lf 3359091) (lf 12819112095) (lf 12819112095)) (lf 12416622761) (lf 6107586579) (lf 132507192058063)) (node (node (lf 1026919682631073957) (lf 126455917625396) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 4228309023) (lf 1135030266232520860) (lf 1711436585663037532))) (node (node (node (lf 10134659219) (lf 3457315) (lf 10134659219) (lf 10134659219)) (node (lf 12684992677) (lf 138554169589866) (lf 12684992677) (lf 12684992677)) (lf 127008023109831) (lf 1062977070777794724)) (node (node (lf 50031738724379) (lf 3178833) (lf 50031738724379) (lf 50031738724379)) (lf 103916265447589) (lf 15906611405) (lf 59930565189709)) (node (node (lf 53330676293657) (lf 3473789) (lf 53330676293657) (lf 53330676293657)) (lf 35738222026805) (lf 118761685827734) (lf 62129454063665)) (node (node (lf 127005338443943) (lf 105565599039546) (lf 127005338443943) (lf 127005338443943)) (lf 11806208975238779568176) (lf 105784551419033653416149022) (lf 210014103650366))) (node (node (node (lf 17044108140563) (lf 3178801) (lf 17044108140563) (lf 17044108140563)) (lf 12819243183) (lf 119311039013063) (lf 130857387475110)) (node (node (lf 2214830107) (lf 3342687) (lf 2214830107) (lf 2214830107)) (lf 105015777091735) (lf 16040730831) (lf 130307900350669)) (node (node (lf 2617548835) (lf 1245208) (lf 2617548835) (lf 2617548835)) (lf 95507501207548606221221916) (lf 1008925627905540248) (lf 9445818463007429755056)) (node (node (lf 89464347826477860678582308) (lf 125357211287616) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 7121298999747529801888) (lf 12986944728738600517712) (lf 3227907)))) (node (node (node (node (lf 145140366901257) (lf 3293455) (lf 145140366901257) (lf 145140366901257)) (node (lf 8560118009301034123400) (lf 1966192) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125907840311491) (lf 9445746396616225063072)) (node (node (lf 118209782145171) (lf 3522875) (lf 118209782145171) (lf 118209782145171)) (lf 106114751783081) (lf 58829979607107) (lf 15638257833)) (node (node (lf 2214846491) (lf 3359083) (lf 2214846491) (lf 2214846491)) (lf 101717107974313) (lf 123709085556937) (lf 62129856897071)) (node (node (lf 10773348923201055662114) (lf 128654135607336) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 35738356244535) (lf 53332555816989) (lf 140753059381432))) (node (node (node (lf 148439304618014) (lf 3473689) (lf 148439304618014) (lf 148439304618014)) (node (lf 3020251173) (lf 126458870415456) (lf 3020251173) (lf 3020251173)) (lf 12027664488512367419458) (lf 107598678058756990325784612)) (node (node (lf 119307280507029) (lf 3162439) (lf 119307280507029) (lf 119307280507029)) (lf 3959840803) (lf 6241787981) (lf 13355938164705535475786)) (node (node (lf 14966579355) (lf 3506547) (lf 14966579355) (lf 14966579355)) (lf 12416524441) (lf 52232641372183) (lf 1080995317913796814)) (node (node (lf 30239724216359) (lf 102266795671606) (lf 30239724216359) (lf 30239724216359)) (lf 106115691372703) (lf 53332690034775) (lf 14020088509751603462204))) (node (node (node (lf 1220629) (lf 3309863) (lf 1220629) (lf 1220629)) (lf 3288719403) (lf 1646665) (lf 61029808365607)) (node (node (lf 10404224882845128286226) (lf 3408215) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103366442524836) (lf 5436465223) (lf 68727060930661)) (node (node (lf 88521357631641) (lf 3383707) (lf 88521357631641) (lf 88521357631641)) (lf 33539064504365) (lf 53332287348809) (lf 13577312605488242360368)) (node (node (lf 127005875298467) (lf 119859250413626) (lf 127005875298467) (lf 127005875298467)) (lf 11806208974138999439392) (lf 123710025162959) (lf 141304224686305))) (node (node (node (lf 47830836387863) (lf 3375413) (lf 47830836387863) (lf 47830836387863)) (lf 16040452267) (lf 128107132035269) (lf 57731273498665)) (node (node (lf 2214830101) (lf 3473761) (lf 2214830101) (lf 2214830101)) (lf 104465954168982) (lf 16040714439) (lf 132507057823917)) (node (node (lf 3422871587) (lf 125354526933016) (lf 3422871587) (lf 3422871587)) (lf 139101174472891) (lf 52233044189211) (lf 811091)) (node (node (lf 89464347826477860678565896) (lf 138551351017536) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9445602263833815416992) (lf 12986944727638820388896) (lf 3449251)))) (node (node (node (node (lf 13423149193) (lf 3178773) (lf 13423149193) (lf 13423149193)) (node (lf 58827831877675) (lf 125358687682646) (lf 58827831877675) (lf 58827831877675)) (lf 125358017388738) (lf 6778806307)) (node (node (lf 963870386017198226) (lf 3375425) (lf 963870386017198226) (lf 963870386017198226)) (lf 132504104607913) (lf 120410416455883) (lf 15638241481)) (node (node (lf 4228112411) (lf 3309933) (lf 4228112411) (lf 4228112411)) (lf 106115288719513) (lf 1080978823360118984) (lf 61030076833871)) (node (node (lf 125905692565667) (lf 102266661453876) (lf 125905692565667) (lf 125905692565667)) (lf 35738356211759) (lf 68725987057693) (lf 2072763))) (node (node (node (lf 13825851550) (lf 3195163) (lf 13825851550) (lf 13825851550)) (node (lf 7315267629) (lf 126459138850916) (lf 7315267629) (lf 7315267629)) (lf 118210990497987) (lf 130307766132901)) (node (node (lf 6789122479188201341064) (lf 3408201) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33538661720085) (lf 7315628109) (lf 15906726091)) (node (node (lf 8191210140627843104918) (lf 3252619) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064487979) (lf 12617996333166656798742) (lf 1076488969238724782)) (node (node (lf 56628540137507) (lf 117659958689846) (lf 56628540137507) (lf 56628540137507)) (lf 864796144299327646) (lf 6510338135) (lf 141304224653501))) (node (node (node (lf 1243008891927830546) (lf 3457321) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 3154468903) (lf 44535120437257) (lf 13208364209916567142438)) (node (node (lf 120407194837147) (lf 3539287) (lf 120407194837147) (lf 120407194837147)) (lf 846777897163456660) (lf 7449731147) (lf 68726792429645)) (node (node (lf 123708011454621) (lf 3506559) (lf 123708011454621) (lf 123708011454621)) (lf 68723570860061) (lf 1549291054346862616) (lf 132507192074449)) (node (node (lf 1035927981128999074) (lf 128655343566906) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 106115691389089) (lf 1008928926708908190) (lf 17248952513))) (node (node (node (lf 47832447049751) (lf 3506485) (lf 47832447049751) (lf 47832447049751)) (lf 8781505959783715651750) (lf 128107132035209) (lf 62129454227529)) (node (node (lf 6241624093) (lf 3375461) (lf 6241624093) (lf 6241624093)) (lf 1515577) (lf 53331750412361) (lf 139104127590573)) (node (node (lf 11476967587) (lf 138548666662936) (lf 11476967587) (lf 11476967587)) (lf 106115557138589) (lf 50033349713947) (lf 8389566565)) (node (node (lf 101716705222823) (lf 123158724870216) (lf 101716705222823) (lf 101716705222823)) (lf 5570617411) (lf 123710025179297) (lf 3383707))))) (node (node (node (node (node (lf 548883) (lf 3260685) (lf 548883) (lf 548883)) (node (lf 101716705222821) (lf 138551887888456) (lf 101716705222821) (lf 101716705222821)) (lf 111063963566275) (lf 141302345474265)) (node (node (lf 100615582834835) (lf 3473719) (lf 100615582834835) (lf 100615582834835)) (lf 35737416605737) (lf 8560262142083443753096) (lf 132506789404901)) (node (node (lf 12684894365) (lf 3359079) (lf 12684894365) (lf 12684894365)) (lf 35737953558553) (lf 62128917192781) (lf 9298240007367613317292)) (node (node (lf 29140078338083) (lf 109962437656616) (lf 29140078338083) (lf 29140078338083)) (lf 139100905971869) (lf 14967087323) (lf 17248886969))) (node (node (node (lf 1417373) (lf 3211543) (lf 1417373) (lf 1417373)) (node (lf 129204361715875) (lf 123159932829786) (lf 129204361715875) (lf 129204361715875)) (lf 56629748359235) (lf 7181459491)) (node (node (lf 13745439023113) (lf 3522881) (lf 13745439023113) (lf 13745439023113)) (lf 3691421747) (lf 981897982156300482) (lf 15638012073)) (node (node (lf 86441664369572614550798358) (lf 3441009) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115288703129) (lf 5839151171) (lf 7449927727)) (node (node (lf 810742502202319010) (lf 119858847760436) (lf 810742502202319010) (lf 810742502202319010)) (lf 4228341807) (lf 139103322218653) (lf 2072701))) (node (node (node (lf 1812127763) (lf 3211553) (lf 1812127763) (lf 1812127763)) (node (lf 11879686309) (lf 131956831289446) (lf 11879686309) (lf 11879686309)) (lf 118211393151171) (lf 1062977070777794724)) (node (node (lf 1269787) (lf 3195211) (lf 1269787) (lf 1269787)) (lf 93091568007182266614972436) (lf 15906513101) (lf 62129722712141)) (node (node (lf 35736342732825) (lf 3391869) (lf 35736342732825) (lf 35736342732825)) (lf 11584825526706189451290) (lf 122609976533143) (lf 62129856913489)) (node (node (lf 100616656707747) (lf 128655075131446) (lf 100616656707747) (lf 100616656707747)) (lf 35738356228129) (lf 6376087583) (lf 25636356158))) (node (node (node (lf 98966516703378) (lf 3309867) (lf 98966516703378) (lf 98966516703378)) (lf 7449600047) (lf 114912455614661) (lf 130857454854310)) (node (node (lf 837756402579759250) (lf 3277149) (lf 837756402579759250) (lf 837756402579759250)) (lf 11437233557518980268054) (lf 14027448523) (lf 132507057873101)) (node (node (lf 1008911880453079192) (lf 102264782405656) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 68723839311901) (lf 15101272265) (lf 8892402629997261095088)) (node (node (lf 31339370061861) (lf 117660629778496) (lf 31339370061861) (lf 31339370061861)) (lf 141300197728433) (lf 53332690051153) (lf 3187075)))) (node (node (node (node (lf 1597603) (lf 3211535) (lf 1597603) (lf 1597603)) (node (lf 8560118009301034123428) (lf 1867876) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1459208065542299714) (lf 8302034753247350751392)) (node (node (lf 118209782161559) (lf 3391803) (lf 118209782161559) (lf 118209782161559)) (lf 11215908654132681343016) (lf 58829979623499) (lf 16175145191)) (node (node (lf 14832607389) (lf 3506535) (lf 14832607389) (lf 14832607389)) (lf 31339638497305) (lf 12396716473473078771788) (lf 62129856929839)) (node (node (lf 55528894308389) (lf 123156577386536) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808194401632412) (lf 1810525) (lf 17181769912))) (node (node (node (lf 385055) (lf 3375385) (lf 385055) (lf 385055)) (node (lf 1053944578930204834) (lf 131956025983066) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 47834057990211) (lf 107598678076773038304280644)) (node (node (lf 84628054252196339615170568) (lf 3227973) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 3959873587) (lf 5436448843) (lf 59930565173291)) (node (node (lf 14966595743) (lf 3391859) (lf 14966595743) (lf 14966595743)) (lf 12416622745) (lf 1761367) (lf 132507192058031)) (node (node (lf 1368103) (lf 128654940913716) (lf 1368103) (lf 1368103)) (lf 96111964126363120197550110) (lf 1135028616763637916) (lf 1711436585663037500))) (node (node (node (lf 10403094675) (lf 3309861) (lf 10403094675) (lf 10403094675)) (node (lf 15906218149) (lf 138554572243056) (lf 15906218149) (lf 15906218149)) (lf 963883583378350274) (lf 1892455)) (node (node (lf 50029859659795) (lf 3211601) (lf 50029859659795) (lf 50029859659795)) (lf 103916265447573) (lf 8707854109071898132676) (lf 59930565189677)) (node (node (lf 10625612834976808796184) (lf 3506557) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 35738222026797) (lf 999917878962077846) (lf 13577312605488510992464)) (node (node (lf 127005875314855) (lf 109963645616186) (lf 127005875314855) (lf 127005875314855)) (lf 11806208975238779568160) (lf 123710025195735) (lf 17249050865))) (node (node (node (lf 30238247673875) (lf 3211569) (lf 30238247673875) (lf 30238247673875)) (lf 16040468655) (lf 119310502125705) (lf 1908841)) (node (node (lf 1946378261) (lf 3375457) (lf 1946378261) (lf 1946378261)) (lf 101717107859607) (lf 13893198023) (lf 130307900350637)) (node (node (lf 2885984291) (lf 117657945423896) (lf 2885984291) (lf 2885984291)) (lf 106115557187765) (lf 1794139) (lf 958563)) (node (node (lf 89464347790445215167578120) (lf 126456722931776) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 9445602264933595545776) (lf 12986944728738600517664) (lf 3326211)))) (node (node (node (node (lf 110512261243017) (lf 3326223) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034107016) (lf 2064508) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125907840344261) (lf 6913040483)) (node (node (lf 118209782210711) (lf 3277117) (lf 118209782210711) (lf 118209782210711)) (lf 132504104607919) (lf 12175256455500821782594) (lf 128108608430249)) (node (node (lf 4228128799) (lf 3391851) (lf 4228128799) (lf 4228128799)) (lf 101717107974297) (lf 132506252353741) (lf 7584211023)) (node (node (lf 10773348927599370608674) (lf 131952670539816) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 35738356244527) (lf 68725718605901) (lf 140753059381432))) (node (node (node (lf 1433759) (lf 3490073) (lf 1433759) (lf 1433759)) (node (lf 7315234859) (lf 128657893703776) (lf 7315234859) (lf 7315234859)) (lf 12027736546106405347394) (lf 107598678076771388835266596)) (node (node (lf 101715631349911) (lf 3211591) (lf 101715631349911) (lf 101715631349911)) (lf 3959840787) (lf 7315529805) (lf 13355938164705535475754)) (node (node (lf 12819095703) (lf 3539315) (lf 12819095703) (lf 12819095703)) (lf 7084382990303170461848) (lf 12617996333166656897094) (lf 1080995317913796782)) (node (node (lf 56628003282983) (lf 105565330604086) (lf 56628003282983) (lf 56628003282983)) (lf 105015911309487) (lf 6510338139) (lf 17249050861))) (node (node (node (lf 29138736029715) (lf 3375401) (lf 29138736029715) (lf 29138736029715)) (lf 3288719399) (lf 44535120453701) (lf 13208364209916567371846)) (node (node (lf 10404368998033204142098) (lf 3424599) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103366442524820) (lf 6376005711) (lf 62129722662989)) (node (node (lf 123705863954589) (lf 3408255) (lf 123705863954589) (lf 123705863954589)) (lf 33539064504349) (lf 53332287348761) (lf 13577312604388730732592)) (node (node (lf 127005875364007) (lf 123157785346106) (lf 127005875364007) (lf 127005875364007)) (lf 106115691421881) (lf 123710025162911) (lf 141304224686273))) (node (node (node (lf 47832447000599) (lf 3391797) (lf 47832447000599) (lf 47832447000599)) (lf 12819226791) (lf 128107668906181) (lf 62129454243913)) (node (node (lf 4093911069) (lf 3490145) (lf 4093911069) (lf 4093911069)) (lf 101167352037526) (lf 16040845519) (lf 139104396091597)) (node (node (lf 6644129827) (lf 126454038577176) (lf 6644129827) (lf 6644129827)) (lf 103916399665325) (lf 51133398278171) (lf 811059)) (node (node (lf 97318121824421) (lf 1638472) (lf 97318121824421) (lf 97318121824421)) (lf 4765294659) (lf 141302345490653) (lf 3482023)))) (node (node (node (node (lf 368669) (lf 3195157) (lf 368669) (lf 368669)) (node (lf 58827831894059) (lf 126458199326806) (lf 58827831894059) (lf 58827831894059)) (lf 125358017413317) (lf 7181492323)) (node (node (lf 963870386419859607) (lf 3408193) (lf 963870386419859607) (lf 963870386419859607)) (lf 864788446912544936) (lf 120410282221763) (lf 15638241449)) (node (node (lf 6375596059) (lf 3342701) (lf 6375596059) (lf 6375596059)) (lf 12953526455) (lf 1080987069898670284) (lf 61030076833839)) (node (node (lf 125906229436579) (lf 105565196386356) (lf 125906229436579) (lf 125906229436579)) (lf 4362592311) (lf 12839366271999406604316) (lf 1925339))) (node (node (node (lf 1204243) (lf 3244315) (lf 1204243) (lf 1204243)) (node (lf 4094009381) (lf 128658162139236) (lf 4094009381) (lf 4094009381)) (lf 127007083520195) (lf 128108474179749)) (node (node (lf 7969714099905612644488) (lf 3424585) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 64324987297813) (lf 14027432139) (lf 1071986469458493610)) (node (node (lf 1318945) (lf 3449251) (lf 1318945) (lf 1318945)) (lf 33539064487963) (lf 12617996332616565440534) (lf 1974385)) (node (node (lf 56628540203047) (lf 119858981978166) (lf 56628540203047) (lf 56628540203047)) (lf 864796144299262110) (lf 6510338127) (lf 1153060608667254972))) (node (node (node (lf 99516071190675) (lf 3522857) (lf 99516071190675) (lf 99516071190675)) (lf 4228243499) (lf 99135754527527676485877828) (lf 13208364209366475784230)) (node (node (lf 102814874558611) (lf 3293529) (lf 102814874558611) (lf 102814874558611)) (lf 1499191) (lf 6375989319) (lf 68726792429613)) (node (node (lf 123708011454617) (lf 3539327) (lf 123708011454617) (lf 123708011454617)) (lf 35738221977645) (lf 123709622509769) (lf 141303419363505)) (node (node (lf 1035927981531652258) (lf 131953878499386) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 141300197744817) (lf 1008928926440472734) (lf 17248821441))) (node (node (node (lf 10256632915856673923090) (lf 3522869) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 1450033) (lf 8560262142083443769540) (lf 62129454227497)) (node (node (lf 10805813403) (lf 3391845) (lf 10805813403) (lf 10805813403)) (lf 35737953558581) (lf 62127843434569) (lf 9298240007368016167116)) (node (node (lf 11476983971) (lf 98967321215016) (lf 11476983971) (lf 11476983971)) (lf 139101174472885) (lf 12765570287955625001034) (lf 8389566517)) (node (node (lf 128104984289447) (lf 125357748158536) (lf 128104984289447) (lf 128104984289447)) (lf 6644359235) (lf 141302345490641) (lf 3227913))))) (node (node (node (node (node (lf 141841429446674) (lf 3293453) (lf 141841429446674) (lf 141841429446674)) (node (lf 128104984289445) (lf 1753174) (lf 128104984289445) (lf 128104984289445)) (lf 1613893) (lf 123709890961569)) (node (node (lf 118207768879251) (lf 3506487) (lf 118207768879251) (lf 118207768879251)) (lf 62125695672361) (lf 1663051) (lf 15638257893)) (node (node (lf 14832378013) (lf 3408231) (lf 14832378013) (lf 14832378013)) (lf 31339772715033) (lf 62128917192777) (lf 1957999)) (node (node (lf 55528894275619) (lf 1376296) (lf 55528894275619) (lf 55528894275619)) (lf 7084401006900703232156) (lf 14967070923) (lf 17248755897))) (node (node (node (lf 1679517) (lf 3227927) (lf 1679517) (lf 1679517)) (node (lf 837765199746654370) (lf 125358956118106) (lf 837765199746654370) (lf 837765199746654370)) (lf 47834058006599) (lf 106993846205060452603936802)) (node (node (lf 18143619751945) (lf 3547567) (lf 18143619751945) (lf 18143619751945)) (lf 3959857203) (lf 1053955576194228418) (lf 8855486620552901755048)) (node (node (lf 10805829787) (lf 3457393) (lf 10805829787) (lf 10805829787)) (lf 12953526453) (lf 5839151123) (lf 132507192090855)) (node (node (lf 1026915284316102818) (lf 123157382692916) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 4228341791) (lf 1135030266232520908) (lf 68727329366077))) (node (node (node (lf 5570224147) (lf 3277089) (lf 5570224147) (lf 5570224147)) (node (lf 12685025453) (lf 138553901154406) (lf 12685025453) (lf 12685025453)) (lf 127007486173379) (lf 127558718357668)) (node (node (lf 50029859676187) (lf 3342667) (lf 50029859676187) (lf 50029859676187)) (lf 93091568025196665124454420) (lf 14832738501) (lf 62129722712109)) (node (node (lf 53328528777241) (lf 3416479) (lf 53328528777241) (lf 53328528777241)) (lf 855787295844155546) (lf 122060287959238) (lf 62129722695761)) (node (node (lf 127004935774371) (lf 131953610063926) (lf 127004935774371) (lf 127004935774371)) (lf 35738356162593) (lf 6376054863) (lf 210014103650366))) (node (node (node (lf 98966516727957) (lf 3457325) (lf 98966516727957) (lf 98966516727957)) (lf 11879702699) (lf 119310502125765) (lf 127558852591782)) (node (node (lf 981871590655615122) (lf 3342685) (lf 981871590655615122) (lf 981871590655615122)) (lf 11437260579666835849238) (lf 14027448519) (lf 132507057873069)) (node (node (lf 1008911880453062808) (lf 105563317338136) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 68723570810925) (lf 15101272217) (lf 9445818464107209818288)) (node (node (lf 57727649128485) (lf 119859653066816) (lf 57727649128485) (lf 57727649128485)) (lf 141300197728417) (lf 53332690051105) (lf 3195139)))) (node (node (node (node (lf 13020446866) (lf 3244303) (lf 13020446866) (lf 13020446866)) (node (lf 8560081976655523119240) (lf 1884262) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1459221259950268482) (lf 9445746397716005126304)) (node (node (lf 100615985488019) (lf 3440955) (lf 100615985488019) (lf 100615985488019)) (lf 11216124826914795126824) (lf 50033081278531) (lf 132506789404841)) (node (node (lf 8117414157133615939732) (lf 3539303) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953443865) (lf 123709085573321) (lf 7584211047)) (node (node (lf 55528894341157) (lf 125355600674856) (lf 55528894341157) (lf 55528894341157)) (lf 9298010295745849426076) (lf 53332555817037) (lf 17181638840))) (node (node (node (lf 647199) (lf 3408153) (lf 647199) (lf 647199)) (node (lf 1053944579064422562) (lf 138553095848026) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56630687883331) (lf 107598678076773038304280612)) (node (node (lf 84628054252200188107210760) (lf 3260741) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 3691405347) (lf 5167996997) (lf 59930564976683)) (node (node (lf 10671579287) (lf 3424627) (lf 10671579287) (lf 10671579287)) (lf 12953526441) (lf 52232641470487) (lf 131407411994831)) (node (node (lf 30239321546787) (lf 131953475846196) (lf 30239321546787) (lf 30239321546787)) (lf 106115691405495) (lf 1135030266232406172) (lf 1711436585662906428))) (node (node (node (lf 10403111059) (lf 3211559) (lf 10403111059) (lf 10403111059)) (lf 15906349229) (lf 1035941177416278210) (lf 61029942616163)) (node (node (lf 50031738740763) (lf 3342673) (lf 50031738740763) (lf 50031738740763)) (lf 101716973625493) (lf 1695823) (lf 68726792478797)) (node (node (lf 10625756950164884652056) (lf 3539325) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 35738222026781) (lf 122060220711062) (lf 13577312605488510992432)) (node (node (lf 100617059360931) (lf 1523770) (lf 100617059360931) (lf 100617059360931)) (lf 11806208975238779502624) (lf 123710025195727) (lf 17249050849))) (node (node (node (lf 47830433718291) (lf 3244337) (lf 47830433718291) (lf 47830433718291)) (lf 11745452199) (lf 128106595147913) (lf 62129454243941)) (node (node (lf 4093878299) (lf 3408225) (lf 4093878299) (lf 4093878299)) (lf 105015642742935) (lf 16040714443) (lf 139104396091621)) (node (node (lf 6644080675) (lf 119856968712216) (lf 6644080675) (lf 6644080675)) (lf 106115557187757) (lf 52233044189267) (lf 958547)) (node (node (lf 89464347826474012186542088) (lf 128655746220096) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9445602264933595545760) (lf 12986944728738600452128) (lf 3350935)))) (node (node (node (node (lf 11275534473) (lf 3358995) (lf 11275534473) (lf 11275534473)) (node (lf 1400875) (lf 119861129461846) (lf 1400875) (lf 1400875)) (lf 112163609419970) (lf 7181475939)) (node (node (lf 819742003801809042) (lf 3277119) (lf 819742003801809042) (lf 819742003801809042)) (lf 106114751766697) (lf 12175328513094859710530) (lf 16175145189)) (node (node (lf 6375612447) (lf 3441003) (lf 6375612447) (lf 6375612447)) (lf 12416639157) (lf 132506252353737) (lf 7584210991)) (node (node (lf 99517145063587) (lf 138549740404776) (lf 99517145063587) (lf 99517145063587)) (lf 35738356244511) (lf 68725718605853) (lf 2072811))) (node (node (node (lf 1695903) (lf 3522841) (lf 1695903) (lf 1695903)) (node (lf 3288703013) (lf 131956428636256) (lf 3288703013) (lf 3288703013)) (lf 12027736550504854511682) (lf 107598678076773038304034852)) (node (node (lf 119307817394325) (lf 3342663) (lf 119307817394325) (lf 119307817394325)) (lf 1482805) (lf 6241755205) (lf 13355929156955920744490)) (node (node (lf 14966579351) (lf 3277173) (lf 14966579351) (lf 14966579351)) (lf 1531963) (lf 12617996333166656897046) (lf 1080995317913600174)) (node (node (lf 56628540153895) (lf 109963377180726) (lf 56628540153895) (lf 56628540153895)) (lf 105015911309471) (lf 53332690034719) (lf 17249050845))) (node (node (node (lf 29139004465171) (lf 3408169) (lf 29139004465171) (lf 29139004465171)) (lf 4228259887) (lf 40136939708425) (lf 13208364209916567371814)) (node (node (lf 87421711769747) (lf 3473751) (lf 87421711769747) (lf 87421711769747)) (lf 101167217803412) (lf 7449747535) (lf 68727060930637)) (node (node (lf 106113677910169) (lf 3441023) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860085) (lf 48934106505241) (lf 141303419363565)) (node (node (lf 819750800968704162) (lf 125356808634426) (lf 819750800968704162) (lf 819750800968704162)) (lf 106115691421873) (lf 122610245099727) (lf 141304224555201))) (node (node (node (lf 47830836371475) (lf 3424565) (lf 47830836371475) (lf 47830836371475)) (lf 16040452263) (lf 119310502109321) (lf 62129454243881)) (node (node (lf 6241394717) (lf 3514795) (lf 6241394717) (lf 6241394717)) (lf 855785096552431766) (lf 8781650092566125297862) (lf 139104396091565)) (node (node (lf 87650737709102135901454371) (lf 128653061865496) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103916399665309) (lf 51133398212635) (lf 679987)) (node (node (lf 101716168335525) (lf 117661166649416) (lf 101716168335525) (lf 101716168335525)) (lf 5033730115) (lf 123710025179345) (lf 3514795)))) (node (node (node (node (lf 630813) (lf 3227925) (lf 630813) (lf 630813)) (node (lf 58827831861283) (lf 128657222615126) (lf 58827831861283) (lf 58827831861283)) (lf 1630279) (lf 6913024067)) (node (node (lf 963870386419851410) (lf 3440961) (lf 963870386419851410) (lf 963870386419851410)) (lf 1080961229026328744) (lf 129206375243971) (lf 128108474212521)) (node (node (lf 4228112407) (lf 3285391) (lf 4228112407) (lf 4228112407)) (lf 12416639145) (lf 1080987069898670280) (lf 7449960527)) (node (node (lf 99517413531813) (lf 109963242962996) (lf 99517413531813) (lf 99517413531813)) (lf 4362592303) (lf 123709890977997) (lf 1925307))) (node (node (node (lf 1543675923) (lf 3277083) (lf 1543675923) (lf 1543675923)) (node (lf 7315365933) (lf 131956697071716) (lf 7315365933) (lf 7315365933)) (lf 118211393167559) (lf 130307497435301)) (node (node (lf 7969822186296669536392) (lf 3457353) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 93089501971846011145191444) (lf 13758980293) (lf 1941613)) (node (node (lf 35736342749209) (lf 3187075) (lf 35736342749209) (lf 35736342749209)) (lf 34638576115739) (lf 122610110881991) (lf 62129856946281)) (node (node (lf 10846928735012546469922) (lf 123157516910646) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 860289795624386718) (lf 6510338079) (lf 7449862207))) (node (node (node (lf 99516339626131) (lf 3162411) (lf 99516339626131) (lf 99516339626131)) (lf 7449468971) (lf 99135754527523827993837576) (lf 131407277777063)) (node (node (lf 120407060603027) (lf 3359067) (lf 120407060603027) (lf 120407060603027)) (lf 34638307581975) (lf 7449731143) (lf 110016382146554406048989228)) (node (node (lf 864779649745649816) (lf 92369177608216) (lf 864779649745649816) (lf 864779649745649816)) (lf 35738221977629) (lf 15101272279) (lf 132507057856689)) (node (node (lf 1384489) (lf 138550948364346) (lf 1384489) (lf 1384489)) (lf 141300197744801) (lf 1004422578034032798) (lf 141303419248833))) (node (node (node (lf 10256777031044749778962) (lf 3359031) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 35737416622121) (lf 8560226109437932765320) (lf 57731139051561)) (node (node (lf 10537361557) (lf 3424613) (lf 10537361557) (lf 10537361557)) (lf 31339772813353) (lf 62128917192783) (lf 9298240007368016167084)) (node (node (lf 93469629776035) (lf 100066832859176) (lf 93469629776035) (lf 93469629776035)) (lf 139101174472877) (lf 12765570287955625000986) (lf 7852564533)) (node (node (lf 101716168335497) (lf 126457259802696) (lf 101716168335497) (lf 101716168335497)) (lf 13356277955) (lf 123710025113761) (lf 3178765))))) (node (node (node (node (node (lf 1335443) (lf 3326221) (lf 1335443) (lf 1335443)) (node (lf 101716705222793) (lf 1785946) (lf 101716705222793) (lf 101716705222793)) (lf 55530236715075) (lf 123709622460577)) (node (node (lf 100615985504407) (lf 3522871) (lf 100615985504407) (lf 100615985504407)) (lf 62126769446957) (lf 50032947060803) (lf 128108608659657)) (node (node (lf 12684861589) (lf 3424615) (lf 12684861589) (lf 12684861589)) (lf 35737953542185) (lf 12396644407632502292552) (lf 62129856929895)) (node (node (lf 29140078370853) (lf 117659019165736) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808194401697964) (lf 14967070875) (lf 15638143161))) (node (node (node (lf 1679533) (lf 3277079) (lf 1679533) (lf 1679533)) (node (lf 1053937981860438178) (lf 126458467762266) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630151028807) (lf 1876069)) (node (node (lf 48929945329673) (lf 3178821) (lf 48929945329673) (lf 48929945329673)) (lf 3557187619) (lf 1053962173398221003) (lf 1925227)) (node (node (lf 10805829783) (lf 3482023) (lf 10805829783) (lf 10805829783)) (lf 101716973658265) (lf 6107586627) (lf 132507192090799)) (node (node (lf 1026919682631049378) (lf 125356405981236) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 4228309039) (lf 1008927827197264028) (lf 68726792364093))) (node (node (node (lf 82814444134824463330082835) (lf 3391779) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 15906250925) (lf 131957099724906) (lf 15906250925) (lf 15906250925)) (lf 127008023044291) (lf 129757741613220)) (node (node (lf 50029725442067) (lf 3457359) (lf 50029725442067) (lf 50029725442067)) (lf 93091568025198314593222676) (lf 15906480325) (lf 68726792478821)) (node (node (lf 53330676293661) (lf 3441021) (lf 53330676293661) (lf 53330676293661)) (lf 1548349) (lf 122060287959190) (lf 62129722499121)) (node (node (lf 100617059377319) (lf 138550679928886) (lf 100617059377319) (lf 100617059377319)) (lf 35738222010401) (lf 6376054815) (lf 210014103650366))) (node (node (node (lf 1237015) (lf 3522861) (lf 1237015) (lf 1237015)) (lf 11879702695) (lf 128106595147973) (lf 1071984270166769830)) (node (node (lf 1286173) (lf 3318163) (lf 1286173) (lf 1286173)) (lf 11437260579116744491030) (lf 14966989007) (lf 139104127639781)) (node (node (lf 1335331) (lf 109961363914776) (lf 1335331) (lf 1335331)) (lf 68723570810909) (lf 14564270233) (lf 9445818464106941382832)) (node (node (lf 57728185999397) (lf 123158187999296) (lf 57728185999397) (lf 57728185999397)) (lf 141300197630113) (lf 53332555800657) (lf 3219847)))) (node (node (node (node (lf 40134926082057) (lf 3260687) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118005452542083208) (lf 1917034) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125907571876035) (lf 9445746397715736690848)) (node (node (lf 118208171532435) (lf 3506491) (lf 118208171532435) (lf 118208171532435)) (lf 11216124835161333678124) (lf 58829979639883) (lf 15638257865)) (node (node (lf 1302559) (lf 3309929) (lf 1302559) (lf 1302559)) (lf 106115288719541) (lf 132506252353743) (lf 62129856897103)) (node (node (lf 10773132750418941878306) (lf 126455112319016) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 1564735) (lf 68725987057755) (lf 15571026104))) (node (node (node (lf 647215) (lf 3424537) (lf 647215) (lf 647215)) (node (lf 3288703019) (lf 125359358771296) (lf 3288703019) (lf 3288703019)) (lf 56630687948871) (lf 107598382910851810972958756)) (node (node (lf 84628054252200188107194376) (lf 3342661) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 3691405331) (lf 5436448837) (lf 61030076801067)) (node (node (lf 12819095707) (lf 3473779) (lf 12819095707) (lf 12819095707)) (lf 12953526425) (lf 47834326425623) (lf 131407411994799)) (node (node (lf 56627600613411) (lf 138550545711156) (lf 56627600613411) (lf 56627600613411)) (lf 106115691372719) (lf 1826911) (lf 1711436585126035516))) (node (node (node (lf 84672462880915) (lf 3227943) (lf 84672462880915) (lf 84672462880915)) (lf 8707709976289488486564) (lf 1035945575865442498) (lf 57731273252903)) (node (node (lf 50031738707987) (lf 3359063) (lf 50031738707987) (lf 50031738707987)) (lf 103915996881045) (lf 5436465227) (lf 68726792478765)) (node (node (lf 10625756967207516225564) (lf 3359103) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 68723839311931) (lf 1777753) (lf 13577312605488510795824)) (node (node (lf 127005338427555) (lf 117660227125306) (lf 127005338427555) (lf 127005338427555)) (lf 11806208975238511067168) (lf 123710025195679) (lf 17249050817))) (node (node (node (lf 30238650343447) (lf 3309873) (lf 30238650343447) (lf 30238650343447)) (lf 12819226795) (lf 119311039013061) (lf 57731273498697)) (node (node (lf 6241361947) (lf 3440993) (lf 6241361947) (lf 6241361947)) (lf 104465954168998) (lf 14966972615) (lf 132507057823949)) (node (node (lf 2886000675) (lf 123155503644696) (lf 2886000675) (lf 2886000675)) (lf 106115557187741) (lf 52233044189259) (lf 958515)) (node (node (lf 89464347826477860678582280) (lf 131954281152576) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 9445602264933327044768) (lf 12986944728738332016672) (lf 3416479)))) (node (node (node (node (lf 13423018121) (lf 3424531) (lf 13423018121) (lf 13423018121)) (node (lf 32438747504683) (lf 123159664394326) (lf 32438747504683) (lf 32438747504683)) (lf 125357748953282) (lf 6778806339)) (node (node (lf 963857191877664914) (lf 3350935) (lf 963857191877664914) (lf 963857191877664914)) (lf 132504104607917) (lf 113813212455107) (lf 132506789388457)) (node (node (lf 2080595991) (lf 3457387) (lf 2080595991) (lf 2080595991)) (lf 106115288719529) (lf 1008921229322191048) (lf 7449960551)) (node (node (lf 125905424130211) (lf 100067638165556) (lf 125905424130211) (lf 125905424130211)) (lf 4362592315) (lf 68725987057741) (lf 2072795))) (node (node (node (lf 1695919) (lf 3162395) (lf 1695919) (lf 1695919)) (node (lf 4094042157) (lf 138553498501216) (lf 4094042157) (lf 4094042157)) (lf 113812943986883) (lf 130307766132933)) (node (node (lf 119307280490633) (lf 3375433) (lf 119307280490633) (lf 119307280490633)) (lf 33538661834789) (lf 7315497029) (lf 16040960235)) (node (node (lf 14966841503) (lf 3342709) (lf 14966841503) (lf 14966841503)) (lf 34638710399019) (lf 12617969311018801217558) (lf 1080995317645164718)) (node (node (lf 56628003266595) (lf 1490998) (lf 56628003266595) (lf 56628003266595)) (lf 864796144299327662) (lf 53332690001999) (lf 17249050813))) (node (node (node (lf 29139004497941) (lf 3424553) (lf 29139004497941) (lf 29139004497941)) (lf 7449485359) (lf 48933703852103) (lf 13208337187768711561254)) (node (node (lf 102815008792731) (lf 3490135) (lf 102815008792731) (lf 102815008792731)) (lf 103366241058964) (lf 5302214727) (lf 68727060930605)) (node (node (lf 123705863938201) (lf 3473791) (lf 123705863938201) (lf 123705863938201)) (lf 68723570860077) (lf 53332287234073) (lf 132507192107217)) (node (node (lf 1035923583082487970) (lf 126456320278586) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 141300197744829) (lf 122610245099679) (lf 17248952545))) (node (node (node (lf 47832446984211) (lf 3473717) (lf 47832446984211) (lf 47832446984211)) (lf 16040583343) (lf 119311039013001) (lf 57731273269289)) (node (node (lf 6241361941) (lf 3228003) (lf 6241361941) (lf 6241361941)) (lf 104465886920854) (lf 1712209) (lf 139104127590605)) (node (node (lf 11208532131) (lf 131951596797976) (lf 11208532131) (lf 11208532131)) (lf 106115557138605) (lf 52232909905995) (lf 1666395640378834994)) (node (node (lf 128104447402149) (lf 119860189937736) (lf 128104447402149) (lf 128104447402149)) (lf 5033746499) (lf 141302345490649) (lf 3547567)))) (node (node (node (node (lf 630829) (lf 3277077) (lf 630829) (lf 630829)) (node (lf 10994520702001000833058) (lf 131955757547606) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 43435608825923) (lf 6913024035)) (node (node (lf 1253401) (lf 3473729) (lf 1253401) (lf 1253401)) (lf 1080969475564880044) (lf 120410416439491) (lf 16175145161)) (node (node (lf 6375596055) (lf 3375473) (lf 6375596055) (lf 6375596055)) (lf 12416639129) (lf 1080987069898653896) (lf 7449960495)) (node (node (lf 125906229469349) (lf 1474612) (lf 125906229469349) (lf 125906229469349)) (lf 4362592287) (lf 123709890977949) (lf 1794235))) (node (node (node (lf 1812111379) (lf 3490079) (lf 1812111379) (lf 1812111379)) (node (lf 90673421238059478307651620) (lf 138553766936676) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 127007486189767) (lf 129757943210180)) (node (node (lf 7969822190145161576584) (lf 3490121) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 93091568025198314593337380) (lf 15906480331) (lf 62129722712165)) (node (node (lf 53328528793625) (lf 3219847) (lf 53328528793625) (lf 53328528793625)) (lf 11584834534455804051498) (lf 122610110881943) (lf 62129856946257)) (node (node (lf 10847144907794660253730) (lf 125356540198966) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 1581121) (lf 6376087639) (lf 25636487262))) (node (node (node (lf 99516339658901) (lf 3195179) (lf 99516339658901) (lf 99516339658901)) (lf 4228243495) (lf 99135754527527676485877768) (lf 131407143297191)) (node (node (lf 102815008776339) (lf 3391835) (lf 102815008776339) (lf 102815008776339)) (lf 11437260579666835947558) (lf 7449862223) (lf 110016824881924623630434348)) (node (node (lf 1008894837821505688) (lf 98966247473176) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 68723839311925) (lf 14564384969) (lf 9445818464107210014928)) (node (node (lf 26940786663461) (lf 109964048269376) (lf 26940786663461) (lf 26940786663461)) (lf 106115557171377) (lf 1843297) (lf 1157563658807279808))) (node (node (node (lf 10256777044239291965458) (lf 3408183) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 62125695688745) (lf 8560262138234951729288) (lf 62129453998121)) (node (node (lf 12684861595) (lf 3457381) (lf 12684861595) (lf 12684861595)) (lf 31339772813337) (lf 53331750395977) (lf 9298240007368015970476)) (node (node (lf 1351717) (lf 102265856147496) (lf 1351717) (lf 1351717)) (lf 139101174472861) (lf 12765570287955624935450) (lf 1675407238955302964)) (node (node (lf 128105521160359) (lf 128656283091016) (lf 128105521160359) (lf 128105521160359)) (lf 13624713411) (lf 141302345490593) (lf 3195149))))))
set_option maxRecDepth 524288 in
private def p1831831 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29ba60dc6c70f5130661448752982f19b431545318a62117a60ac93b11f9304e49d882e981330244ab4c0f8736303a608c7d915e1303e1518bf905f6302a606c6d1161a2f343d448bb927622ea605c94711020b82443c8a5110d30264848652980f002422380950a99301629986531807242446a4c0197e2227a5d4c55117512ffe5d087be97fb0e3c1774bfb8d0a198a5fcc35f0ef61eb25fbc52116cd2fd65e58b9097e7255c3a88bf1924e24925f7c19f0d1219125f6c3970f812fae35f8be297d31c342148be7964e1efa5f2c07306062e5c1cd8b9d05c12f8e30a862c901b20340184be1960217aa479c8f511e52f7e36087a897bb14845cb4bdb82922e5c5e985ea97b31af43204bd786aa1eb25eac067009d2f4e46788ea97a306d41714bcf8e1a1efa5e6ca91128121ee4a6887b057d2f2e3a58bc9929e2f1e4a8891e978b2cc43d64bc396621efa5e0c5eb0f5a2b344764bbf863e02fa5dec7071777186c3294bb985460afa5dbc77d03162a325dac56116712ece0ef874c97631104347855f09012ebe2af878e975b05242f54bab836a19525d4c5050bd11fbe0da87770caa1fbc4954ba787362cac5d2c2df17472554440c93b11012e864aa8b9f9276241a5cec8d711ea22125cdc8d1128a24aa5ccc28903dd2e5e0398534972b0a243a64b93863a2aea5c8c7090f7d2c7630a86bf0e122c743164b8f863a0bca5c6c3290f15228e4ad83cb0fef1fdc4514b8b8e2e194a5c4c5b90f7d294e52988fc970f0c541684b858a0a1d2a5c1c5050ea52e0638b865496ff10243154b7d880e108422e4b7b8a461f825bcc39105c12dde36387aa96eb1a2c3e5878a96e70aac3bb4b718286015c05447e5927e1f92534ca6900612dbe03982e296db0a8c1704b6b80ae0b025b4c34907951ff60d586548fc71ff401047e18fc61f825b3c4290a652d9610c821d0afa15ec06480cf16c712442458a6296c32ac431647c5872e1f12460c93d11810e261ff84bd08310e1e1c48023070d0bae0bb82eb05a92aee0e5821086ff0dfc55d4b5f8986130431f4b5d8e56073c3314b5b862e0bba5a1c44916852d6606c858896af131420a4b55888e2d44330854d0e561ca45a9c09300712d460058447169f19844fcc6650e5607524facb4f13f215744fa4b4f8abe158c50b4b4d898a10625a4cb49169a260c33d89fa969b19fc33c898c96971cac3b34b49947a280433e8992968f24444fe867d131d2446337867113051fe63fc891112521ac42bb8776968b0dec1694b2f887e1982439cb2f10e52a063958a80917b249c45e4b438e5219825a0c6bd0c7d2cfe2ff80be967b0e845834b3b87361f0259cc32b0f192cde195878a966b06ac1794b338f522cc65578940965f251442a4b2d8b722cae1cd87c2965316e45838b27954214ca592c93b11a5233e4a888ce96470a240f84895952223e21d5c0310756203c48e8894964310a43294af389a62bca474c36b05a1204e47487ed80621fb44094b1f86aa0d0258ecb130f7d22de4818951116d2c6e1fe844c96331c843df4b17862a1e3a58ac6ef0051216e3fb885a90af24ec42b4b13955e23e2588c13704e60eea574cb0f0f591bce3798ae8961f294c43a4b0d8e1a18d630986528c5f18bc3b5863496170eb41784b098396198a583c5b90f852c16220866096071efc580caaf11d52bfe577882c95fb09cc01c4afb8d161e2257cc3150f192bde577889a95eb17bc579c4d50f7d2bc6192878c95df25144394aed8b96151a575caaf0f8123ee4a288fa95d31bd4014483391ea20ca573c69f0f11196e38b865a90fb21f44a88898906f24f441b4ae58d462aca571c7c309be1f02570c03101a6202c41cc93f10712b7e29984dd0f7d21661bd830f07d91fce42c83c90fe6227a56ec31505e12b6e1a787ac95b31fcc42c4ad78eee21c44a8892895ab1be40144ad38d222b46196878a959f05e41134acd928a250a565c55d0fb61e22564caaf10e129de53b894e958f0c943c54ac58abe1e223f7c7ef12092b0e2d7854695830c3c1784abf8bae153243dc7f710f52af6196829904212aee1be802895730c441794ab78f9e1e3255acaaf116d2ace194878e956323fc43b4aaf92a2253a556c58f0f59213e49c884e95571f3c163c31b0f150af615e876f058d2aa619f88898ff22222553c31b0f1922fe34287888feb1fd445f4aa58a662a8e3e48aa191a624ec4aa4a9f864a2a763ec878a953711043324a99862a0bca54bc7d70f112a56220868f0cc9218641e891d10c12a4e1528355057d2a464a88902951f13140144a8d8c2618b23f8c2a3129e25543fc87f110e2226444082c107960284170421f84a2087a545c8c1127a229a544c6450c82131c3788028950f191432084c7082929e62788a78950b185435f86b295070714348866495031ca401c4a7f8c2a1b1c3584a7d928229ee4a8891094f309dc01c4a5d8ef6297253bc95110a529d603c807714e129ce4418909924e2422538c1b90376295e52b800491ff1fcc47f4a6f80e60b82536c1b505bd29ae25f802894d3202c533c0210fcf1f9c3ff4a658e0e19523f0c7e10009298e00280210fc224f43fe4a6187421f0252fc6d114bb0d7c3d54a5b8882151252cc49f0805295e01887e5127e202a52ac80b0061294e3f8894694a3022c2a44a4f83961992526c19505a9) (ReplayFast.packedGroup 6 0x21d649d8874995b16fc5034913928a244a405c32d0fb21f3c3ed8a11142628241b78cac8fff32f438e8031101624fc3ff8cbb0d9e1b3401046438826190a372c05301511b8e37186e5005120264048030977710a45dd4cc188be118465fc3f3081932f62cc83670f5932ee3d587a906ce0d942cb80209973098c13082de996f0ea465ac5bd0f8532ce02b8367058132c607b82c0900b0084473880498f716fc290853298c71b043d5494f8b1e281a4a1c6070ed1240e3b084c30ecd0dbe3bc877b1416318c4cf4083865a0dbc041878a91a714145e58b88905f09ec109436d924a249c47841fb82560fba041c32d06de1e645098083140a07ec4f9869b0d221a845058a0d14221de42148b0d120a240c4a289511286247c46942dd854601cc17f82e3173a14e215ccacd11a1020e196836f18f60cb41b7878b03f6020c4db89f306da0dbc196879914260dc45058cb112d21a446598a0d133e0ae4504855d0f190ae63bc85050aae0bfc30986d10e96248c490891f127625144a888fd105e241c4a1894f0c5a317c3d587a90f821efc15c85e505ba02a2659c32d06d623a410283ea99630cb4657c5610f19319e633874a86df0db40fd89f30fb21f3c3ed8a1114262824282836f133e1dec656c79f0f3a281c50785b30b1e321e5c88b3117bd31d634d878e86df1f3c50987db14121f64508832d18c6282c64386d10e9624844a289430f52163c63a436d865a1c146568caf14221a8414c876107d61d9c1b7836d098600a2657c70d15a62832656c7d914221c2464941fb865a07ea655c61314151f963f2800499530a2c3f3c0210fce21aa455c9391155329e3ba8b96915324fc4544ca58cc628320fdc1fb19471a8c3c54ca18d7e283a64fc5670f21327602580fd00c5326e5e4874c9933004c2b380be992f163c3d44c9580e625a20fdc6a3010626dc0fd87d90fb632246458a11141225a42dc879f0f3a281c507852117222a845cb4c938f3a283a648c70d1419323e59887aa991b001c02683450f3a089a645c5670f1d32262a7878e990f1de43e78a12990b1b445094c838372187c32a4c81897e1bfa63fc7170f7d31f621c854898df1b045074c63833e23a2469c70d0da21d343d5827b068e0faa0fdcc5d1409020e18b82ef0396283463181fb0cd6020c1b88791141619bc33689f31422158c2b3829918e5020e6378a05062e2c2c04188d298eb1e7c50341fb98de281418b8b0b05de020c0e58a0d0356019c63a837103f631ee5088c778d421e2a1f0c563002e084a1b8c69b0f1507ee18b8b0b00ce0bbc0d581cb141a020c6378a0518ea282c62f8905128a250c3c58a0b062e0bbc0fb81fb07c20fac4cf834706e2309450986d10f55318e6378a05062e2c2c041812718ee19ac3c583171616234e03387db18c628244aa85b91276234c29a879f18d531de6378a05062e2c2c1778083039628340d5806718ea0fbc0fd878a98eb0c5c3ec87db18c6284450489550e1a16e449d88d3120e14d43b8865498df0c5c17781cb141a31744f98c6f0cd619cc54e8a1098df0c5c585808b05de06ac0e58a0d038e070c04980390122003462e89f3088631bc2ae8a0918ea31dc3c54c79898a106a63bc7d90f9e2844509870d0f3a283c30d8c3d0caa2f1e5e3890298eb1e040fd8c7387de0fac081815e98df15142d7878f0d361a845058a110e1a2ffc62f4c5d8d462eba041c31705de072c50681c3038e06ac2a78c6f140a31cc4b4808313e6154450487db02b61e440fd83ee81070c5c6378a0518e625a42a786a301061e4450587d90c26318c50889550e1a19b462e4c738a9e154c2aa8a0913e61f6c638c6a30f2131be2a783170116024c04889690072003422185450ba228242ab89f30d461e3a636c4a1080531ae2908a06886f1f7428a876681070c5c04180131872003401c8437081e11fa634c74d18cf1eac58acacd12411bf6209863e8de31bc458a46fb8df6009c37e48b1927a22c2632c62d0c5e185c2054c5f8c261c3432a43e1862a0b441bd8a130ef20d1c1f0878b0f1a2b4c616866b141a284430986d118be2a640d5870d0f562f3432a4c5f85aa01240588c3a87c30c54168837b14261de416a87d907c20f5c50881cb15ba1b4450680490cda317c61d4c638fb21f6c5088a0917122c1c386838f141a31860e582ee98bf0b5416880b1068e0dec57c8ab314261f641f086910f5628440d58a0d128e1c343098c5d9276241c32a4c5b8f2a283a62cc67b1729315e15583a10681315653087c118a70e5c4d943b983a20bda1dbc3b900660eda079c94711de16643d680f30bd531462e387c2989f2f2c5304c4d80e6155429b4c4b98121f02624c659188f241c49d89550f81311622584e509e21d8a621c3450f3a09c411345a18b42168c0144c418b6e17bc268853287c30f841eb82ee870b00940138384987f04dc1dd4c3d8a0a1c1c33986c10e9530ee16a82d1020e018261cc3b1010e0bc261bc9d9069e27b261ac4c30a2d30ce1808c31855630be1c882de985b1a845c6492b92561dda573c55f15cd192634a864898570a9415189b09563062c5588bb69737184c30a8a4096e72dcc5cd8b96901324f44044ab195620afa614c3ff0949225632988950c55309e3bb8b9b0a6530963be8a0a98470a9415f4c21817e0304024809c983f29cc16f4c1d8546)) (q (ReplayFast.packedGroup 6 0x6bc21387e9019a1f8440683a506820d4c1a887e30b1a353627f85e89a97191431f824b034535265af85169a8f0a241e44d3b81160bc247ac28911e934de0da8b80819b14a429380cd14ad347e4ef831b136933f6523850513fd193667e864d142534465078b91142119365028a231a6e267c3ca8a23054a19342a78d411a06281c5068a0f0a423492326ca070c9a282266ec40502fe1912326c2a50f2a288c2908d111a4a19344c889ff1a66270c163878913da159c1cb8349160e34d466e464d8a420a942148533184e23544328d3b117a256437687bf0c7e1c1432684050ebe13dc22d4d119446351c2288a0d1a06159c688886512b21f0c586839713c20b1c4db4d11941a1e2c17c8521054a14cc29a841d1a3a199438282750f7e25544ad8875107e1fdc1fd8d1f03aa0b6c16389e1072e0d241e58c230582202c0a0816d007a344268fc2750016059c0bb8d1f0c821f9437386ed11661cd426684329a8f0cd46a3886512b21e243c58569065e0c7c6694d478a4214cc20e8a0d1a3a19943c4878b04ea15a418f8d4583aa350e0058177150d34de34c8d411a6d2f4e5e98ba89a8328242a889f29a6f34dc5034d3f95421efa69bc5210d321a5469b8d3b0a6634f621489f29a7721944ac87bf1a731c345084d378d0a283269ac7f712b534ce58683a105fa06d45d18cf29a6310a46024d2f8d2a1902696c289060e0f223c9c32f0f2534a603781ab035a34a2695c3a105c20b7c037806b035634a60d887e90cc619944068705083a123c27c84e090770b041a0880b079603a401f811101a6016440e883a9a4f0e841704d258c361c5c46b8d2392a61efa690c4f10895347e01d807700da00340e889609a3b1a143304cfd866a33f268dc27f0ea134661d283a314d1345e0f681f104a61f9c14748118d161e2a141c78d06360c7c4b2418983120d2c14182191021345618f878c9a27033c5314d118fca208c03d4d0f903a2002681c68f0f1133f667e838f1a05238614488e09a1b00144574d039a062732685c2a511ad340e5118a0b140e28144cf8a130f86148415289551a0620fa684c8a514f62d943594cfd99fa2732408c6cb1021341e18f878a99fb267c1528a23141626145048a0514262b244f08cfd0a9e154c4b48d05865e1e3267eca070a4233f446b8d038c2a316a67eca070a4223444a98535161a019c67e89b6904b20944064d01961a33fe46b895299fb0c6c1784cfb82961fac4224cf989ae10cc67bc005116933d630b8cf495930e5c4938ac90f8533d630c8a56924f0d244934a2399ea288c2df8a1699eb16cc2dc8a1499e70aac16f44e789ce13bc2404cf187220d3c1e44cef8a0613f45344ced80e614e2675c9c30d8e26fa674c12b02bd339e138827502f933960e7866899c725dc4b98c3d12cd33860a485ec9703186c5c04cd398a6334a66fc397074226ca66ec991146625d44f68149061a0f2a629c7c3161a314a66dcb0d138a2e444e14cd98e0e1ac266bcb9b19ab1b1c3154cd393922cac4d84cbd8c2a18aa49fc93f148e1b1c51e4b0d87421f0a558c0330bb5254609a8096928b25144be830312b92516186830112c124fe36086d1147524f64df8931132d24ee4b68073137524e604882f0926f0d543688931161e1eaa49ac02501c5239e0bc88e69267257c18f89969263062c549492f8cda263a496c9bf063e25c2495c2d505a609240d249298d1e1e3a493c2a5060e062c15f491d87220c041e448f78d321e3a47ac149061a0f42473c241034523861558391060206d416f887d0791237e0c48a8c91bb19c455848978cda2c32010c8970041001644b80048063239c01848db91ce236a414c8e71051200e48e88028fd724743f548ad923a22b2312c9390c491fa649c87e8904b24e4412481d927220723fdc9390ff5230e49f88c290bf24fc42f481b927e206a42ec93d10b9208649e8820907f24ec41f40479276011a46bc9451255203e4a2880e918f251446f488b928a222a40bc951102d201e4a88806914b254446e423f914a08fa448c8a5112120d64528834824723d4091486791ea2382432c8f511ad138649384e09023249c4084175924e05d23bfc9350efd212649b877e8eef24cc3bb484792621dda41fc92d0eed205e4948776902b24bc3bb462591ee1892270c8c709c108fe433823e9023219411f4175909205d2407c84702e9048e41f8122808f205c0234807902a011a018c8110061200e40780308043201c0104801900200823f5c803004100163f580048fd31fa40024c0d8cda30323f8c2ff0fe12ac63be8ab0912b184c44a4a5f8ef2297a659c77b196532663bd8cbc96e30c245b84b778ef22dda32dc61b0cb5317e3368c5e98730cc464c4319863230e25ebc77b17ad2ede3388bb695271dec5494cd18d322eba667c32511d1087e117821e985312f46144c858dd21902405c14906120f2a041c08310162b4a492cbc90f81020e1968083101631da483c4f309ce1d9a47ec76109d21da2041ca0d1422202c1968083194627ca041c80b065a0dc45058c8501060dbe3cc8a128107184c33680830e1a0e3c1b787c112aa255c49d892711fa241c492862b161a3336229874a990b1e646424ccb871e1f02664cb9712d1245e4938916998f06ac20e86648107202c041866b15a13316196837099872abc5c84cbb857e) (ReplayFast.packedGroup 6 0x794008830b05f20e5c1d089e112d232bc50286810c4b153c31246818b720e5c4f083a107460e941c782a506aa1e8c19a8823128e25044a58875164a2abc47987bf1b4a165c2cc8681030e0b1441e805910322084404807b09ba14e241ec03d0a4a14d2340ca670d022952411c5b9072e27841d089b707460e941aa8bd719321eac2cb888f14ce208c4218dad14aa052c592883d12b223cc2f78c4109a2149403d8538907b20f43df488f8db61b5c5058a110dcb1a5416346af90061abc40f800100b11ab60c382c4814b13e42f7401180220e5c1d080a510ea24c435685530aae1fea356c54f072e0e84312c283136d17861aa88751846060449882a5058235dc1d183a517ae32643d585971b5e1fac40087e3103e217440480590006010441f8841068622444ad87bf16321ffc31240a5928e25545eb85e11b7d00462b586e500220d5415288750582014c6598c23030224c46bb885707460e9435689491282252c48b8889155e23cc24487bf014a36bc3f1834310ba36e440440a58f7e0e5c1d183a1074a0a941aa85971b0a17ac2f4803114aa029467784ff10a221bc4878db71ad512261d183a5054a0d542dd87bd101a29543f48a671ad6122436686210d611ab61aa82a510ea0b040298cb3126235dc611839707460e841d28bd70f56165c6d787e3100a36cc40489190b761ab41a1889112b61efc3ff87130db91ab643a8cb30b2e1f8c40485bb10ba06044208221107e1ffc356852307f21efc4ab84e109f21fee4db89e1141628144f9831b19a1004643a8355054a0b041d0856b111e252c47980110b3203c46de85ea8023223c4a588f312822abc44488751aee0e5c1d183a1074a0044340c5bb1b0a2bcc2cb8cfb0bdd00461aa88751846060449882a5058235dc42b88030062203452a881f108a2144437890f0ff6299c6b580590296165c02085f1107e33bc27f861b051e0044340488f86aa21d46118181054a0b046bb839707460e945eb8c990f56165c6d787e314ce1fac42e8843103e052c02c8041101220fc2dd88410686223c44888f312b62bd2420c6ab04411b962b5888d128e25546da8879106621045eb859706aa1eac64c856b0dca36fe3df83a3074a20f63ff88278f36283a372c3a307420e9415285bb0b7217944018a55107a209c53382330686034c6cd86e49083251c5eb859706aa1eac64c83970ad627844b48841195e28126dec5af0b7236ee4db89691b5628126dac9471b6936e638e82208d5f200c52a881f1ad60164020803f107e1abc1a14db78e2e0a3c340c681038207ba6dac955111a2f5c2cb8c9907460e941528355184635dc6d7818114ce20141a18a5510c616ec11087ff0f7d36ce6118d770302298a420c5b9111a0e5c1d183a5054a21046d68a671aee08cc4388343119e034c6d8c525008614d26d7c2a51aee0b043f5803f107a034a6d6c95511de210c6d68a5490832554477883d106e200c42085bb1b5b2bcc0a585ee955335dc1198aa910e136ae2b08d569b53242440a4adf8b8a2b7a6d3c5c5164e2c626d2c5eb0f7e17a409d84d507da0fbc404824510820e34073814a9b0b16ec6c24da3935a1c344d44da193561c244d64d9f8c32185c3f24d9d946a1c245194d9b808601fa6cccd1d088e2a1a6cbc17b04492b0e43f895305c21f0c0338ac29b2b17546c9c3af007136462b38d789b1f205c47c862c9b1b158468a4d8b9b1215342ea80389b13112401c4cb984ae09840f4407d85c232e4412807c9b0f10143234d8595e617a26c1c55f1a05360638689ea90c3034c43082209aff27a46af86950e1a27ba6bec9ed0e1227ba6bdc32f063625826bcc6990f1132be1978cae9aef0d440c38c229aeb159c6814d738d2a1e2a6b8c34902820f2a6b7c07312b935b616080eb068135ae41c885f04420d0c01f80d29ad3003c2304d678d061902369c6d30a061d2a6b2c14b0bd9358e0c5862e83cb07946b0c797142520ee4ad87f712a6222c4aa8875054a0e5c1a4883a9a9f09745704d2b8c9a0d020f2c99f03ca282268bc7250cc11936448895a83cb19344c28a1303ca2b243df87c3072e2c344f089b7058e316c35387171aba34420f2c1e5159316cc50341e5940e2b240f28c5a8c471e243c682830c460cbc4b889610d0a34cc4b946239abe34cc4d941e583ca345c2b0855f0c4634a618589688c4725541528d170a9e254c6aa888112ae282c4f0896913e634a441f8d250c46283434282c71a5626da694c95911e6254c4458955173e22044ab82a50a52353c5068685058e26dc1d082e11a5233ca68bc7891a2e1e326afc9e90d0a27aa68bca0b13c21a1418d8a0d1a6626da0f2c95b0fee25545cf888110ea0a941cb8349060e202c1e48c2303ca0a240ef8b8105be345c3c4878d125a1a1434a8a4295932b2462d4d178ac225a258ec5050aae17a2564cac90316255460a86151abe15842af896913e619f40078b1d0c5a1b24185887510ae308c1a983511a2d357e56489e103161e243c6866b06362c744db8a111a6635763458a0c9ab7355446b891b8a521fa236fc6df0042246a21ac3f30869203e10e880e9ab31414384874a9aaf022c2a34d558c42354e29388d682eb2424152861b11ae14a42938d510caa1c6c40687e9043a06040ba4d51836606bc52b4d4f8a4e14a430d8717054a19dc5c086530366))) (q (q (ReplayFast.packedGroup 6 0x107e1d183a506aa0a941858dd919662a4c1608d4f10e620040c0805309f61fa420f8dd081e32b8c3e081810236097400dca550e1236b2001c00313090046566887e80073784008800300361f640788d0f13c2281c183883b0d021f0c58388190b5e36ea078c30b1a1e2784078883b0f85006e00d85e10b7216bc6878a071b760bf434088188bc30d543e18953159a2f5c3d5894f14221b0441344898c82191c34c84148037343c00d80f10f8507865878bd681e30c2c1528aa91a1e243a00dc30b054a2aa41aa895512a621d4566888b152635dc5eb87ab06820cfc50881810b2e1b044028daf10c6210a001c39713c20e843ec80030b5e16e400d8dba803b2c3c160401b854a0c2c55485b306aa006c5eb89471292250443a891711122a4c1608d770911006e152830b15521ef42dd85970bc6379c5084003874224c46bd81e112822abc3df8947164a21d400e801b0d5a0e8c1d083a5071e26dc50889690e261c346a787ed103622d469d8059140a14940018551107900760f0894b11e6250455787bf06aa251c43a8889182a17843df839707460e841d2838f136e28444b48b910e26353c401885f1152211469d8a051aca2ea400e80f113e617b42b387430e7e23dc505818b18c917862cc85971a321c4c50841e1872e0e8c1d2835517ae32643d585970b1e284436b86d119de34643f58a0b0e2621143df895512ae25645cf85e117e223cc6da854f1bd21e3c47b87510d0a27cc0f08a0d084e1962498c3a307420e941aa82a506162aa46f289471282252c43a8889114a2abc479893115260b046bb87bf0302014c4db8a1114160c6c5c887130e1a353c68c8a0d1ad6164c3428c891a713796152830b15520e8c1aa8bd70f56165c2c78a110d821b5c68c88050e26218c3df895512a621d44458841952621046f24c098e42109c6048b189bdb148c2994deb850a1b5c3a64de98cd61e3a6f3cd4f1a32376414286d710ee2fc43a7448980a6060424440f180360a9407880e9058a37961a18181044137864c280111bc2284a6f1c68f1609378615287cf0f9628444f0839706920c1c14483c9113a226c44c887511162abc1608c231aee0d043e187c115c603ac0c0811b0b661c546efc7091ad629526eec8b3086124a62b38928977f022c2b08bbe9bb7157c52d4dd986162dac6bb8a669baf0e5c696c3491a5937561cb87c28d5b0a941a886ac9ba71b8431f4aff95fe0d02219c5910865374653387e314aa1f84389848d09c1373e1cb880b8692202a6e6c5510a0a2ea407a85ee9b970e845374dc98a021b0c3a54433819215f2001c059000600f4219853a9b8f12542c04dc58cfe35a26e1c00f08b93706098804e9acb33bc6b2414b829636fe40188449b7b17bc25885ea839b07341774db99116226a21ac00f08be10d42304cb1854a32c26dbc687160932c61a98cb09b6b052c67785ee9b6712e45334db194aa36b642f822096d70a941a98b6a802300444cf4da586ae1eac119833e9adb1c5468d4d4f874a0e8c52a4d4d89f2109422f4d278db6237a67dc2ab1a4d33d61cb848698831f0c1d183a50f5a1ea42f48d8506ae12cc534433d928e2504452857d0af6033c19e84d919ea20fa243c34f050705241e541e5890e15ea008c985188200440f282fd06160a0c5048d0f137625b46a6894f19f50a0e5048c4106160c1c17e82f9002207941d183a5071e0cd43d1894f17ae25044a58aaf11e6281c2d989b713c236942a782829a9b36345114c41930a3104504404191160102620c0111882079269cc5b31b0a17a452a8a670fca12ac293857a988331045038d0f8b1e16cc67dcbd716621f0a620c3a1072e281c4db89e10b1e16cc5eb8947128221d455789310f7e282c16386850d2a34e45064aff822e010c0694af5823a044c05648e38c2619c43184841823236ba020c03f00820d0c46b825b108100460088a0890470a941aa8bd70f5612e4411887301de03dc1a082c110ea2232312c2a506aa2f5c3d584b90c4a21cc07a80f719662bfc05748738b361fac4714625830e35dc11c887303e100460f280110c4a2612421c02b04411a061528355108518962b582a506aa1a0417e8307061626dc4f08969195e28142dc8b0712aa254c43a8b25159a222c5eb8c990f560d042cb888f0fc61fac4008837103e18946d8805901a60b1408b81810a7214d41fc87e88d030a941aa8681136e2064421cc99128e250443a88891ad920662b582a506aa20643e1895512a621d44408acd11160b845eb8341022e165c6d748198ad60a942dc8843121e281456689690ac22b0a340c56b054a20642a78af5160e1f0c3408aa9121d2bd641d8aa713c120662b582a506aa2064554890f0f8625544a9883b182621d4566888b13c224c45eb83410636282c2cb8daf0f16045c08880ad0d32003c4f94aa999322c3c659490f8b7616f415283551086251c4a0887511122abc1608341067e1f040298d4e908716ec2de82a506aa2f5c3d585971046299c4028a551232210c3e0895512a621d44458daf0681210e15283550e3e097438a833f0dba223443a893090470a945544819854a0d5434085b9160e25544a98875164a2b346bb82c117ae326441e85971a1e0162340c96905b615ac6dd8a050b5e32bc3e1883b13c10046008898480f7165c6a640458a7214cc022807a8023) (ReplayFast.packedGroup 6 0x2fc45eb87ab18ca0cfc1a086bd0daa1b443608041096e03bc3f18b9f054a177c05188730cea1c3430f80a6808321d4152835505822a4c0c0817f01de215c2ef87eb100a299c40f886311960884015802f0e2a09fc12c8daf02ea0104335875103de003c28340418c821e243ed89e8803f28440228941155e1efc389870d1722010418583a307420e9425b835501461b444a38c150cf6062c31686170ee2358c43a82a5058a2504452888912922fc452a801f1036230c19e8175096a371a00fcc150cf6062c31686170c32358c43a82a5058a215c52a880d1152367c427805503821abc00f828508161d4c22c81ea808b010417c83a3096e0d541528bd70f56319436a86d10d8201142ca8621100a1f8c38988630f7e37a4051895512a62e7c445861f04420d0c053c0cf0ae61f8430e883e808b0e841aa87ab0da21b0436a8c6517ae01041d183a5096e0be415285df10e603dc0778de901461c343df895512a621d45cf888b058a187c1a180451b61028e18582f90146188a022c1e30302079c18584b7054a177c38987bf12aa254c4ab8b2511162fc41a18751044213ec26888631052236c2ac80450ff5028e3c787db1abd01061d183a506aa0a940208947128221d444488a5155e2a4c1608d770f7e2e440c0871314aa217c110834301d600fc5338d6b0fca164c06681e480830d543d586c10daa2f5c63284b7074224dc1d182a50bbe1cf468c87eb10022014389881f109e218c3df895512a6255c42b8875164a222c54982c10d02060402087e900b2149c246841f107e0fec30e84e103821d143a381ef014e028c29b87fa8e831f6c553473d87460e941528cb101de21dc4388ad911122abc1a187bf0e261d0439e8db1030205bc0f448918b8617041aa82a517ae31942b885930b2a0d04533889114aa256c6ec46218b26165468c423f912225320bac0cf01920162078c985054a2aa411f81750c42292c4f8839706920c1c0784621942218842ae879717ba2812310ca110f9a188452d8aef113627841cb8dac94b7296c3e688bf13c228341cb8dad0e1a2bac44c4bdd854a171c2e285bf13ca0e5c1a483071b5a227444d889910ea222c5578c23058235dc1a08dd90f8206040758dde82eb284c0ba8a1093eb23e419b8a7b150905d60ba855d140a16fc3fcc797140d05d60ba87f912aa305462d8a0b102719ec49d47f9854a1f6c55381750ff229843848c5a8b93204c2e447f9937e27d43ca867b13861c2430a86bf12761fe447c41758fb605d4310c2f90f1905d63ed88bf0b5e2a9c1528bdd12aa254c4ab88810c4205d41d082e119e6019c0da8547143505d63ca8def0fb62a9c4e189b5137227d433f8acb0b82170c34281751381188644085c70b8a16fc6e889f507420b84679852d00ee06c40d6880d0c4220fa5eec7950fb62a9c5ee85bf17d61c2453089b697d7270c50e8a6115961c343428a4097bb37443848a6113eb1e5c4dd423f847e28444f084b7860e12da11fcaa91422284c6f9823f16921e546888955182a283c505893b83162faa11fc7db0f2a37e43cb8955173e220443a895b12ae254c3ca86271be61f6c49d89f5047e28562ae8a04847f2fc444583bf054a2a9c6fa8709047e285469986751a4a186c5c0861f136a26ec6048d5b036637240ba8801019a0e941a98340942b1c2415289fd144e270433f8dc91aaa0e8417e82e119e6188c03581ad16d6298a4fac95512a6255c49d8b9f164a22043ca8df30fb627d41638aa70cd6153c50a8a0d0c3634f45c54a1593fe37445fb8a4093eb0a946fa870913ea0e8417e8d3305c233cc4fe8a2700ee01e46df49f5936a270433f8bba92772fc444088750f2a1f6c15285df0d0a0b1c3c48acb0f16159417c8d77127627d450a8a1d137225ac33f8d550e120e841708cf316d6372403581ad14c524ee15287db0d0a1e2c17c87890aca153c1638b2511021e546f983bf17ba1c2468f89b707420b84679807700f224ec6dfc1b1035a35546df8a569a3f0be468f8dcb12cd2f766e889c317ba25d26fcccdb1be237de34282c69be71f6c2b18d031bde2a9c6f9818b0cf61e546f88b9b12aa305431686bf1beb290469989c29be728e469989be9be31efc5c8870d148137be3ed85631af137b62e985d10071379e5898b9081e303c46d64de5866e1f026f0c8ff102937661d187150f812b5637b8ad49ba31e543cb8a289b7f13ec212848f09c128563cb8a149b6b07c40f68253051d211630d88d69007141c01088cc847f0d440c3828504321b1411f45318d7e18aa25bc3971b5a34d43e1414f96d6003c6bb85c70b8a12dc3e08715100629544228dd9029e140429880ac896f1ef468c85010e9612dc6b440f1913a226c44c887511162abc6bb8c23068203c419f4dad8692351a52dc9e1124e282a2adc55b14b5361e2a884291af7194c3b885329acb1a2c3c74d4f861a33d221ac557086934e66328cb30fc6165c36a87a8996716641ac87ac993300e40e6800c99131034455880098cb0d5c36b87aa9767317c3688bb315192aa6001899e92630c340a483ce921f06d4679461f8c3e06bc32a4283872e0a0a421c4210a652106214845a907705fc6c346218c421fa240cc4211bd91d0e12a81ee829b36fc0a6473f90ea0b02001c00314111ab62b388f68d0320144318355054a21022f0c6d71a31)) (q (ReplayFast.packedGroup 6 0x2a444678d7a9c3f0ca419580149c3b219c4ac4e1b84ee0ef401a87349c331554698491b8a4e246a07dc5890f3e049407d80e28d871dac361848b0d61385e34681c90cc52dfe3bc86d916fd349e3bc8d269c2b1f04571811504ae2952709c6630cc210ec0e8800c9c230a8c17d82de9c1f1c1c4d54e0d921e0b7c17081b500e625ca487ca1b121e273a705c28714d138262df87be9c0f12f42514e05848a0a7a701c0ff01c53806120822487b30dec1ec810105a5108626984209bff0b4c16b8329034937f62dc85e8997306cc65c86549bf701cc0544df98d3e37426fbc5631a0537d62b18bb29be70c746f4c6a10f2107860f08a929bc316fc5c84ddf8f9a37462b187889b8f175c2a34dbf84ce0fba6d7c5211b5d185e20386170c6136c613d83c8966b019c59a4daf8b7e14d26d6c5bf0f85367e29085b10a6935c63e7878a87471a441d14115822604543e14d6b84d20a7a6adc27303ad355613a81d69a7b1dec144835f18d134ce1e487ab1a232b3444d425f84be344268fc17102d20afa688c253079133365ce8536996b00f45314cb18f962bea606c7d715f506c60d88a6898170a245fec5050ea1061e1ad8187057d2fde1ad82bf046a0f225f5c35f07360a8c17d895512b6077e43a88810fee0afc16f81df17cf0d7c1e444258b8a10942994b6985f60e445b44be38e121f025eec6910f1d2f663c687890d360cca16ec1b508520b725d9c7d90d3e1e425d4c70915092bce0ea866895d71c7440443a987520b8408f87c2956b0ea403782e083cf15940f343d385aa0f4c16b449387ea124a449c88705c50da63f5889306d1135633d84d494cb1c1c30d87ee94b709ac14e4395872a35c249dc3a51969236e2d88ba88083171402042f5838e0ebc17a48c387360b7a45bc55d11531f6c5784891841e084c133829e90d7158442fc3310f19210e3868c68906b18343c0860a90530a2448e482388522ef2401c65700e235423d8c6db06c21ec23fdc18d17c51dde37586e900511d4e01280230e011d1e29b87459806195a39ec8b708bd0f160da8073085219dc0078c4d11aa236456c8835110e07bc05683c505c91b961c0838300511abe44387768d030ff422746258aa616dc6764623869e2382310c19f0c8118663bc835f060e062c28045e387360a8c6058a5c805b19ec368828912a6255c5668bf1005a1d4a2e0c67b0c2a1c24315855998b223ec49044d58efa18546f0893a805b1b443bc87ab06c20d8c1a787a90ab212c401684cf09a2135426988730fc6316429088371246248459288c70b020344021853a8ab31eac3d4836306c212c44014501982a21d43168773057d13ee3e28bc918b11386095815c88b312b420544539bc218aa1b2c19f04771bac37482d105aa041c01442378f8206ac5fe418f8ef20d9436d87aa82431b443bc86130cda1c340c787c10f7e048427082370ca622546068905173e12d447d8acd12462a343d5874b01f208ec3f18af3101108de386818f0f8213843df866d0c261b443bc82371246248460a8acd151a18ac3d487ab096a03e411d845285170c5417742378e1a063c3df84db046e1f0427081210cda184c36887790e9620243f688c9116a0a2c31588ff12921ea425885e30a0d0a2e26d83f3095e10c42dc8506831f1c3433686130da21de44aa895312ae30545cf8acd17e22a343158c5f17661ea43d5874d047605a425a825301f2299c402886b10960a2c52e818e846f1c3433686130da21de411b87bf12aa255c60a8bf1199a18aa11bc2370e1a19b430986d10ef2248c490891f182a2b345578a8d0c561ea43d587c10476102407c84e108a7299c22c42378e1a19b430986d10ef21d2c3a6850108a618ac47c88ff155e25243e087a90f56138422c80f9046e299a270c70d0cda1b4412f825518be2f1c3a6448d825a025222cc4db0843048452a441f8a46108429b43a383960c74107433d80a60aa4160425986be0c2443a8c150ef20af415f805700a61dcc153862d0c621b6436d840714c508c63ec86e483d7186c53241e782b603020f2c5c11631078e3928662838305fc54941758b7e28620a7c01b130903c62df898680ab05ac118822080831c4c00fc42517cd006e0788aa9003e2844020801b060e0bf41aa82a50bbe053c4a98dd90f822b8c02a818b0cf61b443d589471282305443a88890c5a0b1419f834102e6185c08d803f14ad053e1aa82a5159a222c5eb87ab18ca22441a086d5019f03bc43940a782fe2f6200dc355054a177c05380cf128e250443a8889155e2a4c6bb833f068237643e081810236006a067c8911045029e2e08ae31662208a020ca11003e177c02085650aba158c694854f072e25a450289f30b7e19fc0078625128e25244a08c1310ea22ec5f88aaf029d028e3ed860880830e5c1d089e10e8226da00fc355054a007c2a785650aba158c50880410f8625544a98875164a2b344458bd70f56319419f83410daa1b0469482a506aa03bc402886310022a4c1608181007e08840158daf0fd215cc502884313e5010669483a1096e24dc0208941155e1efc02ac70d141627844db8a0d0fb637da020c3550f561b0436a8c6517ae24dc39e8040808b02b441a88d8808325a44f988011a3219fc00788ab0e2613ec3df8ab51981007e1aa82a5142212dc00f87c312aa254c4ab8acd1116) (q (ReplayFast.packedGroup 6 0x1bc43b14f43862231827a0c28918d138561888e149da31b04768407f807a01fa79fc34f090e226c5668aac853f08441078243053d3ce679c8f3d8212018279cc061004a040479c4f3b87160094081810b1e7314643054f379876018401181a49e6b090c14e46938d26199a272c4e508953cce00c80be9e630684711864696072c0c2f64f2f84ce0a72575c71f15d53cb602f82d29c2b072c179437786f20ddc0144651835606d474089be81ef0e6c328861d01ed36ce1af889d128e25545f383cb14ba2fe411c8e1501ea36ca795c3c915ee0afa794c7d915cd3c9e2d985210aa62f9268fc31f063a005265ac3111c45138630884e10c1103de1af877b05f60a8c3e0895512a6256c43a8881159a1fdc16f82e117f229745fb82c11a3e03dc25c8cb49e4b074c1774f238d1e35c25ffc71717fe2e02790c28912613c7e1418d351cb12b5e18b877d0c262b5a78ec6631a42199219cc95512a6244c41f83390d65088e11180389e371a1c5974f19875a0bba78bc5bf1c313c5618082ad035a230a789c7790ef6269a1b4c23d06d117ce2f985a48b6314842d88b669c7f185471f4f118492069a787c3090679061e3f28a67054e061a786c19f0c4219142638e229e170e6c4f74f09851207bc42b889d1cf5312e3b5870d0ce6312a783c77b029d3c163eb8ae69e07042c1c54f0199ea3444724447b8d1e11f423d856700293a6617986651d32198a77fcb150e953bf621384f908bd3bee13a81d49df3001c54c8315009224aa77bc55116cd317e3e38ba11cc52e0e3868b8318bd3bd61cd87c6844b09bc1124ef39212255c3868b889de316e45f44eef836a19dc32b4de9865a1f646f44eed8852155470b8c03980614e2775c4eb0802128a774c6910cc52a6e3498a9a9dcf024417b4ee5832e339a771c009012d3ab60968eac9dc31a0c3314edf8d0e198a760c1371d813b761b0828707913b6e13d82109db30a5c1f84ed78ec21d7c14b85130b420dfc3dd4ed5811e0032769c3a105560b9a768cbf10e992f0e5e187a88dc72aa44cc45fd8bfa056437187649d9f2fb45988e489d9b07141074ecb811e03840274ec98aba1512763c8d712a61f22762cbc318353b0e214871711293b062e680389d7f392475ecb311ba93aee38b8e5c9d73074c18d82ee99ab185466a4eb793320aac4cb4b7985f62de275ac9d5031625fa49ec93d12f93ace17d830712f93ac601185ac9d5f276c36889d49d5b01340714eab9336265c4af89991d530c0c1c884869d4f184c7534c178c26305a707c9ad1c1e26a2753c6530ce219b44c94ea5929e2822751c27b04153a8627184bb0a353a7e2d88c269d3b02242a34e9b9b522ef20e3c1c705dd058e0b081630202004c05e4e99826629e2723c275007136664a787a894cb19d4532401b83ba006a1e2c5550789170635f85c080070ad40014cd78606391a60ec6851b31204e3538cd68ff70bfc60e47338d961fea398c77d102516a639880370e6516962d280250b510f1618083c4829f0ad40a74e458e0e3912280c77d0a01178e17d85e29b3336dc6cc4cd78ef2335a49bc77d126d38be30a8e2e830f0c1c0c347b18ef21ec23fdc77d0ff535362a88d4c91bf19c446f4cf987ee33e25c5c61b1715349e3388d2698371de460d4e178ce6208a700c7170f81249e3958e16862f1df449342f5862e0bd222cc3f508b1366e08b8d9a9b2f09b46cb444d89d611320bcc1791c011236026848c965f2cbc01c4e97863e1ab274ac3a119e53a4e003819b18753a462d985ea9d1f304c42b80ad166a07b2746c77b06be2ee617d8bb88d2f1a5c3104beb8ef62faa745c5b30b1e17a2744c2bf057a0aa402c4e87801e0c340f84e8582ee1992741c5b917213a06045831305e539fe61d8e43000e356a73ec695153d356633f8d588843299c2104e7b869e20a273cc39b1cef1fc45954e75864e0b52739c77b06aa1eaa738c39b1c2139be449890c9cdb1a143c74e6b82f20692734c00700c5399e1e583d104aa0a32732c00702ee30ea654c59919512e0e5d087c68c5319f4007830d02920a2428285ef11de23c442b88bb17e207c46b48629170502962dd80a49cc7184c32a4e618ef21b1c30a8b770c5a0d1c0bf82d09cbf05dc0d24e5d8736184c33881b5188e1952492c709124a316272dc58f166639662d98b2a889b10042264e5792aa2cb2676c5b90aa629bc5ce8cec9cab14842df8b669ca7001c0714e51863e1e3a705c2811c15393e342878a9c9b01c42e3853495bf0c5c63048cf919e2abc56f4e4b8cfe2c8e007830d16452d062028b409c930d3c3d544d389a6137c3a54e47873629ba527c689149d3916339861b1c31390e16a80491875390609f85ea83ff0bdc0ff82f09c7f1b1c3164e3d9212255c5c44e3b92422b345ef4e3985fa237271bc52119fe36b2340c4810d02120a567c3ad061e008c71b80fd02020d141f4879d04ca2b3c1684e37861e0b4a71ac34f13612d8633e818b16c2249a719c6a11c630c743c54e2f8d7e1ac2716c9b11a6e2762715c95b0fee0f226adc2f31ab60bc2714c10916ae00240304db987220aac48e8db9067d388e16a82d1020e388a713c37306ea00a2712c2d505a219043228107098e388e12680289c431a445594d7b8f521eb436a83590fc5200e54888cf1af614cc29c87210ee2148c29288029af7) (ReplayFast.packedGroup 6 0x28342148c4b1f6d3f0e13983b70b963f547e1878705e53f6602e804e84130ba43cb82089faf283c50289b713e628344b48eed1421119e4f189df13d6385c4f742e9806a30a47d74209876e028c31d80bd077600dc13b8273185216241048009009a0bcc17484670cd21a642448a991f521e1c3c184c10c113f4e152834906810ba63c3854684130eec01b8c290b121944134827304ee18ec00680fb01c60ff4207841101fe19a416b82090d2a3ea428c883484130edc2a682e90116005c10486951f93284c7dfc99f1e0e27327dac9ed1c0227aa7d3caa91e273c4c7d34eb59d6a2662317c62f1f6327ec51d898d145e356451e4ec38d8e3b0a7d5c30f12553e9e51f877d135d3e5604884430019119e2338f8c9f273efc6ea4f8d87fa112a579c04d012d1d9652487171489028e3cf80a28b0f1a4457943d5836a07aa051c79701463f3c7e5838907aa04bc2c38935007213d434f868f0b510f561c4838f080a19ac7ca80a30712162409b83bb077a02f418d85af1ede3f3c1c784050cd6106c01c80270baa173427983d514263e443e1869112aa254c0d28c15159a3e9c49f834705a21b8a1eac31b1ede0e3c33587d90d421a2c3b281a507aa0b445548f8d13b919460258faa814709cc13b80331f960e3c3cb86691fa619441d784050cd63e4c0514f9197363e42051cf6f1f9e3f2c1c484050cd6162449a84730d4615147dc8ce501463df65098f7d02423dfa328c3b71f9609cc13b866917361e5c7b78fcf07120e3c202866b1f6211cc3518fd70b5e3ed43e18953159a14c47e4893f0ca20d1c0bf8b868a6328fc5248531149524fe49f87aa9f8700cc01b8fc30a92176a7ebc5891fae1824305878301f601341794fd78fbe284c57c8fac9f6319ac20287971ede0edc7e5827304ee19a45cd803307120e3c3528935063a162417985af1faa172c7da87c312aa2e7c7d88f8a9fab00cc01b8fc30a7e176a7e9c7971ede09dc1348fcf017a1a7c350876508361f643eb8783004e3f340d282d11fa32aa44e64935882e106c00489349f9f11c4260841a9f9b0094013838a9f97119c1fe84169f9324fc78987c312aa254c60a8acd0c561eac4f4835f134d0b765218993140227144bb82dd143d3bb60398eec9f8f14f42254fc5851227a27e1c3af05d21f7c3c64fc18efa18c27dfcd351a9d3ef674789549f0724fc7c18a3e9c7f1de471f40bd8f3e02f27ddc5af1ede3ee65cd8ce50f86255460a8fb18c5624fc7c1ca490d7e292a672c98d147228ec4df8e010b832e8469b426f948629042e089ea8353283c4db89e11416284450689850e12397205ec0bd1f621a6405e8fb108ce11cc005840508320e247d7802504de009c00380e30b121e6c0d4465197360e3c1d78fb8835316bc01c827702fe001c1c7866b0f2e33947b78b9b1f760edc351869f03520c9457887db07ae176c7c182d300c2194431888f91be32abc6f846519476263451c865117fd3eee13b8ce5071e0ebc5cd87971ede16bc0bf866b0d3e3ee67da863113aa28ec51f89e9147a3ede3608ebe9f6b23e47d9caaf0f853dbe7b78a129f63002c20b84150c7612f4137c26f1f5f04dc097858884df00e457e826f02f93eb67898aa913aa275c09089da9f5703f40714fa98cd61a5434d8f791f521dec55489cb139e275c4ec89d313b610a47798b8a9f5326a44d089a5135a3bcc1144f8d9e262aa44cc8eb51f192c7e1528b1e9f4f24fc739897f1ac627527cbce17178e30f2114c9a9134226ac70b899c817b002c7cb863b045212642444063817a02fc08080629f3b186c32a4f99941e186c50642299f2e18ec3cf8037006a002c1de8f990d2a12240138f9d0b5e1e6c114817d035619ac7d2ca0f1f472ffc5064fa186ee3e7e18782d09f3b00d400580070f3616242d480e3004a1054233847109e93e6e23984670a893e6631d803700161e6c34381d1082a05f401382289f2f1e7c01a800b000e0e3c202866b08320e2420b802501c63e5634f868f0f361e5c2c48f93973616bc7c8ca13127e3dbc3e18955182a3e3e3158a0a9f1b3e345cd8c15173e3e2c3bc86309f1b25543e14f89982a2e7c7c58b9b1e263e227c5ca3b143228e44fd842917153e2631888131356062c4c84f8794761c5c51c4f7994063de45254f8586520b4244ac93f1486291c51e8a1f1eea1c5c3bc88949f07290c5238993147a271438b81b518bd3e0651085b9146d3dc67b88a189eff28c42dc8a1a9efb287c2dc8a349ef710a450e4f799442292451b8a451de6385a7bbca4317fe291a7baca43085228025cdcb9b1476186c51c4f738e12234a7b8c5b9145d3dbe3bc8a0a9edb28144b4855314113dae4da89c51386270461e89bc9ed329744f04f6788de3d962608414871b0094013838c8183030463a80189ec7062c18381ec823f04fc2f5811f01591c6e0d9871b0ca93a6e30d8e9a9d9b00a41bb8f2c832b06547664f61811e15327afc689032f065c5434b4197e222f43a58b4108b5344e344866281930324689469388821a4a7aec38908f93d6e3608d3c8ab31cc435f85589eb30d54739823f847e0d027a7cf4f0d613d5e223800c9eab0d7c1e54f5381260ec417b4f51801e33027a7c405090a100a7a6c0910a99364e1d88d929e971cac01c4f498ece1d7c123829a9e8f2b6445e81ef08be09ec27b87669e8b))))) (q (q (q (ReplayFast.packedGroup 6 0x3dbc150879b0b523f8c7b585af1f762c4c8194f6b969a409c3054f5b804e0c5414588a911eb397c7e682d082fb1e5c0be4829a03e31544aa895b0fee2104521898f13d620a44e0484191762e7c58d88f517162e044208f75143d21065cf88bb108241c40da8429130d2f365e68bde9ddb3c1c4d689a912f6257c4cb81b50e1a0c141d08ba514c10b765008a1f135a25dc2aa82dc9abf26a44bd899b11c2265a676c97f13ae276c4cc89c913b21c347ad4ce3860a33b2244c9ed13862904470899082fb18ec05184890f3605f4270c69506333d6434d8ec0853b1e0c18f84e082fb130401380250d323f745ab869b0d0a1a5431d86270cd6338c19282d105aa0c646af878102fa018402585890b5e0a7445b8fe520663dac7f1429d9dda15a20bec05b016a0fbc14e826504ce05f40064eed9f4a413432885890b5e3f5a6afc8a91fc6357c77685af20663f947b5c95512ae2e7c5f88af307423daa776cfc30a8d357e4548fe3003241cc030804b0b1216bc8198fe51dda255c1d08bf11ed50c6619283191cfd338e012866b1f9a41b416b82d100b6012c17c8783062a1e1c27085890b5e3f8c669895512ae256c5cf8bf10fee2c6c5798f6b20ca338c67a8d5f1a6e2602839c32516720f946109051017d3e962b288a886330a2c18c81ab1f4216bc7d24eed9396275c77689daa0e327fc1ea89829ddb273c4b189b11dda27626a0cd41140941be47089b6a0db0b5c168832b00c13af675e8adaa0d72b6c5988beca0d31c345f64c33836a30ca824cff320922662833c7ad0f5230dc36089db15b627ba815cdd51b021efa7f1cfe3174240aa832c9d9149228cc4f689911a9e25d2831cd3b1cfd41863e190210e2e415282fc6c1189d4176360874ca067336c81989d8a0b727645c089d6a0b3276c0a789aca0af27640a789aa809b0134006505593ae0e5c4f55051826a4142829cb8913a541460968588a09b173c8268588a09f41043df50339722276a1e9d03317da0f4c4e9504d824a18326c0cd8113dd412e18882d09ef70a246dc48f5948227fc67e8f7b08b50d0e50e8b9712e908e63a882390e95096e4b4898511ea2782110c3430682096c110504986be2722420c9b5137a26e42828840a08f24247775045939e26e44f18391121d21064da884113813bde5068a0514123bdc4f95043a08627325e8ca0d136e2f444c2504386aa267a7e2cfc513194106820870d138a2c344ed504193ae2c344e0503f81c2003281ec6d11ce533564f5902513e204844f74b139626335281dc9c9073626c281cc64d067d40de2a4903580920032819c9e31712279a75bc65105ad30ae6158eb6a06328745199021160d40be1d089b6a05b27741d089c699ab40a41d08cd4a05727745228a49138e1c5c5304cd599aa2752814d029137d335666a89d8a053270c6758cbca04f10641c480270b1203ec27a8125000e00e40ec822b04f13ad64ea89d91d6a1854318502593aa0e5c4f4502393ba0e5c4f8502193b20e5c4f64eab9d562692051c79f0145407e80f870d0e12290280fca430e2e291a80ec32505a5406e31588ff11f62524490874d1496306c5235019943a16e45195017944226bc4e387fb12f140560998038a013270c36089c49ff71c1c69e40a38f36028a1e9cb89139d028e051858307a5147e2cf802887a7147c31d80a3098a3fec004840f0f2e4024342869b1f92162c1c7900507a60edc18a900b1cfe0d1c6d59011a022404e4f98a11140a28342148c4aa02340443d68a12a0232504807caaf200f401c507500d97ae26b45ef89aaa0170b5c168831300c1402634a851e87a70f4c1bb806106460b42803ce0114194016084810b05ad0ef601a83bca0072c5461e5001939e01cc4b14fff845226b27feca49140628845228e1714953fee28f863b014613142444ff9855629927fbc34f13c1147e3cd851e9feb2aa47d689dc9fe70d541a7899a9fe3013c0064fef93aa2b6c4f44fed86ee0b4a7f5c7df15f10ef601b83bc85d33e0c174451f8f2e147a7f4c7cf154d3f9e3e78cae84df263c1378a388a3f101405184c508363dbc2c5866b0d3e1a3c5098f83071e2e6c3d4894712823054557862b1f0e1f02174c8fb159a1ea429842099c4e0b5a051c79b0f3e028a05ecba11c01028e3cb8209014618ec05e866b0a3e1a54342869b0d320ba47f38fc89f7f3d645548fbf13b93f9e2d7838f064a0b441bb8411001a0f4c02d8fe50b963f5a7f2c7c312aa255c5cf8bf11fc63dac5078a0d1a6e26127f1ca49138e291469b89949fc3283c6318a1085d30ba41de80371852162432883d31f913d66509877b133d3b064cf814f139938b61528f589b2b15342a2856109192bce4eb8e2d12fd147e10483af05d2028c31d80bd0d0a1a6c34c81d71fba147c6ca8af31d823ea2579c31b15320b4473f82d507ae02c468a451f8d0a1a6c0eb86950b520c6c34c863b0b12194416a851f1f521f6c553856515e60bca28fc58900723e542ae8d5b1d5a1504012851f09e93f7e4ee814f135d3f7625e83ff08293e562a38f950a893f6e4eb870d13b53f0e75685889f433e8418784bd05aa19442c4490f9372243c4c34b1b946a28c451989bd07aa262a104c797041216bc17483bb006e028c1c786950d0a1a6458d8fc31f6e284a7eac9cf1e0e26827dbca0f139a27844f98a11140a) (ReplayFast.packedGroup 6 0x5f420783fd001218ec23885ad0f360a74414831906ee41b214ec59f200a0a72414c58b1f9241b41a3901113c20e5c4e645ad9d9215142d687870212042c16c829c8ffb261c50d8a1d137206d47ce4651941214144f9462f97be283a30cc985036a26da2c3c6131641160e342868f083511c62c180a288cf26145078a0b13c209be2ac899e83ff2eec2148c02835330944cf40fb8d2a1a7c20d40d98c32251a051c0a30352002400583ff07fa1e6c3cb826f0b121e7c23380fb01b23dbc0ff86a30d1e3e6c2d48ff50a62038c019884083ff10143358935006a00cc8288a130e6a2afc238869103fe1ff4298cf7d1ee111c633586a51ee62b742c340d987fa0ffc00484050cd618ec20786850d36104414e8eb720f20364828906d157e2b741a38d411052273207dc79f0b1203ec41a8471098214647e780350c761a6c75b8fc881c7038c3288e03004637fa233c3ff00161e7c2c4800901f60ff4202866b0d2a1a7c350868b126a106c7e7803301b2414401381d7157e069417b838908ce3f348368df088cf19ac34a869f0d421a2c3ec846720da0d1c7b78ec31fc5119e1c683ed0f0e41f21c4c7d720990cde504825b142109be3cf8ce90b5e06a43cd83fd0016002405184050cd60cdc01b803304de176c2338f6f0a6211cc351868f0a9218bc0458ff515f21f7c18d838900460184495462f9f7218bc7f14531880a19ac20d85310d223ad43feca131ede3e44317cb13205114c601380251ede19ac35281a50a623f348368f5a8a63284c7c18eb90a620c94317903288cf19ac31d840f0d0a1a6c208829d112a119c270c31520c5119e8198955173e2bcc66f8fe4853b1a6c7df426f866e16bc1ff800b001210142e58467053a11cc351868f0b962e6c7b785af0cd6138466d826f203e40a44aa8ce5173e1ff414544e18fb613844548530853b3dbc7e78f83080a19ac20d829d0d222c6c4aa902896372e6c6b1429d804e1a940d280250cd62c6c7e6906d053a14c43c38f24963719ac75c85311eee22a2233c337001218ec207841108cd138618d8aa71ab6159472b4467806e146434d80190b9616bc3358685006640a44aa895b173e1fdc7fe84e108ce2c6c65e828b0356416c1cb8fb6997b3ddc3358af319be0d3c65e87830bfe3dd265ec611167204ec4a283ca96373ff47ac8fff029e33b2270c4e1112b0ddc19282d08a633c4c7c18b1a866f16bc202866b1f1e3eec7ea8fa914263dbc42086a30d222e6c80f9029112a14c44e690651f22254c19b8913150a282a420c66b1f52284c0058009108232f434781d705163eb265ecf6f080a284c7c1841b1ee600940138315034a402c31783470f56251c60a8a0f172232f451e4fd58baa175c01c4fa980161a6c34281d7081e21041458fa89ee73c4c7c18aa91faa415c82c89cb1ee6274a7ddc4f30e693e3e2e685cf00713e2e3838a0e88cf119c4f64eb5863a071a420c3fd0016161c202866b2052255460a88411f063dbc5cd8f8e908319ac202840f1a8221045064d63982a2e7c3158f8a99cb3e0c4aa8953182a2b346b18a3f19ca28f26b1cd63197a26aa672ca3b134e3e844f44cdb9ede09bc7dd8ce519b604847854d63997a358c4c84ce98f2e06a41ff879b0f3e41ec34f86a10d161a542d7800b0012028c202866b19d23dbc20d8025004e3f340d2906d20c22aa44aa8c151d693e2655489dc99d31a2c350869f0d2a10143ec841b20fa1e1c67482f105de414429f81d7006e176a674c787004e06940128f6f0cd63f8c674906d18760d1c2b08ec39f123b0c7b54f8993b2204c4ea4ce9804a16bc1c68f8907da1584674507d9ede2bc47e84f899ede3e244aa87bf1d863e1a83dc7970f361a2c2e5869f0d2a10143358f6f14163b0e7618a0ea0f30ddc75b82d705a2036419180609d6f380c75b5077955e41825b7c9b716de25a2830d0610f7d41d64cf907383162612838c7c320e22e447854ec3942628144f98ec3141941c64f68b2b138506a63cf81a897e72fcc3df5065948227fc50e8a33148e407c7798b208a632e6c80f87bf12aa254c60a8acd127e14c2814d01f0f7d409e4e1839b13d93f2e5c8870919353bc64ff8a471de228ca785cf0b13893ec64f5839b13813e861af8c6299cb26fc4f4839b19c93dde3c385651875204e4098a5316ed3aee506898513c2283c75d89b69eeb308461d41a98f2e06a27adcaa920ae41644ea897f1332272438485588c5f25544a98957182a2b345f8862f02fe0b441a387ab0ef23ec272bd051012d37c67898fe315523e244e989c91362395c4e74ab1806e2ac2671c2ab19c5336e5228a3f149626544f889c70e1a39725a6c12113a92c6e58d9032853b3c4c345879b1f061a44335829d19a62c6e82b8955182a3ad465e8417829e269a14ec29d1e4906a60d4817d082e1a8c34f84199ede3b020d4c17d082e1a3c351869f08e610645a680a30cd63d6c20284a9004e3dbc0d483890f363e0c5cd8fe3203e37c449f87a9139a282c07c83570c5623e45578a9119b61f0458d85bb1a313dae4df83a119c937c64a38941182a2e7c557902914c22bca1c4c32507123dbc56e828b20a206ac72f8fa105a216bc1a3879b14263ddc49f8df1128106a63ef8af90f3606a27adc17d082e1a3c351869f08e63f2c7e780a30cd63d6c23988a89eb7101420c8f5b004e)) (q (ReplayFast.packedGroup 6 0x292a2e0c0330762134e0eb828a893f188c4e64471941e27cc5048f971409055e50981570f36406c34d8699046e19ac2388489a03e134c45b8ec9083a127c24486c1177a24245cf8957124631547d4448989122762269d01f093e283c4e686c1203e26dc3288c4e893f291c4c989c50b822102238c15720361a6c34c8237062a36ac7dc8e930342356c04884711b560c5445b855d1f2a3cec79c82d288e3406c34c89f30cd608dc80d86990d361e6c18a8157203e28446d58e931ab602440068fb903420b6c29580fb08e21dac50489cd141e26146dd865115e6003c2ab89e1074a107424f44718cd608dc80d86990d361e6c18a8157142236ac7498d5b012200347dc81a101f6283c36084710f561ea41a3858b139a0b4c03080fd0b121134812849f862a15142018781093e126c6c9802906ee3ac41f643a58e7a194a0abca130f36406c34d8699046e19ac2b584d302ae41644f989cd203e28442ef8c6f20c628743fe8ba10749055e6a08a11203e41640ab861b0d8227cc7fa8de51409134e4f9905b1422407c63784d30ed61db480989cd141e28141c783971de210a414589e100ce06ac454854f0e8d134e8328a04874b1efc3e08dd909a60e942e45065939a418e5078de58c36385c4828909159a244c4ab8c631bca1aca82dcd411422055c4f986c1203e28244698a049de32a6456e81ab071e02f40f54157a0ca28743b88ef081830cac2b2805f02ae030282ccfe52025414e5cf8b25141228142dc8d869f730c547dc5051a06a24aa826c243048a0b5a817c56315f13bfe77f87a89053261441489e0a04b283c4c289e10e0e20a2311ca11130a26dc31189e0a03708dc7304b4d969a276a730ce61141540662dc8f929be327cc5028613085226144db861912d20aac777830514e62dba674cc4d00e60c146f888d890f321c418b48038aca3452296c985133e278418b8307072e33a207ac865108d02a63098985133e41d44b482a506aa0c2c46e8c2303c2223c36c887110f221cc40188171066015c07a852d015140462aa8968a01705dc00642378f3608da594c42916513ffe34f89f31412184c3508985140a26dc2148b3d17423bba64cc2ab136d28566c98c98846f283411b87d914293ff6818871707a53fd64e78b211212255c8294237941a1a5411b8fec9f7336ac73f4a158d2a3fb211bca130d2a3dbc50a86a10cd627345078a0b130a3edc5548325177624144a98d37170208dc4db4cd59736282450289cd13e6282c7db85b9171230244a98cd51f7128565068695142a3fb27f7c9470f553fb67b78a1313c227345078a0b1f6e1b1c7674a15941a3fb450a8fed0d2a1a8450288b71426237e4e68a0f136e282c4c2899f0d8e237a50aca15154d3fb635086950d3e19ac5068fed142627cc5cd8fb71642241447d831b141e282c71f817f20ea3e9473f4fed9f9e3f9681789cc9f9f2e6c7b78fb713e62c844868909110e255c3e489cd136e186415582e70a5a20527dccb9b164224244ab90069f6f1c5c5074f7393c227cc4db8f7313093ece5cf86589f5b2204537423f85560d3c7248391047d3ea64eb89db13b21c1c4ed897f172a27227cec4ed09493e6e5218f9193de271461989929eff29044f689c3186626427beca33029225d27bbca1b0e0e287a61bca0b141a1c1c7174c25849203fc0144861872229ba128c3c9079609440888860896b12d46124489986e1222298c4f109da14c266cc61b19b102fe0948133017d3abe7f787a90f5a3abc368834f13dd3dd61908fec9ee710a47adcc3314e63bba7a0c9cd0c3233cc4db4e39941a18645b748df85560d5471c46cb8d96237a798ca0d140a161c4f94f0b85560d02768c9cd1416283c3638e4913c13b367f987aa810b02140064e0192122fc43888e6304a61d32451c8a31c013b0e5d088969d730e746774eb789ee1d4275aca4b13e241a44ee4eb18202040c1694e6b92c6259456d89789cc328440908a129caf0a9440b45fd85261c9c2fe4df1910e0b9237ac6f506fa1eea66ac8fb159a2dfc529cdf119a9063e3998a53031d380e2cb86d90f5137c636d83570f55358e08d85c88bdb232c2f64ce990ea36ca672c721085e194a2f6ca550a1205042f64cbd9a4e294c65e4cdb89a2194a66accb31a3132f636d83610f5506ce0d987231cc5309625c862a980709047354bbb91f62b347304b33831638fa58dc98d175626fa589c06705e511c638b894712822e7c55782371f390ce64a9833908e12bce5f682891da2255a55fcd9305e129c60138f30912b32d47e6904a822f0aac7e98b79022e010c538484193b629844e24835922e255a414c34f1e8108ee31c823a90271c344e047438c3a194a269c4d309b6248c5cf8b8a895f1fb446684ae8c6f014c6a845ad86aa0a9419f450b83661d0a257c45d08be12bc285459d828629a207dc63701f5160e3e187bf1e161c347d845318806003228fcaaf1f663dfc700901888e72ccc3e04471959a318a191c3231d99106e2ce851e87832024434828e85d31c5c602417d804e3ac2051c0a3098a160c07dc79708e2028c262817d08363e6c35180fb08e61014335879f0f36162c7b783c117360ba44a990290a6222a476043c19f062e6c80f82e912a61f04811902519aa408480d83c1102505f63cb817c853b16e4502417d8d36028c26280fb0f3e) (ReplayFast.packedGroup 6 0x283c4db85050ce6417a3b2c5c70b2e14240ab878f0ac233442a7879b200627745228a3713e225e4501876502922fb44aa888121063c347dc8e8f1329420e52290792103271c6198994a007055c284859719a2171c3cd878f0ac2005c6954e8f82fe19dc186800f1d1d34ae4e68a0d141227844b48a0f1f6e0d3c1cb8bed0292228c4ad830d0fee26141e6882f833e20ba2e3ca1302ae14242e385970f161f647ac8cd1139a2834504899f13e60d543cd8a11141e400c7f045c78b2e055c3c78561142627345068a0913c2267c4b48ff302920c243cd83971146283a2cbc1570b2e171c69590478fb62b1a674c9cd141a28144b489b71fca27cc4c2861900e610a47698ce911061dc48234d2b9426055c28485970b8e34ac19cc32520fa28345048a05142216e438687bf12aa2c9482989f306721db484089b7058e3a5c7b6853500ce2b046ad83d7033e412a840c6ad20ff28147b68cc886732834508870d140a28242dc87bf12a6244c56689cd1a721e6c5078f990d821acc10e833916f714945bd507d8336389283dd0530d5a27ca829c70d0ce6414a695c1570b2e2a7c2e3ca13140a267c4e6859702ae14242e382c70fb608c47ac8355141a282450885b90e1a1efc4a98acd17131e6c7f045c79eb2165c5c485c714251fee506899f136e28447f289690e1a1fec5d187c08b8f1e6c50289cd02ae17163c98c2b141a267c4db8fe5141e3edc4b483550ff60bfc43f888115de222c4228955067a2a4c2d685230f9205ac10d85c50b8e295a5c4ca131a561e6c4e68a05141a3d64504899f1422283c7db8b8906aa2cc4631505994c226f23feca1b143e261c33a87fc9c6328244cf89b71fca25a459e8ba30ff534ae4e685970fb23d640ab899f15a2000a2cbc597142529c62b28ffc8b2f165c28481571c6234ac82c831510c239443c7828d0ac6180c2c48fdd0f3629c4640863ea0b327344f085090b2e38c4695905920ef1e6c83b5059a0b2283424f856315c934ae0ab87d71a561e6c4e68f7390c241e45068f73140941e60cf83291c4941962b2832b0f2138c64e689e11c621e6c8324e518aca3942832cf5920ed383e4d68e0f20ca26aa83bca0d1422283c7db90658d823b3a718c5970a12055c3eb8d2b1c62341c719878b0f120be42a78a05141a27844e68f591fe627cc4cf8969130a0e5c6d984290cee003c43a88bb08ba33746114e3182ae38c45024ffd86621e427b9cf991ee53e567fa830312bd38c63eb87890aca27844e6899f136e337c4b48073153934ae3eb8dd08b2f284c50689cd02ae165c71887df10c2419469585089c6327340ab850920ca165c3cd873b0ad634ac18a878f005f35045048a0513c227cc1a783970b723ff4594907712a61db43ba894111d6222c659807b1b4a00ba695cd41141228144f98cdf1a561db4594459782ae3d644e68aa90b2e1f7c7188f5920ca273428481571a55165e4e681570e763d642b58aa9205e0cc43c782339fe63d645048a0513c2267c7ca83970b7216642cb802f160e3afc1198953111616b2695ca09140a27847ca85b90b1634ac75f80c30d7a16247ee863ea0d30cc43c550658a12055c83290690ace37c2834ca09139a121c79d83151e1941964e68f5902ae2aa481785671b09418e4a08aaf1ff940be5048a0513c2267c812c969072e373c69a8b06a0370cac356501986621ab2243ccdf136e27844b48303141228144f089b712d2121c7d4c87d0a5914262848a129be30cac3c74a9d85560bec54e47938fb615943c94861862a1e2a296c2ab06062182284cc250a123dbc80c8a0d0a5a0c6c192832d0f36237a296c9cd0a5a1f5c0ab87888a5b282c2ef85630aba15946f88315063a14b26f8c56b1f5124463eb87910aba15942b18017203628346f88a0a815324444f98a05085202a24a1c2990422084c0bb8f11034e0fc41258942a0370a64108821302ee076c13a82730ece181c1f750198a12055c3eb878a9feb0bec17f89649f53283450589e112d2337c4db89f3140a184c1a782ab060619bc537887f11f62b344458b7f15b6033e6d280cf068124de505899f142224dc4c24f9793c2337c7cb89b6984b39845064509941a14247304b79907e36ca57fcfa913992a766d988cd91022de239fc73f1b6521be15588d710fe335a284ca0d153a3fb2146c04b05a60b547e68c24805f0084466880510de1f8c41b89e1140a16e46ea895b0fee256447989531116255459283970a9e2bfc22885671e7625a40ee81490bde0f34284802f05192bfe50289f31dee10a43ba8aff0a7134ae4db89e119be0aac596834f1a552a767fa8a9d065a379254ec15715393fd60ab8a9e8097012c07e80609b0b0cc43c7493b99f625f212bc14919be2274477895505060f3c6c285f1127631541a5834d04ae13fc5344fed8f363fb27cacf9513993ea65098cdf130a25a44f08f4110fa353a7cbc303090d3e565098a0513c216e475e4f3b9426261450289692032278279ccb4714153cae55489d69bcb3e9c4e641578f2e055a6d5c0911ab536a61a487f09a2b34d46e74c6f8ace34525a6c77d133d243e3e6902e82af055c506482985123caa3fec7fd14e6243a18cc2fd0616258211bcc6f1051055e11b81570632406a420cda91641045e1c881168e7b061412846239e2628447ef8b4d02423c1c4d345c98e1a))) (q (q (ReplayFast.packedGroup 6 0xba46fc2a307360bec5bc48958d3e322a3eeca051412278450989b7165a2cc45fc47678ac61a643c845fd8bfa195e50687971cc117f650680fd0b9e17343cb85fc8bf30c943ed87411b260bbc2fc8dbf007117f617383250fb600e414985fd0e82364c2fc83ee8bfb282c4f9866f140a3f9448886a11f9e33a400c85fd0aca3082067c0cf139914be18088c285cf1a7c32b40cf933e14bc3cb8a0d05ce03f42d78767205625545cf87dd062a19245028a11019e27ca3eec76701fa16bc815895511021f723fdc69b0c411f765098a9d093e15943dcc69b15651d9e07e85cd0fae1a5432b879b1ee5195e3eb85630a2a1e4470f86808c93158c47b452f941a1e5c7f64339855634020fdc19f20fa076e109820f04ce076a017c0a9005e07ec173c79b1f3107ee506899f0f2e07ec50987971cc2192419c41fb939a1f643cb8a1303f608c41638f6f0cd61a7c3cd8cd483f703f42d78fe5136e1f0c4aa8b2503f63bdc7fe907e83f703f42d78fe50f8625545cf8881136e0aac502865714161a543cd81fb141e186432d852f05cd195e2d78fe50f8625545cf8881136e0aac5028fff03f6261430c867105ce14bc32b4727920a3bba324c66b0d321e6c82d8f78805f283401789cc8b8b26041ea89b2886f0ca4651412b972e2e74296402f8152267c3cb89e101fa16bc6ea8955142600bc3ef8a111cc2414c4f9869910c21ee4243402f81fa15ac21b8a0b0f361a5439d8a13141204ac18a878f005e1ab479d8d2b033e11d444a864882571cec50989e10b5e37544aa8881090e26dc1958c33130a04ac0178c74886f189c7f64155865a31c207bc0f7118502a650680a91399033e38680ce81531e5c05440cf8ce62c82054c0fd02aa17342e785af056a033c01c8a13140a1f6c7ac80a91cc23b0434d82c70f261fea054ca050ad602a450582310d2a1e6c2e240a985261f6c313843701521e4c0ad832f0aca1a841f78019075e3082054c6270fb6177c00b80a90d42176a054c9f3140a40440548ce88bb70cb43ee8de8886f0a4c3ed869f0ac610dc3c88de90e4e0c6c46f40cf8bbe15ac15a8f59054a278450983491d7a0e5c75f8dd50972254c566888b019d07ee3ec832d0532241c2ed813703f508ce3b38c350ec1055650680fd046605542d789cd14221c343df8953159a1e5c15a8f5914260d545c44155939a0ad40aa8e309ffb0cbc2b38bb282ab0cbc3cb8f590fb22aa414c86a1120e176c09b81549c630ad43cb8e309f8f2cc45864e319eb21f645028e311c662aa2095c56700261a8c27385db026a04ac61c4fb9861225827dac33106e13e562b4878c846708cc6b04f5f8f961a848344233939a08cc3bd907713c13d3e261851a846727343cd873b0ef60ad4554902f06621dec3d190631da20ad4554856b046631d20aac15507dd095e1df825694a71de452947ff8e3e1ffa6bdcc651af52bce3848af2924b1afc49246298aae18a26d5c0071b5532f63bc8cbc8b0f19bc2c343d58cea0f52567c375159d250e35185671ff91f763ee89429e130c3c8414b298aa22ca26d3c3011e1110be2178da6942b0c3c50a4e018cda38025b0c77d16c1006e15a801a8bfb17fc2fe41b38ce206ca783c00b1ebd1c6e30d871a9daf1f7476b4d8b83a6362a2d8c5510b61381e0e98d888fa70efc7ca46f58fa61bd25a2c30f168912b62778fc6892712b424943ff87fe381a0dbca670fc629543f08711036e1952707c39d0e461f1a67ac5b918fd19361cb8bed0c9a3f4a3dcc32b20f5190e3dc86430dc933b662a8c9592aa31264408a9d940a27844b4852d136d23364f0899f1d663d022cbc5610f1d145e81789cc89131da447e851681fb1e5c07e4157992a281207ec1570b2e03f4764855d159610743c4878f0a8e1f5c17c806709120c54194879b203e233462a8955110233ec4db48cd93ae27244ed89b112fe0e6c0da8675189112262cb815701fa15743c787890fae2b2c7ac8489063a1e6c7ef8a11119a275c4bf867519d923367838e0f133512262cb80fd0aba151c03381570f121f5c3c78acb0f3630ac7ac82f9119a0cc47ef8a1120ae122436089c91332178c4d848cd9eb223344ee8a4513e226bc8118979138e36a475a48cd985612244e4899913b626c44ec86c10bc5122680f8a9d18aa383c7678955119a402207ec0fd09120cb41928afe990329cc69b4aff9eb23f4254eccdf13663ed43b2cba319f5171e56d8d1119e9122624480fd062a0ca419582f9141a2bfc504448981fa171c3c284888b8f055c3cd80fd05f2165c3c485611426142650689cd141227844b48a0f1fe60e5c0a488a28913284c07e85971eb2151c0338489063a3f42244c9cd13c2267c4db8fe5153903f62cb850902ae1e3c668878b0ac2005c2e3907d0eca1f643cd8489148a292c5018a490ce63d3c8418ef11f7236ac2a0800d034203f431f8c8108053d3e8018fe2891328343cd8a090b2e14240ab878b0eca1f642e3907d0f1e158466880170a9e407c24490831ab628046d58541001a3d3c50840fd9fba10441bb802905a603f408485889e9f25a44f98a0f1f32261432886c1187a248c49088bb12263d3c6b45083833e412c82fc3e3042512263c587d90f1e1584668801720061224500ca010cee19cc4c94a01940219d44c15003a0fa067c109820f0522076a747c9f31422) (ReplayFast.packedGroup 6 0x20d635888350f81424e5028a0913c22cb44db5091887e11ea52cc44514b1423e19681c90522082a846c7cf15a532863e98ca0a117269c15189be8fbb1f744cf50898cca198413a87349f731a440e486649e571c245074ca187362e92593c5b9164d2de63c7846b04212c9e5938b7894e3328450545fd8cca391c33045f988962a0c00644eb89da13ac33045cd8cc613c433242e78fa63ee20e3c7d70d4229c207ec31d038d033e01780a90b961e7c07e40a9805e17e43cf80a901fa033c4cf85cd0fb60c943cb82e70ece17f479550878c361aca842c67517290bd65228a4b13e226544e38a4905ea2e841ea5083947e292c4f88995124a2922840c1b5174933fe1518cfea0ff1c345d245f9805e17e43cf80a9019e267c73e85fd1399176e3eb86a10bb629c400b4c8f991e1f0a820c6010f113efe1af899e8bc7055c2f14fb38496069a7bec07312c93dae3508a969843002c6a545f9805e1e7c05480fd019e17342e7899f0bf230842fe87971e5727544eb89db02422772610c02f0152033c4cf80fd0b9e308400b8fc919d130863c9832f02b61594610869b00313a3e16980291bcb04041f84c778aca217c352878895ff2e544c24a6b8cae29ac31f462f8c5e284250ad01f0f81195e322824b0c7d0bd680f8b3a85270a8c17d801c81f70cc463a402f805e0dc407d8f290cae0dc401780fb1e521e7c07e85d50b5e1e5c79540fb8f361e7c07e85af06e203ec3cb8ab905ea0a4c6f28a9f0cd631da2c2cf6b13a90a4e1b880fb005e1f64657879f01fa175c2ea831b05250bd61b880fb15721e5c3cf8e7d15fd03ee32b879f0f361e5c07d901f141a28245098e8f139903ee1b88797005e1e7c07e85d70baa0c6c17a8dab1f7e28547be853f0a861e3c2c280fb08050bd618d8c750a7e0bd401c4f2b8abe334470f869906360c941968f5914223cac55480150e1a413c4bf89b108fe25540da8675083a3eca639c2ff17490a4e01c8293075e31ca75ccb9f175539867db8a0c98ef28347308a0e8993132437f4bf7984a2ae619687d918ed1cf66118bf71fa61cf419f450981160c7c75c8d3a86e31e7c07e85af0a120dc45068cd312aa22047f289e1130a26dc1808f408dc7277484089f086e314241b88797005e1e7c07e85af20f2334c4ad87f7141225a45098f97139914261b885090f2e00bc3cf80fd0bae17542d786e30f362ae48308f6f1f13254c5668ed114252ae618a869520fa1e3c29f8d5a8dc71a84559853f15711426017879f01fa16bc1b885090f2e3d6482090791f122aa437189e112fe26c45f58cd2a0f31a8480150419412410466945098f3e03f42d78371005e41fc0d4879b210614247c490791da114263508508a10741fc3cf8371119a06a47e8507f805e1e7c1b886950f2e3d643cd85091fa141ee2608a088a13400c509850913c225a4184899ea0f32504557849f141941de75d8a0aa0d31da43af826b053531f6006809518f9418e7b787ab20ab283c3638a0a9fc72b3456148cd8f9638ca311cf5912d2284c4cf835f0fe113064f9855712d1127e63f8a0e86e30dc4311849f119a1e7c07e85af0f8e25544ad88810fee3e6c82d8fe2893f0dc44668623005e1e7c07e85af0f8e25544ad88810fee3e6c7f1849f19a20be44e68cdf1e8111fe240847f0982146a24fc79f06e2233407e85af0c461f1c4ad87f7093e3f8e51889eb20aa263c7908972893f1e7c311837113fa1e5c3cd849f1fc53e6e7cd89daa0b73f9450586191705414e1958596919b00bc2b088cd16721e5c3ef48cd8c461e7c1b880fd0b5e1f1c4aa8881141a3f9446643718f3e188c01783710abe2b9481180fd0b5e28243e3904192b61fdc7f289e112d2267c40589cc8f8f4104629903b0f8d408e35190038662165a1b8c7970f3e03f42d786232006005c61287df0d363f241b882f91426160c4aa895312b621d456687f71d56273454980a71ed1400e3ef8fb518493fb64f08969060626da7e4c69b065207ea680cd0113d935e64f08b6d133d188e3cf802f0f2e1f7c8018fc90abe2be45068d790c453f263cf80fd0b5e00bc7e485610f363fb27e4d0030f2e1f7c3cf8af91f91400e3cb87df1d4e30927ffc39f19dd3df67be8a989fdb27845048a11141a283c4b4865113e605242ab8f3a95732ae47becafd15b9280618f859693fb2804521898f0cfe27f2753c31d06e10246048800c9a0328cc7be8cfd0bdd0ece80f8d0112aa255c5cf8bf11d4e27ac7e78a40838f0ecc0e340bd817a2e2a7e7ca43131e1afc62c4f7985f60c044bd4b6d85f62db27b9c9bf13861afc4e24f3b8bde2c0463f4d019a023ec46808c7f204d3bd613582109d732bf41794ba5974a1f0200ec01d0f59398630c8bfe9c630cbc2b44e1f865e1ab2705c19f1f09374e5dd89529b7f0abc3f44d8593c2282c5088a0f1a5724944c24d01a03e1f1a1dac3b5011a2b72040c05b0102013a66ac6ef0df9328e01280230dfd11c65068a1108e2284a64fc02303422a22645c69b20f131c634c8c9e97fb19cc5fe4b899a823a5c7b6439987320a041e747438a0a1d0a5bcc5b91de91d0e7058750885b10b43a147498d2a374a07bc2a305f603dc46f43d1861205242f7874907a20f3c1ad835d073e3ae2488c985060e26dc30c82a311850db61b6874a828b05142f549078ace1a8c6c2402f8f3e)) (q (ReplayFast.packedGroup 6 0x25a206fc32b215a058486140db8fae1f2c05c868b001a322c64f8a9f01b600cc06f80d50a7a0204099808d03aa198c392822706ea433a06fc0db006600d43e580b90d1600346458c9f0de200a431f8413097a112c68b866503aa0ed454787a081b702e43458c8b193e2a7c06e80df01b61bc4014863f08263e3462280370535037e33185cd1e950376341872921a1036e345800d00ba00943e580b91916197c06f83150656075404d803704e2013c06d80dd09461e8437086ba81bf197c02e80250f96322c3458c9f153e39b41698e2701fe3c0c02780df20362cbc04d82731e49037e22584ad006e13ac2c4829b0f421b8462240b98d1600345a180df017217f401c90971c8e11042fd827102ca1af437686f10dc21bbc02e84a516aa08cc12b87850a820b4c07f804e84af1a2c5aa805d0882381c0d59053153e359417c8dc100ce12342a183750f4221442c589b713c20e6c172887f11022b344e68e91140625e451b84c104ad3a461a787ae86eb0dd41a24dc1809e151c06e85d896ab1f5c2ae878882cb1d8c3b087d71a9102e63458b431916327c54f8033011e0a6c05c81650a7a36dc6a48f4481bf1a2c0068a9f0cc61994382872b1b12023c54c81650a7a1bc45aa80de8a7b03547ec41658ba615742a340df8d1618fc2208b4320a6322c64f8a9f1a9241a43e580df1b82359206fc08f0f0a14f420a802502ca04e406f828c96ab023c829838f076e04dc3cc879f0a8e153c2ae90f314121f044ac88f313c2281c4b481491d2102e6047865f03aa02e47b040878d1618fc39587290c42327c1fe840f082200e433280190052075458b83151d62021c87c8b55012602e609b8adc810f021c05c4151810e054405cc05f017143e62078568951f02340708add009e3ebc02e8a8ea18b30b43aa86209b83359c5a1819b059a00346e085fd0072110439585fb218937060478dc10a8d43de3508ab2a1eb229c45788090042137411c50a596560e6c852895496db2db44de502198aa40ec3e04b6d932e25844d98dcf1361279e4d289e7137a0e6c5b64d9f97fe408462f480b9a6a202a677c0730aa6367a1eecbbf07ba34ea459c1a1005120f63e581bf09121eec3c5824304060f7c14d45e7801605dc78e45758c7e1e043dd44d183962a6a0a2c5910289011e28284d10bce2c942c8858d150a33640b7822f07ee15d4533880119de22cc3f48431107a011a879cea5142511b623680188e7f0d7c39f50f18d221e2a175c0b105160bac49550ef9bf617a25accb9517923152439c9b9139e08fc4f148518b122d6406e8039039e0032252c4eb094916761e483cb04fa1672426cb09149e0ec453c447d8876103c23e46fd80522b5437e468783920a4410845b783e6199225acc6103963a621c9c27d072624c215bc8fb1c7e06143998acd0c2a306c5bb84b5056e0d9c46b8801123621ca291c6870c7d06fe215863f006e09ac0df875e885718fc47e8769037f11bc6a44031837e213442887e50062148c2db842b0a6540e681c8c5283bf0d7c3bd839b17f236cc0ef894ca1db0c241cd8cd721d722046d950e98baa14f48444a6f936627a44b282ab14dd439e7fa82dea1cb068432050e38d121882870cff31331340e2a78d031a8124de49b89cca1bf284c4e689b7142226141a78e7b1a221eba86ec6911719436e85690ce846f284411b8a12a1b33dbc5098a11141637ec4f986791dfd29be4f189ed14de18543574ccd940a27344db8157199a2a72737ce6f175530a6566888b1da230a2341c6830cc135e66bc89b69a37337c86a47118e22346a86bc17b03a9435650489e1133e202c4b442418482089a731c2870d8a1d3268dc1bb1cc501d66778750808f01d4023470b8e16346a689c1cb1a250a1636282850e99434e0e285cc95172a2c4b44f5d93a628dc4de8a3313ce28bc363823e8e8737243a14ea19d423d721a5c34b14cd434634285fc9e671e0479950cf939a43362438a12a1972574095897c9bf719445084823940a28444f98823141929f653e8a7e951705241818dfa892711645458492a193292430a8a3ea18f1d8c132c26502f1161e50b8587145d43166a487629dbb31946888edca187006405c4c29a18626ba053cecd014e2a4a193c3271e1929ae2758c290c7e328c53550c393ba3f4c4f84fa9880219824edca4b13b627ba77ac1cb053d3aa6183895c85270d7c14943c58c260f1251ac0391c8e3bd24edc977138a28d450f89db1f523aa2860cc2b128e253443a87f721823aaa737cbc718150f167378775078943061af82be803b1dec00e50bf9cde10a43b88c4c9cdf10a40da830500e639bc77750bd889617f285dca871a96068c0138414a173072c18e90b79d32318285ac7cd0f111436510852d12f107f62e6843f0a1a07f2859c4eb080217f2858c69103960c74774866514f2318279bcf37125542be35e863f1f0518a64f0898513e6282c3148968a15b0cac49450ab86522de20b0ceb102c142a67e283c8a14f1f6416350a591022db2718ce310f15428e5ae8038978b2f143df50a193e20e6c4e344ef89de13cc33045fb84d6099c33145f58bea17ec3c4427184da09c43314f2b9e56284284fc4491d912dbe5b78a0483fb158c24081fd0f1d42764f389bd1c22269284dc32f1251426630a87091069425e2fe8afd14f2198a84ac2770e69) (q (ReplayFast.packedGroup 6 0x6264f089b712d2273478f8a06821f054435e86f3186a039c1198f490e0a27844db8985139a281c507803914c20aac2c68615021e255c41a8ba50312123c0d8407d81320934658854f0f2e1a2c8298087153e27845048969029226dc03e8a06849b026404e824d14261a2c54f89e10d16414c4b4868b20a6021c87980511ede26dc0a4868b1416281c2d98e591cb6256436388f3141e17ac68b8441098101f62d98be11cb1010e021807c84a327844b48fed0b8e2732126c68b153e1e7c04e80510132414c4e68a130212278444d834f159a08fe3cd906282133e5c4b44099810e2824502868b153e02643cf808714461e6408489e1136e2cb44b48953159a2554592808721e6014406f868b215a3504299841d1a2e284c113ca0b1836283a084c0990f3e1e6404390f30d162a7c06f8a23013a278404f8f6d029217ac4758aaf02122cac4dc4109813e3db45ed89b6813b021c5044099810e01443458a9f013a026485681090f2e08264b48a231eda273450289e1025626da084c68b153e0144043809d21b6026204ec151130a037c3cb8a091426037c2b589cd136e1dd43b689e1140a424c505834f060214942dc895512a6256c75f8ebd2072220444587f70d8e1b6c2cc8f1504a20d0204cc08700a21a2c54f809906562dd45028d4114123dbc0a885b9160e25544a98b25159a14cc20e8d17136e3b44864833913b90266043868b153e15a465890ce810f1a2c54f87d720ca2d544308b8d0f12153c043800b169e107404c87990f2e027204cc68b16aa1f5c4308b8d010e002c5a7841d0f12153c8328a9f01321e6c3ce809d81be333204cc0510d161f5c4308b5520ca2a7c04c879f139a284c7fb8a0f14162a740088b76813301443eb868b20ca2d544308b8d0f12021c005809900122a7c4db809d0e0a198c0ea85fb12061d843808753049a41b204ec54f02110266043868b0fae21845c6800b169e11148328b55001202643c5878900a22a7c16482cd034a413412587610ed21c1439587250bea180430380390f7602743cf854f136e04264f0839b020102761db81390186027206bc9b31c6a271a04ec9e1142626dc4e6834f01ad021e34587d70f12158c5c68b55153e02740438e850d161f5c4308b8d153e2d543c48563169e027622584e5006e0272043c68b0fae2e344308087169d04064db8a0502ae281c6d78aa10f81037e6358a0481af035c4a9902081af2b344458c57044d021e3458d170fae1e2c17c8789171a21845aa906500a22a7c00380990cc2199438287291c8e06ac0bd80d701be3dbc04385cf0f3e0edc08082d7068e3f342528209018604240a8ccdf207504260a881091366271c76789b08213042443f8acd11163c2c113c9d513ba2ddc4ec415182a204244408955204108262e785890c0a04e20a8cceb138d0426679900105c904060258061020204e2043c68b0fae2a7c8328b8d0f16001c06f8b5510c20be43d08109009601841ba838f140e021c3e48955110226dc0ab82e482130b5c10483730211037e06f82d707021b94084c51320d1037e16580dd80c204243dd40d78e0a1a2c3eb87890a9e21845aa906500a22a7c3ab80d70f321e5c37985a302a618342d789e1136e28144b489cd055631ac5f240d78d7a001c3a9906d068e09341c5879f1ede284c3d58941155e02e63e087bf00be021e2df8a0480bf26ec1cd89e480a31a2c02f800b0336359c04386830eaa1e240288563150d014604386830d16017c005819b1ace1d540288ae7150d01463458a9f010e017c0cd8d670dda19940bd80dd0dde41f4195831500a22a22043c0b90fae021a05cc68b00be066c322800b0f121194543409d8e523d22043c05f0336359c37786ed0d1641f4195831515122d740058a9f0eaa3b840bd8c1d150e3c6c028ca091eda433c3cf820901ae43cc511805106ea0e3c3e1895512b2304c47989b713c22a2c139405f8d1602e4004823f0fae017c58b83152172021c68e8ee11c26111c1fe844503a615a400c863f007205443784087847e1f5c05c8755010d017e05c809d088e02e404e83fd047e1a2c3e5841d07121f5c54f805f1aca0cac06f879f219d037e6a08256813b1a2c34190c5044d017e11f87d70d1602e41c4856900122a7c5f7863f0de21d5402f8ee103aa00cc04e80de8713103c21d8bef044d09ce4b58a17175a278a11fc0b90d162e3443082270f160ff4322863f0de21bb41648749088a100421d841d0f12153c5a88b37193e15a411f86630e561d5c01c838904e6281a1c4c59f071109ce382856b0f42035c621838f140a16fc2908aa4847f02e43458b8d10c2089c21d8b370f122d442b4878b07fa191431f86f10dda1af416482cd083a0be42a78a9f0356075411986010c0e0434061823f0f3e095e5028a070b7e14842998b2512aa278459589b6847f28144db8257111a25548108cd30f7a27346798c57110a219411f853700e625941a78978847f1db44f0823f1425095e44089cd01b7337c67940b98d16322c05c80db10c21e2411382730ac6095a139c4e5089608cc0ea85cc84af1a2c0068c8b01b62184113878b05f21e2459b80b9193e2a7c2b48cd50052119421f84690c8a0b2411980391e921c1429e8067026632344db83d312aa220467d89cc846717ec5a5422793f21a0a0b2c95911e617ac4f080ff8292) (ReplayFast.packedGroup 6 0x342a080cf0806121435c84bf094e00dc0eb82ef071e28347cc8fb7106a283a250c3151ab600cc09984d2875f15843c38e930d0a033c3c08dab1cfe17046ad800d034218ec2a08403092e0ebc1458f2f07dd125e758815e875f0eb46c983af0942125c79a87a10dca3a3a558c79b1dd61aea30ec61d1aa528d614f80331469088e01c81cf04461cbc13c4703839e339c33145d3888e17462a285d10947152425185448497174c2a381270c15069612581a486cb25b429f896a86431e743cd8691158e1f6c54483210dd23dbc87986910d7a42e45038a13139a28244db87a90b663f1a190cab115120c84168836504961c0a558ca890d7a0de43bb879b1ede1a4456383d71e860dac1a383210f1e153c3ed8abd0abe089c5584ac98b662822560ca2f0b662892558d0f31ede284c3d58ab112952af65118a130f56250455789cd161a26da558c8f3154b43bc50445b7840a16da298cf570cc214c48444a8b817e2bf21deca8b077a0fac14881f3151f198c2e68734877b04a41de909695170fc41f681f31c36198a544c69114ff1f3c5634a7d86421a4482f8ac68023036c0088e4894f333c443e80da946f0cbc2b0879093f3159460644b189623062104c0df041126c64eb89eb138214b44b949518cf62612189c3131a7524ae5ce8dae92071bb434b48f582ee075234ecdad154236ba193c69d064d0576689815d0396293c53c813305e51aa62c787710ed62b3446387a90d5215ea131c7bf04c61f0a446c68b0d22053a439c5050b1e3bfa428c52110810ba62df82e8907738244dc445d8cfe2b6445e8b99198e11723dec9b301ae054471590208eb30c943abc7db0f211d564c8831d13851d4e2ae90b48e530ad40d48349057e41d4505471980ce35e2380cf3114151bc63e6875920811ad67c58a108d030c9455b465f862a0b4a307ca07142226dc0ab870d0a7d18264aa8b251ded139e273847e8c0f1de43688c9688db3a1c41d8d688403414c2b081611d02022c100846d0a9517f62d98dd48bcf2c6439084db0cb1173e3b982a705521fa46a8880d0e4619522d5c7072109168e34486648287050c733459f836a1f045d289550ee63ae22ccc7c11a6a2f9a2adc2a515ad14fe6d785bf1a7d14f629085bf17d114de15190ec8a4b1a8455e45018ef60e6c17d82a30e7d13962df8ba6821f043c3c644df86520262256c4291de6225a087c78f0d421f7a084c10b0b55029e22086610cca156c13a8dec8103192c4e688750a5626dc34280a70102414c3ef8d8321ba27cc50984c113c228440848fed12d222840a48dfb130a23cc052867f021d029e4e68f59014e400c55440a79eb2273450981091fda267c44d8acd014d128e2a181350bf9123e192828b158207441ba407d8132020418a807c82c30cac5df8d3b02520582246c6912171117e2208bb11bc613a484443d39a3a3bec332415d949e111c0e586890b9a344c773800d07723b945a941058d0200d427386090c1e04140ae43cd863a31d21dac48f0e321ac20aac7db0ac605521c4c70d0ce615441c085b90ee22fa21c0ce3d16410dce3bd85011fdd0bae68e84471b6e1a1460e817703ea42ea128c7a3049b02641948315049902663458a9f00a2021c0408d6516ea0bac5048f6f0132414c2af801704a10d2e1a6834a84a3278450989cd04a225a456d8397069e171c0a4894d061a1fdc4c283cd03963b6a04cc08701320a7614e8a0885d70264043879f044f2b24504409980a22dd47b7868b1aca153c0408087153e026450489e1142628148298969029217ac4768acd15b6089c097c79d139902665ba8a130d162a7c02880871aca0264504852b025e25045578b07071e424c56e8c6105d504be3458a9f00a202045ba8f6f025e2734165cebd13c104be04080510f3a089a04cc08714121a2c54f89e10d162a7c0438d650a9e02644db808116ea35942a78a13025e03fc2f5412f80a22dd47b7808111d62abc4768acd0f5a2c1c1a3838f05a231841458add02ee0dd204cca0913c20b2c4b4408181320c545ba868b010e014454f8373217243cc3cf8315162e0e0405882f315ba02040e9812f07750e068568b170ac20c5416a85e712550206879879f062a162c1798add03a6074461f83bb0b1202043cd8485001a100433087051426283c7b78a0b14fa3b421b9c08701320c545ba90f30f3e1a2c58b8051153e12d41c083730a7e175c6c582f287031a2c043858b01320c545ba90f30f3e2a7c14684b500a216243cd84eb07020bcc0e88f370012129401388f487030c54028868b06ea428c0e8813305150dd649580491e6d0dce18a8ab1187e0a2c56e81d120a200244a84099810e01443458a9f01320ca45ba837320063dbc87989b70f3e27341ba83811f8e0b921c0ca0b21e61e7c4e6856b1ede14ac2c585af051a16243cd8485141e3b4430a86c71292253448b87f714fe1ad408484df0436358c7ae437581320ca45ba8a1286e702641948b75142602641948b750d16021c879879f153e01447b7909312a62b34172c79b1da10b2e596825792aa2204592809c84671de450e86c710e5043e00781491826220445d80ad1e2a117c6b4843500d60fcc67b409d994e335a04cc58b010e01443458a9f013a026412690530f2e2dd465887cb0f321e5450582f90abe2d0c08787bb068e06220d8c8bb1ad1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3dbc7ac851b0d0a17d482389e08beb19fc1868289069e0e5c3f98b228a3719fc0678a0d140e1c3426e8a05116e27845918a7717d910463ca8f591ede382c4c282d10c8e191418a83250d7a1a144f08c9116b106c600580a301ce28444f987951eb23dbc70589850cfe25a40078a1307fa06c41688315064a26dc4f08da70c32283434283d283631e6c5038fdd080a039c508879513e6261433f8969001e3dbc7ac863d0c7606c41e98d1d162e2184382854f0aba1f6c50289e11c120c3422e895683631e6c50389f30f2a3dbc5098f59141a104438685f503623b2450240e78f2a3dbc7ac86e10d2e021c34a87d710c22d543ce8ce881471e547b78a131eb2016c50480a30342067c014898501ce0144067851d140e25a43ce8e7d139a27841b6c5b31f25039e073805b0f2a3d647b780a3034200a40cf8a090a3a146c34c868509820db228dc7951eb2016c7b780a3034200a428e80e70336067c504879d139a02041698eb100ba146c260836d1cda1e2c2b48f5707a634743ef872d14b6364c1f4436d930a28444f9867f1bf61e5450980cf141a129c386836c8a371e547b78f59033600340cf801512d22614504805b081e11f466880cf141a075c50384878c3226dc18289b712d21dbc5028b6f173a33ba23ec47d0876146c2748d1c81cf016c3ca8f591ede028c50986bd0f4a039c3ce81a10052066c31f851d1422067c4c289cd16421054006805d05a60c5419289b713c2121c4708a0d08820f4a590c969080a2844504879b081e27cc6fd84c111e319fc4788d6881cf1e54509805b1eb23dbc05181a10052067c4c287790cd61a6434280cf1bf627cc50886d501ce1b5c01088af141214744b484c1001e3304478c8bd11e2129a28ec32b1e59028e50487951ede284c7ac8b1d0a3a1e7435e87a50c82191c05182d105f20c54192832b03112c763708d2e8a3b1e7428e89cc96071a6c0fd8c750c8a11d400b45a5952a27ca28ec7951ede3d641688081862a0c9450989e1069e26dc19a8a1114120ca4195898521be0cdc24388e1113a020450644e193c227341cb90ad12d23c844c283290cce317454e44bd8f3e2732254c99f13c20e5c5f6895b0fee375c86a9019130912165e58bec84a7302c5e48bec82971a44801411193e619dc3e587cf0f9a1c045088dfb13c20a243868bf280b71e5402d40e98d321bf202dcf6f0dd2016c20986990c7d016e7b78f590dd21fec4c2805b019e281c506876d0ed627cc33b8485190a1a5450884a9141243cc6fd870d0b661efc6048b0312aa254c4ab8959173e231c5f888f30caa15f46058bfd163a094c0748111029512a67b7805b1eb21ba43fd8485190a1a5450889f3141a261433b8f59019e281c3b5870d09ba281445b89e109521f044aa8b9f0caa06ac30c83151d0239fa254cf59071e0e6c27089b6890b3dbc02d8a0d097a1a54508870d1ede12f434a8a110c763d640cd817f00b6283437487fb130a27cc33b80cf140e1e744e684dd140a121428e88b713c20e5c625841d080612a228ec5a50996147401b84e902f305e435d448580b628340678a0713e63dbc7ac86e90ff6261433b84bd0d2a284426e8a050f3a066c0bf876d090a127422684a9141243cc2d9857b1c3a1efa254ca13139a009c01288b70aba0e2c4f0903705a60d3c1cb8289095113763b58b211742382225ecf6f1eb2016c3748a130c7e2d7c25e8411941a1fec4c289f30cee033c503879d139a10440d88a0520a625a426e854f0aba28242d98f930f7e27844ac8e7d0bc323cc25344dd8ede1e3c58b82f9064a337c4db845b8c322e920d8c76d0ed610a42df81b1180910463ce87050e1a1aec8638a108363153c6f8901080b71e547ac8f6f0dd21a143fd863f0c8226142028413082205fc0cd800d08b6014450889f30cfe1a14509879b0f3a281c4e6805b13c20d3c1448397095239b43c581b10fbd12a617c832b079225a444e88571d0d06c62ae8565140a25a46d68a771d0d016e0288a1113e619fc3428325158e39b416987db0a9e016c32884a712d206c4477445b8f2a3dbc7ac86e90ff626140288a110d0a18fc20989f30cfe10143208a1309521db41a382c91cda1e2c2a7879b0f3a281c4e68fcd0fb628248798651094e16cc47788ed11d622ec56688c7155e116c3d784330f7e1f0c26e85e096bb19442f7468d83961a3485b4b5380163c72287c78f0f1a1a7c3ef42658ebe1d8428783ff04ca1aea2e6c5cd0cca3c747c68c209623002c003900b0cba1902100c31f1a763a045888200969f1f344014b4b8d0a38c445f4b198ac61f7a387c66d0e1e336c3a546af85561abc6794afd8f822cc47664ad799fe2caa564c32f156d2a8e01a8037077511b6144867f18321af4236444f97a616c20b1c56700261a8c0318c390012058c01a844f08fd199e04c90ad0d4638547a181cb1c8604cc0ce83bb1ad609dc85586668e031f3456441f78d221a840fb8795019e15942958cad1fad07de2b283290a9e1c0472181f715451c06348852b0d36033c350866b15ba0e3c3ca901f195a1f244aa8b9f0e012a8e2958691019e037c350828b15320e3c0338795195a14d480f8aa2957b317400b47878e1a382235cc6a3158917064798b1c89a716cc5e144bf81be3bda253ca09140e37ec74541d78c7e1af418a907d033e12846ad8b17012e) (ReplayFast.packedGroup 6 0x4c4c28a110cea016c35a80cf140e283c088870111ee1a645c88d1f12ae12045f88eb680eb28340098985007a284433a805b141e2e7c38d8b2513c20a2435a80cf140e1db42a7810514121f7c2d9811117223f2c2b3855f12ae25643628969140a2fc447981451c9a01d201ec013019e281c506805b141e1dbc01e87cb0fb21f5c7ac8f6f1f6e278450490f30d2a16cc63f895512b2220447980bd162e0c542a7907d0bd6356c0a4806712d214fc8298a04817b26144db86190a5d028e2df87c8807b00f40098985141a016c507878d0f120be433586951ede06a418a8799064a26dc30c89cd1a6e29cc06d403d819e281c506805b141e039c2ae8a090b6600f4484895718fd00f6073855d1412033c503811d017a16cc0098985014627cc2b08969001e283433b854f00b6283c5c58b81084e108c0d581ef12aa256c60987f7040e27841868149015a02bc033803d153235443cc899f072a2732103c0bd04620b1c18d81a91b562d141bd8f531e7a1eec24b875d07e107be02d849e823b004c4c28a0d014627cc33b805b141e26dc69b8013130a039c2b08969136e0c145068619014627cc007855d141219dc2a7873b0ede242c48687f510b6221c77e81ef03da29b41718255046a047446183c081cf1dac02d8a0f019e281c2a78a050026261450680a313e619dc3b6842905d102f67ac8f6f0d2a2182051c013019e281c50685630ace157c34f8a09014621841638f59205e0d72051c969090e2612009c0131ede06a405186a10f962e32051c0e7002606a41948a0b141a033c02d8a1114e219b4103854f017a31742b380a2840f004c0d4804706521e32073c01303523dbc4668047086e2be45068a0b142219b402d8a71017b27cc02d8a0d0d6a28440678a07141e1374502855d141237ec2d98bf481032f245c84047941a282c508866d00b629c435a8f6f0f3227340678a07141e1dbc3b687cf0f9a1c044f0902b1412367c7e58397090a25544a98281017a231c4898a85008e2d92009c0cf140e283402d8a0f0eda1dac0098ea7079a039c50886b5020a282404080830f9e27347ac8a1321e6067c36085b3209634241a389410f5d04162a785630aba27cc29e8a048103278402d8a0d01ce1ad45088013079a153c753831d019e281c5078a0901021c045c8895912b623cc3fb8105040e2ffc0d58265140a14fc0338b8e84cb282434d80cf140e283466890031bf609944b44207933e19cc1e889f31d2e25a2082c31d0d363c32040c013063a1a6c04040e780263a9c18e869b0f9602067868f588027039c55c808100263d6407387cb12862b9c37689b70d36033c50389e106b6158c28a87670ed2081c082435b92d228143b78f271411039e0098f5901022844073835b00b6283435a84a906bb1e644e6435b8d36377a073ca0d019e0cb43e78def18ba31c47b680a38c1e2812040c0131eb21a6c506805b141e27cc04080a3140a039c3a98a0909820b64193c7cf19890b664f08a0d12d2033c5038a091bf609960a485b31e75039e506801313e602047ac89b7133e25a417f80a3140a1a6c0678a0700b6283c3b787cb16aa2ae45ec8a0913c23edc2a785b3029232841cd90a51e7606ec451806f09f213fc1ad835d14d1028e4b489f31eb226dc02d8a0f0eda14ac2149011189a23544848e1714222ae43cc8ccc8103004c7ac89b70d3628341988597140a10a434d83310b2e281402d876d18ea35c47af854f0aca278435a8b271411004e4db869b065207ec0cf8c750026005c04080b705b1004e194819f0d3607ec0098b0281031a6c00b80810dca1bdc3fd4081a0a628144f980cf140e283402d8a0f0102071c50485b1154233d2040d053140a27cc506805b141e284435a84711c2e1e4c48489e112ae2cea02dc7951eb23dbc645808113e6016c3ca8f590146389c4e683771ede2614073868500a209944db831510c238940bf8a1113c2284c3ef85f51ca225a2132c7951eb2016c051837714263dbc0738051142226144f08e27139a1dbc1808e7b113a22644408aaf185e06ac5fd870517d906c61fe83d281cf033c5038a0d130a02044f987951eb2016c051837713c2389c4e683471ede284c07381b114221a545aa905314120db44b441b1872e19dc3b78c4b0e1a108c5f6895512a6255c5cf888b17e2187c1a090851bd61b5406440e7810227cc4c28a0d0cee28140678a07141a02044f987951eb2016c051837713c2389c4e68f6f0eda0e5c26e8b2920261c1450486e10e921a543eb82651639020602d87951eb23dbc05183771c4e273407389850d322784509901b12d206c4504808119a21e2c3ef8051019e288c7c9408180b61e547ac80a31c4e27347b782c9163a190435e808083631e547ac805b01460ddc4f08f6f1c4e27340738985203625a418686991426158c58b878902a226dc3eb8a11051239ec28e841081cf0ca43fd819f196a0c9c62e86492199028e3ca8f6f1eb2028c0d880e70ac61ee44c2851b025d14764db876f0c3241fa28dc0a30362039c2b187951eb23dbc34c875913c2284c1a78b17066a26dc7f687890fae284447082891cf610465068a79113206ac5578bfb0e0a40820d8c7951ede3d6402d832b0a3a22cc16840e78f3a273405180e7142227cc3ca8f591ede382c4c2867f12d2016c28d817f082206c420a451b9426)) (q (ReplayFast.packedGroup 6 0x27cc6a086510082373429985ef083a05043328743035619fc4c28a4f1ce226da03aca0500de1e8c034895b0fee2564479895717e2254c4898955110200f44f0805b141e1c24009876f0eda1dac15a879900f627343e68a090b7213844f98d410ca201046e685ef02821d0c33c867f141621244c287ed21c6086c35e86b280df01a44ab8bf112aa2c94440803d13c2016c50787090e76004c3b78f5914263dbc360868500de281403a809d12d2335c4db83151e1a19244c289f30cfe2e5204ec32b0aca39b203dcb3710c225a466b89b680eb28144f08a090fbe16e459b88611a0625a404e89b680df004c7b7868500b6283c50986c11eb201a44ab8bf1007a1cec037855d0abe28243ef89f31ab22e344c2406f9eb2004c7b7868520a6016c5078a130d8201a44ab8bf112aa220401e89e10e121dbc5598b17130a26dc7f68b95118619fc0d585a480d300f44f0805b141e1c240098bed17221f044e6839b0f3e26dc50385bf0b662814504855d0f323d647b78685162d00f6009805b141e1c2401e8a0500de1a140348e8314121f6c56382c71eb21e5c3cc8a071fca028a034c01300de1a1401e8a050e760efc02d8a0f12b223cc03a909b065e1e4c6a08d711412284c2dc84a700d212f203ac955164a004c0378685007a281403a8f590f9e1e5c45f82c7140e153c4db81571b5d01d64b4895312262554592801300de1a1401e8a0500b6283c384864b0eda1dac1928ac71cda35c43ed854f142628242b486c10b72114435986b10a662e5c29a89b700ce01b45858cf9043a2732037c03d140a016c507870900261db47b78a0b035229c43e78799064a2a245638af1139a3c8c4c2866b0a9e27cc0238a090f2e159450389690b7e003c03587c912aa254c45d8b2512262df421285351c9a2a14036821d0436295a035c38f091e3f92023ce831792356201ec05b141e1cec3848013007a3dbc0d48a710f9e1e6445b8bb51512360c4e68a09130a27cc3288b491ab2313c48f89b7155e332c247403d8a56016c5078709077e004c32586851596282401e8f5914260c9482986c119a225a400b84c113e61944023879f139a01a42de85bb00d6248c48f88bb155e29846ec89b70fda057445a89850cfe10d2035c7091ab21d3c417898480d319444f986c114121c2439d876b1722254c4ab895912262fc447986b31ab21d3c552807b043608bc654404794121cec50384a70b66330c475403d80261a145658a090c4e016c50787090ede1f3c3cb8d7115a6360c65782c7140e0be44c289f30ca225a426089b70b6619fc5c8895512a6255c4ac88811176244c5f88b4111e62ad46b486c30e16051487a8cbe802701d403480e7141228340098985007a284433a80cf140e016c50785b317fe186418d806b19a2157c0d4804715f101ae02d8a0d007a1ad45078013130a28440738a090cea033c50385b31722255c5f8828517fe18640d58a0500d61f3c0238f5917122a64033853e80d7016c50785b3172225545cf876b19ca10b44a989130d8625644798b250eda2a9c637854f12d214fc0a28e4d00da06da034c07501ce282401e80cf140e016c4f980691422283450787cf142630f42d9891f155e40a2034ca0d019e281c009803d1422016c35a807501ce2824328806b13e6261433a8a0f0f161e34352854f0c4e01bc5de81eb0e36187c4118427084606ac30c8caf075e25a44cf800f061601a445380cb01572c4c18580ad015604fc31b40cb905a20c448988bd0d863302034c76f0eda20243f0813f00d2014c06580ad100e20aa037c03d002628340678a071422016c35a807501ce2824328806b0f161a94313878d0a9e27cc4c28675141e1dac482890b121a2e7c445891310661fd4432885b110e248c36185b1187a28146578969001e35a41d28efd19820fcc45388af115a20843bf830b00de044408e80ab015a014c15d813f1aa207b208ec2db0ede019c6cd8b0b139a0d041a98351004104462858af50fd901be4c28a0d0ede26dc5e88a6d00de142c404406b93e6261433a805b141e1dbc3b582f9065e0c9418d896909822d344cf89b70c32003c1d283d508462414485890d12261fd442d88870d8607b41718cc1030201ac68640e7941a004c4c2803d142219d402d86b5019e281c50787db01ce04440d487991bde27cc08e878d0e820be44db8fe507aa29cc7a0411d941a153c08e855d121628144328e5482231f6c19281110ac61e32088c0cf140e22dc50285bf007a2844506805b141e1db44f98e451f4a25a2073c7db1eb23dbc19288b70ece281426e89f280eb00f45088013130a283402d8a0f0ede278403a89b707aa243444380bc80eb004c4c2803d142227841448a0d0cea016c35a8a0f00ea248c4aa905d17da0d745094075807a28444f08013130a0a24506867500b61ad40678a07141e2e7c0f5871b0356044403a80e70a9e047450485b317223f2c4ab895912b61b145f888f30fee07bc605896918de27ca0f7c5b302923cec0a28fff1e4104762b1855d1045039e01e89e10026283402d86b515f2267c0738899155e2fb41ae40e7942227844c28dd706b901d60098985007a28444f08289141a19d402d8a0f173e07ac0d58111177a107403a80e6822328340098985007a284433a805b0d6a283c7ac8a13051641741c7900f123d039e01e8047141a) (ReplayFast.packedGroup 6 0x282c3ba87710eda19ac50389e10a4e1e644e68729072e2d843ca887710e2283c7db88ff1212222436586c90c3e03247e9405783461f2c06f8d8d12d2039c35089850d3e27cc3458a0d00d2282c3358aa70636153c2ae8dab01ba267c0c58a071412149c05581a3140e039c350898500d2282c0c5830b0d16283434f89f30eea1dc43b6866b0e761e8c47d8aef176e18c415f82c3081208f402b8799139a1dd43b886df1002246c0d7880e81570c2c007882d10aa22e40f68efd035602aa17bc0270046169c37a40dd968a044406e8c3a85bf2e6c46b42979306261c5b3898e84131df4441890915b221fc47d8613036a3bbc0c58f6308aa238a0d6ca0b139a2614506899f0ab627820d1c0e70d16033a0bac151139e285c4b589a113c626e44058b2a81cf1f2c3c4878b0f32039c2b2832b1ebe05d2073c7cb0f161e5403480e70f961e240d1855d0412153c3c587950f321e5c034829705ee267c50382f900261dc45048a0b141e26144e689f312d241d42d982bb0cfa003c18d89b71fca0b7c3e48955182a215c43a87331f8207b45b58409035a246c40042df8eea1c147db8a0d0cc619840d5841d05be3d1c44142f780260be417b831b185626dc5038fe51412282c50789cd0b66185476386af0e0a3edc0d58ca485ef282c15dc99f13c228244c289cd12d20c5c57b8dce852f1e2c17c8ad11c6606264cf89e1141227341a4818883470a5c3cb80df0f961e24009854f0f160be43ca879900d20aec5688e33185605440d18969140a037c00982f70b7e2f944db42f7945226ec17b89d0857725a4034879701be0a5c50287cb0f160be43ca8a0f00261e242a78799139a0aec18d8c2b136e0bde6e5807310fe221446b88650c2a36bc51242bb80d2282c4c282970f2a283c30a87990f2e037c4e6801313c2267c72b8878852f1e5c06f82090f961e242b480130f160be43ca879900d20c540438c2d136e0c940a88b9b1e72068c14b82bb139e27544bf89cb078a275a15dc2ab10de235c43f9044852f258c4b5897512ce25cc1558717108108263e5878b0f2a01a410480e7862a30b419280e684131f2c6fc87990f2e05d46fc87890abe2b4471982088407270c4ec8991045e25d20d1ca6f139105d60098fd0811b023400640e780fa41da051c8d712a63f943e4406f82ea2892034c6950f961e2414b854f00d21a543768641048618fc3e587970f2a1e64051878b0406068c073800b06360cbc1ef87bb16ae157c0378a2301be25a414dc013139a28144db8f9916e50a5e03486950dda1904121863f0f9616843dd80a30f16080c1ef81a320d2002c7b340698dda1a543e587950ed21d8403480330e5609dc13a87970c7e19045af817f0f32028c3c5878905f2153c2158b550aca180400980df1ece1eec004834706fe025c17b8c2b052e0afc4388f99102d0a5e4af899b134626644d089970b7e04aa034c6ed0f961a5447e87610ed21e5431f80a30f121ce4237842b0c0201a2073c42b01ce1902142c55f0d1e11046ed84f309450a061a58a5484ab0bc442c8127092d094e2d0837d1db109261cb85fd1a6a24c2123c305210108d61bd87d50f7508be0398305172e2e7467d41a9883a06a2103c329033e438c1098247040d086e3c7878b0aba1f7a103c19f112107be2738544837f157c34c8bb1088236dc274847e836f19fc12940dd859e03720d4c7051a39050634d8b8c823b0c94791411186f61bcc3ae8de505a501be34a8d670a462bec6fb846f08ca10ac3af86650b6e090c58881a280d301bc3e586950f161e24376863f0c821e643dd8385107a105403483fd03ea168a037c7cb0d2a1e2c3c486ed0c7e0b1c0378ad1169610ac5a883df16ae1eea073c1bf04860a6a051c9030dda39f43e586950f12327c051842b037e0a6a065c7951f6d028e3e885a120d21eec28986e480eb0174006405b8df2439201ec4631ec9004e009803d1422016c7ac80511edd016e009803d14221a2c3e58cb116ea016c55c8a9f058e06a4376863f0c8201bc21581bf052e0f7c47a81a30f76199400584c508ca1052037c68b0dda19043e582c7153e2ae476b8b551bee1cac47a85cc80b7004c01e8a110f3232c42a78b750d161db402d808716aa27e40d486ed0c8201a446681f5199a10742d140698d161bb4320863f13f21f2c6fb8b55010e2dd419985cd03a242ec0d183fd0492090c34187bb0de21da202dc013007a28445ba8cb10f961a2c02d81a90dda10ac0df86410486080c14d405b802600f450887cb185a01f2020cd4b0f160ccc6ba83d3217611147c6403d807a2784009805b141e1c24034895717e201043428691141629c462c8984808301bc00980410ea62824034895911e600f44f0805b141e1c243b78075029625a405189f30abe2a6c2688ab3035632844db40a38292155c28285ef0b661fe203ac06f002601043a98a0900d2256c3fb895717e200f44f0805b141e1c243b7898500ea26dc1cd8301174a06ac54a89f300f719fc6054075940226143a98a0913c225a4790839706b90106037806912b61fdc4aa8881007a278403a81a9133e01043e690b50f3215944e68a9d1bae3a9c4c2404180ea00f40d4804100b6283c38484a9139a1e640374041940a28242dc801300ea06a44cf806912b223cc4ab8bf112aa2c94440803d13c2016c50787090eda))) (q (q (ReplayFast.packedGroup 6 0x5fc0344061819e00340e2869100c2157454d8aed002e025418e821080c3033c348800d038a198c38290d30f3e004c2fc809702aa0ee40a887c112aa254c4408acd202e3b344e6403b819e1a4426f8e21065200ec0ce806109de43a4844856908d610ec0ca800c80c300ec0308797019e137c3488b8d033a1f7c194879f01c6162479e821d001612d41698f75068e1314298834a80c3033c26f869104a6012401280610439038e01d804b01c60876147800c81c7012c01d819d019e1a4419484df0f3e1e5c00584b505a6038c1a3803506963d5c844419d8652033c7108691171a137c3cf87970bee158c30187db002e06540068049051a1622024c49b04a500ee19480cf1c421a445c684df0f3e1e5c004803b0bee158c30187db0aba0a342c484eb0896422201dc0cf033a001c1678dff009238543cf89b7139a033c0ce8007059e37fc0248e1505aa05fc01d879709be0ca4325856b05be114462e8353182a2c94508835112a6244c1d08f830026282c5028a0f0c2a2ea484c8633043a282467c89690c4a124a1a9c95506a10b7e16f8a1086a33cac53042cf8f2e033c26f8691171a1f7c16a8f8306521e7c0098347059e0f8c1eb8f430696317400b8a1304221eac0d589471282220444489b7139a315c76980c317a90d2e7c1834b00263e043d58941155e28142dc8d9d20b2274a16ac19d019e38843488b8d0f2e137c37d8f8306521e7c0098f851c860b541a38e150096041c1c580290fb629f484783d707ca005c235847718ba11d41a585af1f0204e401c8499099613d42c58705141211cc2dc89b90742273a1a5c0132066254c566893f1425067619480cf1c421a445c684df0f2e009c0ce8f8506ee09141f087de862f158c00b42f79422273416fc9f314e2282c33c829e85b32f8c818429f942237ec4db8f2b189d0a3e1948a4c84a7094c7d484a484cb111c330425389da1cd47ce80332165082619890f083e3192c4cd897b1b460e6c2cf41eb85460b6c759839b08b5065e34d8196839b0e8468741c39d6a29120d1cd7d1b420d7c0c58372826b04d44b28ea912bd04d609a830b0612260209ac99b061a25ea088c0131d81037615180cb802628444c28a0f141a29944db40bd80ae2842027c69b200602f40658795009d032e005800918ba157c21c831d0a8a152409a8c7c809f015c02783270d36400c3a980cb141102f602780bd01ce1e6406e40bd809e283418e81110386003449c838f0f2a015c0278327203e1f044aa8959173e27844798a1102221e5418e8c5d0356013c06780bd145227dc33981ea817b1e541e6854f063a317405e804f064e1a6c801875300ae16cc1328d0082230c9c34d81112006015c18e8c5d002e084414f8269039a3b9c00641118f3204420c4c7d31fea266a088c04f01ba039e34d90031f920ca455e40dd8d36400c1938fed009e033c3a981888197283c26082d8817b1a6c3a98a08816316cc63f404f8f32013a047cfbb0e6a00d4603404f864e1a6c801875300ae013c68e8fb9149e0a1400b8795040e3eec0478a8702fe3fb4034408f980e00d4844404f809e1a6c2248bfb2006110400b8057146a0c7417c8447150e067c0bf875300d3004c4f0899f139a0d2468d8af71845013e220869b088e2a1c0cf8f07001a400c3a981ab039607240fa8d8921e235c463a808f0f321edc3da87b302a230ac4f0857500d21054445802500ca273402780c31fa6267a034c87f11362db43e988c280af1e6405880bd0f96032c553854f00ae068c073869f0d1601a40098a0b13e6281c506899f0c26273415280dd100636345048a0508523a7a06ec799139a02c40348a0b01ce1a8483a899f0d1628344c2869f13e6004c06583bf00ae19ac39d89690616003c15286131a16205c42a890511f221c40f881b31f8235dc5b5828f08121f9a058c0bd01960c6c3e58aa70346039c3508069168a0dec08887bb170e094c17b8e5f15323be405880dc819702f40d180e70d3e1a2c350866b0f96032c6c682090f320c5457c8dab0a9e157461d89f3130a27844e689691412089c0bf8397001e0c340a48fbd0f8508263cc805701ce1a2c35080690359032e3cc89cd041202f402b81a301ce1a2c33580690f96282c5038a0d13c2281430980cb100628241cb8b28819728144b480cb1e2d0b0e214874516cd0826073869f13e502f605e83170586039c34f86a10cd601a43e58a0b13e626144db89e10c260b7c5028bb5133e082448842df88523d6c1ae40bd862e0b0c02b81a301ce1a7c34586a100d23f9c0098a0b13e6281c4c289b7140a184c2148eef120a242c43285b114121e643ca80bd18560b7a18bcd5d01cd0b0e073868b141a1e6402b80e70d4201a40098a0b130a26dc4b489cd0c32184c1828fe50d5d094e3028252817b1f2c055c5651671015e02b80e70d1628340348a0b0d4219ac05589e1058605fc83a832506f60b42055c9b7130a1dd43b880bd1106242405542c381ce1a8434581a3141a015c30c89b70d3e27cc4c280df0ee219ac3e58caf12d20c1400781ed10a62a44055c0cb1755015e073868b03461a7c4f986a1130a037c33587cb1b1a25a400780570156267c18a879915f239fc2a7855d02fe281c4f089cd14120c342fe81491f7902ae07386a1034626143e580df1b1a25a418580570d16283434f89f300d2) (ReplayFast.packedGroup 6 0x158c0aa83cd133e26dc2f189e084d309a41e68a11141a04145034269941a28144b489f30aaa183a129c5bf1375093e51190f30026284c3d48941155e28445e78a0c83871b9c509823b0d7a1b84373879b038643cc34d900300261ea44a588f304a60cb4668824e84a7004c87987a9129623cc3ef86b9049f41ec25341c384761a6c2ae83cd0dce1b845659003002601743ce8151049e27740e189af138e27c46d48978849f017411d855d079a1a6c3ce8acb0d7a004c0a89049191e1eac2d789470a8e220438c42498ce6361a123c7bf20563f6a121c79d1fbd08ee02e86e104671e74088422d910238e20f5c9fd142226dc64889e11ef228340f581f080cb01944cb421f970a2e544ef421d928a25944c08305136508460098a13140e27344b489e11e7e28220f4c60b0f0a183202ec79d00b9075e52189d7144e263c4b989eb146203c6144824880bb1b9c3cd86eb0eee1ba437086bd191607a411d8e230f1618f4078837706461f6c169805d03ae084487980130f5225045578227209d08464ee8a45132a25e481689c70556172412340f1991607a43c5878f0a9e086c3ef864901e2292c5108a45145a14f450140f1991607a43c587df0c9227f43c785650436037c0bf854f20fa004c67481d71ab6017403382d3068e1eac4a38b25042208740788296843b36bc50d8a1f108636bc14489e2842328ac4c4896d13a227942fa89f683d30be418a8a0d0c3207a20b0c3f102c20fb2106ca450dc62e8c0e141fd9ce6267a0fccd7521361f7a0facdd904fe326a0f4c9cd14223f944db8a0d055641fa0ecc0390e5a2cba0b0c2691e69018e045831f003236ac0b08062839310a4290861b108a1c9a0e2c58f09a5069e33881b510aa21fc482895303d20ea40d985e7078106760bb81d8831343ac70841398546062c6c740418d0a341c7da86851b222cdc0208d430b9904de57482be81c736cc1af8cba81870c7c2b08d5714a2038c49c80c281c7158452884491aae04dc28440e186f20fa2061cf570a860ee204ac137212d023e45388af10ba20243f08021043e16d42948432804f3ecc0d38027091102260c48961132e0c244d940658736266a024c9bd0b7226e201dc0cf00460cc449480cf0d2200ec0328b09009101960e48ee8809301243cf80130f2e030c0678691004601243cf8089007201a403284df0f2e2d0c275808e80d30cc4034408980460cc40678069019e008c044803b00921a443cf80130f2e019426f8095018716bc7c48cd2812b00d4330844b0802023e04780c30b12162c3ee408f82a2004c7ae808f12a6282c6698b0704663e02047c013185100ee0248023019e1e7c3cb87050076023a044c5610112371a047c0131f124082034c56517b901963cf82f680c30a145824049819e008c84d80231572033c3488793019e1e7c17b802300770cc434884b48047008c55c8023019e0124032803b1bb61a4c2eb8a8080771e7c067803b009212340a880230d22004c3cb801700d209ec03082f916aa284c768894d0fee3aac5f389e080d3005c032879f0076033c024848d00461a4400987970422083417c817f16aa284c76890c113c101963cf80cf0076012424681511856008c34880130f2e0192030c79f019e00ec024848d02a230ac011869100261e5c030820f00cb06ac5aa8a131da2251c4a688810fee2db48738eaa80c3008c06781f31dd21d6c40840498076033c348879f0f2e012400b8061063a072c1d18abb16a6090c0d34061985627845098a0512d2267c87689b6809300ec01180cf0f3e145c2b18c0c8047008c3cb8f8300761e7c509801313c22734795839715f9008e02480cf0d220cb4030809500d2023c0118213211e005c01c85d71bb5008e19680070076033c34881a70046019462e80170d0e3b2c01c40958fb62b4a034c32d0076033c348879f0f2e12d4034408f8092033c34885d50892376c84f8f4d011d0186196829100c21f6c1f383db009200ec06786910f3e1e5c246806917ba3174874808f211200e42a080e10271023e3cb8f83019e112427586611b2a1c142c4858b21b1018656980ce80931e7c06780e3033a3ba40d5803b18561e5c0248a4912f2292c4e3902d135e1c2463940498f3e0184067808f012a038c34887971f0600ec02481f90026054457e89cc809300ec3cb8f830df6033c34880610092023c04a800b01c60674774879f0cc210ec0e48f8f045a071400b80131b4207d4109827b03f205446be8a5d05ce34445f341f98fb62b420facda118561a440bf8f1103ea35f43ed83bc83eb29741af82e710f507163cf80130f2e0cb40fa81f9070e0544127841b0b12030c4e68afd1c5a36820cec0cf00c2023c04a80e30f3e00ec3cb8f830d22004c382819d1f7207242fd843b002e08441968151204225544a98881159a278480b893f14ba43820cec0cf0d2201243cf8f8f0e6a00d452c81fd18f224d42c440e3819e1a448588b09006a00cc39a408f80161a447ab82651f7219940e5808e812b1e5c03080cf00761a443cf8095087615a450980e3032b0c745ee40e3a0860d2a04ac665039601a61a590431425018606787971f0600ec348879f001a434c0e28a830cc61cd41359095006601840348441012e0ee4867832d16f101a6067869121a60714331873504d600ec3cf80170422083485c82f9065a)) (q (ReplayFast.packedGroup 6 0x29ac79586c10b12319c02583470cbd04564c289691d4a1e7c4e6802f13e6004c4cf811506aa0c2c3cd8a0f029a28446fd8f2b0cfe1b04633414d802608c44f08dcf1e02227435e88750382359a08ac98512d2267c18587a321e61e7c0178a0b126e0aec34590a681b31c2471740d786f6058416840c1860e09f41ce871f0b3102ee15590808117153c1ca408594e629b2032c9a912f626b433a81f080bf283c146898480870194829866b0aba2ce43e6832b01b22844021862701f602740608019019e02ec4e6808b041a02cc02f840901ae066c0d0863b010a00a424e8403083a0454382870d1afe1aec4c789c1069e08547bd4115a04225545cf8a0d0c32196206bca1101b201942ae804301f6027400c80bb139a022c06b832b05a1035e1a3898513c241bc506408b8656022c56e8e8115462a2a05dc09d0aba03ec829866b16721f341958a110176022c20440bb819e1e7417a80b38026407c059898513c2283414480bb1f3226dc30c8a0f07362ffc360856f106902ee4dd8a2920ba2f1c69b40b3816626cc4be89c11386402471d85aa816702cc7d8839b204e2f342e240b3a03e285423989550d8222045cf89ed14822644180838a808702cc061806520a61a4402180d913c226dc1cd879d1b0902ce032855d16721f34612404380ca157459c87cd184a0194829855d16720cac06c89e101861a4400c8043136e0c044c2404381861a444e687cd142215740218fc5147e26fc67880b31139010e0218289132a25f41f1894701672204059404382a2027c29585df0086035c1a680b3110222744aa83cf15c6376408a814c816733ec033840880870f2444e889b11322204566888b155e0f8c4e382ab19f6315c1d4804314c1019606c8a110166019405d87cd169e31dc43580130f3205440c789a7133625ec492879520ad010e5718042831f2734009888c81770364059806501761a4461240d98fb632ba05dc0b30832019405986a5018615743358a11033203640c789e913be26044cd86d105fa1e7405d418f8aba3de41cd879d1f0607ac0c789a681b326fc4d9897d132e1b4406c418f874e25ea05dc981133635f44f6818b0546063c398824b06e50196059855d15961d4c3c790031ca202ec0328199a1421e7484140658aba027c0598acb0ea61e3c7288a11200602ec0cc822316920be4032830f136501960cc8b4905da068c4cd897b00ca1e741d3c9251355068e0cc82a303d626043ce818b034627b41b98e3f031e092e1b388f911f62abc4908ac320e21d2c6e483a7084107ae15181ea84470be449689a713d228fc84581eb87363f8c52e41998f3a3e0a05dc2f91e2628444e68c2b02a23f7c05d8ecd0da2105a05dc947159a21d4561893c816710042ae878f01f639440f585d30ba211241ef84150f121d4c565801921762a1c473819902ee0a845fd83e70496425c11187a1016617fc2a180bb1cd232740838344816715742a380b303d10f9e54381990be62d5c2a38e9d0c7e0f9c11184c8882b15742e58aed016607a420d8b570cad07ae56581ea8803157407d801908021f6c3c18409011610520f8c99b1352265c7bc81f0882b1a140f54411939a3f7c0a78ff31abd102659f854688031a142ae80fb195e200c0f543e9943a3ddc3fe428d8d820a321f3c27720290f964c089e51366278c4f685211ff10f8e3bc86d11c910f863098a0c87bf2d7c28c43db802628344f98a071f32267c1528850846f27f411b43d1941a283c4f9867310450c6618c895f060a265a0e7c5cd07a200dc01981cf217a43441fe8d4a87a335142e643c58aba1d021d6c14f13350e065e48e0885bf251c4aa8cb705bd00265cd8a391f0e27ec0048a2e861f027c198832b12fa036449942ed93f6260c4ef80d9133909b617686688483415402b8a1282f70c5404c412d97462cf2026c31b161500261c08a18800f0dac567830f075a2c2c1778007068a09b40bd824111d1001e004812d000d0026026812d00110f062e1839f0f850ef63e68df682bb0c740ae43b586361d5a1d7c55f1b0611043ed81ef002a0cb45ee42eb85d62fea0e8c40508c104ce18a81d105de2a6404bc133012d0e96360804687471a3c0304395861a003c56c845d19ba392a1c5c67514da1dcc5d540638ac2018a1c3c17f1c950e1634a8a9686b71c341ad437f98fe25545928b9f0a722cd432d437d863a043a12bcb2d0aa616e412b436d8ace2b221adc30705460e6c84040d981b22972053c55f15ca00543478441014e07ba046c1d101190d461cf8c50869716f472043238d12213456f4321898e1bfa18fc00d1fe1020636087090b6602045c242c38c260b0a17bc30d0b390ade3be82b681c71dec07142e98ef61cfa0efc2fd03bd018e061806283130bec0c442e78ef6237a16fc77b0ffd04e63be813885ab22dc1d741378ef604da167c6130e1d0a4e30d82e88523004c7f040db85b6036a147c77b05250a3633a8ffa850b004c6cc41978016065a13fc2ab1b9509ae26f832084d3186c1da407d89be01f2072c66d0e2103563bd8fa0801b0354006400980120392003c00701c9025e0038096846f004c50689cd0d6a08da127c9e1069e27320e1cbc91709017e3cd86e70dc21af402e823b0386093c509869b04d228443c98e51133e283438689e114ba250455787c1073620ec02f426984d2) (q (ReplayFast.packedGroup 6 0x278404d850d138d026e1a78c6307920a244c8409592ee27bc4e2852d143d00e60068699004a05e40ce8015007200f417a8a11130a283433a80b2807b1a6422f4039804a284c508820d001a00940ce869902f241c44a98acd13c200f450789850b16256c3fb895717e2005401c85631e56087400982890d82318c84289b70e9e0d1c1278a0d073613dc32483cf090204ec21f81e90bba02540988033068a435c547403d802618ba01ccf2b00261f7c8798a1301d2288c8388953159a05945088bdf1465003634c802502f2067400a80bb001a06fc866812e801b1a6401281790176067410e879d001a066c32087030eee0764802815303ae1a640cd86410c8a002c4e68649007a07a435b85af17f6314c0d589551102036c4db400d8d3200940bc879d02a227340ce80150ac6089405d8649043a1e6c1e9843b088210fc081810905ae026c0d08029001a00e4397827117f62ac40d586bd140a043451689c713e20aac272410d843a004c4f0801104a63afa084c2cd00ea1ddc320409b802a089410e801305ae06840148ff100ce026c0938033021a07542c58edf0e0a40844aa895311022b345098cfb15b626ca081c013068e0b2408486450c8200f435e8777020607a42d78c8f142508962888413090508366568a0482f3218458c8b1681771e740ce821d004a08ec34c86410c7e06840cd81790826033c00a8013139a08941068151017608ac35d8ab109c612042b1855f1d4a288c75e422b80261c1427884e920d612042b18ea482f3033c1ff879d02f2089435d870504ea09dc145821d02a240844aa88811e822832112c9cd042a365c112828b043a08340a880bb0456284205dc981136627ac6c080ba84570d3c4c282891b72204c3de41798e6e05e20ced01b033a24a417c8e97004a07e4508801304562fec0d5879d139a3f7c0a783ad1fe625ec4cb8289123a21f4618422b833a00940fc892905f2284400987050f3a27347ef81ef875a3fcc14f41d787a6199468e86b71621067601281f914223a5c009879d082100963cc802482cb3db40b287be81d31a645624025802600944e686991bbe2aa2012c7970d321e643ca89cd2036016c0748383004a2e1c32082d1064a05443d98dd10f12157c16a40258d32016c0748025033a103c31f86bd0d321e643ca8f2b139a406c00a80130f6629fc6e888610f1211f410e81510a9e157c0eb87fd1422037c51183e5219619d45ac419d8f321a6402d8795033608ac0748383203601d480e865f0542377c1db8151139a0b5400a86990abe07bc0df843d033a16a413c80391daa0c7a16aca11192a0b62122c2f31cca356a085c10b1399079e374877706ee056e03a901c82170d5400e40ad82920c3405641078f260cbc0ad83ef07da0e3412280290216041c30881e708f2006215dc7db15510a7e1cb8bed029e256c4bd87f71a8d09b61c0875084ab1f5c6fc41f994261a640fc8a090f260952132c39b01aa2cc43e0425594223cac74b89b7141e2784360839b0f82254c5668a5d2036267a0fcca111e56177c0fc80131426281c507824b8d8207120fcc1f9019d08f63ed8cc482bf01c40368a5682531f3c192837b07d60fc409483d902bd023618d847b212210ec6c98f2505de0bc4046803884471b0464b421b865e165a0fec7df117d07ce2ab8a670bd907c668a85fc83a30d445508e4c838302847aa41a3873e04f47aa4045808a36ba0bdc25501ae0ec424b41618aaa36ba0aec58f0f5216cc2e0894a829b001c3d04093939a1eb48338347203a403201ac0370ac2153c06783a302ba024c01a814d128e252445d8bf102f605845084035806e03b42ae802f0f4615842af81a30d0a43a401786850f3e066453586571946132401a85891a963ab41dc8faf1ca500d60178685062a00d410d41a38f46415479590d883331a1431f417b880a28440bd89f31ab226120bdc99119fa27fc6e2897482c31e8c35e86c11f06264467e89ff12ea1a14007867f03a218fa0a6c79f139a15743d180130ac2157c3d687a9068e1af43cd9067201a3e0c01a865f05aa38a431f40ed81da281a08ac6c11ab103b62b089691422153c2af85610aba00dc04989f3022a14ac28280130b663a2c47788ed11d622ec56688c7155e1eb43d48607047a1b540768527130a1efc33f840d0e1a1c4c45388b1086903b62be857b01da0fd4644411592d237ec50888f1130903862f0894a8127157450440378aba15842af8115029900d618d8037006a024c55f4037863600bc24b80371b263c9401c403786361e7c01b85d5089215347218f3501c209b4276858900963ab41bc865e81c30c6c3cf848f01c21a145358fc2829b008c0a64115822a2822011cea50f3e2734017858b0d2212344db83a10046058455c879b0076065c5a18d4902f61c14530818f92b61fdc86a417b8f3600ec4938691168600e47ea8ee104ca307481f81f30b121d8c37784a482c33a94011879f139a00bc24689b7074228443cd8ea50f3e273450786c117c62cc40fe402399161e6c011414d9d4a1e7c4e6802f13e6004c4c28aa900fa284433f879b141e1b0414f41158aba3a94017855f13e615842468985022a05ec18a8a110cfe053450586d10f36283c5dd89211ab105362b0855d1d4a00bc24689850abe27cc0bd8a110cfe37ec2c587a300261e6c34290e9141e) (ReplayFast.packedGroup 6 0x27a412b8a2e82f3055c34e416b8026325a0b1ca230b0625544408b2501be05940338013107e3bdc5088163001a0f84084416593c20e6c6bc41638662058a0adccab1419054e19281551bea00b2098c2fb1b66220407b4107930a25a450289f30cee041a093ca3d00ae28fa086c9690a6e267a084ca3913d226341ad89a6820f10a40da80730aaa0c14626874711b21dcc449410384ae257a077ce3f142503a682a87a8812f2a641458803012d03764db89cd044e2c3206dc55d079903561568dbe81a7072c7a183111d3102ee4628494804f176c01340b9833e0b42059c37b1f3d02a63ec8810812701f4046c7df21b9009e19687d905321a842928c2d042605dc013406b865a31d202ac2b5063225f417f895c80430bfc3b28b0c801700840058acd06aa1e8c02a8627047d0156566877b06aa39cc35e80cf15de282c342864102fe308c17c8e4f0fb21e6c148402b92d201ac1858984804300844f0400b8042278456687a3001643cc5eb400b80562bbc3ed805505f20cb418d8a9302fe01ac50586850c8a37dc543800b036101ae8398a9280ab2b3401587db1c9e282c81e8811142100ae503802b00422bbc56683550ef60a9415a833513c2282c50680550d2a08c44db81cd14121e4c565896901be0bfc4228a93141e05fc58e40558f461eb4088823d21e500ae50680210ef60a94090861311ae27845038acd14222f5c3ec80df11162bbc1aa877b0f460a9415a833521e615cc01b83411bd20e3c83a8985020e34a4611402191162b343bd82a514ba0e5c5fc86bd0b5a2c7c10a802b0042189c82a8055141a033c309808d140d01563d1868b0e4a345c35d879b156212ec3af87d721e500865668a5d00561cec3bd82a511160e5c6d28bf909722c7c0778aef00aa201448c86dd152616b4355884b02d606440ee802111ca2b345fc888b072e2c7c0778a5d09721dec152800311ae177c2b9859a80ab0c1c4c28acd17f2297435e802b06120bec17c87a30d4225a40e389b70b2e241c50590f30152293c689819907fa3482015cacd17f2222c1cb8b1f01de297425c85ad0ef60a946d28aef06aa01ac01f880510021f8c4258863103a20dc5088a5f0056308c1848058805705ac0c88bf901de0e5c50880d51a5a015444c802b0e2a2abc06985710f8901ae3bd82c1058a0c1c0b58a11100a297c035408d8ae6235a03ac43109ae136c2bd406b90960642024cbed14ee392a016c015005200b43ef80491b063092024c015005201240bc868f18490126024802d144643cc00a80290026284c02f879d1e56282c7628a0e80bf3abc5988cd28093005401687df0052033c3cf868f215a360c0bc89db009200e63cd8f2a805b284402f8f2b0f3600e401490ad014e005434781790bbe11444f08a13130a28145038a0b136e00b41cd8dac80bf00e401490ad014e005434781790bbe11445098049017227844c28a05005a282a024ca13043a1e7c4e681512042254c4ad8acd0fee27841f1834f215100e60148c24806706cc391839d188d005600a85631151005601480150d1e309419287cf06da04a41bd80d705a2125c0198f34802b00a453f8c25064a2ebc00a802914fe00e43cd80488097364c24740499422254c5668a091426281c3038a0a80730c943c78567175e1e6c511879d00d61f0a00acf2b005229fc1928c2521362b1c00a80390f3e273403a85af1f02017c4a98a61009204cc2478fab06ea364c1eb804b153210fc1688e5f1d4205f42c440759e561efc4a98a1300bf0c945058a0f142225445dd403d871e123a01cca2321e6026c509402980261a64012800d005207e401c832519a241f402f80df007a01d48798f6d144640a44aa8953164a2b3404684a1000e356c7718067206a14d40498a20811b288c87980df14263db4009902912aa254c5928acd14222f7c1a189c280eb158c3ac403d801a00e41928cd100be037c34c907d004a00a40fc8f2b00260254736803d21e63db451183d30f7e1074232895512a642bc5928acd0a661ea4510405f8d3200e4006832520fa3344012802903f2033c3cf8095139a00f41e9841d140a017c4c289691fca338c4db405f937a262c4b782ab07420d4c1828fac807b1a641928e25034201d4291808d09861bfa01cc00d002600e4067879f00be273201cc025005207e400a800d007200f45098095144643cc04dc0131422321c50740958fb637da01cc0251426003401c87db00523cac0098a11141e281c1258a08807300a40068699058e03a44cf89b701be0372014c039001a00a40128013048500e6006803900531a64192907d012a08ec320863f0342104c207837702b600a204ac699064a41f4736809507a610ec23281e70a45025634c83251c4a06848238e6d00ea148c04684691e9e1cb468e40758d320c9483e8413081e0ddc01480750cbd00e6006801300720034009812f00bf2aa415d8df680731e7470f89cd007230ac77640398d320aec163400d801a08cc0128039001a067400a803d133e284c50889e100be283201cc19d001a04d40128013012a026c3cf8a13133e281450889e106be283c50386c10072378204dcf2b139a3f7c0f78a10812b003411940398026254c56687ab142500360ce8015004a1a640098179043a00347958039019e1e7c01e89cd02a231544aa895312b6220456687f7012a))))) (q (q (q (ReplayFast.packedGroup 6 0x28c03783c518561d4c3ca80570d0a021650789b71fca2614506808514210156509879701be284c06289cd13c2028c0378797140e01940568c2b00aa269c4b889fb143226fc17f827f00e6155449540558f2e281c02b87951e56019411e8133027a16fc16e81a507421f244aa8b9f02b2015411441a5938625844da8e451381056611e8065045904f64d08a1d143e26e44c38a1b00aa04f2099c23d01671a140e740ad942603144e689e1014601bc3cb87950f9a015c1638a0b140a1a143358f2b07b501be3cb8a070f2a01943e680571152411c45b83250a9e19ac06f815913f6286451d806f015a07dc05981331471056619288a90f9a015c11e80d70c0a056456a823480df153c03289bf12e22864037822f03ee2632051c797140e1e544e681b91152411c45b80df034a326405141a5916e411c45483250c4e01943e68057016628140fb86a50267035c0998605034a08d2051ca050a9e004c02b8f2b00ca16fc0fb82030c2a028a0dcc6270f2e281c02b87951e5627343e680131422267c50789f314e219e415286150372037c2ae83c50f1a3f9419690750c5a23e4557818b0f9106e63ca8a0f0c2a015c50880130f9a135446b8985120a0cb4569878d0aba0f42084ca7b102e1ac435982b10922122c10c8a6280cb015c50880650f9a15943c6832f10be02ac3ca8f2b08cd01963e685650f1a0cbc17c8b4f00ae010c42f8a1101561e643cb88bf0f2a27340a883e9140e019412185bf096e053c4c181d7131d031650987cd00ae0ef42b190b50f1a1a6435180c501560cbc5a78a1100ae01940848057029e0d72062ca130ac642d435189851426015c50880570f2a158c03a890f216a1a8c34c80c503ce1e6482b40c58ac63fa448790b50d3206e406282a506b906e638489a704de266a062c7090ac63fa485a8699077a03144f58559147103163848563216a19ac1de80cf140e11440628563216a1a6450540c58d7e1cc426a88f90a42149c2948a9114f618d430f8269042901d63e685630f1a0be485a86a30d320ef402b80c50d021e547958a0d00ea1e644e68c2b074227144e18f73132e26fc4be8bb713ea237203ac057077a158c85a86a30f9a1e3417c80c50d021e54506866b00ea291c4c989c5135a34dc0da82a3183d01d602b83bd0ac642d435187cd0f1a0be406286810f2a283479580751322270c4d581b505462e9203ac057077a158c06790b50d321a8c3e6878d05f203143408795141a3cac5cd866b140e01d44be897b131a25740ec82a30d7e08fc3e48ec718be25544a985270a5206ec0dc888112261f9455a826914a908fe2b190b50d321a8c4c686bf12fa25ec15181d9077a033c5068b9b0cd6281c0c588f920ea2a320c5ca7b102e15dc06c4075877a158c85a86990f9a1e3417c8681141a01d48458085137d01d602b83bd0ac6033c85a86990f9a1e3417c86810f2a28347958b9b0cd6281c22886bf047e265c398818b11f224045578a9114f6229442d87c90c6a32e406c82690b7e170c3f685770ade124445a8074847f0ef42b187cd0f1a0be43408a0d010a1e6461540c5877a1f342b1878d05f242d435186990cd6033c50384510bbe015c3cc8795139a0544795823f07d203142d78243049228e44c78a43124a2902124c151048609245238f91132632044e2424982a22fb44aa858511022e7c44b8f7f083a24942a580671275090e4f689ef136627ac4c082ab010903163e4895512a6255c4ac8881173e244c7cd8f7f018a17144f540c597e216147e783b301b21afc49280c512b908fe5cd85210b7e1f244aa8881173e26c47cd8f7f16361afc2e2801316b20ce44be423b8782098c52a412d825a33ea119cd5714a216bc20e8ec30f7d06a647788eb164a2abc63d81a91c11018634c806106e108ae1188323005108963ed8dd0843f19b448289210c6a320c16782158fca3772047c66d0c26235c40a8e9b108e114c4828921122e38041f9886719060b3c731808e84271b0448a894719b215bc3d44207833e1a4455982070c8a11d405b407f801e0e4c412807e841f087c5c28982840b110c63641fb830a343422c408f8e0e336484386d30e9a023c22c41f58e2a07d20d3c18b0ef20a8c17e82bf11ba2bbc36d81a683f31de436882891a6507ce3bc8e0283b703b47f54197864a33443ec87cf0d36067c80180171e12084c0fd829517de18841358320816f065c0cf87b903b6005c05b8e7483df3a5c2b083cd00c507a65f581890f8206ac3828ee083b7067c34d8329041e084c13382071c0a2e1c0ed419b973e2c94124401f8182066c575801f101106f6406884f0379075e386867309b902be6cb86bb0cba3552056c429052501fe0a4830d015a01fc05741c3948a28c44b9898f1f2627aa0bdc057062a02cc3e78129040a05ea0b0c07311022c9466b89df02c2279209ec3a1010902460488d5a8213075c032877d0211021604283d48247070c05840c587ee135c5f8870d0e9a38043a582870956141c46488cb116220245338431018a04f41cf8071024506c60da81b083cf26ac3be8a3a83b326343be897a83af26fc3be89968207266c4cb8103134107564b78a17137a01cc4f341cd839a19ec49741cd932619c452141bf829233842f584ab099e07ca0d8ce591746230a0cdc6cf0d9a1f8a0c8c5810afe246c2c8880082fb) (ReplayFast.packedGroup 6 0x3f43468a13010603f40978a090f3e43cc39d80b714162784503831d00260cd45068227021e153c098810503e61eb43d8836314ce04cc4aa8959164a23cc2f5814912d241e444a84be8267079411d4105928e25044a58b25155e23cc3e185eb071e0524178896900ce36bc082413186be2fe45e28bc112821c840a38aaf00020f0c3e1412f8fae38ca07ec0b7010603f418e812f184a06543488ef51ca20c5a097c0b701060c743ef90f1184902de07e8083016e1e7c113812e816f0f347538a130ac61f5c09880b7133d04be509808313c204bc34d879f002643cc5e290b90f3a3982098c69b079a3a9c18e8e510ac61f5c01980171de904be1a3835f1c16267a08dcb9f0a56066c2c340eb871e2c1a01fc349054a227444d887511160b0419f8fd304ba046c01f80eb15c1042646b82b3021104862028dc282330e5444f401d97f22c3c1af813703c20af43ba82a70afa15ec5e280eb09b20072079c8ef128e255407985e90f521eb462084b306d10436503859314cd04164cf83131409034636a84b080df16542c987870e1a25544a98957173e2b3444588c717e210b430f8c650fc6032442e88c10fc216041598d25044212543d384cf0e950166019801a800308ec40d883917f2252c4798941114a251c43a87c3073e098c1af877b003a000415380d105820afc2bf8059030606fa00ecbf9128222943e1839f04c60d7c11d880d1072246c2be806f003a0aa4068410380661e8c4f0835f0ef60df406cc0cf12d226dc1138e78818b24245cf8957042640a205ecaa118f500ce4f080cf141a00cc05e80c5136e18641cd8188818b278405e80d90d2a031450840d9930a281c4f085df1ca225a40628a11070a2d5412a854f140a037c10689f303a210bc72a84290cee003c46a886512b222f470784ae818b261415a873b051a324c08840bd940e1a6c0578a110e1a02f44db8105079902f63bd82b50f460e6c09887c101be400c31140af8d360ad43eb81c71c662d544db810d140900ce0578a0d019e281c4f0835f0ef61e8c5058c250c2600cc0e38969017a26dc173839b0ada39da05ec1c712d207743eb861305b637cc2a785630aba27cc50280df041a19bc0e8842f08520b0c70c8c2704c205c40de40338f46309450580cf140e02bc2c98595141a27841af877b056a261483a8255168e0c1c0198cbd13e61fac3f1881f017a255443a82591d1102f61e081e5101102be50680cf140e27841af877b056a1e8c5fc8947128230545928b9f155e0f040f280af0c4e30943eb825513e619bc06d80bd1be6261483a8307026e185c2e740bd97f225343fb8947110226dc4888c0f051e0e6c17d81c7038225a2057cbf912822abc5068a0b015e27cc2b18385142200a438683cd017a1f02057ca0b015e2fe44a38b25141a033c503877b01b60e14508870d0d8241ac0978a0e815f2fe44a08aaf12922fc44a38b25019e281c506877b015e282c06289f301b22844076c38501b7153c2ae8e551409036606289f30ce61c342398787172a0e6c502898501b626da062c563070a2844014870d08e60f3405ec39b136d02be4a38c15141a1e8c3138121176e30944c287d7038e25a40578df913e502be1af877b128e21d47878309182a2edc309894d0fee19bc315825916fe101c0c681850fc221a40a187e2815b159468240a38d0a2b2c09987db058d0246151839b05f62b0a045c56315ca3c14016405180a2081a042c6910d0a3cac0748b150cd61a1482a820e80e72abc45287c30f7e098c2bd857d023213641d54049819e0c543d1802d01da006458b8af90d4a1f7c1ee8e931cfe068431c863b029a0c5404884a1162e1e741028d930bb20a2c2a2844d015d00d601a87a3009207f2037c03f01d60342030c061019e0144081406581722fbc209837680ab1f646b9403ba1ba065c01d4049863639b4076879b0069006e50980c500aa0dbc00d806f13e6267c4e6839700ca1f3402b87951e561e5c503807315f20c542a7855d010a05047498e4f1ab639fc033817f0d3a0d940248986810b1f343ca8af90aba21841cb8a0b141e281449281f7130901ce3e6879500ae3cac4e683bf00ca01cc3c6855d19d901ce4db83290f2a27341cb8073141e34ac505407380ca25a44e680570f2a3cac530895512ae0aac19482f90f2e0efc0b0807300ae3cac4e683970ea642d43fe808b130d01ce17c89cd00ae1e54155832900e61a1406540738f2e015c06f80850d0a1d4a00dc36f00aa284c062801b139a0efc03287cd00ae004c03987951e562fb40a789551d4e3122039c2b500ae013c088401b80aa0dbc50980c500de282c4e6805700e63cac3cb8a0700362e6c00982a517da19344aa8953107e244c2bc80d9141d006e3cb8a0700260a941cb83bf00ca1f3402b80a31c6e36b40a7801b0c2a2554878897502c21d52051c0571e560ad41df8467140a1a443a94073939a028c353801306920a941cb83bf00ca015c4b489f3140a0c24808814f015a123454e89b710fe2214440807315de222c419889d0d3a2dc419e873c815b033c506853d140d028e0098349054a0ad41cb80650f9a1d4c2ae878d05f2028c18e907510522612051c96900260d2415a8397077e26dc19987f10d2232445f6406f817a284a02aca130f32284c06289e10146015450587cd0aba1e3419682f9139a)) (q (ReplayFast.packedGroup 6 0x26144f986190cee2ffa04dc09b0026007c000804f01ce284c4cf89e100660d7c06c404d8136007c000855f009a013c0738a130206267a026ccd105f2026c3cf8a070026007c3ce8001136e0ccc3cc808b142643cc5078a0d130a28244f08e61009a089c05881b10d9e2f144a98775055a0abc1b188c716c615ea04dc09b1c3e03a204dc0c7013503a6063856101f61e7c00089b72036009450990f3130a267c4f082a303bd031e2b080fb070a02dc0ce8042804b015c01240af941228347cc898513c239bc4f9409b8ac203ec039c001003e283430c898513e6007c50686770f3a283c3cf822717fd01362d9804d1a45007e1b787a3003e27843ce8a0f0f3e281c0098001136e01cc50490f3044e3964643895314222b3403e8bf9133d01ce00089b7003e27841cd879d0f3e281c009809b00e601f43458385133e41541af8b55041a323a039c001136e007c4f0839b00e61e745078f2b14221f04360826512ae267c5f88e2115fd01ce00f89e10f3a283c3cf8a07002600044db80c7133e0bec03986150d8e0b9c72d80df141215740f5407381d2031c4cf8073130a1e8c00f89e10f3e281c00089b7141602bc50490f317f225045578e5881d300044db80c7133e007c4f0879d141e3cac1328a10818f01cc4c287a3003e27843cf8a07000226dc710809b012501ce00f81dd00e6267c1288a110cfe19ec4f9800d141501ce0ee801f13c21e745078001136e0ad403986c720ea3a3443a89471ed101ce00f89e1000226dc3ce8a0f14160e6c5f581e917c6284200fc79d141e1e7c5038013000226dc041898500e602544f9801f00ae01f43458b511426267c15180c71412089c87980e90cfa282c02a82eb21761c140b381c5178a1efc36786cd06ce254c40086a91236235a074c073003e015c50980c70f3e43cc1138001012a1f643458a3720f628244b4807d133e020c5a889b713e626143ce8a0f140e004c0748a0b00aa0bac85d8a870e0a05dc0e287bf0cca1af44aa841d033222ec09040e99d8a2ccc60a82de818f01cc00f80c18d162d52040c86d1b69007e00089b700e602544f98083130a1e74507879f140e004c508867f0102006c3ed855d116e22fc4cf8a0b05461cc400f8615031623e2040c9f31412020c4c28a110cfe1e74507879f140e02041b740b380261f3c3ed8a1310e6282204acd830d1e1f6410d83ae80e7020c3ce8a0f0f3e281c0098001136e037c50280b30182267c151809500ae09547fe8a131412288c7b6896902ae2e5c03986a911a1025600089b7010602cc060899f054628143cf80df130a1e745078a070026284426a8a0b1c3e02544b48799141233bc50982b9044503063cc807d005902ce00089b7140a1e7c06f8083130a1e7450789f301661e6403e8a13142208341d28b91141225544548fa5164a153c66440b393e600044db879f01be020c4c2879d141e267c15180b31416185433e84d502720904508409b8736153c2ae809a816f1f6c056409b8aca05e45024087936e2784595895b0fee255444088750736004c04389a503aa42741518bb905f6058c19881ab02fe0f243488ea2810f077450289b701be27845958955164a22040b2807700f2256c3fb88750026267c0ab82a317720bec56b8e71120e021c0b6825f1a8200c2043c64b140e004c043861d12a6160a043ca2301be26dc0b185831eda02244aa8881164a283450280870a6a10bc53a408791860b8c7be89e280e7148407a853480db284c02b81cd024e28e433a898c809b2b340b5401f9bce2cca00eca0d077e26145088c2505121e1c3868675001a2554136853f13e62c9422b853a800f076c50940018f3a02dc3cc8a13130a1e7c0008007077e00742ae8045003e00341d18c24808b1f5c6068af90066267a00fc9f3141e004c5088f2b00861b0433f828912d22e5469e8c691246267c1a38857062a0e1c168401d9426281c8798227141e004c6438a11003a0e8c2af869f1cc22c5c7df8bc4803b28241df801300c641ec4b48149178217ac1af88eb133e2abc12880b11419001e3cc8a130002283c3cf801313c20f1418d8f1921e6089c0d58c871422429c054866b1f45000619a879f016e1e640008a13140a08345078985003a267c003808713c200b4508828913e61b0433f8fca803b0cd43cf8a07016e1e6450980df041a000400e8a05141e261415a801f14221b046f0895512a630545cf8acd0e62297450589e10052028c1e8401f8f3e281c3cc8a130b2a02dc4c282db066a1f5c6fc880313e625a4808800f06160134022853f0d3a36bc38f871d022623441d58acd003e2972026c79f140e284c2ca8593016e2614009806700da01c4039804d13c101ce00f8a5d128e250443a8b25155e233c40c8187047500765028a0f130a004c04d80730fae37e440189f312d240441868087133e03045fc894712822c9455788a5119e206429a801d0302057a043c7d7100637e44f99011141e021c18a8861048a2834730866b00ce07fa000ca13041a037c5078985140e004c8798a09013601cc000899f062a09445068e6101623b145e2895514160d1c592869520fa197c77b84a11ab640d444a8ee280e7004c16d807313c2250411880e88003321c5fc835f060e25045e28aaf114a1c74000857d0af6007411d80c7092206043f240bd817a36b205bc799063a) (ReplayFast.packedGroup 6 0x1a629580190082082402b8a11215a016406f8a07008a051c031c795002600044e68f2b130a27cc5058a0f14e201ec30a89210212247a00cc0090a5642b46a0805714220cac02c80df140e004c02285b90002273400c89b702a2314c19c80bd0d3a25544a9895907f61074033807700f2220444588f316ba04ec031866503563a543ca9089099a27841e380690a0616346fe40698556315c19f81730fd2032410b880c80c71a44799401980ae1e54004852b215a3504195800100b2281c7958e090a7e25540338b2515322b7470a8c7b03a62a8c1dd8019083a425405f87810cc1016602285b90a5601f402c87971422004c0048001139a284c3ef804113c2282c3688ebe80b31e5c029c07d00a214ac0048093005a1f7c7ca4051808a14ac00089cd05f20cac18a89b702ae04b2026c00900ae00cc2af850e808b00245044043800227341cb8f208067283402b8a13003b14ac0048001139a004c4f08a09130a033c4f9894f0cee2b6c4a3894b129a304c44088bb11e61fdc61989b700c625a483d830d001e3bf408f807e802327a4517898d12e22b047c94009803600044e6801313c20e5c1a780090022267c00e825100a238845088a0b0aba1b447678c8f1e561e6c106401d819e2834503801d0a9e15742b18a0513e610a405e401d80361e8c7b587b91849004600489e100b2004403489688023006c00089cd0016226c43f8691069e0e5c04f830907920f2c13d8011136e065418b8b9280230c2467d80a10a01002600089cd003627844c28009133e0164005889b1bae284400889f912d1004600d8001139a27844c28009133e002c44d8dd7142209544f98397069e0c1c1e4827d0796254c46882a500b2068c0608a0515c6038c1748555101a060402980a1083e1fa2004c01b130a00044e689e1069e0e5c00987a3056a002404589f3003a25a4186800f002228440fc82891dba19fc2fa83c9113a226c44f8857159a2fc45cc8adb18c603440b48a0f03261e6c4258a070b2a2012008c01b130a278400487a3011600744b4830d0aba00044e6834f072e004c1288385008a033c5068a0b136e281c7a08e5d036a32f44408721002222744aa86d907820bda00ec0430fae02aa004c01b130a27840098001139a28140048301061a26dc4b48e51100619ac3eb8a1115e6283c00e80cf141a281c10680df00de3af200ec01b10061f5c5088001139a27841a78397002602743cd8a0b041a1b446474009803628144c28001139a27841a783970f4600244db803312d200741288a11005a07e414489f314160f2480886850231007600d89e1130a00244db8033062a281400089cd072e1e8c0678245140e083406f80670d3a00742a780448067006c5028001139a0d3c1cb8e51100619ac3eb8a1103f20a245798a0b0792283c04e879b113228345038aaf0f0d002600d8001139a27841a78397001202ac3eb8a1103f22384505809d1419002615582db140a27841a7839700262a744b4887f11022b34445889d12aa392456d8da515c60d44004401f800227344db82ab1c1a33ec6b79044801312e417b4001809a28140398985003e28340048001136e0bf4019879914261dec05882a3003e01343ce81b50f3e037c5038a0f1f32235c0e4887f13e63ff45b740338066026a039c07301062782047c32d156d00ce004801f003600cc041808f003e002400089b7054601343ce879f01be283408382550195023e004801b0ef6007c0198001136e0a8c026879d0f261e7c04180df1f32398450689850cd61fba004c07313c2002405b899f00361e8c00f8001009a26dc3cf808301be28340a981068013026c058899f0fb22ae402b8a13009a007c3ce8ccf06d60c946088e7d153e05fc80e8b9b20aa300c335869f00121de431688f90a3e0e3c1f68345024a023a058c07313c1026e3cc8a130f3a013400f829d2052254c566879d0f3e283c04d8a06811f02d424b407386de00044db839b011e25544408b2500e61e7482a8001136e0e6c026801f00261e7c5038a0f141a037c10680f70d82267c50880b113e603b477b40b18f3a007c730879f009a000412a901b1eda0402039c001136e0e6c039808f803e1e7480340738026254c5668001136e0e6c00f804d0f3a1ea43d580f906c21e7c7308a07141e28147cc88350b26124471b80d5100101363ce804d011e015c5099055003e00040398b9b136e004c3cf8e61140e283c5068985141607143388bab1d76282448288b7056e267a047c799009a007c6124073809a007c04180730036157401987a3133e43dc6124073810627840268a0b003e28343ce8a0f0f3e281c009852b000226dc50480731e56284453880b10cda11442af8ae5133e0a8c04785270a52087c47d8913182e2a340fd8c3681631e745088a711e562824505801f141a1e7c503801313e619bc439836e80e701343ce8001136e015c50990551cb501360268083009a1e7c00f879d000201cc0628f2901610316039879f140e007c3ce8001136e283c506898514220f544828acd06de026e5088a090026088a039c04d0f3e281c009801f0f3a00044db801b0aba2b2c1c2866b141e28344c28a11018a34da026c79f140e004c00f879d000226dc026809b00e6006c2ae8385141e28347cc8985142239844fe80c5175501ce04d804d00e502c61138a0f141a))) (q (q (ReplayFast.packedGroup 6 0x26dc0038045001227340a8814b142202242608013133e27844f990d512d20d244508149003207c43f888f3014a00fc5f640338002002400289cd00262aa48118033004a00144db855f088215242a280670b5e2784852899e8067001c0008009000a00944e68151008a033c50385b3031e1f1a012c025000e00140228009000227340198039133e278450682a50692030c24683a312d2130409a825b130a27cc6fd889d113e215c43a88bb17e211b43944039800e2842019c025000a192c0038045001200044e68a11133e2784067870d140e07c44b481ef0ac208cc5054025800e00140048001139a00341528025019e037c0198a11140a288c01c89f31d2e241c0d64039941a033c5038013008a00242148673089e3a6c62d90f2806700044e6800d00220112012c009001a004c00089cd091a000a008c9e1204a2812006c005133d001e0048057142600044e68005008a267c4f0800b072e226c4a990d51b9e375458385af053a36ec2b08090800b01140048001139a001c006832b000a015c44a8a130026033c8798a0d13e6278456d8a07128e2c942d88a0520f200ca002c007019e281c006832b0022241c35680051e5628440228001139a27845058a71130a16cc27d4011800a3cac0068a11000e01140048001139a033c5038a0d13e6283c7cc86730022414c02881230d3629c2008c9f31a82037c5028a231a610036003800d009a00940088007001200044e6805721ee284c01b8013019e27841138ebc804b00440068009004a15a487b4025800e0034026401f80120a72008c007000a003400f802500660024000829d20c200bc0084025803e00340028007000208da00fc00500ae3cac02f800d800e00e4021800d062a033c012801e808700e434c8007065210dc05c819f019e190c00f400d80720ad40228009001a015c0308052801b003401cc039000e283201cc0430072281a021c007001200ba01cc56b0072016418a8005008a283c4f089691416261400f80571e56284435f8c591802010a02cc039062a15ac0028007001200044e68ae518ba283c4f08a0b003e153c5028a2300ae398429f837f14220e5c5c180670c9e3bc201cc56b000a001c004800100720ca45728c5d12d2153c06f8a23053500e64c28001139a337c10e8001139a26dc155856b000a001c5368883121201645cd87a300ae3cac0368baa800b001400380cf00721e54029cfed00b100e600089cd000e033c5038013000a011400480390982014c02b8a1321e627844b4834f029216cc5e040538072001c002804d819e281c0228009000227342d984c113c225a4508839702922d7458087c280730c5400380cf000a1e5400fc013001200044e68a1321e627841a78adb129a1fdc00f8c5d175e1a7c19b401f8026002400089cd13c22b6c4a588f3008a25a40a48f6d053a17aa008ca13008a281c2c7800700022734004829d0386007c4a98acd0072153c3c7869500221de456d8e6b0aa6278a01cc95b0fee25644798955164a163c13985210b620a5c4b38d4f13bd007e000800700120be419483150066054414e801f1746334a002c045001200044e6879b0026281c2d98063000a001c02e87fb2036011400089cd00ae2844506870d00b5001600089cd00121a9c00380450072033c4838a070b6601a44db8cd312aa254c4ab8b25173e231c5f8806f00ae004c508804d20a619ac0ad83390a4e14a44f98a0b141a37ec38680e51906302411c86d3019a001405d8052809b281c06f804c80df011400380cf140e16cc483832b0012043c2b084be80d3011400380cf140e16cc483800900022734100801301be013402b8063942643cc165404d801201142d980010c12091a01cc007001200e40678a230f2a002400089cd142643cc00982ca80730004004832b000e0114100804d1422033c50385b320b62832003c0070072015c020c7951e5500e6020800700ae00e4027868520a6029c02fc0450002273402dc0511421014e0c8858d0afd00e60038057142201040228001139a00e4856814b00a327844f981b7130900e60038797140e0144020800700ae029c01c804480a3001c3cb8a070082015c05380450982002400089cd091a26dc4f08a610b66256447980ff16b900e62d9862880330c0c0a48b2b12aa25644ad888111e61fdc55a85ef1b7a0e6414184fd0501001e00c8a0500a209340298691001200e40098a13008a001c3ef8af9006e28443cd80848073014c3428691049a000450980090fbe2ed402d803900260b9201cc001139a2504557803918a9016e00089cd008a002450380110b1e16cc3bc805e80a70934004805b011a014a02dc24d00121f7c4304053a0a6093410e805280b3002400089cd19be0842029ca13008a002400089cd0fbe1e2401b801313c2171c4b44051a15a010403e80a68083281400cc045001200044e6801300b2281c00c8a1321e609444f08a1115b6252c47988db13e642b402940198a56002400c805700821a1402d80630ad21bf41c18051017200a2020c057142214ac00480191eda016406f8a07008a16e400089cd008225a44f0812b136e0c5433380f11309018e028878e808314ac0048019008a16e42b48e210c5100664f0852b003201041048009215a350402b8a1100b2037c50380450b7200044e6806916ba23b4463843300c5) (ReplayFast.packedGroup 6 0x19ac0078d4d1ada202200ac0cf001628240018009000a1e6c01d8a0f022a2612006c0cf001600245088a09000a000c1928001139a00343cd803b1e56283c4c28a610d8219fc4db8d59006a24845dd8a0a801b002c0028003064a00242288001139a0a742b48b0d0f863884736803d136d002e0028003064a002400089cd116e22a47d28a050a9e25a40058985001a26dc7f282ab02ae0c141708885110221944aa90bf1b5e2834503809914222f8c413400d8036002c4c28003000a3e944b488a90a9e411c33588b70fb60c9400089cd001a02647278a111416123c02586d1071e13340fa80150f363cac5078dd30f8100565028013140e083434e8dad191e01c44a9835906ae202452a8acd021a35ea006c00d0006002c00288b7140a3e944549047064a00240678a0d048a281c06d8b2512aa0dd434a87871421003600180051f4a1f6c45b83251cca025a005c01b0f46001400190470d2208f45fb40038002002c00180050fb60034569811080170034002800b211a0052005c0030012114400089cd1426267c508800b11da254c00b8d41053a129c5c88826802f00044e68a13133e002c476887f054a2824001800908a237ec006801502961234011907b12d226dc2f882ff19f6028408540158032000e00a800d000a02a41978002802b00340048451000a028c02b8a13000a0034345879312d2002400a8985001e267c1858001139a002c42a8a0b20ea00ac33e81ed10ee06ac47f81e301de283a00ac00908a20014006868b0f26005c11e80268007015c509800d000a1f644cf80031c9e282c3458791000227341aa82a50012114400b8969004e15a401b9075130a0c2c09b4003800a00044e6832d000500460d48e8a801b033c008800d00121144002854f09820cbc00a806b00aa006200ac00d0bbe00142a7800908a213041978ab7002600044e68c251bd22aa2008c00d002a00744cf8a130022003200ec79500ae28440048a0d141619bc5038a0f1e5629c40914015801a001400a8a1300ae0c9c00cc001022100564cf80118002273400588ed0bbe00242288005094e2ae4001400d801a2824506855d000a1f6c0048451002a28441c28de9015a3ce4008401580361e8c00287db00021cec6128cc5022100464b48001139a006c4cf800b10aa0d541528013000a1f6c5038009077e28441c28de902b6282c4c2802b20ea003c18581a710e207b446e89b7102e06bc447891b01010036504899f141a281c5028001139a006c00588d10012001472a80b7202100264f98013000a00044e680090d32089400689b7002200a473e8aa8802300044e683a1000a1a641128e1f065a31d4668854f053a28144b481570d3a0084503899f00ca00ba006c0050d3200044e6831b045608c45558cd1019e00a45098a07140a2834508878712a63c34005899e8013003400c8015000a00044e68009155600447d34009801200540098001139a1a7c61287a300362aa200ac0050032005434f90a68033002400286a315722aac6124009800a0c6c3478f2300120264069802c8013001418d8f2314261a3c0088a090012281400089cd133e3e9c00581cb12a603ac5ad4011800a158c1da400d8012001400089b7001a00445098a0b0032055412a8153022100665028001139a0e841558013000a0a745048b3d12aa254c60a8881164a2b34445800b196636940f9899f10021f8c84d8325013222ac7b6896902ae284429c8b971da61b441fc877116f6102c0b486328023004c0028001139a0ef4846811d155100364db8009000a033c0068c2506da01d47b68a23019e037c0098001139a28144b4815b16e5003600480cf01be004c00089cd04aa288c0ad83388013004c0028001139a157c0048de9182209545544009800a002404a855f002600044e68c2506da023c3408075155100262af800506363fa41d18bb31849001e2c788c7159a00044e68c6519662004556891b0afa0cec30e80c880071dec001400593c200944db800d000227341a48045003e1df4002889d128e25545b485fd1baa17943d68d61140d001600c8a05001a00044e680450032004401289b7001a0bec00089cd072201140038349167a256c3fb83c904f621d400f877d184622040028c2b118616e40d5817f003a0064004833104161a440678086803f007c01289b7008a001c00682fb000227341a48391003a077400c80051856002450c8a3d1ee205f459e812d174e25c44aa895312b601e403b8b2511161fdc19f825f02de241c4fd855100621c3408d401f804a26dc00089cd003e2c340198954803f006400f4033804a26dc00682fb000a00046158881118606ac43a8039139a0d241c8801d00320024586817512b600cc3fb8db0807300944db8045001a0bec00089cd06920e4400e8019000a30ac2dc8b3d12aa256c5d388750fee06ac1e4827b002200ce34d8001139a0cc4105801302fe308a00ec0130071006600e803f0032192c06780250d36013c8018052803b00643258033004a26dc003800913fa007450987951e56284432580ae807f00044e680190c96033c5038025136e004c01980051856001c0228009009a2aa42d98a1119a61c344aa8953200622045cf888b0c3a19ac0ad86550ca627cc4f0899f084e045a00cca0d0026006401cc005001200047e840198066001400080251856)) (q (ReplayFast.packedGroup 4 0x384142400f801a2844509800714161b44004867908a2002c6fd8a090002273461280c3136e313c795879b050a2cc406e4007801a28440058013000600240028001001e284c50480150022414c0cb866b0d0a26140678a0d0092281c113870d01ba02cc4aa89530daa2e7c30f800680230034508800f1426002c00484511bf628240018d41140a0e245068011140e1e6c6458a0f074a261200ac00b141200340028003064a00245da8e4f053a28140678a0d140e43cc227400f800a000c19287cf0d020dec19380d7016a0b4a006c00908a2002c83d8013000a000c19282b5077e00044e68a0912d2003402b87d91cfa2a7c61680991426056c505866b130a033c5068ea5140e089c60480f3182a2e7c5bf8d270366003c4a0894b155e23cc3e181451a31003e00089cd1966294c53387c314aa2564479834a801b0024228800b1bf62844001800500020034509879714fe04a4335817b04f603744ab8bf100821d42006c00b001211446fd8a1112d2282483d8013000600044e6800d140e129c0ae88ef11da1b4436b86d511762b345058cb31002322c45589850cfe3d42006c00b001211446fd8a1112d2282483d8013000a000c1928001139a033c006895512a6255c4ac88bb159a2fc44798d39002a0a7450285690bde38843c7813f130a) (q (ReplayFast.packedGroup 2 0x284c5da854f019e0a7450390f301be282477b88d1164a2b3446388ef12aa10cc6204007801a00140078fe7000e284400580091412282c50284ad141a42343ca898514e2011c507400f9426003c502800b001228440038a0b0da219e450488d31e561e6c005800908a2003c6a08a111426001c50586d11412) (ReplayFast.packedGroup 0 0x28003064a00242288001139a004c005800d000e015c3ec8c110132)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1831831 : (runProg 6 (evenMask 217) (s1831831,get4 s1831831 0) p1831831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h42 h59 h60 h63 h64 h106 h123 h125
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have u124 := (R (R (R Z4120 u42 42) u60 60) u106 106)
  have good : Claims4 f s1831831 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3375,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z987,Z4109,Z987,Z987⟩,(R u65 Z1679 65),Z2472⟩,⟨⟨Z501,Z3575,Z501,Z501⟩,Z1172,Z1850,(R Z2668 u60 60)⟩,⟨⟨(R u70 Z670 70),Z3783,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1380,Z2023,Z2804⟩,⟨⟨Z847,Z4035,Z847,Z847⟩,Z1525,(R Z2302 u61 61),(R u124 Z3095 124)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3422,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R Z1027 u5 5),Z4130,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1748,(R u57 Z2505 57)⟩,⟨⟨Z528,Z3618,Z528,Z528⟩,(R Z1215 u72 72),Z1890,(R u124 Z2691 124)⟩,⟨⟨(R u7 Z706 7),Z3827,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1412,(R u57 Z2076 57),(R u63 Z2823 63)⟩,⟨⟨Z889,Z4053,Z889,Z889⟩,(R u63 Z1547 63),Z2369,(R (R u125 Z3155 125) u127 127)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3469,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1089 70),Z4153,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1780,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z579,Z3661,Z579,Z579⟩,Z1292,(R u70 Z1944 70),Z2755⟩,⟨⟨Z749,Z3873,Z749,Z749⟩,(R Z1451 u61 61),Z2205,Z2863⟩,⟨⟨(R Z924 u3 3),Z4071,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1589,(R u63 Z2396 63),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u106 106),Z3522,(R (R Z469 u66 66) u106 106),(R (R Z469 u66 66) u106 106)⟩,(R u7 Z1129 7),Z1825,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z619,Z3739,Z619,Z619⟩,(R Z1345 u59 59),Z1979,Z2780⟩,⟨⟨(R Z789 u72 72),Z4017,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1496,(R u124 Z2259 124),Z2907⟩,⟨⟨Z956,(R (R Z4091 u42 42) u106 106),Z956,Z956⟩,Z1626,Z2436,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3382,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z998,(R (R Z4115 u42 42) u106 106),Z998,Z998⟩,Z1705,Z2482⟩,⟨⟨Z507,Z3589,Z507,Z507⟩,Z1181,Z1858,Z2677⟩,⟨⟨(R u70 Z677 70),Z3789,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1387,(R Z2034 u8 8),(R u63 Z2808 63)⟩,⟨⟨Z858,Z4039,Z858,Z858⟩,Z1530,(R Z2324 u105 105),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3428,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R Z1054 u69 69),Z4135,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1754,Z2560⟩,⟨⟨Z550,Z3633,Z550,Z550⟩,(R u57 Z1226 57),Z1905,Z2706⟩,⟨⟨(R u71 Z720 71),Z3833,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u124 Z1416 124),(R u57 Z2083 57),Z2838⟩,⟨⟨(R Z897 u66 66),Z4057,(R Z897 u66 66),(R Z897 u66 66)⟩,(R u63 Z1553 63),(R Z2378 u106 106),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3483,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1100 70),Z4160,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1789,(R Z2593 u122 122)⟩,⟨⟨Z590,Z3689,Z590,Z590⟩,Z1306,(R u70 Z1951 70),Z2759⟩,⟨⟨Z758,Z3877,Z758,Z758⟩,Z1482,(R (R Z2220 u105 105) u123 123),Z2878⟩,⟨⟨Z931,Z4077,Z931,Z931⟩,(R Z1609 u64 64),Z2404,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩⟩,⟨⟨⟨Z475,Z3545,Z475,Z475⟩,(R u71 Z1144 71),Z1830,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u6 Z635 6),Z3757,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1354,(R u71 Z1994 71),Z2785⟩,⟨⟨(R u1 Z795 1),(R (R Z4021 u42 42) u106 106),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1502,(R Z2271 u106 106),Z2911⟩,⟨⟨Z973,Z4095,Z973,Z973⟩,Z1634,(R Z2456 u64 64),Z3321⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3388,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z1002,(R (R Z4119 u42 42) u106 106),Z1002,Z1002⟩,Z1725,Z2487⟩,⟨⟨Z516,Z3596,Z516,Z516⟩,Z1194,Z1869,(R u124 Z2682 124)⟩,⟨⟨(R u7 Z688 7),Z3801,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1403,Z2048,Z2813⟩,⟨⟨(R Z868 u2 2),Z4043,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1535,Z2333,(R u124 (R Z3103 u123 123) 124)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3436,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u6 Z1063 6),Z4141,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1768 u3 3),Z2565⟩,⟨⟨Z557,Z3642,Z557,Z557⟩,(R u57 Z1234 57),(R u6 Z1920 6),(R Z2721 u61 61)⟩,⟨⟨(R u71 Z727 71),Z3840,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u124 Z1421 124),Z2188,(R Z2853 u127 127)⟩,⟨⟨Z903,Z4063,Z903,Z903⟩,Z1566,Z2383,(R Z3184 u64 64)⟩⟩,⟨⟨⟨Z421,Z3505,Z421,Z421⟩,(R u7 Z1113 7),Z1799,Z2607⟩,⟨⟨(R Z601 u5 5),Z3718,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1317 u89 89) u122 122),(R u7 Z1965 7),Z2764⟩,⟨⟨Z766,Z3881,Z766,Z766⟩,Z1486,Z2228,(R Z2884 u64 64)⟩,⟨⟨Z939,Z4081,Z939,Z939⟩,(R Z1613 u64 64),Z2413,Z3304⟩⟩,⟨⟨⟨Z481,Z3563,Z481,Z481⟩,(R u71 Z1152 71),Z1837,Z2651⟩,⟨⟨(R u6 Z644 6),Z3761,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z2003 71),Z2792⟩,⟨⟨(R u1 Z806 1),Z4025,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1511,Z2280,(R u57 Z2926 57)⟩,⟨⟨Z977,Z4100,Z977,Z977⟩,Z1639,(R Z2461 u64 64),Z3333⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3412,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1013,Z4125,Z1013,Z1013⟩,(R (R Z1744 u66 66) u106 106),(R u57 Z2497 57)⟩,⟨⟨(R Z524 u67 67),Z3614,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1207,Z1880,(R u124 Z2687 124)⟩,⟨⟨(R u7 Z700 7),Z3816,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1407,(R Z2060 u72 72),Z2818⟩,⟨⟨Z878,Z4049,Z878,Z878⟩,Z1539,Z2345,(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3443,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u6 Z1073 6),Z4147,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1774,Z2580⟩,⟨⟨Z574,Z3653,Z574,Z574⟩,Z1286,(R u6 Z1925 6),(R u125 Z2734 125)⟩,⟨⟨Z735,Z3854,Z735,Z735⟩,Z1433,(R Z2195 u59 59),(R Z2858 u127 127)⟩,⟨⟨Z913,Z4067,Z913,Z913⟩,(R Z1583 u127 127),(R u63 Z2388 63),Z3199⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u42 42),Z3512,(R (R Z443 u2 2) u42 42),(R (R Z443 u2 2) u42 42)⟩,(R u7 Z1122 7),Z1812,(R Z2619 u59 59)⟩,⟨⟨Z610,Z3724,Z610,Z610⟩,(R Z1321 u122 122),(R u7 Z1974 7),Z2770⟩,⟨⟨Z781,Z3885,Z781,Z781⟩,Z1491,(R (R Z2249 u42 42) u60 60),Z2891⟩,⟨⟨(R Z948 u67 67),Z4085,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1619,(R Z2432 u127 127),(R u124 Z3308 124)⟩⟩,⟨⟨⟨Z493,Z3569,Z493,Z493⟩,Z1158,Z1844,Z2659⟩,⟨⟨(R u6 Z653 6),Z3775,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1375,Z2016,Z2797⟩,⟨⟨(R u65 Z824 65),Z4030,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1519,Z2294,(R u57 Z2951 57)⟩,⟨⟨Z982,Z4105,Z982,Z982⟩,(R u1 Z1655 1),Z2468,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3376,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z988,Z4111,Z988,Z988⟩,(R (R Z1687 u105 105) u113 113),Z2473⟩,⟨⟨Z503,Z3577,Z503,Z503⟩,Z1174,Z1851,Z2674⟩,⟨⟨(R u70 Z673 70),Z3784,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1381,Z2025,Z2805⟩,⟨⟨Z850,Z4036,Z850,Z850⟩,Z1526,(R u125 Z2305 125),(R u124 Z3096 124)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3424,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1043,Z4132,Z1043,Z1043⟩,Z1749,(R u57 Z2506 57)⟩,⟨⟨Z529,Z3619,Z529,Z529⟩,(R u57 Z1220 57),(R Z1900 u69 69),(R u124 Z2693 124)⟩,⟨⟨Z709,Z3828,Z709,Z709⟩,Z1413,(R u57 Z2078 57),(R u63 Z2824 63)⟩,⟨⟨(R Z892 u66 66),Z4054,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u63 Z1549 63),Z2371,Z3158⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3470,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1095 70),Z4154,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1783,(R Z2590 u113 113)⟩,⟨⟨Z580,Z3663,Z580,Z580⟩,Z1293,(R u70 Z1947 70),Z2756⟩,⟨⟨Z751,Z3874,Z751,Z751⟩,(R Z1453 u61 61),Z2214,Z2865⟩,⟨⟨Z926,Z4072,Z926,Z926⟩,Z1593,(R u63 Z2398 63),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u106 106),Z3524,(R (R Z472 u66 66) u106 106),(R (R Z472 u66 66) u106 106)⟩,(R u7 Z1130 7),Z1826,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z627 u69 69),Z3746,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1346 u59 59),(R u71 Z1988 71),Z2782⟩,⟨⟨(R Z790 u72 72),Z4018,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1497,(R u124 Z2266 124),Z2908⟩,⟨⟨Z962,Z4092,Z962,Z962⟩,Z1628,Z2437,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3384,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z999,(R (R Z4116 u42 42) u106 106),Z999,Z999⟩,(R (R Z1715 u2 2) u42 42),Z2483⟩,⟨⟨Z510,Z3591,Z510,Z510⟩,(R Z1184 u8 8),Z1860,(R u124 Z2678 124)⟩,⟨⟨(R u70 Z679 70),Z3791,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1389,(R Z2035 u8 8),Z2810⟩,⟨⟨Z860,Z4040,Z860,Z860⟩,Z1531,Z2329,(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3432,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1055 u69 69),Z4136,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1757,Z2562⟩,⟨⟨Z551,Z3635,Z551,Z551⟩,(R u57 Z1229 57),(R u6 Z1909 6),Z2707⟩,⟨⟨(R u71 Z721 71),Z3835,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u124 Z1417 124),Z2170,Z2839⟩,⟨⟨Z898,Z4058,Z898,Z898⟩,Z1555,(R Z2380 u106 106),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3495,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1102 70),Z4163,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1794 u67 67),Z2594⟩,⟨⟨Z593,Z3690,Z593,Z593⟩,Z1307,Z1952,Z2760⟩,⟨⟨(R Z760 u8 8),Z3878,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1483,(R Z2221 u123 123),(R Z2880 u64 64)⟩,⟨⟨Z933,Z4078,Z933,Z933⟩,(R Z1610 u64 64),Z2409,(R u124 Z3301 124)⟩⟩,⟨⟨⟨Z477,Z3546,Z477,Z477⟩,(R u71 Z1146 71),Z1834,Z2647⟩,⟨⟨(R u6 Z638 6),Z3758,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1356,(R u71 Z1997 71),Z2786⟩,⟨⟨(R u1 Z798 1),Z4022,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1508,Z2276,(R u57 Z2916 57)⟩,⟨⟨Z974,Z4096,Z974,Z974⟩,Z1635,(R Z2458 u64 64),Z3327⟩⟩⟩,⟨⟨⟨⟨Z187,Z3390,Z187,Z187⟩,⟨Z1003,(R (R Z4121 u42 42) u106 106),Z1003,Z1003⟩,Z1731,(R u57 Z2490 57)⟩,⟨⟨Z519,Z3602,Z519,Z519⟩,Z1198,(R Z1874 u5 5),Z2683⟩,⟨⟨(R u7 Z694 7),Z3803,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1404,Z2051,(R u63 Z2814 63)⟩,⟨⟨(R Z870 u2 2),Z4044,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1536,Z2337,(R u124 (R Z3104 u122 122) 124)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3437,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1067 6),Z4142,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1769 u3 3),Z2566⟩,⟨⟨Z559,Z3644,Z559,Z559⟩,(R u57 Z1235 57),(R u6 Z1921 6),(R Z2722 u61 61)⟩,⟨⟨(R u71 Z729 71),Z3841,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1422,(R Z2191 u59 59),(R Z2854 u127 127)⟩,⟨⟨Z905,Z4064,Z905,Z905⟩,Z1571,(R u63 Z2385 63),(R u125 Z3186 125)⟩⟩,⟨⟨⟨Z424,Z3508,Z424,Z424⟩,(R u7 Z1116 7),Z1800,(R Z2615 u59 59)⟩,⟨⟨(R Z602 u5 5),Z3719,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1967 7),Z2765⟩,⟨⟨Z769,Z3882,Z769,Z769⟩,Z1487,Z2230,(R Z2885 u64 64)⟩,⟨⟨Z942,Z4082,Z942,Z942⟩,Z1614,Z2415,Z3305⟩⟩,⟨⟨⟨Z484,Z3564,Z484,Z484⟩,(R u71 Z1153 71),Z1839,Z2653⟩,⟨⟨(R u6 Z647 6),Z3762,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z2004 71),Z2793⟩,⟨⟨(R u1 Z811 1),Z4026,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1512,Z2283,(R u57 Z2927 57)⟩,⟨⟨Z978,(R (R Z4102 u42 42) u106 106),Z978,Z978⟩,(R u1 Z1644 1),Z2464,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3413,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1019,Z4126,Z1019,Z1019⟩,(R (R Z1745 u66 66) u106 106),(R u57 Z2499 57)⟩,⟨⟨(R Z525 u67 67),Z3615,(R Z525 u67 67),(R Z525 u67 67)⟩,(R Z1210 u72 72),Z1883,(R u124 Z2688 124)⟩,⟨⟨(R u7 Z701 7),Z3817,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u124 Z1408 124),(R Z2061 u72 72),Z2819⟩,⟨⟨Z880,Z4050,Z880,Z880⟩,(R u63 Z1541 63),(R Z2351 u42 42),(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨Z368,Z3445,Z368,Z368⟩,⟨(R u6 Z1074 6),Z4148,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1775,Z2583⟩,⟨⟨Z575,Z3654,Z575,Z575⟩,Z1289,(R u70 Z1935 70),(R Z2749 u113 113)⟩,⟨⟨Z739,Z3861,Z739,Z739⟩,Z1434,(R Z2196 u59 59),Z2859⟩,⟨⟨Z916,Z4068,Z916,Z916⟩,(R Z1584 u127 127),(R u63 Z2390 63),(R Z3210 u122 122)⟩⟩,⟨⟨⟨Z450,Z3515,Z450,Z450⟩,(R u7 Z1124 7),Z1820,(R Z2620 u59 59)⟩,⟨⟨Z612,Z3730,Z612,Z612⟩,Z1322,(R u7 Z1976 7),Z2771⟩,⟨⟨Z784,Z3886,Z784,Z784⟩,Z1492,Z2254,Z2894⟩,⟨⟨(R Z950 u67 67),Z4086,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1622,(R Z2433 u127 127),(R u124 Z3309 124)⟩⟩,⟨⟨⟨(R Z495 u3 3),Z3570,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1163,Z1846,Z2660⟩,⟨⟨(R u70 Z661 70),Z3776,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1376,Z2017,Z2800⟩,⟨⟨(R u65 Z830 65),Z4032,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1520,(R Z2297 u61 61),(R u57 Z2953 57)⟩,⟨⟨Z984,Z4106,Z984,Z984⟩,(R u1 Z1656 1),Z2469,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3378,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z990,(R (R Z4113 u42 42) u106 106),Z990,Z990⟩,Z1693,Z2474⟩,⟨⟨Z504,Z3578,Z504,Z504⟩,Z1176,Z1852,(R u124 Z2675 124)⟩,⟨⟨(R u70 Z674 70),Z3786,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1383,Z2028,Z2806⟩,⟨⟨Z854,(R (R Z4037 u42 42) u106 106),Z854,Z854⟩,Z1528,(R u125 Z2316 125),(R u124 Z3097 124)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3425,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1051 u69 69),Z4133,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1751,Z2511⟩,⟨⟨Z538,Z3620,Z538,Z538⟩,(R u57 Z1223 57),(R Z1901 u69 69),Z2696⟩,⟨⟨(R u71 Z714 71),Z3829,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u124 Z1414 124),(R u57 Z2080 57),Z2833⟩,⟨⟨(R Z894 u66 66),Z4055,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u63 Z1550 63),(R Z2376 u106 106),Z3176⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3472,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1097 70),Z4156,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1784,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z584,Z3670,Z584,Z584⟩,Z1294,(R u70 Z1949 70),Z2757⟩,⟨⟨Z752,Z3875,Z752,Z752⟩,(R Z1475 u89 89),(R (R Z2217 u105 105) u123 123),Z2871⟩,⟨⟨Z928,Z4073,Z928,Z928⟩,Z1595,(R u63 Z2399 63),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u106 106),Z3531,(R (R Z473 u66 66) u106 106),(R (R Z473 u66 66) u106 106)⟩,(R u71 Z1139 71),Z1827,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z628 u69 69),Z3749,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1347 u59 59),(R u71 Z1991 71),Z2783⟩,⟨⟨(R Z791 u72 72),Z4019,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1499,(R u124 Z2268 124),Z2909⟩,⟨⟨Z964,Z4093,Z964,Z964⟩,Z1629,Z2439,Z3319⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3385,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1000,(R (R Z4117 u42 42) u106 106),Z1000,Z1000⟩,(R (R Z1718 u2 2) u42 42),Z2485⟩,⟨⟨Z512,Z3593,Z512,Z512⟩,(R Z1186 u8 8),Z1863,Z2680⟩,⟨⟨Z682,Z3792,Z682,Z682⟩,Z1392,Z2042,(R u63 Z2811 63)⟩,⟨⟨Z863,Z4041,Z863,Z863⟩,Z1532,Z2331,(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3433,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1056 u69 69),Z4138,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1760,Z2563⟩,⟨⟨Z552,Z3637,Z552,Z552⟩,(R u57 Z1231 57),(R u6 Z1912 6),Z2710⟩,⟨⟨(R u71 Z723 71),Z3837,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u124 Z1419 124),Z2183,Z2844⟩,⟨⟨Z900,Z4059,Z900,Z900⟩,Z1561,(R Z2381 u106 106),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3500,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1103 70),(R Z1795 u67 67),Z2595⟩,⟨⟨Z596,Z3696,Z596,Z596⟩,Z1309,Z1958,Z2761⟩,⟨⟨(R Z761 u8 8),Z3879,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1484,(R (R Z2222 u105 105) u123 123),(R Z2881 u64 64)⟩,⟨⟨Z935,(R (R Z4079 u42 42) u106 106),Z935,Z935⟩,(R Z1611 u64 64),Z2410,(R u124 Z3302 124)⟩⟩,⟨⟨⟨Z478,Z3547,Z478,Z478⟩,(R u71 Z1148 71),Z1835,Z2648⟩,⟨⟨(R u6 Z641 6),Z3759,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1365,(R u71 Z2000 71),Z2790⟩,⟨⟨(R u1 Z802 1),Z4023,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1509,Z2277,(R u57 Z2917 57)⟩,⟨⟨Z975,Z4097,Z975,Z975⟩,Z1636,(R Z2459 u64 64),Z3328⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3401,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1004,Z4123,Z1004,Z1004⟩,(R (R Z1741 u66 66) u106 106),(R u57 Z2493 57)⟩,⟨⟨(R Z521 u67 67),Z3610,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1200,(R Z1875 u5 5),(R u124 Z2684 124)⟩,⟨⟨(R u7 Z695 7),Z3805,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u124 Z1405 124),Z2054,(R u63 Z2815 63)⟩,⟨⟨Z873,Z4046,Z873,Z873⟩,Z1537,Z2339,(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3439,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1069 6),Z4143,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1772 u3 3),Z2567⟩,⟨⟨Z566,Z3651,Z566,Z566⟩,Z1269,(R u6 Z1923 6),(R Z2725 u61 61)⟩,⟨⟨(R u71 Z730 71),Z3847,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1428,(R Z2193 u59 59),(R Z2856 u127 127)⟩,⟨⟨Z907,Z4065,Z907,Z907⟩,Z1572,Z2386,(R u125 Z3187 125)⟩⟩,⟨⟨⟨Z427,Z3509,Z427,Z427⟩,(R u7 Z1118 7),Z1803,(R Z2616 u59 59)⟩,⟨⟨Z607,Z3721,Z607,Z607⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1968 7),Z2767⟩,⟨⟨Z771,Z3883,Z771,Z771⟩,Z1488,Z2232,Z2887⟩,⟨⟨(R Z945 u67 67),Z4083,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1615,Z2419,Z3306⟩⟩,⟨⟨⟨Z487,Z3566,Z487,Z487⟩,(R u71 Z1155 71),Z1840,Z2654⟩,⟨⟨(R u6 Z648 6),Z3763,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1373 u123 123),Z2005,Z2794⟩,⟨⟨Z814,Z4027,Z814,Z814⟩,Z1513,Z2285,(R u57 Z2928 57)⟩,⟨⟨Z979,Z4103,Z979,Z979⟩,(R u1 Z1647 1),Z2466,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3415,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1022,Z4127,Z1022,Z1022⟩,Z1746,(R u57 Z2502 57)⟩,⟨⟨(R Z526 u67 67),Z3616,(R Z526 u67 67),(R Z526 u67 67)⟩,(R Z1212 u72 72),Z1884,Z2689⟩,⟨⟨(R u7 Z703 7),Z3823,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u124 Z1410 124),(R Z2062 u72 72),(R u63 Z2820 63)⟩,⟨⟨Z882,Z4051,Z882,Z882⟩,(R u63 Z1543 63),Z2357,(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3446,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1077 6),Z4149,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1777,Z2586⟩,⟨⟨Z577,Z3656,Z577,Z577⟩,Z1290,(R u70 Z1938 70),Z2753⟩,⟨⟨Z745,Z3866,Z745,Z745⟩,Z1440,Z2201,Z2860⟩,⟨⟨(R Z919 u3 3),Z4069,(R Z919 u3 3),(R Z919 u3 3)⟩,(R Z1586 u127 127),(R u63 Z2392 63),(R u63 Z3231 63)⟩⟩,⟨⟨⟨Z453,Z3517,Z453,Z453⟩,(R u7 Z1126 7),Z1823,Z2627⟩,⟨⟨Z613,Z3733,Z613,Z613⟩,Z1339,(R u7 Z1977 7),Z2776⟩,⟨⟨(R Z786 u72 72),Z4015,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1493,(R u124 Z2255 124),Z2898⟩,⟨⟨Z951,Z4088,Z951,Z951⟩,Z1623,(R Z2434 u127 127),Z3310⟩⟩,⟨⟨⟨(R Z496 u3 3),Z3572,(R Z496 u3 3),(R Z496 u3 3)⟩,Z1168,Z1848,Z2663⟩,⟨⟨(R u70 Z664 70),Z3778,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1377,Z2019,Z2801⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4033,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1522,(R Z2299 u61 61),(R u57 Z2955 57)⟩,⟨⟨Z985,Z4107,Z985,Z985⟩,(R u65 Z1670 65),Z2470,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3380,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z994,(R (R Z4114 u42 42) u106 106),Z994,Z994⟩,Z1696,Z2479⟩,⟨⟨Z506,Z3579,Z506,Z506⟩,Z1178,Z1857,Z2676⟩,⟨⟨(R u70 Z676 70),Z3787,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1386,(R Z2033 u8 8),Z2807⟩,⟨⟨Z856,Z4038,Z856,Z856⟩,Z1529,(R u125 Z2318 125),(R u124 Z3098 124)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3427,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1053 u69 69),Z4134,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1752,Z2541⟩,⟨⟨Z542,Z3632,Z542,Z542⟩,(R u57 Z1225 57),(R Z1902 u69 69),Z2700⟩,⟨⟨(R u71 Z717 71),Z3830,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1415,(R u57 Z2081 57),Z2836⟩,⟨⟨(R Z896 u66 66),Z4056,(R Z896 u66 66),(R Z896 u66 66)⟩,(R u63 Z1552 63),(R Z2377 u106 106),Z3178⟩⟩,⟨⟨⟨Z391,Z3479,Z391,Z391⟩,⟨(R u70 Z1099 70),Z4158,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1786,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z587,Z3684,Z587,Z587⟩,Z1295,(R u70 Z1950 70),Z2758⟩,⟨⟨Z755,Z3876,Z755,Z755⟩,Z1481,(R (R Z2219 u105 105) u123 123),Z2875⟩,⟨⟨Z929,Z4075,Z929,Z929⟩,Z1599,(R u63 Z2401 63),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨Z474,Z3534,Z474,Z474⟩,(R u71 Z1142 71),Z1828,(R Z2645 u123 123)⟩,⟨⟨Z633,Z3756,Z633,Z633⟩,(R Z1348 u59 59),(R u71 Z1993 71),Z2784⟩,⟨⟨Z792,Z4020,Z792,Z792⟩,Z1500,(R u124 Z2269 124),Z2910⟩,⟨⟨Z966,Z4094,Z966,Z966⟩,Z1633,Z2446,Z3320⟩⟩⟩,⟨⟨⟨⟨Z161,Z3386,Z161,Z161⟩,⟨Z1001,(R (R Z4118 u42 42) u106 106),Z1001,Z1001⟩,Z1722,Z2486⟩,⟨⟨Z513,Z3595,Z513,Z513⟩,(R Z1187 u8 8),Z1866,(R u124 Z2681 124)⟩,⟨⟨Z686,Z3799,Z686,Z686⟩,Z1402,Z2045,Z2812⟩,⟨⟨(R Z866 u2 2),Z4042,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1534,Z2332,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3434,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1060 6),Z4140,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1763,Z2564⟩,⟨⟨Z553,Z3641,Z553,Z553⟩,(R u57 Z1232 57),(R u6 Z1918 6),Z2713⟩,⟨⟨(R u71 Z726 71),Z3839,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u124 Z1420 124),Z2185,Z2845⟩,⟨⟨Z902,Z4061,Z902,Z902⟩,Z1565,Z2382,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3501,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1105,(R Z1798 u67 67),Z2604⟩,⟨⟨Z599,Z3716,Z599,Z599⟩,Z1312,(R u7 Z1962 7),Z2762⟩,⟨⟨(R Z763 u8 8),Z3880,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1485,Z2223,(R Z2883 u64 64)⟩,⟨⟨Z937,Z4080,Z937,Z937⟩,(R Z1612 u64 64),Z2412,(R u124 Z3303 124)⟩⟩,⟨⟨⟨Z480,Z3550,Z480,Z480⟩,(R u71 Z1150 71),Z1836,Z2650⟩,⟨⟨(R u6 Z642 6),Z3760,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z2002 71),Z2791⟩,⟨⟨(R u1 Z804 1),Z4024,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1510,Z2278,(R u57 Z2918 57)⟩,⟨⟨Z976,Z4098,Z976,Z976⟩,Z1638,(R Z2460 u64 64),Z3331⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3405,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1006,Z4124,Z1006,Z1006⟩,(R (R Z1743 u66 66) u106 106),(R u57 Z2496 57)⟩,⟨⟨(R Z522 u67 67),Z3613,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1204,Z1879,Z2686⟩,⟨⟨(R u7 Z697 7),Z3806,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1406,(R Z2059 u72 72),(R u63 Z2817 63)⟩,⟨⟨Z875,Z4048,Z875,Z875⟩,(R u63 Z1538 63),Z2343,(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3441,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1071 6),Z4145,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1773,Z2579⟩,⟨⟨Z568,Z3652,Z568,Z568⟩,Z1274,(R u6 Z1924 6),(R u125 Z2728 125)⟩,⟨⟨(R u71 Z732 71),Z3849,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1430,(R Z2194 u59 59),(R Z2857 u127 127)⟩,⟨⟨Z911,(R (R Z4066 u42 42) u106 106),Z911,Z911⟩,(R Z1582 u127 127),Z2387,(R u125 Z3188 125)⟩⟩,⟨⟨⟨Z433,Z3510,Z433,Z433⟩,(R u7 Z1120 7),Z1804,(R Z2618 u59 59)⟩,⟨⟨Z609,Z3722,Z609,Z609⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1971 7),Z2768⟩,⟨⟨Z778,Z3884,Z778,Z778⟩,Z1490,Z2241,Z2888⟩,⟨⟨(R Z947 u67 67),Z4084,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1617,Z2421,(R u124 Z3307 124)⟩⟩,⟨⟨⟨Z490,Z3568,Z490,Z490⟩,(R u71 Z1156 71),Z1843,Z2657⟩,⟨⟨(R u6 Z651 6),Z3769,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1374 u89 89) u123 123),Z2011,Z2796⟩,⟨⟨(R u65 Z821 65),Z4028,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1518,Z2287,(R (R (R u57 Z2929 57) u59 59) u61 61)⟩,⟨⟨Z981,Z4104,Z981,Z981⟩,(R u1 Z1653 1),Z2467,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3417,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1025 u5 5),Z4128,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1747,(R u57 Z2503 57)⟩,⟨⟨Z527,Z3617,Z527,Z527⟩,(R Z1213 u72 72),Z1889,(R u124 Z2690 124)⟩,⟨⟨(R u7 Z704 7),Z3826,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u124 Z1411 124),(R Z2063 u72 72),(R u63 Z2821 63)⟩,⟨⟨Z886,(R (R Z4052 u42 42) u106 106),Z886,Z886⟩,(R u63 Z1544 63),Z2359,(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3465,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1079,Z4151,Z1079,Z1079⟩,Z1778,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z578,Z3658,Z578,Z578⟩,Z1291,(R u70 Z1941 70),Z2754⟩,⟨⟨Z746,Z3868,Z746,Z746⟩,(R Z1450 u61 61),Z2203,Z2862⟩,⟨⟨(R Z921 u3 3),Z4070,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1587,(R u63 Z2394 63),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨Z459,Z3519,Z459,Z459⟩,(R u7 Z1127 7),Z1824,Z2639⟩,⟨⟨Z618,Z3735,Z618,Z618⟩,(R Z1344 u59 59),(R u7 Z1978 7),Z2777⟩,⟨⟨(R Z787 u72 72),Z4016,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1494,(R u124 Z2257 124),Z2906⟩,⟨⟨Z952,Z4090,Z952,Z952⟩,Z1624,Z2435,(R Z3314 u127 127)⟩⟩,⟨⟨⟨(R Z500 u3 3),Z3574,(R Z500 u3 3),(R Z500 u3 3)⟩,Z1170,Z1849,Z2666⟩,⟨⟨(R u70 Z667 70),Z3780,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1378,Z2022,Z2803⟩,⟨⟨Z845,Z4034,Z845,Z845⟩,Z1523,(R Z2300 u61 61),(R (R Z2972 u42 42) u60 60)⟩,⟨⟨Z986,Z4108,Z986,Z986⟩,(R u65 Z1673 65),Z2471,Z3373⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1831831 ok1831831)
