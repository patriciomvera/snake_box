import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 7584211051) (lf 286725) (lf 286725)) (node (lf 3422871587) (lf 3391829) (lf 3422871587) (lf 3422871587)) (node (lf 35738221977629) (lf 16913186902) (lf 35738221977629) (lf 35738221977629)) (lf 12544308436063486509076)) (node (node (lf 647215) (lf 13651140117477859147826) (lf 647215) (lf 647215)) (node (lf 8560081976655523119240) (lf 3219847) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197728441) (lf 14698586269)) (node (node (lf 47830836371475) (lf 3350935) (lf 47830836371475) (lf 47830836371475)) (node (lf 11745452199) (lf 14362402902) (lf 11745452199) (lf 11745452199)) (lf 963883583378350214) (lf 123709622460577)) (node (node (lf 2214830101) (lf 3260715) (lf 2214830101) (lf 2214830101)) (node (lf 103366241058964) (lf 117659019165736) (lf 103366241058964) (lf 103366241058964)) (lf 1695823) (lf 128108474212521))) (node (node (node (lf 172037) (lf 131957436268750) (lf 172037) (lf 172037)) (node (lf 55528894341157) (lf 3277151) (lf 55528894341157) (lf 55528894341157)) (node (lf 139101174472877) (lf 131957099724906) (lf 139101174472877) (lf 139101174472877)) (lf 999917878962077846)) (node (node (lf 663569) (lf 1153058409375531192) (lf 663569) (lf 663569)) (node (lf 102815948431523) (lf 10200743941) (lf 102815948431523) (lf 102815948431523)) (lf 5570617411) (lf 1826911)) (node (node (lf 48930482233365) (lf 3326221) (lf 48930482233365) (lf 48930482233365)) (node (lf 91880723694654925561987088) (lf 10201735192) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 128107132035269) (lf 59930430971973)) (node (node (lf 2214846487) (lf 3408183) (lf 2214846487) (lf 2214846487)) (node (lf 3825639449) (lf 128654940913716) (lf 3825639449) (lf 3825639449)) (lf 13893198023) (lf 109412288176133265261609034))) (node (node (node (lf 1122313) (lf 141303419363565) (lf 1122313) (lf 1122313)) (node (lf 8412526040113556504708) (lf 3359079) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 532543) (lf 123709622509769)) (node (node (lf 10403094675) (lf 1720445434587889758) (lf 10403094675) (lf 10403094675)) (node (lf 4094042157) (lf 14630469637) (lf 4094042157) (lf 4094042157)) (lf 97926090784102505085681668) (lf 123710025195727)) (node (node (lf 6789122479188201341064) (lf 3375385) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8855301943827497320592) (lf 14630920282) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 58829979607107) (lf 127558718357668)) (node (node (lf 12819095703) (lf 3440961) (lf 12819095703) (lf 12819095703)) (node (lf 136902151184537) (lf 116561118134336) (lf 136902151184537) (lf 136902151184537)) (lf 101553901283135817486237712) (lf 62129722712141))) (node (node (node (lf 9887797121271134814212) (lf 9445818464107210014928) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663461) (lf 3285391) (lf 26940786663461) (lf 26940786663461)) (lf 35738356260913) (lf 52232909840411)) (node (node (lf 117110136283283) (lf 141304224686273) (lf 117110136283283) (lf 117110136283283)) (node (lf 1433647) (lf 1187975) (lf 1433647) (lf 1433647)) (lf 1630279) (lf 12987084341976450662432)) (node (node (lf 102815008792731) (lf 3277089) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538930286629) (lf 105563317338136) (lf 33538930286629) (lf 33538930286629)) (lf 5167996997) (lf 1908841)) (node (node (lf 106113677910169) (lf 3162443) (lf 106113677910169) (lf 106113677910169)) (node (lf 94905178124557991190806554) (lf 16644636744) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 5704933395) (lf 139104127639757)))) (node (node (node (node (lf 1204357) (lf 7584210991) (lf 1204357) (lf 1204357)) (node (lf 87650737709102135901454371) (lf 3539285) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 106115557187765) (lf 131956025983066) (lf 106115557187765) (lf 106115557187765)) (lf 118761551593620)) (node (node (lf 1695889) (lf 2040023) (lf 1695889) (lf 1695889)) (node (lf 1400875) (lf 3408255) (lf 1400875) (lf 1400875)) (lf 141300197630113) (lf 16980386005)) (node (node (lf 87421443301523) (lf 3514795) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452263) (lf 15033491552) (lf 16040452263) (lf 16040452263)) (lf 48933166964805) (lf 7181475939)) (node (node (lf 10805813403) (lf 3178801) (lf 10805813403) (lf 10805813403)) (node (lf 3825524759) (lf 128654135607336) (lf 3825524759) (lf 3825524759)) (lf 7449747535) (lf 136904835670185))) (node (node (node (lf 1220741) (lf 1974385) (lf 1220741) (lf 1220741)) (node (lf 99517145063587) (lf 3408225) (lf 99517145063587) (lf 99517145063587)) (node (lf 7084401006900703232156) (lf 16913399920) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 48934106603545)) (node (node (lf 1712273) (lf 8255266907) (lf 1712273) (lf 1712273)) (node (lf 129205167055019) (lf 12080021509) (lf 129205167055019) (lf 129205167055019)) (lf 13356277955) (lf 53332690001999)) (node (node (lf 84628054252200188107194376) (lf 3260687) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 97318524526761) (lf 12080783412) (lf 97318524526761) (lf 97318524526761)) (lf 128107132035209) (lf 107598678076773038304280644)) (node (node (lf 6375596059) (lf 3522871) (lf 6375596059) (lf 6375596059)) (node (lf 35737953542185) (lf 105565599039546) (lf 35737953542185) (lf 35737953542185)) (lf 16040714439) (lf 109412288167125515646877738))) (node (node (node (lf 79791760605864921497911300) (lf 132507192074449) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154452519) (lf 3506535) (lf 3154452519) (lf 3154452519)) (lf 4228341807) (lf 136903762043033)) (node (node (lf 29138736029715) (lf 1720445433782452286) (lf 29138736029715) (lf 29138736029715)) (node (lf 90673421238059478307651620) (lf 15301640197) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 125907571876035) (lf 1008928926708973774)) (node (node (lf 7969822190145161576584) (lf 3522841) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3557187619) (lf 15302008932) (lf 3557187619) (lf 3557187619)) (lf 129206375243971) (lf 7047241767)) (node (node (lf 1318945) (lf 3457347) (lf 1318945) (lf 1318945)) (node (lf 1116998273120665752) (lf 125357211287616) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 132506252353743) (lf 62129722662989))) (node (node (node (lf 1286277) (lf 9445818464106941382832) (lf 1286277) (lf 1286277)) (node (lf 89464347826477860678582308) (lf 3457393) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 96718788228421268288241712) (lf 12765696389844702937114)) (node (node (lf 117110136348821) (lf 141303956119745) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449485359) (lf 11275395112) (lf 7449485359) (lf 7449485359)) (lf 5302198343) (lf 15101321433)) (node (node (lf 102815008776339) (lf 3178789) (lf 102815008776339) (lf 102815008776339)) (node (lf 93089501971846011145191444) (lf 119856968712216) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 7315497029) (lf 7584161865)) (node (node (lf 123705863938201) (lf 3293515) (lf 123705863938201) (lf 123705863938201)) (node (lf 104466222637226) (lf 123159530176596) (lf 104466222637226) (lf 104466222637226)) (lf 6107586627) (lf 132507057823917)))) (node (node (node (node (lf 1335431) (lf 7449960527) (lf 1335431) (lf 1335431)) (node (lf 93469629776035) (lf 3473751) (lf 93469629776035) (lf 93469629776035)) (node (lf 103916399665325) (lf 128657893703776) (lf 103916399665325) (lf 103916399665325)) (lf 48934106488855)) (node (node (lf 1433759) (lf 17249018041) (lf 1433759) (lf 1433759)) (node (lf 58827026554915) (lf 3539327) (lf 58827026554915) (lf 58827026554915)) (lf 9445602264933595480224) (lf 16980287693)) (node (node (lf 963853893275631750) (lf 3211529) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 26941189365801) (lf 15704580202) (lf 26941189365801) (lf 26941189365801)) (lf 44535120437257) (lf 811075)) (node (node (lf 10805813397) (lf 3309873) (lf 10805813397) (lf 10805813397)) (node (lf 1396149973103820838) (lf 102266661453876) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 6375989319) (lf 1117020815994978472))) (node (node (node (lf 73735) (lf 62129722499121) (lf 73735) (lf 73735)) (node (lf 125906229436579) (lf 3514795) (lf 125906229436579) (lf 125906229436579)) (lf 9298010295745849426076) (lf 53332287332425)) (node (node (lf 3422724115) (lf 141304224653501) (lf 3422724115) (lf 3422724115)) (node (lf 1053944579064430763) (lf 12885426181) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1613893) (lf 6510338079)) (node (node (lf 101715094462601) (lf 3178773) (lf 101715094462601) (lf 101715094462601)) (node (lf 132503030849705) (lf 12886089792) (lf 132503030849705) (lf 132503030849705)) (lf 8560262138234951729288) (lf 107598678076771388835266596)) (node (node (lf 86441664369572614550798358) (lf 3506491) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115288703145) (lf 119859250413626) (lf 106115288703145) (lf 106115288703145)) (lf 53331750412361) (lf 131407411765419))) (node (node (node (lf 7379454313395251101828) (lf 132507057856721) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 319523) (lf 3441003) (lf 319523) (lf 319523)) (lf 106115691405487) (lf 136903762026649)) (node (node (lf 46732801155093) (lf 8657969217) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218155) (lf 16107044869) (lf 15906218155) (lf 15906218155)) (lf 117111747322053) (lf 1004422578034032798)) (node (node (lf 50029859676187) (lf 3277083) (lf 50029859676187) (lf 50029859676187)) (node (lf 417811) (lf 16107315312) (lf 417811) (lf 417811)) (lf 129207314800843) (lf 7449894951)) (node (node (lf 35736342732825) (lf 3211591) (lf 35736342732825) (lf 35736342732825)) (node (lf 34638576115755) (lf 16913006656) (lf 34638576115755) (lf 34638576115755)) (lf 132506252353737) (lf 13429734148748914294828))) (node (node (node (lf 1679533) (lf 958547) (lf 1679533) (lf 1679533)) (node (lf 128104447402149) (lf 3391859) (lf 128104447402149) (lf 128104447402149)) (lf 96718788228420168508112928) (lf 14698504347)) (node (node (lf 7822230220957885309060) (lf 3162371) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4228243495) (lf 12483354682) (lf 4228243495) (lf 4228243495)) (lf 5839118407) (lf 123710025179297)) (node (node (lf 837756402579759250) (lf 3375401) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 93091568025196665124454420) (lf 131951596797976) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1679563) (lf 62129454227497)) (node (node (lf 8264866511433774596240) (lf 3457357) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 104466155389082) (lf 16644735060) (lf 104466155389082) (lf 104466155389082)) (lf 48933972369429) (lf 139104127590573)))) (node (node (node (node (lf 1597603) (lf 909391) (lf 1597603) (lf 1597603)) (node (lf 55528894275619) (lf 3359067) (lf 55528894275619) (lf 55528894275619)) (node (lf 139100906021021) (lf 128658162139236) (lf 139100906021021) (lf 139100906021021)) (lf 12617996333166656897046)) (node (node (lf 1187857) (lf 141303956185305) (lf 1187857) (lf 1187857)) (node (lf 10994736874783114616866) (lf 1089543) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 4765294659) (lf 1135030266031145116)) (node (node (lf 18143619768341) (lf 3195149) (lf 18143619768341) (lf 18143619768341)) (node (lf 35737416605737) (lf 2031751) (lf 35737416605737) (lf 35737416605737)) (lf 99135754527527676485861384) (lf 1876069)) (node (node (lf 1286293) (lf 3473717) (lf 1286293) (lf 1286293)) (node (lf 1396149972701069334) (lf 117659824472116) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 14027448523) (lf 61030211084363))) (node (node (node (lf 1122439) (lf 111225898279995991998988336) (lf 1122439) (lf 1122439)) (node (lf 125906229502117) (lf 3424613) (lf 125906229502117) (lf 125906229502117)) (lf 35738356244511) (lf 12691760790363645214744)) (node (node (lf 3422773267) (lf 8657952863) (lf 3422773267) (lf 3422773267)) (node (lf 3020251173) (lf 14227767301) (lf 3020251173) (lf 3020251173)) (lf 46734412161093) (lf 6376054863)) (node (node (lf 101715094446217) (lf 3326229) (lf 101715094446217) (lf 101715094446217)) (node (lf 132504104607917) (lf 14228267092) (lf 132504104607917) (lf 132504104607917)) (lf 43435877294147) (lf 128108474179749)) (node (node (lf 14966595743) (lf 3309885) (lf 14966595743) (lf 14966595743)) (node (lf 136901614280873) (lf 131953878499386) (lf 136901614280873) (lf 136901614280873)) (lf 62127843418185) (lf 129758144315562))) (node (node (node (lf 368645) (lf 141303419314385) (lf 368645) (lf 368645)) (node (lf 92370185240710) (lf 3178861) (lf 92370185240710) (lf 92370185240710)) (lf 864796144299262110) (lf 136903761928345)) (node (node (lf 86321931657363) (lf 141304224751857) (lf 86321931657363) (lf 86321931657363)) (node (lf 12684992677) (lf 2064389) (lf 12684992677) (lf 12684992677)) (lf 7822338331541218279556) (lf 53332690018337)) (node (node (lf 50031738707987) (lf 3522847) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339638579237) (lf 2064529) (lf 31339638579237) (lf 31339638579237)) (lf 1053962173398221003) (lf 1612349146718289958)) (node (node (lf 87045020344130017658339344) (lf 3408201) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 94905178124558541550665770) (lf 123158724870216) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 8855446076609772716176) (lf 132507057873069))) (node (node (node (lf 647185) (lf 1007667) (lf 647185) (lf 647185)) (node (lf 128104984289445) (lf 3539315) (lf 128104984289445) (lf 128104984289445)) (lf 141300197744825) (lf 16980386011)) (node (node (lf 2080579607) (lf 3227907) (lf 2080579607) (lf 2080579607)) (node (lf 11879702699) (lf 13422878792) (lf 11879702699) (lf 11879702699)) (lf 118211393167559) (lf 17248821465)) (node (node (lf 1286173) (lf 3522857) (lf 1286173) (lf 1286173)) (node (lf 103915996881045) (lf 102265856147496) (lf 103915996881045) (lf 103915996881045)) (lf 15906513101) (lf 132506789388489)) (node (node (lf 2617548835) (lf 3244369) (lf 2617548835) (lf 2617548835)) (node (lf 35738222026781) (lf 125358687682646) (lf 35738222026781) (lf 35738222026781)) (lf 12544182333624451366932) (lf 9298240007368015970476))))) (node (node (node (node (node (lf 286739) (lf 7584211051) (lf 286739) (lf 286739)) (node (lf 6644097059) (lf 3424597) (lf 6644097059) (lf 6644097059)) (node (lf 11658630518499585654812) (lf 123159932829786) (lf 11658630518499585654812) (lf 11658630518499585654812)) (lf 14564368581)) (node (node (lf 9961593105864873607174) (lf 7852564565) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118005452542083208) (lf 3416479) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115557105825) (lf 16980336845)) (node (node (lf 5838659603) (lf 3416479) (lf 5838659603) (lf 5838659603)) (node (lf 12819226795) (lf 14630469639) (lf 12819226795) (lf 12819226795)) (lf 963883583311200390) (lf 141302345375905)) (node (node (lf 4093911069) (lf 3309867) (lf 4093911069) (lf 4093911069)) (node (lf 846777897163456660) (lf 119858042454056) (lf 846777897163456660) (lf 846777897163456660)) (lf 5436465227) (lf 136905372803273))) (node (node (node (lf 303109) (lf 131957436268718) (lf 303109) (lf 303109)) (node (lf 88253503491431971867082756) (lf 3318163) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139101174472861) (lf 16644915306) (lf 139101174472861) (lf 139101174472861)) (lf 1777753)) (node (node (lf 1187977) (lf 1007723) (lf 1187977) (lf 1187977)) (node (lf 129204227498147) (lf 10201636888) (lf 129204227498147) (lf 129204227498147)) (lf 6644359235) (lf 53332690034775)) (node (node (lf 84628054252200188107210772) (lf 3162383) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 91882494582086001678942224) (lf 11274616849) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 114912455598217) (lf 59930430971941)) (node (node (lf 4228128799) (lf 3424567) (lf 4228128799) (lf 4228128799)) (node (lf 4362543145) (lf 131953475846196) (lf 4362543145) (lf 4362543145)) (lf 14966972619) (lf 109412288176133265261609002))) (node (node (node (lf 40134926082057) (lf 132507192107217) (lf 40134926082057) (lf 40134926082057)) (node (lf 1368103) (lf 3408231) (lf 1368103) (lf 1368103)) (lf 4362592303) (lf 136904298930391)) (node (node (lf 10403111059) (lf 1720445434587889726) (lf 10403111059) (lf 10403111059)) (node (lf 7315267629) (lf 14630821978) (lf 7315267629) (lf 7315267629)) (lf 97926681079912863791333380) (lf 123710025195679)) (node (node (lf 7969714099905612644488) (lf 3408153) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8855301943827497287824) (lf 15033171985) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 12175256455500821782594) (lf 129757741613220)) (node (node (lf 14966579351) (lf 3506497) (lf 14966579351) (lf 14966579351)) (node (lf 136901614182553) (lf 117660629778496) (lf 136901614182553) (lf 136901614182553)) (lf 114912858317001) (lf 62129722712109))) (node (node (node (lf 1286289) (lf 9445818464107210014896) (lf 1286289) (lf 1286289)) (node (lf 57727112241189) (lf 3375473) (lf 57727112241189) (lf 57727112241189)) (lf 35738356260897) (lf 50033349713947)) (node (node (lf 99516339658901) (lf 141304224555201) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719403) (lf 10200743943) (lf 3288719403) (lf 3288719403)) (lf 47833655337027) (lf 12987084341976450596896)) (node (node (lf 102814874558611) (lf 3391779) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538930286613) (lf 109961363914776) (lf 33538930286613) (lf 33538930286613)) (lf 7315497035) (lf 7584161893)) (node (node (lf 123705863954585) (lf 3195211) (lf 123705863954585) (lf 123705863954585)) (node (lf 105016045559979) (lf 16913072200) (lf 105016045559979) (lf 105016045559979)) (lf 6107619411) (lf 139104127639725)))) (node (node (node (node (lf 1335429) (lf 7584211023) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 3359063) (lf 11208532131) (lf 11208532131)) (node (lf 106115557187757) (lf 16644784218) (lf 106115557187757) (lf 106115557187757)) (lf 1761367)) (node (node (lf 1302663) (lf 2031830) (lf 1302663) (lf 1302663)) (node (lf 32438747504683) (lf 3441023) (lf 32438747504683) (lf 32438747504683)) (lf 7121298999747529801888) (lf 15101239453)) (node (node (lf 118207768879251) (lf 3547567) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040583343) (lf 15301640199) (lf 16040583343) (lf 16040583343)) (lf 40136939708425) (lf 6778806339)) (node (node (lf 10537361557) (lf 3211569) (lf 10537361557) (lf 10537361557)) (node (lf 4228276247) (lf 131952670539816) (lf 4228276247) (lf 4228276247)) (lf 5302214727) (lf 1117024664621449416))) (node (node (node (lf 1351813) (lf 70926084202605) (lf 1351813) (lf 1351813)) (node (lf 125905424130211) (lf 3440993) (lf 125905424130211) (lf 125905424130211)) (node (lf 9298023808194401697964) (lf 2064632) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 53332287348809)) (node (node (lf 1204243) (lf 8255266875) (lf 1204243) (lf 1204243)) (node (lf 129205167022243) (lf 12080685108) (lf 129205167022243) (lf 129205167022243)) (lf 13624713411) (lf 6510338135)) (node (node (lf 88520954929301) (lf 3293455) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751783085) (lf 12482723857) (lf 106114751783085) (lf 106114751783085)) (lf 8560262142083443769540) (lf 107598678076773038304280612)) (node (node (lf 4228112407) (lf 3359035) (lf 4228112407) (lf 4228112407)) (node (lf 35737953542169) (lf 109963645616186) (lf 35737953542169) (lf 35737953542169)) (lf 16040845519) (lf 109412288176132714901618730))) (node (node (node (lf 110512261243017) (lf 132507192074417) (lf 110512261243017) (lf 110512261243017)) (node (lf 3154452519) (lf 3539303) (lf 3154452519) (lf 3154452519)) (lf 4228341791) (lf 136904298930389)) (node (node (lf 46732801122323) (lf 1720442135247568958) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686315) (lf 15301910628) (lf 11879686315) (lf 11879686315)) (lf 117111747289283) (lf 1008928926708973726)) (node (node (lf 7969822190145161560200) (lf 3162395) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3557187603) (lf 15704342545) (lf 3557187603) (lf 3557187603)) (lf 129207314784459) (lf 7449944103)) (node (node (lf 35736342749209) (lf 3178821) (lf 35736342749209) (lf 35736342749209)) (node (lf 1531963) (lf 128655746220096) (lf 1531963) (lf 1531963)) (lf 123709085556937) (lf 62129722662957))) (node (node (node (lf 1679493) (lf 9445818463007429755056) (lf 1679493) (lf 1679493)) (node (lf 89464347826474012186542088) (lf 3482023) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 96718788228421268288241696) (lf 12765696388194831515674)) (node (node (lf 6641530511650192507012) (lf 141303419248833) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3154468903) (lf 12080021511) (lf 3154468903) (lf 3154468903)) (lf 5839069255) (lf 15101321425)) (node (node (lf 120407194820755) (lf 3195173) (lf 120407194820755) (lf 120407194820755)) (node (lf 93091568025198314593337380) (lf 123155503644696) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 12249124497688531386436) (lf 7584161833)) (node (node (lf 123708011454621) (lf 3342667) (lf 123708011454621) (lf 123708011454621)) (node (lf 104466222637210) (lf 125358553464916) (lf 104466222637210) (lf 104466222637210)) (lf 6107586579) (lf 139104396091597)))) (node (node (node (node (lf 1597575) (lf 7449960495) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 3490135) (lf 1351717) (lf 1351717)) (node (lf 103916399665309) (lf 131956428636256) (lf 103916399665309) (lf 103916399665309)) (lf 52232641470535)) (node (node (lf 1695903) (lf 16712016089) (lf 1695903) (lf 1695903)) (node (lf 58827831894059) (lf 3178881) (lf 58827831894059) (lf 58827831894059)) (lf 9445602264933327044768) (lf 16980287645)) (node (node (lf 963857191877664902) (lf 3227913) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 35737416622121) (lf 16107044871) (lf 35737416622121) (lf 35737416622121)) (lf 99135754527527676485877828) (lf 811043)) (node (node (lf 12684894365) (lf 3375413) (lf 12684894365) (lf 12684894365)) (node (lf 1396149973103820822) (lf 105565196386356) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 7449731143) (lf 1117024664621220008))) (node (node (node (lf 188423) (lf 62129454063665) (lf 188423) (lf 188423)) (node (lf 99517413531813) (lf 3539297) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808193998979228) (lf 53332287332377)) (node (node (lf 5570207763) (lf 17249050813) (lf 5570207763) (lf 5570207763)) (node (lf 1053944579064422562) (lf 12885991488) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 46734143692867) (lf 6376087639)) (node (node (lf 88520954912905) (lf 3195157) (lf 88520954912905) (lf 88520954912905)) (node (lf 132504104607919) (lf 13422362641) (lf 132504104607919) (lf 132504104607919)) (lf 8560262142083443769480) (lf 107598678076773038304034852)) (node (node (lf 10805829787) (lf 3522875) (lf 10805829787) (lf 10805829787)) (node (lf 106115288703129) (lf 123157785346106) (lf 106115288703129) (lf 106115288703129)) (lf 62127843434569) (lf 130857723322570))) (node (node (node (lf 237585) (lf 132507057856689) (lf 237585) (lf 237585)) (node (lf 385063) (lf 3457387) (lf 385063) (lf 385063)) (lf 106115691405471) (lf 136904298930377)) (node (node (lf 46732801187861) (lf 8657838145) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686309) (lf 16107217008) (lf 11879686309) (lf 11879686309)) (lf 125907840344261) (lf 1843297)) (node (node (lf 50031738724379) (lf 3375389) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959840803) (lf 2031633) (lf 3959840803) (lf 3959840803)) (lf 129207314768067) (lf 6644359207)) (node (node (lf 53328528777241) (lf 3227975) (lf 53328528777241) (lf 53328528777241)) (node (lf 34638576115739) (lf 116561655005256) (lf 34638576115739) (lf 34638576115739)) (lf 8265082710607389065360) (lf 132507057873125))) (node (node (node (lf 918828892453732484) (lf 958515) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716168335497) (lf 3424627) (lf 101716168335497) (lf 101716168335497)) (lf 106115691421881) (lf 122060489179290)) (node (node (lf 1237015) (lf 3187075) (lf 1237015) (lf 1237015)) (node (lf 7449468967) (lf 12885426183) (lf 7449468967) (lf 7449468967)) (lf 98530627489893313900199942) (lf 123710025113761)) (node (node (lf 981871590655615122) (lf 3408169) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 93091568025198314593222676) (lf 16644243480) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 15906480331) (lf 57731139051561)) (node (node (lf 8265006124671624773776) (lf 3490127) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1548349) (lf 16913170516) (lf 1548349) (lf 1548349)) (lf 46734814781461) (lf 9298240007368016167116)))) (node (node (node (node (lf 873787397950718084) (lf 909359) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29140078370853) (lf 3391835) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557138605) (lf 131956697071716) (lf 106115557138605) (lf 106115557138605)) (lf 12617969311018801217558)) (node (node (lf 139273) (lf 141303956185273) (lf 139273) (lf 139273)) (node (lf 10994736881380318609451) (lf 1187845) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 5033730115) (lf 1135030266031079580)) (node (node (lf 13745439023113) (lf 3244301) (lf 13745439023113) (lf 13745439023113)) (node (lf 62125695672361) (lf 2064391) (lf 62125695672361) (lf 62125695672361)) (lf 128106595147973) (lf 59930162520133)) (node (node (lf 1548445) (lf 3506485) (lf 1548445) (lf 1548445)) (node (lf 1515577) (lf 119858847760436) (lf 1515577) (lf 1515577)) (lf 14027448519) (lf 61030211084331))) (node (node (node (lf 1237127) (lf 111225898279995991730552880) (lf 1237127) (lf 1237127)) (node (lf 6641602578041397330052) (lf 3457381) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4362592315) (lf 119311441764553)) (node (node (lf 5570256915) (lf 8657952831) (lf 5570256915) (lf 5570256915)) (node (lf 4094009387) (lf 14228168788) (lf 4094009387) (lf 4094009387)) (lf 55530505183301) (lf 6376054815)) (node (node (lf 119307280490633) (lf 3211543) (lf 119307280490633) (lf 119307280490633)) (node (lf 132504104607913) (lf 14362001425) (lf 132504104607913) (lf 132504104607913)) (lf 50032947060803) (lf 130307497435301)) (node (node (lf 10671579287) (lf 3350935) (lf 10671579287) (lf 10671579287)) (node (lf 136901614280857) (lf 16644522042) (lf 136901614280857) (lf 136901614280857)) (lf 62128917192781) (lf 130857655943338))) (node (node (node (lf 368669) (lf 141303419314353) (lf 368669) (lf 368669)) (node (lf 95668787273862) (lf 3244397) (lf 95668787273862) (lf 95668787273862)) (lf 105565935485086) (lf 8265118743802991411352)) (node (node (lf 99516071190675) (lf 141304224751841) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906218149) (lf 2064517) (lf 15906218149) (lf 15906218149)) (lf 8412634141899923931268) (lf 53332689952801)) (node (node (lf 10404224882845128286226) (lf 3178785) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 31339638579221) (lf 92369177608216) (lf 31339638579221) (lf 31339638579221)) (lf 1053962173263995074) (lf 1612345847780524070)) (node (node (lf 87046200935750735069642768) (lf 3424585) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 94905178124558541550665754) (lf 125357748158536) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 5839167571) (lf 139104127639781))) (node (node (node (lf 253959) (lf 811091) (lf 253959) (lf 253959)) (node (lf 101716705222793) (lf 3252619) (lf 101716705222793) (lf 101716705222793)) (lf 141300197744817) (lf 15101288605)) (node (node (lf 47830836387863) (lf 3260675) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702695) (lf 14227767303) (lf 11879702695) (lf 11879702695)) (lf 118211393151171) (lf 15101272225)) (node (node (lf 2214830107) (lf 3162411) (lf 2214830107) (lf 2214830107)) (node (lf 103366442524836) (lf 105564391079976) (lf 103366442524836) (lf 103366442524836)) (lf 1679557) (lf 132506789388457)) (node (node (lf 2885984291) (lf 3293521) (lf 2885984291) (lf 2885984291)) (node (lf 33539064504365) (lf 128657222615126) (lf 33539064504365) (lf 33539064504365)) (lf 12544308436063486623764) (lf 9298226494919463764140))))) (node (node (node (node (node (lf 548883) (lf 925807) (lf 548883) (lf 548883)) (node (lf 3422904355) (lf 3473749) (lf 3422904355) (lf 3422904355)) (node (lf 11658617006051033448476) (lf 125358956118106) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 14564368533)) (node (node (lf 1302673) (lf 7852564533) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123400) (lf 3359103) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197728417) (lf 16980336797)) (node (node (lf 5838725143) (lf 3449251) (lf 5838725143) (lf 5838725143)) (node (lf 16040452267) (lf 14630838362) (lf 16040452267) (lf 16040452267)) (lf 1646665) (lf 9445746397715736690848)) (node (node (lf 4093878293) (lf 3522861) (lf 4093878293) (lf 4093878293)) (node (lf 3825623063) (lf 123156577386536) (lf 3825623063) (lf 3825623063)) (lf 5436465223) (lf 136905372803241))) (node (node (node (lf 565253) (lf 131957436039342) (lf 565253) (lf 565253)) (node (lf 88255274378863047984037892) (lf 3342687) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139100905971885) (lf 16913350762) (lf 139100905971885) (lf 139100905971885)) (lf 53332287348821)) (node (node (lf 1319057) (lf 1007707) (lf 1319057) (lf 1319057)) (node (lf 129205167038635) (lf 11274616837) (lf 129205167038635) (lf 129205167038635)) (lf 6644392003) (lf 6510338139)) (node (node (lf 84628054252196339615170568) (lf 3211535) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 91882494649641645491191824) (lf 11275477032) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 128107668906181) (lf 64328477483045)) (node (node (lf 2080595991) (lf 3473719) (lf 2080595991) (lf 2080595991)) (node (lf 4362543129) (lf 16644472884) (lf 4362543129) (lf 4362543129)) (lf 16040714443) (lf 109411845445267746617638954))) (node (node (node (lf 79790579942186610048679940) (lf 132507192107185) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 2751782947) (lf 3424615) (lf 2751782947) (lf 2751782947)) (lf 4362592287) (lf 136903762043081)) (node (node (lf 84672462880915) (lf 1720445434587758654) (lf 84672462880915) (lf 84672462880915)) (node (lf 7315234853) (lf 15033171973) (lf 7315234853) (lf 7315234853)) (lf 112713432342723) (lf 122610245099727)) (node (node (lf 7969822190145161576596) (lf 3424537) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 434227) (lf 15033573472) (lf 434227) (lf 434227)) (lf 12175328513094859710530) (lf 1062977070777794724)) (node (node (lf 14966841503) (lf 3522881) (lf 14966841503) (lf 14966841503)) (node (lf 864792845361676440) (lf 119859653066816) (lf 864792845361676440) (lf 864792845361676440)) (lf 123709085573321) (lf 59930565189709))) (node (node (node (lf 1417361) (lf 8892402629997261095088) (lf 1417361) (lf 1417361)) (node (lf 31339370061861) (lf 3408241) (lf 31339370061861) (lf 31339370061861)) (lf 35738356162593) (lf 12765696389844703002698)) (node (node (lf 117108525703317) (lf 141303956250849) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719399) (lf 10201653272) (lf 3288719399) (lf 3288719399)) (lf 4899528771) (lf 106390194929471083827036192)) (node (node (lf 120407060603027) (lf 3457315) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339638464533) (lf 116558433779736) (lf 31339638464533) (lf 31339638464533)) (lf 5436448837) (lf 7047258185)) (node (node (lf 123708011454623) (lf 3244363) (lf 123708011454623) (lf 123708011454623)) (node (lf 105016045559963) (lf 117661971955796) (lf 105016045559963) (lf 105016045559963)) (lf 5839151171) (lf 139104396091621)))) (node (node (node (node (lf 1597573) (lf 7584210991) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 3408215) (lf 11476967587) (lf 11476967587)) (node (lf 106115557187741) (lf 16913219674) (lf 106115557187741) (lf 106115557187741)) (lf 48934106587159)) (node (node (lf 1433735) (lf 17249018089) (lf 1433735) (lf 1433735)) (node (lf 58827026571307) (lf 3473791) (lf 58827026571307) (lf 58827026571307)) (lf 9445602264933595545776) (lf 16980385997)) (node (node (lf 118208171548823) (lf 3383707) (lf 118208171548823) (lf 118208171548823)) (node (lf 8781505959783715651750) (lf 15301927012) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 48933703852103) (lf 6778806307)) (node (node (lf 12684861595) (lf 3244337) (lf 12684861595) (lf 12684861595)) (node (lf 3422871575) (lf 16644374568) (lf 3422871575) (lf 3422871575)) (lf 6375989323) (lf 1117024664621449384))) (node (node (node (lf 1613957) (lf 62129722695761) (lf 1613957) (lf 1613957)) (node (lf 99517413499043) (lf 3473761) (lf 99517413499043) (lf 99517413499043)) (lf 9298023808194401697948) (lf 53332287348761)) (node (node (lf 1543675923) (lf 8255135803) (lf 1543675923) (lf 1543675923)) (node (lf 837765199746654370) (lf 12482723845) (lf 837765199746654370) (lf 837765199746654370)) (lf 13624729795) (lf 53332690001951)) (node (node (lf 84122774184073) (lf 3326223) (lf 84122774184073) (lf 84122774184073)) (node (lf 132503030849709) (lf 12483436602) (lf 132503030849709) (lf 132503030849709)) (lf 7969930299079227113608) (lf 107598382910851810972958756)) (node (node (lf 6375596055) (lf 3391803) (lf 6375596055) (lf 6375596055)) (node (lf 31339638497305) (lf 116560715481146) (lf 31339638497305) (lf 31339638497305)) (lf 8781650092566125297862) (lf 131407546245291))) (node (node (node (lf 6198790635083801870468) (lf 132507191877809) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 335911) (lf 3359083) (lf 335911) (lf 335911)) (lf 516143) (lf 136903762026697)) (node (node (lf 29139004497941) (lf 2105473) (lf 29139004497941) (lf 29139004497941)) (node (lf 11611234469) (lf 15704342533) (lf 11611234469) (lf 11611234469)) (lf 125907840311491) (lf 1008928926708908190)) (node (node (lf 1269787) (lf 3195163) (lf 1269787) (lf 1269787)) (node (lf 483379) (lf 15704662122) (lf 483379) (lf 483379)) (lf 120410416439491) (lf 7047012391)) (node (node (lf 53328528793625) (lf 3227973) (lf 53328528793625) (lf 53328528793625)) (node (lf 34638710399019) (lf 131954281152576) (lf 34638710399019) (lf 34638710399019)) (lf 132505178579145) (lf 13429734148749316948012))) (node (node (node (lf 1417373) (lf 1007733) (lf 1417373) (lf 1417373)) (node (lf 89464347826477860678582280) (lf 3506545) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 96718788228421268288176160) (lf 14967070923)) (node (node (lf 7822122132367603810436) (lf 1157563658807279808) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228243499) (lf 12080701492) (lf 4228243499) (lf 4228243499)) (lf 5302181955) (lf 15101321377)) (node (node (lf 120409073901723) (lf 3227941) (lf 120409073901723) (lf 120409073901723)) (node (lf 93091568025198314593337364) (lf 125354526933016) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 14027432139) (lf 7047028777)) (node (node (lf 123708011454617) (lf 3375437) (lf 123708011454617) (lf 123708011454617)) (node (lf 855787295844155546) (lf 128657088397396) (lf 855787295844155546) (lf 855787295844155546)) (lf 1744981) (lf 139104396091565)))) (node (node (node (node (lf 1335443) (lf 7449960527) (lf 1335443) (lf 1335443)) (node (lf 29139809902627) (lf 3539287) (lf 29139809902627) (lf 29139809902627)) (node (lf 139100906021045) (lf 16644833376) (lf 139100906021045) (lf 139100906021045)) (lf 52232641470487)) (node (node (lf 1695919) (lf 16712016057) (lf 1695919) (lf 1695919)) (node (lf 58827831861283) (lf 3211649) (lf 58827831861283) (lf 58827831861283)) (lf 9445602263833815416992) (lf 1135030266031145164)) (node (node (lf 963857191810515078) (lf 3326217) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 62125695688745) (lf 16107233392) (lf 62125695688745) (lf 62125695688745)) (lf 99135754527523827993837576) (lf 7181459523)) (node (node (lf 1319069) (lf 3391797) (lf 1319069) (lf 1319069)) (node (lf 1396146674166186006) (lf 109963242962996) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 7449862223) (lf 1925227))) (node (node (node (lf 319495) (lf 111225898279995991999184976) (lf 319495) (lf 319495)) (node (lf 125905692598437) (lf 3375461) (lf 125905692598437) (lf 125905692598437)) (lf 1564735) (lf 48933972287513)) (node (node (lf 1812127763) (lf 16980484285) (lf 1812127763) (lf 1812127763)) (node (lf 1417261) (lf 13422362629) (lf 1417261) (lf 1417261)) (lf 46734412128323) (lf 6376087631)) (node (node (lf 101715631349909) (lf 3227925) (lf 101715631349909) (lf 101715631349909)) (node (lf 106114751766697) (lf 13422960712) (lf 106114751766697) (lf 106114751766697)) (lf 8560262142083443753096) (lf 130307766132933)) (node (node (lf 10805829783) (lf 3178813) (lf 10805829783) (lf 10805829783)) (node (lf 136902151184565) (lf 125356808634426) (lf 136902151184565) (lf 136902151184565)) (lf 62128917192783) (lf 130857723322538))) (node (node (node (lf 368657) (lf 141303419347121) (lf 368657) (lf 368657)) (node (lf 96218610196643) (lf 3506539) (lf 96218610196643) (lf 96218610196643)) (lf 105565935583406) (lf 123709622395033)) (node (node (lf 83417800140907063963435012) (lf 70926084087873) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685025453) (lf 2031621) (lf 12685025453) (lf 12685025453)) (lf 125908377215173) (lf 53332690018385)) (node (node (lf 32437673615379) (lf 3490077) (lf 32437673615379) (lf 32437673615379)) (node (lf 3959840787) (lf 2031761) (lf 3959840787) (lf 3959840787)) (lf 981897982156300482) (lf 7449665575)) (node (node (lf 53330676293661) (lf 3342663) (lf 53330676293661) (lf 53330676293661)) (node (lf 32439015923739) (lf 117661166649416) (lf 32439015923739) (lf 32439015923739)) (lf 8855378520966094717072) (lf 139104396091627))) (node (node (node (lf 253969) (lf 1007715) (lf 253969) (lf 253969)) (node (lf 101716705222821) (lf 3473779) (lf 101716705222821) (lf 101716705222821)) (lf 106115691389105) (lf 15101288661)) (node (node (lf 1677910035) (lf 3195139) (lf 1677910035) (lf 1677910035)) (node (lf 7449600047) (lf 12886007872) (lf 7449600047) (lf 7449600047)) (lf 113812943986883) (lf 141302345490593)) (node (node (lf 981886983952629915) (lf 3424553) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103916265447573) (lf 16912678936) (lf 103916265447573) (lf 103916265447573)) (lf 14027432133) (lf 62129453998121)) (node (node (lf 8265006124671624741008) (lf 3178833) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35738222026805) (lf 119861129461846) (lf 35738222026805) (lf 35738222026805)) (lf 48933972254741) (lf 9298240007368016167084)))) (node (node (node (node (lf 1089541) (lf 132507192090831) (lf 1089541) (lf 1089541)) (node (lf 55528357437477) (lf 3440987) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557138589) (lf 16644866148) (lf 106115557138589) (lf 106115557138589)) (lf 12617996333166656798742)) (node (node (lf 270353) (lf 141303956054201) (lf 270353) (lf 270353)) (node (lf 102816082665643) (lf 1089553) (lf 102816082665643) (lf 102816082665643)) (lf 6644342851) (lf 1135026967093543068)) (node (node (lf 48929945346069) (lf 3260685) (lf 48929945346069) (lf 48929945346069)) (node (lf 62126769446957) (lf 2064519) (lf 62126769446957) (lf 62126769446957)) (lf 110514274869385) (lf 59930162520101)) (node (node (lf 1302559) (lf 3522869) (lf 1302559) (lf 1302559)) (node (lf 4362543157) (lf 123157382692916) (lf 4362543157) (lf 4362543157)) (lf 14966989007) (lf 59930565173323))) (node (node (node (lf 1368199) (lf 111225898279994892218925104) (lf 1368199) (lf 1368199)) (node (lf 8412490009117514285188) (lf 3506533) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4362592303) (lf 136903762043093)) (node (node (lf 82814444134824463330082835) (lf 8255168575) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315234859) (lf 14362001413) (lf 7315234859) (lf 7315234859)) (lf 55531042054213) (lf 105784551419033653416149022)) (node (node (lf 119309428007061) (lf 3227927) (lf 119309428007061) (lf 119309428007061)) (node (lf 7084346957107568115856) (lf 14362484822) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 58829979623499) (lf 129757943210180)) (node (node (lf 12819095707) (lf 3375425) (lf 12819095707) (lf 12819095707)) (node (lf 106115288604825) (lf 16912957498) (lf 106115288604825) (lf 106115288604825)) (lf 62128917192777) (lf 1941613))) (node (node (node (lf 630813) (lf 132506789224625) (lf 630813) (lf 630813)) (node (lf 95668720124038) (lf 3309933) (lf 95668720124038) (lf 95668720124038)) (lf 105015844126878) (lf 9150593986187708924056)) (node (node (lf 117108257235091) (lf 141304224751809) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906349229) (lf 139271) (lf 15906349229) (lf 15906349229)) (lf 8412670172895966150788) (lf 12987084341976450662480)) (node (node (lf 10404368998033204142098) (lf 3211553) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33538661834789) (lf 98966247473176) (lf 33538661834789) (lf 33538661834789)) (lf 1679437) (lf 1612349146718060582)) (node (node (lf 106113677910173) (lf 3457353) (lf 106113677910173) (lf 106113677910173)) (node (lf 94905178124558541550600218) (lf 128656283091016) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 6107603027) (lf 130307900350669))) (node (node (node (lf 385055) (lf 811059) (lf 385055) (lf 385055)) (node (lf 6789194545579406164104) (lf 3449251) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744801) (lf 14698586317)) (node (node (lf 5838675991) (lf 3293443) (lf 5838675991) (lf 5838675991)) (node (lf 12819243183) (lf 14228185172) (lf 12819243183) (lf 12819243183)) (lf 927851487757353094) (lf 17248821457)) (node (node (lf 1946378261) (lf 3195179) (lf 1946378261) (lf 1946378261)) (node (lf 103366442524820) (lf 109962437656616) (lf 103366442524820) (lf 103366442524820)) (lf 15906480325) (lf 136904835899593)) (node (node (lf 6644080675) (lf 3342673) (lf 6644080675) (lf 6644080675)) (node (lf 33539064504349) (lf 131955757547606) (lf 33539064504349) (lf 33539064504349)) (lf 102762974708232082422267924) (lf 9298240007367613317292))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 7584211023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6644129827) (lf 3490133) (lf 6644129827) (lf 6644129827)) (node (lf 11658630518499183001628) (lf 128657491050586) (lf 11658630518499183001628) (lf 11658630518499183001628)) (lf 14295802005)) (node (node (lf 1433745) (lf 7852433461) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034107016) (lf 3383707) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197695665) (lf 15101239501)) (node (node (lf 84023517438318590189256710) (lf 3482023) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819226791) (lf 15033171975) (lf 12819226791) (lf 12819226791)) (lf 44535120453701) (lf 827491)) (node (node (lf 10478020867438799962132) (lf 3522863) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4228325399) (lf 125355600674856) (lf 4228325399) (lf 4228325399)) (lf 6376005711) (lf 132506789159081))) (node (node (node (lf 1122437) (lf 131407344681134) (lf 1122437) (lf 1122437)) (node (lf 95119098552483) (lf 3375457) (lf 95119098552483) (lf 95119098552483)) (node (lf 139100905971869) (lf 16644964464) (lf 139100905971869) (lf 139100905971869)) (lf 48934106603593)) (node (node (lf 1450129) (lf 1007675) (lf 1450129) (lf 1450129)) (node (lf 102816082649251) (lf 11275378728) (lf 102816082649251) (lf 102816082649251)) (lf 97322144410151951708749891) (lf 53332690034719)) (node (node (lf 84628054252200188107210760) (lf 3244303) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 91882494649641645356941328) (lf 12080021521) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 119311039013001) (lf 59930162274341)) (node (node (lf 4228112411) (lf 3506487) (lf 4228112411) (lf 4228112411)) (node (lf 3825541145) (lf 16912908340) (lf 3825541145) (lf 3825541145)) (lf 14966972615) (lf 109412288176133265261412394))) (node (node (node (lf 79791760533807327459983364) (lf 141303419363561) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 2751782947) (lf 3457383) (lf 2751782947) (lf 2751782947)) (lf 516155) (lf 119311441666201)) (node (node (lf 1220629) (lf 14093889000143992897598) (lf 1220629) (lf 1220629)) (node (lf 7315365933) (lf 15033475168) (lf 7315365933) (lf 7315365933)) (lf 117111478853827) (lf 122610245099679)) (node (node (lf 7969822186296669536392) (lf 3490073) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3959857203) (lf 15301640209) (lf 3959857203) (lf 3959857203)) (lf 113813212455107) (lf 7047241799)) (node (node (lf 8191210140627843104918) (lf 3547567) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1116998273120764072) (lf 123158187999296) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 132505178595529) (lf 59930565189677))) (node (node (node (lf 1679505) (lf 9445818464107209818288) (lf 1679505) (lf 1679505)) (node (lf 89462576903014139050622984) (lf 3441009) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 35737953509409) (lf 12765696389844703002650)) (node (node (lf 117110136316053) (lf 141303956250817) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228259887) (lf 11274616839) (lf 4228259887) (lf 4228259887)) (lf 47834058006599) (lf 12987084341976047943712)) (node (node (lf 120409073885339) (lf 3522851) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538661720085) (lf 117657945423896) (lf 33538661720085) (lf 33538661720085)) (lf 7315529805) (lf 7047258153)) (node (node (lf 106113677893785) (lf 3260747) (lf 106113677893785) (lf 106113677893785)) (node (lf 105015911211163) (lf 119860995244116) (lf 105015911211163) (lf 105015911211163)) (lf 5839151123) (lf 132507057823949)))) (node (node (node (node (lf 1204359) (lf 909419) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 3424599) (lf 11476983971) (lf 11476983971)) (node (lf 139101174472891) (lf 125359358771296) (lf 139101174472891) (lf 139101174472891)) (lf 52232775720983)) (node (node (lf 1695879) (lf 17249018073) (lf 1695879) (lf 1695879)) (node (lf 58827831877675) (lf 3506559) (lf 58827831877675) (lf 58827831877675)) (lf 9445602264933595545760) (lf 16980385949)) (node (node (lf 711652314142883974) (lf 3178761) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1450033) (lf 15704342535) (lf 1450033) (lf 1450033)) (lf 57729796874309) (lf 876643)) (node (node (lf 1286299) (lf 3260721) (lf 1286299) (lf 1286299)) (node (lf 4228177943) (lf 16912810024) (lf 4228177943) (lf 4228177943)) (lf 7449731147) (lf 1080992018976014504))) (node (node (node (lf 1105927) (lf 62129722695729) (lf 1105927) (lf 1105927)) (node (lf 125905692565667) (lf 3490145) (lf 125905692565667) (lf 125905692565667)) (lf 9298023808194401632412) (lf 48934106505241)) (node (node (lf 1812111379) (lf 17249050861) (lf 1812111379) (lf 1812111379)) (node (lf 1053937981860438178) (lf 12483338298) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 111063963566275) (lf 6510338127)) (node (node (lf 119307280507029) (lf 3522835) (lf 119307280507029) (lf 119307280507029)) (node (lf 106114751783081) (lf 12885426193) (lf 106114751783081) (lf 106114751783081)) (lf 8560226109437932765320) (lf 107598678058756990325784612)) (node (node (lf 6375858207) (lf 3440955) (lf 6375858207) (lf 6375858207)) (node (lf 35737953443865) (lf 117660227125306) (lf 35737953443865) (lf 35737953443865)) (lf 1712209) (lf 130307900137643))) (node (node (node (lf 7379382255801213173892) (lf 141303419347177) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3154436131) (lf 3391851) (lf 3154436131) (lf 3154436131)) (lf 516127) (lf 119311307448473)) (node (node (lf 46731190542357) (lf 8657969249) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992683) (lf 15704563818) (lf 12684992683) (lf 12684992683)) (lf 125908377182403) (lf 1008928926440472734)) (node (node (lf 32437673631771) (lf 3244315) (lf 32437673631771) (lf 32437673631771)) (node (lf 417827) (lf 16107044881) (lf 417827) (lf 417827)) (lf 129206509461699) (lf 7449894983)) (node (node (lf 53330676293663) (lf 3342661) (lf 53330676293663) (lf 53330676293663)) (node (lf 34638710399003) (lf 16644571200) (lf 34638710399003) (lf 34638710399003)) (lf 132506252353741) (lf 13429720636300764741676))) (node (node (node (lf 1679517) (lf 958563) (lf 1679517) (lf 1679517)) (node (lf 89464347826477860678565896) (lf 3359091) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 96718788228421268019740704) (lf 14967070875)) (node (node (lf 7822230220957683957892) (lf 1157561459784024256) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449468971) (lf 12482723847) (lf 7449468971) (lf 7449468971)) (lf 5839052867) (lf 123710025179345)) (node (node (lf 120409073868947) (lf 3326245) (lf 120409073868947) (lf 120409073868947)) (node (lf 93091568007182266614972436) (lf 128653061865496) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 13758980293) (lf 62129454227529)) (node (node (lf 7084274890716363292816) (lf 3391821) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 103366643761306) (lf 131955623329876) (lf 103366643761306) (lf 103366643761306)) (lf 48933972369477) (lf 139104127590605)))) (node (node (node (node (lf 1597587) (lf 7449960495) (lf 1597587) (lf 1597587)) (node (lf 55528088969251) (lf 3227993) (lf 55528088969251) (lf 55528088969251)) (node (lf 139100906021037) (lf 16913268832) (lf 139100906021037) (lf 139100906021037)) (lf 12617996333166656897094)) (node (node (lf 927837191354318982) (lf 16711884985) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994520702001000833058) (lf 1105925) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1597507) (lf 1008926177527169180)) (node (node (lf 1253401) (lf 3178765) (lf 1253401) (lf 1253401)) (node (lf 62126769446959) (lf 2031623) (lf 62126769446959) (lf 62126769446959)) (lf 99135754527527676485877768) (lf 7181459491)) (node (node (lf 12684861589) (lf 3424565) (lf 12684861589) (lf 12684861589)) (node (lf 1396149973103722518) (lf 116560312827956) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 100949364644900102929465414) (lf 67627415085163))) (node (node (node (lf 581639) (lf 111225898279995991999184944) (lf 581639) (lf 581639)) (node (lf 125906229469349) (lf 3391845) (lf 125906229469349) (lf 125906229469349)) (lf 4362592315) (lf 53332287234073)) (node (node (lf 3422740499) (lf 140754468831420) (lf 3422740499) (lf 3422740499)) (node (lf 3288703019) (lf 13422862408) (lf 3288703019) (lf 3288703019)) (lf 55531042021443) (lf 6376087583)) (node (node (lf 119307817394325) (lf 3277077) (lf 119307817394325) (lf 119307817394325)) (node (lf 132503030833321) (lf 14227767313) (lf 132503030833321) (lf 132503030833321)) (lf 1663051) (lf 130307766132901)) (node (node (lf 12819112095) (lf 3277117) (lf 12819112095) (lf 12819112095)) (node (lf 101716973658265) (lf 128655343566906) (lf 101716973658265) (lf 101716973658265)) (lf 53331750395977) (lf 1071986469458493610))) (node (node (node (lf 630801) (lf 132507057660081) (lf 630801) (lf 630801)) (node (lf 783718705347707014) (lf 3539307) (lf 783718705347707014) (lf 783718705347707014)) (lf 105565935583390) (lf 136904298930329)) (node (node (lf 83418980732527781374738436) (lf 1729453182927241280) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906250925) (lf 2031749) (lf 15906250925) (lf 15906250925)) (lf 125908377247941) (lf 70925010329689)) (node (node (lf 50031738740763) (lf 3522845) (lf 50031738740763) (lf 50031738740763)) (node (lf 1482805) (lf 2064401) (lf 1482805) (lf 1482805)) (lf 1053955576194228418) (lf 1612349146718289990)) (node (node (lf 53330676293657) (lf 3375433) (lf 53330676293657) (lf 53330676293657)) (node (lf 94902964506261946789871642) (lf 119860189937736) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 8855446076609906966672) (lf 132507057873101))) (node (node (node (lf 385041) (lf 1007699) (lf 385041) (lf 385041)) (node (lf 97318121808009) (lf 3506547) (lf 97318121808009) (lf 97318121808009)) (lf 106115691389089) (lf 15101288653)) (node (node (lf 47830433718291) (lf 3219847) (lf 47830433718291) (lf 47830433718291)) (node (lf 91277957943850287122169894) (lf 13422362631) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 118210990497987) (lf 15101272273)) (node (node (lf 981886983818403986) (lf 3457321) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 101716973625493) (lf 98967321215016) (lf 101716973625493) (lf 101716973625493)) (lf 1712333) (lf 136905372803301)) (node (node (lf 8265006124671490523280) (lf 3211601) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 35738222026797) (lf 123159664394326) (lf 35738222026797) (lf 35738222026797)) (lf 12544308436063486623812) (lf 8855504637150434525356)))) (node (node (node (node (lf 73733) (lf 132507192090799) (lf 73733) (lf 73733)) (node (lf 55528894308389) (lf 3490139) (lf 55528894308389) (lf 55528894308389)) (node (lf 139101174472885) (lf 16913301604) (lf 139101174472885) (lf 139101174472885)) (lf 12617996332616565440534)) (node (node (lf 401425) (lf 136904835801273) (lf 401425) (lf 401425)) (node (lf 129204361732267) (lf 1187973) (lf 129204361732267) (lf 129204361732267)) (lf 5033746499) (lf 1135030265628426396)) (node (node (lf 18143619751945) (lf 3293453) (lf 18143619751945) (lf 18143619751945)) (node (lf 62126769446953) (lf 10200743953) (lf 62126769446953) (lf 62126769446953)) (lf 119311039013061) (lf 55531981545509)) (node (node (lf 2214846491) (lf 3359031) (lf 2214846491) (lf 2214846491)) (node (lf 3825639465) (lf 125356405981236) (lf 3825639465) (lf 3825639465)) (lf 16040730831) (lf 59930564976683))) (node (node (node (lf 1630343) (lf 132507192107241) (lf 1630343) (lf 1630343)) (node (lf 8412526037914533249156) (lf 3539301) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 4362592287) (lf 119311441764505)) (node (node (lf 10134659219) (lf 7449862207) (lf 10134659219) (lf 10134659219)) (node (lf 3288703013) (lf 14362386518) (lf 3288703013) (lf 3288703013)) (lf 55531042086981) (lf 123710025195735)) (node (node (lf 101715631349897) (lf 3277079) (lf 101715631349897) (lf 101715631349897)) (node (lf 8855234388183685070992) (lf 14630469649) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 58829979639883) (lf 129757943210148)) (node (node (lf 14966579355) (lf 3408193) (lf 14966579355) (lf 14966579355)) (node (lf 136902151184553) (lf 109964048269376) (lf 136902151184553) (lf 136902151184553)) (lf 101553310987325458780586000) (lf 62129722712165))) (node (node (node (lf 630829) (lf 141303419117745) (lf 630829) (lf 630829)) (node (lf 1384489) (lf 3342701) (lf 1384489) (lf 1384489)) (lf 1581121) (lf 1794139)) (node (node (lf 99516339626131) (lf 141304224686305) (lf 99516339626131) (lf 99516339626131)) (node (lf 8707709976289488486564) (lf 1105937) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8412670172896167501956) (lf 12986944728738332016672)) (node (node (lf 10404369013426501148690) (lf 3244321) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 29140480991253) (lf 102264782405656) (lf 29140480991253) (lf 29140480991253)) (lf 5436448843) (lf 1612349146315407398)) (node (node (lf 123705863954589) (lf 3490121) (lf 123705863954589) (lf 123705863954589)) (node (lf 94905178115550791936065562) (lf 131954818023496) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 5704933443) (lf 130307900350637))) (node (node (node (lf 647199) (lf 679987) (lf 647199) (lf 647199)) (node (lf 8560118009301034123428) (lf 3187075) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115557171377) (lf 16980336853)) (node (node (lf 2080563219) (lf 3326211) (lf 2080563219) (lf 2080563219)) (node (lf 16040468655) (lf 14362001415) (lf 16040468655) (lf 16040468655)) (lf 963880284776317062) (lf 15101206689)) (node (node (lf 4093878299) (lf 3244331) (lf 4093878299) (lf 4093878299)) (node (lf 101167217803412) (lf 116559507521576) (lf 101167217803412) (lf 101167217803412)) (lf 1941709) (lf 136904835899561)) (node (node (lf 2886000675) (lf 3375445) (lf 2886000675) (lf 2886000675)) (node (lf 35738221977645) (lf 16644751446) (lf 35738221977645) (lf 35738221977645)) (lf 12544308434414017740820) (lf 1957999))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x358a482c88f1a7e350c67c8d6f119a35245508905186a2ae44418ad91592236446e877d15a235a45584c359a92340c5504905919a21cc1dd8c9b15721aac4418ad91592236446e8ad11562201422088c1198a2a145458ab5121a24144b889a31ace0e4455282431869340e6498ad899f3350c6a48aa10776008c00f8d0319f235d43b08cff19362ae467b8a01140a240c4838973147634e4564877f154a3416126826a99ff352455083bb1aea194432c865715722ad45628cff1a0935d645086510cb2195c55c8ab5158a13ac2ed8d050d5635ce62e86169ae32a1c5054d039a0633926a9c3bb19362ae44028cf718ca2302681cd431a0635cc6864cff9402240c67f4d0d9a922a841dd8d750882354c562865719362ae467b89ff140a24344838a851476359456888d11a19354e1dd88d31a4e35c4542890d1936354a6bac8a10cae2b1422088d31ae135ce6818d4319cf23346a48aa1077611046b88c9b157233dc4ff890d150a339a6b8c6510cae2ae45628cf718ca349a681cd431a922a846b88cf98c460eec4508c9b1572189c55a87891a0633e26b8cd431adf188c6a48aa10776326c55c8d6d8c4a34fa6b3c023003e1dac6b34c9b953600740738c9b06fa35ae16c837e9ad32ad42208cc49acf0c7c1374d25993a28d267cc7610efa349467c4d658ec21ddc6b04d6391062ad43be8ac89a4b34945644d619a722b226afc2371abb1dec39f4d55884e10946aa4d5b89d61d5a6acc2370ef61f4c39f45898b0e16226abc6070701336e1d88cda9aab1fac039492d88120dea480c083120224b26a9c9ff0e6535466a088c09a9f290454389d69a3b34742fc4d4d94022a0c5144cc5804a007c2de8769100a331428c4d05804a00842fc4cff93b225cc0128023003e1d84682826b0a322a942de8cfe9a9720644604d4981fa351a692cd251a71351e6a18ad49a8b1f9c0394979921625e26a1c889157925d653e89749a83330451a4d3f99722b1269eccd3192d34ee35788c89a7300940118cba9a6f135439e4d358fd621aa699c7e710d534c63f288b69a231fac6884cb5996a2922697c8051a5b1c1c3ab4d2b89d634a6383875a8e6733dc55c472d8e5a21bc3994cc5998a230a673c8c519ce1aac5624d278d562312692ca3712e5348e4608d219982289a68fc307012d347650186e7120a28aa632cc651509346e27087569a33345c4df45898b1223024dac9b5080533e6011801f0ec21e2467c4d1795062652682c025003e1d8468285191a2b16f45684d139982230a51bca83146d34463f680729a1f312c4b849479462251a686c8051185342e407875e9a13267c683ca871379252e53f894a9a0b1e14681c24d154934060e2845a8c0323142ca88c28bf317e44388600924b020c0ae8925129b2a044a64cff8f0a2b4267ec80b118133ee20a83ea99f309ac5524cf7804a00846794cf589ae01ca679c5db0bf933c62fe8ab892ef241c4bb4cef9102264c5438a6e99db1b142a8867299d71fc40394ce99982264a654c025004232a2673c8cd11ca230c4028ad099cb0dcc5584ce3804600841a2836f07223386625899299bf240c5214cdd8d4a231266dc33b09292676485899c99b30efc19d828499af10840394cd59212281a669c5fd19a328ec5358a04999f0dbc666ca07199728c44cd4cc993b2331e5418a00998b33044eb4cc398da2662660ca87150932fe11b837a997b13a43ab4cbb8e0e1cba65cc8db15b10dce46e8ad886d30da44398372935724344d54cb789aa14d265ac51513bf24244ef4cb38fb622da658c4f10c2e16543ab4caf919632b65078cab94fa2a2a4e9ca7b13a532a62ee85fc994f107c24a4ca5883e22da651c951130329844c04ca18e2217944404c9f868a0e7c126836f0eb6264c64eca871481326e304837d033632662bd8072992f220c25e872e992b1c1c3954c9381ce0eec459837c9923106c0394c8f915217744404c8d85c60a5a645c9e114fe272a644c7410e7e15f43f48072990f1d0439f857d09b1321638487bf0f4529365438a4c99071c243d545738ae60b440394c81948231fe543897098fb0a741f64c5b98b6228c6084c7b820a040c63a4c79934a31de5358a4698eb09441298c3d987a001a639c3e70ce531c606385fa98df114c1f54c6d920e28ea635c0fd072531a6126839098bb31945054c5b98b60a9462e8b45158e305c633c6830d0a01ca632c90d13fd318e3a1873d0efe08ea626c0070442313262fc68300e5316e62f8b45158e305c63183ef182e106462d4c638f72311c20c83ee98bf2d145638c5f031a316c60b8c470f7131863da87bb05ba15cc0394c5f98be05bc62e4c5f958e2c245a283e9037a317c3da87bb0ae6318400d8c5d02ce1544039809705b60c1c1084c618aa6317262fc1bd168a2c24563830b012e16943dc88a5182e300c0b38c4698bb22946014c5b968a2b1c4528c171806105c2a5807298b3249448cc06111ef23dc48c4c5790021d6262ac8f1000d314e2a987b898a3034c627c007189b01844788a7f122d312e543899e989329043ab4c478fc61f840394c4588120faa621c4471185310625e8bd8987f13d42a684ae987b020c47a8a81124930ee4928082987312ac3d94c3781c2182261ac23700960a0a619c22906fd30c60738608985f30743b18c26985b2fc45ff86251829) (q (ReplayFast.packedGroup 6 0x221c6c94dc19b8227fa6e8cdd106d9376618f88369baf12f42fb4dd58bb617da6e9cce1072537466b889929b9f200c4604dcd91a6358a6a8c7090f7e200c4678d510e55372e6a0872a9b9319445aa4dc78bb617ea6dec7611b7937162ab867299bb10ec66e4dc391122cf24e2ca9108d6242e48589c49b8324345058dbf81fa18626dec4eb1b77203c3ab4db98d5623026dbc34d072536d62de88349b6710d42238db18922103c5964daf901e1d626d6c5e511e536ae21b83929b53177c2f08c4e9b4f1c243e284bf0e5136964cf8a871281368e22083929b431384297865a91eb2a0447a4d9f83aa316662c80829b3b03f41ca4c49950e31226cdc345072536663d587a30ac6150a066c0cd06d933ce0688cf29b2f0fd42354917922e01826cac6230c8a196459e8b211b27176c6c8c0d10bf5363e25e872898ab334c39448f391e631526c6c4eb0c2d362e068836c9b1314bc59a4d87897a1ca466885f69b0b0a3c14a86670cca054c0ac85410a7a313a6c1c8d10876231a4f0ca7f13c110b6255856f09b910ae216806d085536064708d7f0d22335a6bfc8b70d263442699c5cf1a65335e2118cd69afb15e42ba873c9af31a3467588b70d1e335a6b7c5710aa935b62bf80730d1e1fea6b3c57b09b13586607864317f1354e6a98bd90c862f526a9c6450ca62fda6a3c57b09b932fe65f8d4716fa1dc45ed4d478eea1dbc5c34d3f814a02a459e8b450c861c1268ac76317f1344e4668889157e2cf45fa88cf17fa33946004cbf997e306a686cce31a071fc46334cf9919e2d42678c761005600b455b877319cf1d045654ce599c61fb46334ce3916e10846334cbf97be1dcc5c54cb98eca1d9c5be4cb58d4a302a64dc3bd03da052232ac6550e09320620f837c98bf06546884c358c0e14d254dc8a519fd28ee4358a0185fe21824eec2db00e5242612a8282920f29ac4ee49058d461b82481c4471a4d183e174846e870f0b6403943858882230a1b9cd4915422a6c00e8ad5070a0e1c1b988a7114a228c5568ad915822b343078aa9073a2ac4207874f916e1a146234733921228f21b9c38707360e1456a8d4915422a6c00e837315620e741d188a7114a2aa45528aad15b22b0420a837d06f6038c1198c5e870f0e1443c887510da2b546a48aa1004600841c38889157a229c4518aad15b22b343078aa906de264c4cc899b121a241c4848a411476281c3998ce311421d846b2890515a22ad44028d5a8c1f2a6c00e83bb082a0e2645b837d0332311a1c3c38510f221dc4368ad51a922a840128023004223341b98ab119722b14444888f11222af422086ab15b22364568880511922a14486899313fe0dbc5548c9b1ade33c21c2cad51a922a84481839b186a0e141c388a107122aa4442839f15921dfc552438991421d844448abd10de009400f8c9b1a062ae44418ac90eee1df45688ab5100a13ac65a8756870f222455e8871004a008431186510cb2195c55c8ab5158a13ac3558617141a331c2fc4385873632fc3b08889157a0e241c383850c1e2aa41cf8aa50efe1e246408ac88c1f222455e8d49154228043b080f315362a5c0128021003a326c55c85db0e9e2b1430785fd1a1a2814558890703da28ec0a489051a7235f4028460f8c4e183c55a8783120a2b44662ca35100a243454288ca8e9f176c01280210c4a1aac2fe89ff121a282c5378a850c2e22043a788ca94031d84012801f0c46194432c86570c922ae455a8ac5157a280467b4cbf87363524550888911422af431186510cb2195c3998ab9156a2b144ff85db09d61aac4868a0b0c2d30d64818ad519ce30d46728aa8986b30d4447839b1a922a8464d8ab911062b6456488dd15620e8c5528cbf046e22c439f4c35986a2aa44428ac915b21dfc46e8aa507522ac261ac8cd186a2ae44418ad91592236446d88dd0efa2b445628ab1156a11043188cc499cf240c56a8ce719cb0e746724ce7919a240c1cd8ad51a922a845548889111e326c55e8ab919ce2ac447488e7158a2b4435586251aa5339e55e8d6d19cd320655a870709d634e4692875a932b201468949058ec21df46b0490395aa35245508905155234fc481886f10e6221c4428ab915922b64328899511421d843bb877d0efe2b4455a8aa5049a201467c8c810eb126566a48aa1004600841e083c315622a9412684410722267c48689711326359c1b48ad107e634c2481c9051552352455080230042222455e8ce3068a0dbc4ca89991336240c483890912e628ec503873311421d8469c8ac90efa1dfc55a8cf9154928065008a051206241c4ec8a3b1a2a1462671c3c107862ac4552824d0882338a399c6230ca21cca69fcad5120a2aa469f8871110e221455c8ac915b2236446d88dd15a22b145588889157a1aac6a38d7b09aa2ad43158d789af722bc39e4d478efa1dfc55a8aa50c5613ac6b386171ae225c269fcad51a8e34fc6bd8ce49afb1dfc5644d7b919a2414554802300420d141b78993121a2a146b1c6ab19fd34566b28d149a872a1c51a4cff8882231267cc023003e09343b6826a920b35245508d4319f224146818cff1ac535e622084eb11a635de3558d271aeb32b430b4d6994fa283a6b1c86f0776008c00f88a119361d8455c888315921dfc3be8aa5156a0934275875b190209aa681c3bb0c46228464d8ab90c4e) (ReplayFast.packedGroup 6 0x200467c88a30d5623045458a8514fa2a1c5018a0f144e186470886e1166a1964590811903ae371c598888711ba329c5944db380c62d6433f8b391b7a2d2444188d91bce19e45a286251b661aac3c18ddf166938ee05480a309c213ac71d4e678ec61ca270dc77d0a6a14cc26485029b1302a40518a8b150a29f45438a0f144e185c73484e11b1132de3268cb69c2f29f45014e1196a233e43558dfc9bf329f451c4de79bf22cf24a2ca7d1289358e6b18a8c9bc31c1c3b38e1693b729f44ed49a9938e26a26b1cc770ead021645188c280cb0ef424540639bba02a4052806300ce021403286970d3a37845aa406580ca2d52655c6170eae28be63b8a1080cb2d643448b4516821a944528a2f00ca2d240428d6316a2384c3838cab1662234c4608a8b14fa29147338db38152029c04380891c22379c4354cab810a2d6451780650d122d146b18b511c262d0435288a51b66232c6558a45145e2d640328b490152029c3838e1b10d6399e3b087830eae2cd42758dc29c37029c0528087011222d43ea8495104e22547084e138152029c3ff88670faa203c5a64d6396821a945a488cf1ac6384c5984db3814e02946d94e13994e2ca444288a511122cf41a285e30e0e20144408db11c0732ac5394d63919e2d0435288a51ac60fcc2208cff15162a1453e8a87148a289c4de8e131142222459e8e69100a380c59a4e13873611ac23481d7063e2c841e18b249ac72d0435288a5169222dc3de8441119e02a40518763100a30d446284e1151a29ac5348835106e16f418f8b35164a1e242994a2f945e370a61ac7631a5e37bc4624a2f9cce2d643448b4516821a9445288dd166223645a888b3119a021405480a50146178c5178d6315162a245428a7d15062a1c5078a1b137a199c0a68e131cd22cd470d84e10c3e185c079862d164205240a1889b1869386e46680a9014a028c29685330c0e1e24592831f08de226c0a58e1a9cd318ac6fd4d63968222946b14a2f8bc61a944528a2e9ccf2d643448b4516821a9445288dd166223645a888b3119a01940428889167a178c7338e69166a18ac2de86dd145f28a45178a831462286c54786671a4e05347094e69873602a405280a30a5a14cc303878902962c941d78b209ccf2d242708763100a34bc732cdef118101960328b58996f1df465b4e13886a10ec709406580ca2d52730ce311b9d32de05480a3196d397e546883b1caf29ac5344de191b61c12032ce5700ca2d346de8b51010a2d046ee80a9014a028c031806711122cf4401870f0d6639843828b450d2e33e46e78a8b14fa276c5228e5f1bc214d459a8e638ed2356a6f0c7610efe37843ac4e5f8962135472f8b349cc32d044448b3d0d66395c0328b4d1b7a2d440318067119a22bc44688db1b9e1cf45a28697151612c426a8a7d166a276c72fc7690c5613ac2de851280cb021c0328a9f0112019c3ed87b50f66155400c84ab055a1cf463184151cbb223445b4e57810e022472b88249cb738dc30b4e598aaa1ee272bcb551b7b1f9405480a711b21ddc43540859bba36f436986f9010a34fc5aa4ccb940e332c1b64e558876230a729c7bf1c8902165aa806700c636f4325869d0cae2c8459c86f90c462d040428873110e2ca46538b310bc61acc7274e51900a13ac6ba88c09c9f03f41d28dbf088239366f28392810b2d5403380631b7a192c34e865716422ce45a085e30df2188c0438085114a1acc7268b29194e2cc422d80fd074a36fc2208a0d14262a0c5188a1b134e199c1c9814d069a33ec5964e4d81a237046e34ca7814e02941da8ca69c97312c4ff4e499c4211a2723c3f3116d3916384872a9b930e4c63d8390924f249c0414dbd9682018c03386970d3637245a2862316422d54326863d166a2cf42f186a3114a391446c86230152029c27586171422284c5358a31148e2a3c7238e1110ce1ddc3ea8b49169a1c1c6de4e4791b202a405380a5010e02243ff88271182232c3ea88d3086a21ac598889f0925391635185e316a233e42de86dd1c8728ac53e8a0f1b7d390669086e09c7f1b9c71eca31145d371600b816f1b8938ee2968b349c73075c6df86e11c6f35c45134e3590f20e4263fc88104d631fc5374e33900a2302718c8351c5f2a14716ca8714c538ae073814a9c532004713c70f0ead38961a2836a9c4705343334e2187e61ef445b4e19818e386270fc0e1070138761e380e70791386e0eb8b209c3312c43044d43910a087c64a499f9a86267a70bc21f0e5d36c605380a51192230421a88a71b61385646088c9114e10d4709c3eb1659384605480a710d222bc4324dcf9146373a486c0a90146019c54f852d0a6612c43b08e030efa29045a484dd121a30e451a8e0f8f7a1ca2706cc9d13fd382e1dd83b516422cc4704c6331c0f075c3704e0581a20dba701c7610efa1e245a48b251c031c1c6ffc24d0eb137f63188dfb8b7a1b726eecddd1bf322245aa4cdf849a22043ac8cdf14e137de468844119fe37d61c88df3951637c653e89a29bdf2a2c6f6ca7d148937ae441821f06d6330c64b4de9888e232a6f3c7d5104d377604480851bb937965098a31134d378e5068a8314e137861268b249bbf176c27584bd0c2e31742fb4ddd8d9e1b4433c8b589ae735cc6e34cbb8ec2138405480a309d62cd43be852d169212c410f8cba9bb7))) (q (q (ReplayFast.packedGroup 6 0x323615b8c8c83e302940f8410f8076043a089c03b0225044601d811084b700f412d41158076045226cc02d09b103c601480f08683029c1a041f3814a07ca12cc03d04b1097601e825c84af00f412b44dd805a137226dc02d09b5137e01684de848300ac120423d805608f211fc02b047d08ee015823a9c0702947424dd780523a8a503c56f140d10b6016842c91e31c1c3888713000e08944788a7f12d132861658340950b19645b24a3983ae0eac23549a383361a7c038843287132ce455d89a3119a0e2419d8bf31d6e3b921c4c9a3119a3ae421a8b3915762fbc4678bf117e62fa41df88891d560e2451c8e1117ca2e5c33c87e30fe220141a28be717da323c2f186b31bae380c46549a393462fc2522c04b0291170e2e1852c93472ce455d83bf13460cec4738ee517e5268e1df8b3915762a145f488e91472268c5f98eab07122e5c70887f1191d28e64528bf30cf22f9a4d1ca8517d223a475c8bef100a22245f283bf15fa2ce42288453012e160421a8b3715722bec4618a8b14fa28e44d18a4514e639d45cb8345194237241d08b651d52195c5e988a10ed213ac3bf8d2f17d539d61df8e87125a2fac10987630e0e3b743954a8597e62fbc73a8eb9086a20144448be50d5623245428a87144e2a2c53e89a3077e2ce455d8389172e0d147348bd31d523b6a1c4c40f1d0e0e2445b892d1a0e15fc11980729dd338bc4614ee78faa22da772c40f18be1252771c1e709293b862d5859d10d13b7e431859f10d53b763de8eab17e53b6e5b28ed9874231aa529ca6b14a53b5e025814a932f29f44cb4ed58d662f9a527ca83149d3b4e3558eba9da31f743d9856f0e793b3e0df83ea9d733ae45f84c5f98be22da766c7d70fb201ca765c2a507d1248e49180829d930b441574ec78af61d0a713c4eb1c4d3b1617a82f307213b0e2278ec18d62231248fc0611446247a75fc87b0e513af6380886a94d3218c2bc8868945b29a45358a2c9d770d1407e83a1072a379430e4eb9877e39d455d8b3917e6103c45b848d091e0b5c2bf819500e53ade1df8bf09d6b07ac2484eb38e0e2faa47ac8f5000d23de190806111ee262a4e6ca7b13993ac617382e507213abe15483e89d5b21fc6df4eab881e22da754c7891d4f19644504ea58f7e2fb2751c0c1031603ba750c20d04813a7e02581409d3b16bc27085329d37083c1f44e999c5e20da74bc04b0cb2052274ac0fd16c93a4e6568dbe9d230b341f44e8f84a21c4c3ac4e8d901e2302745c2ab07d13a26264873c9d0f08dc4964e2d89c238b2742c1b3031207c2741c1e502da071a73ece7d0ead38b62d7852c948320d47168a409d03153c2574e7f8bc62f9a73ec87b0c3539ee47585d110d139e6269873c831b0fc41f4818d18c135160418923121d1fd63f48d448fe71fcc03887f49cef1c1c40287589ceb23745f94e7394fa29143ac4e718ee23762726c34d088e0f6a683c06f00da1fda22bc87310e203f47268e5a88ab115c048845494170e940eb8dbf08d6341c5054e6f889e1aec4624e6d9c62310a72dc0fd0c5e186a71dc87910fa38d66b188c2948f1d745228a4714fa29ac54589a51c6a230a70dcb8518262ecc18f843b08d13856349869100e53846346868f00e51aa635486e50b0a185a705c06f00e210a26f3c6251ba9378e1bf837b032e03b26ebc70f1101321e6438dbd805a1d026d9c5790ba5361e3838d869b630e8c1a68d95886e0e42538ca7111013626115873e9a3f00f468f4d55805200b43044cf9975a2eac5d98bb1199318c42ee8dd699771ddc3a24ca790d6066c16a8428991f221c4428bea96b312f4647872918da29d2596c21f165a350a491ca7f12452cb6661836a940f12ac2ab4a03981619345eb490d8eae349439447339102378c30b4089959635545cf4087868e0daa033c5f719a21cba031c06316b219fc59c8a031692220c6d98b5114062d243b1870700ce379c0318b590cfe2ce42ed8679168a189404380890e662ca467c88250d5620146ef8cab1c162cd42708dcf121a2d32399cb4916721d8c38385db0c4a02a405186ab100a377c59a8cab09c238ec29984b10f1217dc5928a070e6632ea507ca2f0c2d280e0338db31bce018c5ac867f1672176c33c8b450c4a182c05480a315c2022470d8b3509d638443558e5a91331d8c25e8513199217da033cde716b2018c33c8b450cfe2ce46d98dbd16a2176c3128087153e02240338cf9104a1aac59688b3115e22646538a8b150a362453e8a87096230e426c8a03141e289c2fc86590c321b8408c8b20994f36cc5a8880500c62d6433c8b451bce1aac70a86710f652cb66d98b51100a018c5ac8679168a379c3558089010e209467c867f167236f45968e6d1662329c6d88d95165139b66f38b5900c619fc59c8679168a36cc6de8cf90112021c41286ab16a220145968e6d165239bc6caca8b150a29f45438a03144e36547088b349cdf379c5ac80630cf22d146d98cf90d562d444028e6a9cdb379c5ac80630cfe2ce46d98679168a33e40448087104a1aac5a88805165a382c735c4411191382e2ed8625014a028c5458a8514fa2a1c5018a0f144e17ec30c86e11c16031c08c80f302822c82596c86d10e6220c44388c116922ca454487db194e2a0c45b87b5166226b41f9841505122cb421d83d89b7b2d442ed8625169a) (ReplayFast.packedGroup 6 0x54c0ac8a870c2e259c54788c5118211241e9858f1876272438688f4950f28dc2c5870713920d4c47c89e512361d9c2a287c7150d3c2e1a38ef71e162fac5f38be50bc63c62785c3471dee3c2c5648b0b168e303c5fc8c050bc618947848cc7138e27242fb8dc70cce199424e80d10196055c2b08f211e3e3c8e26189cb0e2623ca790c9671ae22a3c51388c5089210ec77f4f1f8c2e141c36e8a271e3b33046c34f1b927a249a785c3471dee3c2c2ee8f198e0e361c78bc9c915113c562b8857b095d3c4e38389629e230764787c8ff12c13c3600389d49e173bdc6018b8317ea0e7c2ed821f0c4a2cfc5818ac11e0e3c265448d869e0f0d1c6638d1713920dbc043870b0e1a034c06583fb11e6245c782c4bf0bed3c0e2a288f913c93c0638389c89dff177436e86e10b1224744b081d902f6060433385fb1c2e2872674c43b15d233a44624efd929a30ea77dc9e30a892ba61fa8ae89df3229c4528bb09def3bdc60186b317ed3bde35286ab17e93bd61a683909de716742d385329de316ec2da8c589ddf03a420e837c9ddb03f430e4eeb9b0e2eea772c2ab1d9a1ed276ececd0f65168e04a85a30f762b841564edb8386044a75cc1d70dc53ade2d385029b5f1c3c6d74e879b0e3a1a754c8010f413a1e67f8ba89bbf1c243944dbd805636f26c3c447118935e62d588251a5f024436746cb805600a41bf46c98d96024c3644b59811e022c3674b2d908e213c3d94b1d90ee21e430c8b199bca0e5258acc1516e618dc5f04b11898e14b2586c8011821028e3b88c1c80a3028c0284b0987460e945ad4b0581fa2da2580c1990c112bf619f82d705961ed2578c01515e12be660a8bff0c5a2dca57ac7b315c21ff256dc20d15b52bc60708aed86fe0df416c823c95d30d1c1d4821f06d52b962a984ae95c31ecc16887ba95bf075c1d7847095b70b3411d4a97869a10dc1d1824d072234242344a87843a3252541c8e11dc92a064418b5894ff1d9c5964a7d9106361a53dc8e31af129e63138dde94ef1d8c697401b95a6006a53acabf14e929ce55d8a7294e32acc5384a6f95b629ba535cac714d5298656b8a6094632b3c5184a23956e288a50fcaab143d286e5518a1a94332b2c50c4a17954e285a509caaf142527ee56189fa93e72a7c4f949f1953a27c201cc027007100be54c802e937700744dd40a780563a1a04bc2f9014d01460138050809b009c026404f804e013a023c09b008d011604d80448093026c02440478062011a022c0310089012601880488027004c04b40118022025a007c00f012d006e58a801a94eb2c0400d4a7395fa006a538caf5003529be58e801a94d72c2400d4a619632006a518cb110035288e57c801a943f2bb400d4a1b95ca006a50ccb0d0035285e574801a94272bc400d49fb960a006a4f9cae1003527c656f801a811b023400d408b8116006a01fc03f003500f601e801a807300e400d402f805e006a4ddca970035023e047801a807700ec00d406193760182003c9bb000d25be4dd896e922b26ec48a4939937624e2041ca23010523f651188fc93df288c4fd49e9944627a248eca61123923fe53088fe91f7298447d49e794c2279a4c7ca61131d23e653d88f893db29ec50b496d94f625b249eca7b127924d653d8934922729ec48949e39502278a4beca8112f925ae540896a92672a04499497b94fe25ea4b1ca7d12c527265418a7092a72a0c4a9492f950624ba4e3ca83143526b654189ac92b32a1c4ac49b3950e286217bc9c705ed0b264e382c89257271c49541b1938e06c2494c9c7125102f64e380bc930f271c4d94949938e25222cbca310b2d24865188920930b28c450f49679462284a4aaca6b12a9129e53584a6841329ac104488194f222024b2ca771101258e539888092b329bc440495794ea22022cbc9f30b2d15ae4f6856a92ab27c42b5495393de15aa253c9c9094d0bde4c382f685932614164420992ca0822497c963041124ae4b38208836325640d8418792a6061a494c957030d24864aa8186817b24bc05e40839256020a48ec9290105018649080609237246c03048ff923a0182003c8ff000d23f647e800691f723ec00348f991f2001a751c57f00e536164558d849133220c44c4b598e122d626a8c8a31aa137ae3b98dea965b221459640679106019a486c7071219361e3b28d8698f700cc63d4c75806a31d262fc0a518bd377e4418dde99cb238467248f1804623c2044c7e50111360e4538d829207229c4814d0b8e1e342a750c3c31d5139de3b18e769d2f0f0c74b4d438ece350a6d3c8831b4d041e0198106864b027c1924323813e0c8a193c09f064d076604e81d883b702740ed40d78042035a621c8a718850c8604f83208447008c111422580460892279c03709e5130e01284c28983009426045bf814216fa023c01f008d011600f80448b8302842e04049803e012206ac02101a93a1e1668ea09d0b23747554ca1876a24b2053c0a7194139d61d88e869b6702a46d94d67805a359a6a3c02d1a8d140e01f850289ff00fc27f4501807e140227ec03f09f9014601c80508bb302a42ec45d38152174a2ebc0a90bad175605485d481d700a407540ed805203b2077c02901dd0cfe053833e867b029c19e4343814e0d0a0f7c0a503dd07d605281f4809b00e402641f7814a07da027c039009d)) (q (ReplayFast.packedGroup 6 0x37f217ac7191dee229c17a8f731eea2e845cb8b9d1736176c3128d8715162a245478e171ad2271c71e85fb0bee185c30c86650cce1b7437080ad093214f40a985070232130c06a8939139d3dd67b98ef7114e3dd41a38be7180e176c7ac4f7784261d027bac3471ee63bdc45385e31eb23d7c5c44f738fb622dc39e857b1ee3066c34b4f6391f624fa17ac7770efa3dbc17a8b97173a3d8c5d18b950bb6185c71b8e689edf3dbc5f4862717b13dbe312862b17a50bd63be877705ea2f9c5eb8c091edb176c7284f6b995a230217ac77d0eee178c17a8eff982639445ec42f58bc60d1c3be87770e320bd430b861906e63bfa17aca0d12ce331c54788c5118210ec40282f51b222fba77fc5e3006e13ac5e98bdf100a23045458a8f1c2e258c71e8f2085eb259c6b88a8f144e23144608f31089611244028bef16263bfa103c11d1dee229c17a8207174e3da67af8b8e9ecf242c5484f5f9ebe361a7a9ce5117c5081e77b88a7040e2ddc5ce8b9b1ea62e627b2cdf31de93d4e2f18f53172610ec6938a8b1be209341a683a307213d8e3be84eb17293d4e5948aab1e5e2e841a68f589e931c3c1e7c4eb1955081e77b88a707960d1c1038b8518062fdc2f183cf178e10ec1fa83a9118a2a2c54889971216021c70d82131ea90f3e5a28ac71e5e3d646084207868e3bdc45383cf040e2e047a48a8b1522265c6f88ded12163d4c59e8abf0c463cbc5fd8b3511420e6c79bc44718d12cd63b089dd849a36ba103c6230c5618b41038ac316822f5c26a877d0e821cf458087ef13b9081e1a385ed114e178c59a8f3708760fd46938a8b15122a444cb8963135a242c1ec83db040e054c0ac8f6311420e6c234836d05c60adc06b893713021c3c14c4f638eee1df45ef8b7d1ebb0c7c1d484689e6f0d1c79e8a8b1be23d745bd4b359eb22cd479b877d1ec30f0445043cf9dee229c1e78b811e923d7e7af8a8a9ea73d4c5e14f5f9be20d1c7aec44709470e7c63443cf868e17b445383cf1706128c5e2843b07520fd46938f5b95162a245488997135a242c7abc36d07b628e4235817b015e067c0ae80d7126b24d44a744a396822b0c7978c071b0e2a2c6f68f5910f6128a501c4470725128e5c1880f0946280c1268d0a94072d0427084eb17ae280c7ab44a38ec21df43ab84eb17ad0f3e1a385ed0bc60f3c5528ae71eb62dec21d83f51a4e2a2c5448a91132e35a44b189ad1216185c1ec83db1472128c103815302b223cc49880d7073a0db27adcaa7164a3cbc5c48f598e1e203c7a3c9c9196f2a2446043cf8bc60d1c2f683cf08760ea41fa8d2715162a2454889971ad2258c4d6890b010e0db430b861907b628e40118215015a00dc25181531e8d0f3e65b870f079d3d5e26a8f56996f178c6c38a8b1ad2185c27084eb196e2efc5e584d50efa1f6c39e4cb7966a193465b84d50efa3d5e45085310782013259acbdd156e2cd479743cf8bc60d1c39989c912b225945068a291512264c4c28619118a23041e78213101e3d544028c21179a2d445698f2e9eab1f947a5c7770e7d0bd66158ba505ea2ffa7a4cb3d157e2314460843b17863cbc4078bfa85eb2e3477b82f5114e3d2460a8c0b1522242c7a589ad1a2e0d1c2f68ad5162e3d5421d83a907ea28e41b683db07b2021c234815302b207ec10d831301ae24c44bd88f30e2a0a627aacbcf0e1e3d127a8c4cf095d3d264538f4885eb0d1c4538f4b1392178c605411d9dee229c1e582f5023a307c5c38b9f17f230141a385e31b0e2a2c54889971be2258c4858f5117923d4e21d83a907ea021c234826107213d465658b491e5e3d3e3878c18823b0f2c08e82f49e9b112c2248c589e972a247a4c8c508762f3c5aa8ad71e8a373c6c08c269e8b2b5c5aa8f2f184504762f68ef7114e3d1455f8c0117022af459e8aff17ea2e645fb8ce9043e0d1c5e18f2f17f61c246c38a8b151e265c6f889631c7a17ac2f48447073e0e441c9808706de09141fe88f31262035c08c811d0dc13d162f688a71e8a2b045818ac317062d045cd8c0d19d2087c1a38bc51e5e301c3848d871516265c6f889630bca179c223839f07220e4c043836f048a03f41fe8f4781ae23ec49b4f458bc63d0e3838f41914e3cf479fc34d1e2d3cf64538d869e7705646274f399512231279bcb6f16422a8c7974f35926a246a1e7c1ab1e6200dc22488c10b2624744b086670dc2054c1e74f338b7a145a1e7c3cf03b20eb40434f31814202743724f2f8d261a44796cc4719ae22da795c9c71e16199a794cc0f17f21a8c6024f279682004c007801113f53c9671e86171e433c8436e4a97863e2a5a791c4c3000e273a790c4a30bf617dc06585070aca3c8a78fc9a907213c661a389c899f3176c1e9cf1315150bd677b83d317662eb45568aef16562ed45c88bb1175e3be42ee862519f2331c4e385f71b8e199c33284b701a6032c78589671ae22a3c51388c511821b840d1858f05ea3bf40ad4f0b8c321c1c0d289c902b60d24784c8f9129d33e65d68bb30c4a2ec42ee8ef916562bbc5068a291512185c30c86dd0dc22314460858503420bd4480891d13fa25445438667143a385c67c85f70a0a12fc40285c0950f068405a817b02b50f4e4538ef71e162e5c5bb8b9d173e2aa45758b2717362e642ee86251e12331c4e385f70cce199425f84b702ae) (ReplayFast.packedGroup 6 0x265c7dc8df9043e197c1318ce716623f0a673ca9112160fd42358469013a0c7c77e8b0b0fca2c4a131ca8b132e3ee454489ad1be20d1c32f88b707e60db41ed80cb01a205744a7893d020e0e4a03dc07d068e23045458a89152237e44cb890b040e0fec673807500f6112c7df8263010e0dbc1f988b700c61ef47e18fbb1e423f367e48d0d1f97222455f4fc991122fe27ddc7670e561cb443d85f51e0d098e22588c100f63f1c7dd821f068e23045458997040e2a3c71e8a8d1cae37b46f880630d0a3c8413187bd1f9634343f28027005a3f227e5c7bd159633946238c1b183220dc1308dae9f77112c7dd4fc79522242c7df8a8b1bf22cc47e18fbb951226b45458df1068e22dc1f983db034a0e4a1fdc3fb0436021a673c44700fa23045458a9112163eec4cb8347040e339c1f98087043e3f1c210842300c6319c10f8213005a2b2c7e587429f8f0d1c5798f211e2322245e14ce780fa23045458a9112163eec4cb8fb9068e081c6fc88b700c61a147e18fcb06de034478887610ece3f1c015802d19cd3f1e3b08d111a1a32fc5b683c11d4d3c4606887bd151e38f45458df91f8e1cb42fa84bf1e623c443704fcb9516265c7dc8347040e37c410f8fc704c7098c77a4fc78f7a2a3c71e8a8d1cae3f1c013802d15322b2c79087e51f932afc5698dfd106a2adc2d7877d0c8a14d27e3c7bd1a2234345858b4718363f1641b8835062a3bc27e1c7bd0d0a2acc6338c471a221fc45e58bcd17921c2410f87710e553eee4cb8df108760fd423480871f6b098477a4d518bbe1c544b1407d80fa263e355874f91122e023a3ce5714091c7e0688a391a320db229cc2a30f6901f603e871f16f610ec462839d1522242c54489ad1516265c1fa843b15ce2a94591865f010e3efc4c785388e3f2a9c5928ce51716200c7dd4361887614e4462407d954e2c947da8aa7164a1d3c1ce8b7b1a1a33945c38b8b0ec62c9455388c115162a244d6874708961d3c1ce8b7b19ca2e2c6868b8700fa2a3472b8df1154a2c8c1a38fab06c20f6c1ec814f034a1c7c48b8d5112f60a640ff839886c32a9c59283f306c222dc6a88685188e2e227e0c5db0c311d3e3a3844b11822a444858aa7164a3efc5bd8d0d19ca2e1c5c58763164a2a9c6728b8b1a1a2e1c4608a8b132e3ee45468e57068e1c7c0438d5107e61d3c5c44fbf87ea073c2354747954e2c943a38fb5856a319a4c7c3fb154e2c941a3822105722e1c1ec8d0d08762dea3a3c8c1151635a41a38fb50ec2263c1cd88a11112188c5c085db12c61d1c30b498f95ce2a9c5528b251646197c29c8b7b1a1a33945c389538ec62e2a29cca8b132e3ee4548890b151226b41a3843b07ea3bf423483db07b2021c1b68081015e07ec0ae894f12a225b447c898f11fe089425b83230a721f242dd89529f6b23045458aa7164a0d1c7da839d16f634345c388890e0e2e047dec5db12c53eee7968b889f6b23045458997154e2c947dc8fb5010e0fcc1fa88b716f61a146238d111a1a2e245c58d51170d3ee61a383fd1f6f034c1b64fb5951a395c54489ad1516265c6fc8ae7154a2c8c1a3865f0e3e2dec21d83f51dfa0db41ed83d90102032c0fd815d129e25444b6898111fe08946d382988e3f385c5738aa7154a2c945918d0d19ca2e1c5c582191f56245c48d8f9312c61c2c38f88f9019617fa77eca9112162a244d68a8b132e0d1c21d83f507b60f641b68469015e05741718efc9673229c08e8b391f5a30aa01ec013001e00f27d9c7a30ac61eaa7d8c94d12fa0a641ef80af02b93ebe3ef87429f5b19fc5f84fab8f9216ec41a4f69843e1cb259cc11d16723da43558fa9911230027d3c0fd16e93d5e548890b151226b45458997068e10ec1fa8f56967319fc59c8b7e924b0bbc4924b3996721aac7adc88917c92ce655d8b39068e197c7d38beb1a1a2f0421d83f507523d6c4624fa795762ce410f8ce9178233945f787711aa22fb4796c6830d0a3cb27d2cc47116d3e8e1268df69f43200c6214f9f930e2a427cec777100a304a7cdc21f1e0d3e661b78f9790f617cc3974ccf900a310a3cec4e114ed0c460688ccf1b210b262528a89138e2a446c287170a7a14fc3ce88f511e6245c61d83fb04360c441644f95894a33a4384870d11ea001c4ae89eb03b21b8c2af85830a893e4e2ef85e111e53e463b98c969f1f16f431b86dc9b2318cc6c84f858bd623e2284c7cd00c2297a283c5090a0e1b7270cca371a2e1cbc70c836e823b047460a8f85023a32d27c6c7151f1717a44e44f898496091c61e4f878b5e219a7c2c11d174a229c7af8b8c9f0716dc36e4f818e821cf416d823a9eff35f42e94f7d971a3d746134f7b863e11a208ec88902390bd617a8e149e4b17ac2f48157187935be61085bd17b90bd63f888b705b20b3c3a187b50f72133c2d28d6e840f0084011836e823b229c77b811d0e32081c17a8bf3182e2e9c58d8ad918020d1c6c38f218c4a176c5458a8f1c2e35a4792896285eb0bd45ff88a71dee0bd46168f209ef338f436e4f21974a302c60a83470e32178c79088c10ffe3d647bc8c229e43178c5458a8f1c2e35a44b18e3d0c2e186401b83731e422fc27bcc7db0f6622dc2b88f709eeb36141ec42f59dee229c17a8be517ea2e645fb85dd068e3dd47b98f5917f53dd63bb877d17fa2f5449cc8051a46)))) (q (q (q (ReplayFast.packedGroup 6 0x2e9c4538b9d16ee2e942238fe1173e329c3b38265144b0e8c5c9426596522aac6718ce51e5a1ef45d18ba11006230c5458a8d1bf2395c5128265106d329e7ce86250bb61d9c4538fdf118a2a2c6fc8df1151a395c7da8b931522242c5478e3d1512293c70b8b2715d62aa41e58e130ffe329c10b821d1c922e8c18f880d08d211bc1fc81cf1de21b72724cb291556392445b8c670dba0b547c34e499bf22c9c5758b2915522aac3de87d51a222e840bc87091b4e1ca44b18917096e3922653cca71fc9384e6b485db0c2e2e4c70b8df9164e2bac55483cb1c262e8c6538217043a3f9c45b83f308d611a436e8de7039e07541898585097e31627f3cdf9164e2bac5948aa915561ef43ea8d11174205e43848da70f42245c3948963093639261aa88f29c270c7c7248e70994f2ca455586850dba384c68885af172a22dc3c18ca69f6b2ca45558ce319ca3cb451287bd17462e844018fb5106d3f964028ba29fc72e844018ba29fc3229c5948aab079634345c983a316522aac6868d0307e62e4c5ce8fdf118a2a3c5488e3d121611a418f8ba30fca1ddc65385af11121b743128b989a07340c45b4fdf8d563e764448b989eab278c61d470b8e1a1c2c47a4a2596522aac6868b9f19c63cb43de8e45174126ae3558fc080f7047403d8c17135619fc5f449ab914e2e145a18b070cbe0f2c7ef8bc708760fd41d48c1513562ba40438c0f042628944618a9112163d5470d4a259f3a1cfc3ed87e51f8d26ae1d483f50876229c1a389931336345c4d58cc119aa26fc1ed83d91186231423581a905de16540bd89231202256c51281db0d7a03443148dc69fbf229c5a28ac7068e3434607821f182a33946718f2d18261ef460887710e121cac51a89590bb622245fb4fc7961a304a03dc07b1f8d3f766c88fdb8bbe178447a4fd9933633544cc8c6d0c66384a7b2c805049a3d944614fd79a4e3ea27e3cb8f18562ce6453888918021aac7af407b96720474453807a9f87244c1238f1b808e09aa38fc3f50e3d3c1e6658dc68be7256451a872a84c705741ed407b80f62e341cf807b04c617cc5c64efd8136027c13745f3888e3bf478383470be63c6c4618f9b96aa2b5c6728f1d900a309a78dca8b1512265c1b785f11e0117ce7838f1b118a230c69386af0d623bf42f9899918da3c743de8d429e3b2d5456b8ce29c2712f43b985f710f6325a2f9cb53162e0d1c1b780cb01a217cc4d08e1285e70ba417982688be73bf45a98b1716aa2b5c56a8a370be63e6a78dcefd16a62c5c5aa8ad715aa0d1c5458a891bf2265c7cd836f0be721ec2f987310f7a338a783c21f1df9026654e80991a1a2d1a77ecad716aa343460e4ce79246245c25f85f884c701ec1318bce896b177c25a85f684c7197c03d8b8d19ce1ac435786ab0876098c461834707ea1c7c492c347162e2d4c4928993189626ac1c98e13016a0f6a492c3471f720db40658b1716a6384c49289a09c270e4c7628f1b020d24964d683db124a0f626e1c4b10e85339e32f8263118a2d2621d8bce8b13162436e4263979e2a2c4cb83fb1f720d1c1038a9112162a244d6843b07ea3efc23483db07b2021c1b6831303f6032c0ae8b1700fb253c4a888f91302354414c407b80fa0e7c03e807b04c6384c5a486ab19ce370c7e5868519ca311c7e988031b0f22245fd4b499dfa2d24031807d1dfa361c3de8685068e2a2c5448a8f1bf2265c71e820706de1d9c395872d10f61c242fa8f311e0e2a646238b0e9dfb22dc1f980871e3a264a709c07d00f6098c0318e130d421aac45f8fc31f8e1ef41a386851dfa0fd453f4fc387961ffc1a388b707e6382c34280870852264c68b82d5059e26ac4df83db029a3f0c3ff8fd7179a200c3da8bca9faf11a418f8fd29f87218c43387830ba616643394e1380c601f41318e1300fa3f0c5458fba9fa312f43964efd956634446238efc9f8737e44cb808707ea3f0a709c3cb116e0fcc043899319823a1a131c213043e098c5a488b70842018c633802d159632ec4028ad284c7098c10f8fbb00c61ac47098fc79faa340c7ea86851a223f42709c21f04260f2c45b868508523f1c5e48e130e7d3f1e45b82d507e622fc355821f0ffe3f5c68b89bf08d23f2418f8fc71fa53f5e45b82d507e6086c10a821f0ffe0d1c32f8fb906da032c7e48fc71fa60c7c401880d08d226fc4d683db07b2328e0ae8ca305313f4e4448bfc9f8f1ddc4314fbb87963a1a709cbc90eee2d364028bcc84c7087c0118347169a098c2258fc6969b2d2467386ab1f752d267ea8fd31692384c3ed8b5110062d327eacacb0fb61f94567880315a53f4e3428d0d19ca3f466238fcf9836200c60c4fbb951635a467386250bb6185c01b8f2084c73d7c35786ab04c53bf65e58803179901ee03e807b0d621aac77e8fbb18853f363848bfa9f8b12f42fc4fbb951637e44cb808707e60fd445b80631f863f345458997010e0fcc45b87bd07ea018c6fc8fc30d0a0d1c1b783fb1f72081c5468e5715121d9c39587091f8a2a6454e8fba9f8b1ef46728c4718422c3c5a58fc49dfb310c03e821f00f61aac35786b104c63f2c0318d0d1f91339e45b842100c63f2c63342639516265c7dc8a89135a37e410d821500460d1c32f8263089210ec5988b2f15e6249c61d8fc3116e0fcc1b680cb1f62354447c42639516) (ReplayFast.packedGroup 6 0x3bc66b48e171f8204646e34a2595162a3c70b8d691c7a371c7ff8fc080f701f45ce807b174e40bc46e88d917463f7c5124e5f9cbe230a512cb7717262e745128ef0a06b0d541ed4ef18876229c4628a8d1cae2ddc18f8ef10eea16f4402883a9de310ec45388c51522242c5bb831f08de073c23483f707f240cc5468e57151625d45938aeb155220143b5883b0b763bc448c8911008e092c1365033875e40c60eb846ea05f01f45d2502d849a3bd2815c7cb106d40a638982470eb14006255856f09b53f5e21d90009f2b244c48d40c98192144a763cec71f293eee2dd856910693e563a1873f108e1de461c84d89eaf1c5447c4e1b89c62a92492c1d50dc101f603d892500fa386c60b496192c2076a70dcb8516862c1c45383470796237446c8bc7182610ec1fa83a91c3627044df89bd132e26b466083fb010e0f6c1ec88c51dd71804461821503520bbc61d88031dd53cde39f87430efa13626b1c81909d2358c6a54f3389aa1822552c5e50c2d263e6b4861e86c3028477840c99ae2275a03ec92500f601f45c780c916fe263c1b0471f87561c7a1b0c8dd16f60fd421d8ae7154a2c8c4538347118a2a2c54489ad138e0f641448361170617744b186651b0a14dc5c487b90fb61c1c5c3436196f62b9c5528b230cbe0e741b04b39828e05240c881f286c30d1c1fa88a70876231454489ad07b22a444858a8b132e021c7df82b906c10326492807d131e17b403e807b124a2e3c46e8b7b087623645c58ae7154a229c4628a8b15122a444cb890b203603245c18347114e0fd421d89ad07b605640a983d9073a37dc043836d05d607fc15c8f328193229c2f6865f073a3d5a03ec92500f6032403e8b38966303cc7e042c98bb6185a03ec8a7068e237446c807d16620b2421d83f507520c7c23489c1137e26f44cb89ad19820db404383fb07b62314461860102fa08540d486a5101a200c5818b3f1f6230ea164c8a7068e2f045e28ab1165e2bcc35285dd1f762a2c5448a8f1c2e258c4e38e3d1b22402c33286671bfa14dc0ac8157177e0b247ca8bcb17921f6c3be8f370f713eee3528f5f914e3eea598c8a7068e2fbc6048b1315a22d3c5e68b310d4a177421d83f5151233a44d689c718360f646c286650512308429b87db0f7101f632f8fd715162a2454889ad121601f48148f5f2039409e4e884f29c9337f45df407d932e229c1a38bef16262b445e6843b07ea0ea47df846906da021c1ed83d907f60c4c057821500fa39227ebc65f114e0d1c7eb90270d621aac788843b07ea0ea418f88c308d2203440189c1137e265c4d683fb06da021c1ed83d9015e05f410a8ca2a04f229c7194fd7914e2f3421d8d271fa53d7e3558f1081933f5c0648c0d0d4a407266ec3ad019a0fec48c40c98bda249403d88dd11b2032466e8a8b15122a444cb890b204e3d7c814c43b1ebb0fd47ae4f5f91ba229c5e286a51ebd409e4d688a7068e30245898ad1179a10ec1fa83a908d611a41b6808707b60f641fd81d5062602bc10a8f3381ae24c44bd88f31f1a0a6266ec925114e337421d88c51bf7222477b4cdd80f6249446e88a707962f143528e869663229c6048cdd1799166e21d88c4819301ec49288d911ba045c0648a911216406c5988bcd009a2014548890b20362f143528bcd0b362efc31b8dfa8b372a44485901b15120eb41a3864d0b361d843be90268b372a44485901b179a2a3472b8a8b1bf22a241d683470b363ccc3de8d37204f2f2410f87071c313cce41a85af0a6a12c426a90268b372f343b88bc909aa14d439e85310af2166c2eb40c9875a236446e8447114e0d1c46288c30c021a943588b03167e2f1460483f520363ccc40689c1123a265c4a880cd06da03240ae4fd7924a0d1c223867f1fae2a2c6f884a29faf229c7eb50279ed22f22812c7d30e7924965c6839f1249408e3a1902195b61ee279bcadb0e7d24964928a8b171a37c41a38f36a03f16ec36e4f0f8dc21b740d081d90b763c3a80ec8a71ebd37ee5478e3d1bf5406e21d901987ea28e280bc67f185524964928c14a02b16e43e08834a017054c3334925914e01ec492900aa02707644b0c91d12c140360c580c101d5249649286a518563e6e33f8c0a9e670d1c1fa8a3907b626b44df4f1d906a20ec1618320996b00dc0188f3315ed249660a807b124a32d48064eeb92fa0a62492c8a700f60f2c7758b8d124a2fc41d68c2b088e310c38f8f1c924b2fc435586af0d62197c4538c2b088e0e7c621892507ea3e6c5e750118fb61d0a066c34707fa033238fc3470e3d403e63b875ca01b229c805c8c1118a10ec6158f1d979e238478e50098896112461d50078b62139c28b500583721b3a501c34d1405400e2b685d2a003075c2354b299652003c0098011143d3ffe08c86e09ffb1c5c4794ffb832a052a56ec54513d6018456e80069ff3163c2528c3c9fef069405a815c9feb1c1c3b3872e9fe7004450b4ff1802229826e9c3731ba6081a79acf3501ad3fbe19c84929a93008400f8d4902493fb626a8744928f266c4a381249fd7021c1fd8fe9842a313a7f3c5e7016a18627f0c95102b93ed606583709f3b252c48b4f8781a60dc2724c3471f720db4065815c9c27178406585fa994f31dc4ab45898e0e37aa132c6b91aea352a08ec6af0b1101ee08e807b174e099433f8b9684cb)) (q (ReplayFast.packedGroup 6 0x229c72a471b998e272438d85f68e4f0dbc39385f8a14b174429a50a3838a06fc1f650a19f2625a41114fd9843e3f641b74ccd897a221c64b836f10f6333284fc4eb1c51374644385db0c5203446e88dbea13b18a4727509b914a37da84cc5db1b1a38dc6fe50978faa1eca84ac62503ae364c849cd4d0dc1424653c8acaa11f1d6c07d8f88a11b12fc25b8c4e9e9318942ed8dbf18ba3642567c76115963f543ed8f49159d422e3878caaa1130034005800901fa0e4c4d389671b7e3f042f18a730cfe27ea843c1b903e53a8e1be837b116e038c16d8ea2a10b23547344e4584423912841c7df0fba01ca840c24d0e220e5408188f8a0ff0eec83ec0e706f941ee037806d0ff541e630d9077945e1d6a6a7cd4f0a2d049e12680fd09d61db40218e5b142228544bb8949135209b40938465072d41d63c18534a0e713bc2788c3ca0e310942138072993322dc212842719310e1e45b873f03360e1a837c9ff1412312c4a4839308c6048a836c9a9110140de2ed8629206d41ae2e88532a0d312a4281506794861d62830c18f07dd417e1f583f1059e10ca82cc3eb059e0fc282ac2eb03fe0a5a81dc3eb07de0c0c764501d846e1cfa7f4ce711f6328dc5324e53910a1c248308e529b0723446c18e2f1ce13dee2b084c09ecb220c25e85dd1eaf41843944b4598b62eca535cb450022003c5354eeb8e1a0d244b14c4d843231326e9c70d069227226c5c3b31259043e0dd810e9ac316440d78c3a9aa71794271861a99eb18240cd8cf499233bbc6484d3f8f023376025853098af1c3c62b4cbf8022004c01d4b5183da052a5a0c6b317f12c9619c8866944307ec15c8298928f0ae4112492183fa089235ec1531241081e010801f06e6081c4a38aa0879b252450a409980f6288404c8b8f0d7a0f323a7ccd512c91af63a786b30cf22e0a30ac3ab1b150f361e68b7b073a1d3c1e68b7b07ea10ec4538347118a2a244d683db07b22a2c4cb8ae706da021c05782b90d122dfc2ed88f112c50f3645383470e9e236c5538b2501522e247ac85db0bc62dfc33f8b82814b176c5bf40999442229c1a3807b203a02640528b1b16ae30a45e8843b07ea0ea477540a5814a19e41cf83cd114e3c4421d8f7b132a26f21e6c8a7068e1aec35c86b3178a2c0c59f843b07ea0ea47bd89c1137e26f44cb89ad1982021c1b683fb07b64164461821502fa30ec4018fb0814b19e460486b31fa5026604c80a5185103de28d84a909b502964538447073e3d9204cc8e90d420d1c3698b51014a195c32586430ca6026465f80f71a7e35845b38be5157e087c1d680d101520dbc5fd899918da394a07bc099014a194c32586570c4623a435d86b90d662d041cf903b01ee26644cd8c6d19aa394c5b68d9317d503de4538347040e0f345458df912ea394c82f8efd16da2fac07b8bda879b0d1c1038803114e41644618615043e394c0438a35079a2934642461596162d1c5b68beb17b630ec66e80f714ce405204cc0a50c86192c32b88e9068e1b4c8318615075a111c6e980991aa62f9459d8aff167a2fec35a86b71006310c54589971be21af41248ef481331acc5a08fe901322a2a30acb2116ce2a8c3598d0d16d102961cf88e91eae185482a8a8b1bf202947e490658ee2394a82ac8e91eae18546218803014b23a40528d871f9602a230ac0a5114e0d1c35d86b90d66111c6e99055151637c41c98ef5006618540818249048a258c81d87090e2a2d1c61e50558d66310c401903ba07619e4603503b958602a27abc39f20762a2c6f88447205902666f88719114e1aec35c86b30132415422383931dea00cc30a8103049209144938f5712c540ee83188e9014a3fa43598fa11b0d3fa67d0905496a323a45698b51015230844538347088e3fa460d870911122ff4407903b1e2e230a7f4c68f15a62d4453d40f78086176c06883ad068e385c4a2899712c617f4092836f019a0fec25c849d01ee3fa2729c21f1ca5333666685fca0c723a40318ddc9b7b23a432980a50efa36f43478a7a944328845c640a98d1e02a27becd411b9d28867be9039114e0d1c5104eeb9dd63dea830cc6d12ad1d1e4cd8cd50bf51af631a8c3b0eea0fec7dc8cdd0d7a1d1c80a505f806200d4585905d843e09aa82dc0a1013e20ea82cc8a70892415e40688c299d71fbc6754efd9dfa087c5a34b418cf22d0282acddd180e2b3c68650458972144a6eed0450fb600ac0168742814b377405250518d122aea7becf7d114e0d1c03d8c2715ae2d54615868f20a23074051821f0cf2302c3448bf10bba02a461187090f7e17ca829ca65106941463478b5515ae29ea054cfa508423842052c0a501521c12561c67915852cf655f8b3d1a1a2fd2827c0370066186a04cc099167d4136491890f008d412e38789c8a09316fc823c06113f93e1e1a383fd1f0d3da625f87c91ed14116659842314f5410e2ee8666a0831c2481fc7bf0e5140f60f28490a077176c2f18bef205f19fc6044f7d914e0d1c03d902f2072288681d8f7d184d1af648e8c3b14421af42ee8919097217da81dd039184e2f3c453843b1ef63d9c462503987522f3a7becb49162e2d4c5e78f7d07ea3bae4e089bf137a265c4d68cc107f6021c1ed8eeb07b13dee1fa8f7aa06f03442fe4f7d979e0fd47be502f91c630aa7ffc62b09d63f7e3ab887b0c2d) (ReplayFast.packedGroup 6 0x1b82034c4e321de3f6455f806b158e1aac0fe8ab30882234c5a88aa300d200a4013800d001600244d38df112ce27045458a6f1b9a22944fd867f157618947e080f321ca050a271cfd9157e01ac56386ab03fa2acc22088d316a22a8c1a2839d153a2a640148027003a188c8638ad70ca2196455d8ab7110e176c27189a1134e37c46638d1712ce38f44e08a8b215e3f048448f8321d2232407981051232050461d81c90c1d138e1a2806b158e2d4455181fd1566431c877844111a60e740348029004e0e4c0798141039207cc0d984e31522242c7ea44e383fa01ac03490c700522d445518027068a3f6455f8ab3073a11041c980f3028207cc0d981c902060e4485b8ac715ae194455d85db110e196455b862321de1aac4698a9d15320034005801d0012240c4648a131d8a0fac7ea83f31382265c6b4836b2112185c0fc84e2a1cb072487281f2a1df43c40db8b511546009c01481c121dd43c60fe806b1fb22d4455180690052009c00481f3022a43be0a18141218f225c86350ed8b7a20ea873c06b16a22a8c1a281fd15660e740348029004e0e4c07990e7028543ae1ff821b06d543a61ff836b057e11a214dc92b07fe0a6a05ec0cb0179439e0e481f3036e43960d98fd583fa2acc1ce800d001600242358d9707e63f52871c63f0c113e567ca8044a1af16443ab4fd991122b5a78fc881049a3c7a035c009001a002c0358a75111229827eac3eb14253f2e185845a80d70034005800914de07f45598441001a002c0048b511546431c30586571f960f0c50b8fd91576176c4438345073a01ac015867913f62294359824d072226846f889c915161c1c4658acb1faa3cda863c00d0016002453050b7868a0e7421f810507253ede44384011f6d422635c84e70c2d365e1ce84371b2d41be40180849fb3003400580090bda41445374fcb8052009c004814702963f160da811496a30034005800916a229826c9c4b711f1358647a8d60999722a4387896496a30034005800914de0034005800921ae07f45598b51158e0d14006800b001218b46658a730cfe27ec2f186a31c9d332e07e862d03fa2acc0eb839d110e03440918943198e364a5a8c34503fa2acc1ce8889157e2d4482888871586222455f8b5120a218a4068888701fa0d140fe8ab3073a41bc85b4b51801a002c0048a6e958703443148ccb1b25287e31a8fc483fb00340058009005607f456b8ca1143e29bc56190510cf22d444fd8a1b21ae37062ee88870c52364c3598dc0958707f4004800b001a29bc56b802b1942287c01680291586422450d8609158e003400580091576431c86b4ac3958e2b0c7e54acf81a2221c7ec4ac38c46103c46e800b001200340158ca1143e2b0c55186510cb22aec5678ab695871aac1a2800d001600241d080fd218e29cc33f89fb114a178c30c8a0d142a26a41c989c71585431e44390c69b4b04946d28394a1c3093483350df849a43762758ebaa18f1aac7a44b518cae2d42862c8e70f062282666c21f0ee6333285fc815124542962278393035a2312831c0af02b53fe622780f9072533c635288a5118a2b0e3338435154f05341f549b791fe26da0fec00d001600240fe8a608c7b00b40138761214a33c2271c4e3187907f6004800b001a29bc55790bf143e2b0c5638aa720c60e848638a7503fa29cc31e8d5483fb0e8435288a7088e0d3454e8a99003a221c2ee8d91062227fc6608c4b1366256446583930cca07f476280f901ea3fe2831c009001600345378ac3158e2a9c35290bf143e2abc453834d15463f2c84485e30c4619643288ab71576221c86f4aa78012002c0068a6f15862b1c85f8a1f11ba2abc453834d13f619fc55d8887218a418c1d0839f15463f2c55390890d56176c75090e0a0c70024005800d14de2b0c56389fb0cfe2aec86290bf143e221c55788a7069a437483180d115463f2c32c86ab0bb6438655b90df805a00ac4498741159613ac848c7070e652b3e355802d005622dc567874121212b3e2ed86ab14f22b3a86ec00b001200345378ac3158e422450d90d7218f2abc223834d0d56431a844c029004e00241e088890296051c0f08114a0c72b1c8318aa31f9619648448ab6a1b3268466385faa113422456350d1849a285a844c5db0d5643140058009001a42fc50f88871b8e27fc6b88d8ca0c7002c004800d217e287c4438447069a42246c8906313fd4226006800b0012176c86b506398964362561c00b0012003485f8a1f155e229c223834d21a22b0c831908921b719e44fd50638016002400690bf143e414444390d116a2286c83189c9134243661c980fd21af222453a506380160024006870f1462418c3838acaa1132abc223834d001a002c00486230c86195c55f8a1b0d6642225a8c3c116a12b0e82885dd158543561c990d399c20db25a8c029004e2d42868c029004e0e6c1d08aa315ae433e32b8b50a19b0dfc2398380a197126c2a150c993520e52863c62d211143163128fcaa187041430c4e538ee2394a860c40f07d142fe014802b083e0e0285ec40907d142ee400870f19bd42e617f833e9f7f10e47df50b7801a002c004867913f617742fd4d3b901634ea85ac6a31cd142ce237818308d142c62b28dd4a15f42bc23581811b8d42be0c28dc6a15b08647ed50ab8d464212854c2a90f69429e22083909cab))) (q (q (ReplayFast.packedGroup 6 0x7e43954d0f872a343c1354ed9868a3b628b6cdef119145ae83a90690a6545a616182c708e1459e2b386e6a2cb0b0419151639222011a8b0c7070eb126ae31289aaa2bf221403d515d8f96245a8adc3a308821c1c3b3824d0eb2292c63b89a9151a429c43c88c29dd32a2c6b48fc096ab200c7748e709537234c3528a9a80c7018c5aa51599ad22a2c6e6515784ba09f28aac6ab0c5a31ac6f28eeca2a7178c3598d8c9cfb13ac73e51518356186264cc3171931453e07d86bb0c31453654588c08b0f161c2ca8834a297084c64a5149888231aa8a3ccc11896231443c8c6aa28b07343705143858611a28a0d02911e544fe0b783eea27b091c47c5047a08e170289dc9f70b8144e62ed83cea26f075c7204d8f91061dbc6c751358b7a12f441a8fb10e5144ce4a280c7025144c651b8a0ca25f0d34653512d93922684635512b8bc63c5c3075129889a2034464512790ee230218ac44d101a0c5412482f6a24b052c0a480bf0229448e29990690a6944863ee84cd0f6616a4257511f8676218a88ec423188d446e20a83e8a2331efc3d0511793ba2eda88ac1991ace444e00b80eca2230aac3dc510b86fe0dec0cb910aa21f0dec209c411082601ca886c37f06f61cfc3a081970afa442e16e8072a2130b9c82b510787d60fc40cd82cf00e5423e64e8d711fbe185c30e881910f617942f3908e9fbf32746b88fdea20b0ee41dd804c9bb718a46ed5103a08644064c28a8ea1ff18bc1e74d8f8f7e363a87ec57f033601ca7c2c5e91f0943ee3478e111a2243e620b88b6a1ef21bc43687c10a7a1e8287ac8e721ea123c0ee8072a1eb239c19c848ca18f066c86382cf18c143ce470833b10d543c6015834f11f143be07080e902e52c86312888701a624946a68dc693cf15144f3895094372c840088013001e286a848c345110a4242873c345073a0e42872c5bb159543465ca8ba317321da42758cab10022e82863c0631c2940b68168baea15f14946b34c99863a3162552c499154900260048c98992300246485071801241c265fc009197d33ae0048ceaa10700248414fa580123e92797c0091e5d0e1e004838699eb002467a4d038012340a796c0091e59338e0048ce2807b002401e42f580120bd2772c0091dc90236004808c96b300245ac4edd80123b72045c009011500ee004803a811f0024047403f801200fa62fc00918bd2a0e0048a829c2b002470a47f580121fd2708c0091c210636004818c9d9b00247664de38012378a6bfc0091afd35b60048d6c9a2300246884d8180123602686c0091a1929ee0048a7a99af002466b4ce580123392633c00918cd15ce0048572991300246444c638012318a039c00900e531860048c60988f00246234fdd81a2075c55b81291fba24440245051914a1acc4604fd98c9e050a7eac56f0aa93dd616a83409d4726b44e38f749ac30acc16f49f393e62374530460583321a5c30386050a59334e16682ac93e73584669841f001227cc1bd837d05a6066470a8ea301d9334e004841f1ac227cc7ea8fa519a622dc675857f0fee0b6c1bd4fd5883e06546b084949d8b06540f84cd399a635861da8a609aab063c0b94cd391c2107c669833b067222dc3f2823d06f5334e00488e1083e317c24a4ccd833232ee1be8381077208f2626c5db1c9d2d460cc837c95af11e467d40a9801202a2569c6bb088a2322565c6ab0db92b1e25f84b718990bc61788d60957f186c2c886189577092c17987588153238c054421d843a085c6274ab784320d241b74aa381a22a8a559c65321892abe3c288a095571acc6e74aa3910a1dcc25e8cd315312a7e2f186a30c2d10e60ab843903612a7618c821d04d120c62f188309533087c666887d192d270e121828290631acc30c412383ae048a365c7ff0f6918f60e78c588c1f229435988c489c7178c351861883fb176c4e4401d8bb6186a006c5ab0f65002e10081f906d50026006800b00120074530402b86a217844e440298dce161c2e04027906211c200ec01d005200ac0138aab112e0dfa090c9a100d3331c6ea401d804e2aac006800b001200741a68a1300d229ba044ca8b01fa37c41cb4069805200ac016c415070100760138aab03fa2acc014800d00160024015801d086e284c1c0841514dd0076006800b001229bc034801d03fa2acc01688d3158d00b6034801d001a002400581fd156600b4468801a805b2b5c8288027155600a4015806907021054557800d0012002c1bf83b9142e00b4565824d0e0e220c1c889a1114e27242ee90da80d718a46df4069804e2aac1cd86ca803b009c55581fd156600a4006800b001200ac03589a1134a37c451b8cc718ee270456b837f07020ee41dd83f3142e286c235846906260c7c18c81cb03ae07445698ac700d218f4044802d15961c1c00e8d5514e5007654e8a99003a1d6c3ac85931876246425f8ff5042e3f6c2fb81210bfd00b6016802b0eee1d02044c00d0012002c555802900560e0454f802d1aaa2aec4418a6f1596022465d406b87222b5c034c027155600a4006800b001200ac1bf83b921a1009e0fe8ab300d62b1c469844109c601a40138a911216439a013c4e316a22a8c0138029068a3f6455f81fd15660e742208069072603cc0a181c900d62b1c35588d3001a002c0048dcd114a439c53789fb138619fc71e8abb0c4a) (ReplayFast.packedGroup 6 0x632766c0631d9935fe0318d7e9adb018c6b64d1180c634426c0c0631b0134360318d0c94f7018c53d4cd780c6335a672c06319c9319e0318c668ae7018c2b94c8980c63222026c0630099013e031804e80e7018c0394c6180c63182623c063188d35561f783e9037a3552926c5df0bc231d2925c7d50f6d492603186810cfa01ca923c5e30d463632922c19320f932460738c90a487246c0a78926a4830b64120523f80c641c445b923d85b60e027f8c06300263fc291dc8f512320d24875523980c638543fc523780c608dc80e87410afa442a91ac4411799368e4398da29c6b21bc43688050ed238d22eac7050aee1752209c06308253246031907d06fe324416c9233833610ba918c2dd05b60e0a917c0e307660df2823c6dd124a411a7f9c063188e1ed2767c063082e319a55dc06300263fca4dac18f2399164e0e28ece88c30e7c12687670e0e221410f872f146a28fc64e8c4b12f226748b0875b07220e5455d826906d60dbc2c981ab058211840c28923136948b603186870d1601ca878c87921e148ae3158d8ca4532324913cdef22c145b6402916d1ced48964688e6aa44721e443b92218d56393a90ec8a51819486e0319213243a1f6c45a8c470fc6063c0cc921b07de0aac65d921f914a302a156c7b90f660c14156521d916e105490dd2131df1486618e902aa42f018c008800f0026284a499c9331275485618182aca427018c341868520e23e92908c06311ba3cb2906c0630fca39e41c3520b877e22245cc920b172a1e2490688a0a41f018c26a873d0e822c042bf82db00e5482e5578ba309d620143b4920b0eae018c1df8aaf1746290c51b920d11421dfc5cf8ba7224e2e740548ba11b1e1a245cb512798ee2a345248967100a18ac46786ab224e3632906c8dd174d482e1df8aaf174621d443d8707173e1dfc45088cd11d22e7431592098d563942903c24d0eda1d6a557c3bf11ce2aba902c4eb0c5e469430eca2f0c3916862d084ad0aa947360dd91cca407059c1f75201901e2e828ffc7872351418e0259124835319ac33281a920c547f619c8494a3f7070406251f98f7a16bc430516ba2d647de031827b009947d61e18ed6a007166480151f3888e0d341cc51f18212022a8f7c86305960cf28f6c0630de607ac7668866a3d71ef453e51e985121e8a8f3c44723cb272454488caa3c7203c8ad51e180c61e0c2e88653218a0f041df804d20ea14cc8efc4a91a8d477625e84eb0eca24328edc5db0c4e29f28ecc7830ca614aa8ebc34d172147562b88556a3a7189435186dc9b570e746d551d1976a087c5bc51cf80da1a7a8e6c0c302e1472e3b2876317bd32fe031800f197d254e3838952a3931c1c73349538eae1d9c4a951c7821603bc0a551c58426470e121830f04fd31462ef821918a147068de8673031e46fe2bb869ea37b16642b685d6a37710b4339818f0af61a7a8dcc1c91d2d46de4548ca71c51424e31981d721263642091c0d10756048a0fac1f303ea06440258146a36b065c219429b873a0d1431285db0ec61c1c848888112ae27248d984f109de267463b8a0d086e10f421f8fc1124e020c0818c7b11f2260c8b0821910020a6c1b551b38bb61894399888109e213bc4d48dc8819318942ed876309d612f42de80c91b1943661a285db01a218a41d090d918d5434e8698c6aa363018c0088013001e29ba8d7c503235b14c4299857509b946ae0258286a353012c142518b861200f6031803c9e17413c7854f2b910a3caa89ac883226942ee3b590ba8133097c04c4ce9910a33a2567c3ad159d049e317812680fb0d5c03e5149874a45226e8c3451ba14196467918a9c8b1f1c7224823910a4192410c063031601ca34cc821012a208a34ac69500de1a62785cfe71e153cae2f18f2a9e1f3cc47874e19910a3862878c87d21e11c9e4428726a26b1dbc89a471b91061c6a674c8a719d1282e3168a0a95331dcc54c421d80460872563c023158d049e1d18126a12b221c84a5073806e41ca778c6291de144861ab80988623221c1884ec78fa63b1a7acc8a31eb13e2601a8f888a8f151c8904ebf91063afa561c88715853d264438f489ba30e846e84fd791a63f5a38fc8870e3d404e04e9012a2331c2488c4e05910e38122cdc8a70b3534ee4678d3aa1d70ea48754eeb910a3baa7b4c7711ed139164428e449ba722146e94f9791063e5a80dc8d3203536464438d90a01722b480551a78c623e0a803c62b200d3e364548f8c8b4716ac2d14dbb8e1e36ea8d2c769213d363e3848d8ea347203c0424ab7910a2ada709c8871c253ee64438fb895d322145744e4d914e39327bdc49b1ef5334e1068cd2821f030c0874a7180c60044007801314e1347e0318d1e807b004401e51a197e626ac600519f803208ea8cec9491411466e43a88c0a333111c77a5197802a08c46f14e25873a38928cac441049a439a8c9c6ab09d6144c7ef89d69b3f073c6cf51918eee239c435518f9a422b2a8c6cadb07d1462e3558dcea31303cc4d5518781a20e841b6518581ce460e1db837ea30308dc8bfc3b106f545f622090e6a2f74324525517991ce3d824dbc20d047910164db84049a37346c296517781ce0e0275fccc7146e3afa6dbc4371b6d45d61db864f01ce3b5a8b9c0150416378a75fcebf0bed45c61a28394a2df271c332470d8e1a)) (q (ReplayFast.packedGroup 6 0x4ba4462532f947a33545f88dd517fd33162bd84df09624ea43509347262e10d43b08c2b0f063d3c6148cc5265d4ea62168d47274f005c9d2d3a10ce54e8e51b932ea743063c0de8170a73f104c1c0539d8f0620929cdc30b0f654e669ad93979bde468a99fd343267d4e564628a8b1bda4e4e61289dd171d4e465f98887174d4e369c6938fa68a2e629c6c34522422edc97c8b7921762ee29a2cba317222e845cb934516ed445e88b8b78a71717642d6531b97764c6c5c65389977a44845d3456f8ade12ac26c5387900a2ee2816d02d17014e166098c1126b62e129c1d27b07014e065dd8ba5068e0f6a9bfc71f16e94df66118be117fe468c2758def1b7535266a48aa0a40b2fb45f28bd316ca48145f7537b868e0fd41ed53798d9e2d642d5859d098e132c039888d164a4b6a9bbc23325c94dd640788caa6e7281c255808ea3a347445c85371984a2e9c6008b75101e3b649b7cdf311954db636091b0a6d713ac4865369983e22145d35367901e30929b2c3b706f94d8e29085750ba54d862ed8caaa6bf003c00d535d8c622fda9adc24d18ad4d661ce8bcea6af228c611503fa69e10d43b08bf11e9e40fc4668ce2a5a3307c612870925a14d562759284a6a72384433503fa6a223145458df9183a308c81f8c26a6a3220c60e534f914e228c5db534d977a307c6128bf318522e3c6008ba7069a4d2e2ed8e52a6270304989534998522f4446a8c16a68f2ef44558c24a68b0d342ed90baa68730a44678c16a6832a2c6fc932fa65e307a99fc07b17794cf6290857509bd4cee61488d117a14ce611682dea66f2f8c6128c01185248145ba50df97162f7c5b890df17f9481607e9204a66b2214397532da65a307a999c2a704214cc69798f4f265223145458df9265f1ca4996cc250f7e30a2995c34521394ca65c38c1923464c9e6f789dca64b2fb45e08beb17de2dfc401915aa64701ec5dd5321914e2ef298fc8c51186201496f531d86160c0c3da531b81322e9298cc78918554c5e60f888317e54c565de915f983e457c5d35313831605c2988cb99173a2e8c5ca912726154c3e5f08bff0c563052986d26b18494c2e5cc8ba1234a2e52984c1470292064407753078e1e1d62982cbb9179a2e8c609871f16e14c0e5f785db17f94c063878beca5ff09345c252fd8efa4bee3bb92daa5f32ebc2ed8baca5ef30645fc8bdb25eb13ac6dd52f391463092978c3b320f94bae7a792eb25df203c61152ed901e3062975c8c325d32a2c6fc92e78e5e3072931c3b924c54b6e5f192db18514b961dc837aa5c7307c58d8b57171e2e9c230c34508c14b8660086ab182d4b269648bf8a5bf2ff43558c12a5bb13ac5fd52db9802309460b912723494b665fe8c2125aa422e407908aa5af49ac61052d589d62f7a969c8a324d54b466148c01184a307c5f98c170f7e220c3948d419a8241927a7c7071e9d4b3e5ff86ab18294b3619a82dea597350439452c98d56303a963c37b07020edc07652c5a58a4b1c5b2862d17d14b1e312862916d54b165fb8be50c662d9a961c51f0aea1362960cc7507214afe0078ff0a57b15fc3d94edd80e6152c76e52bb8f6a1f5c76692038826480a95cc1c103760fc295bc30708b5030e0dd80c30229277e27585db0a26277c4b2443180de01c421852b5843e0ea413552b38ef234da53dc68f14f5314664b8e130bf231442fb52b1884a1fb445b4c5591063152957c86710c20be4165877b06794ab66ea85f70bba2fd2955c4c50a5e15b425752a980e649ec93e52a78ae24442952c57b24f519562e88654a54708ac64352a19fd2039c2bd8e1520e24a7e11983829fd3039c8714f3b82a63cea580c8230f7e3fa2075c609160203aa94ec32f04f94a6e17e8866a53321a443082d706794a5e4b6891aa52b154c1565293a3d20fa253ac013001e004453a52919246243c024528f833203b21a0c28505060b4c1a0528d85a60cfa945c23922161d0a944c4f90c414a1e69186e2a50b176c39952818afe23749408491032a01cc941c2d107d14a062bf82d700e6063c1f5527f877e12342478335032a01ca85fc817217d4116858904490b722d442d527d81c60df242dc37d01c63442427c85b109e0b7a93dc41d083601ca93ccdf112c61c446e452778d4a178c3168e4e9d97105c7655275915622a45d852619afe4984939c8b724e31a44838526f883e0dec45b82db0afe1fda932c8d524c949b61158740a4d7203c7328daea4d3237479752678f7e2fea932c31f2065498e114837aa4c31fac838525f95d222143838ceea4bb0134296525b87de06f40b95259881a102c03952578832105c03952558a7a316270ec37b1c3a0e0287dc8df21f5494e27586b317ad450e1639142a4a30e8c1a78245214d493e54489ad1c9944760b98073037a105c15083e880c7018c88e50f580c643d2863c063218d43f603190fca20b018c882510780c6441a885c0632215443e031910ea1f7018c87d510d80c64432054c063015100260318008a0e3018c8384ceb80c633aa841c06321053e960318fa49e5f018c7974ddd80c637721c3c063070d33d60318cf49a07018c6814f2d80c63cb2671c06319c50bd603182f49dcb018c7724edd80c63b72008c0630021003e031800e8027018c0094a8380c62a0a70ac0631c291fd603187f49c23018c708418d80c6) (ReplayFast.packedGroup 6 0x4c846dc53f5980236345f151d7868a475a9f9cbfb18224d5c69353f19bde232a9f7cc1516e618cc5f853ed888e2ef27e2c14b15e23f140a353eb977a30944078c4287cb0f945da53e18af6136a9bccbbd08762f429abcbb708762f2a998c21f174d40fe33f8d4688f7003c0b844598cea351a1f2c437179104862588761086a15ec22c847b26ae005c25584a9273640fc99887390992133c3bb877f0d3201449bc806d07ca004c22d8e850816328434f93910d8219cc2d683e70dee1bfc16f8475111244945f98be318022e9c5ba862702423b629ebd395118637bc9eb5395900a4e529ebc8c3151a395c41d8bdf17fa389c6105395901e30821f2c05108a24fa41f28413082e19cc4d188931112225435086ed022a052499b5379886a319c03992f302ce19ec33993430d424e52998c45926ae4e6c23d93310cea19fc26393c908b211ec9ab93312492181c33a939b207e00643c293d708b6102c9bc823f27bb0ed41be5379a662492422c847b26ae4e6c81f84ab095219d49eb845b111219fc3408019002e4de49ee53d7911a4f5a998c45926ae4e6c255847b0af612c426f87830f121d849988e5d262e4f829f3c6c10b594f867a793a314864e4a72ec4171cb94cc621a8c6700e64c5c0b3867b0ce64d0c3509330a6af11ec22c857b18e64f849ab87391e6e4f0c92453e18af611ec63993570e721df479b86750cfe4f2644492daa6af15ec23d84590962137426d86070cfe1e249ab8413112a0df29abc3cb25c531ce3bb878309b511ee22c843518e612ac9cd93e10e7213242678c2b18ce19e420b8d03119a4f9c477847b05be0f9c33986a126ae4f229f3cc7308b24e6c81f93e10e7230ac633841727d2004c68188cd099212a425584350ec24f9c9ee53e986060bf416f53dd8ce60f9c1f282df10ba4f729f3c6c526f94f8622c8c732736405c9f0539b89561ee498e8c3907ce19cc0e2939aa7c34cf49f08c73095212ac22c84b10ec240fc61586790d324f9c9f4845100261b142d653e998ce105c33c88ef116d4f9e616904197e24d449978c1d1846410461353e58e5228dc532883718514f8680b8c73095611646158c6727c24f8e15287b8a7c330ac2bd84df0f0e4cf481f8ce508b64a6c46693df983a308c5c691e3179d4f7642782df2536212c9edc5ad00254f6622d903f838a40fa7e6cfcd17f14f5e04a93632535043e0878620a7ab30045d38ed916e931ce80b90af08b21d846a38d670a361e043bc84fd18e54f0e98e82a50f6a1ee49d7c551104931ce6398d46a19b023c4124c73a19a4c749d293af0aa231cc3dc53afa63a222c3109399838232fa866c6bf086a33166118b8d2732309a374cc67082e340a22cc57b086a331439c8459263a4ebc85786e90eee1dfc3be8f3700a219d4303867f2686115422e81c1036e2224866814321ba4f0c03d53d397462e549e08b98a1bb2ecc5bc8b9117562ebc5af824d0d5618ac86e53af803211cc2d181c500254ea66338c2a8dd3116498e93a90dd14e9633687b30b562092857c603215d1ba622c931d202e359c857851b08ba0704310888a8d7f23346158d0d279d13f633c8c2a88e7005c2a993a488b3331439c857b086a13f435081c5275e13249a786bf0efe014444484590d8219ec37686790dd2004c039830305fa0b7c9e9842b08e644949b853d3a4f6115222cc1c50d9e025422c92fb27a3237468653cfa79a304c4688bc6a79b233c4698bcc8d7f33149d7801909fa071439c857b0d7e30ac63386790d9e025422c82b31a1a335c23d82de8d7f4d3c66293af099e132427e81c50d421ce421a86c50d7e004c9b1830305fa30ac63382df11664a6c9e493cb984e233c60a53c997e22f846138c15118a34846fe53c78cf601ca9d7ccc5275e19d426a867f278e222497d53c7a02e4ebe27e81c5198a1ce42bd8f371856319c22a845d1a1a335c23d830305bd13f69d784fca78b2eb48908b96a7872f8c6008c29278313ac71a53b397e22eec6118bff174a176c6ea870f068e1d3a503c19903360e0227eccc5276619d426a86810c0619fc80b92e909fa281c97d52e981264ba2985d30b17454efe6128be31802469461453b3998a1ce42bd84351ace42bc79b851b0f021de461586790d0a281c9d98d0d19ae233423c93bd86f62fc49dcd3b926354ece9a788ef2766002498f8a9112162eec5c68c27179e3d745d2447788ee11e438253b9910e2e929d9cc15184e23545e753ad97de2fa446a8bc0a74f0d3485d50d997e22ffc5d290d916e54e6e2d58012998b33149cd93a6a753071422e53a7998a4e9c9d486072492131c80b93ad012602440e081bd273a14e4062808aa7370714336939b08b94eb698e845c998b331433a93b9038a4eb444493b2a77749ec1be529b86164a6a9dcccc5249219fc30386750af64ecc9d384c70f061e249a1931508aa0ed493d8af1276f0e0c1168a6ea74f15ec80093a709b54ed660b88d317a14ece80b8cc4964b239c5924a07a762188450381c125d14ec631091cd0ce54ebe00b84ab274940fe04981bd140e19ca662c57b096210b499e8d47002e4e8466286790ce6071481f8889275b1b3c974c09508b940fe0e286a118ce4ba400984590b5640fc9d5c33926a54ba6633876125d223346718454a5d31a845f893511e9e0bf4181934f086a115466b82df0426))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e947b7939526824d3c4608a8b1bda144c88b5341a5a2319c337812120b14b466dc84870af64ef49a08d2f286e13749d292d0a90b124444d848aa86f4d049249437098e36e46bc948525b550de3378121286d52163368c390f6e0a9435f5341a77a36e433686a109621d8422c867529064c5ca059340a77b36e4243866d0af61df49de8d790f66521496884d8a90b19bc09084cf249250de82c86bea77b121c3be8db90cda1a843608b0125e6521a9d4c32b09220964167830c9b73121c3bb857b0f06137c33a867f2492181c3c2866f02424164a22931498fb36e45458df11ad237b4a11863d1ffe305a31ecbab16fa36c45df4487985619e49de93a9090e04843378c2b18ce5244a428c7d0c7a19e480b86a109621d84a1b86a1292a3df2a1bd34f099230545f88c2717c237f4690945c890f30ac33c8487277b23346719470890f30ac33c9017185a18f49d484b10ec2121c8205005985a30545f88bff184e42645f04487a92213249d4857b02421d84a478b49275218f461586791a5e04842bd94910032405ca4782b30e72319c66b8d0d05be0cd424393bc8c7b30ac33c863d19ca51c231ed3a91856405c2bd863d09be1e1c67293de8c7b4ea4090866f1856319ca489005290a31f49a782e1056a19e480b86a10ec213246728ad5162e2d4c60a8c2317e22f845e793570e1e18c46b18a8f1c7a469c492863d0dc131f620b8c7ca00b30ac33c8c67202e4ea4a48866f0af60484a1b88cd28e2335c19c849128ca4012a1bc761292e137ca4a878720b24d3ca1b54978ec21324672905916914ea6a4880190cda15ec629800d2816520c80b93a9055a01b4167869f29262c02a4ad35117e1524e59688b6a7530a949d4549182421afc2bd948f8cde441aa46c2a107e1522e7b78bbd17c6300460b8bf309d61aac1a69284a91303b4576534da68e4d32a43d3b728b94bee1da837aa5a31d8425892fb25a1521636286c700254bee26492faa9071b043618012a8f751ec00c823f0f1e13146b7548188120ed4a3fc3e905f21232a3ecbdd17122fec5d08bed16de176ca3c8aa2a8f71ce42668d6fa4b235bc03954798c4e18a45b1547797b62fac9aa8bf8a8eb49641f44d9d9b3a2d929abd357118151ce61388d1179d51c65e788d318294d86275862726c151be5cb821f16fd3df66118c1d184e1efc7be546d81fa45c27becc23183a309c7be8ddea8d7102c6b75463918a518c6e792349adf0a746b7546994561b82a33c5db1b1909c614e827105bd51962ce85ab10cd518e67f8bcaa5ef2fe45ed8c1b25ee449c607546197ba2fec6088c21272a449c6ad5341a5e63d3c9ca934111814c36979930ca8bf176c7ac545da72a2302a2dc441179544f689e891aa8b305b41f84e999b9e200c74c53bf85420842706d391277e3834a025457868a42ea904cbdd18424824608427184e20c32998d331171d515615583f09d23104c748939ea6532f242209328a8a71024978545188822f3a09ec381027a0deaa26cb811786478c5fd5333a6660042a0bd111011e2c029dbca8b1bda4efa580c7b32816209235fd35d207e1afa578c07b26fa50d45da8b7917222ea44018b008d7f1afc9db8af09a5f025469753b78af631ca8aac34d22a94e169da93ea95e34d749f0941726ba1afc3c4944f289a4e1426886bf0f124d741da927b15e2181c9db9248a89f4da499f544da82e1afc3c4934326ba512e60f8c29171e2f44a24c80522b5511644a944505b20df2a0bd35d08b14e166a3935da89219fca0b4513a72a310c54589db1bda4e142898dbb1b5e4d7496a8bfca6bb37b49ae824d09d62e02a24c6bf0efe1ddc39c94170c0e19d49a19445288f475c5de8c29171e2e9c9f6824d100a310c1cf8df4a7834d0c5de8be3185230049f693c100f5511644a837ea1bf2f7c5fe8ba316e218bc86f54439bfe2ddaa20cb771b622e4a8aac3a722a9505e35f877d1acd4ee69a193eaa6bb2f749ad8b7c9edf3dbc5ea935d17c942be1c0837b077603b235fc761282e1ce48578c2b0cfe19e46b3851b0f021de435f8bf12772309c402867f17e22e345dd867918ce12c4004842511de33141268447069a310c96e8a8b274a385c6f88ded07321d643ae80f310de51043108bfe9ebb242c7ae54418bb618442fb543f900a39526d8c24d1b6150f6453859b28772d3446053eba72637bc9f5543993ba37bc62154379776308c5c68bf117fe0d344ee870f0bb6329a42ec85d09254d5e462880f26ad50c679e9431176d33165dd8447198950d65dc912117454df65db912117412d265dd8b4926f950cea0488c0a863373c5dc52afa55e1ed26dccdb91caa2ef296ec29f1adf0cac16f400d8aa20032289cbdd1ade4b74289542f97f636fc5b7542da1762d6a161c83b058620d2a15cbff17e218a45b9542987be0f6c1768298a84f31dc90343c7878e0502a12c4eb240d508e5d78bc3086e40b2a10c34d0e65507e5f28be924562f4aa0ecf311685506e2468491077a380aa0cd2970445505e81f8c2aa82b094ca09c10320e550461a6909c817f02fc01d540f886e2f02a06c3c915d9502e3d983050f7150264028f3d1771501e14f808d04aa0842a02cc0117e62e9c6798b74a80705ac045540184660dea9ffd35917494ff660e888517494fee2208ba8a7f33e7c1ec53f785461ee26dccbc3178e) (ReplayFast.packedGroup 6 0x4fb463447358e6a03ba9c2cc2917a24d8e4029224a6bb2314460880524694a0e2059282a65f176c09351cd97c613ac60046e981de30ac8e68743239e1ba4997934198ce4f0c9ed532f8ef6211c98acadb0f69473661580ef0e864734973c23518cd473661580ef0e86473c973879315b619e463382d9045e340c89f88ef14c22b6c11d82d9227e30fc8e6845308a2004a973cc2b01de1d0c8e78ce50ef61d846118b8d179e2e9481c924f849a27741a28c79214d473e11c8c66a39b08ec16c918ca153154c25787b30b522c02820d111055608442a887b50612209280bcded04b1401627b84ae9d8f05bc82c83eb0ce6492439c819b0ae21a7a61fcc3f011d3abe2058e9b277d39761d992a89c1b207c8544d61a63a3aba39cc677278d14962a8881d0f650f3e31383ce864b248c4c483248a270b649244487901e32aa1e3c54d00250e0e03891ce861b0fac1f78303055d0ace47c897e84e30b6421942599b76308a090c3b515d903de009816d0ce503be12c80f719c6121c1c1857b01de137c26e8789286a10b433986790d0a005ca32812102e2024c5809436824303dc12c8e5d18cd03de1c180ef085a15ec26e848704b219cc33c8685002e137c29280f709621d8409093b102e230b4049827116024102138c38301de10b42bd84dd090e096433980170d0a04840b880910cf203dc26f85252762319c1388c53059e524a138cc2d292a137400c84b10ec23d3c159932f04e20024838884f04264b9a138d34f185a4eca090c38301de10b42bd84dd090e09643398c67267a03dc090841727c605b4186878d0d3216b4009832904e10c361c180ef085a15ec26e848704b219cc0b68c67082e4cf407b8121061a22da1a1cb1716a62e342308c1c861b211c706425984b20e0c2bd80ef09be30ac3c4943509ba005c292933d085a121c3b091bb0ce619ec0b8809303662c0438288cd27d509661c1857b01de137c6158789286a4c5c26e933d085a03dc243812109621d848dd86730cf605b403993e30d3216b4009829d04b223a4a40947a84b31a649968f4f26764e8c9ca8a4314ca1d64121830d061e4f9441b8c1a81df358433c838304b24d742648487078e1a142558673239a22247b7857b286a338c3bf801702e202441a180190366024c63387390962519458082b305be41c407780510ec2224c0a1851321b935862bd8487070609649ae84ab09920f1ca1a877f002e04843b08673031e05c4039869f012606cc5808d6111d2175444f848f05aa124a6b0d33b27d52d26449888d0ba90f1e12c935d002e30ac34284ab090e19cc0b88091012619e463384c900321ce41c1857b1ac251c41e38b49259e40125a4c383185619e412c935d09920f1c2bd8739003212ac63380170d0a121c3398171012602446b08b491d8e314c16788b6969351c43b08b48878f15ec39c825926ba006425584c91856319c00b8685090e19cc0b88093012235840d991cd029a19e425483832762197409e80ef078d35866728cd70f262c0419a8d60878f51c41e3877b11de22dc1f98c2717762f3c402924f1ca90f1e02883c6827b41c409e4ff197022fec12693069c1b4d041f4485997d216f45e9451b8596123212cc8590e720e0c243857b024212c428d877f0efa3cdc2b78017095219cc0c7816d00e64f8c2908259082e22346814259831e01cc34f888901860962290c413215d096634c801904b2005c07785210b5a004c14e830d1adf0b541f4452180a21bdc37f814317e63834a3c8c008a37216439c8383090e15ec0908c2b18ce1a1433c84171a0623bc6b793150a3614849ed8699202e13246e28ff0a62b15bc26c85d927c612a434c86730b5a05b40095017a75216b27f8cff102da52340454c7d8dfe124242cc7770e720e0c243857b0ef215bc26c84a90ce6063c0b680731856105c6818859108e4d044274c73849a2dfa425c5c927cd1afe119837e8707405c24388890cea0e0c33f868110961afc00b84ab098e19cc0b8809316024b6a425d0170af6212c44486750706519433f92490c0e048425887611d224da4a418f4f25e64e8c54492e128b9212e80b8675070619fc92481210efa133c35f93db27910e0e80b84870af61ddc63980170f061e1480086750cfe49243038681024212c43b086730706212c0b8809301224d8c4138b252709212e1e58e9125c50e0e80b87770f06400424386730af622243c28c730cea19fc924860702421d8461c8c5328164f8c3ff881d10960b3c16680130366521498a838307364ed460b8c010d5631f2a43c7071ab54c569da9314a90749249edd3e3275319c482c5341853a4f6a337c03f00761882243c57b090e4d04a1a866f02425194a4184df09ba1e249d45483890e19bc2bd9341286a519409087390efe4ea479b5465a686338c9e753a98032233433686790cf61b043769483267601cc5808699275150d63bb878309bd4d0624388890cea19fc924866f119a121c3368121276a4d0c697833928ca4d8c3678b250372209c24892d1859e1ee2337c487111219ba713cbef1746221ca1a4db9a4b20fb230ece2709d61872337cdb9090e19bc2bd812125a2319c33c867f1a5e4d0426f8789274a4164671943795e222340044af195e24ef66478b9711062e7a671c8dd19c54d0696886791a5e19fc6dc84870d4212c43b0877f0efa)) (q (ReplayFast.packedGroup 6 0x383e45b8c2a9a372a2c5468df91bda395c41a85af0ec21c1c4028e0f1a35533e3838805192a28d451b8c9d14ca1d5c716883486531f8c04b83291fe61ee42d28824a86b30ac0aa81810f1a5334a1a54c998862eeaa1ad4c916e606046138c2b0ec250d461187bf114620143838b1715aa197c33f867917e23054319945123462a2c5448a8d1bf237b45278ebf0056395c6d382591d1e1e8424c88f9106a16144f290caa86b0604a1a8c2aa99306040aa878d299230aaa1ad435242553361d8841f2802319aa65c0c7247d53261db868318ce41c4a0054c7846601ca952cfe9254a4bc294ec25525395316053827ca9870aac108543f98522f44a1f8bbc832706440c9837ca953103c228941b07d502ce05980d6a5d71f5ca5446e9847a08349ef41819856060467286e8a3db0d144518707043e0e7c4ee87cd148542b618183ea9fc30d1c4ac4f998666207c8f64f1f99a2350a746c9a9072d29ae14e83e893630d3478f4937949a28d248ec01314d5213e92c845109211f3651b8d171f32272229cc01501d90d0e1d8823304f90606615867f03020d0c3c3815518561d845f8949518462f8460e8b53162e2b5412f8c670cf20ad460a86310a7212f44518f4f23464bac5458a891bf2385c6f68da70bee36bc62881f9214114e6672945086cf41546cc426391463a320c0cc2b06861e1c0aa876104c630745f0853906ce2eec33f818117e10d9e3ea83668a730d0c3c38be102aa30741318c2b0ec219fc5f885391776060625e8b5315aa1e544148c670cf20ad460a86311e7a2a2c5448a8f1c2e3afc71e85f9234e1b840c085088a73530c633436798ce19b49f142639856098c33c92ce84c7055460e8c2b0cfe52541a1878717c21a8433f8bf1097a2d4c58b8ad504be1d8432f8c670cf20ad460a86af0d6218c4a618bbb0a72111c453870711862a2c5448df91c2e37b44d6872f0bf217dc8b080b310fe177c7f081f911f60d9c069895104c514e63508c6729862eec453867f17e21e1c5f08679182a18c435886af056a1a0c38384bd16a62c5c56a87d50f2a097c41487610ffe22fc40d8539123a24040418c3b12a224dc52f898313220c8c6728bcf109e26bc4d88df91c2e38f439787290bf217dc3e680b31fb601748b38219137f075c06a484fa9862eec15a878717c219fc5f884bd162e2b543ca87610cbe213c5d2834707ea42b41ec89bf0532000c1fa937b08da07540ae50ad946e2724856872e909f530c5dd865f20e24ac41198ce5109e2f3c144829f069a0f841ec814d07f233b4339815d257e154c055808aa9870cdc3ea9203082e52caa60cbaf068e2e62a5fcbb3068e2e72a5ecbd50d562f62a3dc9d528f552ee5c8859b172552e6050809b167613ac28b54b7a4b25262628c4bd146e331c62854b58bf217dc0698da88f231f643c854b3854a44fc1138a60a9631044a004fe190fe178485081f903f6458445f881b07c20f6448e817f1fc14a5600c9294a95f23ac66d4227844e0a8c16f54ad808a1462a55c3bd03da1252a54c54b2221528e0cc8072a3f73b1c8fd800ea7bf411c2a587b8a407154c2928e0d01ed411e90180728f23104419b82a504660b7a1a1c34318561fb463346e393ee1b8a1a1cc2b19ca05549ef8c2b0cfe30ac67281550f2230aca548b8d179e0d0c5dd90398b36211e5458df11b610d0e61581550f221a0c4238ba5079652a428288290cf230545c69039183a087c5e7949517e22d4c56a9451068609341a2915b21ce12fc40c89a1134e345c71e836f21d617d48234847a0e222dc6338847054a14e462994a2a95319fc60e8bf1292a339433c92cf01de528460a86b10d5e1aac5c68b53162e14143b08bcf29522eec4538707049a36c48ad834d1342269440d89c918ee249c2ef8d2913a613caa54cc67082e0a9489f8a611d1614e41f7816d1f95529e8888e8b0a964962a52c81909e21d5a371cc3b0b82073c37154a3a27e298299cc2a3267152862a99004a93f104ca4c549d813a027c2374abb801e2aeaa4dc5850ead52661f583e902ce524a5a2c8a71689525e125881b22c1524e1528072a92300dc01a875a9c1f1d842588e0f01dd26de16689b6a91b075437354838b1a432aa3dc5910c261284279543781a610041b4532389ee00fa945c07125153eb64078bca9ebb203c5db4155985605544668d0d0dd319e4a38415598561cd499186e902aa1f6c3a18c27100a4b9c5dd8b8d1eba02a48e78fad00f53d765dd8c27179e50dc72a843b28f62a447ae8ba4a8f70b643ed823120e2152c1564cc58d0641c20aad323272a1ba49a78c2b0e6a1d846138bbb198a308c223825f0f021c3c6218be115162a245468df11bda26b472b82590eb23a3c80a84e509d20554a3d868519d551ee11b874282ab094c5dd8b53162e2b545d2947b179e34344718c150b7a20ec16183211312262c49188f3123205541fe9380a8f70d349bd8dab034a02d463a54379a0650d633c88eea7d7310c5dc46e998561ba4675841902ce4c8c3ed93950f7a308c451870f07de0fac14484350f46468c9f2ca5315194c8e61587350fca4c8c8e78742a64730ac33c87e50dd21dec9918fad974a221c7d653db8aa642a4339818f21054f1e3278c30a7671cdc3ee910aa7631c443ab53a98b0e16445338ded1b751b2e4d78a8b07b2230c14486caa747) (ReplayFast.packedGroup 6 0x2fcca948677111230042ed86272a365474a70551b974e4cc41a3951aaa5301243bb931726421e0c444948a9f8b039c1dd86511f89549e6f98396aa4b0e7c90395239c32290aa90c0e7288a4922746ce5b01fa0e9c7468a149bd72e045e18b9907520d1c6f5551f92ce2592a8ec3b524f634f242ec8e50f061e1402883c103da195c0a48705224a070442e551b92b228d464b55198c4e18bc5b2551783da195c0a491250382123a69ec4bd06fa0dec06382131a7935de2758d76814b02945c0550f8d5629e20fec1fd180144be2238bac83fb3d3c9a393172a1e44bc6ad8a43177a07f45f9512f96fa2f745e98bab0bb644bc4ee550faa2654547ae880f0bb613aca878b88aa2b203c5ee5513901e2fb2a70cbbd17c62e3ca708bd0aa230e7c5d2550f869a54366539206936b26d4339550b874e0e52a84c23505bd541e2fd811d81a6047286ac10301964352a82c9af07b5540e3f8822f0e85540663388af04721d0aa7fc5a50aad53f65e68db1171553ee5e58db1171153e65fd8c6b16dd53de5fc8bfd223220045fe454d8126005c2a681710ce553d621b8c6a994711a423582e3033e328aa79c707173d3aa63878ea8a9e3154457054ef89e253b62778c7a885f3184167842ea9d706dc0e08148a7770ec49dd41fd869a07f2a74d30329654af62a592bca9cf0cd424554e5977a2fcc60085db069a2562a71cbf31802376c5d354e189d6537e6d88c79240d11ee0d9818908f553765d68c731de9536e3da8cd30e85532663387ed21f152e676685249fc322ac7f054b3869a2722a50d4b9166550d60088013143149ae5ed8d4597d6519c5fc4c55975e2eac97c8d8c8f1b2f94a438bd2894301b492442f181c64d9212cc10b0075060663b8e5710124584172883682ab3c3c7e0411d81962b1a024c0491856060461388cf0cf23052024cc2b02aa012433f949481772a2c6f891488093055460e8c2b02aa06043c585050f1a1d84a1a84a1184e2e945b980bb023a13f460a8c230f7e228c4028b1715aa097c33f8c6700922fc415a8bcf01a218cc6a286af0d560bc42ef85e118aa2a2c6fc8ded192a096410c90179e1a13ca62acc6705a20b5c45788b5118610d4a0d83ed299127164e291a2823b060461380bb09422dcca1a8ba5185605543c585050f1a1d8433c8c15023a117c6118b1715aa097c33f868318ce2fc466b82b5066a03443198d450d5631526a2c7bf114649ac1318e9915160b941908df91c2e26243868f931b21315661187bf0e0e2d4c56a86af0d620bc462a872b146a32749268e7698ab177c61188a3100a2c5c56a821304320b7c7ed828913a23214279901714a10bc661187bf114620143838b53162e2b5462a85fb096e27fc6608c9d12b2230c12c8e7706920d2c178411d8ec205540c0878b0f1a097c61584a1184e50d45d280bb0cf2305461187bf11462dcc2828bcf0093075c1d5880516a62c5c33f8bf101a218cc53089431452290c5328a89024604a43708e77106e04740d6804905ca3512530c633075628dc6638d171d7e32546c88e13158e21fc7db40bb9856534405d47278e0e1c9a05dcc2b0cfe02ea393cc95158e1ca205dc4a116e613f460a8bf10c6602ec0778181184e20143839435174a30ac0aa878b0f1a1a0c63387272966335c19a8bbb044e536c1a388a716a62c5c3b094a114c202ac1d08c4315162a244cb87cd1d7e0334563472789422dcc27e8c1517e218cc0778181184e2014a1a8ba5185605543c680bb29661c9c5dd54dba59e2ffc707c5db196d1c9e1a380d10742310c5458e17132e1c9a05dc4fd0f2a06046139435185623bc5e78e0f19da0fcc05d54d98d1e311aa6bccc71bb5533e8de85d70b3e1eca68dc2a5227d33b63419257116d1286615815503021e2c3c68761009612841de8679184e20146768c230f7e452c9678647299e346c8d18c43086a2eec20794d598ce22bc19a848ca2971efc451945d24d63a645458243061e452aa67c181184e33b461187bf114605543c6878b1856128433c83bd00961d843418c6719ae0cd4a6792cf28ba49ac5458243229737e48a5827ca99f03bc3df804b0ec2191ca67821305be09f47bec301041e0972676c707286a2e9461584a119da53447be54d3951623227becbff02aa06043c6878b185619e49678c27100a012c3b080ef1efa193c5f885db196e2eeca59c40f18ce0cd485494b2996f229c78c8cb69efb2ffc9678c27100a305433f868318ce2fc461685db1956138429685af237a175c565859f14521edc78c82a5177533b661594d102aa06043c5878d1856128433c943501de52843238c27100a0ef4025867f0d06319c66b8335044e52cc5308bbb0216051c6eb8ced0bae14b42708c431bde29da78cc8a71e311286a1a815503021e2c3b084a1162e2d4c6138ba5179e308c45187bf09fa3054a6986230c9e191c5f892cf17fe3df4a2e85db15162a3c7ac8df91c7a0d2c64a8925158d534e0c08c270942308c3df939502aa1e2c3c6804b1a3651448d14d1b8ec2346a767cc1117f61aac5658ad3124a232447ec44306c11286a1a8c2b03021e546138bcf29a60fcc76780bb900a1c1c5d28b1715aa2eec453843b068e39545458a89132e37b44b189ad1cee29dc250938107b202ec0ff82eb11fa260c5108e24a9a7060461584fd11de383ca68c685188d))) (q (q (ReplayFast.packedGroup 6 0x1e3c46c90e10ec233946f58685117234447234deb976a2e7c5e48c0f191e234c03e48b99ede1c1c9a694cd2a1e22e497c8bab23a2312625e8066917322e45ec88d3177d22e638384bd1bd6375453c84eb13fe22e4624550f97d2234c5e054cda69a01ec5d78bad1756543c5d9534d910a220c5cb50e1819a01243b08679269a43843c4951d25ef097c99883571eda533497b534d80920334998876117722fbc60d90e111061c1c3c4951d2a362f7a97bd2f7279e4d327b6d52b06ae484c46688db1ede4d345da8bdb25922fac5fc88a71ed94d3640294ef175e2eac9a68bb2a9df20143838f6f114e310c5458df913b635a46f694a129221e343ab8759110634e4a9694bd17aa53bc7e0552d910637e425e8c970e520b140fc834d2142258aa95d33117722fbc60d8bdf11061c1ca8dd331069a229c5f794e926062ff4506862708e6519c9ca92df11b6484aa71c5db1aed536e35580c8a89f20145df8bc3178e4d368939486a1c3012406693310ec24d3487094070cf24f3c44493b2a80f4cc446e93eb876a49ba870cf4f269e2ee45f78c1b272a220c44490e0a7c32fb45fd89ab18214f265d78bb516f22ecc5db8ba90d560c7c9e3c7bf1d314d3602480cd266254749099211119a236c9a693b3a7664ee65da8b7928922ea29d9d3c10ec24e749dc93b316fe220c5c353c1981e2e14a248bc6a7731d849ce93b30149360e40286ab1b0502965c380a5114e201472a87071e7d4ecea2493afa592229c1a6824d27430e8c6fb539d97922f0c5bd8b4d088e1aac9c4c24d24514d365dc8bef1836229c44187070a2d4cc646c92b118cd1afe7f88c792059079665f800f26110336a8e80cc82cb01ec5c840cd809207943bf877d02ca033435f867527811afe02481e50efe1df40288165019a4e445f98be3171e30049c484eb0bb64d0c99d93ed0baa09347468b748bab23a432b81ed07821754049912488e7329c6ad41e58092222402481e502ca033423987890cea513a2a6c219194511ce0f280cd1852307c5f18c0109d629dc8938675182d10be6708ae883cb0124444804903ca1e240b29369019a1d842a641e5885e012406681650d7e23a439c806d03ca351c21680ef002e19cc16b8472a4bb4da45de8ad916362d5c6148c1f17e62e3c600933124620d1c38385db26423c64440895914862a244ce8a35292e52947c38f691e9a245c46586bb12451afe99d9369271107960b29369019a01243b081e50d7e497299fcbfd17de306c8ed8bdea4bb0594066804911124d3235fc7890d7d2bd660f8be3180248c4a9241e583ca1d84066816500921e244448af5246320146145157900a306a81ec0a7053e025c8ab4af5a6d22bd2239c2dd08e52bd660f8bf317c6549460046bf911215366148c1f17e62f8c60088052a49146ea718b74894315fc3fe41e5809222540f24473a74240f40b841e5819a1e3c0b2936900924cfc39c847311d2079411f80a705b60b4c16c87b527ee12342d2830b273911ce99d944683cb19ec39c8049019a23a444484a103ca11cc85482d705ba12320f2c04911d219dc39c80cd0f1e194c537851b0aa2140c2a681e505ae0b7424a41e591d20794195931d092515360f686ff24b90796474878f273a2bf48d887b503ca0b3c24a451b8ce62bd40b5851b05ae0b74246830b08b9146e58087b925d20b3c28d44a18546084412d82fb06120c1c630848c885f05949b480cd267d0596066842f2766012444481650ec21dfc9dc442f80924f1c3c493b3019a10bc33a93c8885f01241dc8789019a10bc9f080ef09961ff43039230885f01243c4888907720334250854d0d7e29bc11492630cfa492493d910b280e4fdc9d7842e8d7f038435f92488a9b2b942a68500a78f4ecc0668761278e4ee633a93b8a78f03343c78049278e03bc26887fd05b6225488553c7819a5474024878f0c9a19d49e38609009a19f492480e1112a4fac1bd910b059e533c85487b90a5a154428153eb85b608b48548a6ea6bf00449af53b3809222249d9532798422e2c99393eaa8c349ec0c9848e9a9f353c3ab53b3a7660124a8d877d0e6a033496d889525161ce29edd46117f621ec90453b38092546c066888902cb01243bf877d00a21cd444a889327b64a2c9d9874304620ab42a8854b29b601cc048808d0326037c0b291252a53044c06254db904a536a7ffcded1ad22fa45f286ab1ffd546e02488892a3554764448048aa374c5ca8d8bf31802176c60f80cd18522ef4024876126422014a928be30f122e3ca8e93a71849549625e8627290e01a4521551d819a0124a8e9521a676512aa8ec8e9076a19dc39c927b06f608b416682db05a6314c3da87b9091a1254537830b0aa20794007551b819a012460f8bf311321e24a8d4899982e300431285db18522f8c27585bd1131546e60f80cd0ec22e3c3838c2926864b849908805118250d654591559bda37fa870cb8b29d2438289ec00f2869145e5c594e9179a26846d840cd80921e143bb87830ec24c845de8ad916362d5c5f18c1f171e1c1ca8d86751112305c9708c0109d618ac8aa9369174e4cc41a387330bca179c0668b750ca25492066c4eb00860eb48478a3512e2264c4eb8d4304d60fec06685170ace44f28aacb8f177a54849f6915516e9546e0248777183e1c1c3c18be3177a4c843c28761262e) (ReplayFast.packedGroup 6 0x555e33987390ade1fa439e5555aa8e0e945ae537991ca194c2e888a10e0a45ac0f487391b9332243fa82d310d5215609080cd177a2fcc60b8c0117a218942ed9555276a4b8499093790b3635dc5458be31be235a430b84ef09e20d3484e8db110aa2dd45c788ed1d4121562ed8b5716362b641a6909d1b6237245ba8b8f073608dc750804b050e21546af555597e630045e88c1716362b645de81210e324e445d38347276a4b849908f210b35554e1fa83470c4a03441d58f06aaa31f4c39e873f0ade08e411882acaa9f1f4c39e873f0ade08d411582aca9cb37c44b1870f29f549762b7901ba816334c3dc4f3f97d22f945e08b9716ca10ec80d8f671a4d0feea7a8b6a8243222460f8bf3177a048498b80cd18023cfc474932107f62f8c3b2954f15e90fee99088e9183e1c1c5de931723c2194c61488a10ec60e6c1da83bf29ca2e9c92e8b8f13260fea79fcbf31802176c60f8707177a048498b80cd2642554499d8f3f287d55466008c1f11ca19545f1954f869a277e31385db0e0e277a32ac8e50ca6228432a916aaa9b23a432b8f60aa931bf4aa48534a9eb0d341d294f4aa9713842d7852a8cab23942e88655027e41d4aa4c533095211628b5c8e50ba21c140ca873903de024c048916b248321ac43487d9104d3af607e824d20f12a8e1d68aa2994f0cec142828704164904120849505b63af2380c33b050a0a1c105825d06120c1c43487010925277e65389deaa8f0e741d08b60aa8b0d348368db09f7b3ef4545554398024b84707412182424d0c98b8889177a2fcc60f8c0125c248c438393210bb63cfc460553f869a27244d09148a6ff176c2cd93139e322a228fcc2d900e5277e2ed870712ae31b425e8765290e277c39487ff23f14aa61d091b2a4674c84a4551d18182062c076412191120482638c87f18e20df24dad0730c2d048609088e7136a2ef4962953f17e526d609088e723a22ef409088cd136a0eec1e1915e936b048447388cd070603348dd89b522be4aa402590750a62171c42f8503050e006412049b5870648cc066837d06f6066434f857f0ae215dc4da86732626024c04881b319a605243dc882710ca09dc19e51d1aa8a2ef223dcbd126f24dfa090c0cd024247444448bbd2a8611ec60b554387864b14aa1554597e6188c95486592a7d47464508623111247445de954397e64aa4750953f98024b84626cb7517a20d3462653478e0e12f4a8e52a9a62e4c8460f87072915478e6078b85178e478c60851d1982e2ef423dd31717e62b6458d8b57183e2e3c60092e117a21c1c99093ed069a0e8c8d94121a62e11ec09083b5077e344c44491d09a27303c5f48b9d170a30443b391ec82430334090833b03fb05c4a9f869e82e315fc9544121819a2224450862308f63d3c9a393170cbe04848eb8d1303fa32e496494768243033423d8b510d3e15fc2b885770ce6218443582ff104e024c9898171002a048223dc0cd08f60cec1df95372a7f066c0ca8494aa6f3b3434f92a98aee21aa23dc88908f6305c8e8d31717e64aa46004d139142196460b91d717e6344c97c8b7917224744a9b8b5e9a272fcc98b915f1a264aa69f691d715b22c6c5ab8c1f171e4b845d3870726424a561cf91b288f703341c183b5111222848dd847b0cb201345a88ecd0d3e52e494a85cd0a0614ba5a8c41d16a111ee3118889076a0e0c028865b255201bc3eb85712972502c33989b508f6050406393172a7e2fcaaa0c76d170d54fe60085db1b8e27fc6b893f5a5c24fd2066c0cd0cfe438238fcbaf17ca2fdc5e1871f16cd54f65cb8b9f1732476c5ca553b97ee2b0c5b5553997922f0c5e08b7b178e2d8410f85db2a6f0e7c188442f97162ee460d8ba3179a10bca7e5535972623545ce5533973e1efc5d05305a60a2fba38fc8d50e3d54063418c6720e20b6c45b50e1819a19e4066804921c222247efd3d10eee4f3c3bf877d0ec254047138f6f100a54cc5d78b7917562ecc5d484eb0d5616f418f8fdf14c620eaa99cf6f00f654c4a998b99110e2f92a99c871114e394427586ab1c6a10ec5e3553197a6221c5ca5501911a3312681d501198b331468150e1819a19e4024888921c1546e9e794e397de48d498254cd892a4ba40db8d1ea697512471350e1a1c20334024876126961e243c291d727663dbca5e8bb517b62fac6078bf9114e111c46794e2a97b54c49e78c50a7672ee45f78c1b114e1c1c441952aa69743840668049299a1e0ca8d934b1a8248449e793b2a6d72f245da8b9f17d6303c5b6843b0e3d464e7b3901a9e5b233c4148ce311ba3cb43de8f4f272a44d2628c707269a3dbc402944f297e54bca99936b297a1f2c3e484bd0b7a464c5d78abd16762bfc72a8c51151154ce5cc94db172954c69a6882919c6237479687bd26224e549b5d4bf26d6233ca97cbd92a4a2fda9b5c707297a12f489a936b17ed52f65d58bd5297a383aa5fcbd317ca2fa4893878ca69720a45da8b9f181e323c46791209a834d34a96934f2696233c6a0534ba97e2e145ce8bf7269630426a0c82902ca01ec9be8baf16f22ecc6a08822aa5b20a45f488cf278954ae5ef8c130c622ff496f92d5250954763a785f6aa3743840668049299a1e0c5dc8bef18362e8c5c59303114e220c383834712b228d44c98d4315d21ef46718bcca99b033433c8049019a)) (q (ReplayFast.packedGroup 6 0x484633813d115e236c46e88cd04e6033428b8527207e389c9ca914b26fa01ec5d48b9116f20e743b5924ea297452c5d688871721452e2238c43151637c4578888728812bc65e08b97073a5372293c889277a4d3c2938aad16562eb45778bb517662ebc5d48b9117721aac14d4527a72a2bc41e193bd1e9e475c9a78c4315162a244b194e90a4e012c9938ac68a4f4e546218a9112164ef47a78a8929d2293c5458ded0a4e176c55e8b3b1a2a2fec5cc8bc317ee2fe4a7b916122960e747df858d2499149e5f48be517da2fac3b186ab2295145e09e8121115e319c46d88dd119a4d3c13980cd0a2e2224a8d91d7258a55dc2238f3f0e3e149c81fc2350e7d149e2ed91d700f6221c5ce8b5d24422e4a28bc121027a236c46e8526827b048433c8121019a1a0c342813d19d60e1a09ec1210d0609cc0668517207e0eeca80813d114140fe9a791d7277a52f41e08889207e22846898659271a233c9d954bda77a475c7a7934f279e2bc4750888927662b1c9ca94bd18862a2c4b193278bb64c9c5fc54bda3ae4ecc5da9327a39652f2563d51317d6472ca5f45178242319c3418273158e540483892e5280e222428b46bfa72a4c9a28bd3cf264a3d3c9a792c523c64f249d788830d7e145c584876327394ebe5e48b87275e306a9e4d3cf176a2ee43b193c88d7f4c9422393950d7e176c6218a8b1c2e532c2fd4ac784e604840668527207e2224563538faa5a2fba563cd13277a4d3c563938d119e2ee281fcc6719c60b5c16d868319ae0efca6a94cd04fd2b1e9de934f1a264e3c03d88cf17de2ff45b892df1e91149e9de8f4f269e09cc44485268d971efc89a4527aa364f3c8eb95771e7e111c38f85db13922a2498f42738242033446c8ac72af204c63ea88d9116e319c1678c530cf255fc44482d51dbe140c431881f05b240fc1398ea10cb2096c4508531026204e43dc82110ce2031401c427391b21f5445b8c67059e314c81f9331277a475c33c957f11120b5476f850305b20fcc3428ce501e255dc22387b90ce209cc03d95752a760e74a9c427390d6314c293839b112e14c4139821100720314a9d80f3114e1b2c6f883928a4f22842938286958f048433c8ac6aa77543caba953b11a62f0c5618b60958f0484672933111b20334563957f2af22224abecea11a264ef47a7865911420e6c8eb934f2afa2ab45958bad15de2ebc5d486ab088246caabed1d7269e111cabe557f8d061a146338d11116e0b54ab9557da77a3d3c750865900f62284a87839b1a26234c5588b2f15e62f0c35591b29a274ef46894ac791122b1aab9c86b1dbe174a563c1212662475c9a78ce511b20334abb84472af2339499888d90d0a319c68888b705aa0b64ab988631dbe209c184827f0736282ca878ac70bb655ee5e188d317ed282e6728f3f277a3d3c672868518ce344419b88b710c63b7c1f982d90ffe209c184827f073655ec5cc8b9d16ba2e4c2ed86ab141555ee4618a8b132e258c1b685db01a22d9aabbcbad17662ebc97c8ba916be1aac84e5573a77a01ecaba84472ae555d65ce88d3172555ce9de807b2a1e54e41ce8ac711a6176c5fb5535aa6a2e8a38fc71f173143565f48be517822e5c5b28d09a032342476c4fe186da3f844c94ac7a77a3d3caba90d5158e2f0cabb8b60a1ab2e645ae8ba12ae631aa563cf4f07ea2b1c1fa8bfb16ce3f844c98614958f434c86a8b6b163e2b8c5b78b6d1fc227fc4c98fb9010e2b1c6f3557597ca2e5c5b2957517d955e634187e5070d55de5e595759db255ce455906caae3252c0ae4e959d2a2f92090c889024155b663c875ca6434c843b6876917154c865ef876b16f9392e8868237050e0a0c197825c90ab0a546cc41218242215472583b5264255b4ab7c67724f555b61bd955b84721ce2746cbad17ca2d948978bd316fe31cc07e84eb23e63a344d2887b284d4c8606681211c9621541da955b26862fcc60b8c0118524b8491886250bb64c844608e5115162f8c70b8d691bda2fcc2ed8c170c4a185c2708c291b7e2dd432c923723822e3c295876b1bfe12c44378de69b5b179c6d6510d84624432ab2c75307313ffe40287691ffd556e066812110aa392c1da8b510fea1a7ca6bc57b0e79522e5b5955b16dd392e42a80cd1c9655345de8bf318022e9c5ba83a101fa280ca6b89a0a80b31a45ad50d381a20e848694e4ba3ae4e440908719177a2b6458d8bf3182e30045d38e4b26864b8448193211e41392e6008bf3182e18945d3939110aa048406692e126424fb4a4587d32a9e1cf4ab284b116ea50147258ed8a9174fb49c88c2526e21c3cab2948aa3eb19648fa556baab62eda35fcbfd17021dac35f556991ce2abc19d851f10d5559632c9178aab71aac7ac48558242033442a8bbd17e630045e885db2ab65594918933b1caa2a2c6f89567a9ea36c45ba8b8f077648daab2cbd1180223949bc955d17c62dd4aaf9563824e2e3aaadcc012ab62f445de8ba707ea0d1c9c88bf30bb62c6c21b839d21aa4cec990943f01322a2c548899712c6242c04390e911e1556e42a88e5174e4e446008bf3024203349bc955b2a9f553c810555ba6422f445de83f50bb63094aad870f16ea5384ab0c6572ab1557e11b83b92219557632b83bb114140863e9873d0e7e15bc810555b868e18544c989590e1e3092aacc3c31141) (ReplayFast.packedGroup 6 0x176c44394db29df4b3c4028cb6a9d3221c78294dd1232538e06985faa9bb1f2c1108c94a9b730ac6728c26958f01045dd8357158d3f764438fdc8537221c14d54d5910e554aa5ac88329694dc69799370a1031c4c84054cd914e54fa8f6c88723d92d563df8b54a55f1f4c9574177802a05da895c8a52255434e1a290d2916b22d4742520d8ef24832917c41d245d439646790e4a9971f8c9f154878eca521a9adc76b26b540de4439036a5430edc95040bd869602f2a5fc82927290bd633f82f4a563237c9588e10a97b1a3466b52c18726041408192c09e1722147854fdd87563f720aac62502a926d604e89b49e43221c79054b58ede5492a54c8872a85525e44394b48e4f221439347cd910a1f324efc88313bd329e4758ca6a89f1d8ca2751fb82de47ea8dbc70f236d2d564518b5498e321cc638511d865e52a2783c8871e0d35de3158d76a08b189c8224177a23a05da84cc6312131099627882649cdb229c7364f9f914e3e7aa41c6792afd434e44390d28df31be4aa441818ec6060242ec85d2a9951fe87e94d4864b027c192524f8752493a850c02321414a06228947ea13b176c84e48b5916a4a0291fc071247d43c643990f0a1cb1894872409986ae02627b6c7131ed918564438614a3bb220c8ee4f998dea3e62a40c4512901519e3b394969e0b220c7824e9180e23a42551c6351545048e3198122a44718b491140bd8bc202f27b9c2f51ee53e1e4438f86a883189ca334343866a0d0a9d5c7ed27554f262ee8d90a47315fc91c52478c56491a8ecc5d123b14ece22f9554a71b1584a4150cb8ac2432a88ac607222937764718ddc9fab12ac7ea50fd85ba43f29bdc8a712b14d2e48c891718763db447951ab877a46aa92ecfbb098543363ed873e936b073c36d89b4a07f1ab47f3c1cf0dc13db6404824f0eb136a64038c3a99f3110c40d88c8958f0104139c65f28e230b456a8b1717e230545ff8ba5179e4b3c2ed8887068e0fd4453843b0b362a2c5448a8f1ad2258c4d68e3d13561c443899381124a3fdc7f38f08827b1aac13141218fa61492066cc2b0083048433c888904e6048409e9211008203340b28ac724224f3c67c8da9100a0d5c6218a8b1bda3ef43b492f71eda38049d74fbd900a2efc5ed915b239653ba6d4cbad17662ebc5d594db176933e67b78bb9114e4dea563d3cf158e33ce91093bd1ede20146288beb25922f6c5cf85db1ca22ed443a8cb698a3472c6284ac7a07e2e8a0b2c7db0e7a497439f4041827a09cc0908041242605941dd8c67116622bc1be837b01b60b341168c530f6a02348664165819a048409e8041207a14149088273258a05943548bb3175e4be45d48b5f100a1aac74992248d534f3c1fdc805114e4b146218a8b151a2a446f88ded1cae242c4e183fb157a2cec57f8bc317ee34545fc8ac7069a3a3c7d588830e0e0fdc1fc8da912c50fee40283fa82cb4b149e78c1317722b445898bef26062ff45e68b7125be306c453870703ae166c4418a8b151e385c6b489631c7a3c1430b835306aa1b9435484ef11ea44ea020c121027a484413993cf019a33e43ed873d0e7e134c10994cf0e3e0ca432c8e2715b61ed43dc87ff0b4a41a42998041229601ec5d98baf17522de4355831f244a33040b283a90ed625c4137471fa4224f3ca718cf3100a1c7a679cbad17662ebc97c8ba916be2e4435590928e3f1f6c39e873f042612c490888a71e7e4b14621844715161c7c70b89971ad2478c4438cf316c20fd47124cf9824204f49088273279e03349de8cf9065237ac03d8ba926962de267cd3bd024204f49088273279e33e49b54e0f914e0d1c7de8bc717861aac7074cf9a79e538c8eb9577114e111c79f931f19f21c7a81ec7db085b473c39f432986521f6c973873e86530f0c32c804b1d424844341868518ce22cc4578329044e533c81e8535085a1ee29bdcc1317724c0c5fe8bcd17be10ec6bb4f9f887639547cf937a9b5737c41dd8bc11b6248dc5bf4d978c4a176c6088b9d0e1e221c4b14af19be2475c5e08b9715e23ffc6d58d9717a603cc8dc5377910e3c62993c23725c9478e5ce8b5d01fa26aa7ebd2c526062ff45b892df1b7d3afe60d888329d12b1e5e18bf716ce0e947eb49c397ca2f04a7a8b648a2f2ecc5d792f92ad504f6090813d11b623744668273019a319c45988af0a2e3afc44493050776270ca0093c893870eec993939518862a2c6f689c3158e0dec11993af289a18948f14ac787764c9c9ca8c43151637b44e18e1706fa0dec0638233275e51344418dc693872fac56393251cee08cc02589c2a64f4e546098bb917de306c9818bfd179a308496f88830c4a39547ac8a8b1c2e31c275fc517027a04844578c67019a3afc982c2390e7d3afe28b813d024209cc44488b318ce236c46e88cd1d7e4ddc9e44ebfa72a4b149829327269e111c6218a8b151237c46f68a4f07f62af459d8aff1a2a2fec5e18b6717f2458453b87bf22320d341d28251072603e407a82531d7e162c24d8c3c87f7310c5478e3d151637b46b48df1271a0fec5e3538d8bb61aac4d58acb1e62185c1b985b51b7e4df65b6876329da4582993d2c517d22f945e08b6517da1aac89b9064a60b304c5e68b7125be44dc72a52219a2a31445fc503f97720d1c9d94fbd887639547de871e8a4f2f3421d93048a2f)))) (q (q (q (ReplayFast.packedGroup 6 0x21f443a87070e1e2fcc80a8ce1180248c45f194411ad22a2c80b501591d2194c80a936b183e1df4450839b27da48c45c788cb1be64e8a9b5c3bf196f1e2445045178cf21a845f983570e0e1c3c28b8cb7267650f45458d69180251045f15063995a510228bc6a117e621f443786c10d86194c9b5933b287a448454589970a2e1bd45e883f50c2a2dd41e190628a2f3a8428b536b8e1e0d5c9548275255f1f4c61242758ca623943c188a10ba228ec435873f00220b4c13a823aa5531c1c60f52218f0a55626d9c1311b66482633c8bbca38b2a2c8eb89629b6704c433c8db2a1ab23445df5095878a22826d9c347019a04c436086c30d420d5c9c88db317e630042ed88a712ca27244b38a8928822f8c80a9231202f4fb446550159dfe1e0c7a9c6530ba22abc79fc04d22453bfeaa681ed0782195c707878500a24492653c3bf194e2aba6d9c35727222fcc60085db26fe233499d8db317a2307c453843b1e322834544944111962f8c3ff93670ba24aba6d9c8cd0bb60d1c6d98bd1114e3c644ac8a0d132651045748be31d422e3a6d9c5db068e2f445ba83f526f528ee47287830ba228ea578cbc90c2a2db2233c3312a5904c6066846702623144600887510f604c4383870f15e22fcc43e86a11b6537ae43d88751ea630a26d9cc1726862b6458d92311a833c844604af18d4233946a08e0f15e230026a0cce519c30d5c65bcc1f0eee3382578cce5258a2dd49f68dbf08f7379476c41318e0e21ec43788750d420d5c65b8131175e2ecc5d48bb50c4a11ec5788bb888f754ec5de41319a5e1c3c383886f06ae04c49e78d7900f611ec5fc8bfb18021dfc3ed90cd19e7334c3da447b86ae21bc09893cf00f621d443d8cb70e1e1c1c43e847b1a824c4c7b78cf30efe05949044cf3a79e33cc60d4d4186ae4f3c03d936b0efe1c7c5e58c1129aa522a23dc35710de4f3c03d887510f632dc35090d526263dbc2238eff10f621d46bb8be282631c3c383887b10de21d41ab847b2a763d3c6f58785026111ee1ab8cb7276a01ec3c2847b2626307c670d54f184911ee9da847a996f2eb45e08be517d2543c03d8f3f08764c4c6bb8bd298a34f449088f4e8a4f21a46d988628a2f30045e88b7507ea3742233c0cd0d42119c6288517175e2af457f8be517ee2ff44538805119e221c4608cb715162a342f085df1bf237b472b8c0127a2338c5fc8d150f7a3cb473b8a77106a1c342c290168a2f314467088870a4e2ee45d988cf177a48441a285168a4f33842ed888718a21a841ab8347212a40549e8921119c64d3c3de896312ae2a2c63691c52442233c607852726263502910c6a128b94716443952b18364c4c6a18b8aa02b221c3508357268601ec9898f6f202942561a385db110e4254908934f12c627245458a0d1fae52fc6f45095a68648c4a544ce198a21a845d68bef17d2229c467880511822a2c7ff8bd317e62fbc4028bad114e2fa446788c1151637b46fc835727a248446718c8f17d62fb43de938f0ec61cac73b8e990f120efc8e24c5199ca2ef41ab8ce527221a846288ce11c1e3dbc6009015868e550c5f14e0f878219648624ce199ca2fca628cce50d422fcc1ab93911802305c1a38ad916ae2c6c5ba93ed114e4aa245cc00f00264252233c0cd0d4222e42338baf25f22ee45d68bb317521894578c80516562ab41a28441073a48945458df11ad242dc1c883930c2e094c128941290572ba46708db08a4f1d8c5ec952f288212f44158a0d146e399a233c8b9279e033445c8af1110e0d1c350835726fe01ec29393132a7e3dbc5ea8bfd16762af457f8bf717861da42de88052442229ca1e8e0f18a20fd421d8fdf15162a3454785df02ca265c6f68e571c7a4f6c9eb8759202a0b0c49286e508ce002c4b6553f910e176c70753138cb2012c3c48ef30d9e070c0dc8e969c1f4c4ca1e4527910e0d5c29388051c1d288e00780130022288aa9ccc1b14f22f7a86acc1717a23004a6a8b7495e31a841ab8bc117de4eb4453843b287a3cfc5458a9112162bc284ac01114e5282e4008bec91730334350835711722ebc5de8bad17522364a9d8bb514162d7ca9f8a791755282e5d98bad175e234c84a48b9819a1a841ab834721aa221c50588cd276a55eca9c953f1ede22e45df954389d6229c94248b99ede176ca9d8887068e22e43c28131269e27243998a8909d637345ec48b987ea0d5c6f58cb9117154fea9d8783026255f2a9cd57b110e0d1c2ed953916c2229c4ac89ff1bb554e62ed8887068e0fd4a41937b8c2a4dec4c9548391a62daa505c0cd21aa221c350835700f61e14505937f11b23a84a41537f910e2f449bf8c009417221c1a3835708f654ec03d88d9088e1e14098934f141511ee23d8c16a1ab543c5f9953b17ca2f0435090d52a7237bc2cd553b91b21ddcabc553991b20d5c6478beb00f61e147508bd30262544ca4350d586ae503c86a47279c261c9aa96c78510c554962f284ef0e65546e19a82352355461e4439186958f294c4ab40cd958e19e406652e789a601ca8efc67b210525b64438917123623cc4b680cb06da0dc41d48224a1c314cc8ef8534958f01045f88887177643841ab951b0e0e1c3c60e8c23158e30ac68690cd119a4b9c03d551b808230545f88bbb158e546ca6dc8cf29b534d62e68d34a9c7221ca71551b97fe) (ReplayFast.packedGroup 6 0x1a842ed8fdf2882189c5068a151ad2331c4d48a8b19ee0d3422389c911961c1c38887130ea2206440d8b47161647cc80bc105020630f27efcc4d17c53d5632b912487f703341fd93d1174d0fee4538b97173203344748b9f277a0fec5d18fe5296a2e9c5ca92110ca64dac9a240cd819a48226bcc3a3214d0f763c18c50819b03341ee8d791b07236c6624d799af21c3c6c180410d821ddc6289551184935e66bc8d8380821a845f98c01267650f45458d691be251045e88be30efa559a6bcc0410d821ddc628955f1b55314647286530ba22284882912287bb033433c8c01114e4aa41ee85db00821a84628933b262e3d02628c3dd00821a8447285db262e2f441a6909d13922dd44d0955d1b621e145c743dd8cf22fca066c679174d029606680a5174a31440528bff17e2176c5dd88a7185a03345d283dd1af209949678049182a360c6158ce5207a309c611945d1ca22a2c5f08df11ad237b44d5861709de2d4c56a834d088e36fc9ad8c7b07222dcc5c6839b0096392a6c1cbff17e2176ca4a8f409af3536c60a442d8f0248da1eec0a5019a2e945dd804907ba1c1c3878c1d184640f461543dd974a2ffc5e78049259e2fc42ed88a7185a51c421d859b15122a2c6b48617182a26ac5478e3d124a2a444858e170cbe30ac1ee8cc511de1f9421643dd89de26b45f885db162e2d4c56a8c1d292a3c144e4835506a623cc47c8917129e0fdc7fb83dd056e0a2c23681cf20e534be11b910d08393146383870f183a308c61586a98fb6473c81e859d8e6a1d0a20ec28705060bec12e41b98f7e20046368a5303023d5413940a5814a03342ce83b5083a314443d887500821a84383870f1a5e30045f98c17183e309431286a9268635e49188deb11821df4545910d1da235a42d1927b0d9e07140dc848b15fa36fc9898b748d530ed43e981210eee1cf4367955109a6071493d90f48b3b10746288ba6883b1aa46268bbd189a10749a180410d4230045f98c1715b22d5c614923127da176c31288a7118235dc1328a8b17c635a46f691a11b7e185c082810316ea13bc63a93130eb21dac5c7441d989a2ef46268c01189a010420e86cf0b3a16ac697845d1d124c5c7ef8d829d131ddc47383b510c21f9ca3087f4883b360c4738c4d076a01040e281b9091e107493d8e8918024c5c0208fdf8d42176c60b92330c4a229c80a8fbd9c1e2dd2744c7770fea535a6c1cbf3189b4f449089406908f290c903471f8cb22db2354c0410d422e445cc8b97173a176c1fd8ba3114e201446788c115122e9c9e893bd23ae27221fdcce5174d0296052887b10ea010435080cd0e0e1c3c1fd8baf17222eb45d98ba9176a2edc31286a9177223547288bab0efa40f45de43fb814a1c3c383887d10f621bc43a80410d42033442393cf0e3e31341fd8fdf207a4d5c545937f29c90fee9e78bf918360f946078d7717b60fec9d74c4d80821a845f98c0117a21c1c60f88ed279e305c223887d10f621bc43a862515b22d5c58d943f1bd6099484e8a8b0efa49e45ba839b1d4d1c7e9e7886f00822e9c03d94f317423f7c0b293130e3d211e02086a1108e4cc45f98c0117a221bc3838c1f0eee4ed4387887d10f621d4957901d189a40e45c24c4d888e4ed43128ad916ae2c6c5c7859b04ca0e8c5acd2791515211e5d3953b29e5029606680a517222ebc5d68bb30c4a2ea45958aad25f2010435086a917722354402844111922a2c6b48ded135636fc62a861716be13c4277931318f62de43b587588d534cc45de44fd951635a44d540a5819a13f442393cf00821a8462680a517322f0c5fe88a726ba2a2c6f88db117024dfc68a86a926264bda052c0cd09fa211c02086a11f7a02945e38c13170a4bfc453834d274102967de80cd008213f442390170bb6313422393cf0d4218940528fdf207a4d3c6c1935d1aee09945458a8f1be235a46f68e3d0c7a53ec4d58617283a03cc1b984ef069a4e3c8a583bb0cb244349ce80db01c63a245ac539d86fa051421390869d1333ac744538fa6b62dea8a5cb092581360ea7e8df326b902967de80cd008213f442393cf1a5e1a849d7914b11061d8c9ce80a5271e360c3de93a4a71f52fc8ad4fbd819a010427e8847202e31347de937f877201046978fdf046e443412e827f1eea0dea7dec0cd008213f44239017189a4f3c350914b07f64bdc3b48fbc87f74c4c1fd514b914e4d7475f8a88a02f176c22393cf0d422e745c98fe523ae229ca5d8d770c4a393c5458b9516ba258c989914a989b211c9e780410d4223b45d38c4d202e0eec989865911421df4a25537b96da47166df8de529e9211e02086a1108e4cc4a9d8b992aea4ef445394bb0bb64712423d3b50d42313480b931317a22e3c4238f5ea02f111c9da8c01182e2f8c2ed88a71aed31369628c4d180140561a6951f1b7d36ce3de88629b57538460044fd80821a840668bc1172e543c2cd8a8b17e64cc427e8beb1fbe37c46d589c289fb2f0421d8bef0d42543c8b687190b362a2c7ff8bd30d524c4c6394273a232369c2a140cd826213f409880cd1b661c1c3878c1d184609cc6978c2b0fb633949d24db3826230545dd8bf117fe176c44382731856339461388cf29dd09ce0988bbb06ae09ca670cc4b1ae242dc87386170a2f09448394131819a04c46d992090d821b0c350851718a2)) (q (ReplayFast.packedGroup 6 0x3f943558cab017a28ac49289a2817b13bc2788aa9164e048a013c0052072009c5e48c0f2592455c05e8c1a8307247c48b8a5d11e61f3c1a58f58817b02f45459224817b2fe431285db168e2b248a54027a07200149e793bd014a0f2c0138bc3178e2ac45798b2f179a2d343b185db0d5618940d68b7b043e04045158a671516439446088c910f20b9c3e580bd01a6538c3708a090306119205ec21f0c4a1aac38385db195613bc2788919123e245c4dc8403017a30eca33824b05da290c525892b1a2e3ed447940bd8356069c4d58a11142a31dc05e914085cf18942ed87631a8620d441b8a35147a0b9c18d8d7119aa26aca7181ab06c104063b186250d561c1c2ed8cab09de13c46fc8e171ad237b4a6e8f6929d2538c4d594672052246c61d810111f106b60138bc3000a2f343b19039178e18945a686ab0e0e176c65584ef09e2513c5978ab1279e33e49de80a50796097c0d68a2b14ce2a2c8729065118223245e5887906522d8406881d30a2a20dc3e5891f1372100c6e8451585ce145447b41d383a61b8228ac763044253741608a3f08cb26741b841ad965e2ac4091cd691bda33844d54027a07200149e78123157a2cec57f8bf717fa1c1c3b18805004e16f431891350f921f2c0d68a2b14ce20ec23286b10d5e523464c44659516299c51584650dc906b631884bd0ec61c1c6fc8e17192e0864a4b4027800a048c5fe880520724f3c67c802722b62e02013d3bd0a2a2a2c5338bd517fa20143b18bf70eaa009c96286d50652499c41a402797ee4ef45ea851515161d54357825f14ce28ac4e08bfd100a2bfc59d86db03aa100437385af19622d9c1d58027035932c63c4804b0cb2438236dcbf70d5e1ac45fe8763100a3eac57f8b3b157a326441d88370db61efc3e58ecf06c20ca42218b67075611ba3aad36317f914565fe88050ec62bfc59d8abd1bf225d44cb8ded29ba14545c083a9043e0c7c7b490291fea09bc25b94371232245c48888f3008e0d2c702451597fa37b473b824317aa097c3c4851500960f0c141828505a6319a28acbf715fe2af45b392c51fb9119646484651075048e81c8005279e4ef4052812318b614545458441263d145662d87070bb60f361a28962824714543b187072072176c00293cf277a189474481230eaa1aac4028b21079a28aca0e89a28eab33dc6688d38879b1d8c6fc89751a720f3459183a91df90f366f887630c4a1c1c2ed86ab100a42c465541238e0e40e42ed85150ec618947448005279e4ef409183cd14561aac4028b210192507455a89a2879b18943b187070bb637e44ed8d691bda34e4a508cb1135629dca768e7682471c1c81c85db0a2a1d8c3128e89000a4f3c67c875514563e5419486ab100a2c84a0e89a306e6048c5504317946e331ca7441ad87561d8c41b83170359048e3128123079a3f027caca8b14ce1c1c2ed87630c4a3a24a5f905b0d5641945908acd13451d562828763277a37e46b48d390eaa0ca435589ab100a176c6b486250e0e1d8c6f68cb104be3a243ab8f951e6228b482d4f959bda18947ee937c8eab52fc35587630eaa027c9e38b4a8eab35a43128fc11bda1c1c3b1875709de45842ed8cb11bf234e463d4515a072001496f87070a2a2e2c10f87670eaa510453fd131192d1d561d493cf18264b7c5908625169e2b447ca89c114562a2c09e9235263e232443c8755228614242b38aca8eab1d9c10f83a90c4a176c6a18a7f146a28f451f83ff1ae233544bc899d0c2e3c1470287551232458c95a4f958ece087c3838b4f15a237e46f88ded266a529425b8a408a2b00149e7903918264b7c59086250e0e2d3c56885db277a097c9048a2b151604f4610921925aa472c5ef8617097a469c5068a11146e331c4838729192e40dc28a82c51f29486600293cf25be304c67c83291c0e2dc2194c789065148263128b4f15a2176c8a5cdf11ad243d630b90b189e2298281cc00517ca2fa45f58bef100a1aac3b1870717822cdc55c9225151637c46f68a77294a29862778a41868a11041ce92c0928720042de91a50ed229020d6c1d701a229843708943024604a40d692909fbb385c4a289971fb93a2601b8033006a41e267ccba7000a4d2460b8c0117e62f4456c8b1b16ae48c460f8c2925c2176c31287070ec62c8465589a309e213bc6b48ded2342338663d8e7695a7154c07b49a38e0e18942ed8763195613c45158a671516439467c8ad31246486448b4005814a001446c94c8800b2e9c9da93bd1802305c5f98bd1183e4b844d1887916ae2c6c56c88290009145e1ce8df11ad242dc8738393282a185a002c39d088218942ed8a790a2e28ac54586dd207e33e44648819124627d42e090b113fe312c67080052581145e2ed8e171be235a470990b721ce185c129851693471c1c4d149b5936a1b8208ec11d06d5268e6008c1717e62f4456c8b1b16ae4b84220839d068a46ca34fc09102da19cc2b889a307061a7c1f7819923f63a242ab8019055d3a262a982ab01151bc6329877d11410f7602086c30d820ed4474877707ba2284aa886f10dde3a241998493061621a2744c82708ba3a223a8c0410d421d446268c01088e0d345f99317114e176c7ef501d8c4e2f7a7efcc1f24621c1c8f24751989a2fcc626875118013e661998f992ade12523a8c0410d820f746269317114e) (ReplayFast.packedGroup 6 0x1b6e4db823d05b244fa0c6c089014a001436d82ab1ba241041088e6b04b60c1c184818c9cd743f49724dd1814a001404486db0dd24f3c114944a8dd30aac00a84152236498c1f78167188e42bc9e186e88db702940028d970db639ac1bd8381077647441f783eb054a0aa422d8dd10126022c41280df257a01ca735c4130822152c6e88a6f02de1284339800d16011b6e0528e6b047a26dc16d82d90db539ae05283b90466374453784a127be38fc00686cf1602164c2a584129c7f05bc763867307c6152ca51837c9ba312842a990a928164e948dd4d97882a484c6cb8da391220dea6cbcd3b047a0b6c9e18eca9a7708cc6334d398fce39e2530c06f00da1fe2231c23129850226052800514c202243bb84630462281c644446399f2118c62d4cf980da08e46444c5b882601cc0b3830c8e9b104c887837d0472474418644638fce535a044ca6108c60294002840317e6316c47e874d178e1104584808899c350bc9ad8b5a98b723b41dd875525b529860528005080629843bb812105661f4c706873f046208e42bd949f082601cc9cd845b0b26022c06f91fa94c3001405288fd0806118c2a3949f086a268c530839b01121d345e08bef16fe2d943559265228e26f2044cc5b25fe2dac044931e94c3104c887837d0472528a4d1c3bb1059151e3ee854b28162c049d285470ce605bca0b48fd8efe557a416c413221e0df411c80e300e51d563be8ea68e9b18942ed88ed17a248c49708329151635a403593f516ea1df428ac3bb1d4d100e66284150d5222bc341868518ce473c857910f02de44fc44d8cfb053a4f643a240278e8603bc39f4005804e3004013800508c62f945cc888717862bfc59d8abd014a0f2ca9d840308820d141ce851517f61c3c45191a315162a2454889971be23544527802b12163edc87390e904a6094447c897f12360a5c7d946dba7c64f0c33883ec8d3f1da4876412386923c8a013c005014a048c2018c17014a0014091840317a2009c31280a5000a048c20187ff004e176c5d3923125c21ddc9b38ed105661f4c0908e0d0e7e30e43da91b109b22b6c34f9313068a393c5ba4403aa7614549ca4123800a02940918a8b08062f445e3953b179a41945e585158fb64d02201c123151600142018463014a316c1c24463a76a54ec9e7440382462a2c46981ac86534b8473541ad8d5639aa091c027000a02946f88d691bda048c194840316f61dac0d68bcc88071d845e38515178e18945c988870bb62efc201865907863a84466834526261aac4d586171eb203cc2708bcb08c63a5c090953b0d3e07d2201cbc70bb62d84355806a86532f1c3128b2f15622e4c2ed86ab135648ac30b84e106522dec8148345073e04141268103072211348394329977e1df407980fd16c2118c0d6d53b17a1048e6b480270bb600140d6882902462e7431286ab135648ac30b80f3172a13843be84030ed60ca45bb4403905237b46f8840316ee510c1d1824d10fa429a201c5db1ad22e74355922b172a1df4312861709c226ac079832988c6478a091c1ad10524f3c01385db014a221c091876b0ed2100c62d8b8506521c441e644638786012c32c8e971a7e14cc0fa84d30126175a201c0270246176c3128345073a35a46f886ab214e1d3430b4123804e06b441493cf1be2100c2318b8507524bfc091446396862b146f686d51ad237c42ed83290c4e4224520432996862b140528c5b1be2176c5ec83451482452460b826516d60ca46cb4403804e100c23146d589de4ec210dc90f122e011c10d826e88c7176c3128e17110e33dc6f68df1068a0e747478463049a429a231c3451646118a201c0271ad214540028027035a20a49e7840288e3090c232c0910681118e35584410a2d100e6f68e8f073a0d143bf85db1ad218948278e17110e33dc6f887190bee384c258846508e23c8c04e8fbb0806298c2318cc11a764b0228ac6ab288111c647989cb1e4649742dd8e3f14d91196277849d0ead100e4cb8f771c490ace3bb90248497059c1f841ad800a06b45d1953b174d06b60028027035a304ca9d8c16835b221c6b48df11c2e176c3128cf7035a54ec5a792df21e906b670b88870c4a33dc6b48df10bb62d5c97090f4817b3e9c8d04027800a009c05e8a8b100a2f045f481ad004d02f60028027100a37c4002802710522e5c5e08be91ffe2f4c3be8bf3017a1dac5bf824b10da21c443982b30c464b141e1804b073a429c6d1824301e60d0474b82e7812207d2159c6ab1ad237c446a8b371572185c1328a6084972fa43b58b7f035a2a3c71e8a891ffe2f4c6f888d510520acc125882d15950ace5cb92c506524c045f688a3068a11041ce89c90c1a0e4a125c0a517d21dac5bf81ad1522242c5478e3d1512293c7ff8bd30d5637c44cb88d510522e5c57d8ab90796092c5b2832926022fb445187a3068a11041ce90a72a4a272417581ff21d2179c1598296849723541d581d70dca20cc238846f07fe100422288fc835b1aac91240bd9be22f045cb80bd03572dfc1d48c7302470d1485340bd800a009c7ff8bd317e620a45e08123258a02f2091cded1be22e5c59b8ab906524c04a528a610ead02f65f486ab178223545b281d70dc2289c6609224804f2fbca9d8bf2800b00149e78027164e2bac5548b99172e2e745c98b9f29e62e8c3b185db0c4a))) (q (q (ReplayFast.packedGroup 6 0x98a078c19701e1086e292826328b507f69278c2083e30b7421940a58afa137a006d4d119d900160068005014a339460040a5801a07c45fc8bf717ca00140528bfd1802345446e921119c631342078f2d17f62e643418c6717aa0b5c8f68b81077e49fc750849508a63b120f8c00d000a4f4460041219bea230a07bc74f1b2102264db83e8801b00140448ce517e600140448ce5182e03dc00280a50112003431285db076a102467293170242307c0f88be282430ed4204837d1942383c8e883ef024226da0f8c7070eca34f207bc0050112339400680a507962fcc60b931701ed048667288e706761e141df81fc81ef18942ed88e7174e307c97087070242383c5f193f5097a1d9450692e3227228dc19d87850ffe36cc3944089800a02246269343001a2fcc1da80a508120df46508c1f25c230a49188763113207c407b89b7171e0fa41268435245107c62ed91d116ea311403584351ad2534a090cf4916e902260448121001a001405288dd19c6103c3428c6705ae086c5f48c0f18262c3468994b5077e51fc5ec849508a63a840f8421b800a0294090800d04360e245f58bef17da31cc3b188cf0d564b4a10dc005014a338c63382d70d0a048400693bd0d5610341e088b5086a0e0c467821a87072e8c7a48b7084370f041df86ab0c4a176c1c1821b151635a46f68ef119c23f5a206c62511ba103c7a7848d092a10d422981c903e2086c4678c2111462b445898b4f17461aaca9c83451d424a545c5421b8d5639041c14121800a48440444101868a3c82044d343001a2fcc60b93bd174e307c56c92e116ae2c6c614923101922f8c7a48b75011203dc5c74089820202248a640f7a6264704658400d800a02949e8800d194210241da82310472086c3bb88e7290203dc1868c5b02de1f9c6be873d10c21334047882681ef08e4118812105661f4c07b8a6f1c7e46c210dc00527a202940068e75194208c411c83b508120df410d830d02de4bcc9a18bf3182e2b649708b57185230945c78a6f0bb6189413284030ed6125c63d92d28437151ca51400d800a00349e880a504362fcc60b93910c4a176c9798ba725c230941a2870f12ca259c9fa806b1f79086e3bb93d102420acc3e98e0d0e7e086c8108adb1a72132492c913f236229bc22994a68437239c3bb833b2ad23dfc435400d801a00149e880a52686086c1c48be917de2fb45bf876b0d5631cc969421b800a4f44006821b182d100e774826284374d0c9c886ab0bb62e9c05ecc25068a3d62006c00527a22fcc00293d126861c645d38c1715b24b8458d9231068a350400293d1182e18949188c2916362d5c9708ad9174e176c9a18089001a2e3a044c8750c4a176c1cf824d0ed62c743ac9139195603f40828a431492292c63b84f1198e38f44bc8a8d29c64394894892304360c6c48b400d800a4f449709343014a1dfc00690830fba1034a4c843511922a2c0cc81951c2e35a428d91f527e9003639f82350a8e496403994991ac2059c22991b10aa2003433940058112300404480bd17f61c3cabd8bc317ca02940029331082a100c5fe8bf91a2a1efc441944d08824b948d182131b9502f60448005014a02f460046db9c2e258c2fb8351069e364a07bc4cd2736527a05ed3310d52365c35493310dd1022600280bd26622fcc00280bd266203dc04493170cbe305c7a78c1f0db6189497993b50bb62f4456c92e1163630946e6936704ca3d645458a891c2e35a45278f050c2e1e84277854315db43c44f246db983e189497993b50bb62f4456c92e116ae2c6c6128dcd1eb21f1c3e28a8b15122a3c6b48e3d0c2e249427790f1123506361a888f8817b03dc04493cf017a06340528005082a00543428c67045a42ba0c6d3cf01ee02240c680bda896305c05e86ab270902f64768a8b1ad202f475092da87071aac292418d814a001420a80f7031a05bc89f830d20760b346d188b6831b02940028415279e03dc044818d264a0e0c0b390af136e08f488d82db086a22dc69d88831cd618944488aed018e1aac36d4e6ba79e4f046094d3b98362e1c3b593288db7371c4ff8cc10a4b4e544644383861a0fbc038806d136e14820c6c0a5082a34ec97240f7814a00140c680f706eb0aac75392bb103a00440b683ef25d6104a07bc005031a4cc404480a51d4e3a2407b816f0a4a1b6c0498ecf1da2037c1c1889106ea225468d833d2a6d0e0e7538525012605bc7678ed101be031c96293b5262e443c0388edd0ffe3da47ca40f79d120294002818d1d4e4cc49da8089262e29bc2a98e6b01260e0c07b823d067a1a842c98a0708263b742bd87ff15ca138428087832a6e224457680c71eee3e565e08beb22b62dfa7bbcd730c4a2f1c607915b170935ce2ed8d729d130294002818d1d4e4cc4044931707721e44744816f0a4a024c7678e3f258a3b4497280c7032e3b743ff8bf31ed3371c4ff8cc1065114960b7845b001e0fac87e85249c7f05bc0498ecf1da20de489f85931c7d3b460b780c51db647ea767c0db02120312744c0a5000a0634753933114de3a242ed8bf29d4f207c15492ba9d13154c002818d26620294735809301ee1a842c98413257a15ec3ff8ae509c2140498992c50c2e35a45458329a76a0ca45e84e6b8026116ca5c806f293d37461dc878906810dd60b7841306ea152c0628edb0ce5) (ReplayFast.packedGroup 6 0x35bc209949f10ce480c22d833d1a36022a233cb29157629c4009846689ff3b242b98019002213fc42547fb8d821b0c8d846ed8662175400288e514021bb422d809302da1fec4138ad306ea022c33b87390826346a3fdd2990b9e104c1f791ef05a21ce2376c0050baa2394500955d066219b487d8ec70dde1fec37690f51dbe207483d873901da3a423fdca6910c6104ca4f87fb20f60b6c8574a6b98022fcc60f8be3174e2e3c5358b749bc730045f98c1f23ba2f8a57eca1b157644f453a8a2311722ca4535c5db1545280619885d5000a43ec33683cb1af91bbe57e833c8ddb024c7ee882688cf493c51843318baa001487d88e50f0a558402786ed0d821b0c8d8833108ce0ee445082850dde0c2443444678baa001487d88e50f0a558437686c10d8646c4198804f0cda29ac21a8fcb256e0c0c2338a6905020b6c0398167140129ae87d88e506621e146f1846714d229ac82f83f1055241ea376c0050baa23943c29561009e1bb4198908b077244a4143508b8baa1bb41988091000a23943c29561009e422c7e592b708ce0a0416d8738a1171754376800511ca1e14ab0804f21f60cc43c28de308ce29a48838a6b82ce01cc0f88a6a9bc7024404a830523160fc41f4828102ce09c2376c0050baa23943c2956121f61bb41dc88a12116116c7638de3225308cc39c508b81261ce437b833724811bb600285d511ca1e1487d86ed08b646c433d8739066e3b7c16881f107d11bb62ea800501261bb4413816d0f0a43ec472867b0e720cdc43182d103e20fba6b7c7d90e711bb600285d50dda10d40b688e50f0a558487d8739054a28061f783f3109f30045f98ba721a62dd2376c16d11ca1e14ab090fb03bf3b1c08881c703be417a336c0050baa23943bb86ed0d821b0c427866d21ea35bc5008fcb05fa0c0c69988630fd2411a500d08b02ce47443fa8e9100e6173c5008d32a1170fac1f8841305f234ca6b7c6c30eee239484a86ef1ade3f2c375c2fd10d119b642780050dda1b0c36086a10baa1ddc472955d204219b46b78fcb05fa1bac4344d6fa1f635bc0b38c8904e246326b7c67b20bd19b653a8a231172189c336484f8baa001487d86ed0d861b0447287772ac2013c65591b1109e1a845e8844126e1213e3e98e0c8ddb17543bb800511ca1bb4427809508b619ec39c87f51dbe2bf61658d6e909f00142ea86ed109e43ec57e908b0cee19ec39c8dc5225143d65388a75144622e450d932f1575422e845877721f623948d890952aae059c3fa8c8904e22b6c1f486f72535422e028877721f6239432b955d2aae059c0618dd71912050c1388adb07d23f2c22d82fd0dfe21a257ec0050eee2394ab0804f23620cc4699867b06621ddc3fa807308ce08d48c58280909f0acc3e992031acd1bb63bb800502da555a336c8b90026003c0088a7514462aec51885db09d61db484545d5800a175409880cd07f619b43a88c4d177919b60028131019a0fec1da88e900821b0c36086a127a24354027919719564cdc33686ed109e0bf498e849503d6420a427c48f091a07ac17f82f921061ed2376c45d104a2bf4246466da4f6106c2a587dd05590fee1fd8b908bab00142ea86c10d8619b447486ed0cee19e439c91b106570cac42750d5aa9a0f040f68657224a1dfc0284f55878207b47aa4af583221252458c8e90782545a336c0050cf22bd400286790e72175433d866d116242c615290830f7142b65fe88d117851d3686a8bde801b236c00645d5800a19e457a90f5000a42b433c86770e72450402885d50e9a42c28a0c3bf0efe0cd411a954d009e0a1a3a6c3b5232e1d32858d391174e0d149798c29184a4d9c85850f5800a19e487a8af4a2630d148c350f5800a42b42a3867b0e72420c15293c327c619c46dc50ad800a19e457a80050cf242b487a88b0a25308e429048b1a67630046148be317a222c461250f5800a43d422d91df263943d62a380051d8e5264a4f90ed14de51540b3908304e23cda876c5530e7243f49f150e1a72a230a858c70f18022fcc5f185db0ed211ca458c4eb0ed222c2856c0050cf2024c0b686730cee1ce4883856f036e2d2481c8af4a0834f0c15290fd07dd40e63a082db0e792bd698b8af517e50e169ca838495eb307c8e58af49fff30045f1956316e93f76569816d1d8e51540454ad38122024c5694fc184720e027ded0590e713ed65c78c1f24624fb49c44f95971e09349864f778ece47b27b4cacd161e2d2c62c4f2d95922c2c5a38c589de315fc3fc4ee9974e0d145d38b751da30e847024ecf84ba0a12744cbb3178e36c45c24e6b977a2f446d88b8e9a83084c60f87071a8138fe0b38df5a15a0fba6d9cba717a246545c74d9b8aee365e435886105fe0cf26c9d13711892b3e5df8b6116f62f245c98345159d35f65f98c1f17c612f49714d418eca325a120c2410839349660f8be3184a1d9464b8d251b5d34f669e8bd30c662d8a69ec6310c6e2d92697c5330a6215d42eb4d13a9fa2ee2676cbc91b622e1a671cba916f2456c5da4ce18726280c9fd4cb1a8123d7c9fd88c899571dfc1dc8d2e963b2f042068b96961b00f41a04005911200124a9d1d50ce522c622086e891334e5410d8a8b1bda254a3a7c7bd11624a4a374d3971b7514963df8e70899b0e741d18b76886754cc5d1440d873a366a1c1c6e51a42)) (q (ReplayFast.packedGroup 6 0x92c44a92810cee4962125c8e90ca64dacaa68f3e8373172c3799259065638fc03940a78112001402088b5037209d43f986991d8e19dc92c910707d205b40b380a700e63abca358a6f049646c213ac0050ff60222139cc1f171e3c7c28d41b9800a022402080f18ca623a43be936b0cee496488383dd07d2059c2648adb00e64a0c79b4089800a0104329808911ca1e0c2e888a1037203c4628955d0d8245aa0dcc1b90d8606dc38240f1800a0104044878301e21e0c9bc86c10d8619b413a41b99f961bac22d40f18caa19dca474089800a022407881b904e619e41534273800a00341c282730cee104c3fe806d1a362b4a1c2d1df04e506e607880890372148420a9520837303c404480050cf206e415343758e1e1e8a196c76b1bb10a9e979933b18522f445c78c25070a07c66f7935a8373151ca4f40f18112001402086530cbe1e241dc88a111fa233446d8bf303e210d407882a725e630045ab8b1b183e30a45ba85db0ec603f43148c2521c209943748403151a13bc35d81b8854f09cc153830b05fa0c1c181827f0f7608cc2a587fc854f116c0b690410e7109ce9e1873883e3022400280410ca623f43c483b91142236c5f993170ca623f43c483b91142236c466865f18022b6458d8c1f18522f442ed92310e0e1d8c22081f125e6309487086e915162a2427784f11bf2258c5278aed04e507c633b949e811301040028089086a07c4078867904a907c60448435000a19e40f84255a67630a45e88ba71b662e3c91884cd068a26943b5824d18ee1d6443a812083e330045d38b751db22684663851a81e3194c02583c329d6116c04a81f081130224002867917e64cec9de8c010bb603c47a792f317a22e9c1c281df868a3c5a078c00501e219e40ef82a904aa0fcc1f441f18ca61e2402595610786448c381912483bf001402080f10cf207c434c81df23621b04763824b14de0a9c1f482a10e710a9e1f9825597a21104427424b8b8a13d41e393e683e300140788679049646c436085511d8e07c45378e8b28aa0dd488841f18aa200140208679011213d4572873909624f8c3de93bd183e30a428d870719a2399a078c0890082001433c933b289600143c4804b0df25582044c0050082194c3be808901e2013484a81f1012a1bf489141f181e20224002867900821df40f8825b03be46c43608ec7065907c60028679054d03c6044800500821df40f88091022609540b780c501e237d212ac091012a15cc046825504564cca2b9c4c920721ce2199cbc316c20cc62ed806a83e3010400280890cf21df415381df23621b047638331066608ac53081f10e823a6c26993bf00e50cce6c4833083e329840f84331987e132404741df8cf21b0c0b681de854f092c19891b084971b0c7ee4089800a19e4020877d01120ccc125816f1f79092e2b982a707d20fc4125816703e21cfa2b9cf8109920232199c77d0cf2212c12d91b10d823b1c19686790a8e46c4a4c86c10aa243b487e8ec7282d0cc62a8867b21621ce2196c33106660f7426484d30e760cb404743dda31a1d02199d18d0e7d0cc619887410e7a298413843318992134c047824b0e7e0cb69df87f884972b6c125827082230934402812081131df40028653009655841e188db0112024489286f51d8e04549844089868209741158e9b1eea0a1a020c0050baa23940448131008203341fd86a10d821b0c1da83dd0ea22ebc5d68bab242e2ed431387650e0e3e647ae9138811300142ea80890222328420483b506fa0cc4199804f23a20fbc4db878506590cceaa688b10f0a0142198d55b1941044604485d5000a43ec1e5811108a61144428800511ca1ddc86a804f065a0ccc198866d1dbd0cce45c8a1b14ea288c5948abb01fa18a406883a100860d141268da48223175400290fb011204440488eff06661bb453544ff997255045ed43338666001447287770ae634cc18294748223175400290fb01120f2c08884ff10a31bb46be483f97f22f6ca128b868e0351f460c44ff800a23943bb954d009e0cb48108827066234cc76f92591d6a1fd2088c5d5000a43ec04485730dda01443fd883f0e023b1c0888e8315fa214483d84ff0cee51d2428c5c9164a1ce241fc85d0d863d523fdc677296d1c0636086c315f91bb64728785194e55840274573800a23943bb954d009e0cb42b985cf24b219b48c68f4a8cdb1fa439c457390d20cc619c8738865b23941df8701155d0226002808914020cb4182830b07d219dc209432d800a1754472866d0662280404490fb065a0bf418185731d4e1bb42e788510826411c9f482131e9e2fcc5c7824d1a491bb62ea800521f60224500866d066223941968ea725361ef49b38de28ae729a44318413208e44fc0368ad2865b001429084130b9e0cb2290c3eb07d2059c0b789b7215d0cb64728739053a0cb443390fd07d10dd60b381f081130cc433685d5000a43ec3fd86ed140215cc1ba845b1d8e19dc33d8413011214821bac83f01de024c280882706ea19dc57284130116346c39c4573800a17543368331140243ec3fd86ed0ae6173c2e491b1082605b41f7867b0e7226dc1528dc5215d15ce87d88e50ae6227c22d8ec70dde219c33b867b0e722b4e16d8520913f2394049884b036e1c1433b867b0e72195c44f8dc50a4208b4a44484b82da3ef22b9c3750cee) (ReplayFast.packedGroup 6 0x13dc337410b821200ec944809500761e9c0f083bd0096042c3c48ea1090212249318ece821702fc6154109817e012c08493191de5042601d87a703c2012c1de814701b6326c367812f2646012c1de803b0f4e07840978c9b224a0424085412f84524a74008410b817e012c1de803b028e036c53741098d9e006444486cd0092107495594c6817f02fc01d804b077a051c06d80e7224a12144f987a703c213d4009832f09ee042468f81311115042601d87a700960ef40a380db01ce449424289f303c213d4009832f09ee107c09a88dd111502fe02583bd0076051c06d80e7224a12144f9841f017e01cc11992c6817f13142bb852c80770ef4025812f017e1e043c4804902124a9408591250b56107c242803b09ee32041bd812b046609e4039848b098a09f42b6852c84fb0424086810b017e1e24024812f224a05cc1de804b09f20cbc183827d068608a4039803b098a152480244f9997e117427c840907de0a941558073007613142e15125877a038c87ac1e71dad15b699e84af0ada16642ac50c3984e315c61145aba63202fa084c12f0212039c304857b2775042605f8789025e0ef40258109224a04ac2d54109817e1e2409783bd0212078476b80e3038230ac20f848b04f24b1a725c5fb121317742ed8bf4890b08a420f92c6817f04bc1de804b017e024c08681e11c9645d42428019235d121609783bd017e078476b80e3021a012c0499123083a08cc2bb8072817f121409783bd0096039c06d80e30256242405f90c30a6213dc08a4909803208a488689090022045427c91aca18702fc262927b00e60cd486150eda2c2307a097c12f0cb20ef42d550c39d9e0254048832f050a347c24545ab990230aa242d0c3077a0df42428c810b55435600b8114a1870ef464091f5185516ae7508c2a8b3f167c2d58704989f02c40c28c4ea15f38dc30c509f876a3bba845c77d20bf1934907414b81d20eec32892450295414e19e82f905fa0fa2823c73d1dbe21ac28f8f7ea08323640045031883e237445b502191b622dc7eec68d20e110fe3b4843e855b420c3a1823904620ab42b8807292df31ac653412d825a18820d1c3b1246d06860d181a1072510b61db842c8b7f16fc111896f13f93ef638487bf2596373a7ccc3a516e53dd6009935e9463004c00780111461076e0ed846e86cf25fc4f2836692c30c7c124896108dd3d763848bc89ea7281c857493592ce186a06ac93501a93cfe3f488649e3f12c42fc4e7d9a5a2faa08eccc71a2e04742fb4257901239f2107c20f04ad3bfe36a8c7a9dfb09341364ec7a356082e105825c9d6b31dc6ff4eaf859a0aba753c3ff08d13a6e11b83b706f53a0e18e87c3106d39f61299160803b00dc019801d15fd399e61380a381462e3271fcbf11bc72f8425e8c1c98832fa46208c0e9b8b31dc6944db3864640c26d2cc89046a01ca356c6ad21850f5e1fb8469056e0f5a6ced49d193224641fb84688b3b1f6c2ce90cc9afb47145ad485990b22fba6bacbe517de427c5e94d6f97d22f64a208bf6826b124409a848c9aaf3b142484d53934245c2695c04b1fb133763278cdc9a4b2c9c77e8b229a3733b45da466d8cda2e7a684d0fd24793346954875699731e049364ca7984a3aa46144c8b84ba09fa522c23504fd1e9e1de8a448f4b1e943d341cd839a0d82635cf7b1916432a2b2c5650db919b61f2866c98a301342974481890212148924c4d97c630046958c1e987f2eac5da9487175d2c9611c8fae95fb21fc1ed443f89d603f472d8d531cfa21ec43f85e7100e1d6c635843f18e92bc619b8233050d2bb6027828095a701440a0495397f62f74a128b8882d705ac4a947a590ea1e92567cbe1184e1dbc60e4a6b98522e3c6ec8bd094d30384208406583c20192500c1d508d510469cf8411059a0fba45cc89f224922c68348d2e913f06540f948518e0e0d14903821f2a45213e06e860890972ef45e88c1716ea2e9c6848c008ffb43f416d8d568ff70ee4a5847f98df221fc093475196c22f0c5df86f916f51ce606381248e0728dc2de90528dfb1be4275887b1cb51be6275824d074e03f48bd92068deb321c7c0823b00e21362379cbaf175a4be40358b5e86670ccc5e045478a8e2e7a376c19303e51b2e38486ca8dd715dc2eb46c19be2103226fc57b09bd1aee4db83ee8cf711045e84677973e19b65fc8ed916d9195609f804c8bab12f45ea8ddb16c515ce6ce8be48a8f2fac1398af08a430a943ec87b48a372fcc60b8625180111de5e390e717390fee15083ee87bb0d145d3438591460e121e3c80311461efc38483858f424f94042432b97ca2fa46e68bc084eb2f545ec8bdf20ca2f72139c345173d092e220812083732b3c5e341ad8d5635d40d641318f120f0c8d440f189d64242066d259091d029e47287852ac102264448041800a01040448131019a0fec47483b5189a1bc43a88bbc8113001402086530112029c8628e0f0f0617441da8f530d82478423b80f0814f001404488e90082194c9b580a7194210241da9481251a1bc424a837d136e07b48e883ee814f001404488e90cf20104329936b014e114c22881b923621b042e287050e7207b412587bd27864cb2125c273174d06e6228845311d2194c9e886f126da114422984770b8a46c2053c005011223a402088b5014e1b0436191b10372)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c9c2f186b3106247146b48a13151643ec54d891c99d333a400780110026277c328888914ea1c643378a7100721d94275922115763f141d188511651277e0098011001e394c50c89df0e0e1e1455d8a73097a19bc53889f1005e29bc4448a7509d6537c5098461228e2ca24efcce913bd29fe2ee91fa93bf004c008800f1ca62864539906b01123c9c383876503ca00e44ef8b290772222420e8a75042629fc8a949df81123c9c45280130022003c7298a1914e60d144ef91eea0d7004c008800f20d602244fd506b802600440078e53143229cc44184bd0cde29c40f285dd20d624748fdc5f722ea27fa835c0110026003c55d8a6f21f6284c83592b1165141ae1a6866f14e20e8c0098011001e394c50c858914e5394e28280110026003c3bb8a6f0fca004c6b3873c8cdf00f40098011001e00e466c866f165227cc8d84cd98f0a3362337c3570022004c72980891e4e19bc8fd8a750d664824835913ca41329d451180110026003c53c8a72a3f719bc51180110026003c7298a7301123c9c2ee8abb06ae00e465f91fb14322a8c50d83c10c924c228fdc011002641ae3bb86f48cdf394c0448f270022004c0078a73007e00e45868e0f0d9a286c6e08a750c8a19ba37ec24d073e0d1407e86fd1eeb37948b84e539b0246c2674c8d923612c36329906a83cb07947298a1b161a3dd4007801100264afc4448a750072383c7aa8a230c5624720f2c00f0022004c31192bf03ca222453a8e5314362c347ba803f007229c48fd83bb07862ca455d9209123a18ac35588d314461e0c29884b109aa286467480130022003c4f8802f08c148260078011002607943448a6ea3f7394c50d81e50c46004c008800f007232fc0a48147032229bc34481f29ca72c347ba800f0022004c31192bf111229d401f80390c5e18b4511906b12392c365868a23257e07944448a750c56394c48e4b0d90522c340f292bf0c460044009800f007e00e444a8d2f1ca71a248d84b0d90524afc0f280130022003c8458a1923f62c343c48a71157646c446e89f30cfe3cbc4448b291e4e28c453a8345114a178c7294b0d8026004400792bf03ca422c50c882908be2c3455d920391a251228fdd2bf0c460044009800f007e00e445091f51a5d2c360098011001e00e43c48b0c83cb4afc31180110026003c01f8039197e00f453991fb14ea18943138629123a288c50d906b0036480c0a481e5039207b46e88a7101122aec18f8f2707461acc45288d1088233fc7b3846ea4074afc0088013001e29cc8fd8a750c52286c1dd8b29068a0f0c55d83c114e20e6c01c803f0c46189448e8627144641ac00d80891e4e093484dc6b3213541ae3c1906aa3f7222495f458987ea16228fac8db236147be4448a74a3db19d44fd51e380da0a947f94ee791c23b9a8f0cc171112461a8a6d3b5229a305a42fc4eb224e29da143c65100963a841e188b901260244891885f23fe082e1058286a30f1b4c6008b750c5a4ed48c351df83361a728eacb95177e17b45b1808917ae17743529092a397033c2fd51c1883e1f9447088b6969315ec1c08a070c0e1a5a42ec8892a9a07b442e8f5501262d228dfca8b11953e8e1a691cb238246fc3148b7f1f462fba8dfd1bf16b5472e5c08fa317f947061a68e4f1afa46fe7d18b7083df448c0498ef30e0a06540f748118a7e20443d051bb91d2194c9b551afa1fa066c8d751b5a1fa066c3a191af8af612ac9688072a35743f43a14f799ef22a3a8d4c87b1ca1469e0e18148a33b1ddc8bc51958af61a6a8c6c6a51819462e5e38b6b29ea2eca8c3cb7517a24b84911916b19fd45ee6e68df329e945d66608a9aa2d72a2c6f88d691d5945765458df114053ab67569148a29b2dd45e88bf3181a075c319914b8d4a390454d448597d2310424285f6a28f236420a88b71a22281c0c786baa2832fe44418be4a27f1aac6938cad059144a635982c89ebb516c2208f5c9f970fbc1f481bd1f95449621a83e9203139fe73f890917c9406622393faa00b2c145fa4ed397c612f460f4ecf88822f1273fc9091cfd381e5b38bf71c0e2f0a763cbc103ae2d9273cd19d025134f690e92311181347e82c91b507d51b0667f84410d822a2a64dcbb914ee2ed2625cc4327f6230a482cb9d178e1104206484f9146229460347b7a80201ca367c88506d91ab67b390188b8703f431684e28b57194442745798f92457221fcded1ad237c4317843e8aeb275c6b892468adb1f9495944e989ca13a461e411b868a28d451f8c4b12f226748b8826b02360dba27cc6ad020623e4493843d04920c4c54e90b31235126624c84f2857f325441b870d057e0984a0c44899826300c4528e32890b34f45ec863516d5120646d8383916e105c70843798e2e27221a1d07d060f43f4939427d975e2ecc5c88ed316bd09e6a8d92e6826b01cc6758e78825f00ec32386591115042e6008905181904261de804b1d8e0a1205fc03b0cb230aa01dc03b077a012c0a38c9b224a1e9c06d81e1017e0424085812f04f204d498c91230a6234bc2ba8af100e504d605f931900761e9c02583bd028e036c64d912501ce02fc084810b03c204bc13c803f095a09f4009832f0392448c20e82850b5e08cc1bc8d1f23160c0403981350af223343db8ef71802305c5f986250706309213ec005009246fc89142798c42) (ReplayFast.packedGroup 6 0x4b147038a2719822312539c0ed082a387c11c8e1494e303b400a841519f603047488cba871b3bdc73f92c514e20e345374a7196d63a4c2444a6f97ce2fbc74a88a5100a394a1c6c61b16da2da45b8888322da1c1c452912b100a0e347294a31914a201460440ed9432152420a88af13e235540768e15059a368a076cf53041a0b340768199144722441be40ed81da01cc1be8cbb0af6226c39e4a19944627c450c4a23882a22dc2bf8949002a286c7d280732076030491f4a1b80da333250cc415116e15fc4a48d5505a238540398f530332083465d4549882a0eec83e837b06fa022407180db14260b3403985490afe22da2a4c41507760df4071907d0112036c509837b041a0b3446e8a1901220abc6238a1700e6024c46c8549104a1eca50cc1731bea116c1f54a17811e0234045800c9427105450b49f391b2237446d88cd082a2f1c5588af317922f344f983bb20fa0dec1be80891782084c0638bc511061a942ee88a513f637f45a687070ec623045458a891bf2385c6f68963138e1cbc2fd8e7714ee08048218665096e18942c584f301723c324f9c8dd13e6284c5e24a17a4b6446a4f9c41511ba236c5e388d9179a2d8433f89f29427237446d8bc716c21a944528a1714263c4250bc8dd11b22334a1d4a13951635a42e149f3979223340448bc1178a220c31986a50bba27cc5df8a130dba16bc50b89ff136733044d98cf0942f17dc2fd84b1018e0df4882889b113a14d2509c5dd13f728a451389c7198233c24f9c8831f1e35346644949882a22dc6598ceb0fe2063c5038231061904961da8bbf16c22f0431a83b916f6010c1cd83331786284450a80fd12ee252409280c713e61054016821313f62f348a388d91a6127ee5df87751a0927ce1998a1513522d845e180fd14062ea248ecbab17aa2d8ca088bd28ff3075c31b86e683cb1a942cd403f884a22da01ccea517d500be6a588190b221d7200dc8a92095004e3ed9022802353641c1400fa57e00360f280130022003c017801b111229d400688cf11a2201448e8a7114de02a4518870f007246ec51187691ab629244b3915321b500e655d8011001e004c017801b0ed6003453788cf123a234453880a9146227cc594888914ea00e44ee824d073e3d545258a1b135251b201ec9670c3100360098011001e1fe450c800d165200fc538802f003600e401e880522b6285c6e88ce914451fe63fc891d0022004c0078a6f11b600fc5388cbf001a2ca4220888914ea079401c8d831e4e1acc3078a8b1be235a47568a1b0cae0eec0a3875501ce30c4511466f849a230c0908467951621f48aa400d8ff224748fa803f14e219bc55d83a906ae0d1401f8a7108822aec4448a750ff22474008800f002600bc00d88050ed6093423381212136229c4fd800d14dd19be1ab888914ea00440078013005e006c0f28039197e31ec4028a1314363a841e18a232612277c3374a13807e29c4220888914ea1fe448e81e50026004400780fd1db2269c6f88a6f12ce2a2c4188085188627ec518800d801a284a240c77f0fb612040b24a0f868e497a08dca0f0eb900fe63d87f9123a23a44448a750022003c00981e5007e00e408d954d1142286c1cd83bf076a2aec59480fd0dfa093451191710a6226844d384b1198e259c81b883123da29ca729c8310d663daa08dc76111121fe448e8011001e004c017801b00723d5450d8ce9144646ec3be8abb143246c412683a7015227cc5188b291046221410f811a99d3222453a8011001e004c017801b03ca30c44ef89fb0cfe29ba4efc5e313bd30c64448a750022003c009802f0036079453980890bb630c263dc88914ea0044009800f0ff224743258a730bb6194c511802f003607940448c319e4e277e45286b31ca126ee10f8e188ff300440078013005e006c40288890da6003c0088013005e1fe45118c3114ea1aac0f2803f007226ec4608761151634bc6b4865918f6277a4ddc88914ea1aac61888c1151631ec6f689ba98f7222453a80110026003c2ed85e30cde29ca618c0130022003c4528a6f13f627c633f80889377222453a86d50d561fe4008800f002607944f889bb118209945458d690c3230c463d87589863288c369888914ea00bc0f280110026003c01f80390e0e44f43be8d2f0cb2277e6df8a1a8ff3222453a8011001e004c017801b03ca1da43558805224e356c43a91a8805f22240088013001e277c017866f93f619fc8d8402f8026004400789df005e288c3c18039007e1934586891d0cde29c446985330b5e29d40f287f893bf29d40088013001e00fc01c802f14462c343378a71123a29cc4ef86590c36286a4efc0110026003c01f8039005e288c586891d0f0619bc53881e50a6616bc0448f2711a61fe68c78a9a8c3703f4911915913550bce3c18286805f19bc0098011001e00e44ef88890ff2286c328802f142e029c1e188b8805f277c3fc8a1b0ca2003c0088013111229d4674913d09d61ddc3378a710882093401794df240e284c52589a921ce2ca461884d7134500be126876d074613ac0f280130022003c4f889bb005e21ec43e87130e1e1c448538a31134a269c3e9897718ee259c39f875d0c36422410982f3202d1fe64448e5314e9049e3fc887b024d33a64448a7519d2286c729c9df0cde29c40f280130022003c07e8a6f0cfe)) (q (ReplayFast.packedGroup 6 0x2a3c5488e17132e35a44e38e3d1216410c332941d124a1b74370855f1e2222942208887068a0e743608ca921d23e74543472781121a540768389132a222473f8b9717822fa45f387271d42507c62ecd6915162a6a393cbe5068a4b147278b6485373c344ca838901121a540768c5d1d4222247b78e7f1a0e0a6c5d19535172a42645cc429b9d4222246838dd316662bdc55a8bdf17ae2efc14d8bd4823b221c6638727023a371a6e9c8871ba6391c25e92ad13fe331c6b88a291b1a3d4e5fe8bc311aa37f2723cbf91792306c46a90989ba71dfc53893cf159b0d144438f59180e2b345e58b0f17f630845a5829a9a0f300c5ce8c1317ee2f64443834509d629e43b491b7181e341c6084c5d91123172683c77f1ee5317678689950712022434a80ed1cfe4b140358c5d16ba2d9c5b88b6116d22a8458f8ae3053723541a28a9b114a0a6c790411d8f7a391c08e4727946e331c3934c5d98ba2ff45cc8bc311aa424a62ecc5d1e9254d24e6cd07116d130e4e388871392410c24e815b129e273447c8dd3098531767a48e39172501ae5ce8bf716d6376c62e806a9e4f2e6c5e28c0321262da2786c089132a0e245e093ad1bf62fbc4448e3797a62f9c5f48be51cfe3dbc8558e371b1937ee5f48ea111122d949628be51cfe38e2516ca2d0db9361e9628e3899973024610834519951fe646a85bd0ff126560448dfa918f234422089948713022434a80ed07120efc2078e8511ba15fc93f8697086a065424a830f0676231c5cd8c031bf63024467880514622a3472b869f17ae22247508bf51e922da2463c0890d2a03b41c488dd1d0a15fc207927f086a0efc34b8195092a0cec2ee88c7182622945ce8805068a221c6fd88cb15162a244b1801b0e0e30446598c0e918f02246fd83891b0e022434a80ed11ba3a142bf840f24fe10d41df8697032a125419d88c7151617744528f3511964d343838fe5068a03da463c6330bba385c6b493c91b7e2e8c7f2920b1732229446788c70c8a2a3c5ca8e3d1f1d361e1c485dd01121a5407688dd1d0a15fc207927f086a0efc34b8195092a0cec6c38b7116ba20144678345110e229435288c71eb22a2c5b7896319661c1c5b64d878712022434a88dd1d0a15fc207927f086a0efc34b8195092a0cec75088891ede3bdc6c38a8b1e4e3c3453c8f35914a232c8ab8cb327293c367868bde9e4f2ff4786c8cf1461361e0768d691b0e3c34788cb9528822e62786c5dd068a221c45289629b0f2374383870f24d632cc6c3924717b93bbe34080889da30fac941818f00e53ab61a28ed09d4b4bcca2e4e4b9ad2385c73f8f6f1c96507a749cb7f17d61c1c3b3872a85570aac1f74e2d8e223e2a61bc4db186e022a70fc73f0e7a08e426b80729c0b0b6c11e4dd196e62fc431a8be09b471a945ec4d55981e1a946024cc388a60fa2181d21506060bc6229800e811b02346aa8cc305e2311a6aac41f11c234440ca8cda998722bc1d88cc3046e49ba661c41f22fd023620f83b1115e0234640837b01be08dc6238d1124dd023620f83b106fa02349474a999df22302046c57f011d022e045808c811f0ec4777927b0f6d0236047808d001d0bc6037907105e10a160688635043e0e7c1a28e0519862a62105c7850ca2013c10582849a9b1acc6064c8f8bae2db43148bf887a7323c77c8e7f20320d149628ef707a6175cabd950f2a8e081c6a68af3165e2f1c38391b29a9b4274a4143d39cfe3bdc96285d7191e3be41a283d31d0d2a8e5b38b8117aa2f945518bf88ee330a460f8771171d34c6165833e9a370ed42eb4d0595562a3c71e86b30bc62a244e3900b149e200c08281030cca1b84787854103b21f0c4ad8ffd0f4533a61a68bae999b2f9c5d68be51b6e37cc30741858c1e32b44184003843222140018ab706d6061479a4cbf806600d48b84cbb92fa23d40ac942899631e0469b4c7b8bc611ca1e7c5dd0d660f3a618c38316231a3c67544878d66121a574c3b511d2228253ad55d01ce51149164a718fb629a639e8a238af60e1a50ccbdf16e23a845c54a17963e2c8c5a98ea11665282e3478fa4913b2f145c18ae91809226e4448e7e913337c44b187071a351afe5058bee8baf2fe45e4937b17690e361c68e1500e241fc2eb86bf06f6500416d804d116e223489146bf9c2a01c42eb9105112a448a1c6c38d1c2a038483f80ed0d7e285c931804d045a0dec1da93cf0cfe181c77b8899112222da44cc7bd0fc634ec44c8e2d19624e545458a8d19c637c472b94fd0ec620d235fc38d01d241fc26384f51c2a1afc1bd940105b6013445b888d0a611afe26380ed076a0ee488293cf0a622c443b0889b0b5e22dc7d287bd269e1afca5f8e3118950e3683f80ed06fa0e0433f8609220a385434984c7247e08b444d8a17116205a604981752a5103b620a8a1911b6237446c80ed002a005c5118a71071a0384444837d1976441444d889d00e2182453484db02d222c44f9c09508b50e365118a71086a28644f989f111b2237446d88cd0a920e32539c4bd16c528c64648a3111890e36444838d14e9288e4f880ed002e005450c88d911ba236c2a48415264e29cc0268889144637d41f58abb0fb62234447845b0e7a024c4588d669447286420a80ed0182288a55dc41515760c32594cd4d0bf52aee038806d0d2d29d65fa88a51dee) (ReplayFast.packedGroup 6 0x40f480d8be70a6e3c3627386649dff236c5f488d917de2a5c2da87e111ba2f04466810515722cdc43793bd0efa433439e84c91e162eb421d8e55151622246f88ded17ca2c7477f87589e173c2404485550b4a0a6c98a4f098f72406c14d8ada952f1f8446d8be911ba2f0446c8bef119a21bc436808917ce139c4608a8b151a2a3c6f68e571c7a1d6441d8243061e0c7c5bf81311d722d923f0c8d917a62fbc466808917ce20143b48d211eb504160448be717e62a5c5e9888917ca041446688d911b62fbc7b789de820b3c240448be711122f943598a9717e61f84038887310e221b42b888b71c2204143dc83f3283e2eb48978289141a26b41ec4f09952e2fcc71b93bd1c9315c42bd80129c8f38bc4604a9797e61f84044807100de21b409a8beb277a03b48189021175a2f045f48a971112543c8a08ef7281e3a1c8bd8a8b16ca37c432c83bb1b6222845bf88d900962fbc61a84e1255646b254bc7e120422fa40768bad206214142ae87610f121e0c5f793ad17822dfc18f8ab9166e31cca078db107462a5c4d28df107ee0fe44bb89c1123209b493291629c6f01445e98b7f01122f9c439887110de22245f28c7309d61acc37c920716ca292452583bb12ce26a48a9861f283e188c079814903da35e45e04dd3a48e2fa2697c6a50cca440454c4d2190de356c6f790509a0f21bc1c24935926a259267bc73d0e7e406c56d8c639faa16943da4af3903a207c00749f38ece246c7e1908c826b1df409a48078ec6201ca4d8834933f2dc45fe80fd0c520612420c09313e511561cf899e837b1f4c3ea87bd103e1eb440e8841108a003c0de81b721fa2bcc63183ef08a9318e5d38c1f036e10d424a839b133e2e3c1df8c2a933f0d146a1899f18d12bce1f78455092a0ed46154acd98f237fa518c34d20da3bd24fdc7b50b4a1ee24f3c1df19fd265644492c4918f15ec30447c98d22495a34ac6510776039c0a341f58cb2012c3c493091d2e005c0fa80930a0634ba2b2c707096e12fc0128ded0bba229473b880514ee258ca4888c104022a2454689c7149e395c821866520b602e42c588f912fe27942a287bf1d3232146c28c8c8a0f1d8c7de91c90f92151215fc76329ba1f2c15f44e791b61a945f444c39fba282a244c619272a32ba1c4c0ed18190a6e4448104840f2f7c6648c1a820b022434a820711662364466838901da3bdc73f8105258a0b9c2448bc117d22f9c14d8b6489133bdc79384c317ee2dac6ed89ff19821222261c4c31786424c5b344c3914a221c1e584c315162a245478e171ad2271c71e8ddb19ee384ca718de7003a185c8218b7116c22a942b285071e16139c0918f58898741445a69093100a2dc2173d2c51cfe2d745ce8b9b17260a6e0eb89fb0dc104160448e7f0d2a081c77b88d9119a0e240768105172e2e8c5ce8b9b17262e64312829b1fca414214dca8b151e35a471e8619210a1b8407991b9172909065fa84c304822f52082c105011239fc34a820711b223341c483cb05ce0a6c3ca8e7f1dee2b32393c3ef07d206f422d46eb8dd6448a173c3c31dee2f045f38bef17ca0e7445483451c6e426c36087890096196412180f302920b9c1a042419a423d4a0c8c80520a104161e180891cfe1a541038ef7115e2364466838901da04145e08be917ce2fbc5f28bed114a2a6c3608a89151e03cc4e38e3d0cca421429b8bd32222532c3c4804b0cb23a5c1208147032204d2273c8a50c4a2c844438a8b15122a3c70b8d69138e38f46f38e13154a410c33290e50c3504161e580890712081c466869511b239fc14d88871dee04145608b3f178a2fd4312844109ce331c6f3872715162a3c6f88d691c7a185c55286dd0b0a2902393c4411461139e5448a30820b0f2c0448389040e233434a88d91cfe0a6c08b8ef7020a28345148a890986189430c86e101e6072474b8a9b1c922f32261ca9b178504161a2888701121a541038e7f1dee23644668389138e041455e8aff17fa2f0c1ce88a50d82272482186651bee02d40d28107094a080c7b14105938e331c1a283cb01120e2410388cd0d2a236473f829b110e3bdc45988af01da189467b8de71c26538c25884e715e62f2c45290430cca053429b85610f664f8c15587ff18c6394c5e48105097a130a273c3cb01120e2410388cd0d2a236473f829b1dee22941ce8cc70c4a538c70988871bce33dc4e383451392410c332849d0ac2186c5158df11ad242dc65f861702b6130c27389e68c3740fc36e815b0b06279a14dc8871dee2c1c5628c03178e22946098bf70d820d141ce909b118e11048958cff020a040c101899315123edc4e390430cca056c2528f08840f022434a80ed132a0a6c3c288891cfe1c9c1038c03173a2fdc443834500d63a845ec8d6f14f22834607801b14e23042103c727071226544448d0701121a540768dd31cfe081c5cc8b672af6424a103c0890d2a03b4103861b16b9081e044869501da4ecc96283cb110e0d147a4820716d22b8c1a2888711a6229454d8a7f16421b045458a891e4212dc0818d691e55374e5e18b931e922d82683c72701121a540768389132a0a6c4448e7f0f0a0f2c7508f6f1a0e2f0c5df8b93178a454c443834514f2283400d8bc914e22f2a683c8d3150e2e6c5eb8bf5110e0d1453c8f59180a29c46034a8791a6229454d8a8b1512))) (q (q (ReplayFast.packedGroup 6 0x1cde01c88830d52303c5ed8631262e4ef460e80ed176a4cc4438886f10da22246aa9141088e35146bb8a1111a631dc5e48aaf107d1aa698b92b127790fde1fb8c2b27221ddc354873711ca222437885d10ca655741da910503dd1cde3549391185602246068873182e1cdc4448e0f11fa30045ba8b8f01fa170c1d3824d16311cde5e88c170d524e446158089181a1ddc8a68a9b151623f46f88d39134639aa354cc2b17c61aa446688e511ce305c5e88c2b10e221b422088891aee3002354c03917c64e4461580890eee21cc437864516ea013c6558b8f0df23ea2322c8892aba300447e8ef7288213ac5c78417a84e28421fbc3f7082d139e7b888b6882f00e44438ba50eee23643f288b7082e535c66b44178fca236445b877709ce43ec20b92570536366a273c7e511b21ddc705838687ef1f941fb877720821cf21fbc645046208dc5c684e70d52470495882130fca1cf40248bcf28e20fda354d1c12562305415688cd0d51139e3f291c10c8a00244668237171a4ac43548c1487ef00e4611880f182a2c5c56a8b53110621cc438886f10da302c3528263151226b44e38665208614f42a0853f029a2aec5dd843b1b0a05640ab83d91f120fdc49784e68d532f3c439886d28a209341d190a7024237c44078a8b18462a6c3548c0a8c8b19143f287790e7d19163f286450ade1cfc3f286452082002446691c1179e4ac460a8b1715aa2d4c439887110da01245968c0b1692308c35283f3082a098c5dd8a8908763a8a322c7e50e85101e48c9009123e26e4439886d080e0f6c0ab86448d7f21bc43687c3051e1e8a322c87310da245c48f8f4d124626e4149840707b1115e87b886f0eae21c443686670cca36140ab81590b16150422b4643916e33ac39b8a068ae708e470844e782a63cec030854114be1f4468344578f461f0c9a542ad92921f6c659800903360ab2195cb11116d09ee06f808a83571fc498240fba3a20df201ccbf101f62fb4044803903562fbc13d832b17d22dfc3b588891dee31cc46792d286572fcc1958a7b27790cae0d580fb17e623a41da832b0de249ba195c0391c6d09ee5f881ab17de00e45bf80fb17da21cc5e0935b149626a45bf8c731af106ae5f9827b007206ac19583b5218a38da195c27b035600e4639888917ca2dfc0448be701f621cc9de8b970eee1f941cf91791d0a15cc897832a83572f044448be5007202245f380fb08ae2e5c0d584410655115e5e0803916fe0e8c639888917ca02245f380fb10e603b45d6940f1b2a0cae6f88a8b10da544c35988ca84f7222443780fb17da02245f3862317ca00e45bf827b17a61db443884eb090d09ee01c808917ce194c32c864517d22d947388b7e807302245f380fb10e221b413d9317277a0ee407680390f0a23644509513111244bc9588be51dee2fa44658a8b1ad2507c2e18a84807309ec9de83b917d64c5c04480fb17de0cac01c876309ce190c3118457111219645378be48c8703ec35f827b262e4ef40768bad06560ee42738c43151637b45f58bef0ec6228444487890f19139e5f788d124de2f0222bcbd301f61afc5f7808917ce2fb46908be50c862fa442c86a51cc10cae5f58bef01f61afc98b93bd01da2eb40448be717da2ae459b8afb10e221b446688dd09ce50f454489c7149e3614642427b8efe23f49c8832b08ae1f9446c827b06760efc8628dbd208d09ee19588fd2722115c46c8ea111121f943bf808917ce2f0466686530ba21bc4435827b03dd33365b28be510e649dc5f4445791fa4e445cb832b17de115c5e08e7d073a1dfc46d8c312ac211044688ccc9cfb23f49c8832b08ae2f045cb808917ce21b49d68e7d07861d5444481f509ce03cc3604e7d91fa4e44195845717d22f040448be716ca3d6c439927688af2fbc04483bf11ba36f4444875517d24b145f288cf14dd0cae47e8b9727222f4c1958b6507422d945e9808917ce03ec439887111122f9435984eb2a32481422b8e4f0fca44bc7428bc0865723f49c8877f01122f9c07d83c311122f94a89832b1142233446c8d210ed22fba195c77f11122f940448be711fa4e4427586b301f62fb4438886f10da188c44786570c2e121c6b4876915162fbc19587e50676411a05dc0bb118533364448e950112333207dc0fb17e539c663983a716ca21cc5f285731bca170a6c3c3bb24f91f863e98f4a820b123c24a82fd067d03ee07d810508724ef483888b70faa484c7d28a0b0fc133ce1dc837c8fc306649de8a97275a1f8254bc3b516a11f865e0888917d22f9c9de887117ca1a8c1be83bb1b0e2d9221cc7db1966066c03982d9236a3cda07dc8d917de20143f088db17d223745e088d917de233455c8b3715f621bc54b87bd188e1f6c0bc8beb277a03b45d68e5515162a345488ded1cae39c40448b7f17ce39dc3b1880709ce090c41b8fab11120c3c64c8be50262073c21c80fb16c92a5e0448a970ec21f8446d88cd020a21b45f384e7118239f49de90cd0e7a3c242648fd51e1602542d28cf29cfb2a244e388d917de3c9c3b18bea952f236c5f488dd178223645f788cd15722cdc57d887110de21b454b85b50b763bfc0768bad1caa2a2c5448a8d1bda271c72b8f2717d6022473e8be709ce402c3338f0d02b2055c24f8c9920564d2a786c87110da3c32793c0ed0fc221c4436877d219a) (ReplayFast.packedGroup 6 0x6ac7d78761100a0f945dd82f7171a115e3c084d9002e4b1a1f2d3e323c616947ea42f787ee0c7c01c811915aa2d4c441887310da10ec3548a89151a26b472b8dd91076159c3e78a5d123e0fe40a983da849f046401c8c2b110e2e94a4a88b30559046608c9317277a093c17b88db082d0bde08c8039110628cc5e4892f17b64ef498b80ed176a0fdc60788d5011230146aa81e515162a3c6f88d691c7a0bdc5b6865919da1e24444804b228218948948e9d23a50bde44186330f19093e08c931705ee236c12742f787ee046401c888314662f24468892f17b64ef4414824f0ca634ec1dc8cb6849f046401c8883181e0fdc4148fcf277a4c5c0768bb5183228cc5e486a91512293c35f89c7151637b454883e511a22d1c5858ac910e221b40448c051aaa43dc55d900b1b0a199c48b85410a7e115c1ba81571e76248c417824f05ed273621389cc946704649de931714662a5e46e8a85883e2a5c7d24a3382324ef498b88dd076a0fdc414926e925f046401c8883277a4c5c1fb8829125e23345198bc9076a233c60780a924dd28ce1fb88d1125f00e408c88892282189c44183f70112277c6024417941643f481042e79ef2166a08cc889082e4e441fb8039110e2e644978b5d0c522a145bb8d21173a349c08c8439119a23745c9831f03ae28cc485808924ca2b7c21d83f305ce2e42519ca330dc1046601c8887082e34845ce8d271a0a2e844978a85009a2e645ae862907ee21c4467906509fa2a2c5478e171ad238f430b84e101122e6c8e98f8f0dc216bca9881191e3e14ba693c6ab1731341601c8887082e2e644978b5d0c520fdc414887110de3412690c417272200e44438b991a4200e4443841710e22e644978b5d0c522a145bb939111b630c459e8b909a0b1df48684b3d81fa0e9c6df8de514052a1601c8887082e2e644978b5d0c524e441fb882910e221b43bf8b3d14e234146188b911fc6111c5428d218d6619e45cd4d058072221c20b8b99125e2d7459e80fd27221dfc5388ba107ee2e7427ec4fd20c92cf601c8887082e2e644978b5d0c524e441fb882910da233446e88db17262e740eb86ab1fca3904460492f882e4e4401c8887125e2ddc3bf8ccd167a2e72666c8db2ac12cf601c8887173202245cd86b307ee20a47f283c3272221c443686d30c4a233c7298e5101e654c40fa88dd1d4110e67248438925f0fdc20b8039110e2e6449795310eea20a443780891fca0f3c5cd492f882e1df412f83f70ed600e4443808917360fdc414886f10da3f94359944318ee2a344609225119e2e4caa68b9c882f0fdc414886f125e105c47e8b8f167a0eec3aa8889119a300404492310ed63034a1a9050967b22244978b7518022cf401c892f17a218a443988711c9e1acc647c08918192cf64978b75082e0ed459e88e90de12cf64978039180218a41fb882910da4d0c0449231181a191607e8e52882f00e449788891802105c5f1887310de022459e864516ea013c37c8cab171d2cf601c8089181a189c1fb88cd13bd2c663519098882f00e4497877f171e2f8c43788891802189c2758417007202248948c0c925f22244974b1181c63fea582d1010ccd2bd63528938957721c443686a526ae4404332492f925e2aec1dd841f06fa038c675903094df1df45374abb81da406428a83f710524f3c01c886d01124c7c77b8a8b151e37c46b48e3d15761df43bf8d6f1bfa18f255dc51507ee20a49e7886d01da406498f8a8b1bda37c40448ef7125e2aec5378165272a23f41fb8829007221bc990863d22723fc255dcf6f14df06ac09a84271b0d24be49783f701da14545378abb0d5621c44368829279e40646938a8b1ad21bcc19988fd0e6d2aee80c8829279e21b48c58df115164c7a537c92f0a2a4b1407683f7105221c443688dd27a20ab477b8a6f1f8e2dac5d98447150b32bc6df4a6f9dee117c96283f7105200e4467943115162a245478d69138e38f400e89ab0de650741b98b05119e21c44368dbf285e3614682492f8a2a03b41fb8039110e21c44368aff16762af45fb8baf119e24bc22f88dd27a20ab459e8ef717f6373c40189b9951226b44e38a4f2016199435f90f70a7e101a497c0ed175e111c1fb851517ee233c962882910da022498f8ef7151e38f4703485991aa38e239bcb091f451aa64688e548a2b236c810832b084e33aa1fbc0391106221c43883f7184e2e8c60d8c2901da2ee428a8c131b06236c60482ad11122ff435986a92aba2dc431491c514f62f32354cbfd0ec21df480e92d88a2b0fdc613851501121a94604451587ee00e46138887174630a428a8b710c6603b45dc88830112302439b86a91ad2107c46e8a8b088e3cd239bc6d311123f5a354d3cd179a44dc2cd451587ee00e461488871746309c0768bb91106306c28a88cd11ba2f342cd8a8b1be223f468945158072221c1fb8ba3184e0eec3698c291106306c43882ad11121d547b788fd26424b621fbc03911060fdc60e9317277a4cc446c86a9181e1cdc3c1888922823ca442c851516d921664418c1d01da2ed49988c0510e221b408b85c3191e35a442c8a8b25da37a242dc41f1a22214c57a837c90b31f54818478d90da2f241f288d31b251cde39b803911062f6c3548c0f262e4ef460e80ed176a21c44368889112e450432d885b088e35dc81888d31791)) (q (ReplayFast.packedGroup 6 0x54744c141699e9e00e41e2814301e604540e0910723ae40649a7889912ca2a2c4b388cb101e4f82004c98511b222dc0cd888902d200242bd807319ae495c16782d905aa475c80c886b10c63b7c3ff81710cfe180c34486071dee3f5417d88a12ae61ee41cd8523269e209c465828101222a2c1e281f31be23f640798ce082e315ec26f80410ba21a5a0b4c8d9116e066c17980710aba15c40b8868d0d061a442bb886105fe11fc81880ed1b2e0ee4450862302d21bb40fb8093026e209c80d837e82d3222407688d90d063be43468ef7206240643ff88cb15161a4401c8e7f130a05a46748f1317f105a66b48e17077203b4818869100721a0c73f868d1dee15c445b819b0c32363430b80f309c23c540b480c71b8e543c5e98dfb178105a617f837f203608a413b8827011605040b4447f91b221843ff88891cfe3bdc1f989850cda3a1423f833b0906228477c86f7173e2e1c5da839f049a111c9b78ef48def188c8eb803911121c1c4b28959139233544b389931512232c897951d0bf6007401284b7018e1bdc5cc8b8116762ebc1cf8fb91c263faa37bc62311120b2430c84e101e6196c7078c508cb72b4c32d466d8336365c14d842885e7222446c88b703360fcc4c2807320e2335c92b82cf05b20b5480c91d710d6218c76f87ff05e61a2433c86f70ba200e473f88a107363be417d866d11322a2c46589b90e0e22044e489a9148618f4a43942293732d046024899a3ae2262336c0a715d90bee17d825d104e006472c42f391b2218c3ff91d7203222244c2957313721a5c77b864d114218241cd80c71df2232c54589971be227a4179866d0d9e2d745c99149173127a68eb8c6916ee1b3c5c349b98cfe00124c2c7e50eee2364534498380722eb45f29301202924be01c8b6516de1c3ca8e46bf96ba2e4c5cd8b9117321acc8e242fb86120bec431459d91a22d52060c415005a0fbc060818b142516362c68297130627a404186b72719101e3bc8d3887cb15fc87e8ed086cb384421091fc849f0d942fe41198e262724100875a81df29cc5b24039823230ac1f2949501de1fbc3a18119292a30ac4c28039110e2e9435f841f07ca093c39a8b4881df04646158039110e2e9435f841f07ca093ca4a938306f60ecc8e883f7137203ba1fbd0110b3a2d22077c039110e04645d283e518565254611892f130a1afc22f8039110e04645d28c2b292a0fdc4018407181603bc681498580720464a4a8c2b110e2e941f2898493732b5c4a449858e7e24be5038cea90b3200c736482f887607947b390328f1b2d243a1474f81b6460a35fc1191856525435f8ceb0232525401c8887174a0fdc615824f07ca20a43a188ef00111afe08c8039110e2e941f28a068ae71a8c42c4267874610dc18f8a2712e226f48e9903f0b6a16ec6ce89111876011c124826687cb0fdc40283f7023200e41278c15119e0f944438ba518565254438886d0ae6308c3ed91cf2036302c29b8d2e8ae704641f28bbb0ae600e408c824f182a2c5c56a8b53110e2e94615949507ee20a4439887110de21b45e788ef08761aa46628a89181626b44e38a4f0d4a36143d18e2107b115ce08c803907ca221c5d29495047230ac22f840718ce302a22bc24d0241073637081cd0db9101e1fb81190072093c60a88cf17762c5c56a8b53110e21c4436865f0d4a26e454c43e58232525401c8887174a08c411c824f182a30ac1fb882910e221bc4368949082a0f943ed87ef2076308c62d8821029a302c1be88ef08f21a94401874f0cce261452a43e5823200e44438ba5292a30ac4a483f7049e0f9441488ee87cb21bc01c8119292a30ac4438ba5049e252411c8c671816233420a8237171a08c460a886d0d4a0f9467d830d086a11e4462837d151606646f680730af615c439e87b30ec21ffc6ff43e5823200e41278c151856221c5d28c6718161a94a4a8949119a0fdc438886d029a063c3338073138e15c454488c11b9e1ffc17bc7b31845093e08c80391856221c5d2949505ee2eec4a488e3179e233420a83f7049e308c4018ad516a6101c33c8e1118160ad411c81ab0e860e041bd839b07ca2e3418f845715122a44527890b21ee514423490b30809115e01c888702322e9461582f7177652544a488e3119a093c61183f728a241ba203c1191856525401c8887174a0bdc5dd88af12910bde17b80390232221c5d28c2b292a101c2b98742880f1e3422380390232221c5d29495046e2e346158ceb02f21fbc83887bd105e0fdc08c824f1846200c3698ad516a621bc837838515122a344d68a4f1cae1afc2038dd9063e1dd422b8838880f046401c824f1846221c6159495162e2b545a98bcf11c63434605853f0a7a101a3c6c119292a0bdc3a08039023252546158887174a111c3f790710092302c3c6882f919a0caa3c6c1191856525467587bd07ee093c611880310de468c1c28a8902f204641278c230a7a14fc2a083f710062c5c56a8b5310e221bc43689c7149e1afc3d18917052a0a4c79d89230d6e199a17bc11918560bdc70844578abe160c82443e58f020edc88a42f78072221c08c8ba5185652540d58425047201b403883f7049e308c4018a7b179e1aa45458df108ae36c45c6424f807204644438ba5185652541fb87950fb60ab405488cd179e093c33c868f1c221a3460582b50472) (ReplayFast.packedGroup 6 0xf2c4f88e7f0072049408b87850ec2261441483d315ee2ad45ed8b9517aa2df45998bbf068a0e7c12684610e0e12fc08e89991326266c636897718ee256466a8d43153a45843cb94e30a11047625f821f21d63edc1b7811d019625cc4f943d3837200243c190fb1ede00e43c28761130a0f4c5648b0b168e2e7c1398b8717f22f24935839f09d628345088a151ae6331c68b890718ee26a4069904521d620fc840891a87a706e4004878321f63dbc1e589f11cfe00e43c28761097a4ab44ff8a051ae2241c00e94a11b1a3c442308b80878b22b40fb41b9a03227c473f80090f061e144c28ef9037207dc1898627078a2e1c5da8bc924d637946d843c5930a00243c289f11cfe3be4189878303ee06e401c83c516ee2e445c994f3074626c21e2c62701e10c4e5fc8baf17322f0c5078b8083ef2f6c5ca8bab16fa283c5df41b997d62eb45bf8b97141e2f02092c0090f0a1e0c4c281b908ea406477c868908fe04940fb8a8b1be2462c315863c83ef11d477c88d91afe232c0fb87ff218d04961e283d3110a049477c831308fe43745b491c5178906e673f8285067a12141e590fb1ede06e45e98b6516fe1bf45cb41b983722a1c0354485867a1214a3c8e8c890b121448e8bbe890b175c8eb833d090a2d745b28b5f16b62d84aa38588890b475c2eb87070df21d446be8b7888eb23643e48d7e862743741e9901906262d845e38b9316f62f0c1d684748627437445391d708fe0c4c2f1807b1c9e520a23fd019175e2fdc5b3957b17322f0c3568cfe88eb178c1a68b3d15422b8c58f8b6316c21dcca418a9b15162a3c54889751be235a471e890b072649448448e1b1f0613e21e9cbf90bae178c60243c596ee2e6c5cc8b9116ba178c59e431390e23bdc4428b77164e2bac5548b9b17322e745c88b932aea2d745ca94bb105e010c3b98a8b15122a3c189831913b635a44e38e3d200e453c8058f8318b10496092807b175e178c5d84125aaf6178c0928c02850b30145eb8b8317362da41428be6867b2a8c5cc42f3976e2e2459e8b6e855f024c048882684ef2f1421d8bb082d32e245be92f5170104964698bc4818b031404540a597222ebc5da8bb317622eac35180f0801302940048d1103321fb470a8c67130a1f546b690fd1112049419d829b203205c473f8039130a33cc7a78276824b261400487d50fda35b463388891dee385473f80a510ae21146888199032a063c87e87eb0f7a23640b4837d220a0ed444b833d012a448c09241699e9e3bdc73f803905e60f1445082af073605c40b489c912ae25947b7953d09fe51dc4b989a1141a31b466a8cbf1eae1cac6929507283d0f161e28ef71e9e39fc01c884f1392290c1e98b9f17422ddc3b389dc87a700e44e48a0d0c460f4c6078beb24d603dc38f43d38072255c63683d328de3a4a1e9c96519aa255c63686231bb6547425e8d4316b619645be43c597322f945c08bf91eee2fea157cf4f0d923bdc73f8039220e414c6fa83ef08ea114c15788a1001e005400c8623022a156c32d85ad0cb21384427873307890bce8eb90531bea0fac1f7843508ea114c14482af1142005408a865b0cb20bcc5d08c1117f62dbc7a48bec878b00e45cc8be517ee2d9c7e680f686232e5c8978beb08aa2dfa17fcf4f00724794a3b951d097a5452114c84f09fe3d3c01c89c912ca2a2466a848504524bb46aa88ca845300e44ab8c6d0e5608a4a3742fb975629f45d642b1aaf6381a114c2b117422ddc5cd822917290ac61588b8916b61c2407b42b1843e0c445b48b6f16c608a638487731ec905c693a8bb7115a301a052c0091a2206643f68e1518ce26143ea8d6d21fa1fac3de88891dee39fc05281711436361c1be8cf3024a0064026889709ba41d20b8c8d9014a21a43ff80090fda385463388891cfe26143ea8d6d1dee34440cc8195031e43f43f587bd02e20ac41148169012a16a41f583ef10820abc24a8019112e137429542b1911239fc7a7803905f6209c18583051bea1244892934f04ef475c17f41719cfe3bdc4c28f4f0072236414d8171269e475c7b7896312ca2a2c4b388cb088e3152052c0090fda385463388891cfe26143ea8d6d1dee3d3c01c8d11033206540c790fd0fd61ef446c80a504ee174c04a812505f60a6c9a791d725d20ac44b18491224a2a2c0fb42fb911239fc7a7803905f612541e242fb911239fc77b8f4f00720bec1e083c59082441c9a791d720320bfe78b81f685f70e6c44483c50e02124421a92e907de0a24179c8a3101e232c9f28374824b3dbc0768d8706fa33cc7468d1b024a29f448e427780121fb470a8c67111239fc4c287d51ada3bdc7a78d110332063c87e87bd11b2171c0b882291436361c1be8019009a225c28185308453222473f8ef7007205a41f583ef1bea10d4144800f08a6213c7a781f715162a244b18a4f068a2e8490087a283ef222477b88cb101e2f2c6088a9b180d05a67a78039269e475c4b1896511022a2c4b389a902d2383c80c8e89119623144698fac82d34d3c962816883e7111c9ba417180720a6c750934f258a33cc8eb896312ca2a2c4b381698de6111c9ba942e814b222473f8d6d1dee3d3c0cc8195031e43f425880a51a8e147c2e38523002e00644508a1b02e205a414d9221258a0f4c35f4171807212447078303258a0fbc8eb934f125e)))) (q (q (q (ReplayFast.packedGroup 6 0x3f14078847513e21d8446c82290d6604720b4c6b31705011e077804713e200243c18785130a2fac5e98be716fe2f043838f5b09d6481ca6f8a49175a259c87d8dd281df011c17d89f100121e0c3c289851112360401c8beb17a62f9c5bf8be50e0e13ac9038a431492259c9238be921f602a495891d708fd029605288d924c20294076804700121e0c3c2898517d62f4c5bf8b65175a1c1c1a686f91eb5029602380090f061e143b080a501de11d45e98b7f16ca2e5ca378c73075a010c1a28d0f11123a52077d1d7014a011c17d89f100121e0c3c287610e0e03bc01c8bd317ce2dfc5b28b97175a51bc63983ad008622b463f40ef80121e0c44480a50e0e475c17d89f10f0a03bc5c18b7d17022ddc5ad8b7909d618bc07e8885115a24d2077c0090f062224052870723ae0bec4f8824d01de2f5c5ea8bab172a2d8c07e88ad110a0e7c836839481df2224052870723ae03bc5ae86f9173103be00487831112029438391d705f627c43c28761110a087c1cf80ef16d22d7c4568a0f1b021d42077c24d00861be41358baf114e25e444040a580121e0c3c28985173e2e1c5ed8b6d11121bf45fc404785f627c400487830f0a1d844c285ed0072011c13780a521f602a48eb847f148603bc14288890bda0cf40b494790d66277417940ef814a011c46c81ed07820d92052c26f0012011c2f6803905f627c43c188d9037203bc44483c11dee3dbc0fb8e8523ae3be40529347172903be0dc826f008e17b417d80090f06265407791d7068a3a148f58b9481df06e438380ee837309bc4f889851aaa06e2077c98500121e0c17d826f0f0a17b44f88285114a265401c89652a3a335462080ef0d4a06e2137c009008e236418840ef8bda12f40778bd727922e520fbc7eb10a6335c62f849480cf10dc51840478bda27c4004878304ee2efc5eb804716c6019c4ca8bd91b46234c0eb91d50dc203b45138bab19820792033c0090f0a1e0c13b89f117ae22944c282fb00cd011e004878313e209dc5eb88a505f61e144c2804700cf43ec95881f6808f045c004878313e209dc5eb88a5130a2f6c3838bbf16661e145be8ab515ee17b417d876110522f646d188d305ce0f2c8a38b951112087c5ea8f6f00ce099459084b7097e011c2e091d3145628a470b8d691c263caa023c3a90bda00e44fb89fd1232245418c804704de25cc6638d171c2648ea173cbbf17b2234c5ed870716fa2ad401c8bab0b3622245458a8f17aa3dbc6b48ded12c638f4173946706aa0d4c4da427785f627c41e980ed09062f1413b8ef911124ac45fa84851805120e1e9848301da27c400487831112137c9588ef70bda3dbc24e84a289bf17b401c8bc317520d343838ef90d66189c9aa44a394f22fda24ec5ed0072332446989ff198235c40f28c54890703b44f880090f0a2614241448591a635da241cbb5180a2f246768df115162a6c9588c0e87a70bec4f880090f0a1d844c280f1023a222477b90fb1df21acc189411d980a2e0c5e28b9b068a09341d1811d214d0c461da841f10b622da17dc9f105f6226a17fcbd70bba2f4a17dc47513e200243c1878500a21d844c288d91b020bec328888904523f142f180f1180a2f5c5c18b9b0c260e7c42842fb9b0211d44f880090f061e143b0898511b205c4444822997862fe45ea8b81175e36c408e9261173105c643f887b0bc62f5c5c186f916d102960788d8100120d140dc888501e227c43c187850ec2261411480a501523d3c0b8847f14862a2488b81f312a502964c280090f0627c40dc834501e208a405284850f0a0bfc17d40a59ede3be422380a485ff0d1417f84a316fd0bfe7b7834505fe3be438d42ff9ede0d1450684a307a50bee4c280090f0a1e0c4f881b9068a03c41148f6f093a121446c82fb114e0bfc27385770622111c241839f16fa476c5c044839dce0fcc1a280090f061e14028902d07262b0c78380f3018e50141e08141090607845799352893b1ef43ea82fb02e20bfe22382ff062108a64f880090f061e144c290fb1d0a22d43de87d510a610d4541839b078208a2242c1b901e200243c187851342269c51b8967090a43ec7428f6f0f7a350c1e944858372221400489a1146e35944d38967134a241c68b8cc7068a03c44f887830f0a1d844c2847f01523b9c7b7941f07e6528462a83d31c260074a718f050bee3c641cf849d1fd511fe7a7817113910f4e5be8d8d170106e60788985173e09cc4c280090f0a2e1c1cf824d03720e4421a8447116a2ed20dcc98500121d843c28b87049a0e7c0dc8c0f13e230143c18bdb134e259c9238fc8837343ec0548bb51832111c77a8c791b5d04963188a7e81e32224078411d910a269463b8977134228dc383824d240e087c95a850b1fe903c64f880090f061e144c2811d08ea475c0788bdb172a2f545d58bd70c7a22142f188ad0e0e41b2078c11d08ea27c40048785130a03c45da8bf9180a33b44d38967248e1a2460740f1823a11d4004878501e22ebc5cc8bc310562e02078c98500121e144f8811d08ea04942758707240e2e0c5bc8b770bc622b4078862b0d122e12092ca431a2e04942f18b9b113a2ec2092ca4b135229244b3922b0d123a2208ec00913e21e0c3c28761130a39fc0dc90fb023a2f945f58bd316fe507c12684eb1b8a284208ec8d9037200243c190fb1ede) (ReplayFast.packedGroup 6 0x4665ef80891812304c3518bef14f2306c2758a9f12ce177401c88cd00fe1dfc0d1934317463dcc665407f97be022460486a317de29e460d807f099630a203fcb8b2642117c5f78bdf0072022460484eb153e28346638de7097212cc6b48a2b142231dc4e386a31ae617745a78b1315a2410c332811902fa02bc47988f912b6279403f84870a8a069c0d28795091101fe03f85b103b21b7a23ac1b517de00bc5ef82070cae304c3248bfd0072022460484eb0c462a7c5068cc71bce12e425986a31ad22a2c51589c71ae611d45e644cb87a6486c21c4487938e17748218665023202bc47c8f8913ca249c3ae88130a8911d635185dd114a4f348218665124a098ca1e80af0c35081e61481b5011230245f7802f17be081c46688dd246a0c947e94207985206d45f780891812177410388a107360f0c1dd83c11716184c5e64207836a022460488a518522fbc2ee8039005e2f7c3b0888917fa13ac31391530d664b645068a151ad2331c4e389a9151611d40548c131bce081c33284b10efe0ab429b801288eb4d749e780111772344ca10877f0e0e306a192c6b320c6183a0dacc29036a27c460441b5836a2e8c1928bcd073a0d1423a84cb182622944448bfd0d66121c2c48b8b199a30a2265c325179a00bc5ef8c5d248e3f4a23ac325036a11d49e784878d124cea23ac8a5179a11045d1839d068a22245fe85e30d66183c2c48a8917161dfc60d8707110a2722192c325185109a644483c104d10c961e081b517460d14328802f17be23744448f2f0cfe22845fe83d318424e54604876109d6178c387848708e618ac4428c1314f6306a134c1ed1eaa469c42e41b58ca2039c304802f029606d407383bb230a41f423a82330116132c0fec19b00e506d63288015002e16ac3a782370af630da0a5c0e7077601440a581b511123f1426b907d23f20dfa0dac6950776194471581b50b563fa408a403b931e2a2a017c1fd00763024044908b18360c945d186590a0a045c017826908370d14383839f0ece26ea017c1fd00763024044832517460d14340841b2116306c28281171342290c01788cd143209341cf87670cdd106e4538c2907a62ee46238e84864b0f0492480e708360df2017c1fd00763024044908b1836141408b8b4f162600bc134c527143100be5448a43134225cc126839f0ece1b24a33802f214a413201dc1fd0782117c32c8505022e2c4c01d83450d5a22941928a190eaa2284444839f18361d845fe88850e0e087c2f188811392148c4ce8269058e0daa192c52703f909a63b3824d12e626845218a8904d24294a33802f06491b26126839f0ece4172356c1fd078223343aa8c1b0e0e00ec442865911421d8408b850514320e7c126834511122ff445285e313922684521866f872222ec8b0403b83fa0f045d1803b119a1d54614866d952e49ba32dc409125a5204946849480772e8c01d8a6f185100ee0fe865911122ff43598ba300762e2c12688a518361d9c96b8a971851162691a935d1be631a20fecfd318522f3428281170c1615245d181fd2606022460485891d4228641ce8613849a2e8c1a28039114a429c4d089c900361c1c6108439183516262a48ba303fa0224604860b260600e42c48bcd169e2c4c56888cd11b64b7c4528265246a4d741a2839d16b115263058bcd14de152432d8c1b1772233446d870725be229c2cd8a891926184a2c4c60b0b122e8c32d88db182618946498bee8cb729bc60d87070a922ee41dd8ea11a2626841a188a70c273afc5f745898c162f34282811706ae07f401c8bef260602243128c091826236c1a28ea1143209342c4801b184210e4008842e8b130e741a289a1214d07f68458c1b06ae2f3428281170b123a8450c842f0ece07f42f9c7c90baf1a4c7d245c7914a279a2c4c3452116306c3838885119a48d4895902e8ab7109c1be452791ba30a2291c345043e17ca28fc9cb139e25ec49188f300c2323435385eb2015144e3c283bf155e239c19d864d04160254293450b8772039c9b2851306fd13e64f88c17265a3d3c27c8c1e8a1319d404444df811219d44f89343182e4cb47a78089184a307c614876309be084c27c93690772222496d92e10f124b4c8e18e9889f327c49a185ed0cbe0f4c27c888925c113e6614876326ce30947198fbd15162a245468ded149e395c4038ca7106a16f463544df93e202242f6865f07a62224251cc29183e1d8c6128c17265a3d3c96d8c010a0a41945458a891bf237b4527872d294a25ba24ed187182d05ae2208b9281d705ac339937301d505ae00b809302d506de24a848d036e3b12242d06f27e5120e31186d31b4244fa23ac3b918650f4e42789f125e50f1672186e4875b38543f890f8867b236c618431996ee42ec5d0431197260d14188427780721b4c03d8e2704ee2eac57a8bb086232dec85d8bca85f720a4468824b224209345bc424b900a092a179cb9316ee3f94220866e85cf3ec439542858efe4a8a13bc039278909be5b48b631eca2db2114cb851822515c609416182c20fc20fbd42d16dd06e601c8bef16fe42ec5f6411da766551c5c940f18d4a098a077c53f24a90296442834712c9011e27590771b19002617d89f100121e0c3c28051130a0294077804708ea22247e280f117ae0f145d540f181de011c0048785130a1e0c02880a51112)) (q (ReplayFast.packedGroup 6 0x2ef446d87eb18962a2c5448a8d1bf2385c6f6802b1cae39dc74785fb0bee033c02f908c8e3f1774383871e90232eb45da88cd0e022ea438d8bb90ec62ef40548bb70f7e1fac5c891d71eee2a045bc91bb17551fae05493ea8fbf18a4403471f9722475c068895913fe17ea36dcbb30db6233c37c46db97661a943838aad15de1b6c38d94328db718cc35285dd15162a2454786db138e00ac71e894f2086074c38f815a8a9322245d78bb5175a02245d887df17561acc01c87eb17521c0477c85dd0e0e279c5c88bbd00121dcc9dc85488fd72ec42ee8bb51df21fac5d587df100f22245d747eb976a1c1c1e08e0f17721d8c4028bbd11ba19b475091d719be2de23efc6b30e0e1d949b088050df31be45de47dd8e362ee43ee8bad01122ec41e08ef90d4a1bb45d5875511ba2ef23eecbb921161f2644487af919e2eac5d7862b177a277c4f88bb08f2f2ef43b9cba90e021eb45d98797176200240c48a8b1ad21ebc4448baf248e2eac8458a6f0ee51ebe5d487010f2e2ec43d68bb3001206245458ded177220145da8c9b1cee138412188890f5a0f0c61f804b0cb21e2429888b1012a0d023d6cba90b2a029c5dc8701100a2ef446d8ccd18962224750877f151637b461f479793e22ef23a9c87d0ea60e5217dc3a9068a11041268c690242269443a8eb4800b2ee446a86d306ae117c01c800517623be40c48a8b1ad21dcc5bc83a923ae0bea0c4cef90d4a06223b9cbad0da622241e18baf231207d22cacbbb0a123be2174c59505d2248a3a8c33b0ba21e1c435874f8faa1f943f68d6c8e6708d4708471f8d62451238dc00917791c065de8bbb11a21be60048bb88def420c70f46f59cf217ea133c8d504cd0afe1d1896080bf017c15f46db91061b6a18bc763062d0a1e70782868de700e486c4487a676121a336c0090cd9148e44285228ddb233c49c443f874a10fa0d6c8d3035903de44380f6878b18b41e2424b91a2092a36fc707100d1b260108c4e83e7228c0f9428580320a12356c70f1021095e4418cc883cb234c0f241d38c66074a0b9c76329b903863b1825681170384045416382c6022a06cc0d90115037606e808a81b7036c045416f82de022a055c0ab0115005e00b8172802b00540b94115802a045234ac0210bb617b401c80250bf9121e90e92310cf6230a0f5ce2f1b69033617e90830fb61f4c03f800d090e222434a80cd243a2e9c6068bf3180248c43599051151635a4a208be323762f4433d86c1007a03cc0f48e96819b1f4c3ed908305fa01fc006848711121a543bf87dd119a5584466933b077e07ac01e8435019a4fb234ad3430e323bdc90e8ad916362e9c5f98c171802040469e45d9a31a34f22d6cee917e5121e444800d03ba1f7c3ed87d30b5a00bc9168be3182e300431584868b5b420c345800d03ba0bf43ed87d308af4d0c6148c0d17c62dd460082a98c5e277a0eec77f20bd0626460943d270d04660178b70801b1f6c17e921d00fe1f4c34a800d0312077408c411182222e0a0eec77d26865534444908b007b39fc6068bf327aa2dd460089a701fa18a4359803c831300343ed82fd243a01fc3e99321174e2e3c9188345073e093463489a51be231dc545875d1196494c7d44119974e2e3c9188456801b1a543ed82fd00fe1f7c84187dd0fa610d435681190dda1bdc36492591d161b7c7c086f50ade12a400686f31122122a006c5d9268648740c481dd1b720aa43d6800d0b5a1a846148bf317c624e460b46f78dda046435684350d2a01fc84187db11d207ac9f686f38fbe1f743e992591d1612447c0833f21720be42b787ba8ddb10d434a87df21061f743ed87d327da496436f948503120faa36fc33f05f20fa2364c039243a4d0c03d8277176504663be84350d2a01fc3ed93ed21061f7492c8e8b07d63e040b181188d5b422c3e990830d160bf43ed87bd264248749a18c29181a48c45f18c170d4a391c6da4457868a0e7c22b42558cf6095234ac7db0cf61f4c3ed807f04a919be3b58b808c3705c47ff8bd08ae718b42b946138c32363407e8b628a8b2c245b083a716f50c0e5d98bc716d647145fb41939802305c3518c0c81bf08c4108407f80fe151447e87dd13460bf484187db0fa61ef444480df0d16064c767830309eb1acc2208bc28607064c91a8805267648749ae8a8b151a35a472b8333065a2e3a0c9d33b243a122440288c3151a395c5c7876b14d5037e03f87dd0a8a268c3ed91e080ff151447e87dd1346104c3ed82fd0fbe420c3e9909f076a328401c8193232e0df439d807f018e037c41088cd11d2022c1f783eb0f5e0c0c44484af1dee13d47258a8b1a7916c64028dfe8a8b1f6c84187d311fa43f40cc854506f916ae5de8c01171e2cf45ba407f892a01fc2474589911200bc2444545876a149e99d850f9cd637cca1f448997de267c6044487900a4d0c60b92e118022f8c6f591271cc50bf63ef82fd08eb492404442fd8fb630aa103c64f241d06d60cc8e150cfe03841668a12834f107c45b81992a0233ac16d8c470afe35b491c8696834715fc247848d032a0b5c039408d883e023445b41198992022a03fc2fd251900be08b802f17be06d401c8bef011230242ee82070c46192432b8bfd182613ac54f86a3141a35a453c8cc71456306c6f38475023230a436e88dd0a1e01fc3bf8f7325b1) (ReplayFast.packedGroup 6 0x441a13bd019113246fa13ac2290ca61e0c47288a10ba209d4304813920e909d64728783111208a432988a10ba2131c2688275161a04fc33a922d0e0a09dc17fc09501221b4213bd2990b3e15549208827108a0b2c3dc4275a0d202542d492988453174447287830ca6086e026888903dd04462e888e514761bbc43540bd822217b405e8c8e8223422c5f940bd805e17b42ee80390436233c35280bd0221086e10d8c250bda00e42ee93950efa305c5d3954d068a4cec33d808500362a2210dc77d11fa305caa682a682231a945d3802f119e23f47528a8b1bda2e3c3b593928203097c4f883d30202233446e821b178a0ea476783450221086e4f88101119a237411486a503e2086a114c25f0bda00e41e982288203097c2f6803913e20f4c080822998061774114410186ae097c2f6871913e24e541e988cf02021d843be8af705fe2f5c078870f0d4a09dc5458a891c2e37b44e38dbb0cce1994483849f111209d45ea4101919e097c4f883d30cde1a9408089ff1982373a337c25f17ae1d541a2839f07823b3c0884101919e1c649ca83d30bba1a9408088a111120e6c4608a8b151237c46f689c7197e199c332853d0a8209d4324c66f1fe109d646785ed007213f43128de70d2a3c8405a812282031a942f6803907a6188c32c8649195209d457b810117a925be076800480d30b240348a0c92c3036c062495b97f222145cc4953a326079249ccc091006301a23dc1191812304c5fe8ba308f6170a49ac651113e03740a1492f91b6004248ecfc71885245645188032231241e52789c71152157429e8fb324ae0a241f7814d0cd523661bf823919ea0df246ac1911bde39da458c4eb0c5e3bb244dce15084a385411c889b0701227626787429137385411c869319d6181c3a1478d875a385433f88af04721e32266c8a505e72e4c5bb8ba311a21dac5c984cd05e521765c98b77099a09341254809901236a242dcbd1171e1c1c5668db090af0c2c9cc48538012307a3a3cb7100122dd230acb99298203441fa87470c29214660c91a5183510e61568438907f2f5c45694b2905f2fb45e987691ae920861cf83a716b9204e0048b8e90232ff4403c00918011fae14483ee8fbf38bc82847dd92fa262a3e5c8e50c9622823e4c9cb1ef51ebe8fb81ee8f5b1114760479784fa1e140a5471b89ee131c66e4701868a33bc89846f990c63b7c4134379869e0de235cc5770ba5175e36e86e10ace367a2b9cd4b1032435a1b0c00517750a1640c8cbc819f178c2b940bb8d7233f2002c0bb01122ec437c8829050a033c5d98bad000a2d7c3198ba903ae1f2c0c4c6a51c820622067c285175200145af86f9019e1654402870106c2406462583a5151637c46f6841d11fa2de220ec76b18d221f46ff4361850a2ea438086f9000a2d7c05d808917622eb45c888071bb631940c84285819e0a141b08dbd17790d8605d8bad000a2d7c5d986330df202245d8803911122ebc77b88cf144a0642002c0cf050a1df4002954d0fba2eca002c2850cb21be441480cf0efa2ea420e8361176600145c883bb14de23b44504005850a1be441480bb0009107605d808917621acc403436197521be43cb8b79074609343b58595100a1c0467f846704950a161428ba9175602ec0448bb1175a22245d790190e020c92142c6f9019e0d845d987dd05090d8606782852a9a195c3bf8360850b2eac4448baf09d602ec5d68089176217740678b5f009e396c2eb8a0d0efe0a141df8cab1a2e10745c882131d59175e5d58b5f16f22ebc2758769049a10fe72d8a11100a403a093cef90d4a1bb205dc0bb16f210fc5d485d7019e422c5d5814b16be049c403443f81762de438d8bb90ed60934067843f21162d7c5d587ad111219d45d78805176205c4275862f0d66046a3d6c0cf21161c6c5dc87c91765175e05d8b790e362ee45c882fb175210fc5af80cf21162eac37e8806887f02ec06786510fba422c1b08bb285f720143b588d105f509f632891788177201c13e83b923ae0f0c5af83bf17521c6c5dc871f1766165480c88d1100a02ea13ec71b019e22245d7827d119a422c5d58aad16562ee42eb8bb30b2a23a43d68ba916be2014625843f1515175e067908b0c161ebc5dc427d819e422c5d5877f1142222447e86230c9619445d78bb316be013c275871f04fa2ea412187af19b22ee2183c3070bad1f2e46a86f8819f1c6c06747738c962abc707836180a209a2067cbbd06c22ec433f80ce8e3f488c6e6862d0d5645aa1b0cbbd177220145da8763019e197c1b086230e3e2ecc3528773119e2a6446e8f2f15162a345db8ded1cae1efc88b8db526d62eaa3b9cbbd0e3e2ecc5d487010cbe06245458d69177220144448ce3175e1e5c2e18b5e8e3f1a240674361977a033c1b0868917651b6e46d93ea86c322945de8bb9100a2ed43b180cf0d4a233c4608a8b151a37b472b836111ba3cbc5db87bf1b6a2eac326936b222d0d865da8bb9177a1a944528805119e23045458ded151a395c5478e3d175220143b188cf1f562ab45958aef0dc21b740eb81d5039e16d45af8c990ee620dc5bc87cb28ce0d822a4c6a50bba1d8c46781911516385c2b285f6819f15245af8bad0fbe02245d88ef90a922ed401c8bad16be1b6c38f871b10222d7c5d685dd00722ed43838aad16562bbc5dc8763100a))) (q (q (ReplayFast.packedGroup 6 0x120ea32848327a2511a0cbc2d9032e01ca241c0270cfe492411a823904a90a7e40f87b5053e3b72217c0bd267601aca2542d197860b4419944279182104c46142a793722db41988bf8820304045f98b75180203f43148e53191d02f60358039076a02f444488e9011219b473f8277020230040028d4d069a111c7ef40bd911202f2080c089243902f60358101011202f2080c3b511ba19b205ec03917e6305c6008625183e30a42a48c0c80d701ac08080bd111202245c78c2917e630945ba8c0d18021acc1988a2f26b5040604481a702021df41da910d001a1cfc39e823909a6132493d842f00e504063be8100834f069c3be8089054e04060668100854f01ac15341a78112069a133cb71179a53d45fe41a79112099c9ca83d300d6069c99d8c0d17e630045ba86290c89104e27a8ece85633b545f24267801a1df439f873d047208c413384d300e6132442082b10826058c1f542b180d6149a133c0891faa2c020d3c06b0efa02f40d3800d01121cfc39e84d30992268c09f901b19a602547ea41a780d602f43be800d0112040639f873d15b6134c264813e80d722243be81a70112120c9ca83d300fe01ac22c826700fe01ac22c877d034e022424183d31dee518c548890b1512271c5458df1132e00bc9ca8505084e0ac46088b8502022e72241d0cd0fb62b6c39e8c630f71109e0178659011201fc77b806b08b2069c3be803907a6518c5458a89151e2a4470b89971be235a46f689c71c7a242c15886490607379c31284b10dba552c16442b19cfe00e45e08b3717da2ae457d8b7f172e2f945f38441073e0d1487390b7063e19948758249216603ba091ca8f1c7a2a2c6b48e171bce189434a90e5154a384c0918f2084cf3bdc73f804d04ce300c5f48b6b17ee2e748288c651bb5099e4608c65258a00e44608a8b151e35a471e82b10dc21b7430b85af09c214bc25885f71d8d01ae133807f0112069c3be88dd1d0a22d42078a71099622243f88ceb086a06549ca8e7f1dee232c0828a8b151e0f0470b8df11ad237b471e92c51fae01ac46786dd0b5e0c0c5cb8be51db22d92181c8cf009a00e495684b10a6a120c324406b80d62fa2133c07f0112069c01c800504ce01ec4448e7f1dee4b1418188cf170a2dac59e8bf686072e2c5b88b3d17f901fe3be88db1b7a01fa133c77d0cb2099caa688db00fd099e03d88cd1ec211620d3c9f10efa06ac09a8a070efa06ac09a842702f2084c0d385150efa03b42998a6f0a0a222413341a7876a23740d3837c84cf001422c85452032229c24492c51cfe3bdc242830315162a3c66089451be235a471e8d4913860ccc00e8ef71e621b8415881d71afa099c5b44533a19a1f6c80d873d1faa134c264809519a604fa287c0e720fa182426884128a070eec044924901ce35ac83e44dd998e272480a8c710812001222cd3b500124f3a217c27b27b90e1e20d8a428627358441242f391b60bd421c4277876a3284204865b136e4f741f78cc303da474433a90ee83fb0f040f68493091e10c416a81fc84eb0d5ca23413f8f6a1ee42d2855480ff044432988a1073604fc2e5807f111209dc1c1902113e20e1c45b800523ae40642178e110d1e1a24453885d04ea0b3c01c8e7f11323184890831315161ffc46888cb05a31acc5e2427782224cec13b80892116512a13bc1112676194c44488a1073609dc08c9235171630245fe80fd0c1e0934a934277822248c490e8111267604fc2d78277178a2e0c767831f0ed6397a13bc1112676222409f85af17a22e3c600831f0ed607ba10dcd4d180107be3ef883a80ff044403f86531142557409f85cb0736222410d8255111200bc4f88277125e495c1e98f4f0fee1a2417982d1007239fc89281ef03be438213bc27521fa282a13ad01911124e5434480391cfe09d210dc111005e422c006803901120f4c05e8e7f05e60cf4002912103df2344188407fa1fa013409f85c50b96194c0889095111201fc2988503095a07bc81c800d06563bc20f7c01921fa286c702807307020b44889868926761fcc5708fcb0a1d01fe87e85cb043607bc34c807f141613743fe84a0843743f400c84c9098e286c7029113070107be0f786890a2a351a0f7c5c50b9607bc845800d0112298434e41ef8fe6128422c855515c104fe329821b0222557412a865311425574444811103de0e6c87e8e110cf21a243478fa506560b4473f8039272a449413a8727012a024411486d1027e1c1213acf4f07a600141898277146209340b441ef8ca62284088857d04ea1c1432a85350a6612a444481ef2aba095434483871a8d09d62be8653114209d40269105022200bc350857f11120e0c33c86891df2001401c8e7f070e0bcc890827711a22d322bfc11104a909d632982748afb194c45081110af614d4882868d04a909d677982298ca6222489141118f0623942e88111045201c42be8d968453044413a86530f062394114955d0ba20024444808923be1a7403681e91b2e1c142bf87d305fe4a642cf88268aff01b46cb921d09ba41ec2bf80190b46025477088410ddd15fe35080391cfe1b44048859325321ffc13b43a980e215fc6cb4111a3b223942e886530f0622841149075027e1c142d386a104ea00e4aae80091112022475b921d1cfe1b4400c8091038a06fc7c092990ffe209c13b81110fae) (ReplayFast.packedGroup 6 0x7430587ff100a2c4c472818916161d943b38af715ce194c2e880a726d622843d788688313239406682b310c217247ea87b280772c6c58b81931606178c019803700122c4c01d8285161e0624714403b80122c4c0c98b030bc6182c0198037119a236c77b803b03210a160c98b030bc6007401a8033006e29c45858d29031329244b3818883f329c458d419383262c5a0c6c18d006a00dc40288cf23361d7a0c9c9f11635063658980091635007600e8192819f233c460401d962e1d8401a80370eee1df45898af7003a2c1c31580cf13ae32746b8875b10f6413a00ecb170efa2bdc3bb8b130ec200d40198037100a1d745248967003a2bec33a818c83272c5c3b08035006600dc5858d291492259c58d89f1031b2c0c2f181898d66187a067caf70c5632d200ec60b0c4e0072050c34f0319027e18c8ba2813b203c374849f0709026e3b0873d185d0226048872680ff1f5400488e1194a2e9404d808900fe22da04dc7d511c232940048c1d196629c466b877b1c91022600487d511c22f8445b800911c23cbc5f884bd0e0e1f546528ba5007220a42078bbb19ca0d1c03c85dd115a026c044833b12b22e3451a8de0813715dc66b408980a600242078bbb1052335c6728079115a23847978bf10bba1f546528ba5068e15741f98765097a1c1c01c879515aa2c5c9a987ff26ee25644408a43146a261c14287570eb24cd427281f904423cec65d900907b501fe66b88e10faa00242e6920d183a01fc5c6878721e501fe10f8707001223847978bf11052339403c85dd081e2eec1a383f30072229c4ac8993073e0daa03bc787223d01d6468845f0bb617b401c862901fa0e94198909d141a28546b48879068a0d3c1a88cc7138e26a454585f70d2a0e5c465803500ee01d403c8089174a51c49588c2680f330240048c0a80eb00d403a40779856022460680758cca2064407856109363c0a02bc089084d01567b780391802064c5f98ed300d100c6351862d1d75007e029801f00623162029cb5716a61b6c0298b5300122d3c02a87630ed22d1c8458b3280ab148c59d83cf013e028447f405396a600245a7852316760f3c03f8b3701122cfc0298b2f11ba015450b8b190ed214245a1405596a6014c5978089167e148c73f8009169e2cec1e7809d014201545a186ab078901562918b3b079e2d4c03f8b2323760aa4599405396a6022459f85231cfe2cdc01c8b3b00ea01dc02a807900a6015c04d8b2701da2cac45681890c52033c5a188db082e3da4359870f2029033e2918b3b03122d4c0448b3f0012033c5a7418996a6026c59380ed08be022459f8b370012148c59d83cf013a1e3c5a186250311026e22f8b5301122cfc59b8009169e148c59d83cf00fe2c8c05083570136034458f878f07862d0c355862523a62c645158b331ad22cc40fa409b96a6022459f85231cfe2cdc01c8009169e2cec1e780a101361e3c5a186251652474a3c7cb5301122cfc59b852316760f3c03f88db142e1104192409b96a6022459f8b370a462cec1e7809b013a18a41d58129128233040c8452391122d4a1e7cb530a4601d403b805500f2014c02b8b5316ae00245a788d1165e233c5a180a91ed21c3c03f8b2323762ccc3b4880513e22cfc1e78689166d195619d83bd23fd0f9620783e5116d190e47183e5070515d6111872e83df228c4624127a30a08cc916407f96a62d5c0048b4f00fe2cbc468857501122cfc3b58805114a07bc82d8b4714c6330435488c116561a9419e8b4280ff2d5c46e807f116a2c9a03fc6430c4601d403b805500f2014c02b857501122cfc59b807f16662d5c0048b4f013602840768127168602a44448f690caa2cea321cb5711ba01fc004825f116a2c9c1da841f1142190c3c748b58aea022459f88a500ea01dc02a807900a6015c59b85dd00722d5c0048b4f0ed6097c1a288b5217625cc5a589c908721c1c796457596ae15d43448b428aeb2d5c2ba86db93e22cfa2bac07f166615d431585228aeb01fc5998b5700122d3c3b58889167615d4a50407f80fe2d0c5ab8009169e097c46781ef168e422c03541ef96ae00245a788050ed6416c5338ded1c0101fe5ab825f00fe07bc291c889167507be5ab89f1167e229403a807700aa01e402980571e5a1c1c0048b4f100a1dac04f80a103de178c4688b2f01523da436d87bf0a462c9a284c09f014220140f78509167d23fe40281ee916b027c04d839f1df914ce20f92fa835743348e781ab0fb61cf480d85331c2a15ba42ec5710f71211666b8ee68ffb0b3c70847f791b6282a3efcb0320a22bfa3ebd1090641089e11392dd191500a601486e088a7114ca2c47d38e7a1cfc26b82350d1601ca285c3c301ce41f4285860903364652215caaf0012142c34080dd08563b340398337044d1c763f4922c8cab1db438786548ddf1c1c5fc46eb962e2b5461e469d8ef6447a322c2c5252e1912337cc69049a55b2336c35710420e845ad465b8742457479e465589d6203c6a746458e3a24822e5c8e31e5d1716038806d0d39169e3c4804b0212025437545a58f0a142c0278af08b4705bc1f7459182da31ba2bfc3fd285115f643f86668a6b1a9c7f3452789e613d62c585910cc9136e30491af09b5132e6598a71202246d43c08d66835323fc48d895111f2126c0d4448981ba1822242c019027d)) (q (ReplayFast.packedGroup 6 0x14c520461d803a014c64c4603803a42822e9c01d00a61b8a2e4c01d00a63cea2d3c01d00a642fa2d2c01d00a649e22d1c053003a490a230c053003a11822c8c0532499101602984048aef00747c24561803a43c22a4c053003a423a10ec01d00a60872297c05320e514ae00e8fda8a4700747c94521803a1c2a281c053003a339a280c01d00a6402227cc053003a3d3226fc01d2025001e00e800689b7007447d44a3803a23d224ec01d00a63c92241c01d11f111d600e88f288a700740298c3a885700740298926871f014c00e89228653007402989008107007402980828597014c48f406180a60182143c053123509d6029891884e3014c48b425b803a3c82117c0531f11084600e88f082c300740298d848227014c63a40c398022f8c9b38c2516ea03f430e40279112070c4448041004e044c33f85030939009e44480410cfe030c0898889004e058460b88ed17a23004750871f16e905864448041004e044c0618789050e1272061c11311120104013908b0cfe512c44480412492030c013908b0cfe457c00282a51dde044c766852102c238346298af31f9619c412d92b904e24efc06280dd0939044e06188890082009c33e811313e2422c108915f000a49642c8949908a2003c2a8843524924f8c5d387bd183e11545c74211822627c44448041004e193433e80c30416482c6008c170d56492419a85a716ea03f432d800524b21644a4c843508a23b640078df129e22a2c3ff88c882272224020867d011e27c44448041004e422c32683b5218a300460b86ab0186044c3b88fb482272224020864d076a4314845840919424f744db92490c0e0fbc16d822d215205ba061c02701861e0c4f883d311120104326908b25c2307c9b388c1151203ac5d3841b171e0a1c557849c81d7140c24e83b52189030e4f883d311120104013908b0bda197c6008c1709be1aaca2e8a8b1bda13e460f84a30e4a4e4a013c88904220b2c4f88475004e1fa496d4027859627c41088889004e4bf439e402788ea0844013823500a20b6411782cd05a608e403882cb13e222240208735099e180c30380c307de031413a957311220ca476d80eb02250ca644491f104fa22e213ac2752621030e44480410c0e180c10884cf0e6a11d4013823500a208bc169823900e227c4061940302de0ca449a83c1028d0ca6241957311ce127217ec4d70e76442a165c88900824924108888900820bf4013823504720b4c166822f05b21ee4629867f2006168c002844700f621bc6d5919104ea4f4a108c889008227c426d838f0a462074280847500e21f642e9821127c61ee49fb800520363df416782cb065201448af8fc507024454572808a86531e14435889104fd084626d838f0a462bcc3ff89f111121ec410884531802307c5f1832905ab37bca434211871e148c3d890010aa6136c40e847500e2174c3ec881f13e222240208005088e0b54304821122be082c215884a84232224020808b045a084412d83b90b490b564478893112e21ac19b82d305aa0dec8af4523871e136c444804124921f6457087b520060b2c433888d10c90e3e4f88523071e305a291c9f11f510e3e4f888890d56307c5f19367184a473431587650c3a4b4c1c786e88a272efc38f8b628a1337b46b488b1290e2db226dc9f111124b6c4f88c17111230045f186ab1112010433e849b120600149c294b7086a48c4464449b95162a3c6b48e3d1cd222c408c438d8c4a15220ded2710c9a0e320b0c7b90f763b340de816115e5082e2898aaf077e0cec40f864d04150ea616c82d31f960fa422886f8801b0034579423f8eee1fd470f41e3814e383c0884093971e024c5f141bf91ca1ddc84a800d1112078c2cf86d1037d078e37f81950752372403941bf91ca1ddc84a800d114200242cf8705001e210c182873d0e7e06fc2e2919f1acd06fe5f1839b11121ffc91682d91f9644948eb8b8f012747343b6866e801b195c028826911ca222400487ff01260abc0f1852b0a460e6c44a800d0e0a210c0e1921d037e1f8439e8adb1faa1ee20e1c675008106fe00488e5183e22246008be30e0a210c42685cf0ffe14240df823f26d213fc275948718ee2a34023922d054a0b7c26d80c70386110410d88ca83871c1c5c98b7b043e327a0dfc00519ee126a006c88b0cae014413481e30d421b0c0e281c3037e48740a18d1f203200144658a8b1be237b4a11863d0a5e003467b452fa90e33b2284c0190ffe222c00488e502221c142e788430aaa142488887e1000a126e27f849a8a47078c47286570292148c450452b83c6239432b83bb2aba0524291c84903861c12284c20d10ba121224dc85b183d011e60084ff1cfe2e3c60f8be304362fcc12687070c4e011a1e7c959078b0d345dd431997763d0c60e42f9977630bc6138c1d171a2014126844724510aa60f0810d02890a1612c814483f31024940419381b60df20c6c2f91a61062690d884e82770f641f0817f1fed00ee24a82d7020900de295813b0a5d007658b801d11122bfa01acfed006708d470a401d962e00dc0c98b030bc600cc359861f142231dc6b48a8b003a0634583401d806e00d40c98b030bc600cc359861f142231dc6858b0f1ad22a2c00e860b00761d7c3ef8707119a07e4585403b806e00d40c98b030bc600cc359861f142231dc6858b0f0076) (ReplayFast.packedGroup 6 0x8ec0a181152572030e8eb901901274d9c049400d91ca1ddc6998adb0cae22841cd80090082222439e886309b21ffc006801904760b641d4912523ae024a020c0270c96010447280c321161ddc06f811d024e029c38e922d0e7e0b4c0df8862824f047406f804101861ddc472864b212a1c743e9411d81be030c84580410012192c4448773155e03aa06fc0c300821a2c11f40c38082030c08e80090c96037c574878317c60104061811d01be049c3258ae90f061d844728a7500122224600802702e22dd40e1c4eb049a03f431783a71cb641e450a887d2191049e02080c3102604763c283b90f95037e020811111ca030c53a80270012222430d81270081030e02080090c96222406180a703c6307c6008be3174e13ac5c787070836211a061d22d008200249b48027243a192c09380df08be2abc19c80c3009a1acc2f1811d09fe070c5ca94f316ba2ddc275862f1d79070e1a2866d03862d8c5b68b5b045313ac383950c83870d1407e81c30e0e22044e489a9141a0e54458824d16f9070e5c386fd17b504763c185d1161a39ec2d4822881bf0104093800925520474916804100124da4013921d01be030c5c98b610d66178c1a2912d12c610d480c8a1d1c46416206fc0091f4e110406f412780123ea2061c0410c96009c4448c05178a2e6c3b98aaf0cda40145c1824d0185037e9b48c1f181a2e9c38385e3068a41b4206408ba6d2307c6068ba70e0e178c1e64041804e2224020808b0d124cec6008bd101be0104344933b1112009c045821b270a2a2c6f88bd1180248b40e186870c96049c1dd814b0a1e32420e1cb7529ea00143fd944a81bf11045d39369068a307c60680a18e0e44aa045c689211601040138889243a4cec045877f0fa603349ca93b7084d022e020933b004e487484588892642022c5fe8bc31702201422083a3049a109c0908a8b10fa39ca045c04101420954020933b004e4874845864b02962364916854500e24a2c11c84cf05fa443c1bd808b000a406416780df069a04fc121939502410286845932100824cec013921d1112224444a82550d16557437b8b8f272a070c126829e80831a2405083b5077e0f040208889211603ae5c78c0117c62dd437e8ba6808302841df8689076a2e9c325839b111230041e08b7501fa0d145c7824d00820e52050c0270d124874474864b111222843b080a1272a09b47a78c01043603ac60682770bc62e3c9b58be309d6356c87f8a4918ee2dd44b38a8d024e187c4659369071611ca075c889004e1a2410d80a10c9623a4450876101d646ec7ca40eb84da1a2432588e911421d84013888901d509b6050864b11d2228401386891112422c3bf805104d2086c99b40a18c9623a445087610d12009c44480a104be09b4606824d04ee422c02882691802086c9188be3239a2dd42f1862f023509de3b08689183e1a2401388890436093490e8277246209f69f8916084ef1a24126825f11d2192c45d844722c20014521827708362e9a136c0a10c9623a4450826d0d1248c43448889049a009c10d8761243a23045458ded21d909b6050825f004e1a2490e88e90c96422c066805104d2422c12f88a10ec2009c444824d04fa0a7c55e8bf517fa2f545b386b7100a0e9c0218549087e1d64747887d024210d4226844709d2001407a87531a1e269410989770e8609b426b830f24b2123221fca4b18ee25e44d48a8d04d609b48cc88c304260c3c0028435087d1526126875d148e292c21a844712f20014135826d04260c3c21fc743091a135c92c429f82e21acc9298bd7181210fc5b4427da116097c44481c3100a2b445fe811917be437c96a80fd074e010c317854911b2250439c41c3849a23045458df11ad237b43ac8e8f0eba21ec43e81c3157a2f545b383a702423fe43a9844d01ea13a20e1c24d09d6184c5b186112a1502863448b8f0c9623a445087610d124dac3bf80a081d7487410d9231239a399466840a197c622246008027243a303435985e309d630a44028c1f19a21c1c5248c7721fe259c5468b750c3e232c093838b26d231ea013c8890386009a020c9a10836307a013c027119a222402080a10cfe4d0c22c820b171e03ac32883c11c1e1a0402894b91d9a0a7c00781e129d63fbc92440eb804e116444480410cfe4d0c60092e116ea093407e83a701d62f8c3b688b10dfa28445d38c77213e08fc62640eb804e2224020867f049a4d0c845864d01d6307c5d380c38836354a050c027111201044f881c3268611640508aaf1802305c9709367184a2e3c387824d04fa2dd431680c3211603ac60f8ba70ece106c83340c397c61db4061427d955e2e3c126827d1c1e1d843bb814b0eb2307c1c38ba6836f03f41d38396814327c4013888903864d0c020924908b20ce433e88cd1126225c328864d2ae643f40db401d803a0282029c0530dd5191602986448353007402981a88247007409145d7803a014c2eb46db803a014c404451f803a014c28f40ef80a6007407742e980a60074174458d803a014c2c6405f80a6017a2bcc0530af1000e0298002839b00740e644e9803a014c27446c9803a014c36446d1803a014c84646c380a6506218bc053062d0afe029801d057d1aae02992c08d4700746d6451780a6145a34ac01d00a625b233ac01d1e45196e02988f68307014c00e81828c53))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9c90e88891cfe00e402b8aaf18022f8c10d84eb0c4e51045068d69146e2a2c03580051a823282035c4472842232c383915680af23f40238041001a00441da8027111239fc31188930cae013c6008be304362dd430980fd141a285451b89a900ae35041414057801a0ed44748041048645cc8f9825d03f20012023c04117e500f632b826880230ed48dd8ab3085d0036020801117e60104013801117ce22945e0844111120ac4006800911b6011c5f78b9711a20bec3608b7f1d423a52008c00d0082009c4448011178a2fd4767803d11b601e440288d100d62e6c1a282fb17063a845b4914921a637c41f98a8b0fee0f4c02b406b804e2f1401e807911a2201446d8889008239fc01c851501da105c0c4800518960d3423f8a88807b009c6064011801a01040138889114a004480c867b088239fc01c800911b603b4497833d179a2e4c7ae8311068a27247508a0d05a10046452800d1112009c0208e7f007200445e186b3007a002446d8047169a2e4c465834515162a248f28d6900361c1c1998bcb17923a84179403d97a2004600686530082009c4448011007a029c21788fd00d6307a053c65311ca1e0c08883b9114101ae3838ad9043630044528e7f007230a499d8487246210bc61a912b15162a2408087890096138427784f11bf2271c29885610cca12c44f28506807b0044452800d0082009c444806b180200f404581e31516121a035c011001a0104013888900d6078c01e406b87ba30a440288a52676230c5448a8b1be201ac3be8889004e39fc01c801b184a033439e84d3099204fc7be809702624f5203ac47504e10046452800d1112009c0208e7f0072002446d804700ea2014468801111861df4035833d0de22a2c5448a711d42475c1cd8df1003653e203acbfd02322e8c359932a8023011c46d8009114a00344448027008239fc01c880511a2230c545899700ea00443fb91d711320fcc4b18ea10e0e151a03ac805114a23444618a8b1bf239fc01c8f4f12c60d141398b9908661d8c8e486b30ac9011e46d8009114a222401380411cfe00e428a80ed082e00149ca8f4f069a47944b186b315162ff48568fa117f500360068889004e010473f8047014e01d412680c317aa2efc5eb8b6328f2110435981b71bca184a03ac889004e39fc0538b7b17022e0c5ad947900e9030e4448041004e39fc00680470eda030c5e18441023a2042061c76d01262d8422080df0e8d029e5bf8b6517ca2f4c049c76d0385011e0068889004e010473f80470126030c0538b6505622f4c3178e4f238a0d140028bf301da2e5a053c027024e2da45b680a716c5049ea3c84411112009c0208e7f030a0d5c1a290d3007a393c1f980090d661fdc6048939024e2f5a0c2c889004e39fc01c8075180a2e6c38394cd0712001203ac0fd08821acc03a81848287214c60d40c3978a2efc5e08bc9014f1acc53c4093808e0034013804111fa024c5e28b61178237045c9409391fa003402080271112110401e88fd008e00344448027008239fc00488db067a0cac24083f301260ac49024093888251e435f90d316d22d8c08c88d10649011e0068889004e010473f803917ca2d9c5e18bd50c6a011c5fc88fd18020cf430a8004808f2f9425e8807178611045fa88a517ca00e45fe90ad100a230c5458e17255900364448027008239fc01c800d014e00bc402804717ea42b45f28bc317aa229422088c3151637e40498c0117f2236c6c7870717f6258c0088ce881272224023800d014e42b40138041037d011e00680a7005e201444480270082011c5e08be717a62344220876909d61ba471d8bed018612040494047801a029c01788051112009c0208e7f0072011c5df8bd70e9a1acc8288a89028606fe3bf8ccd0125050e5eb8be317b61c1c2e3883f12de2e52023c00d014e00bc4028041004e22243b480470882104c0a18bc90e0e4d82023c62709d6029c0178805004e011c09388a50d6632bc8944127a96a3012023c62709d6029c0178769100a222401380411cfe00e43bf88fd199a487499d826511860c9471d8a8b15822f145cd839d0b49003632b8041004e222400683bb024e002447288a10eee011a0cbc38f04e1049e0179321100a049c220811c824f39fc5e18bc516f62efc5e086b3049a13ac313811a823b2014468811d17ea2e04452824d0746092c23388c2823b234408e80df91a2201412683a3148e494c9128a8b1be237b420e400d8082009c444800d005e4c840b880df068a20140a1812717862dec5df84eb073e19ba0a1c44120323b3c5e18bbf17820cf4313933b13bd037e73f8039022a050c76788a501bd050e383814282e313345cd4143900a00e41a2812717862f145df88a518f5049e46882fb170204765c18b7d064a2dfa08acbc9170e0bec5cf400d9112009c0208009001a011a06fc44102d62f0c5e48b7b177e0d1411440c3807244ac1928eb28127300433d8c0d17c60c945f9400d91ca00240288657008222243bb88a1073600346438c890fc21cfc06181e90cae024c0cc81428127006444490d501223b2495c400d8cae23943bb88a107360024020888915b6003406687e701be065c6eb912507de475c049400d8eee2394020873d001a0b4c6cb823b0b9e006426c40df95b6195c472877711420e6c0048051111203343fa87e903d2) (ReplayFast.packedGroup 6 0x35a4028887100f2027c220816b178e48ac035409f8076014403c80091112009c0068ef708b24d745458df108f6027c5628b9d178e241423b8885216e040c1288253181e14bc8458e3517b1027e01d805100f200244448027001a3bdc22c935d151635a404f8bc51726491c035c88500d5027e01d805100f200244448027001a3bdc22c935d151637c48a4847b10e235a4915809f014e193405e817117362d745cf83c300961e2446a8471117102f63268889004e003423d888522fa045433b82430786012c3c484651171029e5ed888527a5027e4448027001a002423d88051dee00ec22c935d151635a4028887100f248ac6f8914910de2a444858a8f151a422c5b18bd727a62ad4328917d216e10341ce82fb04a2094c081804116fa14bc3bf83c3114235ec258809f0d560e3c253853b04e21874753409f804e2f5c444800d1dee16042da85971faa14fc5ee80cd160101e60048889004e003477b845926ba2a3472b8bf712b62f0c5fe8b99100a422c17d8bd517021da43bf8db50f7a015e019873e80a3002401d8889004e003477b845926ba2a444858a8d1cae2a244e38a8b1be2265c028896300ae2af45fb8bf517862ff43778b991c5a1c4c3838805088245f41ce908b0e9243a40208bd51b6a060c2b1866480af2224013800d1dee11649ae8a8b00a2258c6b4805708822f1c383922b00d72f248458bbe80af2224013800d1dee11649ae8a8b00a2258c2f68a91121637c44cb847b00ae2b145ce8bc7120a01e476c839d05f6040c49890e9042238941b7840101ad015e4b18d69001a116444480271dee01ac02b83730d822ac202bc9631ad237c44cb800d08b222240138ef700ae01e66b48df10e261c4423a81032aca187a035c889004e003477b94f3211648ac5ca405780ae0e7c1ce8b7b178a491c3838bbf03ba2f2202bced90bda0e4c0818057178a491c3838c69177e2f240ee8b7a80af24c4874804101ae0dbc634821080a34d74548890b151e38f45458df1132e2a2403c80510bc617946018ac1178a3b3c604840d0c5218342da8aca80a32af45fb8bf517862ff471685eb088245f4206839d100a0944874847509b624fc02082710b764a1c75c81cf020d01062008a00807700244448027001a3bdc46e803d00ae00ec4848e7f24d20104035939511962a2c5448a8d1bf237c46f68a4f1cae11ec0288abd17ee2fd45fc8d1517f6233c71685eb1d1e3ef43df94f708ea36d43e4405188f64e5473f890910f601442f18c03180e217c3b187bf1bbe4464a528c6a80f32e642f18b9a80af00f446e80091112009c0068ef7007249a4020939511962a2c6f88ded00d6015c23d406b91ba0104934800927d5015e9ca803910de256c0288885262219349b587632885014633b8c1910a219441e0935b17b622843c48b8680770024006803d00764e54934888900a225944b38805005e3f5a028c027001a2374004803d00764e549348047100a1c1c0a140479ee61dfc21c403d91ba10d422383e5000900ee4448027001a3bdc8f288cb1516385c6b4804700760cc45fb8bf50dde4f2401e8b98808f011c7a792691d65011e46e8889004e003477b8041283e4c043be8f7280831a4470a8cd70fe222da01dc00902322a3c71e88dd1112009c0068ef7007601045fb8b67119e37f41e0875517a9010601e87190bda002408c8a8b1bda35a446e8889004e003477b804109ce3a1445b806f00e215c40358135203635bc98588cf0936048a020c0090232237467587ef019a1fc40cc8195031e01041df83c103ed010687e80cd0bda35a470b8889004e003477b81a3092a0414197829b0efe117497488a10382156431186170bee138425884af0e8208ac062403d91ba0ed46528b5119d500ee46e8889004e003477b8f4f0dde2a14a798a8b1ad21c1ca208c0f0023233c091400d804e222402080391cfe00340088009015229ec1e993951e9e00ec8dd80bd008e255c0dc803d18ee04640fb86492a9a1d8402891e51bfe05a2028c011001a10d422386430009011e00880090082003401d91bb017a02a49ca83d314f6009c444834504e6475c5cc8b9b16ee2e8c3b186430d66093421a827c807b045c7a789651102027c4b3899d054e3ab410f8b8102d20cc201dc00d002229ec0548f4f07a600244748889004e010473f80391c22108445b87bd05b60b5c99f85332a7a0d144b2895719aa259c63b882f00760a9c01e85d501a217fa01dc8e9078207b4a55803a807b09bc153876f16c50046444801100ae097c0238051007a03aa035c57b2355011e02b824d04be0044013921d001a23a444480411cfe00e43298047022e0f04aa681ed1c1e1d5408c876104362e9c4028345217601ac29487050b8a0bfc082833f0942477c24984310ae210d41f1827d0f723062035c00d008e383c0f683c10ca6015c12f801111d201044448f55219e53ac6eb81fd092606341f84047808e015c1268011004e2224410821b174e30045ba80fd1eea0cc202bc04117e6009c606800d00ae46ec5c7405780222e9c4448c0117c61acc1a28011004e48740068889008239fc01c84eb0c4e51048489285141a1c3c68b8c1f184a2e3c066877f0e7e553410985ac802322246008889004e015c020800d0022014401e8b8f1cfe2f8c0498b74807b00f4006405791fa011c020800d0022)) (q (ReplayFast.packedGroup 6 0x3ac615406b807201ac45b411d876e4a7a08cc2df1c2904562de8a2d1b6904464678e6c82171a2401c40ed8d2633aa051c0a301da022c6758693007103b601c87610146022c70a80051a6e1cfc5f082350eda2e32051c0a301bf00149fe40a3800a307406f808b007249c405140cda562022a051c00501462f3c066803901da2ffc0458b7300721a2438f8c14820b1fb470a4101807203b607393648147028c04540eb8cfe00e2051c039000a03ac0518d81184d03ae002808d11c230ba066c005017a307406680df8ece2e32066c0390116309c439886d04be4a845b992b1182a030c9308d8128a223345e783a519fe075c5458a911be2242c7fc839108de11ac3a5825305820c8c4c4838f0b064a1a061cc150d4a3e6a04fc09f02fe11aa05fc0391c2a22cc1198380817b00144148c2e814f039c1db823706fd027e0eb8eb90dc2157c2c1863704ea174a049ca9b1be6429a045c005185501e644d803880d71a4466b406989aa32c40094055839e1872028c16107b1013e38788a3100a4ea44608a8b151237b452787570b163aa2023c25b118900ee80580ee805f54445c640278462362a006c1d5039e55c413840059112009c0068ef7000a487401793b50076011c60b8bd1181a19ec6e685e31aee2a2c5478be31c2e35a471e8659009e00e428d8bf32342042c6e3830301e6072406388950289013e002800d182e00ec0138c0d0bc600bc9da921d0cf635dc5f18bd11b9a2a2c027908b0115013e0238651000a0034013907f01ce142c0cd86090296134434d4047801a001401791e0807700147d4402f800a22240178c00806320146918f8e805f009c002921d1112003477b802f06ae0d1401d8c17008e01545ba8051239a013c07580310486336422b40558c46305c328865900722fcc5f191cd0dda01a49428055185212c438782b31849011e0068005182e00ec0178357004e48744448ef7008e2f8c0288b751c1e4d0c2ec8a8b151e385c6b4808b1c7a422c3be803906062fca028c00d000a305c2f1834506ae009c90e85c3141a331c9e48bf321164da47808c1e808f305c2f18357243a3bdc282862b09d6491c8488d69183e2a2c02880eb077e2abc02385d880a3305c1e08047233a1762023c8cd26861ddc450403b804e0014606402f800a009c6068005005e00ec918800d000a00ec9a183b50bc6009c90e88891dee23045458d69182e48ac2e18be316ea02fc32c842f28a6039c4638c90807b26dc3da403b8076178c01e800d004e001401d83b5218a193401c86231c1e20a42f1921d11123bdc60b8b7517e6050c2e1870709ba283201ec00d004e00141da90c50c46383c3c188891dee23f4203910d19f249ec03993dd04f6062c2649025061a16aa01dc8e7076a178c0138005243a22240068ef700762f8c9158a111ad231dc545803d290e232c60f843527da1ddc20483eb11424f7424781371c0500f64448027001a3bdc002803b17c648ac5088c7711ce0ed43ff9367007a2e3c3b6824d012631345ba8777056603343cb88a118724b0c430403d800a22248e6800d004e082c47e8054807700140068c16805f2e9c002c889004e003477b8009005e21e443e887f068a0d3400280ed17322e747f28b9b1746233c4608a8b1ad237b491585c3172a2d7432c803b11ba0f0490588a10ec2510a01dc02f069a0014076834511122e640068b9d004e2e6c43c80091fca3bdc5d188cf11822a2c6b485c316ba21fc9158b950cb22a3c71e8e1710e605c43c4803b06062e5a01dc02f069a001407683451112009c0068ef7173a2e6443f887900123f945d188cf11822a2c6b4922b172a05c43c48b9b0b862d7402583c30cb2422c45c8b9f012223541218340805f00244448027001a3bdc017887707a62d1477c88a501da2fd45cd8c09100a00f49348bc51d9e00ec912862b15162f5c6f88ded21161034602861114ed00f60048027005e22946048ef901da2e6c4448bf5001a2d141e988771dee2f9c312803b11ba00f4742804705361ef46028455170500ee4028ac1178a3b3c1ce9225035a2a2c27784f11be21aaa017c0091112009c0068ef7007611649ae8a8b1c2e37c46b48051007239fc4b1806b013e029c1b9802f01fa4b141688b5d08821c4c28b402f9dee11649ae8a8b1be235a473f8e17013e029c1b980f30072258c5478e3d005e01e47b7941f1ade02f485a8b950e0e096a05ecd8d17ad01e60178079034e1c1c08a40a78c3224143128bc108822c7204fcef717ee2fd45f28bc317fa2e649e48441081a0bec5b3824101e62e0403cc3c303e901ae0048889004e003477b80ed00d601e45fb8be50dde29bc1204079801203b4035800d08b2009c80c8589111239fc77b935d151e38f45458d691be2385c38987110e0e01e447e8a6f1d1235dc31e40798072303c5f58ac9180a2c6431289ab21ca3754081867480d7001444480271cfe003477b845926ba2a2c6b48df105a2270c39b870711fa0a9a028c00900762224013800d1dee11649ae8a8b1be20144076806b00f2462c5fb4079951635a403c80091be203b4002888900d6099c00680271dee027c40280a7151e38f4545889b0a121fe45b340a78a262f5204fc009001a222484581bc80f3009c4448bc3178a170c5b0806b99260eec1a14051801200ec4448027001a3bdc22c935d1516) (ReplayFast.packedGroup 6 0x56a141c5f31166385415283ec84ff178ca8f861884f721c4009866484ef0d1c0ab89632a0909ce0e7844508d501d62a0853d00e906ce38d80dd04b234ac06281b3113d09be109901084db35843934269866e0b7a133cfab04e10956200836c837309d489d40b1816206e2125c63b1e6509260dd8542848f0fa41528e1484830d2c241423f8eb21d7438884f2847710241c0837d076208f2115c5a7188508a620f8ee682ef1a4c0bb421b818e0472107c0c71d21011602284a31221082e52787aa83fb280c7fc80f5022507e622882f083ef1c341a7839083eb26241914141877a03640a041719d521ab42a0817083d72334930401b80722fc42ee801a83d3094c21e83908107020c4c841e381c632220eec7332199071629e866483870ef47714009a72a002497741bfa75638420dec33b295506ee24189e4837302b41c941b7843e3ab2057c0af02fa056a0d6c94d08a5069e01c88d1068e229c3548f9f15162a244b18a4f0bba198c48a8bec8347229c3d087a30a7e150429e8293052a0a3c0cf895913fe068c8e582748347229c28084530d6e47920cfc8a706aa0f4425188cb0d6e114a0cac4b90b7214f42b541758e0e337a0a3ca89138e2a2c70b85fb02fa199a0a2c80d0492048209fc707070e37fa09cc763148629946968e8f0dbe04d6251902682670c04107412d89561cf2095c97d08a5030606580d300e901960098d06809301246c085cb083e4bc433f80691e5e23349348c151df20192034cf2f0cfe38541528ecb018211e40da8c8080933cbc46692690b963604024867f243e3054032cc2717c22dcc60586a5006101269348d81184e3604028806524d201a45f08f2f119a49a45ff8c1d13be06340248c0a80d349a45f085cb24d23054934813480cb172c9348d81162a4c3c028cf2f119a49a431f88af00a23854348867f116601a4032812b263501a615293e323c604fc2a7831280a33cbc31f88af0b9601a42078e150d2219fc0c482a500a2037412c83e908fa11e40a240518c7e131c27b813921c6533c028812d0a5901a631f806924d22eea095d26927fa1e4c0c64065877a19fc2e58f2f24d21a4c70a8691031222cc19a81330c0e037409c8065001e1b3498e940b29ce1684095862080cb043403281c5026e188209cc4fb1d0104ce19a83bd21c60aa40ba8133099e12ac3dc901b0f163df413f413384b20312034c67f0b9601a41de804b01ca311c3488189299e04cc8718147098e0962099c0dd09ee1812034d2691e5e23342e5807b27fa1f6c03484d50d2638540c488b30e8646f43048489026e0b4c56d854f0a5a3fcc09c8133104a4c7424540e581ca06120c6c7db219a1cf426b84cf0cfe03b409f418b919a22da0bbc6911c2a19fc92b817707f506263488e150cfe0a8c2424185877a43d20c1c1b30376052204fc09f09e505c645488011d520dd47d588370a3e3dea0b5c805083905a640584528297489c4614143889a415a09bc4ad09f62c02091c7750f7e1c0c4114101800a302a077c1990ab503b61668e1481d70e9c63440e999ae4b32067c293051e03ba051c29508e9027e4e9842a80270014009407993c209c2035c2cb14ba1f3a028d0a30d99004e03c93fd185600e400980ed119a00e4035868928e1004e6158537007221b40288b8d00262f8404f80cf014631dc54688c10d12030a051cb8d014621bc6ff409f80f22e949fe8c2b01d6302c05187bd0fb61f946118c27272a02fc60a8a7b249e2f3a009c051171a01e49fe8c2b01d6302c29b803909aa004c611880f0a7a14fc2a08ad5014614dc01c887110de21b470a8689056a540c60a86a501e24b4c5458a89048e37b44e387570cce13847a880ab045e11d40a8827080a301e45d293fd185603ac60580a3013e014456a87bd19d61f6c3f281790832108c6119395184e2eec5e7853f0a7a3e7c0ab861d0cc23a62028cc2b00721a2429b807927fa033c04f83f3185603ac6058ad5007221cc438886d182a1a944608a89135a271c34888b319ae495c17a8bcf1776308c21d8050819f1ffc40782f6813f01e49fe8c2b01d6302c01c809f17c21a4c70a868919d608d445b80cf0ef63222067c0a310de21b460a86a51ac621c461388ef100a16f4018845f11824a1c5458a89151a37b44e38e570eb2199c34f819f02f60b9426f40bf83d603c204fc07927fa30ac01c80358f021a4c675803480f303ac6058ad5007221cc438886d1856033c03c8c27256249846c08c15119a2f3c352869120e204045b981d7017e51440748a9b074a01cc5448a9101260ad409189c71216094c04f86668263039c70a88b30239042e6f690c280f330ac01c8689100a042c41480cf04be01e460e8c2b06ae03ac6058ad5014600e42f6887110da305435288c115162a245468df91bda271c5278e571cee29dc7d5858b093e04c45e788ef060e49cc61187bd1d3232147418db503020a240ff851f1ef61cb410986c30182402c5dd413590be2ffa098cc2b019e00e4047c691011d042e61588cf02163052093c24d0125048e4388a29144e271c6608cf10b362eea067cc2b007238545c68c2b01d6302c01c886d021630540938bcf1b02309c0918c77151a1a9406741279856042c60a824d01d6302c43983a30125048e12680a30a6e21bc6ff90c30ffe2b82067c805019d01e603c8c2a81d7))) (q (q (ReplayFast.packedGroup 6 0x116466b4243888e0f2c1c4830d07923a1a0a7c7bd06021efc3e287c70e32022c244808105aa0db4451870905960c4400281f3088e2a2c5448a9123ca37b44d6890b029e0d5c24983df061a456c121849b0a56148c4c5827107f2075425383d889370a5424d42438e463a3c301414f91461c641b6870903e62a2401589ad151635446f68997088e479454887c70f8a0c441728f77062612ac29180c104e20ff47c38e4d22620f64391814f05b60a4c13e8d2d048613a417e8655032d12ae38482950432126e128892a8927233465283888077228c2ee896323ca2874224844b007619921efc8e119490b561e583b883cb0c341a382e510fe0b2c18888b720e2116435281e509162a22040c7190912022c1738d81010106c64e38a4f0362198c14b41b1938e26b41ef879f0cd1028e45181f3088e2a248f284a1135a3e342f5827101460f62040c08b05ce0204232419785ca0f141a286ce81db0c0400282d5027902061c4830d01160c0445187c70f8a1efc16583110d4a124c00281970102110c4648a8b15122a3c5488df1138e38f448580ed03620b8400786a5061a110c4648a89138e0b9c13d8a9112162a2c4cb83610602228c38482db000210548bb8e15059a0222076c2cb0d4a0e24186844311922a244e3827b1522242c5478e3d151637c44cb836111461c2424d82db05ce2104000841522ee03b488d40018d4a0c3418882e5078a279c00080410aee0a1a24dc08107120c3416583110363045c0eb8eb90dc218dc0dc82b108d611bc0bf857d1d61065e002808b05ce124c165838906021c240cb8361060214fc35288a311822a244e38a4f0cd21eac0a682890d22495c1f74197800a0b2c3528389061a0c0445187c70f8a1efc188826315162a245478a911bda271c71e85d7032e4a1c24d81b90b8227d44fc838f13da054433385e30c72111407c81b0832f07540e7819689371d942868d2c89270b2c186849b061a10ec1e582cb0d4a0c0445187c70f8a1c2418889ad138e12ac25e80130f3e12b4333849323c912f616586a506220c043e287c70956293c4e388a30e120a5a255c9c70d4a12aa256c87f0cc60f8214bc7ab0cca0a542f482968957228c40a88170f3219a40ab8153032d129e2368293064512864e389ad2016054c57e449b95120792249c36106a60a9a245c8a9138e122c2a086648917271c4e4904306a61722244c30105fe1efc16843d5949e271c43f887d10f21ea41ea866a890f13cc242c9d113aa128c7b6832889030754014447f846a09a223dc8a91c5224345218ded146e271c5278a670e561e8464284131f5620dc2a08f7b03f604fa1d1c3a3062511de1a38fe0806f13142e680368023221c008413f85c604fa02fc88300bd0c9e3eb832680b3016c02c4003919e000a000c3490001071645481c480db01b485844738cbe1a5a00ac65f0029005e32f801682df197c2aa410182de0402238c6850201119e338810082cf059c080416d82da0402232c67f02011166341810088af1b1c08044558cf20402228c551020110fe3628100887b154c08041a98a960402010c021035104fe15b851e80bf1d8c2b2405980b2017a067c8a9019d02fe3b3813e8007200405f40018002000a0a2c44d028910e64438700828f17740a341278746049a219c8ab274d10c61b9891c871b220c1c6442f8ef63692139c8d304e507162ee81c4832b1f040ca40e980e203a2060c021018102266618088884f234c3d6441d882a1e321b2c8e306c909e63c08278883322947294025804a1b42208c0710821039632780e48317062c04540238046191220bc8e30ea1104e45486ac87e31e04a8d4173910a05ca13dc86d04f50fb62648d3e87c719cc08043dda72a0bfc18082d104c6228c9f28c8487a70bfc189876b07390f46402831100720b9c18c8dfd0bbe14ac4c589d109e6161478e43cf914e23121e6d1d7078a0d8417f82cb05ca0c344538f5f07ea1b046fb8a89152226b4485837f07b2010423480b5056e07fc65140c584b203121e4c3f527f1001600292ee8037001400d43c5800a4ffa017c005005d0f0e0028e668783001496740c3800a030a1dfc005079d0eee002940c85f3001417c43b9800a0f12029c00500a50c660028318876b0014a39409b800a026a1d4c005159d0e960028dd0873f00149f7439d800a430a1cac0051c7d0e4e0028de287170014a284389800a51c21c3c00526b10dfe002938086e700149e5436d800a4d421a6c00528550d0e00286f28683001470e433f800a4c6a19ec005261d0cce0028b14865f001457c432b800a3d12192c00507910c4e0028b8c8623001456a430d800a2f3a181c00511dd0c060028c2285ff001461342fd800a2f8217bc00517fd0bce0028c2c85e3001432e42e7800a2fc2172c00517490b6e0028b7285af00143c942d3800a1e2a168c00518390b3e0028c2e8597001460a42b38a6e19a2158c0051f322f3a154c0a90115042e191848313190366002810a818b036406242a7800a2b545dd8c2302b2054c03a42a3869a41b46db429f85ce36d2018c8cf00610a6e4678dfc852f1724334405583aa0152067c7a3019e1e82106c20d1d5d04ae095829682e33a3c0b842559266041a0adc8a5068a0e7467f86c10b8e37dc5458a8906e6080c4cb89c70cce199405a81a5094a120c4a780af04aa) (ReplayFast.packedGroup 6 0x75c1c4887300f20c04173839f00860b9403d80d10042007c2b385691a39008616282c722d234641b4401f85960c341a5838910fe21cc00f802080870b9c065887d10e601e416883010f7a010c17f830301161f0c3e0814e808720a4014839f05ce0b6c065830d00ae0c4c1d782cb03ae0e2443f887300f20c041888043138a468c1638a8b151e385c71e916723960182021c00500f20b44021823901960c341658389086a10ec1b0808b19f605340c780810599010e03c82d100520e7c16d80cb061a015c18983af0596075c1c48301041e1de417e8043071627148d183f3151644cc1c0420f8f7a1cfa02bc0cb00f20b443de808b041e015c1b083470523226c1724057875a0c0c3bd8056841f083c077427d88e20b32107c029073e0b9c03c808b01960e2443f887305a20c0411b83b9005a031c1c582d483cb10740b1c41506fa0dec8e8820c818b04f4656922a805300a4173807905a20ee41a282e5083a022a014c7bd00f20b4401486230bda0bcc165863105fa0014065838910fa0c041dc838b068a468c1728a8b085a37b418981e51bfe09343b083d30e7e33e4203823100e6058c06241e5899213dc1f6873d06261d846ff41ad878a10b41d1402980f2022c0658389061a0c040f28029071606b4439887f0bf6468c548890b22860e6c1ad82e518e210541dc41e581960e24186887f10fa21cc43c83010aba158c2b485f713fe33045268005234639543d5843506c20a2492b83e88053022c1c4830d10fa21cc16882cb0f7a0e2c01082e5005220a4181814f929207941b0402990fe21cc18887d100c2296452e8a5b03aa053c4f78a8b151e385c71e85f7005212cc00e402181160e2443f887310f20c443de834706920d2c0108829234601845458e1729c500861b0838905fe0c0c83788b715162a2492b8e17138e1164a7185fb004217da0afc005118103e63e187c104e101860308a5f0fa1032e1dc80cb00f20b441a282e51b1610241d98027105a064c037808b02be03e410640ef868a0b92065c07905a20d1417280cb01b3226c04540cb873e0b9c03c82d107720d141728e7506260b2c3de808b07be124c17f834505ca21fc4398879060209343b5935b01b24b4c5218a8b0d4a331c870845908e217ec21a820f00e5020643f88790d4a2c1446040798f7a1c64045848900f20d8404088e11d550206065834506021f143e387190116020403c80cb071617b41c4887f06c20db43df82e501de09f401680c705220e7c16ac1ad0bf50a4601680c710fe0edc18982911516468a148c71906da0a4213ec39b06c20b9420a830111461c241bb815f041a0b540c7814d061a0b2c13e807308b21a948818a9a84fb0c341c48e910466116c170827c85ab063c00a822d059b1164039427d86a20d3c189818f042621fc38c836d0bda0b2c188823d00e211cc2338101092e007425189f9050e09f40ea8a8b151e2a446fc8e171c7a242c7c8846b05fa00a436482f30bfe13dc25884ae81df01e41b0808b082a0c0404080cb071617b41bd837d01de057c10691d1059a01cc22c8017002a036a106c3ef1bea0832166c351069e0df4063837b061a0e2443f871906da228c165831104660b3411683130e4e036c1708497094609f454582919c2e37b42ff872113b909f6213860108a506b64ff8cc12345057e048820d011103e600b8458803f11142219093003e1a9435781ad02bd007e06883ab03ae111422190931b221bd43578a09003e100449440cb8e32022c03c836101020db418084890e121ef400284ab05aa020406585db05ee001403c83610602228c38c848901161f1c3e282cb0f7a03e435788cb15162a246f88ded149e0a4413e83990722342c3b087650ece03cc1cd84e105fa0c4c08982b1078a191c02581491622421c310429185961abc2ef85e1000a0d8418088a30622093412883130a46120c138897f20aa320c2c585831b761d840898389061a0754943411391c20cec88e86f881f3176c17b85df0bc21ef4384871906da0d8425588a30f8e0b2c18881130d62232c5448a4f01f20944241836681f3228c16586b111962a2c6f8819d04fa0e641c887650ece03cc07c839b05fa0c4c16d86470096126c59c41138f7a1c2438c836d09560c442c8811318ee2a3425391a28227176c2ef88a30f8a1c246858daf0eca1c8c27989d113aa278c29583290a860a44641892b14ad032e0028719011601e41b0808106da0c0445184890e120b2c18887bd12c627244ac8a8b148627fc26386b10d5e0f948d186d7092654742fd82e50e4212dc065811322c10f961b08435071623841f244c78e121c641b684ab114647947ac8435119a0e24249840f05ca0fac238845900e60ce4a0d84c59eee0c4a255c8a305961a942ee91e51eb2258c21a8389143a103c553904285ab126c1c5414f9146109c2d388c280f31c6404083010912022c3e387c50f7a0b540a7807905ca0b2c35286af0d621c641b683010e12001424d84aa897b0c44229805304ea08647c344ab91460e241868e5508760fd45458a8912c635444d685e109560f6203cc2cb0d5e1ac435282d50e320db418088a30e120c4424983df061a10ec00291a315162a244b18d51135a293c2f0807909570a4c14a805280f30f646cc83f900f110fe22b843f001d129e46683c90711126e47083c9916e)) (q (ReplayFast.packedGroup 6 0x271c245904306c203e60a683ee81eb1acca2040d985ce00e45458a891c2e4ddc2fd82e5018e41c47e040238ef606c2005c00b001a1154045400b801603641738039001a1b4c18083110f7a1774045820f061a08ac24482ff186223341c5906f1516385c01182e51c221a3411c939f018e370c2ff4023a0de2a4448585dd11522a241bc8a8b1be2265c3e087c3068a0e1c8be840d13923e347db80c101f209d41b7847512ba008c13080ff01ea076a115c00b011643ec006420f8016022c00687bd081e238c45b400b8016022a0d8cb35062503361d082da8017002c00680cd11d60ee41b0934f01b20b9c01c83010f7a083c1688f4f0792111c2ee8963151622044c387c70f8a20a422f86d3062206c41f083d902fe055c1388275152a235c11541b19052117c369879b12c6479454586b70d6a06c2107c00d14f6002a0d8c79b0526310c1c78a9311ad0336005800d02821222005c3b906c24d3c06c82e700720c04188830d086e033417283c507ea06c424482ff0e321f0c3e083b5272a41bc0908a8b132e35447dc800b0d2906c6045800d08aa0d8418680cd05ca0fd41e2843707724d3c06c82e700720c0418887bd0bba06c4387801b077e09dc23b89631462290c4c980d3135e094c1288e2507b2084c162879b04161f1439180c104e21d5c276838e8417357416841b181b20b9c2ee8361061a4d3c01c830106261c3caa240cd801a03341b0830d086e0ee406c800d06020bfc04583b502f741bc544814f803611520a0ca7b011503660068689011501e6165830d07123822023c76b062500ee1be8381046e0c9201bc73f0e7a2b6c511857b11664184239402183ce050200fc2cb06220bdc1e08046801b00841738039003e01e416883010f7a00ec06c800d006e0e24065808b025b029c18180dd80c210fc2388459116601cc11a829d04d101863bd806102ce1cf42bd842e80c31dec1f1847108b204b42ab94ff00e6166419b8f3e806f1ef403c82d1003e008401d80d9001a0c04387800505ce00e445180dd0196022c01b869908e21164039823528d603a421f82890542017421a83e723460f8c544853704150176883873f0e8605b408084670f0212a49c5800e801b01e4168801f004200ec06c800505ce00e41808361001a022c451870f0f7a03746218a89005626b454589631aa237c422382cb06220f2447082ff0f861f0402e8e4d07b20a4c14a8523090603e42d1817b029d017622388a30f7a11c422c8073046a03a414483e102fe03e44a58523027609448f9400d86c2097c38788a305a20b2c18887bd061a0e240458c4315162a245488d5112c626b4527802b121600341f983f5058e0fe445b82e508e21164181823700e620a4134806105123eca006c447114639341ec805d05260af414a87c1090600342d1814f8d5e16d4943405d8bc20f641ed8293057a0a542918483131229644a783230fa211b402e81cf02b904ae194805313d6215206ec8cd0792022a06cc3010e1e0014173803911460b2c2ee86a523ca022c255844706c100ee00283011146007c01d80a386260e2c12680a2814f22dc22c9256807700ec1b083010e1e001401082e70072007c3de80a7119a022c25583c881970bdc1e0945e814f00ec1b0831306021c3c002802105ce00e4451801f00f20b44165824d004e10d4227844d014e337c9698daf0bba17842ef85db0d5e290c52584530856014c68b8a4f1352278c49e8d99051207ec85e82e5005e45c47568106814f00ec1b083130ed60bfc00f800500420b9c01c83010f7a022c01bc70f0956126a013c313049a001418088a323460484545839b074e00bc6f682db081227741e98d0b004e20b41be87610eda138406d803705f900ee1898301000a008417380391146007c16587bd0076111c12680a301160f2446688e128721dac17f40a3861a0e241d1812080771c3c45183110bba1a944b1888123ca00ec50e844b08920b1415e90430cca05642a0853f045e24ac02940218042022a02bc289217900c6176812a8053133c39e4021804201e416883011146007c16587bd00520eb446688e11c2a11940bb82ff272a1a94a2e8a8b15122a3c6f689c71c7a09ec7ac85e305ee010c01a823505fa22742de8031250e1b7416d81c90c4603741de828480870bfc180935b062500a61b0802100f20b44180801f059611943528e1508420ad444d82e511460c443de870f101e360417f818b0f82373c54489ad138e293c13d829713921e7c29f81b1095a0ff427c402180f20c0400f8021000a0c341c480291522242c5478a89149e271c4d68a8b1be20b6c0458389061a0b4445182cb0716010c1b08db10626029c17283c51f3e439c20683f503d2450c7df80b504a20f643cf870f11460c4423280350d4a09ec33282fd0146127427485670b2d010e1c5870f01160e2418682d111460b2c18887bd083a0eb417283c5060601048a18c6910520184189855d1f66495c144847f1c290086045807905a20a4418682cb0712015c010838b14710086045830100f20b44021830d0596075c1c488a3062200842b384650d4a0014943405786020e244de8cc10716468a021c30d07560b2c0eb838910520c0c1d6836108760fd44e240298882468a00fc07905a2007c06c80ee80430ffc2008060803f00a416d80cb061a015c18983af0596) (ReplayFast.packedGroup 6 0x188c32380f305ee138c0088d6901ca51a20a0c2e5068a0c047a78dcf11463c5a08acf7d29890306323804b238e08aa037c3c500de2334017806300b601ac06682cb05fe0b941a2869108b215ec01c82e70bba2294352829702820b42037c69105ce11642ee80390af601bc1e2802f00c6033417f80c1022a0f14017806300b601ac06682cb06e61a9418c81418f021cf208ac3c5081e3e92060c69105ce11642ee80390aba0b2c17283450602002c400870f1152258c4ac8a1d14a23aa425585411152002c3d189ff0bba0c441b08295051e058415380c10d4e17ec06786d907fa061a066d4bd0199044615293e303f2119c6dc40838c62233c45286a50bba0a6c5158a29144e385c4e38cc10bee19946e788c1021212e4259858f1df501ae04582fd05fe0f140a188cd11c60b2c088836102fe00e417386310b7a20143b482e50622016c0318117005e097c1e2845f02a60c040b4804514562a2c6fe80830d4a230c238845910ea21dc03982a5028203a416882131891011640287690b7a05a4161869f022a18c470b89db1bda05c47098e8f01a601ac7dd84b5008a14620b4c6310b7a20143b48a6714da385c6f681711c7a384c0698dfd0dce1ac40b441158c6216f440287691b6a04545338a6d0d62385c6f681711c7a384c06986e702d305a44af81d882a720143b483110f2a228c387800b0dda36d43588a6714ca37b4015815282ff0bf43b483c500920c04005800308c905c66f68e170c6220143b48e130bf621dc43d86ed0d62054a088c2fd0b7a20143b482e5068a0c44017825f078a117c22388a7199e04445458a89151a002c70b8ded135a395c3ca80491d1e1a7c161818105ce0f841ec863102fe0d8c0358fbb0bf101ae32d80e100d5050e04582fd00b60f140b883f319ae103c1b094bd02850606736883b0586002c17183210f2a1f7414c41438aba0bfc402876906220b2c1b985bd199e2a2c5448a8d1bda26b472b8e4d0586050c1e4417180b622dc04541699d1e054c388848282a73a3c3ac875704a613a20a1c76902ae054c0ac8275050e1b6c74784830e2213943ab4141866a102c15295088213050c7618169118103960a18ec31182202c26f40cd91c652ac19a8e108177042403b405b878a00bc031805b011602ce19d8d1111c2070a031c0cd05c9016e0a082d101be1ef401783c505ca0bfc07282fd075202cc02d83010fe64e547a781711146018c16585bd038d02ce05d837280b702cc02d814101ca0bf401783c50376060416541bb8c620b9c028808a8167016c0a080e505fa0bfc16887bd005e0f14059887b011606ec1b982cb0432014417388052269086607282fd05fe0f140178141011606ec16585bd05a20ea41b98063016621ec43b82e501be1ef41809395038f21646da829f14ce29945318219044237e45278cc10e521e8c48a858d1b9d06eea6c81708167022c07282fd05fe0f14017814105a2016c0c082cb0b7a0dcc1d481170f7a097c1428063016627645328a891b6a3b0c4059395071e01444878395295902ce1e2828500b6050407283a905fa0b941a282d101be1ef44e48f4f00a20b9c1ca80b2817723340e3808a80b700bc1e2808b00b623340e38372816728dc663824f1fa1016e1e2802f02820b4407282f701160a141d482fd05fe1ef403180b300b639bc5468e57100a050417f80e50752022c3de81bb106902ce2d9880b1c6202ea031c2850f7a20340a18a89151a293c72b8db5106e0b2c18782e311c63214a5580630601016e1e2845f005e097c0a080df05a20b9407282f701160a141d4834505fe0c4408b87bd071e114c4988989037608bc13c85db0bca179c25182190e5628d451f8a3719822674532883d064e0b0402d80b306e109e64ab896318da395c545872b107a0884193422f822e114c17b831108be21ec7a78521188e1f8c081817909be384417b82cb07820cf485786e483770f1407282fd05fe00bc2de822f059503960178141078a03940c0c2a902e308bc3f940e58a0a0bfc172831102820b4406f87bd06e60b2c0458291050a039418093951e9e0af40dd85dd0d4a3ef46e78e9915162a2454683dd1bda271c5278e5703020adc0b841bb8f7a09e409cc5050622176c2f085df009e04e451b8a4f23921cac48a82190376432a15ec345139225644ab8f5714ca2a2451a8a53106e373c621872b1c8a1e8c48a910904321632072c3c5005e0504168808b06e60bfc17280df188e03941738471050a0b2c1a2829d8bba1a9414bc707100a3d1a148c141059d0a1645188a5060211c4623427988ca0b9a117c8e3038f071c708422b8c8e1e9a0e3c33505ba52aa0a0c1c7005e0f141cd81410da60dcc172834507420b6c11582fd0f02081c173808b0fb633ac18088a3115e079c2118719091e10d40cc801f0c8e3b5a115c22b0fb6022a115c141038e0b941d083c507360c049ca808b11460bfc2de82db0da60dcc3de8ceb0846079c11588c3151a395c41c830f115e1252115cceb084610d4457848e82830b2c0a083c48387108c0e141c78fca022a041c6b10d5e22f445f883b058644240418326830711d42bc410d821a0784a75818308ae071a084c6550f0e0cec1848108841f17e4258879d0a59008602584c9004209e20edc035011506c62ee88a30876232c54489c7038a122a07fc5dd0622)))) (q (q (q (ReplayFast.packedGroup 6 0x4664dd8e190626084c1344001805e0c341728a9b1522242c1a28a8b132e43a445285ed0e0e0002086c4650122037c34485ed05fa0b4400583011e9e0b2c086811705ca0c34452802f07162a6c1a28a8b151a2a444cb890b21d2000425d853d0b6e2552086c46502171a24165833305b60c340eb914a81db1194076809101be0c3417282f705a20d841a3843b014103b60768e1508ca1a2445282fd05ee0b2c2f18ecb086a35da076c68905fa0bdc16880ed05950416186819722ea264a031c06302da2bca073d00d07dd033e0188c848123033c0bf81688113072c086401585420fec044801480330e04116838104660eea00bc0192076005c0488ec90111033e34480e7019e0c0c18340e7819e0c1c18686890596041407384651c2a22cc09888a515361a941898a8b151237c44e3810b1b620d82085c2a508223f2c0a682b3249504161c580cf0d120b2c414889b061a0c440bc82db03ae119470a88a515361a9415a8a8b15122a446f889c7121609ec237810507720c640498e2d1d62049c2f58251021504163ea8189060e22cc70a8791068206d41dd40cf8d1204149ca889b05a20bfc18088a3061a11048378a89149e3214548890b151e38f44e38a8b1be237e42ce8313078e002c0328f4f062205e42f682cb019e119470a86a502320b6c073811c8233150429f853d03ae3ae43fc846f1066377c0fb813f0981033e165844106220fcc20a846b04e60d840ea80cf08c90416958830111460c34220889b1e9e0b2c2328e1515361a9454489c704f6041417b871f0bc644ac16d86670772039c0a68410820b0b2c23286a5061a2a6c54489c704f62a2c6fc8e15084a226c7a7800b05a204147f484b10e62084c8bb4105861a0b2c2328a9b1522242c5448a4f1c2a0414220889b05a205e416d81d708de0c3c21283011146002c002837522b60a241898233023105fe95883b482f30ac40738141029638520b4c1eb279d052e212811c82830e8c1864115835e4542086c1d10c39035e05880d682033d3c18882cb05a20c04005880108f5036617385dd007222a43ca800b0622255c4b18a53143a05843d1406f86c20ee48f3404d8876228c46581b115120a3c5278374807f0134186880f0e1e115434482e70bba384415a803911461e540058311007e258c4d78a510f420dd42a090fb06c210ec0d882950d6e01ba01fce110fda237c1c18e1106c20d1c01f82e4809b228c407879500161c3c188810105b6013417e84550d121a34708803905ce0e942ee8a7d05a243ec1b080d90346294404fc3b912c501360808417009a0c4c2e888df1146203c3ca800b0e1e0c4422a86891c2252f40df803905ce0ad419c87ed055e17744358a7b0ec20b4404f86fb021a209c170830b060a0b7c1098c95146a330464e8a4d12b236ec81487a106ea104c24f819f21820d82086c2d100721e5400585a90a5a12c46ef8a35193a277204fc2e70bba00e42e888a30f2a002c1888491086a4a6c007859f0c46190417b809f0d660d8446591e506aa0d4c544814700ea0f52080c8df1146203c387868d19ae06f4189810d05fa1744708810106721fb43b0886a821b237c38788a30d1a335c0de8313101e1db4080cd8105ce00e40f6845506ca17741d982e5068a337a004c68d05960024352845880130dcc451879500121a44173800b0622230454489c7149e0dd414484590bba05843338361029a103c1f740038ed2000a072c2cb06e603c2060c40907020df41d886ba813f0bdc16d843506861024a5780fd062620c41d38a15135209341cb406f86c20c0400587a305261e8418880cf0a7e0a9c1fc903500a501ae0058301000a098c38793071b7615cc3d083750d620bac24f809e80c7059c05e8ee50201016e40282fe805f00bc1e2806b00b6018c04588e101760f14017806b011601fc19d839b150601ba05ec43d0f650256226881b04a6052a037c063005e0f1404580cd00d60f1404588e106c200bc19d805b00c60e6c04a8495091a07840374095859601ac1e2808b11c20c04002800b0622016c1f983c9088e1c3c45186a503e62a244d68a4f094239340ab80ce80df2384974845d0d724a6a035c08b01ca018c017806b00960f141cd806f1c2a0cd408a83c5005e016c0378e1501ca0b4407482130e0e0f140178063019a0b2c03784650d4a22941b980e505a2037c17f82e5068a025417b85e32256258c0a08f41086a28741b08e230505025606f82ff00a202f40058dcb1c6501be1e2802f00c603341b982e701ca0b4406f83c500de335c017806300b601ac06682cb00960bfc172834506220e6c0b4847100e60cd40bc80c1022a07244028707012a1ac435788b708fa43041b08c43114e2a2c6f689630b2239da04ac02f00de11c4039805b078a0e6c031806b00960cd40728179022a03a410982d10e0e0bfc40280bd0c8e043406f80cd0596025443b88c1250e2a2c2d78df91c2e37b43978f970bde083a04ac05b078a037c0a08319012a27ec0074179878a00bc037847100e60cd407280df00c6016c03580cd00960bfc1cd82f70782176c0a08319022a05c64fd8110812b11c40398095022105a61658143914a0a72072c3c500de335c017806300b601ac06682cb0a0a0bfc172811708be0e6c38c83f10f02081c0c5807305ce05e40f38471033222943528ed71d3e) (ReplayFast.packedGroup 6 0xed401c83cb01221f6c22a80750d66056c172409187960e2c00082e705fe0c34188801700360ed4369803900160c049ca88a320de2a2c5448a911be235a44e38a4f1216024417284550d66071419882db085a0c4c18f90b308d211bc20282bb0f461e9443e853f2136068415f4091a0de176c4518a8b068a1c3c4b1401787160b4400082e705fe0c34188801b002e0b3c3058505076a00e422a88a50bba20144618a8b15122a346fc8ded138e395c3839203012a29dc73b8e8f12c600ac02c83450112024435b86652086017c24f815103061ca2048c707071e121c4b484b70ae9022645284f4810b11bc8b2846a802f000400b8033061a0bfc17382f706c2176c02d86a915160b44000803907723c4a00bc311061a0b4417b8085002e0b940448a8b1be237b416787070daa52943144089876a414422a40178112005a042c0170ffe478c70840178002005c18682ff272a0b447a78361010a0b940d38454810b000400d8017061a0d847a782d1272a0b9c17f830100164d3c28283b50da600e41ab82cf087639541e3859d15162a245468df9149e395c6d3872b190a20d4741858303f616fa032c38b0109005e005801b002e4e541678f4f05fe182c1e58505076a0c3418088a3009e0e2c83786e9013a2a2c5448a8d09e637b45278e5713a20e743d18e8312fa415200bc0170002002c1da80391e9e0b3c17382d105ee0b9418085db05fe4e5445182bc802f10541da80010072115470882b506020bfc173939505a23d3c17b88a315561acc54489c7149e0714642828901fd005620a8e1108aa342400a801701b600a200dc0010072006c18682ff01221f6c402806500660d8421d86a915162a244cb89ad013e0b941a383f507b20a243dc856f04de389204fc2ff100a0c3403283610d522a244d68a8b1c2e10ec04880010036059416b803305ce00e422a82370bba4044258856f013e38442fb85ff04360e9204fc7db0f720a241b083f307720f62032c01b012230c43ed8e111166019203ac41500e902461c582d100020b9c1c983a905fe0bf41da803901220b9422a8707100a22942ee88c3151637e470b8963192e0d7c2ff409185a21c1c17f880500020b9c00d83b50072022401988c3151611542ee809e81131054a6c80759c220196152826c806b230c45284548067229c2ca401b8602006c17f8803076a000418683611caa2a241dc814e80370ed4000800b06020bfc9ca803308aa00d418082ff076a0b941c5906f068a006c544403585fa1da420a800105ce177417e830d062200e41c5906f15162a346608e17128a395c0ca8835106e37642d983131d360e9415882db0076022406381290a2217f2019d39500020b9c17f830100160c341e583b500720ea41c982d11e9e377c51b8a651d0600d417284550bba377c51b8a65146a293466088a31eae0d24019403586020bfc16888a3272a002c1d4800100720b9c1c98ddf146a2934642828919820ed488d843520dd00ce6e7906f1006161c0d780ce805314e48e8903a80030004344838880030004344802900661f6c17a92b3060500ce000802901220c34344800b0602001401983610876019401a807a806700040148689075a15b418140298d12000401482f506060b2c04882e5061a11941a2812706261dec01990cc80530244172830d00160c04451802906c20d1c21d80051caa1c3c0328f9f070a2a2c4b1866308c900a618082fd012201d4017802880eb024417280d7061900a63448001075a0c0c002800b06021c3c45182cb05fa1f9406280f11512293c3d0809105ca1dec0148d890156010600980f11522242c5458df1132e0c34188838b21ce01041a2825121d201d2062c68900020314180809105ca0c3409680d786261db492740c586020b2c17b83c1018a178c23240ad86920902050c3470aee17244bf857f050d00060008689012217b416882cb0142182c232802f0159028604882e5061a00041b0843b068e0b4406f82f701421192000c0010122037c34482d10596035c348925701da17cc2328303114a1a943ea8e15054a05dc07c8a8b15122a446f8890b056a1c1c41482cb0d4a229431d82e5061a0c44017838b068a45f44f381e90836046412883130ec215dc0d9898d1b660b6a07cc8c5086a091a076c6890596024418680df06023d3c23286a501da2a2c54889971be2242c35283011146002c172830d062200bc1c58041068a45f44f390e90bd600141288075070903b64518cfe81af1a2417b83c101ae119445285e301da2a244e385f31c2a22cc33382a501f103b62f98465114a231421a88b3048d035e34483c105ee0b4404882e5061a000406f83011e9e228c06b8a8b1512271c23285e31dd6258c1a580ed0886111408285410a7e014a082c8a30cc903b604882e501ae2a2c18088a305ee11942f1896306960c347758a9112162a245278df900160c441e585050bda00143d187a10a82120c23a897f139632347bd873106ba0d6423440d78602228c34483c102bd000600080ed01221194168802f0bda02443058689059602b6352830d06c210ec17283f5114a3a1c082895315162a2454886c11be2128448580ad01ae3efc12a400181da024406f8465021a0b44085863f022e1a2416582e505fa0c342f983030faa00bc1c58a9b068a2a24000855d24ae385415287070eca)) (q (ReplayFast.packedGroup 6 0x3c400b8f5901022a241b0814d149e10543f587a280330c3400880190fca1c640078389000200e402f8a8b132e007c1b083b900460b94017807b07ea0dac109820a8047017c545801f06c200640088df1061a1f946af809e803f0064008805f151637c41c5800105ce0c34007838900460b948be801f049a0c4a00fc3450602228c38c8055003d008e00c80110602017c5458ded00462a3c71e800105ce003c165830d071200b416d81e51c120c94350802480bf0c040078389000a019202cc9c711521774332803f0a8202b44a7403f8bba331c01f402d88e21164039823903c600b202ac0330fca0372012c7e500c10066007800105960b9c00683011e9e006401286310083003c165800105ce177435288a3061a0c440088829071200e41c581ef1e82279c5448a8f06c20b944e38a4f00560de471e8415038a410c332814d0a8214fc1f784a30512174c40b87a2804b003c165800105ce00641688011001a0c34414838900721774352830111460c4400280f11eb229f40408a8b15122a3c0a380b91c2e293c71e8f050bee104c1ba85350dba12dc0dc8205051a014a00cc30111460b447a7800f0002003417382cb061a0c441c48039000a009431986250716019400c915b15162a2454885df0bc217bc6fc8df1149e242c398837503f60ae429584830c0624ec4bf8387081a439c0838fbf20a900660078389000200e400c8058804b0c04007800d1e9e001402a82d100020b9c2f085db10fe228c00782cb061a0c440088829071200e41c580650146456c5458a89151e2a446fc8df1149e38f4485837500be045c01282e5005e103487381e904a214ac49d898b020e073c04240258bc20c44414835700820d8414782950c0614ac64a873113ee1d9425f84810049017e43f830d06220b6c15881d7024207a404282510a56262a02ac0051e9e0c040078001071200e402a805985ca228c0ef806480ab003c00683011e9e001400cc8a305a20c340078389000200e4032915b15162a241898963149e0ee41ba841500820a241f7816723a20064166404d91460b2c18882f70782032c201813d04ca02dc5458a891c2e35a45278f0505920dd43d084ef040a0922020c415076e4d941bd80e308b2531a01fc9c70bf602bc8214011801e0e2400080390606004418682cb05fe0b9c02082ad05ca00fc1e580330bba1a940ad403f8022003c18180411966066c1568389000200e419f803f0851010602d800105ce0bfc00782cb062200443ca838900720b44167804d008222942ee88c1052e2a2c5448a8d010202e46fc8e171bda017c4e38e571cee29dc2ff86651f560164100808902fa127c56e4041809a003c18680110f2a0c0c1c4803b00aa0102026c2cf05a2016c00082e705fe003c165830d00220c0c1c480390d4a1abc358803b05ca01341b0805588b211c492b8011001e0c0c7d2404d8e0e229c21d86a9068e0fd45458a89151a258c6fc89971bda26b472b85df0bc205cc73b83d91f560bac25e404186c210ec1e6403f85b2132a01dc47108b241c47d2401180160bfc0078389061a4e541818301007600fc5468e57065a0c4c4518a89149e3aa41ba8a8f1c7a2a2c6f68997000200e417380110c161c6438782cb06220e2c015804d0ed20bf402a804106c20ee40378295051e148c4b4822500ce17c41cf842d035a0dbc1724067924a407c1384041801e0b2c1c4894900660b94017804080ab228c35286af0d6200cc1b083b905263544095404d8e1e36d40278e29013a3a3c09a403f81ca3954019836080230c04451800b05960bdc1e080cb027a250c00883b880770c04387800f11464e54005800105ce0bfc165830d06220e2401c82d1059e1b2c027803b0c1600fc5458a89151a2a3c6fc8ded149e395c6ef8da70e5638a462b83751d52149441b8e8303f6126402a89d112d625f44f182750446415486580d308021af201fc00f07120c049ca806480770b3c16883010e1e002c17f82cb00720bdc1e0813d25a60f7474c8fbd15122a3c0ff831d1c7a00ea008c71912920044172403b91460b9c165803905e60bdc1e085db09fa24944e480b7004900d620a88b68067029c2388cea802f0c04387800b06220132007c00f071600d4019801708a900ce95882e5068a00bc3ea879500020b9c18688df00720b4438390fb06c200cc1fa882b062611542ee80a512c6220403382a3087209dc4b389af15162674129837f07b200ec0438159020e28844c0893e8077229435980f511960bf43ff85d10f0e218201ac00f003700fc1804017a5621f5446f90fb1966006c70580171c21006e46f87fd1415005e16c89fb0f7246d40b7400f85fe0c3400b801b076a00041c5800f05ca0d1417d83130f0207740bd8300801f0bfc402838b061a005c00d83b5001e1f6c01a807515160d840d58df11b621e04189400f87160bfc00d80910c82005c1da8001060241bc5458a891bda053c9ad83b9062610540008781085a08dc01d91d119f60fbc6fa88411a02025c7be800f05020704310851d197240ec3a24091802e006c048802f056210b40a04091802e006c1da800100720c3417382f7071602441b083b908aa183c359912b15162a4484e89971be2242c16d8db7020602ac17283f5013243a4108808681570d84216809f9b620c4a048c00105ce176c17f830d002e) (ReplayFast.packedGroup 6 0x1462f682d101be00dc7a7830111464e54005860b06e60b9417f82cf057a0144282846500160c0402782cb0622040435285eb0bd213cc96989d104a2128a028c2cb05fe000e17e800308c9011601c833e806f01743ed80450626182c1b982cb05ca0bfc188802f068a014401c82e7067e018c45286a50106177401b8761100a09344608cdf02422a2c5448711089e37c46f689c722e21d748218527011202d42424051805e0114189837305960bfc23286a500a20d842238f3d151637c46f6816a80a30b2c02e84650d4a2294000805105b60dcc17f840f01f2385454782a51c7a039c7c7824b05f90176172804506260b4410f83c301be0dcc16582ff0622000422f802f00f60d1402e82e7049a1c1c2308e77148629245258a371a2e1f3471e89a902e606dc1b78c6922e2034c2fa88bd1e1d0176168831305ca0bfc036863b100a02fa022c07105ce00e412f879506e60b2c17282ff000200bc40280750fb601e40318361199e2a2c70b899700ba045c03e804505f901f600083f104f9011617f83110002117c022405d85ce0b6c1cf805c80f32294352808311820bf454587811c2e1cf46c493c909920b6c12c802080eb0bfc402834506e60b2c18882d1059e1c1c0a1804106c2229c2238ccf02422a2c54682511bf2265c4b18e5702e63ee4291826680e31e541b982cb05ca0bfc1888001065600cc06f82d1005e0d1402482cf100a1c1c31d8465115e385445286a5056a230414b8a8b15122a342f48ded135a386472b8e8f04263eac07480a1054a0d82036c0490001019e00083b308b220b2031c7db000209f422c806280bb034402e8eac80cb000420f894902c611e41f591d11d2209f2031c11108a201b202ec2131e3e4042016c373005900ce3ed800119620122011c023000200cc0318781115e09f422c8d89066a51ac12e805d08f22912031c2f1115e11643a184d90ade12a408783e280c326dc06d823d00e21ee4239843c807f22947618109129a00fa02fc5dd1365015e451906f100610d402b8c8480ab00042078e8b00a90166000840f007611c422c8073054a3b2c1f7847901f501560008c451d96474411d404b826e12ba020c00108e211646238073054a05c201ec08f000100b6a1886a508622eca012c0cd0001007e000841f230100660548000802b1a3c00080a911c6005401a401794f60002008cac70f45003e20a80351a22281c0c7820c801b14dc8b74001802e003c1c480010072009438c800d005e0c4418682cb05ce0b943528a9b114a17741a290930d82279c544825b0126080c4e386652086129405a81a509b624fc083400d801a009400b80110faa003c000803906ae35641568141061a0b2c173838b06261a9454d88a50bba2a2c5448a8f1be2271c71e86670cca01e40a6853705b61ee484b8b2d02662bcc40e81ab0e7a118c6d8819d082a33ec25880190b26215c092801f05f9009600b800f0712000401c802d004a0b2c17382d10d4a17747a1402d871200e418682cb05ce0b4417286a5114a177438389e6804b005c006800f000200e41ab830d05960b9c168838b06c21a9445285dd153610545458a89151e385c4e38e3d04ae199c03c82fd029a0b6c67d82ab1bea340422d819d0382007c2fd8019018e0e6c1be401f8c460bcc31084f712c100665458df11c2e2a242ee81470bf600fc05880d4802f003400b8011001e0e2400080390032007c172836100fa1dec8668023846a09f200fc2ad03561de459681a90ade2c9400f401785a20004173830d001a1e54007838900720e2c00b82e5005e0d14011801906c2229c1fa83cf04862a2c5448a91132e26b448587071c4a3edc8748e4d0056153200cc459001a00640084023802e0b941a2802f07160b4400082e7001e0b2c1868311001a0044414838900721abc35884590e0e00641b088a710560fd401289af13822a2c1ec84691caa0bbc15b82e903e900663ea80630045005e00b839b0282116483884710f6d005e008800d002e0d8445382d10e0e0ee41c5800105ce003c165830d062220a41c480390032188c1cf863105fa00b44628f4115162a446f8890b2332280c6d881e904a203cc189852b076e012c4c5814903920212016c00f059600041738019073e0044006801706c2229c168870707720e2c18683110faa0e2401c86d90d5e1ac422c802520e22704545847108de3954039830f0ffe4ce405e80db029600f41c040198022003400b8361114e0b4438383b907160004173800f05960c341888795071200e400c88c51e822a2c5448a8f1522177c2f08df1135a38f44859199140607a449282510906253c4bf813b1fee0f5c14c40198022003400b8361114e0b4438383b906ae0e2c00082e7001e0b2c18683110f2a0e2401c86af0d6211642388073056a00944d789c114562a2c00c802d10363952016c8a70e0e0e3c2298931129a25f413884bf2a3a17842c8815d23320f844d08a21146e331c3988503137e459a012cdf112c616448cc4023a4ae0fbc152801f88e201ca00cc1d507f211aa00bc7d500c610541f7847108b2524a006c00f00020b2c173800d0602005c318870f0082006200bc301001e000400682e705960c3418883890072006435285dd003e0b9400280f1002e3d645448a8f00b238f429a401f85ce177416586a50602228c01c80050e1e))) (q (q (ReplayFast.packedGroup 6 0x71480581610cca199c2a0815902ae014c10e824504110026000822911c2003a002c0050596000c18980010026002403f87db031a119417f8373006e1d8435282f70bc600341b0833f1e7a21bc5458ded0b61002600282cb00060c4c180801905fe0dcc0f880091b9d004e00280030002037c009807f1e5e0dcc01b833f05ee0f0423285e3115e003623288a50002103c07c8e15151200349f1401385ca000c18982d1043e0014165800b06023d3c451801905fe0f0c1b993951046048c0088a3520ca3274526806a800b004c1798001003a0084165803905ca0d140018313005e0c04451800505fe0dcc00f833e800b008417283450596005c003800506c1008600982f30002006c00ec07f006d004e00e871905ce0b941a282cb06220004010807f006e0bfc1b982f70782004c452825b0321008601c82e5068a0b2c001802106c201ec1b98007000b1a94002830080430b2c1728039003a0c0400b82ff06e6228c1a28003062600bc00fd0bb05ce177c2f0834500060c4c18088a3002e0bfc0a2800b007200040218027008e0934027806d1486292c22780530856345c4bc821512263ab478d4017800223843f28016803b0b4417382e500060c4c1888001003601fc01b82ff07860dcc17b83c10bb6016c126916d1cee046c226844f148613c418b845280370b4418082e705ca000c2624005800a1c3c06c40179d560002009c00300c61194022401195162a246fc8a4f0e56004c48a40038002000c53d8001002e000c3f2877b21e6238419d80511a6a335c45b40078002238400340038002005c03f82d11e9e007400182f705ce176c01c8017000201fc18088a30016238440791dd00360bf41e0878700de044c00780b30021007600b80199b02000200bc01900060bdc00b803905ce176c00e8301272a000c0008a7b0e1e228c1e0837300de3d6473a80ee803b00640008ddd06e6000c1e082cb0fb6005c17382f7004626ac198944101e60b6c17e87811b12008439e40178032000c01981db0602119400b82f70d660bf417f82cb06e641945478e3d1cd1006617f80190602200400582cf05a2000c17b831104be000422f88a3003e1a2416583c106e6419496980951d320f745458a8904a20adc6f68a4f06421b5448a8989131a004c351801d1eb1007e17f80190602200400582d10e0e000c17b803905ce176c00f82cb05e60dcc1c6804c803f006416882ff06022004383802500720c04005800305ee000416d834d01fa00441d8845502c60ee400f401180720b9401780108033000c168803105ee0bfc000880500323cbc2e588cd078200f409782e501be0d1423285e3114a0a5a01ec0030002172c79788cd05ee0cbc16d80fd0832119200cc2d100060bdc17f803905ce176c00c82cb07820dcc1c680410631007e452801e80630bdc17f800105fa0124173801905960f04064402380060bcc173803907820b2c17b82ff141a35a4545890306c200fc020401191460bdc16d80fd068a0b9c1a680d10bb62724440912d002228344ce8115088e2afc55b86cf057600c200fc6b304fd000e000800311c20cec011801f0fca1dec53890f3007a014405d807280a3000447087e51dbe3dfa01ec00111c21dec53887e5007a1a72011c00111c2107c62f8cda803f00040018d810046007c000800311c202cc05d805101be002c18082cb05ce0b4400080030166238417e83950eca377c51e8cd504ae0f2200fc00300a2017403880730fda007c13e407380020cec3c388e11a6a335c03b86f9055e0c2c6ab401f800601740388051003d01c6000833b0f0e238469a884480bb008c06f82d105ca0bf4173839500160c0416d87651bbe034451e8cd5143d01460018023003500f6000833b11c21d3c37c90f30616173c66b8c7c8047000c03f8000803f0b941738f4f05960b6c452834500b9001e1e487ed04f9000e001801f000e00f400140098d4a1192003c0231e9e0004001939500160b44004837305960ec417f860b04be117c173913505fa04bc0b182cf000d008e001803d05a20004001841f00120dcc16583b105fe182c12f845f00720b9c16780230a0a04bc1cf80510082001e1b088a705a21c1c40282e700720c441dc8c43012a2a2c5448a8d151e37b44b1802b1cae38f453b8e8f0bbe001ca3d83d080a3201445286a5028623046328c7080470b4438382ff100a0bf416991350f7a000420f83b1010609f419a8233044d0026001800111c60232001c001000629ec00180010152002417382cf00060c044518f4f272a002c16880df05ca0bfc188802f068a053c4d08a4301c239dc747802505b63fe422a85dd0022258c7ab843914a212dc15d84131d5207f42c6803123c90026344800380a200dc9ca830100160dcc16582e5000200bc001803905ce1a6403682fd0046002432383f100e606640c240238e1e0b9c01c83450e32097c451837305fe0c4416d802306c2111c7d0812115162a24128899712c6293c2918ead06ea25a44a340238596228c38782e7068a0b6c02e839f06e60bfc18880230d4210fc6e782e115162a245478997149e38f4756837503a60ae40e6406d8602054c17f400380a200dc180800b05960bfc0ed800280a30bfc1688037272a0dcc18082cb00a20b9c36582fd01be3d3c451800b05ca0d14167814302720af202ec5dd01ed) (ReplayFast.packedGroup 4 0xc040068361001e001c17f837303e23e82007c2e70bba0b2c006934f06c20c040018313062200e4352801305fe0dcc016800f1e822a24548815902ae1c5438b89c70cca058429f831500a5004e004800123820012006c30100120b9c16580051292005c46682ff001a0534007806700c9003e45186a5208644046e7400d8002107c67d820d08f224b2004c003062600e400082d1001201fc17f83c306e600341dc8361114e003c4028174801f000403f800307860bfc189887b100a50d4667400d801200140018001001a00ec02c88af04fa11c41d98d8b045a0184640400d800a0004004807f083e0dcc17382cb0072000c2ee805f13fe003406385fb073e48bc6c58c4708e64a9c030400d80021a9445282e7018232040a683b3208601544e384351e7100267a7830100160b4417382cb00060c4c1888039000a228c00482ff07860dcc9ca800d001e0ee41b0844710b23e841e385b50b762a2c54480111aa200ac10b8248801f000c1e180390002107c00782131b160dec1c091d119f611e44e680290069003e008872b126e015a006c00905fe228c17382cb00060c4c01c8001000a107c3528dcf1d323ef4544831b097e293c8f480fe8013228c17382cb00060c4c1888039000a001c00485dd0d4a0ee41b0806f12c6255c40b8815143a)) (q (ReplayFast.packedGroup 3 0x2417f83c306e6373c74c8a8b002237b413083d280130064003c001000a107c0048007001a09f411c83f6801b00040028009000e01fc1b982ff05ce0b2c0018313062200e422f85dd114a1a94041800d077206ac1b08761088e3d0479e87130e222a2c5448a8f152209344028df11ad237b44e38e3d01d647cc3ae900b0cce02d40d2808900a6121411f831505160552006c03905ce0b2c00280090002001c03f86a50bba107c1b987db13660fdc4ff8a2712e2084c1188239001a0e7c17983b31cba064c2b8857b009500360018313000217dc2fd86e10962031c04d8c8107360ecc12682db023e09aa003c0030626) (ReplayFast.packedGroup 2 0x22c000800514f6001434480090002001447180070986000c17f845506020c4c01c801505ce0d842ee8432801300149588007800a1a2400080050152006a002c007018600140038001001236041b980691136000c17c4009800a001c44d800708ca0c047a782d100160b2c00183130d4a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223028 : (runProg 6 (evenMask 217) (s2223028,get4 s2223028 0) p2223028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h51 h60 h62 h63 h110 h122 h123
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u46 := (R u110 Z2329 110)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u51 Z2807 51),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z806 1),Z3708,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1493,(R Z4130 u62 62),Z1493,Z1493⟩,(R Z2143 u46 46)⟩,⟨⟨(R u7 Z297 7),(R (R u57 Z2929 57) u59 59),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1000,Z3868,Z1000,Z1000⟩,Z1626,(R u110 Z2362 110)⟩,⟨⟨Z487,Z3328,Z487,Z487⟩,⟨(R u71 Z1148 71),Z3960,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1797 u115 115),Z2479⟩,⟨⟨(R u6 Z644 6),Z3522,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4038,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1958,Z2689⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z2853 u115 115) u127 127),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z863,Z3754,Z863,Z863⟩,⟨Z1522,Z4158,Z1522,Z1522⟩,(R Z2218 u105 105)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3104 u122 122),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1035,Z3903,Z1035,Z1035⟩,(R u1 Z1655 1),Z2382⟩,⟨⟨Z540,Z3380,Z540,Z540⟩,⟨Z1184,Z3980,Z1184,Z1184⟩,Z1837,Z2553⟩,⟨⟨(R u7 Z691 7),Z3574,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u27 Z1378 27),Z4058,(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u71 Z1997 71),Z2721⟩⟩,⟨⟨⟨Z141,Z2887,Z141,Z141⟩,⟨Z896,Z3784,Z896,Z896⟩,(R u63 (R u27 Z1541 27) 63),Z2254⟩,⟨⟨(R u65 Z399 65),(R u63 (R Z3232 u59 59) 63),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1071 6),Z3921,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1715,Z2410⟩,⟨⟨Z574,Z3432,Z574,Z574⟩,⟨Z1213,Z3998,Z1213,Z1213⟩,Z1869,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 Z729 71),Z3616,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1420,Z4091,Z1420,Z1420⟩,Z2034,Z2756⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2906,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z952,Z3823,Z952,Z952⟩,Z1589,Z2291⟩,⟨⟨Z457,Z3305,Z457,Z457⟩,⟨Z1110,Z3942,Z1110,Z1110⟩,Z1746,(R Z2458 u46 46)⟩,⟨⟨Z609,Z3472,Z609,Z609⟩,⟨Z1280,Z4019,Z1280,Z1280⟩,(R u6 Z1912 6),Z2647⟩,⟨⟨Z771,Z3661,Z771,Z771⟩,⟨Z1454,(R Z4110 u60 60),Z1454,Z1454⟩,(R u57 Z2074 57),Z2787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u51 Z2813 51),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z814,Z3715,Z814,Z814⟩,⟨Z1508,Z4136,Z1508,Z1508⟩,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u71 Z303 71),(R u123 (R u121 Z3028 121) 123),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1004,Z3882,Z1004,Z1004⟩,Z1633,(R u110 Z2367 110)⟩,⟨⟨Z501,Z3337,Z501,Z501⟩,⟨(R u71 Z1155 71),Z3964,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1801,(R u57 Z2493 57)⟩,⟨⟨(R u70 Z661 70),Z3545,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u27 Z1330 27),Z4043,(R u27 Z1330 27),(R u27 Z1330 27)⟩,(R u7 Z1968 7),Z2693⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2859,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z873,Z3759,Z873,Z873⟩,⟨Z1528,(R Z4163 u62 62),Z1528,Z1528⟩,Z2227⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u57 Z3122 57),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1045,Z3907,Z1045,Z1045⟩,(R u65 Z1670 65),Z2387⟩,⟨⟨Z553,Z3386,Z553,Z553⟩,⟨Z1190,Z3984,Z1190,Z1190⟩,Z1844,Z2562⟩,⟨⟨(R u7 Z701 7),Z3579,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1386,Z4077,Z1386,Z1386⟩,(R u71 Z2003 71),Z2725⟩⟩,⟨⟨⟨Z164,Z2891,Z164,Z164⟩,⟨(R u27 Z903 27),Z3791,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u63 Z1549 63),Z2259⟩,⟨⟨Z424,(R u63 (R Z3236 u59 59) 63),Z424,Z424⟩,⟨Z1079,Z3925,Z1079,Z1079⟩,Z1722,(R Z2429 u127 127)⟩,⟨⟨Z578,Z3439,Z578,Z578⟩,⟨(R u57 Z1225 57),Z4002,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1884,(R u51 Z2598 51)⟩,⟨⟨Z739,Z3627,Z739,Z739⟩,⟨(R Z1426 u91 91),Z4095,(R Z1426 u91 91),(R Z1426 u91 91)⟩,Z2045,Z2765⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2910,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z973,Z3829,Z973,Z973⟩,Z1609,(R Z2300 u46 46)⟩,⟨⟨Z466,Z3309,Z466,Z466⟩,⟨(R u7 Z1120 7),Z3946,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u51 Z1752 51),(R u110 Z2462 110)⟩,⟨⟨Z618,Z3488,Z618,Z618⟩,⟨Z1290,Z4023,Z1290,Z1290⟩,(R u6 Z1924 6),(R u51 Z2653 51)⟩,⟨⟨Z778,Z3668,Z778,Z778⟩,⟨(R (R Z1476 u89 89) u125 125),Z4115,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R u57 Z2081 57),Z2792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u51 Z2818 51),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3721,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1512,Z4142,Z1512,Z1512⟩,Z2179⟩,⟨⟨(R u71 Z311 71),(R u123 Z3085 123),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1017,Z3886,Z1017,Z1017⟩,Z1637,(R u110 Z2372 110)⟩,⟨⟨(R Z524 u91 91),Z3352,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1164,Z3970,Z1164,Z1164⟩,Z1812,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u70 Z670 70),Z3550,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R u27 Z1344 27) u59 59),Z4049,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u7 Z1976 7),(R Z2697 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2875,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z880,Z3763,Z880,Z880⟩,Z1532,Z2234⟩,⟨⟨(R u1 Z376 1),Z3199,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1054 u69 69),Z3913,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1693,(R u63 Z2392 63)⟩,⟨⟨Z561,Z3412,Z561,Z561⟩,⟨Z1196,Z3990,Z1196,Z1196⟩,Z1849,Z2566⟩,⟨⟨Z709,Z3595,Z709,Z709⟩,⟨Z1412,Z4081,Z1412,Z1412⟩,Z2016,Z2742⟩⟩,⟨⟨⟨Z190,Z2897,Z190,Z190⟩,⟨(R u51 (R u27 Z913 27) 51),Z3805,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,Z1562,Z2265⟩,⟨⟨Z437,(R u63 Z3273 63),Z437,Z437⟩,⟨(R u70 Z1093 70),Z3931,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1730,(R Z2434 u127 127)⟩,⟨⟨Z584,Z3446,Z584,Z584⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4008,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1892,(R u51 Z2607 51)⟩,⟨⟨Z751,Z3644,Z751,Z751⟩,⟨Z1439,(R Z4100 u62 62),Z1439,Z1439⟩,Z2054,(R Z2779 u62 62)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z2917 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z981,Z3835,Z981,Z981⟩,Z1613,(R u110 Z2311 110)⟩,⟨⟨Z473,Z3317,Z473,Z473⟩,⟨(R u7 Z1127 7),Z3952,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u51 Z1763 51),Z2468⟩,⟨⟨(R Z627 u69 69),Z3508,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1294,Z4028,Z1294,Z1294⟩,(R u110 (R u70 Z1940 70) 110),Z2660⟩,⟨⟨Z787,Z3675,Z787,Z787⟩,⟨(R (R Z1480 u89 89) u125 125),(R Z4120 u60 60),(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2121,Z2797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u63 (R u51 Z2823 51) 63),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z854,Z3733,Z854,Z854⟩,⟨Z1517,Z4148,Z1517,Z1517⟩,(R Z2193 u59 59)⟩,⟨⟨Z315,Z3095,Z315,Z315⟩,⟨(R Z1027 u5 5),Z3897,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1644 1),(R u110 Z2378 110)⟩,⟨⟨Z528,Z3373,Z528,Z528⟩,⟨Z1174,(R Z3974 u60 60),Z1174,Z1174⟩,Z1825,Z2541⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3568,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,⟨(R (R u27 Z1348 27) u59 59),Z4053,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u71 Z1988 71),Z2703⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2883,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z889,Z3778,Z889,Z889⟩,Z1537,(R Z2247 u60 60)⟩,⟨⟨(R u1 Z385 1),(R u63 Z3219 63),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1063 6),Z3917,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1704,(R u63 Z2399 63)⟩,⟨⟨Z567,Z3420,Z567,Z567⟩,⟨Z1204,Z3994,Z1204,Z1204⟩,Z1853,Z2583⟩,⟨⟨(R u71 Z721 71),Z3603,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1416,Z4086,Z1416,Z1416⟩,Z2023,(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2902,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R (R Z948 u91 91) u115 115),Z3810,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,(R Z1584 u127 127),Z2269⟩,⟨⟨Z448,Z3301,Z448,Z448⟩,⟨(R u70 Z1100 70),(R Z3935 u62 62),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1741,Z2442⟩,⟨⟨Z599,Z3467,Z599,Z599⟩,⟨Z1271,(R Z4012 u62 62),Z1271,Z1271⟩,(R Z1902 u69 69),(R (R u51 Z2616 51) u59 59)⟩,⟨⟨Z760,Z3653,Z760,Z760⟩,⟨Z1450,Z4105,Z1450,Z1450⟩,Z2063,Z2783⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u57 Z2925 57),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z990,Z3841,Z990,Z990⟩,Z1620,(R u110 Z2358 110)⟩,⟨⟨(R u27 Z480 27),Z3321,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1139 71),Z3956,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1777,(R u110 Z2473 110)⟩,⟨⟨Z633,Z3515,Z633,Z633⟩,⟨Z1312,Z4034,Z1312,Z1312⟩,(R u70 Z1947 70),Z2685⟩,⟨⟨(R u1 Z795 1),Z3691,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1484,Z4125,Z1484,Z1484⟩,(R Z2139 u46 46),Z2803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u63 Z2808 63),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z808 1),Z3710,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨(R Z1505 u62 62),Z4132,(R Z1505 u62 62),(R Z1505 u62 62)⟩,(R u110 Z2154 110)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u57 Z2954 57),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1001,Z3875,Z1001,Z1001⟩,Z1627,(R u110 Z2363 110)⟩,⟨⟨(R u27 Z490 27),Z3331,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u71 Z1150 71),Z3961,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1798 u115 115),Z2481⟩,⟨⟨(R u6 Z647 6),Z3524,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1321 u122 122),Z4039,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1962 7),Z2690⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z2854 u115 115) u127 127),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z866,Z3756,Z866,Z866⟩,⟨Z1523,(R Z4159 u60 60),Z1523,Z1523⟩,Z2223⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u63 (R u57 Z3116 57) 63),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1037,Z3904,Z1037,Z1037⟩,(R u1 Z1656 1),Z2383⟩,⟨⟨Z550,Z3382,Z550,Z550⟩,⟨Z1186,Z3981,Z1186,Z1186⟩,Z1838,Z2554⟩,⟨⟨(R u7 Z694 7),Z3575,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u27 Z1380 27),Z4059,(R u27 Z1380 27),(R u27 Z1380 27)⟩,(R u71 Z1999 71),Z2722⟩⟩,⟨⟨⟨Z161,Z2888,Z161,Z161⟩,⟨Z898,Z3786,Z898,Z898⟩,(R u63 Z1543 63),Z2255⟩,⟨⟨(R u65 Z405 65),(R u63 (R Z3233 u59 59) 63),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1073 6),Z3922,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1716,Z2412⟩,⟨⟨Z575,Z3433,Z575,Z575⟩,⟨Z1214,Z3999,Z1214,Z1214⟩,(R Z1874 u5 5),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 Z730 71),Z3618,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1421,Z4092,Z1421,Z1421⟩,Z2038,Z2757⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2907,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z955,Z3826,Z955,Z955⟩,Z1590,Z2294⟩,⟨⟨Z459,Z3306,Z459,Z459⟩,⟨(R u7 Z1113 7),Z3943,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1748,(R Z2459 u46 46)⟩,⟨⟨Z612,Z3479,Z612,Z612⟩,⟨Z1281,Z4020,Z1281,Z1281⟩,(R u6 Z1915 6),(R u51 Z2648 51)⟩,⟨⟨Z772,Z3663,Z772,Z772⟩,⟨Z1456,(R Z4111 u62 62),Z1456,Z1456⟩,(R u57 Z2076 57),Z2788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z2814 63),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z821 65),Z3716,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1509,(R Z4137 u60 60),Z1509,Z1509⟩,Z2170⟩,⟨⟨(R u71 Z308 71),(R (R u123 (R (R Z3050 u91 91) u115 115) 123) u127 127),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1006,Z3883,Z1006,Z1006⟩,Z1634,(R u110 Z2368 110)⟩,⟨⟨Z504,Z3339,Z504,Z504⟩,⟨(R u71 Z1156 71),Z3965,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1803,(R u57 Z2496 57)⟩,⟨⟨(R u70 Z664 70),Z3546,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u27 Z1334 27),Z4044,(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u7 Z1971 7),(R Z2694 u115 115)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2861,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z875,Z3760,Z875,Z875⟩,⟨Z1529,(R (R Z4165 u60 60) u62 62),Z1529,Z1529⟩,Z2228⟩,⟨⟨Z368,(R u57 Z3123 57),Z368,Z368⟩,⟨Z1048,Z3908,Z1048,Z1048⟩,(R u65 Z1673 65),(R u63 Z2388 63)⟩,⟨⟨Z554,Z3388,Z554,Z554⟩,⟨Z1191,Z3987,Z1191,Z1191⟩,Z1846,Z2563⟩,⟨⟨(R u7 Z703 7),Z3589,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1387,Z4078,Z1387,Z1387⟩,(R u71 Z2004 71),Z2726⟩⟩,⟨⟨⟨Z187,Z2892,Z187,Z187⟩,⟨(R u51 Z905 51),Z3792,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u63 Z1550 63),Z2261⟩,⟨⟨Z431,(R u63 (R Z3237 u59 59) 63),Z431,Z431⟩,⟨(R u70 Z1086 70),Z3926,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1724,(R Z2431 u127 127)⟩,⟨⟨Z579,Z3441,Z579,Z579⟩,⟨(R u57 Z1226 57),Z4005,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1886,(R u51 Z2601 51)⟩,⟨⟨Z745,Z3632,Z745,Z745⟩,⟨Z1428,Z4097,Z1428,Z1428⟩,Z2048,Z2766⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2911,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z975,Z3830,Z975,Z975⟩,Z1610,(R Z2301 u46 46)⟩,⟨⟨Z468,Z3310,Z468,Z468⟩,⟨(R u7 Z1122 7),Z3947,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u51 Z1754 51),(R u110 Z2463 110)⟩,⟨⟨Z619,Z3489,Z619,Z619⟩,⟨Z1291,Z4024,Z1291,Z1291⟩,(R Z1926 u46 46),(R u51 Z2654 51)⟩,⟨⟨Z781,Z3670,Z781,Z781⟩,⟨(R (R Z1477 u89 89) u125 125),Z4116,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R u57 Z2083 57),Z2793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u51 Z2819 51),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z845,Z3722,Z845,Z845⟩,⟨Z1513,Z4143,Z1513,Z1513⟩,Z2181⟩,⟨⟨(R u71 Z312 71),(R u123 Z3086 123),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1019,Z3887,Z1019,Z1019⟩,Z1638,(R u110 Z2374 110)⟩,⟨⟨(R Z525 u91 91),Z3353,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1168,Z3971,Z1168,Z1168⟩,Z1820,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u70 Z673 70),Z3563,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R u27 Z1345 27) u59 59),Z4050,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R u7 Z1977 7),(R Z2698 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2878,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z882,Z3764,Z882,Z882⟩,Z1533,Z2236⟩,⟨⟨(R u1 Z377 1),(R u110 Z3200 110),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1056 u69 69),Z3914,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1695,(R u63 Z2394 63)⟩,⟨⟨Z564,Z3413,Z564,Z564⟩,⟨Z1198,Z3991,Z1198,Z1198⟩,Z1850,Z2567⟩,⟨⟨(R u71 Z714 71),Z3596,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1413,Z4082,Z1413,Z1413⟩,Z2017,(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2898,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u51 (R u27 Z916 27) 51),Z3806,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,Z1563,Z2266⟩,⟨⟨Z440,(R u63 Z3274 63),Z440,Z440⟩,⟨(R u70 Z1095 70),Z3932,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1731,Z2435⟩,⟨⟨Z590,Z3451,Z590,Z590⟩,⟨(R u57 Z1234 57),(R Z4009 u60 60),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1895,(R u51 Z2610 51)⟩,⟨⟨Z752,Z3645,Z752,Z752⟩,⟨Z1440,Z4102,Z1440,Z1440⟩,Z2059,Z2780⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z2918 57),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z985,Z3837,Z985,Z985⟩,Z1614,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z474,Z3318,Z474,Z474⟩,⟨(R u7 Z1129 7),Z3953,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1768,Z2470⟩,⟨⟨(R Z628 u69 69),Z3509,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1295,(R Z4029 u60 60),Z1295,Z1295⟩,(R u70 Z1941 70),Z2663⟩,⟨⟨Z789,Z3686,Z789,Z789⟩,⟨Z1481,(R Z4121 u62 62),Z1481,Z1481⟩,Z2126,Z2800⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u63 (R u51 Z2824 51) 63),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z856,Z3735,Z856,Z856⟩,⟨Z1518,Z4149,Z1518,Z1518⟩,(R Z2194 u59 59)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3096,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1028 u5 5),Z3900,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u1 Z1647 1),(R u110 Z2379 110)⟩,⟨⟨Z529,Z3375,Z529,Z529⟩,⟨Z1176,(R Z3975 u62 62),Z1176,Z1176⟩,Z1828,Z2547⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3569,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,⟨Z1375,Z4054,Z1375,Z1375⟩,(R u71 Z1991 71),Z2704⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2884,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z892,Z3780,Z892,Z892⟩,(R u63 Z1538 63),Z2251⟩,⟨⟨(R u1 Z386 1),(R u63 Z3220 63),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1065 6),Z3918,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1705,(R u63 Z2401 63)⟩,⟨⟨Z568,Z3424,Z568,Z568⟩,⟨Z1207,Z3995,Z1207,Z1207⟩,Z1857,Z2586⟩,⟨⟨(R u71 Z723 71),Z3613,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1417,(R Z4087 u60 60),Z1417,Z1417⟩,Z2025,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2903,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R (R Z949 u91 91) u115 115),Z3813,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,(R (R Z1585 u91 91) u127 127),Z2271⟩,⟨⟨Z450,Z3302,Z450,Z450⟩,⟨(R u70 Z1102 70),(R Z3936 u62 62),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1742,Z2444⟩,⟨⟨(R Z601 u5 5),Z3469,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1272,Z4015,Z1272,Z1272⟩,(R Z1903 u69 69),(R (R u51 Z2618 51) u59 59)⟩,⟨⟨Z761,Z3654,Z761,Z761⟩,⟨Z1451,Z4106,Z1451,Z1451⟩,(R u57 Z2067 57),Z2784⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u57 Z2926 57),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z994,Z3854,Z994,Z994⟩,Z1622,(R u110 Z2359 110)⟩,⟨⟨Z481,Z3323,Z481,Z481⟩,⟨(R u71 Z1142 71),Z3957,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1783,(R u110 Z2474 110)⟩,⟨⟨(R u6 Z635 6),Z3517,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4035,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u110 (R u70 Z1949 70) 110),Z2686⟩,⟨⟨(R u1 Z798 1),Z3694,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1486,Z4127,Z1486,Z1486⟩,(R Z2140 u46 46),Z2804⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u63 (R u51 Z2811 51) 63),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z809 1),Z3712,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨(R Z1506 u62 62),Z4133,(R Z1506 u62 62),(R Z1506 u62 62)⟩,(R u110 Z2156 110)⟩,⟨⟨(R u71 Z301 71),(R u57 Z2955 57),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1002,Z3880,Z1002,Z1002⟩,Z1629,(R u110 Z2365 110)⟩,⟨⟨(R u27 Z493 27),Z3333,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u71 Z1152 71),Z3962,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1799,Z2486⟩,⟨⟨(R u6 Z650 6),Z3534,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u27 Z1325 27),Z4040,(R u27 Z1325 27),(R u27 Z1325 27)⟩,(R u7 Z1965 7),Z2691⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z2857 u115 115) u127 127),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z868,Z3757,Z868,Z868⟩,⟨Z1525,(R Z4160 u62 62),Z1525,Z1525⟩,Z2224⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u63 (R u57 Z3117 57) 63),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1039,Z3905,Z1039,Z1039⟩,(R u1 Z1659 1),(R u63 Z2385 63)⟩,⟨⟨Z551,Z3384,Z551,Z551⟩,⟨Z1187,Z3982,Z1187,Z1187⟩,Z1839,Z2556⟩,⟨⟨(R u7 Z697 7),Z3577,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u27 Z1381 27),(R Z4060 u60 60),(R u27 Z1381 27),(R u27 Z1381 27)⟩,(R u71 Z2000 71),Z2723⟩⟩,⟨⟨⟨Z162,Z2889,Z162,Z162⟩,⟨(R u27 Z900 27),Z3787,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u63 Z1544 63),Z2257⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u63 (R Z3234 u59 59) 63),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1076 6),Z3923,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1720,Z2419⟩,⟨⟨Z576,Z3434,Z576,Z576⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4000,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R Z1875 u5 5),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z732 71),Z3619,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1422 u91 91),Z4093,(R Z1422 u91 91),(R Z1422 u91 91)⟩,Z2042,Z2759⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2908,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z962,Z3827,Z962,Z962⟩,Z1595,(R Z2297 u46 46)⟩,⟨⟨Z460,Z3307,Z460,Z460⟩,⟨(R u7 Z1116 7),Z3944,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u51 Z1749 51),Z2460⟩,⟨⟨Z613,Z3483,Z613,Z613⟩,⟨Z1283,Z4021,Z1283,Z1283⟩,(R u6 Z1918 6),(R u51 Z2650 51)⟩,⟨⟨Z775,Z3665,Z775,Z775⟩,⟨Z1457,Z4113,Z1457,Z1457⟩,(R u57 Z2078 57),Z2790⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z2815 63),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z824 65),Z3718,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1510,(R Z4138 u62 62),Z1510,Z1510⟩,Z2174⟩,⟨⟨(R u71 Z309 71),(R u123 Z3083 123),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1008,Z3884,Z1008,Z1008⟩,Z1635,(R u110 Z2369 110)⟩,⟨⟨Z507,Z3341,Z507,Z507⟩,⟨Z1158,Z3966,Z1158,Z1158⟩,Z1804,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z667 70),Z3547,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u27 Z1336 27),(R Z4045 u60 60),(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u7 Z1973 7),(R Z2695 u115 115)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2871,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z876,Z3761,Z876,Z876⟩,Z1530,Z2230⟩,⟨⟨(R u1 Z370 1),(R u57 Z3124 57),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1051 u69 69),Z3911,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1679 65),Z2389⟩,⟨⟨Z555,Z3390,Z555,Z555⟩,⟨Z1193,Z3988,Z1193,Z1193⟩,Z1847,Z2564⟩,⟨⟨(R u7 Z704 7),Z3591,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1389,Z4079,Z1389,Z1389⟩,Z2005,Z2730⟩⟩,⟨⟨⟨Z188,Z2895,Z188,Z188⟩,⟨(R u51 (R u27 Z907 27) 51),Z3801,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,(R u63 (R u27 Z1552 27) 63),Z2263⟩,⟨⟨Z433,Z3264,Z433,Z433⟩,⟨(R u70 Z1089 70),Z3929,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1725,(R Z2432 u127 127)⟩,⟨⟨Z580,Z3443,Z580,Z580⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4006,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1889,(R u51 Z2604 51)⟩,⟨⟨Z746,Z3635,Z746,Z746⟩,⟨Z1430,Z4098,Z1430,Z1430⟩,Z2049,(R Z2777 u62 62)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z2915 57),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z976,Z3831,Z976,Z976⟩,Z1611,(R u110 Z2304 110)⟩,⟨⟨Z469,(R Z3314 u127 127),Z469,Z469⟩,⟨(R u7 Z1124 7),Z3948,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u51 Z1758 51),(R u110 Z2465 110)⟩,⟨⟨Z622,Z3491,Z622,Z622⟩,⟨Z1292,Z4025,Z1292,Z1292⟩,(R u70 Z1935 70),(R u51 Z2657 51)⟩,⟨⟨Z784,Z3671,Z784,Z784⟩,⟨(R Z1478 u125 125),Z4118,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2117,Z2794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u63 Z2820 63),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z847,Z3724,Z847,Z847⟩,⟨Z1514,(R Z4144 u60 60),Z1514,Z1514⟩,Z2183⟩,⟨⟨(R u71 Z313 71),(R u123 Z3087 123),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1022,Z3888,Z1022,Z1022⟩,Z1639,(R u110 Z2376 110)⟩,⟨⟨(R Z526 u91 91),Z3359,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1170,Z3972,Z1170,Z1170⟩,Z1823,(R u57 Z2505 57)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3564,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,⟨(R (R u27 Z1346 27) u59 59),Z4051,(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,(R u7 Z1978 7),Z2700⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2880,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z884,Z3775,Z884,Z884⟩,Z1534,Z2238⟩,⟨⟨(R u1 Z379 1),(R u110 Z3204 110),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1057,Z3915,Z1057,Z1057⟩,Z1698,(R u63 Z2396 63)⟩,⟨⟨Z565,Z3415,Z565,Z565⟩,⟨Z1200,Z3992,Z1200,Z1200⟩,Z1851,Z2579⟩,⟨⟨(R u71 Z717 71),Z3598,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1414,Z4083,Z1414,Z1414⟩,Z2019,(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2900,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z925,Z3808,Z925,Z925⟩,(R (R Z1582 u91 91) u127 127),Z2267⟩,⟨⟨Z442,Z3284,Z442,Z442⟩,⟨(R u70 Z1097 70),(R Z3933 u60 60),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1733,Z2440⟩,⟨⟨Z592,Z3456,Z592,Z592⟩,⟨(R u57 Z1235 57),(R Z4010 u60 60),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1900 u69 69),(R u51 Z2613 51)⟩,⟨⟨Z755,Z3651,Z755,Z755⟩,⟨Z1445,Z4103,Z1445,Z1445⟩,Z2060,Z2781⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u57 Z2923 57),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z988,Z3839,Z988,Z988⟩,Z1618,(R u110 Z2356 110)⟩,⟨⟨(R u27 Z477 27),Z3319,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u7 Z1130 7),Z3954,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1773,Z2471⟩,⟨⟨(R Z630 u69 69),Z3510,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1307,(R Z4030 u62 62),Z1307,Z1307⟩,(R u70 Z1944 70),Z2666⟩,⟨⟨Z790,Z3689,Z790,Z790⟩,⟨Z1482,Z4123,Z1482,Z1482⟩,Z2132,Z2801⟩⟩⟩,⟨⟨⟨⟨Z35,Z2835,Z35,Z35⟩,⟨Z858,Z3737,Z858,Z858⟩,⟨Z1519,(R Z4150 u60 60),Z1519,Z1519⟩,(R Z2195 u59 59)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3097,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1032,Z3901,Z1032,Z1032⟩,(R u1 Z1650 1),(R u110 Z2380 110)⟩,⟨⟨Z531,Z3376,Z531,Z531⟩,⟨Z1178,(R Z3976 u62 62),Z1178,Z1178⟩,Z1829,Z2548⟩,⟨⟨Z686,Z3570,Z686,Z686⟩,⟨(R u27 Z1376 27),Z4055,(R u27 Z1376 27),(R u27 Z1376 27)⟩,(R u71 Z1993 71),Z2706⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2885,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z894,Z3782,Z894,Z894⟩,(R u27 Z1539 27),Z2252⟩,⟨⟨Z391,(R u63 Z3227 63),Z391,Z391⟩,⟨(R u6 Z1067 6),Z3919,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1707,Z2404⟩,⟨⟨Z569,Z3425,Z569,Z569⟩,⟨Z1210,Z3996,Z1210,Z1210⟩,Z1860,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 Z726 71),Z3614,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1418,(R Z4088 u62 62),Z1418,Z1418⟩,Z2028,Z2753⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2904,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R (R Z950 u91 91) u115 115),Z3816,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,(R (R Z1586 u91 91) u127 127),Z2275⟩,⟨⟨Z451,Z3303,Z451,Z451⟩,⟨(R u70 Z1103 70),Z3939,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1744,(R Z2456 u46 46)⟩,⟨⟨(R Z602 u5 5),Z3470,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1274,Z4016,Z1274,Z1274⟩,Z1905,(R (R u51 Z2619 51) u59 59)⟩,⟨⟨Z768,Z3656,Z768,Z768⟩,⟨Z1452,Z4108,Z1452,Z1452⟩,(R u57 Z2070 57),Z2785⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u57 Z2927 57),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z998,Z3861,Z998,Z998⟩,Z1623,(R u110 Z2360 110)⟩,⟨⟨(R u27 Z484 27),Z3325,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u71 Z1144 71),Z3958,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1795 u115 115),(R u110 Z2475 110)⟩,⟨⟨(R u6 Z638 6),Z3519,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4036,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1950 70),Z2687⟩,⟨⟨(R u1 Z802 1),Z3696,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1487,Z4128,Z1487,Z1487⟩,Z2141,Z2805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u51 Z2812 51),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z811 1),Z3713,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R Z1507 u62 62),Z4135,(R Z1507 u62 62),(R Z1507 u62 62)⟩,(R u110 Z2161 110)⟩,⟨⟨(R u71 Z302 71),(R u57 Z2956 57),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1003,Z3881,Z1003,Z1003⟩,Z1631,(R u110 Z2366 110)⟩,⟨⟨Z496,Z3335,Z496,Z496⟩,⟨(R u71 Z1153 71),Z3963,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1800,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R Z656 u46 46),Z3543,(R Z656 u46 46),(R Z656 u46 46)⟩,⟨(R u27 Z1328 27),Z4041,(R u27 Z1328 27),(R u27 Z1328 27)⟩,(R u7 Z1967 7),Z2692⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z2858 u115 115) u127 127),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z872,Z3758,Z872,Z872⟩,⟨Z1526,(R Z4162 u60 60),Z1526,Z1526⟩,Z2225⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u63 (R u57 Z3118 57) 63),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1041,Z3906,Z1041,Z1041⟩,Z1661,Z2386⟩,⟨⟨Z552,Z3385,Z552,Z552⟩,⟨Z1189,Z3983,Z1189,Z1189⟩,Z1843,Z2560⟩,⟨⟨(R u7 Z700 7),Z3578,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u27 Z1383 27),(R Z4061 u62 62),(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u71 Z2002 71),Z2724⟩⟩,⟨⟨⟨Z163,Z2890,Z163,Z163⟩,⟨(R u51 Z902 51),Z3789,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u63 (R u27 Z1547 27) 63),Z2258⟩,⟨⟨Z421,(R u63 Z3235 63),Z421,Z421⟩,⟨(R u6 Z1077 6),Z3924,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1721,Z2421⟩,⟨⟨Z577,Z3437,Z577,Z577⟩,⟨(R u57 Z1223 57),Z4001,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1879,(R u51 Z2597 51)⟩,⟨⟨Z735,Z3620,Z735,Z735⟩,⟨(R Z1423 u91 91),Z4094,(R Z1423 u91 91),(R Z1423 u91 91)⟩,Z2043,Z2760⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2909,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z972,Z3828,Z972,Z972⟩,Z1604,(R Z2299 u46 46)⟩,⟨⟨Z463,Z3308,Z463,Z463⟩,⟨(R u7 Z1118 7),Z3945,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1751,(R Z2461 u46 46)⟩,⟨⟨Z616,Z3486,Z616,Z616⟩,⟨Z1286,Z4022,Z1286,Z1286⟩,(R u6 Z1921 6),(R u51 Z2651 51)⟩,⟨⟨Z777,Z3666,Z777,Z777⟩,⟨Z1468,Z4114,Z1468,Z1468⟩,(R u57 Z2080 57),Z2791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 (R u51 Z2817 51) 63),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z830 65),Z3719,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1511,Z4140,Z1511,Z1511⟩,Z2177⟩,⟨⟨(R u71 Z310 71),(R u123 Z3084 123),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1013,Z3885,Z1013,Z1013⟩,Z1636,(R u110 Z2371 110)⟩,⟨⟨(R Z521 u91 91),Z3351,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1163,Z3969,Z1163,Z1163⟩,Z1811,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3548,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,⟨(R u27 Z1339 27),(R Z4046 u62 62),(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u7 Z1974 7),(R Z2696 u115 115)⟩⟩,⟨⟨⟨Z88,Z2872,Z88,Z88⟩,⟨Z878,Z3762,Z878,Z878⟩,Z1531,Z2232⟩,⟨⟨(R u1 Z373 1),(R u110 Z3198 110),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1053 u69 69),Z3912,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1687 u105 105) u113 113),(R u63 Z2390 63)⟩,⟨⟨Z557,Z3410,Z557,Z557⟩,⟨Z1194,Z3989,Z1194,Z1194⟩,Z1848,Z2565⟩,⟨⟨(R u7 Z706 7),Z3593,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1392,Z4080,Z1392,Z1392⟩,Z2011,Z2736⟩⟩,⟨⟨⟨Z189,Z2896,Z189,Z189⟩,⟨(R u51 Z911 51),Z3803,(R u51 Z911 51),(R u51 Z911 51)⟩,(R u63 (R u27 Z1553 27) 63),Z2264⟩,⟨⟨Z434,(R u63 Z3272 63),Z434,Z434⟩,⟨(R u70 Z1091 70),Z3930,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1727,(R Z2433 u127 127)⟩,⟨⟨Z583,Z3445,Z583,Z583⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4007,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1890,(R u51 Z2606 51)⟩,⟨⟨Z749,Z3641,Z749,Z749⟩,⟨Z1431,(R Z4099 u60 60),Z1431,Z1431⟩,Z2051,(R Z2778 u62 62)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z2916 57),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z977,Z3833,Z977,Z977⟩,Z1612,(R u110 Z2306 110)⟩,⟨⟨Z472,(R Z3315 u127 127),Z472,Z472⟩,⟨(R u7 Z1126 7),Z3951,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u51 Z1760 51),Z2466⟩,⟨⟨Z625,Z3496,Z625,Z625⟩,⟨Z1293,Z4027,Z1293,Z1293⟩,(R u70 Z1938 70),Z2659⟩,⟨⟨Z786,Z3672,Z786,Z786⟩,⟨(R (R Z1479 u89 89) u125 125),Z4119,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2119,Z2796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u63 Z2821 63),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z849,Z3727,Z849,Z849⟩,⟨Z1516,(R Z4145 u62 62),Z1516,Z1516⟩,(R Z2191 u59 59)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u123 Z3088 123),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1025 u5 5),Z3896,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1640,(R u110 Z2377 110)⟩,⟨⟨Z527,Z3372,Z527,Z527⟩,⟨Z1172,(R Z3973 u60 60),Z1172,Z1172⟩,Z1824,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z676 70),Z3566,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R u27 Z1347 27) u59 59),Z4052,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,Z1979,Z2702⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2881,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z886,Z3776,Z886,Z886⟩,(R u27 Z1535 27),Z2241⟩,⟨⟨(R u1 Z382 1),(R (R Z3206 u122 122) u125 125),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1060 6),Z3916,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1701,(R u63 Z2398 63)⟩,⟨⟨Z566,Z3417,Z566,Z566⟩,⟨Z1202,Z3993,Z1202,Z1202⟩,Z1852,Z2580⟩,⟨⟨(R u71 Z720 71),Z3602,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1415,Z4085,Z1415,Z1415⟩,Z2022,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2901,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z947 u115 115),Z3809,(R Z947 u115 115),(R Z947 u115 115)⟩,(R (R Z1583 u91 91) u127 127),Z2268⟩,⟨⟨Z443,(R (R Z3290 u60 60) u62 62),Z443,Z443⟩,⟨(R u70 Z1099 70),(R Z3934 u60 60),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1736,Z2441⟩,⟨⟨Z596,Z3458,Z596,Z596⟩,⟨Z1269,(R Z4011 u62 62),Z1269,Z1269⟩,(R Z1901 u69 69),(R (R u51 Z2615 51) u59 59)⟩,⟨⟨Z758,Z3652,Z758,Z758⟩,⟨Z1449,Z4104,Z1449,Z1449⟩,Z2061,Z2782⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u57 Z2924 57),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z989,Z3840,Z989,Z989⟩,Z1619,(R u110 Z2357 110)⟩,⟨⟨Z478,Z3320,Z478,Z478⟩,⟨Z1132,Z3955,Z1132,Z1132⟩,Z1774,(R u110 Z2472 110)⟩,⟨⟨(R Z631 u69 69),Z3512,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1309,Z4032,Z1309,Z1309⟩,(R u110 (R u70 Z1946 70) 110),Z2684⟩,⟨⟨Z791,Z3690,Z791,Z791⟩,⟨Z1483,Z4124,Z1483,Z1483⟩,(R Z2138 u46 46),Z2802⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2836,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z860,Z3739,Z860,Z860⟩,⟨Z1520,(R Z4151 u62 62),Z1520,Z1520⟩,(R Z2196 u59 59)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3098,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1034,Z3902,Z1034,Z1034⟩,(R u1 Z1653 1),(R u110 Z2381 110)⟩,⟨⟨Z538,Z3378,Z538,Z538⟩,⟨Z1181,Z3979,Z1181,Z1181⟩,Z1836,Z2551⟩,⟨⟨(R u7 Z688 7),Z3572,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u27 Z1377 27),Z4056,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u71 Z1994 71),Z2710⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2886,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z895,Z3783,Z895,Z895⟩,(R u27 Z1540 27),Z2253⟩,⟨⟨(R u65 Z396 65),(R u63 Z3231 63),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1069 6),Z3920,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1710,Z2409⟩,⟨⟨Z570,Z3427,Z570,Z570⟩,⟨Z1212,Z3997,Z1212,Z1212⟩,Z1866,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 Z727 71),Z3615,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1419,Z4090,Z1419,Z1419⟩,Z2033,Z2754⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2905,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z951,Z3817,Z951,Z951⟩,Z1587,Z2276⟩,⟨⟨Z453,Z3304,Z453,Z453⟩,⟨Z1105,Z3941,Z1105,Z1105⟩,Z1745,(R Z2457 u46 46)⟩,⟨⟨(R Z606 u5 5),Z3471,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨Z1277,Z4018,Z1277,Z1277⟩,(R u6 Z1909 6),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z769,Z3658,Z769,Z769⟩,⟨Z1453,Z4109,Z1453,Z1453⟩,(R u57 Z2072 57),Z2786⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u57 Z2928 57),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z999,Z3866,Z999,Z999⟩,Z1624,(R u110 Z2361 110)⟩,⟨⟨(R u27 Z486 27),Z3327,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u71 Z1146 71),Z3959,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1796 u115 115),(R u110 Z2476 110)⟩,⟨⟨(R u6 Z641 6),Z3521,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4037,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u110 (R u70 Z1951 70) 110),Z2688⟩,⟨⟨(R u1 Z804 1),Z3707,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1492,(R Z4129 u60 60),Z1492,Z1492⟩,(R Z2142 u46 46),Z2806⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
