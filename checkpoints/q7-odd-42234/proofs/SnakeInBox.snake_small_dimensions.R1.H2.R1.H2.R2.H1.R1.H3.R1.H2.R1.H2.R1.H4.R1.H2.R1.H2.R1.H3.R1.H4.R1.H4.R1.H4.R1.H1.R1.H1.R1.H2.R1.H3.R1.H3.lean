import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2474032 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 4722929499901061201980) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3837174995301750325256) (lf 128655075131446) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 4722659250934043246624) (lf 1876069)) (node (node (lf 1712273) (lf 3219847) (lf 1712273) (lf 1712273)) (node (lf 1450033) (lf 139653681234026) (lf 1450033) (lf 1450033)) (lf 1646665) (lf 132506789388489)) (node (node (lf 50031738740763) (lf 15301640197) (lf 50031738740763) (lf 50031738740763)) (lf 35737953558553) (lf 14966972615) (lf 69826572574827)) (node (node (lf 10805813401) (lf 14630920282) (lf 10805813401) (lf 10805813401)) (lf 68723570810925) (lf 1567303803656044572) (lf 9445818464107209818288))) (node (node (node (lf 188423) (lf 576530579479838782) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 109964048269376) (lf 1400875) (lf 1400875)) (lf 141300197728417) (lf 1892455)) (node (node (lf 99516339626131) (lf 3326223) (lf 99516339626131) (lf 99516339626131)) (lf 8855234388183685070992) (lf 128106595131529) (lf 61030211084363)) (node (node (lf 981886983818403986) (lf 10201653272) (lf 981886983818403986) (lf 981886983818403986)) (lf 101717107974313) (lf 8855378520966094717072) (lf 132507192090831)) (node (node (lf 29140078370853) (lf 98966247473176) (lf 29140078370853) (lf 29140078370853)) (lf 139100905971885) (lf 16980353181) (lf 8121131061))) (node (node (node (lf 368657) (lf 70927023841393) (lf 368657) (lf 368657)) (node (lf 7315267629) (lf 136352864600136) (lf 7315267629) (lf 7315267629)) (lf 55530236715075) (lf 1908841)) (node (node (lf 87421443301523) (lf 3326257) (lf 87421443301523) (lf 87421443301523)) (lf 4279896855820162596884) (lf 129207314768067) (lf 68726792478797)) (node (node (lf 14832345237) (lf 14630838362) (lf 14832345237) (lf 14832345237)) (lf 136902151184537) (lf 52232775721031) (lf 9372026984762365821102)) (node (node (lf 8412526037914533249156) (lf 102265856147496) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 34638576148527) (lf 14967038111) (lf 70926621122649))) (node (node (node (lf 1433745) (lf 141304358904001) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 138553095848026) (lf 7449485359) (lf 7449485359)) (lf 47834058006599) (lf 57731139051561)) (node (node (lf 3246879176145877778440) (lf 3309953) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 279253966913945622) (lf 15906480325) (lf 139104127639725)) (node (node (lf 12819095707) (lf 10201735192) (lf 12819095707) (lf 12819095707)) (lf 104466222637226) (lf 52233044189267) (lf 132507192074417)) (node (node (lf 100617059377319) (lf 117659824472116) (lf 100617059377319) (lf 100617059377319)) (lf 140200686117023) (lf 14832771233) (lf 8389615723)))) (node (node (node (node (lf 1335443) (lf 141304224653501) (lf 1335443) (lf 1335443)) (node (lf 128104984289447) (lf 139650191573046) (lf 128104984289447) (lf 128104984289447)) (lf 106115691421857) (lf 4280131071041755430948)) (node (node (lf 1812127763) (lf 3178761) (lf 1812127763) (lf 1812127763)) (node (lf 91882494649641645491191824) (lf 138555109113976) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 48933166964745) (lf 128108474212521)) (node (node (lf 102815008792731) (lf 15704342533) (lf 102815008792731) (lf 102815008792731)) (lf 66524279136281) (lf 62127843418185) (lf 69826572574799)) (node (node (lf 1335331) (lf 15436226662) (lf 1335331) (lf 1335331)) (lf 106115557187741) (lf 14832853149) (lf 958563))) (node (node (node (lf 1237127) (lf 17249067231) (lf 1237127) (lf 1237127)) (node (lf 129204361732267) (lf 126456722931776) (lf 129204361732267) (lf 129204361732267)) (lf 9445602264933595480224) (lf 56631493189671)) (node (node (lf 10537345173) (lf 3277083) (lf 10537345173) (lf 10537345173)) (lf 3959857203) (lf 1044945627757707400) (lf 130307900137643)) (node (node (lf 2214830101) (lf 12080701492) (lf 2214830101) (lf 2214830101)) (lf 136902151184567) (lf 6107586627) (lf 132507192058031)) (node (node (lf 95119098552483) (lf 109961363914776) (lf 95119098552483) (lf 95119098552483)) (lf 9298023808194401697948) (lf 52232909938719) (lf 2089209))) (node (node (node (lf 1286289) (lf 70927023743041) (lf 1286289) (lf 1286289)) (node (lf 11611234469) (lf 125358687682646) (lf 11611234469) (lf 11611234469)) (lf 125907571876035) (lf 57731273498665)) (node (node (lf 118208171548823) (lf 3178833) (lf 118208171548823) (lf 118208171548823)) (lf 101716973625493) (lf 5436448837) (lf 68727060930605)) (node (node (lf 2214846487) (lf 15436144742) (lf 2214846487) (lf 2214846487)) (lf 9150449853405433594008) (lf 423386749323591702) (lf 62129856946281)) (node (node (lf 30239321546787) (lf 119858042454056) (lf 30239321546787) (lf 30239321546787)) (lf 69823216705567) (lf 122610245099679) (lf 66527500640313))) (node (node (node (lf 1695879) (lf 141304224751809) (lf 1695879) (lf 1695879)) (node (lf 7449600047) (lf 131956697071716) (lf 7449600047) (lf 7449600047)) (lf 56630687948871) (lf 66527500509225)) (node (node (lf 88520954912905) (lf 11274616837) (lf 88520954912905) (lf 88520954912905)) (lf 12819308727) (lf 5436465223) (lf 139104396091597)) (node (node (lf 14966841503) (lf 12080783412) (lf 14966841503) (lf 14966841503)) (lf 104466155389082) (lf 122610379350219) (lf 141303419347177)) (node (node (lf 127005338427555) (lf 128654940913716) (lf 127005338427555) (lf 127005338427555)) (lf 140200551866543) (lf 1153043565163184288) (lf 8523833435)))) (node (node (node (node (lf 73733) (lf 140754468700348) (lf 73733) (lf 73733)) (node (lf 101716705222793) (lf 119859250413626) (lf 101716705222793) (lf 101716705222793)) (lf 106115691323553) (lf 130307766132933)) (node (node (lf 84672462880915) (lf 3244301) (lf 84672462880915) (lf 84672462880915)) (lf 106114751783081) (lf 3837283095438648967176) (lf 136904835670185)) (node (node (lf 120409073885339) (lf 16643981317) (lf 120409073885339) (lf 120409073885339)) (lf 31339638497305) (lf 14027448525) (lf 61030076833839)) (node (node (lf 6644097059) (lf 16107315312) (lf 6644097059) (lf 6644097059)) (lf 139100906021045) (lf 139103053766861) (lf 1007699))) (node (node (node (lf 40134926082057) (lf 141304358756543) (lf 40134926082057) (lf 40134926082057)) (node (lf 102816082649251) (lf 138551351017536) (lf 102816082649251) (lf 102816082649251)) (lf 4765294659) (lf 495453140528185382)) (node (node (lf 1237015) (lf 3162407) (lf 1237015) (lf 1237015)) (lf 3691405347) (lf 120410416455883) (lf 1071986469458493610)) (node (node (lf 10805813403) (lf 12483354682) (lf 10805813403) (lf 10805813403)) (lf 106115288703145) (lf 14765555860) (lf 131407411994831)) (node (node (lf 125905692565667) (lf 126454038577176) (lf 125905692565667) (lf 125905692565667)) (lf 1564735) (lf 69825364418591) (lf 2089191))) (node (node (node (lf 1679517) (lf 70926621089857) (lf 1679517) (lf 1679517)) (node (lf 12685025453) (lf 136353804124246) (lf 12685025453) (lf 12685025453)) (lf 13758963909) (lf 66527500755017)) (node (node (lf 118209782145171) (lf 3318163) (lf 118209782145171) (lf 118209782145171)) (lf 101167217803412) (lf 14027432139) (lf 132507057873125)) (node (node (lf 6375596055) (lf 16107233392) (lf 6375596055) (lf 6375596055)) (lf 4501284810151336230954) (lf 122609976533143) (lf 4722875450107657584688)) (node (node (lf 56628540153895) (lf 131952670539816) (lf 56628540153895) (lf 56628540153895)) (lf 106115691405495) (lf 9371950412022486253726) (lf 544999333566283832))) (node (node (node (lf 927837191354318982) (lf 17249018097) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16040468655) (lf 128658296356966) (lf 16040468655) (lf 16040468655)) (lf 127007083520195) (lf 128108608659625)) (node (node (lf 6789122479188201341064) (lf 12214255621) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12282290327) (lf 7449862223) (lf 9298240007368016167116)) (node (node (lf 10625473221738958618640) (lf 12483436602) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 33539064504365) (lf 122060556427466) (lf 141303419347121)) (node (node (lf 8486322021408760414342) (lf 139650057355316) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9371810785588751483038) (lf 7181475939) (lf 8255135803)))) (node (node (node (node (lf 1220741) (lf 70927023726687) (lf 1220741) (lf 1220741)) (node (lf 8560081976655523119240) (lf 131953878499386) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115557171361) (lf 129757943210148)) (node (node (lf 10182728842672787832836) (lf 3211535) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 132503030833321) (lf 128106595147973) (lf 9150634525732254580904)) (node (node (lf 120409073868947) (lf 17046683653) (lf 120409073868947) (lf 120409073868947)) (lf 66524816023593) (lf 14027432137) (lf 69826438291503)) (node (node (lf 93469629776035) (lf 16912621692) (lf 93469629776035) (lf 93469629776035)) (lf 106115557138589) (lf 1810589) (lf 679987))) (node (node (node (lf 6198790635083801870468) (lf 140203773386943) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 837765199746654370) (lf 125357748158536) (lf 837765199746654370) (lf 837765199746654370)) (lf 13624713411) (lf 16040911047)) (node (node (lf 47832447000599) (lf 3178801) (lf 47832447000599) (lf 47832447000599)) (lf 33538930286629) (lf 129207314784459) (lf 62129722712165)) (node (node (lf 10805813397) (lf 13422878792) (lf 10805813397) (lf 10805813397)) (lf 136901614280873) (lf 14765555860) (lf 140203773452463)) (node (node (lf 125906229469349) (lf 138548666662936) (lf 125906229469349) (lf 125906229469349)) (lf 35738356211759) (lf 17114587355) (lf 1892535))) (node (node (node (lf 385041) (lf 17249067261) (lf 385041) (lf 385041)) (node (lf 15906349229) (lf 126458467762266) (lf 15906349229) (lf 15906349229)) (lf 8412634141899923931268) (lf 62129454227529)) (node (node (lf 1253401) (lf 3309935) (lf 1253401) (lf 1253401)) (lf 34638441930791) (lf 14027432133) (lf 139104127639781)) (node (node (lf 10805829783) (lf 16912539772) (lf 10805829783) (lf 10805829783)) (lf 105016045559979) (lf 66526426882073) (lf 132507192107217)) (node (node (lf 88859811084653856798556166) (lf 100067638165556) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691372719) (lf 17248805073) (lf 16712016057))) (node (node (node (lf 663569) (lf 9482770506747171700928) (lf 663569) (lf 663569)) (node (lf 12819226791) (lf 139653412798566) (lf 12819226791) (lf 12819226791)) (lf 118211393151171) (lf 136904835915977)) (node (node (lf 828750302635278472) (lf 13422862408) (lf 828750302635278472) (lf 828750302635278472)) (lf 31339772813353) (lf 16040730831) (lf 9298226494919463764140)) (node (node (lf 106113677910169) (lf 13422960712) (lf 106113677910169) (lf 106113677910169)) (lf 35738221977645) (lf 122060489179290) (lf 132506789224625)) (node (node (lf 26940786663461) (lf 117659958689846) (lf 26940786663461) (lf 26940786663461)) (lf 70922862583869) (lf 6913024067) (lf 70926889492541))))) (node (node (node (node (node (lf 1204359) (lf 4722929499900524331068) (lf 1204359) (lf 1204359)) (node (lf 3837174995301750308872) (lf 131953610063926) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 4722659249834531618848) (lf 59930430972003)) (node (node (lf 1204243) (lf 3227907) (lf 1204243) (lf 1204243)) (node (lf 62126769446953) (lf 136355548954736) (lf 62126769446953) (lf 62126769446953)) (lf 44535120453701) (lf 132506789388457)) (node (node (lf 50031738707987) (lf 15301910628) (lf 50031738707987) (lf 50031738707987)) (lf 66524816023607) (lf 16040714439) (lf 69826572574823)) (node (node (lf 12953329821) (lf 15301640209) (lf 12953329821) (lf 12953329821)) (lf 68723570810909) (lf 1810651) (lf 9445818464106941382832))) (node (node (node (lf 319495) (lf 576530578674532414) (lf 319495) (lf 319495)) (node (lf 10994736874783114616866) (lf 117660629778496) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 7121298999747529801888) (lf 61029942616103)) (node (node (lf 10537312403) (lf 3227925) (lf 10537312403) (lf 10537312403)) (lf 8855301943827497320592) (lf 1044949476249747652) (lf 59930565173291)) (node (node (lf 1286173) (lf 11274616839) (lf 1286173) (lf 1286173)) (lf 101717107974297) (lf 6107619411) (lf 132507192090799)) (node (node (lf 55528894308389) (lf 100065759117336) (lf 55528894308389) (lf 55528894308389)) (lf 139100905971869) (lf 1826911) (lf 8389566565))) (node (node (node (lf 630801) (lf 70927023841345) (lf 630801) (lf 630801)) (node (lf 4094009381) (lf 138551887888456) (lf 4094009381) (lf 4094009381)) (lf 55530505183301) (lf 62129454243941)) (node (node (lf 100615582834835) (lf 3277119) (lf 100615582834835) (lf 100615582834835)) (lf 4279914870218672078868) (lf 981897982156300482) (lf 68726792478765)) (node (node (lf 14832607389) (lf 15301640199) (lf 14832607389) (lf 14832607389)) (lf 136901614182553) (lf 52232775720983) (lf 9372026984762097385646)) (node (node (lf 8412526040113556504708) (lf 105564391079976) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 34638576148511) (lf 17114587343) (lf 66528306077753))) (node (node (node (lf 1695889) (lf 17249067201) (lf 1695889) (lf 1695889)) (node (lf 4228243499) (lf 139652607492186) (lf 4228243499) (lf 4228243499)) (lf 56630151028807) (lf 66528037642313)) (node (node (lf 3246879176145877762056) (lf 3342721) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 252231819058266134) (lf 15906611405) (lf 139104396091621)) (node (node (lf 14966579355) (lf 11274616849) (lf 14966579355) (lf 14966579355)) (lf 104466222637210) (lf 52233044189211) (lf 141303419363537)) (node (node (lf 127005338443943) (lf 119858847760436) (lf 127005338443943) (lf 127005338443943)) (lf 105015911309487) (lf 140752388325584) (lf 8389615707)))) (node (node (node (node (lf 1597587) (lf 141304224522429) (lf 1597587) (lf 1597587)) (node (lf 128105521160359) (lf 105565599039546) (lf 128105521160359) (lf 128105521160359)) (lf 141300197744829) (lf 3984965149814424109092)) (node (node (lf 10134659219) (lf 3293449) (lf 10134659219) (lf 10134659219)) (node (lf 91882494649641645356941328) (lf 139654620758136) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 57729259986953) (lf 136905372803273)) (node (node (lf 120407194837147) (lf 15704563818) (lf 120407194837147) (lf 120407194837147)) (lf 35737953542185) (lf 12396576851988690042896) (lf 69826572574767)) (node (node (lf 2617548835) (lf 15704342545) (lf 2617548835) (lf 2617548835)) (lf 139101174472891) (lf 14832853197) (lf 958547))) (node (node (node (lf 1368199) (lf 17249067199) (lf 1368199) (lf 1368199)) (node (lf 102815948431523) (lf 128655746220096) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933327044768) (lf 495453140528414790)) (node (node (lf 12147957909) (lf 3178785) (lf 12147957909) (lf 12147957909)) (lf 3557187619) (lf 1044949476249747592) (lf 131407411765419)) (node (node (lf 4093911069) (lf 12214255623) (lf 4093911069) (lf 4093911069)) (lf 101717107875993) (lf 6107586579) (lf 140203907735759)) (node (node (lf 99517145063587) (lf 117657945423896) (lf 99517145063587) (lf 99517145063587)) (lf 9298023808194401632412) (lf 69825364451407) (lf 2040039))) (node (node (node (lf 1417361) (lf 70926889590897) (lf 1417361) (lf 1417361)) (node (lf 12684992683) (lf 126458199326806) (lf 12684992683) (lf 12684992683)) (lf 13758931139) (lf 66528037642343)) (node (node (lf 118209782161559) (lf 3342673) (lf 118209782161559) (lf 118209782161559)) (lf 103915996881045) (lf 6241787981) (lf 68726792429645)) (node (node (lf 4228128799) (lf 15704342535) (lf 4228128799) (lf 4228128799)) (lf 9150418326558640242840) (lf 396364601467912214) (lf 70926084202545)) (node (node (lf 56627600613411) (lf 125355600674856) (lf 56627600613411) (lf 56627600613411)) (lf 69823216672815) (lf 140202699612367) (lf 576527280542384216))) (node (node (node (lf 1433759) (lf 17249050865) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 136354743648356) (lf 11879702699) (lf 11879702699)) (lf 98530627489893313900199942) (lf 132506789404901)) (node (node (lf 101715631349909) (lf 11275378728) (lf 101715631349909) (lf 101715631349909)) (lf 12416639127) (lf 6376005711) (lf 139104396091565)) (node (node (lf 8191210140627843104918) (lf 12214255633) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1548349) (lf 122610379350171) (lf 132507057856721)) (node (node (lf 127005875298467) (lf 131953475846196) (lf 127005875298467) (lf 127005875298467)) (lf 140200551866527) (lf 140752388227232) (lf 8523833403)))) (node (node (node (node (lf 172037) (lf 139104060407996) (lf 172037) (lf 172037)) (node (lf 128105521225897) (lf 125356808634426) (lf 128105521225897) (lf 128105521225897)) (lf 141300197744817) (lf 128108474179749)) (node (node (lf 1220629) (lf 3260685) (lf 1220629) (lf 1220629)) (lf 132503030849705) (lf 3837319124235667931144) (lf 9150666052579048063176)) (node (node (lf 102815008776339) (lf 16644087928) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119913) (lf 14027448521) (lf 69826438324303)) (node (node (lf 11208532131) (lf 16643981329) (lf 11208532131) (lf 11208532131)) (lf 139100906021037) (lf 139103053766813) (lf 1007667))) (node (node (node (lf 79791760533807327459983364) (lf 17114718431) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129204361715875) (lf 139650862661696) (lf 129204361715875) (lf 129204361715875)) (lf 5570601027) (lf 495452590436827174)) (node (node (lf 30238247673875) (lf 3227943) (lf 30238247673875) (lf 30238247673875)) (lf 3691405331) (lf 129206509478091) (lf 129758144315562)) (node (node (lf 10537361557) (lf 12885426183) (lf 10537361557) (lf 10537361557)) (lf 106115288703129) (lf 1802388) (lf 131407411994799)) (node (node (lf 125906229436579) (lf 128653061865496) (lf 125906229436579) (lf 125906229436579)) (lf 35738356244535) (lf 12913148743045081579550) (lf 2089175))) (node (node (node (lf 1679533) (lf 14167680482238421401664) (lf 1679533) (lf 1679533)) (node (lf 15906250925) (lf 138552827412566) (lf 15906250925) (lf 15906250925)) (lf 125907840344261) (lf 66527500754985)) (node (node (lf 6715326495144419672198) (lf 3342687) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103366241058964) (lf 13758980293) (lf 139104396091627)) (node (node (lf 6375858207) (lf 16643981319) (lf 6375858207) (lf 6375858207)) (lf 4501284810151336230938) (lf 122060220711062) (lf 4722875449008145956912)) (node (node (lf 56628540137507) (lf 136350717116456) (lf 56628540137507) (lf 56628540137507)) (lf 106115691405487) (lf 14967087313) (lf 576527279736946744))) (node (node (node (lf 139273) (lf 141303956250817) (lf 139273) (lf 139273)) (node (lf 11745452199) (lf 131956831289446) (lf 11745452199) (lf 11745452199)) (lf 118211393167559) (lf 136905372803303)) (node (node (lf 720660063086346376) (lf 12214902838) (lf 720660063086346376) (lf 720660063086346376)) (lf 855785096552431766) (lf 14027448523) (lf 9298240007368016167084)) (node (node (lf 10625612834976808796176) (lf 12885426193) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 33539064504349) (lf 999920078253801626) (lf 132507057660081)) (node (node (lf 8486322024707362447494) (lf 102266795671606) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9371810785588483047582) (lf 6778806339) (lf 2072701)))) (node (node (node (node (lf 1351813) (lf 70927023726655) (lf 1351813) (lf 1351813)) (node (lf 8560118005452542083208) (lf 136351925076026) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197728441) (lf 127558718357668)) (node (node (lf 86321931657363) (lf 3244303) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607917) (lf 110514274869385) (lf 9150666052579047833768)) (node (node (lf 837756402579759250) (lf 17046741118) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524816023577) (lf 132505178579145) (lf 110620845065368920025317422)) (node (node (lf 1351717) (lf 17046683665) (lf 1351717) (lf 1351717)) (lf 139101174472885) (lf 16980353229) (lf 549502932790951986))) (node (node (node (lf 7379382255801213173892) (lf 1153061708313116862) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1053937981860438178) (lf 126457259802696) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13624729795) (lf 16040911015)) (node (node (lf 47832446984211) (lf 3211569) (lf 47832446984211) (lf 47832446984211)) (lf 2213861519564692815892) (lf 120410416439491) (lf 68727060930667)) (node (node (lf 12684894365) (lf 14362001415) (lf 12684894365) (lf 12684894365)) (lf 136901614280857) (lf 1761367) (lf 9372026984762366017742)) (node (node (lf 125906229502117) (lf 139648178307096) (lf 125906229502117) (lf 125906229502117)) (lf 35738356211743) (lf 14967070879) (lf 1761463))) (node (node (node (lf 647185) (lf 141304359002305) (lf 647185) (lf 647185)) (node (lf 8707709976289488486564) (lf 128657491050586) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1630279) (lf 62129454227497)) (node (node (lf 48930482233367) (lf 3252619) (lf 48930482233367) (lf 48930482233367)) (lf 31339772698647) (lf 14832771277) (lf 130307900350669)) (node (node (lf 12819112095) (lf 17046683655) (lf 12819112095) (lf 12819112095)) (lf 105016045559963) (lf 66526426767385) (lf 132507192107185)) (node (node (lf 96218610196643) (lf 102266661453876) (lf 96218610196643) (lf 96218610196643)) (lf 106115691372703) (lf 14966988961) (lf 141303956185273))) (node (node (node (lf 1187977) (lf 3162371) (lf 1187977) (lf 1187977)) (node (lf 16040452263) (lf 131957099724906) (lf 16040452263) (lf 16040452263)) (lf 7896134315035445444742) (lf 136904835915945)) (node (node (lf 828750302635262088) (lf 14362001413) (lf 828750302635262088) (lf 828750302635262088)) (lf 31339772813337) (lf 13893198023) (lf 9298240007367613317292)) (node (node (lf 10805829785) (lf 14362001425) (lf 10805829785) (lf 10805829785)) (lf 68723839311925) (lf 1810525) (lf 9445818464107210014928)) (node (node (lf 31338833174565) (lf 119858981978166) (lf 31338833174565) (lf 31338833174565)) (lf 2398355985748246003744) (lf 6913024035) (lf 68726792364093))))) (node (node (node (node (node (lf 1335431) (lf 4612235521360850026556) (lf 1335431) (lf 1335431)) (node (lf 97318121824421) (lf 136351656640566) (lf 97318121824421) (lf 97318121824421)) (lf 106115691421881) (lf 59930430971941)) (node (node (lf 1543675923) (lf 3293443) (lf 1543675923) (lf 1543675923)) (node (lf 91880723694654925561987088) (lf 138554572243056) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 48933166964805) (lf 136904835899593)) (node (node (lf 10404368998033204142098) (lf 15435874309) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339772715033) (lf 16040845519) (lf 62129856897103)) (node (node (lf 12953329817) (lf 15302008932) (lf 12953329817) (lf 12953329817)) (lf 106115557187765) (lf 14832853197) (lf 9445818463007429755056))) (node (node (node (lf 581639) (lf 572024230268092478) (lf 581639) (lf 581639)) (node (lf 96218878664867) (lf 119859653066816) (lf 96218878664867) (lf 96218878664867)) (lf 9445602264933595545776) (lf 57731273252903)) (node (node (lf 12147925139) (lf 3211543) (lf 12147925139) (lf 12147925139)) (lf 8855301943827497287824) (lf 936859236700815496) (lf 131407546245323)) (node (node (lf 4093878299) (lf 11275395112) (lf 4093878299) (lf 4093878299)) (lf 106115288719529) (lf 5839151171) (lf 140203907735783)) (node (node (lf 55528894341157) (lf 102264782405656) (lf 55528894341157) (lf 55528894341157)) (lf 7084401006900703232156) (lf 52232909938767) (lf 8389566517))) (node (node (node (lf 368669) (lf 70927023808625) (lf 368669) (lf 368669)) (node (lf 7315365933) (lf 139651399532616) (lf 7315365933) (lf 7315365933)) (lf 112713432342723) (lf 66527500755045)) (node (node (lf 118207768879251) (lf 3350935) (lf 118207768879251) (lf 118207768879251)) (lf 4279914871868140847124) (lf 1053955576194228418) (lf 68727060930661)) (node (node (lf 8117414157133615939732) (lf 15301927012) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 7084382990303170461848) (lf 48934106488855) (lf 9372022478413690945710)) (node (node (lf 8412526040113757855876) (lf 109962437656616) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69823216705591) (lf 17114587295) (lf 70926621024345))) (node (node (node (lf 1302663) (lf 141304224751857) (lf 1302663) (lf 1302663)) (node (lf 4228243495) (lf 126459138850916) (lf 4228243495) (lf 4228243495)) (lf 56630687899719) (lf 66528037642281)) (node (node (lf 88520954929301) (lf 1187973) (lf 88520954929301) (lf 88520954929301)) (lf 279253966913847318) (lf 8707854109071898132676) (lf 132507057823949)) (node (node (lf 12819095703) (lf 11275477032) (lf 12819095703) (lf 12819095703)) (lf 855787295844155546) (lf 4501428942933745877018) (lf 141303419363505)) (node (node (lf 127005875314855) (lf 125356405981236) (lf 127005875314855) (lf 127005875314855)) (lf 105015911309471) (lf 122060556337312) (lf 8389615675)))) (node (node (node (node (lf 1597603) (lf 140754468831452) (lf 1597603) (lf 1597603)) (node (lf 128104984289445) (lf 109963645616186) (lf 128104984289445) (lf 128104984289445)) (lf 106115691389089) (lf 4280113054993776934948)) (node (node (lf 10403094675) (lf 3178765) (lf 10403094675) (lf 10403094675)) (node (lf 106114751783085) (lf 139654889193596) (lf 106114751783085) (lf 106114751783085)) (lf 48933703852101) (lf 136905372803241)) (node (node (lf 102814874558611) (lf 16107044869) (lf 102814874558611) (lf 102814874558611)) (lf 35737953542169) (lf 12396716465226540220432) (lf 69826438324327)) (node (node (lf 2886000675) (lf 15704662122) (lf 2886000675) (lf 2886000675)) (lf 103916399665325) (lf 16980353243) (lf 958515))) (node (node (node (lf 1630343) (lf 141304358887647) (lf 1630343) (lf 1630343)) (node (lf 129204227498147) (lf 131954281152576) (lf 129204227498147) (lf 129204227498147)) (lf 9445602263833815416992) (lf 495453140528414758)) (node (node (lf 12147990677) (lf 3178789) (lf 12147990677) (lf 12147990677)) (lf 3557187603) (lf 1044949476249731208) (lf 130857723322570)) (node (node (lf 6241361941) (lf 12214919222) (lf 6241361941) (lf 6241361941)) (lf 136901614297257) (lf 14832672917) (lf 140203907735727)) (node (node (lf 125905424130211) (lf 119856968712216) (lf 125905424130211) (lf 125905424130211)) (lf 9298010295745849426076) (lf 69825364451359) (lf 2040023))) (node (node (node (lf 1679505) (lf 70926889590849) (lf 1679505) (lf 1679505)) (node (lf 15906218155) (lf 128657222615126) (lf 15906218155) (lf 15906218155)) (lf 125907840311491) (lf 62129454243913)) (node (node (lf 100615985488019) (lf 3227993) (lf 100615985488019) (lf 100615985488019)) (lf 103366442524836) (lf 6241755205) (lf 68726792429613)) (node (node (lf 6375612447) (lf 15704580202) (lf 6375612447) (lf 6375612447)) (lf 9150449853405433495704) (lf 423386749323493398) (lf 4722875450107926216784)) (node (node (lf 30239724216359) (lf 126455112319016) (lf 30239724216359) (lf 30239724216359)) (lf 69823216672799) (lf 140202699612319) (lf 576527280542384184))) (node (node (node (lf 1695903) (lf 141304224686273) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 138553766936676) (lf 11879702695) (lf 11879702695)) (lf 113812943986883) (lf 136904835916005)) (node (node (lf 101715094446217) (lf 12080021509) (lf 101715094446217) (lf 101715094446217)) (lf 12819292327) (lf 6375989323) (lf 139104127590605)) (node (node (lf 1318945) (lf 12215001142) (lf 1318945) (lf 1318945)) (lf 35738222026805) (lf 121510733373595) (lf 132507057856689)) (node (node (lf 6715398561535624495238) (lf 136351522422836) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200551833775) (lf 140752254009504) (lf 8255266907)))) (node (node (node (node (lf 303109) (lf 1153060608667254972) (lf 303109) (lf 303109)) (node (lf 6789194545579406164104) (lf 126456320278586) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744801) (lf 130307497435301)) (node (node (lf 29138736029715) (lf 3326221) (lf 29138736029715) (lf 29138736029715)) (lf 132504104607919) (lf 3837319128084159971336) (lf 9150666052579048063144)) (node (node (lf 120407194820755) (lf 16912449541) (lf 120407194820755) (lf 120407194820755)) (lf 66524279119897) (lf 132505178595529) (lf 69826438324271)) (node (node (lf 11476967587) (lf 16644186232) (lf 11476967587) (lf 11476967587)) (lf 139100906021021) (lf 1810637) (lf 811091))) (node (node (node (lf 79791760605864921497911300) (lf 17114718399) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 129205167055019) (lf 117661166649416) (lf 129205167055019) (lf 129205167055019)) (lf 3615931174303144902723) (lf 16040927463)) (node (node (lf 30238650343447) (lf 3309863) (lf 30238650343447) (lf 30238650343447)) (lf 1482805) (lf 120410282221763) (lf 130857655943338)) (node (node (lf 12684861595) (lf 12886007872) (lf 12684861595) (lf 12684861595)) (lf 136902151184565) (lf 1605780) (lf 140203773485263)) (node (node (lf 99517413531813) (lf 131951596797976) (lf 99517413531813) (lf 99517413531813)) (lf 35738356244511) (lf 14967070935) (lf 2089143))) (node (node (node (lf 918828892453732484) (lf 141304359002361) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12684992677) (lf 139652339056726) (lf 12684992677) (lf 12684992677)) (lf 15369576645) (lf 57731273269289)) (node (node (lf 7895918115861830975622) (lf 3342701) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 846777897163456660) (lf 14832738507) (lf 132507057873101)) (node (node (lf 3468267126628559306774) (lf 16644104312) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 4501275802401721630746) (lf 66526426882121) (lf 132507192107241)) (node (node (lf 56628540203047) (lf 138549740404776) (lf 56628540203047) (lf 56628540203047)) (lf 106115691405471) (lf 17248805085) (lf 17249018089))) (node (node (node (lf 270353) (lf 17249018049) (lf 270353) (lf 270353)) (node (lf 12819226795) (lf 136354877866086) (lf 12819226795) (lf 12819226795)) (lf 127007486189767) (lf 132506789404873)) (node (node (lf 828750302635278484) (lf 12483338298) (lf 828750302635278484) (lf 828750302635278484)) (lf 1515577) (lf 14027448519) (lf 8855504637150434525356)) (node (node (lf 106113677910173) (lf 12886089792) (lf 106113677910173) (lf 106113677910173)) (lf 68723570860085) (lf 122060556427418) (lf 141303419314385)) (node (node (lf 8486322024707295297670) (lf 105565330604086) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9371806279240076607646) (lf 6778806307) (lf 70926889558125)))) (node (node (node (node (lf 1613957) (lf 576530579479969886) (lf 1613957) (lf 1613957)) (node (lf 8560118009301034123400) (lf 138550948364346) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115557105825) (lf 129757741613220)) (node (node (lf 99516071190675) (lf 3260687) (lf 99516071190675) (lf 99516071190675)) (lf 132504104607913) (lf 128107132035271) (lf 9150666052578913616040)) (node (node (lf 981871590655615122) (lf 1187975) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279021593) (lf 16174948557) (lf 132507192090855)) (node (node (lf 29139809902627) (lf 17046839422) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472877) (lf 16980353181) (lf 8389599349))) (node (node (node (lf 7379454313395251101828) (lf 2105473) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1417261) (lf 128656283091016) (lf 1417261) (lf 1417261)) (lf 111063963566275) (lf 131407143297191)) (node (node (lf 47832447049751) (lf 3244337) (lf 47832447049751) (lf 47832447049751)) (lf 4279914871868140961828) (lf 129206509461699) (lf 68726792478821)) (node (node (lf 14832378013) (lf 14362402902) (lf 14832378013) (lf 14832378013)) (lf 106115288604825) (lf 52232775721043) (lf 9372026984762366017710)) (node (node (lf 6641602578041397330052) (lf 98967321215016) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823350956087) (lf 14967038159) (lf 1144050660230742198))) (node (node (node (lf 9961593105864873607174) (lf 17249067257) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288719399) (lf 131956025983066) (lf 3288719399) (lf 3288719399)) (lf 47833655337027) (lf 66527500738633)) (node (node (lf 48930482233365) (lf 3187075) (lf 48930482233365) (lf 48930482233365)) (lf 34638307581975) (lf 15906513101) (lf 130307900350637)) (node (node (lf 14966595743) (lf 17046757502) (lf 14966595743) (lf 14966595743)) (lf 103916399583387) (lf 1549304248486395928) (lf 141303419363561)) (node (node (lf 100616656707747) (lf 105565196386356) (lf 100616656707747) (lf 100616656707747)) (lf 140200686117047) (lf 17248805025) (lf 140754200363192))) (node (node (node (lf 1319057) (lf 3187075) (lf 1319057) (lf 1319057)) (node (lf 16040583343) (lf 136355146301546) (lf 16040583343) (lf 16040583343)) (lf 8486430125394151096454) (lf 128108608430249)) (node (node (lf 1269787) (lf 14362386518) (lf 1269787) (lf 1269787)) (lf 66524279136309) (lf 14966972619) (lf 1957999)) (node (node (lf 12953329823) (lf 14362484822) (lf 12953329823) (lf 12953329823)) (lf 68723839311917) (lf 68725718605901) (lf 9445818464107210014896)) (node (node (lf 3837174995301750325284) (lf 125356540198966) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 4722659250934311747632) (lf 7181459523) (lf 4722929499901061333084))))) (node (node (node (node (node (lf 1597575) (lf 141304224653533) (lf 1597575) (lf 1597575)) (node (lf 101716705222823) (lf 138550679928886) (lf 101716705222823) (lf 101716705222823)) (lf 106115691421873) (lf 4280131071041755430980)) (node (node (lf 3422724115) (lf 3350935) (lf 3422724115) (lf 3422724115)) (node (lf 91882494582086001678942224) (lf 139654083887216) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 48933703852103) (lf 136904835899561)) (node (node (lf 87421711769747) (lf 15436128358) (lf 87421711769747) (lf 87421711769747)) (lf 66524279136297) (lf 1712209) (lf 62129856897071)) (node (node (lf 7084274890716363292816) (lf 15435874321) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557187757) (lf 16980353243) (lf 1007733))) (node (node (node (lf 1122439) (lf 17249067247) (lf 1122439) (lf 1122439)) (node (lf 102816082665643) (lf 125357211287616) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933595545760) (lf 61029808365607)) (node (node (lf 99516339658901) (lf 3227927) (lf 99516339658901) (lf 99516339658901)) (lf 3691421747) (lf 8560226109437932765320) (lf 131407546245291)) (node (node (lf 6241361947) (lf 12080021511) (lf 6241361947) (lf 6241361947)) (lf 106115288719513) (lf 5839151123) (lf 132507192058063)) (node (node (lf 88255274378863047984037892) (lf 105563317338136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9298023808194401697964) (lf 69825364451415) (lf 7852564533))) (node (node (node (lf 9887797121271134814212) (lf 70927023808577) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11879686315) (lf 119861129461846) (lf 11879686315) (lf 11879686315)) (lf 13490495683) (lf 57731273498697)) (node (node (lf 100615985504407) (lf 3342663) (lf 100615985504407) (lf 100615985504407)) (lf 103916265447573) (lf 1679437) (lf 68727060930637)) (node (node (lf 1302559) (lf 15435874311) (lf 1302559) (lf 1302559)) (lf 9150449853405433594024) (lf 423386749323591750) (lf 1974385)) (node (node (lf 1368103) (lf 117659019165736) (lf 1368103) (lf 1368103)) (lf 69823216705583) (lf 122610245099727) (lf 70926621024313))) (node (node (node (lf 1433735) (lf 17249050873) (lf 1433735) (lf 1433735)) (node (lf 7449468967) (lf 128658162139236) (lf 7449468967) (lf 7449468967)) (lf 56630687883331) (lf 62129453998121)) (node (node (lf 88520954929289) (lf 10201636888) (lf 88520954929289) (lf 88520954929289)) (lf 279253416822489110) (lf 1695823) (lf 132507057823917)) (node (node (lf 14966579351) (lf 12080021521) (lf 14966579351) (lf 14966579351)) (lf 103366643761306) (lf 4501428942933745811482) (lf 132507191877809)) (node (node (lf 100617059360931) (lf 126455917625396) (lf 100617059360931) (lf 100617059360931)) (lf 140200551866551) (lf 140752388325536) (lf 8523833451)))) (node (node (node (node (lf 873787397950718084) (lf 140754468831420) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128105521160357) (lf 117660227125306) (lf 128105521160357) (lf 128105521160357)) (lf 141300197744825) (lf 4280131071041755185188)) (node (node (lf 10403111059) (lf 3195149) (lf 10403111059) (lf 10403111059)) (lf 132503030849709) (lf 3246987285079943315464) (lf 132506789159081)) (node (node (lf 120407060603027) (lf 16107217008) (lf 120407060603027) (lf 120407060603027)) (lf 66524816023605) (lf 114912858317001) (lf 61030076833871)) (node (node (lf 3422871587) (lf 16107044881) (lf 3422871587) (lf 3422871587)) (lf 103916399665309) (lf 14832853149) (lf 1007715))) (node (node (node (lf 1122313) (lf 141304358887615) (lf 1122313) (lf 1122313)) (node (lf 129205167038635) (lf 136352327729216) (lf 129205167038635) (lf 129205167038635)) (lf 1597507) (lf 468430992672604198)) (node (node (lf 6641530511650192507012) (lf 3227941) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959873587) (lf 113813212455107) (lf 130857723322538)) (node (node (lf 6241624093) (lf 12482723847) (lf 6241624093) (lf 6241624093)) (lf 136901614297241) (lf 1802436) (lf 140203773485287)) (node (node (lf 99517413499043) (lf 125354526933016) (lf 99517413499043) (lf 99517413499043)) (lf 9298023808193998979228) (lf 69825364418639) (lf 2039991))) (node (node (node (lf 1417373) (lf 70926889525313) (lf 1417373) (lf 1417373)) (node (lf 11879686309) (lf 131955757547606) (lf 11879686309) (lf 11879686309)) (lf 15369543875) (lf 62129454243881)) (node (node (lf 118208171532435) (lf 3277149) (lf 118208171532435) (lf 118208171532435)) (lf 103366442524820) (lf 7315628109) (lf 110016382146554406048989228)) (node (node (lf 2080595991) (lf 16107044871) (lf 2080595991) (lf 2080595991)) (lf 1531963) (lf 423386199232135190) (lf 4722875450107926216752)) (node (node (lf 56628003282983) (lf 128654135607336) (lf 56628003282983) (lf 56628003282983)) (lf 96111964126363120197550110) (lf 140202699579599) (lf 576527280542253112))) (node (node (node (lf 1695919) (lf 17249050817) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 139653278580836) (lf 12819243183) (lf 12819243183)) (lf 118210990497987) (lf 128108608659657)) (node (node (lf 101715631349897) (lf 12080685108) (lf 101715631349897) (lf 101715631349897)) (lf 12819292311) (lf 6375989319) (lf 139104127590573)) (node (node (lf 35736342749209) (lf 12482723857) (lf 35736342749209) (lf 35736342749209)) (lf 68723839311931) (lf 122610245001371) (lf 141303419347153)) (node (node (lf 8486285992611741450374) (lf 138550545711156) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7084410014100092207262) (lf 6913040483) (lf 8255266875)))) (node (node (node (node (lf 1122437) (lf 2089087) (lf 1122437) (lf 1122437)) (node (lf 8560118009301034123428) (lf 128655343566906) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115557171377) (lf 129757943210180)) (node (node (lf 29139004497941) (lf 3162383) (lf 29139004497941) (lf 29139004497941)) (lf 106114751766697) (lf 3837319128084159954952) (lf 8855486620552901755048)) (node (node (lf 120409073901723) (lf 16912523388) (lf 120409073901723) (lf 120409073901723)) (lf 35737953443865) (lf 16174948559) (lf 69826438291535)) (node (node (lf 11476983971) (lf 16912449553) (lf 11476983971) (lf 11476983971)) (lf 106115557138605) (lf 2072797) (lf 811059))) (node (node (node (lf 110512261243017) (lf 17114587327) (lf 110512261243017) (lf 110512261243017)) (node (lf 129205167022243) (lf 119860189937736) (lf 129205167022243) (lf 129205167022243)) (lf 13356277955) (lf 15638257831)) (node (node (lf 47830836387863) (lf 3195179) (lf 47830836387863) (lf 47830836387863)) (lf 31339638579237) (lf 129206375243971) (lf 1941613)) (node (node (lf 14832345243) (lf 13422362631) (lf 14832345243) (lf 14832345243)) (lf 101716973658265) (lf 14765555860) (lf 140203773485231)) (node (node (lf 125905692598437) (lf 136349643374616) (lf 125905692598437) (lf 125905692598437)) (lf 69823350956091) (lf 14967070927) (lf 1892567))) (node (node (node (lf 253969) (lf 141304359002353) (lf 253969) (lf 253969)) (node (lf 15906218149) (lf 125358956118106) (lf 15906218149) (lf 15906218149)) (lf 15369609413) (lf 66528037642341)) (node (node (lf 7896026205551422750854) (lf 3285391) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1499191) (lf 15906480331) (lf 132507057873069)) (node (node (lf 10805829787) (lf 16912449543) (lf 10805829787) (lf 10805829787)) (lf 4501284809600976371738) (lf 48934106505241) (lf 141303419363565)) (node (node (lf 88858040197222780681601030) (lf 139649252048936) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200686117051) (lf 14967087265) (lf 17249018041))) (node (node (node (lf 401425) (lf 17248952513) (lf 401425) (lf 401425)) (node (lf 16040452267) (lf 138553901154406) (lf 16040452267) (lf 16040452267)) (lf 127008023060679) (lf 132506789404841)) (node (node (lf 828746454143238280) (lf 12885991488) (lf 828746454143238280) (lf 828746454143238280)) (lf 35737953558581) (lf 14966989007) (lf 9298240007368015970476)) (node (node (lf 10805829789) (lf 13422362641) (lf 10805829789) (lf 10805829789)) (lf 68723570860077) (lf 120960977551514) (lf 141303419314353)) (node (node (lf 1384489) (lf 109963377180726) (lf 1384489) (lf 1384489)) (lf 1581121) (lf 7181492323) (lf 70926889492573)))) (node (node (node (node (lf 73735) (lf 576530579479969854) (lf 73735) (lf 73735)) (node (lf 8560118009301034107016) (lf 139650460008506) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197728433) (lf 1062977070777794724)) (node (node (lf 10268876947) (lf 3293455) (lf 10268876947) (lf 10268876947)) (lf 7084346957107568115856) (lf 128107132035269) (lf 1925227)) (node (node (lf 981886983952629915) (lf 10200743943) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115288719541) (lf 16174948553) (lf 140203907735787)) (node (node (lf 55528894275619) (lf 92369177608216) (lf 55528894275619) (lf 55528894275619)) (lf 139101174472861) (lf 16980353229) (lf 8121131109))) (node (node (node (lf 237585) (lf 70927023841401) (lf 237585) (lf 237585)) (node (lf 3288703013) (lf 131954818023496) (lf 3288703013) (lf 3288703013)) (lf 1613893) (lf 1071984270166769830)) (node (node (lf 84023517438318590189256710) (lf 3309873) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4279914871868140961812) (lf 129207314800843) (lf 59930565189677)) (node (node (lf 12684861589) (lf 14630469639) (lf 12684861589) (lf 12684861589)) (lf 136902151184553) (lf 48934106587207) (lf 8855513644349823500462)) (node (node (lf 8412490009117514285188) (lf 100066832859176) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823350956063) (lf 17114587351) (lf 2039929))) (node (node (node (lf 1302673) (lf 17249067249) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 136354072559706) (lf 4228259887) (lf 4228259887)) (lf 56629748359235) (lf 66527500738601)) (node (node (lf 3246879172297385738248) (lf 3219847) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 279253966913945638) (lf 14832738501) (lf 139104127639757)) (node (node (lf 10671579287) (lf 10200743953) (lf 10671579287) (lf 10671579287)) (lf 105015911211163) (lf 1794139) (lf 132507192074449)) (node (node (lf 127004935774371) (lf 109963242962996) (lf 127004935774371) (lf 127004935774371)) (lf 140200686117039) (lf 17248788689) (lf 8523849851))) (node (node (node (lf 1450129) (lf 3195139) (lf 1450129) (lf 1450129)) (node (lf 8781505959783715651750) (lf 138554169589866) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8486466157489704943750) (lf 136905372803301)) (node (node (lf 50031738724379) (lf 14630821978) (lf 50031738724379) (lf 50031738724379)) (lf 35737953558569) (lf 16040714443) (lf 62129856929895)) (node (node (lf 106113677893785) (lf 14630469649) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311901) (lf 68725718605853) (lf 8892402629997261095088)) (node (node (lf 3837174991453258285064) (lf 126456051843126) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 4722659250934311747616) (lf 7181459491) (lf 4722929499901061333052))))))
set_option maxRecDepth 524288 in
private def p2474032 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ff432086b70f0a26443318c7f963625e263ec99118f71b143fe4c798e861ab263bc08100f6190432f84ad08aa261263ac07d00f60bd417e830918e725a44b08c71815603ea637c7850d6e1ff2636c84318d70dec634c7a51001319e37f8c658bee18aa631c455155a2612630c2a906da0af262fc36b18bb0a9c15e4c5b87621002618c45b1861316605282d2988301f403d82f506060c6c620896c98af19143e64c55868e02ac1a64c538f4e068c5864c5183461832617c7e7185d313e35b8606989b0a9c3cd4c4b9092230a624c1a30579311e14183fc988b068c3054c438bde1e6a065c0cb064e03e2620c961019603e261fc07d00f60bd418d8c3d81f2258261dc1a3058130e603e807b00be247406a80d7064603ea61bc2830e9d30d61b582bc98671af43044c318dfa18aa617c701103930b62f886b90c1130ae194896c97ff01fc03d82f506122ffa614c58710212b3e3cf8ace984f215c4064c2588ca308e386862a98430abc1704c1f8f3e19143e54c1d87620f14214838b12e1306e386862c98330c7c2164c17863a1f4a60ac4430c0d304e220845d092530461d982e0981f1af43ff4c0d83a218ba605c0b901c130263cf85f10d72195c303487f91be21fa44cc89900b9301e15382e097f701fc03e830f05fa2fec4ba4c0586da0ffa446c88d008d300e4ce8701132130061ba880097ff08740f2896c90fb19f418e896490f721f443d4bfd88ca151a5fdc96d17f30f742154bf780fe01f45fa89750ffa201441f836b06ea267421483d712e12fd61bd884d1001236635d87fc8e37017438d889f11a223621d4c6bd0c0d0e9e1d4804f074d2cfe4368bf3165a1ba459f4bf39022203c2d08b6697e31f7c4004b758a3a2dd25f7c32503ca0872596c39f16592fb626e84d90c2d2fa65f48beb8b361bb44064be996822f925f3c1830b3a179a5f2c80d101e16745964be395ee130a5f0c4e300aa167437c4bdd8e521e0a5edcbdb0dda1bbc5ee4bdf97b61bac3748bdd95be01541cf881097b72034407839d15bd2f665ec8a3b0cc227325ecc6470c92271256fc59315bd2f5e39585150f052f5619e8bd3830a03e25e8c39b059d2f3e18c87d2979b166429c4bcb8b7a178a5e4c3190f992cee0c28b3a978f15543e54bc58aaa1f3a5e1c7e910412f063f488c2977f1e14138877a977b095c02a4bbb83b6086a5dcc6510f952ede3f58820976b1e843e64bb38c821f325d8c6fd10392ebe33487d2975b095402a4bab8cbe1f325d4c3bd103d2e9e33287cc974b0ef416f48c3877a20821e7c05d079e227446b88c2974706e4341861897430edc4104b9f8bee192c5cec4650c552e6e28f8b1a97330c545a84b9783721a0c3688618972b14b41694b9386622d325c8c3311675234e1c282cc9143234c443c05d110e22825c7c37506a52cae1548b2a96271e945894b8d876220825c5c43708f92e261c88812970f1b9402a4b858ca61f325c1c39b10212e0638b881c96ff1b443bf4b7d8e0620725bdc84310412de61bd83fe96ef115430b4b758dca1e125b3c6e916cd2dce3818b718bde18aa5b7c4650c1f17bc317460b8c161e243074b6d8e32207a5b5c27900e12da62d1881c96cf1bac02a4b658f3a2aba5b1c703103d2d8622a861a8c671c343194b5f8b2a2d76228852e96b70abc16f4b59909a2d4a5abc16907e52d5641084f1103d2d4e3ce87ce96a31e843e74b4f8e1220725a6c29d08552d2e2d388209693145c3c04b4788ae01525a2c36f10012d0e225852e96831bbc02a4b3f8b3e203259ec3d715892cee14e842c967313042bc4b37802a004c15d4b358b0615d2599c33f16630a7410e4b2f8b462092596c39d00a92cae00a801305812ca642387d2964f1154592c5970a5d2c8e42287d296431e7c3e84b1f8f3e1832459c4630c550b1646d88b285770aec3c682c4963b216c4064b1b88aa12b258cc6d9101d169629185a508d2151a58bc8630b7e17aa58ac7a10fa12c4e154837505792c4641f87cc961f0a9c17c82c0961b17bc3044b0b872e015257bc4d515ed2c2630d861909c21b9c02a4b07846e1ad2582c71d0d692c0e41f881e96031af457fc7a506f6210c3ff4afd89ae093402a4afb89ae15da57cc1d10c592bde26b880c95eb074c0ea8ab995720002579c3030f992bc604982c095df0d8c0b4857495db04642ba4aeb87aa0d8a574c0b905c12b9e0e882de95cb02e42a44ae386062aba570c61d0c2e1a1c0de4adf8b22015256ec39515952b6e1ca839300a92b6635786b504b2135c02a4ad784f2066244cc899111f011c440c881111d2b5637f862c90f721ec0004ad389821aca568c001008e21ec46e888c959f195c3044acd86062ab2565c6e10dbe0152564c4bf158f172c2b84ac5870a0d8a561c7a105792b0632587ca957f0f1440f4abd8d8a2aee1bd87fe9573017443f88df11312ade44c805c956b21343e64ab388721ab2558c32b01f12abe32587cc955b1e7c555c6570f992aa60528534954f06ac1684aa5815614d2551c9e70c9627aa54cca99152d2a7618789f495332a6454e81b9154327d454fc319137d2a7654c8307060606e44e14a9b93ee15544fc4a9985ea0b3454bca9513ea0c3c4ec4a9585fa0c0c4ee4a93952229ac53a864315052a465488a650c9629a2548c6450cae29ca547c019011a04cc08d805f00a9) (ReplayFast.packedGroup 6 0x34f601b80f89a7700dc2564d3986d61ffa69bc24906c134d62ee84229a67074c2fd862c9a6314642f24d2f846e0d82696c19b158534ae21f860c9a530bf45564bb98aaa2ee2691cd230c55349e36287fe9a4b12f421e4d238f2a152a690c8771a3f147c3c14d1d8372234a68dc4530c2d2e1e1b48361026a2b62379c6e7170d1bc637880530de534662f787030c59345e32d8c369a2b2afc40f8d13876e27d2688c051009e1bd2687c58d102234362ba857104b204d457b80549a171e2c6814d09879a341e2d888209a0b21143e64d03817234062ab854a99ff11ec27a85030efd33f62cd859d00a933ee0288053074933e60b483f099ef1e7c62b4cf58bee1e6a679c5f70c5933c615783b305bd33be0cd81fe99db06b430c4ceb855e2b9a674c03109252dae0158b6a99cf0a4c396878299cb006400e853499c709441d24ce185520a9c4f94cdf8f521ecc5284cdd8a461e6a66dc5ef0be229c266cc1a30c11225e46e889699af0aa43cd4cd588721312669c019027e2d9a668c09301bd333e00c801d0a6d33363cf87ca99970aa415e4cc9854e2ba265ec7e11979331e3ef87fc998b10fc3034bfb810201ec22d846517f5330e321860690070dbc4014cc18fd62afa65fc1a3161d32f635e87fc98d71f7c6354cbb8bde19246284cb9907e2d4a5bfcb7f130932de3f3881e996b160c0244cb3867a108a63ec5870093165c0244c2b8a5a03ca60ec07f00fa0ec460e8c2b0855307603f807d18392dce2918c428097190c5b94049809226144c08bf7010201f42bd89990f461f8c2f5883d009631f461cc87710e225d44ca8a99861e310461c404b97ee020403e85eb009226042bd8a99132a012c3208bf7010201f42f5883d130226643f18049130a1e8c2bd8aad0c8a26444c487fd1963020403f86b70d7a1dfc38e898c953320f44cc87e3130a1e8c54c404b97ee020403e85eb107a26044cc87e3009226143d1857b0096265454cc87118f9012e5fb8049130a2664040807d0bd620f43d187cc80932fdc040807d0af6165c4cc85eb107a2a642cb80490f5a26543db8989009626643ce87bb1961012e3208651009532c64b68c75162132561de82e098ff156c3e9404997ee020403e85970bd620f44cc857b00922a664ce885d10c62a644ca897512e21e745a2404997ee020403e85970bd626644c087e312fa148c2d38c7f107a15ec400836b009131fe3ce87a5132a25a463f8961192a25e464dc685163532562ab8ae50f5e25b2024c97d17ee020403e85970bd620f44cc804912ea21dc43a8991132a1e740268b110f96155464a897912d22c6c1898c9a809b1904331804b963625e2024c97d1302169c5fb808100fa165c2f583f7102e20f44c089990fc6018402f804b0092018c0268821103a230c1d883b70dfa25b44b8836106c60474004800b0476130c35686d10f5e21e2657c08100fa17aa58dc08100f62c6a61ccc3912d132b622a8978995706e4338861a99530edc40f4ca785520afa652c5f10c11226e44d805c994711942a54ca19322327e33187ca993b19ac30b4c9b8d12259264cc6fd0f01325e386881c99270f144104c918f3e18225ffc31d17fe259254cc82b15312fee25289789533217442f8995107a15ec4c88a99131a2fec42c899897f71e7446cc7e111b12a663da8bfb06c62654413836113221ec44c4864b192215b441e807f00fa013402586ad100e266437d879d0f9a0bd42118a98992320f4031806100be01340258049023a0024005823b09861ab440389990df61e744318a990f99320e17e8aae97f7202c1b5883d10ba26644ca879d0af62fea640c57b168931fe03e807b067631c2637c19b0c1130fe2918ae497f7160c4c087e310012fde6418bf70f5226525fbcc6f13222fdc2cb8999190225f43ce8c9112ea2fec64a8c9312c201fc03d8c3f0f960c2418e86410c9625b463f896499272fec648897500fa01ec6494c9580fa01ec2ac8961192702ac19980fa97f72fec4b44c018fca30025fdc59713321e74640897d18de26445fb8c83187e0bd42ea8bfa98ff2fbc4c44c3f810201ec3e78aad0f9a15544c2864118fd30e6181831b187e25b44b080c3015630e2648c59713321e74637899117ee320c2bd806300be01340248b4512e232443fe88010d6e1aec1b5898d192620cc35684c30016047441b8362992715a441986ac9923320c2cb89990fc616e44c04c6f8baa31ba5acc30316b12d163f28b4498df320c63787b512d931be2bd8c8112fa320c2cb8bf71332020403f87a9132a31bc648878298df266438f8c91133226343f0879d18dd3246320879d0f961f342aa830712f21a3c4b24c8f8f3a32362ac87ce97ef165c4cc8c83190225f42bd883d191a2654426879d109625d44c8858313021f8c64782f50f3a020403f8c9112d22fdc35b87850f02190438f87d1131a155435e89790d022612648c2f506660cc44b089650ab21f443348c7712f1323e3f1808100fe01f4215842d10720dac3c086b7100932363d48c8299171f844024c89834607fa643c1d105c5320e640806300be160c2e84c818b7e26742cb8999190220fc6414c85806207fa640cc8119071eb44ca4c818baa1eec4b685bf0b2e26644ce857b18ea320c4c88aad19022612641c79d17661f7c637c08100fe31ba640c79d0fbe020403f807b1622)) (q (ReplayFast.packedGroup 6 0x1bbc40782550496187435786b3089e13fc5f14e178db21864406880f04aa33f270ac67f0c312ef630d861717d21bb45de4e1385060c2c1fe4e1186821f72707c3c505c1383622a8a449c170f241e388989c130aa466e4e07922626547008a7c9c0b324c5034ad182062b42701c311199538066fd85a117cb167c5658be4930326040038003000a22da6ffc5ef0be229643978a5a9bfb1fac3f88a629bf72034408839f159537e66fc8319061e26f26fcc9c3062627726fbcdf7060e0c4c4ec4df7937a0bf44df4df586261f3a498c36d126137ce3f587e9142137c627b8501095537be1d9836f07f937b611b8b869bd702b41cc82ce9bd302e42a64de79bce26fc18e89a29bcf0c24183899e9bcb280435e89fc9bc729bc32f89d69bc31bcc02a84570c39377e13b827b033137765028a1b19262a2a6edca6b11fe29f26ecc2371ae61aba6ebcd730d59375603784fd0d6a249411c4dd38fca1f8450b4dd1934a324c4d14dcf8a0211fa6e0c7e30fc2296a60dc5f71835344e6898dc09b9b0edc1e289f49a2720846498d129b97370c6e4ca810d7a29ba6e3cc93140630bc5004dc582c6046a6e1ca811b7a29ba1d4ccdb0751370650588c313e536fe46f88cd1b7b17c43034da59b4a29ec35e8a68981b29bc4eb8a79141217bc6064dbb8eba1da43564db98fca1f7c50f4db788a212926dac447094936ce0b380d69b63196c3328a6a9b5f01ec01e4dad9b5a26fc180899e9b5b0c5c17f89a29b4b1aec3628a669a8b244c4ca8054951f113c26085370d5a24942bb86db151d303e4d680b913f52fa629a81410a5d2c8e3f187e514212576150825312b3091c35749558872112c4a84941801225024a8c6ad124a1bea4a6c61d12430654490494993420cbc4ec494583462c4a4a0c0a5127b0b441678255037d24d626084b90ad21164297493185520c2c624492d87660bfc1fe4929898210f2492c6ad049a1ad2490c2490379247615783b305fe2b9a48bc86f17d1241e3258b229207213c55e48ff8fc2303a47ec79d1621003e487800e91f323f449a48f791ee24c247ac8f3125923be48b892891cf244c49248e59236248246fc90b1239237647c88de91b723bc46e48d791ce236a468c90711ad233648188d0918b23ac46648c191ea231245bc8ff1181009e47288b6802f005c013493980363512038c26b1b4900f600b803c8073005c01c403b802e00ea008c073002100d603980348023007c0084035803e00d2003c00700e1001600280708007000c038400f92a2003a49ac93d001d24c649a800e925b24b4007492992b2003a492c955001d24864ae800e923b253400748df9272003a46ec929001d236e490800e91af252400748d1928a003a466c925001d2316498800e9183250400748b7923a003a033c067001d0196032800e805b00b4007402b8056003a013c027001d01a6034800e805300a40074047918a011a458c8c511810176468805c80032344000488b91a2222a449c8d71125221646b88849107236c44148af91b62332453c8db115d228e46d88a6913f236c451489d91be22da44ac8dd1161017644f805c9127227402e4047912a011a448c891008d22164498046800322140004883910600026d5c64b0c82194c4e881b90ca22d8451f4af580462bd267fc02d19fd35964258aac97bf21b45ef4abd8f462af2580c7e1160134663d28d6497eb1e945fa4c0f8f46303a5cfc6ff173d18ce2fb863298a70d0c6a64c018c8634625f3c3431a79142e3d28c0085171924629428990de2f9a05fc021017d0a1e03b8288850b01dc143417380ee0a2a0b8c07502e5026603a81708027004c04c41a780ee0a1200ac015034d076601181d883af008c0eb446b804a11aa019c0790a15004600880328a1b01e42864035802200d257fc7df15fd2c0e3ef8b029a8b09246a24d4f90d2353a6d4c33511a5369603f8da49a3b0cc468e4b8b805a2e2a23fc02d08fd11ee016847a88fb00b423e403d804e00f2290c0810a4102be00c80ae854301fc150429f80fe0a7a152c07f0549061e03e81868073009c01c403b804e00ea069c02901a5035601480d483e700ac0f941ed805607b206bc02901ad0a8e03f82a2838b006c0e241f1805607c20fac02b03e907be01581ee88b3007422c41c38036070a0dfc01b037d070600d81c0837b006c0de4cd589a633526d3c55915c9369612382a29b471b6c30c4da180a60eba6cfc4bf0ae1367632b87ca9b3706142f64d9988ca35826cbc6d3101d36560bf842c9b27141427b87829b231df427c87849b1f1e845574d8d8762361a6c5c4bf0e621ab26c4c0370955361e3ef881e9b0b168c2f24d83806e03ea6c0c1b7043d35fe2d3881c9afb06dc30c4d7b844e09fa6bcc449087935de0b183629aeb14742f44d738daa1b5c02a4d71845e0d8244bc89700b935be25986ac9adb093411d4d6b88ca31926b4c3831001359e134826705bd359604b8383057d04b609682be9ac706541b04d618b4e148c2a34d5f828217926aec7e11ab71aec3ff4d598efa13743c14d3f854e02e469f4d578d8a1d326aac183085122ee3ef87fe90ff21fc0004881850a011c44088ba9aa708d41b04d5181260afa6a7c38b101d353634887dc9a971bf43a74d498ab21f426a3c185085535160ca81c29a8700dc0784d41832e0d8269fc2fb05c5) (ReplayFast.packedGroup 6 0x244c2d18867069e23ac65789c90b4e1eb44e348eb90ce23ac4b287eb1c021ebc4e789bf0e022afa60ec1850bcd244e4e887eb1c56219c48948a1803a30744508edd1c96219c2d1834f195e384c75a82f91cf13ad67098eb49d6f3adc15f4eb58f5a3b145114e138b4e384c5124e4b90ce168c1a78caf14ba169c70fc7ad149d32be2c385e7101a204409d88f384b20e92450c8a111e62a12487c5830a6523ce3f587af0f56281c53b83c516c5228648782a910ea1ebc65788f319821c0443a8bf71d72006600c8e008b6722842d948f397ee23cc4fe8e010cb638845004caf9c3e168c43a87af17ee392c2d38eb50e0233044798cae9d6b1eb45264e4b8c02242c3808cc11c9627ea487c7af14060be44878a69034621d4665836b1da9243e2d18289121e264448b4c238bee308a60ec01d183a3ad276eca851c2628c276dc43b09f611ea764c59d10213ad67648e130fd6207438187ab145138162f385ed09ee14826e3c5571d69307600e8c1d0fd61ebc7024c1d983a371a75cc7af14ce28040d182f905823ade0498ec09c43068c6164dc78fd61ebc6e34c1d90ea1fac4108c93183a38043d788f29c3f21d400dc01b0db232d4406495d903a30bc3818a70803b1fac154801d13aa274c4e8895d138637e41db836d103e1bf438089cf155a272c36c86af04420d424aec01d13aa21bc4e8895d1c3e271c43788eb12ca1fac70089cf0e022afc3dd89be9c3f23ac4b289d5069e169c71a89c892bb2744437891391d625947008c2f139d00764ae8e1f12ba3ae47108eb7003a168c7428913132a165c65782890bce178c760852f030a02bc26c800b08b13b6600f80231912250a76bc07900ee1d42766c7eb078e3aca657ccaf05122d063768b4097b7394c0d189829217006c52d890b17b5387609c85ec995f165c70e401d985e3a14703401b9d9a1b6400d801d0c392fde5fb8cae8033006400e85970a712fde03e808117ee17b2710ca83147e0c4c7104ec18b2e14ca757c4570a412f960c280ca92bb257475b8ebf1d5e3b0a4aeceb912ba168c7608e85122626545448289164e29ac6d881a317ca30b453e4be597ca37ea76ac59710213b4e01280210a953b2e44b888900213b065418a8506263b0452787cd0ca61edc5394203840607fc12e82869d83243c4c8834f0b4e38d452e495d9d723b0475b87eb069e3b2c74289b7030a2572768c5130bd537762c385b50bcd25764ca8913104220746178ddd07621bf453e8327084e10ac1cf8ad904d62572767c033008e232a766cb19073e245a765cecb0fd620743808e069d970c445d34ec18fd62a0c5428821121e26441d883c514063b044da8185064e109c1ce8b2d19fa14642f64ec186261f346fa86530ab23b045394ebb82fa10a275ccebb1d72387e7658ebf174e28bc1db8e1e9d973afc5418e21147d3b0e75f8ec91d863b161db8ec49d931fac5d08a2c9d8f160c2b885e5097e12e42904ebb9d763ae443c8eaf1d7f0c4c1858a2e9d5f3afc76387eb103e1bf43808703174e28bc53e8a7512623abc5354ec7876e3a145174ec586da311a761cba7145d3afe54183130f9a2a0c1898a2d06da38f4534865314e63afc760c7b7149d3afe2d38a5d1d7b160c7334ebb8fd63aec4104e1f945e0db470f4ebb876e3ae45178df9174e28b275cc86f1d6f2a247428a849d6b119431587950a8d3ace385881e86ef0ddc758c6c90ffd072e2fd81cb0c593abe36c866f1d1f3a3c3574ead8a5e3aae21c8ea989a61162753cdf90f993a9674185369d4719bc5bb4ea18b1a399a74fc50b0ac70aa42b183529d3b134c2bb4e9b88c618c274cc4550a693a5e3dd8a029d2b1eac3d789fe9d270edc5db4e13876e0db47094e7188b610f21b8c2a906e239c2748c4fb09893a1e7438570913f1b4430b4013913e004a747c9210c313a3633586e30c313a2e53e85f114d53a2605882e09d0f058c2bb4e8586262e9a741c133011a02ba096c2a902590dce36c8812825b0dcc0964e818db21872707c2af1c1d053e32988fc820b25a40018007000a236a044c14f01120412726c5ef0c921832093c2a906ea142c3ff84cf1c9a39fc09383529cff160444288ce9cfb00144624e7b800a239a73cc7af1cef1eb44fc4b0d8d8a2c3273ac29b0f0939ce3868a749ce306841614a8f932a244c5358533151e02a404f852f0d5e239c22b822d00a939be2998e6d8af6142a735c7af125539a622a861e9ccf11542974e65889e14ba731c7af134538d62c6880d102238d46864e618be227a272fc9eb0e06279a72ec9e90e0227aa72dc811101e1bbc56f4e598bea17cc43f4e57832e08e272aca3307662822729c07300ee080a728c7031451393e0e38c1a9c9b0dc40d08cca9c9727f44798bda9c9308b43574e4782ba10a2722c007000600aa721c6d11c7d390636e861c9c7f19ac30c4e3d8346332a71ac39f165a2bdc27085771c6a14da71dc2bf1c73024c2994d0d902234344064e379596203a687c4fd19a9333e2c68811101a09646678d0f1c6604fc02a8af70aee38d60468dc49c6716342994e318e023302717c703198138b629588829c572e844e14e299bee1f32713c987128e2262712c6691471388e18987cc9c4319a43e64e1f93a6384c5414e1d8a5e205422b8b2c97c71b645f18cfd1019386e0e88c1a9c33282448e8a3297c7))) (q (q (ReplayFast.packedGroup 6 0x39e4407881117e61adc67e8a870dc2190c6e14e7987260e5467e805509c220326d1cccf0b1a20444068393072a138402a4adb8172267448d845508ae291423285570a96148c5318ccf15b6396a62fc7ad14aa1ebc50480b9054e1eac53c82f51d1d06763d38c5e812b1ebc50482a70f5629e43d68a550fb20bd4546809514de067435b86191cf226ec05c8da31d1f0cfc64389d69b47066c3d28a09054e0bd46d14e79812a29bc3ec819d0d6e18640cd8a8d0f4a1ebc50482a705ea0d046d1cbbd1465067604a8a6f151a1ebc50482a70f5629e43d68a550fb20bd44ce899b12b6246c48c8e8f150e3be41a1834113ae28cc0e8864f06f6213c14182e305be39e448e81fd0e9e080420180b1017602f41d883b9143e066c0ce86fd0e0a00bc0b68b870c32368c6f68ab701e6093443f8055085e026c4724ef9812a29bc56a87af14121eac53c87ad14aa3be47064ef7822215da747c09514de1ebc50482b50f5629e43d68a550fb23bdc52284651df20d0c4eb81d10caa18c431786fd0bee2a043688e8e9df3119415a89bb0172155c2a58de90a46168c531890f0b063a0c2ba4ef795aa025462fc45514dd025654687a515aa10fc3d78a09054e1eac53c87ad14aa0bd461a833f068628cc4dd837b18be025415f4ee98a3e12aa276c43708fd10d628f85ec812b06940cf837b0f4a0a9c0498097012a14cc05c899b12b6246421a857b100a1f8c2c18a62886b17bc3658891111a220c29284670a9e10d42768ee898bf2a34519837b0f4a0a9c17a82bc986b29e465d89d695ab2b5477c4bbd86f60af256ac7af14121eac53c87d90fae0bd45de8ef713ae074477e8c350d6e317c77f8b190dc62a0454385f70c9e2b5261ac9d71dfa28241538c35101d3bde3d78a090f5a295417a833f06863bdc5194eff851629ba77ec19b03463bf277bc2a7056a267448d89bb01723bfc50f82e107623bda780c24d06cd2ef64ce891b0f4e2ef45374eff854e304277ec61b14dd3be67798ef915193bee1b1836904960eba77cc7a50f5e282415387d905ea0b0415f819b06f6186c5198a6f067e068c4eb4ef78a6a14bc7418cfd1deb0d8c12583689de7024c29a4ef182ae17926b6c36306ce09d46b64eef83721862776c7a306f60c2c0d18ee69dd7196c6de4e218f4e3882774c2e11d720eec44b4ecf8ffe1ff41bf837d09963b3a773c6090f2e0af2772c90f0b063a0c2ba89350aed3b8e2cb880d10220964770805509ba178c2f6841902bb05740c34ee1827e3b0276fc1b90dba1b6c16682d1027e015276ec7a307021b343ff44838bde190c381862b0fbe2104381881d09de120c012881f1dba054c32185ef0d8a1e8c76b874d112e232430384ef099200ca241c7030c8617bc42086c50f461d3424186069dbb09946004ec78666234a762c15f01a53b0e0a98ab69d730b8413282e288bb149422e854a9d6b025415682be968f14cc29a8143168d2c2e6f58b0a9d3f1a2401b84a89cf32a0453c8e6f8bee2b52735c005000e00a2731c64111f9392e2d58b809c7b0aa471d4e2b862638f25e5c5171795384e2ad855714a1351621f852e993b115c64e449780f201cc24b8976995f169c5244b2b8a3a17b2489c185064e03ea486c29b085123a604580ae8b030a6c3c045638f6e294a1bbc185084d049e2cb858314c1007600e803d13a2049c3f5837713a6207c38187ab13990dde3f58821103e0dd43f587ff12261b143a489c9139623f475e8df91bee0c542b1899e824f0f144df87af13a6049c2d183b713860f144df89d106ea1fac1bb8315133e1eec4e385a7139206142c087fe915f195c4e5458193a21b1435d89cb139e3af47634377924623a44b183768ac736bc4e28be50cc62f1c4e3412793a21fac40e83c5137e1c0c3dc89cc807b007401e88af0ac6160409382f90fd6207c3818e94824f2cac09388cf0f56261a467c64f110b1c0c76b4581915e16041e283111cc6168c285857b110a21d460e48858f5e37322c0c8af0ac60f145478e6b119e0dde1ba87eb0a161ffc1bb85808ac722bc442856305f20dc22b1c98f121a049e1ba87eb0a16158c09348af8fd6208445783c50fd62df474a4a8f8f5e25aa467c7af11e122be3f58821110b0f141b8c7af140500f600e803d06e23a1445782f9140a22142d387bb14a122161b88e850b46297c75f83750fd6142c3ff857b0d8a1aec535888514f922be45788cf12270dd43f58e9e919f0dc4742899312221fac09348af86e23a144c9895312220dd43f5850b0ffe0ddc36286bb14fa22bc535857b076e28bc2d18884915f297c2d58d44910b14cc2ba8ebd1d0606147634581825a1b1c4428e0b119e16ac2c0437195060c4c657403d9d8600743f58913007a20841e283710626157652887bb14090dc63f5881d0e062e9c52887b714e900f600e89130fd632bc1898311136e06144108caf06260c444db899312a6265448882f506ea1fac154834f151e297c29183c707921fac40e8709113622bc1b8809301f603d401e80b1090215742a4437186e2142c6a2c57d0afe382a547c313062226dc4878583012602a429782c3034629ac22b8d4514d6207461786fd14fa1b745474caf85520dd415f80931cdd244e541831306ea38f453482a9057e024c4758a3f08aa39b429c48eb8626228633488fc803b007445089d513a2) (ReplayFast.packedGroup 6 0xbd418e8c3ca01f2fec7fd89850f3e26247fc853b010201ec25584ad086e009c3e7500d810201f46c2402780fe01f403d806100be018c17a8bff12c203e407d808b01ae02ac01381eb020a087418989649ff72fec4c48b1b8cde2c6a656c2f501f22ffc4b04bfb902e14ec040807d00be018c5fd855512f23fec4c28ebd0ba201242f24bfba01e14ec8068ff9183e1f2c4c2878b0a8e11946568bfaa01f020403e806100be018c2d185a71302160c2f2500d8c42020403d80630c8219448008978a0173fe4804c79f2005401e0558532a00b077c10c50038a7601fc03e807b00c2017c03187cd0f960bd42ac855512c225e407d80f90156027c08280d7061e0c4c4ba89650cfa2fba800c4ab09da12b27ffc47f08761ab27fec86f10ee266424189909ff73fe4322879f00fa01ec030805f00c61f343e582f517ee30e44c884830ab226644b0886f01f625d4055830f02093fe641e8bf69fef1b6c22686ad0a0610f27fac3d11fe604cc5624ff3863e0b3a7f8c29d0ef93fbe1cf8aca9fdb0e441b04feb908a2072754cab31d513fa611b86b29fc30b44166813f1fc13f9e1668fe5871a0e3c02a4fe385a20b3430c861b027e13847f0c25900a92b5e352825715ae2e1a7efc2350e6e1aba12fc25f1d653f761b183690286092c02a4fdb86720cec01c4fd98f3e21445d34fd7909e1d3a7eac55717f938b6271814300a914a62948e2c9fa73f442ce8cfd16ce0e4c4074fd1902220341ca8b669f9f2b2c1d188109f9b14dc30a82d29f97147c2f14c158f461b2c60a4fc992da0014001800711e93f1e4368fc5853a1e127e1c8d51462211c54648d5907e213451946cf8a3e21dc2f64047808e23543674fc1814a02b408e4eff9dfe15d27dfc961000a001c00188d69f7b0a9c3d38c429f770a9c17b82de9f7304fc0574fb78dfe27a26d1cda305be0b840e880b913613ed648e89da9b47292c6758a0e99cb33946d14e7999ca39e2585cce516150676672819c9cd733947354b4199ca2d02747cce51d1d38de6728e369dbf339476f491b99ca246a5a3cce5168d3b8e6728ee29a1b33946864e5b99ca396a722cce51c8938d66728e349bc333946f04dfb99ca37ea5f1cce517c537666728dd89bdb33946f6406799ca019a6ebcce51bad0196672806480533394014406999ca01a2015cce5005500b6672802c8de733943794cfd99ca33f25c3cce5170d35ce6728d7297e733945f94be199ca2f825b3cce516cd2cfe6728b3e922f339448b4b2d99ca2cb25efcce517bd2b7e6728ade95fb339457e4b0999ca2c22570cce515c10156672805495b3339456c4acb99ca2b2a56ecce515b93ece232804a9f63138422c4f0b8c9a3c2a6bfc7e91afd3ebe26984c29f5b09441514fab826a046a7d4c4570a6d3e9e2cb8fa590d620327d1c6650cae23140dc88cc9f3f21bc7cf4fa1849208e27cfc39b1da93e762cb88149f3704e42144f99826e04727cbc2fd0f993b0e2758ec29f2b0b3c1698339037d38066728e00831b06340ec4f9390b220327c8c71d0c7d3e3e2a584ef0a9138064378e009f1b0f747c5c32505e53e2628f867509593e1e17a87d09f0b1a343ee4f838e663c7a7c0c15f01a93dfe2d38c2e9efb1d642f449318f4e24c27bdc483001d3de62918f788be711042f9860c9ef3169c2a44f778a2e1dea5a5c7e916953dd62b885050d5905360a5814d10413dce1ba87fe9ee30c3c3e64f6f8f3a1f427b6c2830c9e1d3a7b5c6b715fd3da6193818508453d9e0a983ce9ecb05f42f24f63861e2abc007425d86420b420c7c26504b9062e0c7818b0579097612e83fc9ec302e41724f5f87220b4a7aec7030c613d3e0588f4e86f30de415e823f847e0ff27adc23506d13d663f6879a9eaf13bc3154e89854e0bdc7444f5584fa0fca7a9c23507d20da27a8c37b10860ff27a7c16d01e5301617b83b318093d363808cb69e97056406b45b390422d542d94d3f83a234fa7a4c8731e8f1a2c3ee4f458e26225a7a1c2fd176905461e682e102a22082758c3811d6102d61e680b505c13d0633188fc9e7f0f141578ae89b4f148c6d34f3d8f420bf43e84f3b8b9a15c2710c65b1c413ce62cb880c9e6f212c79ac79d0f993cce4258aae9e630c1c5d34f2f87360b4a796c74d0f96121c3154f2b870a0d82794c271054104ae200812b07f92d3e2d78b4e9e4f078c792c29104fd3c8e43788109e4307841ec82f29acf0f2c6b3881e9e3f08d43574ca98fd632a278ec7a117553c6e0b4816306c93c6618187ce9e2f15ec400487b8be617d443d4f158fbe31ea789c7030e9d3c461bd82be9e1f0dec624492d850624b2786c7af11e93c2e2328c669e131fa46254f078a462ff2782c6471e0717bc5ce4eff89fa15da77ec30115d13be63ce831d0f9d32960d28ca49d1f1b7436d80549c2f0cec61ac0ab059d2eb6028804f0df12aee3d28aba95b71a2c2564ad588ca340a233c46708d22ae20cec3a10746015204ac7ab0f5e1eb452a87d90fae2b5404a8adb13760d0c0ce491b901e203430c81431759067653c8a0913ae074421f899d1236067461a8a6f1c2e11545408a451b8717dc62f419d83a21e240ce8a4518bf1194608c6550c5d2b6e04a8ad50f5629e43d78a090f5a29543eb82f518be28cc56d819d148a11946854adb81720a9c56d8a6f087e267448d8c11143e)) (q (ReplayFast.packedGroup 6 0x416666089daa0af0f1415782e6a0ab0304032505382fa179a828c7df1185413e39987370e46279c4f8904d890627aa825c247053d412601385db030635cc3c04cbd8af632f2823c1df043541162808b6a9e4b064c79281c4a08709541b0504188ca1c345b8503f804e130425c81110232015456b8066a07b1f7c5c6503b8e1a020281cccbd13d140de0f48198a06b168c61750338fbe2072818c027108621044ee89eb0d163d246908341067e0a5401c8df1020940be4ed82af13b140b650c8a1313823bac50a502b9426068c4e05029811e046a735c027000639aa813c5ef19853ede4f58fb713cd409609f83aea047009c0028007000623ba810c037043d407e01b821ca03b09ec722c0271c893bae362828a807b07dc01e4d9d8f463672664c6b91dd5007640b801c98fb0c0463e43a98d3e0ea2652c2fb19912c363218b0c8d7f1afc652473d804e04cc02a473b8e7601bc39e403d902e00f27ebc6c51fad36764258d9c88cf00942334f1390823c4a00ec2b500393fde3f38c969e3b12bc7fb4ee78f4e3b9a715c79f1c55389e1898f1c920b24147134d158fd63452610c84f18413ac63d28eb0961b1e8c5864c9d8dca3272652c7a719493be62ac8ef89bab14146ea4cbd8f4632f280dc70d196d3b0e03c8ec29c971fa47254c6b908631aa649c7eb19253c861928f20812b1ea404a4e5784e6395a02fc4fb00bd3e860ca8fa09d8b023c7625019895213d42565017804e0014001800711a1403e3629003909e40227fec027000a000c00388f69f03023c7c04b6b804e2daa722c0051c893fe61c588109ee70abc1714df5878a2d6a6e1c7a506f6317617b8c5c996b0ef4650c1d11f75326e0e88dc298eb1bfc3a64c638f420412620c7a11be930e600480ae985b002c08d4bf78fca2fda610c36f1259300e0558bff866e0b425fbc7a51ee52eae19882cc97071e743fe4b7f860e1f3254cc8731c2126760ca81be933308dc357499581560b4a4c8c3b31841263642d8b82931302e44c2c2a705c525e632b879f185925d638c8b0304ca21f24b6c00b015d258604980e290fb17bc3164477863201f2040c5ef0c922be203ec79f175501ee3808d1680c7087c10e81930385017e21d847c809b1b4c4064027804e25e45fb805f132a21740268999193626144ce88711322120c80c405f80fa32d4040802712f217945fb807b00be018c4c6899d20061744733898508ee310463a897512da3ff45f2898912c221f45ff4477804e25e465a807d010217944c6806300be267480185d11cce26147fc8a9908ee33dc4c44a99804e25e4040898d133a01344cc807b1cc612aa4c6c04d13321e74040802712f22fdc7fc807b10c625d454c898d176612b24c6cbf710c625d454c885f1322009c4bc8ff918c5009e5fb8ff9009a2664013899d10be21748078991132a1554331897d8f3a1f2a013c07d196a02042f285a3009a26643ef80271ff2207203fc37b054e0afa013cbf700fe2634013899510ba21c4601402780fe2634013897d201e267438687b71311009e02689990f3a2fdc7fc80270aaa267442f8ca080ff2fdc80b8c390dfa405c5fb8871132a01fc026899910be23f44ce407f810201fc320865d16fd405e80b83f717ee3fe402689991322406c4ce885d132a1e743318bc7201d406e4c88bf7009a205c381887920331eac4c4501797ee01344cc807b12ea218c43a8877133a26544c88663202e156c2aa896112fa2f944b68c7511f9405e026899917ee25d443a89950f3a218c4ce887700c226424aac44f12a9348e2328d22a02b002408d50138fbe2082808c30305c9403e040807d12fa32d42df85e4a01b0c041538c7ca01706cc16950098fca0dbc3ff44eb89d613c43a64db38e0232a2026cbf710ce265441e885910d6013263ec3bd15d125c6260857080c3211464f404d80fa31f40408d8510de25d44ce8c7d1322018402f80631b66261480483b712e230bc4c68373072204143d0830f0099400e040807d20061792026c04d0f9940264ce8db3130a2644030805f00c630bc4108823131a1fac3f486fd0db225c44c086af0b0e0dcc1ae8575200716d4013897c9ff7198c63f4db3932221bc4ba86570f3e009c4be8c411a0932c642c8810995b0c543e64c7782320d9a639c55517f930f6362860687531e8c1d44bfb877a208a58dc1190aed25a61418fd692cb19443e840278a76020403e805f00c6205c7fc8bfb1312009c2ac855512c225e45fb8b1b130a32d480585e50c82195c63b85d113222594367886b12ea26643ef8cb112d230f46d9808b121d30f603f807b03ca0cac10e496980fa01ec030805f00c603e419b8abb0209009e5fd89891ff2009c05889690c8231cc33889650fa601f403d8c3c98e740244b4c02701623fec4bc8bfb13123fe463987cf16a61f4c3cf87a11332198c334898512d226444b286e31ddd31ce03e807b1959012607d80f90116035a013d00f18e601242c689990f3a009a639d00f201a15243c580279ff625e45fd89891ff214ec03f807d00f6017c63987cf0cd20bd45ff802712ca08744b0800b03ca035c07c4c7397f626247fc807d00f6400c3e987a105ea2ffc639500fa01e32d48068548a01f3fe45fd89890c821e2c80150098c822fec4c48ff9201226127fdcbfb13123fe47fd89850f3e403c3209002987b) (ReplayFast.packedGroup 6 0x1a473d879d0f6e23e42aa8060a33b044409f8366a3372bd416f5199907e20827bdcf7b1199465e27186aca32b015425c8dd6a0f33f9483c519382ca057c1b4519184f20fca8c7c15f011e035a8c6c05100a60eb28c5c87720d54626322887ca30f1a045bb4ec983720cc416a491790de3b2448b4965862a25928c2c1cf0e2218b28c1c5c10b7a450e0029142965721dc595518189b2137c2f6517f8d8a32428bec29122f70f642155179853a19dc10e51779dfe33542bb4d518f42354429b51758b1a396c40686d9168204d409f91739dfe15dc66a8536a2e31c843918e6aa2df1e043bd826b048e1a0c14f4ea99bae35cc75448d591aa28bc4218a8aa237015488c911aa2db137c88c516b8a3e17aa8b4c9a30ab227e28b3cdf70fa5459655280ab0a66137c67e819d22c706d416a4ad181fe2b428b0c85721f5457e337908aa2bb00ec10a515b8baa14ba8accc7f1341455e1488214a2ab031c179515389821ab28a8c32b1b5e03ca8a2d1412289453e1e88362a29b14842f6514b965a20528a4c84b150d451e1378780a2730c7489c4d178d72345a8a2c1690a0a09f48a1c003000e23928a0c50502d209f4002513f94662144543513d8f061dec129829ea277217c41d51398cd231fa89bc72510c220ea89ac24f059925a635d8968a267001c001800511f144c64268a76a25f19944e6512d89c60152151c21d0436093c151512b80aa115c297512980a204e4893c5210bc9449612782a089eb13d423d5123a14a14ca890cdaf01f1447e2398552a10716ec841511d867a061407a4f458e2a3d1288dc0a7059d0a96037806d00aa047425f911b054a1bc412d511b8eee1da412d511987320e5c02a51178a6614bc09f911589c2015244ac0a900a90de62ba8571022212e402a41f986f6063c1fe87a5057a0de40fc81d9112a0052313c8430fbe0ef4313881e865b0cbc1968038a2270e4c6b84cb18b2e32c2888c3211fc1443e88689a70606268a886c31b061227d2885c9b3063628aa0aec5ed02ba178a884c7ef0fda284287dcbf321f6441e407880d220b167c0ce5103835a186a880cc97149943fe2cc8d72a1fb06ac16650fb8dd2067287cc5171b3543de1198004a1eb1b4c879c5971f2543c62cb90ef9f26334c76050ed83d6077434d47758eea179a875c36702c20472874c389070e0152873c81321cb0e54871c39300a92d863448b60a1c30e4c67e50df859a31541694fd390d63f4a6adc37b1ab5437623285a7146d436e2d38c728e37207c5aa871a847f090c11f41c985fe0ac40e48ba4a1b3047402a81610726435e1158360a1ab1e8c3d289e4a1a71c843918002a1a31ab435982770e4239f2867c09f0a65433686689cb0ca62992866c6450cbe27327f7ca6d0cbe2752013c0271fdd2b5e0138ad69c5b009c7164fdb804e3f6a7eec0271fb93f860138fe09fcf009c7f34fcf804e3f3a7e9c0271fa53f460138fd09fc7009c7f14e01804e3802672c02719c939e60138e78833b009c0ce4b41804e2d02485c02712153a3e0138e8e9c6f009c71b4019804e006276fc0271dbd246e013891a968f009c5a34ee3804e3b8a686c0271a19396e0138e5a999f009c6674e35804e38d26f0c0271bc137ee0138dfa97c7009c5f14dd9804e37626f6c0271bd9375e0138dd6800b009c0024003804e000a003c027000d1bce01386f299fb009c67e4b87804e2e1a6b9c0271ae5334e0138cd297e7009c5f94be1804e2f825b3c02716cd2cfe0138b3e922f009c48b4b2d804e2cb25efc02717bd2b7e0138ade95fb009c57e4b09804e2c2201cc027007100ee013803a80ab009c02a4ad9804e2b62565c02715952b760138adc9f330d9c1b081611f31432e33a872708ea18fa864c5ef0c8a181a2c7c0270b1e162c02a50c7827630d2862c31b0ab21f4a861c5551945430642887a1061e2aba585c0ab161530ce2f88c32a17f09540e150bd804e067440790bb84ae0b4a73dc027000e39ea85cc02703723bbc30d84e11fc1325654383bd14591e363c68c94a16f1e1c5b150b58f4a0072858c303216142ce2f385eb09b61482858c84f1e693f960138fe49617009c61a82d1161642be12a8143075542b612c825705a942ae0538333059d3df60138acb0d5d1d5e3ab8f7c9cfb009c0038e7ca153212c4268a2c9aef05a46bb50a78c9217bc628c7a718a1429601385950b320152851c19b03f942862c5857697f721245fd509fa13a2a343f18a62a13b1f7c3f48a60a1372a143ef8a86a1331acc35682770471425e01380050006001c4605091804e423c84883a119f9425641a86aca12709d411c5091804e423c2ce8e36a11f009c7e7880ca11b28ac4238a7c9f873f0c544508b804e115473386170c362fa4271825700a9422643a87dc982307446084f85867e21cc7c2508789f610ec2615085801a12f411d5083804e12e402a8589021615d2840c00b01a940a60af9028a0ff179c3b785e4a0fb04e40c3507b8d7627a283cc11106cd41de11786aea0eb19144f350738af62fc2838c70d13d1407e347901ea0df0c244ec506d8a3e1792456c8771fe1225644a88aca0d706142f550698d1e1e12833c3e107be0412832c29b0859418e2d38824a0c305a42f4505f804e1df43bd829b0a3a33f45968814819f033c032505d82f617aa108c027042200e282dc57b198d)))) (q (q (q (ReplayFast.packedGroup 6 0x4641ad881324c215c430683d307ae47842db80072046237c46687ab075147868ff85a30b6e499c8a1460da49208248bb811924c215c42d1835b102604441af9221076210fc320926f249e0fcc1378067088e112c02a825b0b6a48343d5860d0d2e06d48f0922a8c1b336c0cd86410d1a47ac3068a53140e290c53b89d518bf074462f520d8b4619047e1921d241a1a740da922ca41b168c3208677241948768ff921d23ad48360e09007241a48a4544524f8c820fa45638007249d49be2d183b107c60f9c8ff85b72286408c5bd8ffca4c3335421c8068a1ab4354930502ba056276a838d07113cd49b65358a7d148229448208a74a4d7281c4f78a53194a26e2934ca0905fa27c2933d023233239ea932ca6f14aa29147818a78a4c71c34412526194da1e9c4f7525fa3ee243a92eca2b0e1a28a292dd24722ed49669238572a4af10dc23d5255a01228ba929ca1b17ee27b28e6c83f2399494653f870d14ed493e81188df119a1af43d18dbca49b284c50d8aad1431492e19b82cea49345dc0b09247a3ee14ca922c003001d490692088e6a48720fc473524191be2334604800ea47f237c46686bd1b7d48f60e88e6e953b2a7450282f7145d2a7654a8a9ca47716dc003523990da1e0291bcfab102547c609a90288fdf1fbc3f587e7142d1fbe50f87ef150140c642091f1206145268a48a8b10822a0a694ca8b1a5227c28fbc08d23ed374e6e98a1d0fde29fa047c08f01aa47dc07d52339b4a1ffa917c483150547d626c8780963f014402983aa84130824910800523ea48bc9018b1ea45f184c90d4b1fa3ea0824910800507d245dc1ad881319aa15c42d1811107a609bc13a827d001a0ec421f8641163e48cc915883d245e47868f09235951a2a144248a30a3c348548f0522ba3fe1904915882123c148ce3d5800d0faa48bc8e3869708a20154918c1af04b548be345878109b2116258fd1f522ee0d6c409820919aa15c42d19221000a0f8c1f483d3076210fc3208fc3163e475c9069007245b488c909522b90422a32906cfc3245629b43cf920e963f47d41049221000a0fa48bb835b10260f4c7e191ff19aa15c42d183e307622c7c33a920c963f47d41049221000a486c1f4917706b6204c66a85710b460f8c1e9800d076211640298b1f1f8647fc906c82124192c7e7e185a30762190433b81c50b6a14cc05592291512290c5298555163d48a67e191ff245248ae3ce920ea453208454551f5841248848fa8004a44f29cc4e88a03136a34fc5275149907e45228f7d1ef1505488e91192258f3a1e944f6522395121e844f7522182d205842ba4d2994de2a1c6948a08a43f060c02a521d904229bc5228a550aaa3332908cda5242229b28fad20300d600248fa9176a43709e490cc2310331485e1f483eb0009485642091a4a42747fc4108dcaa42329fc35c8a84a41f443c3e6520d95162b365378a33150e2b345045207a40e29ba664ca6b13a6332453e520b94ca406c533520994e633245384dcb9b962a328ffc41523fd481e4eb8477146548166dc87eb1439480e13e82750d5d480601e89eca3ff476c54651fd90ee1e028ebd1d7151547ee0b481610ae547e617680ad035e01528fbc13302350826104806d00123bfc8fac11b026614ca8f9c2a9171d47c653d8a69150a274435e8c44a3df29d45208a7d1e1629428f6c1990f6a07ca8f4c6ff12d1385e35d874e8fb72cb440942eda2320a9618f82cc841301bc1048eff06be0a9430986830cd60bb2152ceff06b6204c104800d087e1904152868b0d1a19cc22c805309a613647f48ac70ae2171c3ed819b038a385c3d791eb0c1a290c5368a5313aa281c4dc8a7708ca342c726460d99b647a43d1860ca3d72a0454683a914dd1f6e2b885c70ce614142d18fe90d1a1a2c77f835b102619043ed8da923c7429c8f191e5a3ca47a23edc68d00de0ec4320829f0f0220f43ed82cd23c6476c41051e599b643548f251e994ce29245328a3923cf119461151e58c1a0ea44f481a3139d478e54691e1a1aa372a152c5b70549477e3e591dd8f3a1e7c53651db8fbe1f9c53f51d3866630d2619c7a318652c7e6f387d2854b082477f835b1026474c088835f001a00241d8843f0c8215c425884bf09e6116402a86750d1e178c41e8877054a066c0d78cdb23b2475c6fc88fd163e29b28ecca8b13ae29bc71389f09f8723547e151d794fa406c53a4e739ce629f28eaca670e1a29928e9c5cb158e13cc8e8c85f0bc5473e60d8a74a39b29f41d48a6aa397184c8e4c6872369471e19c90fca37b290c8de8a84a38b0ce416651c394de1e8c6e550a794da29dc4ea90a713dd47064eb8a6f14f246fe77589f0a36f46dc52a51bd94a629fc7858a76a3772a1c5398c1b14f546e65398465147d46de5228a791faa26ea8dac7af03e6066266dccdb14ce17dc53242ed83320bb40f951a5950e210c51644158fbe1f84540420984123bfc8d7856f09e6178c2f28415234946ce53689ef1c4e27528d8c9d114d22a0c71389eaa35f16dc2b851ad950a2a2453f8c0914d946ae5288a49149e302452642098f5246ac3098eff08aa115c1af835b02221ec434d819900aa082412d51ab8b9620ac3d886932353127c2f151a793da27644f589e5152a2ab28d2c57506b6204c3ea8878a3470e5402a51a188aa12a28cfc06700ca) (ReplayFast.packedGroup 6 0x335298fcdf725c94c762db8004a63716e42b8531994de1e7c5454ba1a5b22e8498bc58d10d6013298aca6b0f4e27b28b8ca0b077a27ca5d0c583174245c47438eab262305f436752cb862623f28b8d31122e1487e1ba8354a2e34b2c90492d90412190490f872321a61c8480e9171000a450c81188c511ce20fc3e682f5060e0bcc7e4521fa5b24c1c24f8ba108a221dc3678581243d4c4e87b86ae9743160c5d09311a55a134c987d3090a654c2e74384b925fe4c162dd8574a5ff042c08a92ff00a92e8696c930708a214cc5d093050eba16ec8d453058b764c0a5d0d2d9260e4b2c2999309097e114494085a3260a3f0c3919143212e2e847fe53058d5e4c2c87b930d04524c14811530d80aa08e40518066a6173f0c05680a500aa392447288f711822e869028ba0a61315c49798576a60f3aac34c871d0d594c160018e7d212e39ec08288cd251238aa981c57525021cf404692ff9c920192965d2cb25fd4c068fb82d2a5ff16e496952fd8766281a817cce1205d4bee2c68fa4a5f345dc71992f382c647da96cd2f325b14bde4dc831d1a914bd653583a994fa0ea454452f38b064bc62dd925aa5df26ac2aa89a8a5db1ca414a91fca5cf4b9c975ca1b25d3324c50252e7a5ca379c8038df6a5cb48243e652e397621e0254aca95153a27627a5ca1d078a281a4a0c0fb12823d2c07b52e1948629dc5ce8a52a5bf1c3466052dba5b627f296ed2091b954b6e5008de51b794b662c192c2a5af15cc2f2815724b14b5650983b7144d4b4e755845909be15c2968ca1d076e28c28ebca1b145e0edc8eb52cf942e0edc51552cd834627ba965c49f25894b2614a8780a473172c2e6920924714b1e001811aa58b16e442f85830bc54b0e2b8928100da3352414c8290f014b061d98a26a57f207c95ed2bd0e061c0453852bd94e61c3453d52bb866a0b3a95cc67f0d16116295bcde70f994ad6542885114614ace3e692b193fa0bf44f252af845e1aca956c6830d1e1162955c06707e54aa67628552a3d347a454452a786be15e2952c1651cd54a8e50086bb140547a653e89d314ea2a0c8f48a2ea16f42dc4f8522ba4562952950ca1b0a1627b294fc3071709183600584c10c194a764238845145948d68d29234a4cf4524933529b881217aa94cc14102860b4a85bc9eb216e279a942c06d25094a5e50780b913493b2688c8ec8881f103420785eaa52b0664033506b90c641aa948d291252742a4541884f145d4a465188a8910a22a12947ca51140a27b465289b6a51b43044f7528b86460b42944c37506de2772943c09100c908262c18208a28f09f48a3528580de0fd291fca1d140e28c453b891d13a948e68118007000a000c91f5209a3ba29ac3d18a888c1b18342bc4c3d853648e2417c8410c0e29a23b0c9cd24122992306c13702c2046a104c3b1041218344178c3d0c26480c93c844f2442115422b927b0ec249dc03488ef11ca1f7c6cf867f0cda14843a186af045e01543ea8e1d9c3a14ca3b0d27b24062bb41bc857500d208bc1ad86af04b61d8431a8742a4f720dc1bc822f106a1aba93cc37307260e541ac80552127134c3594e9d9fca0b4a61ec82f187a204c1c9839506b63a7402a4c3da12648844178c3d24f249dc3068209076249ec22388cd00d22394477927d0d1619e40078483202d49f647288ef0fbe49f293dceab0aee0d7c35950938b7230f277fd1c1150d30f6910882f0c1a08244b88aed06f215d42b888cd045e0d6c7558813187a1abc472806700d2408c1d886fd1dfd30f6104860d105e2bb44b8806700d248842ba835b1026408c1bc822f0c8225c4033922100d21ec480b85ef0f4610fc357871f187a003a77fcdd5160639ea6eac68b0cf21d0a417c60d04123bfc3099203089e488422a8457105e49ec77f844f04121154910860d2406184c22b882f1baa000c84b83b111de1f9494283f50f5e367e001927e905f480c1d885750ae2367c07e811b097e230402781350262424c40986af11de1f9441783f107ea0bb48f98104905f15c425f882f0e3e487293dc80d0fb649ea6cfcd9f00053bfe91092791dfe204c4069281081649ee41883f09dff49e4910928124f6000c9238efea4f7168c93c82090c1a488494283f507624a1c22388ef11ca36e43d7927aa50f3aac2bb811b009e4262942d221250716e4940d2470ae949e6901860ca4930bd49248a1b15163a4c51752498f9a48be3d0879f13c948565358a8b151248bc53a51fb93fa0c244d7460da4921834409835b22ed1836104860d0c26492490a91fb07621904227917724c2046447788df0fc220dc93f867f0cda1a1c3d79278a4ff239493ec5a324f7490c410527991ea237c00788c5247a23424b4c70d12d1498657692610ae14856037827504de335458d857700ce0d6c088844d242949de00184fd163507e60c581f8a4eb2a2c93487cc98b3446462c527394fe281c53b8e1b13a949c67149200a48716dc8a180070006490c811520194362a2c90089d2a29345245468a89108a2a1272ece5d13e149be50a87031431499e50e8a8d13aa00f44f7524fa2320b4a916ca1b13da0aa41a9521584b601528d2d1a5242a213c519522b941e42d44f0522995021aec54351fb80da33548fd521d8a4217a2906ca2b203628a28f0c06f07dd183610483b1087e1904910924922ee)) (q (ReplayFast.packedGroup 6 0x4d62250cbdf23ad053e25092d9029d24b62da8570894312840a78f3b0cd619c449689d31506380450d881306d6203441e8a2f0f724dba496cf3b094219c4335814f0c82204c1b5880d107a21bc22b819d0f723a9c3d089eb13b627744de892d13b13cee2508f3b029e20344098455107a184c104864126fe1a0c22b8b2d216e286c53a8a8b15064e0651791f18e0632a285bc80d10262cb40ce883d27024e148f887a113ba0edc85b5385942a28644ed90c1141547c64068813165a4dac7ba847d23e2067441e93431eea1f2c3e692ef05ea38cc054809f26924cfc02a53838fd63a4c728881ca70327c49b68bb4a6ff203440984550c261a6c3ae86af0496378409f8e32a6fb29f44e98a751c3628129bdc5550fa14de63bc842aa6eb168c2f352efa5de384c2ac8a34a6a328341db8a20a1a7208486992cea693391473582f2a1a71c34869441785a2105c1695345a2322eaa938c49f093216d42f28553030640a42ba414fa4e2053c92d507ba0f627aa938c14f24e1395672a8a1ea0a721dc829527180da335474350d3942a0edc5144d9f82ce367a84bca1f151a28cc91490089b3f057c2b943a7a68a20720a7cf3b0942184c10483a70cd61a0c22b8f75212e49c46cf814f0d5e4c4c9a4857510ee4d420a7c72321a63f2400290172286408c73e88e7060e053a6cfd27109423cec1d386131b3d425e25084571e760e9c3418613041249c47ba8d9f10ee0bb484b86af26264d242ba9351a6a21604125829b24ff176c2145097a4461c8c8698005212e408c73e810511ce0aa418983751c75367e7ba927f0d5e4c4c9ba9205269215d4299930d1ffa425c1db8d9ea6934d246f08229258d4dd67ba9143261a14ca93fcfc30dfa1c8c7fe90971952450a938c4a108ae31641d34f8b95161e745464c598b7615d497f81570eba1d7c2f443a79e76128430983a71f164dd4338845726f619046c59379229218d4989927118b2493c056811b1182019c47288ef11ea15d43f2927ea6f712849ba84570b7615d431a92fea6f3452486f9270a6eb3cec7c584a108ae4dac92393750ae94dde0548532a6eb16d43de537380aa4dc605491229eeb12fc7ba536784524d8e146825aa4ff0f1493f515da1ee4a527c5cf3b0942184c10493670f724d8c22b869b235e4dac8ae8f8b21da43dc0cc4f8b805200ac7c5536d93e20c3c5194e519ca228b299ad33523ed4d8e3dc8f3b10f24d9c250820908ae46bc9b585210a6617b483e80eb013e039417990ed00554a0619082cc874f3cec250864126c60e9c94086712292115c88c9271a44649c2940d3631e764d9c8d7847d0f7a47c62da91f0874f2c7c1d3936d25014dbe4968a04a6db18d4357824b26d301540569122a5033cec2508613074e2c7c8d7936b2502029448751f18aea47c42a953638f724d8c79d84a10c264d9c34d9369231a46bc9b5928122bb0c9400181e11e420a44061915ca6d746bc2dd93350ae94da688c825d09a64c229b3c455094146be25f91aea5034a5487b824b25014a56357901d252a1d0a9b2c5bb1ec94d8e3dc83a7163e3cec43c84a10c264d8c34d825d261204fc05584bf0a4205729b1c3a70c26082424f91a90bda16ec2db813b07560574125928b06461abc072901d05e54d862ba85770b963352941ca3f136a280c90fd1b91a0509063a882410e99088e1aa835304c6088a893c7e5243d3cee94185cd0aea3cec26984a126c2055c0368455224d4d862e6806d1e7615d42698cd50e3e4bfa998c003021e4cc402a535f86f6282a9aec5b910be49f49adc71f10754d6673d800520463ff47e490b1001d4d4e53b8a531772290a7cdc13f1f354d26027810f2503019c11c527d99aa4c842e5883aa493286c4e98a75145e428648e8a049efb0abc50244a1a4fa16342508e871d56127c2dd8ef10ae92e863d382be894349f42c68ba10c824d649a48813101a4a04700883d0b4616dc4879309027e12e47558055033a128412882550496428434a8f7d203a492410a50a1a4fa163440993592502243c98484b9033a16dc1b590a126a6000c0029097020a39ec73e8e2b1199022e0458028a6b349f42c692d9a5f24b0a604c9fd140228146048a02a4fb160c93e85bb25a615d424f8ef0a4fb2e8496c9349041219049a785b70b6a49f434986950942127c2c18f7b26ae12e490a9149241214cc986827b04e21f3417a821526b201540d4806701160bcc3de5359827204fc2f6842310f14c369ab84b926261abc114930ca6af1ab413b86b2a4fb4b649a4934f0b6e2e842c190a10d3a11449a98003000a425c8a1927d078a4d563dc88f4a6a71ccc98986af04524d469868532a69f160c940534d85fa0c544d1534b942633044fe53498b0616e49698575093e17940ab9280a68b4d143818a03268f324c50c5345942a324c4ff5343952a1f329a0c1a904293dee0019023202e00147bd9142a67f08a499e8066a09f27bc82789e4a67b076c0cc533980064ce299dd31300cd4ce68119017000a233400786c521914cde0d48198a66b01ac3a192fea60715c425f853325024c0c999c06b0e854cc639b932f84521aba996c11500c94cae3628bf6a14319f46c58eab08b24b4c35690a100a21ccc0b192c6a65306d4166532793fa120c5015325890628b28d3ca9d234d4c8e95e881ca5e34bc4961532189fe) (ReplayFast.packedGroup 6 0x8246288d8b1f0633247148635046e0014983c11706d138a633a8677260d18d662880af041238a431a881322261ab41ca84d300a94a1e057939d06f138a66288cc91c5219f475586350d5938a662887b12292332405788d70412190494387b90c6a38a435784d30ade08bc02a8533027e0d8a943d0d515da239c46d800f1d0a2312664cc51015e082466486351bd9332662880af19920dcc1c983952363115c02a4cc998a202bc7c187b90f6219c43358d8b11ae08243209149199238a4269856f06c60da41258055071204fc8d88167250d46c62d191431f92408c8288ffc9c53488c58d9396999302bc3dc87b10cd6452446b92230ce21904576939698a34e640578cc90cea4b4c7558e870c82235c33b8b1b18a2116402981c52741314621f88db119a237c46285f118a133269cc80af11ae08248bb811702321ec49208cc90cfa4b4c0ef85b7000a4e7c118820d271133268bb8111087e190434e845100aa08ac1b0839304aa43548a4939b03d646c47148cc8a48310fc92053a18b6e4e7e90c81e900094e6605788d70c2619ac338917708ae045c08c811100aa1ec431b939b27324e761c98812a73708ac0cc539980d2452491187b90c8218dc90c93979c52239a9cad0d51a714e4e50482a719e94e3e539884114f14b3696689d4992b3254501538d94520ef44ff538b846e0da246bc0af0412235c26f852d0b1e34de7f28d371d3949ae232920b8dfa2dc28dfc9fd144e0ef490548d791ae1eac46b890f014a02b410487a9200e02bc8df8b8927163aac22c92d31d0e014c26c85b724d6413c3468871037e36a40ae526b800a08c41b0838524d54e2e228868b1fca015486b904ea37f184c22b87d91fcd467e1c291d2982f289c35e8a2a91af14cc05280ad200e02bc5c482090c824e348df919f0cea19dc755845925a63a1c496931b09b24e2c473806711ae23149779243182d4e2e2db938b000a1ddc14a815ca33f08240578b89237e14cc9c680a5271e3aac34e92d31d0e16e42db939311ba23bc007919f11c94e4e0d581df24314e3e299938d014a02b421f84511fca01541b0822f045649028dfc533271a48240529007271e46fc755869900764b4c743892d263616dc9c888e711ba019c46888f924862ee29c8c1ab000a08c40ed829306c20b1c10a51bf8a664e3c9c69209014a02b48038641093e114434791bf1fca01541b08363045e089c115811711ce498446b88c524860c743e6538fa71a0294056869308a23f9402a8361045e08ac82785b924c14e3605280ad0c82184c22b8fe71fca015417a836106c608bc113822b022e239c47792610f3a16e492187cca71700140f48231271318d413f537f94d6272c5e48a26a6cb001490c8ddf04da1e029afc00503ce48629acc8e700ce01a40329338a60729f45158477139d4b6652589c7149a40ec4fc52079f86481c5455229a46a2a3453c8a8713ae28cc54092290dfe30da90cd2190009474651d8555149546fe2dc91d0829f1ab49ab8742815f053c057858d26d5367e6cf80d4a26b0abc9af504f80ce01a40328f7aa06329dc5368a8513aa281c816c703010140ae3ec8d0b04aa0b3a4b4c483142502be0a787ab029e243c4b48583015e1a2c81540af921e25a42c180af20573aac98440af829e243c4b4858326b2082421f8641093e1a442289135237e49c443a87af26ca46a42f685a30b6e060c0c28f7b00aa02bc146800903e24b64902902b205a1cec818502da05640bc114827f0dfa413c8168f4b104940b6420902d13a2293c50189b505f20f1457452d994de2a3454389d725b227c28dfc90f0b064e1c9ac8969029e1a4489a91bf240a48d422885832606168c3d78d12a37f29bc5468a79150e46fc4eb513588a2053c4878209015a01549bf8335223221d489a8424a6ff053c48780ad0b06401c24f926b8faa0572815d335261a40aa818d0311e9649aa4b4c14f12d21f548ba536b90ce20324b4c58312d14cd650e8a77150a38bc503530da16a27ac4f38e2f13b1496e3818ba89a171f64168496988ae053c34286870cda19fc9ac925b12d24bc43d78f750a4214cc04993350aea342c41e85ed0b6a061498692271082290c4ea8a5313de281c9bf89b8a61b4e2452a4d0b8f5a3dd499a85750b46024c290887526d617b40c18185015e000c98686fd2716287453b8a4313aa294c54689ef140e26e42328d0b00794e2e6dc922b103a4e264eb8a4513e228244dd937f80620be405c8c4b8aae037a4b4d25b08ae053c343866d0cfe4d64320923518964dfc4b49273151925a670c8969216a279c4de89dd123a27629c3d30922ee33549c2c06d23ed4dfe3d7814e92d3270450a8a1f1432282c4b48a16989748d43d78f750a664cd42ba85a326fe2a145468a31140e4814625537f9b72344c70c525b88ae053c309925b066a4464166536f878a4d7e1828ae8a4b7053c336867f26b24d7c63c925aa4b3148403684f724b1496e743925a98f34d5c7ba8c78a6bf053c33f868508ae4d7c66a806d09fa13cc2999007015a061c2f24e19943e29e470c89d6a6bf12fc29087d50a66401c056815ca6b31ea40a752d98d8a3112815ca13205628545868a18a56b2744516891d1405489e91389eaa51336e440051d794ee294c5218d6b14fd42de944935f13b5053e2c1814ea15342a495a4f3b80ca))) (q (q (ReplayFast.packedGroup 6 0x429a6eac87326c92b1e3d48d0f1baa2b1a6dfc635075202bc46b8209102636fc93090d7272d36fe3d48d0f1d0e3d8c8e78ac79a1e2c6c21f864111be236c477800f0f4a1aec6df8b1b11ca19043368687158d3d8e6878e87087e190433f868b0d1a19cc6ea8361046200142e391e29bab19cc3468b1b0c82237c4728ac791a223143d78e1b11e918d61d480af0c6a2b1c57685710aea0de408b835d04aa1ea426992b9097e02bc414939f22b920a626992b9097e019c41486ae958f0ea49b5856f8c6a02bc8f68209015e235c269856f21d214cc09f8efa8c6b02bc10488130c6a35c41bc48298e8637543368eaa8c6b0ea43d48635041202bc69783a910524a5458d87ab209d20a631a8209015e0ea4336929518f118d610480af1a5e204c1d4867f015e1a2c7558b1b119a1a34462867311a210fc46b90d51976236a1d4c0af04120ea431a8ac710523d8c1bc9287070e4a427b1c83d101a31462dc9148905320f440a9149105220ec2b886ab06c12b1e31a83a9015e08245638c510aea0de4943835d070e33247e14c51841202bc1d48635158e20f490c8c51163615dc743806706ba1ac4406871f2485314641e84d31cf243a42dc8fc2958f20f4697881510522bb41bc88e711de08bc41f8cc911c920a6697929516363a1c03385b9248518d61d480af11ae08243208ac71ec618d48eb8829041202bc1d48ac72432235c21f8f7518a22c6c0a786ad11ce236c41687a1102a4d62628c209015e4a545634829841202bc1d48ac72432235c3208829255a134c58d88e711b631445da4829a1a2082405783a9158e486446b8641105148667f4856f271520a68f684d321ca488c8f6856f06d208bc11a86ab00aa0e24414930b24ed43461d480af11ae08243208d2f21a24ab42698b1b10264862868cac7075202bc46b82090c82204c86852dd83061b3a8ebcac7075218d446b80af041219047ba91d70d064b747b1d1ed09a643948f6856f27160da4117823500aa04fc90c8f6324ed486691188e72432236a96ec5b9252a053a90ccc510f99475e3098ac7075202bc46b82090c8248641b991d721a208dc6a08198a1a3434494ac56f06c543469118b1b1d0e43444738e2311b5486656383a9015e08248f684d323da15bc1b4822f00aa04fc29951ed8aee0d7435951d78c6a473622a869a9ec7059c0484e298b9a04647a99276958f0ea431a80af11ae082421f85710aea0de494384d3097e08bc5638e29255a0d84117811715da095494a9223022e3f7c99c8e7a9c53235c1d49287244602bc1bc822f0aea045c2b884bf041219041b08aed070e09544148ded1bbe0012664c71f0d5d2b1e46b83a9250e488c0578379045e18d41048613158e1a0c1b08571097e15d408b8379045e1abc80e8aed070e4cfc99b88f71cf6405c7b18104958f02bc1d48379045e08241b083a9015e15c425f8575022e0de411786af203a184c46b928724462bb43208387273620a675388e687530ea441e880d015e47b4687857702223a1c1d4883d158e18d44148cc91c52235c10486411f8616dc2da800504620a541b0838700aa13643c086fd239a1a3c932926d107e475a8e6c43f0c82429c8e692dca3db0ea441e8e2923524b4a1d4cac7015e3f4c1d451d983b609fa1d4c0af23da343c7438cc90412473c56383a9255a13640298e291052235c05791ed1a1e15dc08885a30c6a10fc32083af053a47ac8ff9238875320a471488d7015e47b46878e87158e18d466482090c821a6424f83a906c2350449092188753435421f91d926fe48cc1d451d99a1e15dc8ec91ff02220e1c02a85a31656107491ccbb123f947b65638829015e332471488d70412190496993970d1e08ac1b08393070e43548ec8ea723d948ce86a8ea6a3db27b453e8a89145e2c045354ac790522b1c41e880d22912b1e31a8e29105202bc66488d704122b1c6878e8723da204c057820911ae18d47148cc910522b1c687857702221a4c74391ed0726114402a51ed887e43548ff91ad24660dac8e7c361234f08c498e4ac78d2a19049cb822b06c20e4c1c390d5242a4cdc0ee91a70f9920a66648e29015e08249b08117263620a43478eab158e0014396823103b60a4c13f4829a63602bc6648e290c6a235c10486410d32127c8e78c2726c2044421f92390e5a08c41b091e9075e0a3c41451e98e5a218496451cf815e08249cb822b208647a2714c0af1c523f4c31a8613199238a434191e9015e235c1048641239e343c743892d0f7a16dc9af51cfa4464e5c115939b06c2071c1c38fc31d4e29f48e78a8aa3d302bc2dc8571272e3354115806f23d938a60578cc90c2618d446b8209263638a44098393272e16dc2da85bb26be1ef2714c61323d21a2471493971a1e3a1c9cc92198b6e48629ccd0ed03b61ef42e38e44a72f15c42ba84d302220152714d14924461904115939b06c243b41b583871c514e2650083bd145547a68a492230c821a6c22993891a1e15dc088805504560d841c38ea723d14e2634d8575022201541158361070e21e48d4531b815e332446b820926364d8408887b50c82134c93e8055107a08ac1b0836b07260e1c9118e29a68629f45418d5d1511332605788d7041219049308d0f16363a1c47388db00ce1e8462885b90f9a20f4406924298a300a401582f505fa0bcc47a4635815e) (ReplayFast.packedGroup 6 0x388c4f7529d8b1e179a94ac0af0c394a261c38d41273510862f184210bc9446e199911a9cf7000c73d528792e223ba93bc005000e000c899855511b9410e3918f1e9aa7480c6a941bda08606f2932c4bf0e421ab2921ce8306d148ee1e98672a4731f2c3e9879d13aa0c744dc523783763a72919cef50b1d0a1e44b88b9050d48a605792198b0614ba909c27305e5481e25d8006a3eb0d8c1b38275047547b60c2869ca3d7160402a51e586322e128f1c517081d476653a8c2314f9475e00381170af1473e396883aa39728bc1bd89eca3931f5485951b5a702286a8d6cdcd1ca924364868054a34f0dac944515d8bc210a289fd2fd1439438e2fb862ea1af1af45135041805a00a42a94dc5853643a412d477593a229cc50181d1237519ee54287a314d108268748364815f160c05740e78eea2a22057c0af01ce19ec1048dc48cf71f544064209841202bc21c823125e10a3e2db85bb000d082605784390aee0444743828f01ce08243d485b7000e19ec8209234a1a30e1419a90d28cf702bc21c823101ce1ea414785a3087e190422784470cf61eac34b467b8cf64342869c36104d61092820c44b1f573d8c6bdc22700a919ce14a8428851f039c438880d015e0a3c21c930e851f02bc2dd85b7000e039c21c8577022208243d493570ce619fc2da868d0d1619046bd85db10e210fc2258055051e089c3c086fd1ec6061c80390a723ca49927b1d0e906c135ee21c8577022216ec2db800710e219cc346800d08961ebc2f6805503e21de43af8d7a9bb720f42f34dd39f564c02073c0e7015e371621c857098a3376c544477591fe29aa34ec7750bc9039e05784390016039c34e85771d0e48da34ec69d18a2039c0578439001608242bb8e871b8a3eac2dc81311ec63f0a34ec5b90d3934a69608a128d3b02bc21c857701ce002c6e2813100a23a1c104844f1ba61a7443c8d291bab127c2f64d2990f216dc8a6469d801637140988fab1a52111c34e4d298c82168c2db80070522108c17a8331064a37546944dd3841202bc07384391d0e08c42bb800b1f563714098844f1ec619046e98677240e168c3dc92e69ba7374c2d1843f0c82372c8f54f6390ee16dc2148295000d375697292ea9b97434c40e48d78c6a2a2c5418849145d18d694e913e81cf039c05784390aee04440e0c8130896438a073c0af087215dc0888e87001a0824073883d18a216e47e19243052a070497684d90bb643a421441c18c6a00342dc924318a23f0c14a883d0412111c225869900aa43a40e0820f084918d62dc800d0c26113402a81c19f86490c874863481cf16e40578439046215dc74380e7089e10fc8d69209242247fc69c81c08eef089c1b0475d904215bc6178c948c6b089c9b140e7815e10e41188e870aee0824073863503821ddc3ae84390aee0d7474385b711ae001a0e0c111038136fe50283bd145d367e51388c313f92b1e0d18c328c6b04440e0835d089e18d42258fe48c6b190421f87770eba082431a844b21d118d697a92330c6a16dc00383a983c209fa0e0c20906c2112c02a82272475039e0578439046215dc0888e870b46082421f8641089e4824073867703820ea41c292070f722b1c5178a05077a484a563d2e515432a8447cc303060e270a468c55514450ea61b088d104d60ea2468c00d11a208ea0e0c0e70cee02bc21c85771d0e08c42278111041207042db80070e5223e402984d925920eba47cc0e7015e10e47438577022208c42278677041207042db80070e520d7402a825111af18dc13f41c1801a070446b805509b223e4394878112bb09ac1b048f9801a08ec1b048d791a20a3c1d4825a91a3001c414882f848e0d82073c0af087215dc7438231089e044410480e7105e111402a8fe506c2089c1238829000d20be8ff85a3041210fc32086990b6e001c14983a906c23f948f584d925c520a627b85050f01039e05784390aee3a1c118844f0222168c006843f0c8216dc2da800701ce111434780550382089c147825b21d248cc97a40e7a41202bc21c823123fe15dc088800d0016082421f86410d320a4c1d48361217e4bd48f580e70c6a48e426c90e881cf0a4c32081e104fe1d7c3e682f505e608546cf80e70bd918d697a9209268515be51588c314010ea6113827723ea0152118ce871eea4d5c00340af815e0ea431a883d101a08c45768571272e1ea42b791a924c2335475587ab045601bc8e5456f815e08bc26992b9041248d441483871a5d08c61d487a9015e0ea431a883d101a15bc6878e871636235c104843f0c8223443d588f9246a1cec2db800504620d84874845721aa484466d895d214e20bc6e5495d8522476247cc0af0752235c31a883d101a15bc6878b1b11a215dc0888e87041219fc34692b900a613640e291a706c20ebc2db8dd491a3190446f88ef11ca2104007867f0d1619cc2da88cd11ba234482088f88c6b0ea405786351b7e25742b8857524c24e5c66a835d0f56095403791c925a61a448da495d87524dac1d487a9015e0ea46df86351a1e15dc46b8ac70f560d742d1843f0c823d8c4ae90d1a3fe4c8c8f5495d8b461904309866d0d0e06640e3895d08ae43a24aed1ff237625749144f638c6a02bc46b83a91b7e2b1c687857702223a1c21f86410cfe1a2c3468673257247ac02984d9075e07146ea85c723ca)) (q (ReplayFast.packedGroup 6 0x4d4460d89f6a0f307ec98e920920f21a3c320855d0f9a277c18793a714420f448ecd0e9278941e63b6855d0b1e4f3483c805506be232c9af80aea2a728bc5028c1b864a0a74347855d10ee10ac212818302fa061402a93c90076095428b821503c2391247fc55d0d7f0a741988877223210922aec51d2785083e98e81fb0d1e19041078a6b1512454c53e855d13da1f7c53e86bf14ea1c342f78a411326254c48891d91836207c277826502a6225c47f8383182a22322aeca750e1a29049c88a1b1ad633042ae539194ea1c3454487df0b46207c1d89233253a163c98592c9272e15c429b811711ce2a9439e803b09624e4294ec053071a06d49a292811b7d454e1078a89263a168c90481fb274a27b48a98a1b253a163c98589710ae212e402a810b021e239c9ee86b717ed4a762d193e8a2a727b42d193cf0dae0a640579153253a4f8c502836b070e0a9c54e8ef3057d4e962d181fb0d1e4c749f3858f12e215c496993a4a7cf07ec2d193e727d31b5c92353e78eda4f3a9f2c6fd1951316638c887d04ca207a3b6c6d70ed92b7e2c18adf0a6e47dc0568d7318b14f8e1178c7725d2239a107c5a3263a48240fd868f0c82083c51c87cb0f9a15542ad8a49135e160c8f693990f762a52107c20f263a482498e8cdb27c34f0490c53df82f647da298c38d2651083e1078d730dae168c98e81fb0d1e163c985857102663aac29b420f841e02bc2d1858f261615c425c873d0a614f7693293db800a1c8c989530390ee2e42107c5a3041e491e0298583166a25c462c9246a5d306a4116825aa2230cf40c2842c9b8b13044924bff813a2ffa47bc87702fa2e42107c5a3041e1b5c9e748db89723fa2107d31d241207ec2d1929d0c82160c59a91af15da0de408b876d2222236c47b8583235e44443b688db053208bc0578adf0c8221dc1c38dc5041e10b4212818507a24d343e6529d8982499482191d6a0f341e402a5111a086001256fc51d26051db61c682990ed923de7b888f68edb08bc0da825a8943067440841fb8eda48a43758adf0da61da40fd8fd109411db6914876903f64c7434c8a890eda4f647b3c5a3263d1db60fd8f6715124c7490492290eaa1db43b486b714d61a646b986d52222286c8048a2f13a629d40c192a714360e6460c92e8a2232a242d18a1b253a49527b3c1fb15124c744e98a6b0d3219049ed911107ee3d9a9edc1fb24521adc4e9931d14d629d436b8d7327a64a9a9afcfe526bd3d9e9ec8f6714e9444632093d90b46476422d9110a7b329d453e870d20654a9e14589ec9ecf29f470d85ef069e29f453a899312a647648c2901b09de3d9a8a9d2a72466454c39087231cf6045c77a930aa2a737b48a988e6a54f0f941f18e7b097e1c8495386b0a7af3fa469793d5897243a2234c71708d218aa9e7c58f06f148c6116923083f707ec91486d70ed21dac6b9858f279d4f4e2c793d1815a14ca9e7c5ed0272243a9e6cfe52789100603a8077080139f60018e7c89d313a431551a3a78a444c8d153cb833a204a9e4cd7323d54f1e391829507a6412421453c586c60d84088937ea7871b54057930286fb1b341be88ba839f073c38c887ca77b133c303529d8a3e21dc94e86d70b014a7602a818325394dfe1178054a6071b5425c858509c9389e25c84e483f74c74713937f03f6299c4e7864126061f3417a831d13662a949de8c34a783190421f8c4f015d2676124899ca5cf08ac1f192e6a77f02c42a9537f9c4e4c748ee879f17be163487d91d5144e1da45c48ca9142507ee713931d03f62734532864108ee1f34514831d277e26c20fdc7e71c4e4c74320870d26fe07ec40e93c117be270c3e6831b133e163480353c1a3be1f3460d8c2320360b642a089bf0f76271a0fdc7cd06320c740fd8bdf2732269a0fdcff723be306c61181fb0a8230cc52987bb24e54dfe98e864127822f7c9bf53c1a63a272c713864114da23f418c831d144e26bc9dfd1d3154a4ef688c84e1015d4eee43b93b9830a45aa9dbc38b10294ec64358814a55b055c09881869c4f4c749178e2717be4ec2713d31d0c824824956931d0c82389c9dc531f8b063f2a713d3b7263e47fc38693bb0f76308c8ef881d0a82271c71389e0a777272c96589e4a773273c96589e8a76f27344f38e2714c9444659a851f0b063f2c34e876902ae04c40578187094a03a42984b1fa2222c7c94053b586320c6c4cf53b393be430451053b18c823a9a9d7c58d0a5d4bee37192faa75b16d42a94edf83723b7c30e40c3818600a29d5c0a705a94ea609b8578a74f277c17e89f6a74b12e44658054a5c70c141714ceb878a0c1c67548cb815a4b8a264c887119613229d1c55b0aaa26e452985b50b0647b29d0c37505520d42286c313063a2682264c493092a1324286539d9ad6294a9ccc583200d4e0630880aea6cb35ac5284bf186ea2fc2789c2831e254d8e874914ea6c327bc51890c115094d7e1b386a90aed2fee9ac909b0fbe29dc5038a310e062fea9acc821103a3254381938ca6870e1c99fc24d06c14c769148611243136fe6df8a8aa63704ec2f4530b8b1e15d2980ca4308ca294a97ec72b0f014bd6395883aa5db0e4c56f52eb87ca0f8c00252e786d209fc08b8004a5c7163c29b52c98aea15c408884b500a94b062bd87fca46704649198aeca573163c29752ad93aa) (ReplayFast.packedGroup 6 0xe1c95c51f185ea1b1448c899b17ee3b743ff87fd143e0dac1c18e7f07a2453c26383610846091c39e504983f64c743499209242a09fc320914923be45b434a9399137615648248a54a2db452432087cd10f24a1c9b64e97954a401c8b691d284ff07ec98e921504fe29a45328a6d0e061f7c7f5827f263a07ec3499209242a45248f886411d2e27948a981850b46160c24f4e9784fe4c740fd86950d26482490a914923e23a5c5248641273226bc2ac91de9d2f19048248e96a2a732b44d74e978f764aca13fd1f103f6452498e921524121a4c34a86411d2e29cc53b87df22a649c452592e113ce477c3e6855905ea0bf42c189b113fe061401b80f9018e3fac37e92bd235e09fc80b52e19d2e4c740fd86950d26482490a914923e249c4525864123be15642c19007136149c6320904913ce49c43e650498b6a4122961c5070e99454e32085a322a6292c8ef85590b064b844d851538c821f348a989e724e30bf43dd89fea2a7168c824d04924e13a5e8f881fb22924c7490a92090d261a543208e97150a1c0c96191df0f9a0bd48a9908d0ab2160c4dc9007030a00dc4f780f905fa281c0638037030a160c8038feb1046476c90283b1235e39ac14881e1042a108c85f81a921d24ae622892b8a2a716d4542870322a54b0e0fd8e9723e2452498e921524121a4c34a86410b46160c8ef87cd258627bc18a89b925c3061424fc5e5093e4862961d049273249c44dc85592119454e3dd8a0705fa454c4f7515783b6455a8a9c3310f76281c6608a1d22a6234a74bd1f103f6452498e921524121a4c34a864109061f7c74b91df0f9a207417a85830dfa4af496191af0b6a16ec8468559136a4e640c2803701f20124735827f87b20784148827f1272085274bc4830bde19042d191df0f9a4b0c8248e97211a150431552c385ea160c37e92bd235e25c459a857109723a5c8468559136a061401b80fb01f204cc39e815f1cd6022c814918f052e076c9734e97a4e227ac17e8e96a4e3160c9a2921922a649c2953c2fd180d491e11b8198a3e307ec43c9149263a48549048693250e47c43209247144e3dc44f252478c82491c9b0528da51a28c2943c5832732243c29780ad093e0572936d0c113c9491e2418a2d1ee227aa8f8ca7314ca29dc4f38a290fbe240a8f6c30f134145ce5428a3123e228728a9c1b50356163c9648aed209d44062c285190bc54236527848314a5391e669880c926b0c544dd455d90221da440941fba63a07ec1bcca6f14f217bc98c93e083f707ec1bc8a750aba24d45ef85a3107a28bc2c38e4714361fac1db804d24c6423249ac9350aba07ec41e85871fa241e63b5931b16cd3f462c3880c9c8f161c7e849358aba24d40fd4c9782d2391a49ac83d185123fe13a83628abb4c741bc8a6b03f620f43208fc3151223fc64b85b50aba1a6493685bb0b6e24d473d455d94ea1a3c4e9855d14fa1af495391192093114490c4ef78af620122aec68f13a6147c2dd85b71cf60a542ae8723223247f44f686b70515325e1bc81fb263a20f4320931f20f207ec7e18c9711fd372e1258ad891ff07ec7e1931d06f229ac53a883d0c823bdc2da85b70b76294473d82951b961a645209111007623fc8f38a7c91ff16ec2db8e7b052a44444db85b514a223fc7c389ed085a10a419283b1194a28126e5c5bb0b6e39ec14a8583151229d4320868f0a3e274c2f68f8714fa1af46e54f87852a1c8c8244ef783f60de47e1931d14ea20f4320931f0d323bdc53e870d1f0d41e66e8926c9f0f290453a8dd126c93bde98f829d222200ec2c191af12e223fc2ba92d31d49372e9be83d9084a0c7c9534adf84ae3f8247fc29d0aba23fc98188f716d6060c107805486f307ec41e83790b1a2fcc026880d16ce334c09a917286f307ec41f883d263a19049048fc314ee3bdc34c8a4306f216d45298adf14fe49446b54adf8b7616dc8118935853a1c8c82485830bda24d43b586ac86f30de40fd8fc3107e20f498e92091dee290c53b8641192e29fc9288ade992f157459a90e9223204d41d68d73248d0de60fd8fc3107e20f498e920914da3bdc52193a30d320a7453b85ef0c820de42da85b70b76408c7c3842d084a09f4970904924a10de60fd883f1f8620f498e92091dee1a641bc925114fe290c53b864115bf37449ce4379907e20f414e911113723bdc52193a314ee160c4b88b3525a60de456f8dca86f30a745768c9706f13bde2c186410d1e4c7c28f89d50b6a17b4529818525ed372e4b289ee992f013c6b992e9250d306e87483d30851083e19881b5042907ee10781fb1836168c64b87ef167e372a64bc58d1fa21da4057852e9837083c60d81fb0b0e4b0c2974c1b83f6161c4358fd0841f4c5c0fdc20f183607ec9ec8a8883f719040fd868f041e306c98e8ef72412325c8e891de992f47fc64b8bb92201325e64b8a3c9def07ec347931d1ba1306e0fd8c1b041e2a243ef8ef7143620744108e9319261bf41d8915298373bdc902820f20f24c740fd86410b06306c8ef4dd18b0624b47559218983720841d8881d0dfa1a3c2aa855b1ba2283c7498c931446306c54d4dd18f7616d46e891ed1a253bde98e81fb0d1e160c77b852ea6a301e4039897b08ca125277bc0af1d563bdc6b95079841e07ec3478a4320f21f7c3478a0d103a208464986fd0762))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b8254ec2b515392f4618f8bd0a5df1efc97751838b7e460a842c06f2109006e437801aa40b205c9025145907245127d7c4391f5d38b612c8e2ca0430cf4810544580ea01dc20154438db21862a20c705156d50fe38881d519e550f6371880ca877295453c8a81150e3c2c522543989f612aaa1bd4370caa19344e85437947e193c4e2543583724a02a19c1b31fc550c60e88984a847290ca118a06a85f06e419c8fe2a85b0cec3ee5097a46a425aa15c65523cd50a61a187dca84f505418089a0a84b2c24379824f0f09508e56a89b8a8430274167541f83363172a0ed3571f421acaa0dc1d10401384643a8e10a8331e143c186d70e89505e56a8a089dfb0ecc77e541585ee0bec4d34efd855e3bf296bc25500a9136e27184db0f094ad61cc8141059d496632a89ca9cb74ad450c476b93ca1ae44f445919cb616440ce407b8d7201ea24fd31d0ed6160c90c849f1d5602bc270925925ad311e4278c46a82740245145411994a267aa07c2f90622268aa06cbf713e1502e14589c6a813000c466540786162c4aa02ca850e062a32a01ca690e0629ba999c06d2665500627186faa7ff4d2c53753fda57a1bfc54053fb923a281a922c00524894fe627984d10a414fde127825105a54fd625c85850ae14fce4b48a1ea7e34024519528780064a1a4b4c96914312506055833b128144d61e29134a6f321c4345868d1b5e0d040c280f90bd601240b29378a6bf064c015476b8ed621c49af53ef88ca30323b5c5830bc614bc3b580aea7db210c65453eba0e227c29f4d1d514dd4f9e127825508514c5e1ef83e1262e001400180071096003a686c58d1a1916463768590a5674acc41d53e38a3a44621bcc73f06f14f86539884b14ed4f6617c89eca4ab218c92a53d38b0615c2971c0b925c54f260db825aa787286c92a8a88a32f465c4a853c187be0f8473d53bd837618729d6c4ff09894ad695a8a7284bb06e412e51e180da47829d4c31b1341133626693bca74b27942f789e6a74706d4940473f80da01ac39f535fa63a4d7a959c58325654e862c790830ae14e760c085e4a72319043e55331a6264cc40334edf86623b7a9becad904960eaa9b2c15b02ca03e29b0c33103560b528cbc4b9232d4d7e4658693093f2cd42c1934f02ae127a98bc3df07c2408a978c297084542868508a74a5c31cb41ef883aa4670fac9198064a5ab15d42f492c782ae04c4963529d8e3e1b4494e48cba63a232a961c7e527414ace2ba853702c247da94ed2030d5e3e8430e5265897e49949d48ac8a09312fc82452659ae64992943c005000e2332936c537127a0b440d7858e87df01b4037872b07de20ea465c1fb0b72232c2c1931f1d5a15c28a9c5b90b1238d60c185e898ef0cf42154c2987d237b40334ad38aea47dc29b48cb90be07ea118c4c10461126602788ca86f30f842e6883a818b0314014427f845e31dc56988e483f74c741bc8499107a09fc0fd8a95150621244838a2e952b20f431a89078b0e3fe471a449998524c7454a81fb0d2609fc2c68a6b245e401c4d78ddd14ca29a490c92c310de45dc5138499063629242ac89069bbb1634408880d0722067427084d7195b4c2429b4c29952a1e7c98e81fb0d2609fc2c687a713da29d434a890f243202b405784e1250e1bd453e92f1253a406a54ac27f263a07ec3498695152a29ac5328a690c82454c5338ddd135e30a465689e4985330a48f88a269bbb3774513926d1bba00dc2c386412566308c22d92e11fee406c2d183b125aa3fb457e8570a5c3161c05793cb0a3212928a9c641258627948a98a6914ca4b0c4f28ddd2182289a961d2871c4f013c9e94a959c4e2a54970827f0b0e4d7a95cd2c30bc946d6565859315ba2042713d2b914ea07ec541870325c22a5413f931d0d26389c565890f2432380474180a3088e28bc59a88e70b4632a44118a1b07624e2a713c27f0b0e4ae453a81fb15064c7434980af1c4e204c70090e523694ae654a92e10c824ae413f92e1152a161c98b935f921e48649a2ce8322ed4c5e0fd827f25c22a549a28641262e1f3486083151c02269a98bc641262d4d164d086411c0247c44ee5317995a26d295cc9e7195a26c2920c9db062a269263bc22f18ed2a5613f931d03f61a4c34a8ddd15294406139819703e9433e3f5881c9bbb0cf401b858710de06145ea85e71bba16dc2dd804922fa39aa54ac1fb152a4c5c53e8a2f14ea4af498e86930d2a00dc970827f0c82161c6548ff72036286c2d183b11b7e1eec19590cf06c2439428c9101101202bc27292b90949433e03889391c9e085254ad229263a07ec349827f0b0e190434a92e1262e00dc86792190f9a114422382f5152a1bd4920825704a64c6e0ee82148b231644406531984aa094410a531784fe48a456592f78152243a974cacb10254b9e514830f13cd30a61cd886f18514b8613f931d03f61a4c4879219015a4a1c66d93c0a57312c425a847ea50f161c56580af250e204a959c337014e06046c152878b0e423c0ce88091c4f146471352719026492c0538acaa3e30c6c3e64499a732486424c93ad0f763b128b6c1b500a9412649293ce84ff09fc54681fb150e4c745379149242a482434a86930c82157c3e682f522da41244f89275062a26ec0c2803701f603e4063858323e247fc6dc91af07a2450c148842321d2) (ReplayFast.packedGroup 6 0x131490383e9239d4d4e3da8a9726a61ec4a9e9541276628faaa0c7a90b721ed49a9951724461ec454b953d2a7f19443e6553da3a22d4a9a9c7a90b72545c91187b126a5360614b8d80aa7725944dc5539853206d410f553794420c3c4ef553583621862a99c6450ca228e2a93c64b2a4d54c65a080551026095430c4afd86ba2bf4409552f81560b52a96c30f176954ae14c821f04ae1dfaa94c3372171549e3318a3aaa4b0c3c3e755239a2223caa90ce791021547e88787ceaa3b198c51c551b8cb229aaa8cca850cae29b2a8bc8591a190a361c3828d084532ce0bc8cb2aa2b29f453586bd1511544e32e865f138954460f1863eaa1f3a741c6824906cd5436185899ea0930dec4004d5b8f4a356a7a7c0931e9d3db637f8f6c8b97172c39a9048aa1717bc60855098bde317aa4bd4a1203a525aa83c09f0a692e5671682571729541675586b4aa070ce429855019362292c50a8efd13fd3ee662f8a0c99cb33949d74ddd8b1a37744088ce51f7214daa7fcc5f08ca1e5468154fd8e661ad260dc5db183553ee51883bd140d53e65438a6f0cb22912a3ad47506d153de52489fd194a26baa7ac0ef007153ce70888750956353401c54f1845e1b5c35754ef8c7a1dfa6d0c0511b4153b625f8731160d53ae1158366a9d3279415389fca9cf43a421354e590e2516aa2ac8751a9a3844a2a54e3a98626e203dd235151a29b45428a3113aa01ec53f54c1a982404aa70ca79146628244f88ca113ad537e1b588baa95f52bc54654dd93ea212450152598a2e16dc3c1829b0822163c2f44bd997b2496451c54db9aaa1bca92cd25914c9536611a8b86a37f289c42191bea1af37949c483bd21ad4d2673e8007202e4d247e454d784ae070a964c58f2591025604a89f0a98b295450494c513e153564218ff6a9a7210c46154d1a01a0412a67ca13142a287c50c8483143953361468c1aa9970d040c28048a993060c0a254c7845e3a3c35951b590ce46d2a62cca513754e4e540939313e142368468a4aa98726c44da8483135d53069c68c95077a5302992d325145153062418a26a97f05341ff54bd8c36095c30b54bb94124c9c4ff542394a6508c53b54b989ba178aa5bca870d8a29ba826c9e713e227bc82689e49213014402786fa913324244a5898b113152d6480894313062262a59c4e30ded4d2670d88de87e30fc49a454b18526078410e53fba7f6287247fc8ff06cd52be53b89ef1462275465a8a06a95b1e143bd8271053d52ae38685f70caa2be2a54c6bd13d1529e149821c8adf15bc9c688208adf3fdc2b754a58de6185aa51c6870672519aa50ce450545527ea1b8a73139a199c51d549d85ee0bfc4de4c0785ee301aa4dc3f306c1485e90b938d242e3fdc9c454998fe62feaa4bc2710439525612c83aea5db09546a951b5a36a4bb2a49c3bd1b0d524625f8576a91f168c7fb5481a90229e2a46d1bf14dd485e95e88228b9b30a400292170b992bee37d940115f5522e3728d1aa913014402786f6a90f06cc9235485809e06ec58454839fca015408891f491cb2c6c4725481950e2a04504947fa336275aa3ec5f728b150be343942ea8f73f947f382cf0376029c02a54798d0a1f72a3bc61d015e1862a3acef504752e9617f81d10f2e2e92a04c67f113d189e15382f70c4e51c2976c80d25da203a919c3eb0b99475e8eb85cd250e30a661481191ea5173608b938b0b99475e1f4921707d6001ca0445cd80d6173491984c123ad30a639b82351852130435a5473904220741d886fd1bd951c63ef8c4ca8df288c6358a52a11b42345245327a64e281a2c8c8670b2151b63f287eb15194c969928a26a8d7074497154698d1242e2a33c1b92866519610f821b04da07d2a31c9c3233627d29fdca3127f62752a30c877052a1b44391877c9a9b0cfc6a6545f8d0a514aa2eca6f0db22a02313c6271749516e3469428868b1f743d78344a8b319345ce545794aa2104527545580724002a29c0950fb92efe438868b0a3e2efaa28c3411e91513e1d88b5a91bb000c003800511b951363689202a89700bc24953fd852e06dc810533982f6179a6c4c51f1b1149e68ee9338a1b31b6493c507980124362792cf2503853f6618c8fd89dc7219c77147698ed241e26adc84f1ab54be62c692f8a1570e64855437d90860df28cdc64f247925963d08964a2cb0cdc8b251178e8e4ff287dce2d222d3fd61c78ff497c745d45f14beb90d643ea48bc86f122e2fac59640bd85c202f405d919a9e0719647814ecf80f23b3a99cc00726711d7640b875c9ddb197c7764acd8c6a2b3286cd0d902413c9649c8f24a6f34de470850799c5a41e2143c077050d356e3f08d5aa1a70f4c869408f82be023a97cd2f9275d51264218b44a4cf488c9334f7b800e3dea894c141225140fe354903ea17b014c85e4ad7846e2b5a4bac64512e900f615a803c9f0f17747c352658b96499298bd317215143461e990d086fb1e8c1be41cf8c92073a69bc0531a6d4e1e2969386a30b17dc8c249658ab625928a8d15101e945fe32b917ea0bf21dc82f515390c6454a614c7371851083e14b820ea7fb18849fe4e299c522bb261ec6eb1879449e15491268c1b18344b851f38fca47ca88bc259222d45f6192917ca88f191459050c98f3e4322485c86f121546b61a791aca84f0fdca1352e190c2)) (q (ReplayFast.packedGroup 6 0x28245798a32a2eb2c6c2d1811522ea4be690b8a8aa2eb2c6c8ba52ab8f3e1f328bac5a3242e4aaa58dc5a3022a2c6c54691ff0eb92c6e58d91750b1a456c97c845722ee4e040889530a55704545664b1b96364be49554b1b8b46045458d8a8714f628b450187e711852c6e58d92ab9512281c51892092a322bca58dc583163654849d74b1b8b7616dc2c185a3022a456c21f8d0f22ee243c58d951b25564b1ca8e87870eb94aae223845121ca1cf4409824d04ae0d849cf92aaaa3b546c6048c2f14fa2bcc515551b959a2a2aa8bc301136d256636b89590ef954461298259085154060dd86189a77144c69d5245800e4912a7bc66321614fd63388eee8c4b02e417186250a954f0e3298af891bf001c001800511bd4ece4e1831d134d4e860d98618a6bb195c8584c7782f231da9adc6e70efd3c6678c8a06a63f1c1c98f534f90c24d6a0cbc19703d94cee810819303e94cc64fc82fd13c14c8650182fd13d50926124823aa63f075443e52ff8cc619944e250bb915e2a0c85d8a68915f36c445789d2a5ab4b1c5418a690cba28fa963d2c72a362902969c64515e54b1e32b951ca5672c240db8054953f0c0c54f52958db24a54a21527d884a10ac874911904b204ec1d6527baa6628ec93cc65d14c9499657289b6a4bf19f4a8852599022548c40645b9a6a6046e51d866314e5045608a811b0b72217c98f525585361df2919c77104d61aba8ebc42901d610928a9cc1f13c941be0f1803704313bc686687cc9ba30cac01b94b09593259c5ed8962893f433475343a985260ea208dc7a91ba2160c2dc8b352a2e15c425c811b107a4a442f3817d24be0f5c8ec411b8b722cd408d808d121d046e6e885b90b0615c425c87a9022a3af4a8b9209166a25c4564849f2732486421f811b2466055c3da87b10bce209c549886325fe1adc90793c28237046c778449f9ba216e459a81151d7a545c2c18ac902361ea490c843f1de21ec42dc95170b06045459a81570bce218c3d48ebd20de2a4c90487b5093d3bc673d87b124f1046e03587371de2046a881c037200142ee32f89d0a0df2a0c5358a890d8a48245418a6b204e29d279dd501145130a671690ba953b29b45b88a76823701ac614811a952f2a7454b89ec9de3014402789510df6130499d4e298d12440a6e9d34d20de26826e8c1150b0616e459a8ebd2a2e15c4378921919aa02bc036851309f6178c2f284ab10c604c40c380e9121d34f60db82169a530cf469e4d23836618723bbc3e90eed343654289eb06ea2862641c2590de92b4e17a87cc919729fc2f88a6c8c1b11c421e45cd93fa34a4a7b45cb93d6195c4f2449f952e1f321a9c67d042d04561a985cb0e3e127c08a85b90f52160c59a93f510be2b244b892c5256639ec96986d12661172e24f85b906a61ea49fa85832a2e2b2429085cb107a4a4496a83df0e6e20ea2e5c5b906a64fd42c18ac90a422cd477883530b72127c9fa8583159214843d481152a2e2a2459a8971143639ec39b85cb15a64cc469186b71d1e488c8049153145d172e3d4811506a6160c2dc9517151225c4541849f143629ac90492d30d8a4954959449f822a0d4c3d48c290b9648cc73d41158b720d4c3d88115107a232c38f883b24ca173424f93f5256618342c18b3525a6488464148cb8b72045441e8d0d06a61ea49488583166a2b242b89317097220ec29087370bd2476496341158b720d4c3d887a90b062cd456489710ae212e408a871f11964b142e6927d19071b4499892588b9b53c49e7411586a616e42c18971166a1ec46e885cd1906127c08a858319060d4c3da85b90ae212e44b88ac9166a2b4c6e987371a45374e1a98583159216e42b884b90a4225c4a8b87b10f52000c002901725aa4d4c4318f3a9a474cc47478615021e374a641c3530b7215c425c93cf279a1b7493d45cd9ba20d4c2dc858312e22cd43d885cd093e320c08ad3a1022a1b74a9a8064990716e49a785cd8f5216e4a8b922306a6160c4b88ac9166a1ec46148e29022e17346919017020a320c0074dd186a6160c56485b90ae212e42908b351de216e459a925f0f6237441a98583159230a48eb901724ee307a962c9710ae215d425c810b1ae64bfa93ec97125a62b4a92cc6191f421aba720c1bb1c81481e5608a84a39f216c00c4d238f6a3f223f0c13f2a610de63258f4286a71ecc2dc8353107a1ec43d491cf0fc20de48f747e18b0615c43f0849f1a451f869708583183a15c459a83d7022e20ec9ae92070e564eb4002853700a608ec7958e8286f316e42c18353107a473c60e8b350ae234343d883790fc247dc93e93e1237a212c51f89b512ca27aa8e7c5b90b0615c459a8353107a34343d49291258a473c9d95131a26228a21a9c7b306a5348e69193210a5d348e43185830ae24acc41d925919a90d4e2dc83530fc2348a93ecad309a649f466a911909e60b3c20685e8a6a7192c3288a3e8fc3218c2c1857107ae49f429743538b722cd407e95170f621ea49a98a4114fa29d45448a51145e1f847858a83239e1ed450d8a0506de0abc1d98352a767145c66a92b30e5a4b1c2f35353a6a6348e2c1890f270e14ba3ccc4650172340c22e8d230f2a1e6429387050c5e2ba41dd8af4a6a71ec42dc9517239e4d4c9cc91bd0f6a1e74977951ea39f2cd408b85830ae2217c962851d0a2e) (ReplayFast.packedGroup 6 0x2f4c9c087ab0fba1ea44338f7aa557001c0028003002e1a44a50502da05a450a784c5a71e1149de3458ee8a343386c46f5179815206040794fa39962165c12c8f929b6f0bd45564c2b8a3236da5e9c0050006001c615800f1cf62f4c41e8845109621448a188ef1ffa1ecc89985591f7e32c42cb818518ab2cb48c0852e97a739ec5e980050006001c615800f11ce315482087b70b46405c3d991430e061f343c38fea98ab39ec5e980050006001c615800f226649dc2ac8fbf1f4631540824fa3800e001400190070156165c29a902308aa35944664c559cf62f4c4738bb497a700140038003002e39ac17a8bd31ffa0c3c18d81051f7e02ac07b4bd3800a001c00180171cd62f4c4628fa30f763f241848c549f47001c0028003002e39ac899855918ab2f547df4bd385ea00140038003002e39ac18e8bd31f7d30ae73d8c2b0f6e567a615cc2b1cf6239c0028007000600b400b8c551f2e237493b855b20821eec7df91831f922a94aca91789f2f147c2524c5591ce0014003800318aa3efc2ac855b2266237482087bb0d021a3c8c188cd1bce56549554c55a02e31544738005000e000c00b8e6b0b2e14b481180f301ee1e740c282f5156a3ff262ac43f000e00140019007020a1e8462a92770d021a3c4668cbb1cf9315680381050f42239c0028007000641043dd91831f9256547cb4c2b9cf6239c00280070006005c7358fa311ba49dc2ad90410f6e3efc8c185bf0f7656547e48c551856401c8bccf43020930ae2eb8c2a98ab14bc29a915b0bae42942e980f928320a6414d8c549f4700140038003005a4d52473c005000e000c01680170c82239c80b91791cf619443258fa2a2f3239c80b8641000a001c001802d002e45e400786430c9a4a1c8d088dca2f345e446e8005000e000c016864126ab005c774517991ce405c00380050006195446287ad2266155ca728fbe91cf0014003800322f21eac473517980060014003802d0c821edc00b92772b3e12a4007865708aa4a1a7d1d2451dd22372598c79d000e001400180171c8a2d4c3e582f50c822cc47fe959d06320c3c80b88c5020a191410d81b9250d2cc63e5864105ea001c0028003002e39147d190171582194c9228b3111893e8e32082f5000e001400180171c8a568446291790436003c7d1810505fa4d52ad0c007000a000c1839354ab3f00140038003005a005c93b851f0cea12aaacec007000a000c5ac9354ab3739147fb881d202e1bf431f55999c2221d474183350fb9565e032806900ce211c426914311de309e3718c269b2f21b46cb50778dba41daacac8471ffa001c0028003108a20fc9228b3f11dd564e4f7884b13d5564626c84df0bd101c649c8071042934c62ca8d30ab1f2d9c0568ec0a6f302b47e651c98f5a1ebc708818526f2532c03691c8ab1b40040368df12b17178c2f5813d030d562628184aaab0f0c7488d89baab0b21d46a655838cbe1f42ac0c3310a61239611888e4aaff25fc08a899aaafb1f8cabdca09022a27eaabcc52f101a20442708b2caaef169c5be557582ce03e2ab9d569103d55c6ab49012aadb3954ab651ad86ce0d840b08f54a2e30ec41b08e559caa46b48b8556f9416210c50e4de59bca281aab6cb5b252e0b926e4cdc9151955ae52b8a610d7a296a607cc0f148d55a64fd83bd1449559e5298843144555962df85e288c7074423187050c61409677a902506c5558e2db85130bc555862cb9520aabf28cc4f88a0900fe2a32aaed0e506c5345668a9171103d556e3f387e914b555661b682f7057d555e9948054aaab2144556555390221b8467e47998aae1e62a9eca09286229e2a77c1bb00a919e633c868514f23bac537446b88be118c55c4431886211aa88fc5bd223d438640790e11019441e61a90071c5a441a9f8c4510a714d7e9f88a1e8edf087410d82970385030601b833d2a960a748bc90211c8a05e406082550a3721dc21640c1806e553414e833d22f240840ef851b02f201540e180c126be11c422484a70ede31dc2168165027e03c23b7c76f2a79030619e809b0181146e02880530a36070c22986f329de129a99dc33d006e4cec10e555182fe360a737ca8314ea39bc53e420f841e0152aa7c46d094907ee08a81faaa9b0cf405581851b05552e0f18291043955265368a851512195c8ef554780de01ac148821d16d6108a8b1d11922c60152aa2d08d14a9550e0d581dd0435350e00580d6818303040bc8d42aa832aec519553d8cde185aa91c80d09ba17b2a8ec4f90a0a17aaa8dc0ad2937013c89153818d0a422a863c0ad0676431c07d52f98f2a317a95cc867220d1e663268798a42f0b3c7f380ad04ae01528bac37b188d31ce4f98bf713b12c6e6588f93152b04fc5a0478b90d63f2a0a5c14b022a1e2c5468a7f140e2a14904921114da54643808af314622a544dc8afd86122ab254ac583030a4ae23c5c14b0b1a15d42b889070b1a045490c8e3319aa134c9c3813300da01bc8728afd2935052e08a878b2292052c5458a831092241c517414b822a1e2c54a91488293052c0a482e08f17168c08a878b151a29fc6178a848f171e2c483c86f120d1e2e2d1811516364be458d85a3022a1e2c90b8a868f1745d458d85a3022a1e2c325921714f11e2e2d185b527021e2c90b811514f229546398ebd14894e062d19217022a))) (q (q (ReplayFast.packedGroup 6 0xc59888ef002e0c0c3e787d3005a1e7c3d08641250e04140dc94430e8a3a343a04017800a001c001816f1cf603c47fe884711ce2cc44778817002e23d456e83f10f721eec80b8fd32266003ca5081fb1dc500b60028007000605bc73d88e7166223bc0168e450f9e1f4c3cf8641250e18fc59390170ca22372599c24704312b760b78e7b11ce0bd41908c630f9d1d2e47387ce81e3001c002800301e244cc56e80f122661d2c46e816f1cf62ccc80b8651120e239caca87ca966703c43db913295bb460c820490782de39ec003800500061e743d088ef1f3e04123a5c16f1cf6239c0028007000600b400b8e6b0aa6460c3db9017094e003c483879d0f3e23bc5939286894f147c34784aa81e305bc73d88e7000e00140018e6b1c8a1d2c8a18f8d1f9203c400784a7020a0bf458a88c582de39ec32588b78f62405a253c0050006001c007816f1cf6239c7cf902310962cc2078c74b228604544c085231cd639147c68fc910c6001c0028003002e0a74253868f0cee237480b8465116e0414198821516de0cc40c29111059603c245bc4a702de39ec320874b228639ac7228f8d1f92239c79e44a7853a1d2c8a181151302148c7358e451f1a3f24431816f1cf600140038003005a005c10e821906620cf47df80b9094e237486190170e4a18fa253c51f094e1e1430a94d68e97205c0b78e7b11ce001c0028003116e23144778f9f1c0204143d0874b202e1d14466800f120f211456048cd853a1a3c690474b800a001c001874a918b05bc73d88e7107e2cc245bc005000e000c462874b919a1d2c45b48df8cee3e42466c16f1cf656542d387e9000e001400188cd11de380446f8005000e000c0168c2f2b3619dc92248cd82de39ec4738b30918b23744739017205a1d2e0b78e7b11ce1d2c48388c19662408a3a5c16f1cf6001c0028003108a20fc9228bdf11dd05be003800500062ccc00787ad226605bc3d590170f52450c42488410e063ff44778e0111be17dc3a5958528b223723a5c005000e000c73e8f0d000a000c0038b33001e1eac80b864f02de1ea48a1884111de21247fe8e01234116460fe874b10f90ed656e955282df1eac00380050006164446683b511de219c0b781050f5e3f243d49143209e2ccc0078017202e1c0c04088c5067252848838ddc8b2300140038003076a23bc3d49143209e3ff40b781050f5e3f241de87ad2266164446043b58f52450c8278ffd0f5e3f241de80050006001c599800f0fbe1eac5b1901682df1eb489987a92286413c7fe8007000a000c00b8e6b076a219c811816f0f5e3f24153807f18fa024c7df834301ed05be0028003000e05bc78643b5800a000c00383b51e1923065a58980876b0ed40b7c7a92286413c7fe83bd05ae39f43d69133000a000c0038b33001e1eac80b87030c9e4d2440f8f090fbe1fac45b816f11dd0ed63d491430f5a44cc0028003000e2ccc00787af1f921eac80b83b51f7e50a43438bd31ef6339445b43b58f52450c8278ffd077a1eb4652913282df46d44604155820205bc1da85a9016e0552827c7a910ea1eb4899904f1c221f747df82f5067e0ca419a8e7d1f92041405c87ab2862405a827c7ad10ea00140018007002e1ebc3d594cb1bbb405c8a187ad2266001400180071666003c5e988b71bba4c748274ee393022f4e3f49576974b0f741794b3396663b8c46e4b33800e00140018bd31f7e2ccca7288c496671eb489987ab202e11943d78fc916663ff43d49143174a30425e9c7ab202e1eb489987af1f922f4ca7f8e7c97a71a343d4914316663ff43d78fc910e21f7419c94d096df340c7df4b339c8a001c0028003002e2ccc73e87af1f921eac5e9868b0cfe23744668b6f0f5a44ca5b7d0170c8207445b74bd39c8a001c0028003002e2ccc5e98105066a21cc3ee502d9b322602599c68d16653b8e0028007000600b400b927697a739f40028007000600b400b87ab0f5a2cfc80b913320461e945e988dd0d1612a49c0843f197623325e9c7af1f9221cc23294ff1f7e0d043ee950b0cfe4a1a473cbd30f5e2f4c77188e70f52450a771cee31f7e000c002800717a61eb400b94ca91cf3f245e988e71dc63efc19d8105054e0d0c73e82f51ffa0ef43d58ae7202d30162cb804c91cf3ff47e48ee31f7e30149228bd311ce001c00280030f564aac477886b0b2e539402693489dc730149228003000a001c5e987ad226600b400b855724ee2372602cbd30f5a44cc77188dd205a30142ab8fbf10ce21d48118ffd0f5e3f24955c007000a000c00b8e6b01ee02ac049810500ff1e9417b807e980b40b477188dd0e8e2f4c4738007000a000c00b8e6b1c8a1f743d787ab0f521eb47e4901722861d0c89984650e06155c7df80f901ee532c055816d1ffa0fcc08288490c62308c0e888df180a2314460868700e22e1a816cee311ba1d1c5e98007000a000c00b902d0f5e1eac3d487ad1f92405c8a191330e06155c7df94cb25563ff4811923529254aae2cb8ec10a5e03ac8a6d181229940b63eb8bd29dc71d1c8168bd327021eac3d487ad0fae3dec67285971d823b8c2e880eb0bcd40b63a38bd3000e001400187ab270223349aa902d0d223ff473e87a91ef621a47cf8019020a388446f502d800e00140018bd3270223343d590170e8e0fdc9558e7d0f5e1ea48168fc8a6ab) (ReplayFast.packedGroup 6 0x152a68d12b0a663994a50c0a300c9525e297853308a23a0c576d0e906c525c64b88aed00c9524e2aa91dea373120c8dc860e9e8f20f47a39234a8b308dc1b343c78e320f1c40f4e3590ee38d2001c3e107be000a151c2a300d6525a714c4551c512cce0d48b33266d513e2389429888e128a9aac9b50ab2293a7b2c5c11ec92aa622c8aa900c94bbe9778a51136e155c5205349993a19aca429368a5334a644db915f14821edc709512ba14a44aa955c1590bc94a668af87b725dd46c630c8617037646c2943d1490f99491667e85e3211e20348dac4dd0de9468633890b8a05740ac52b518396461ffa899c1670091441e0ef8198a20b0f541b050ef8e6243ae3998016a17b0f5400b5087841a10b2830c055052e4442827c9bb06122822820ca03061226d2816cdf3103940ae32b8a5c9ffb21bc0be9061084d3fb63808a829f93295c52d8f9992f22972033c677053a085a032c06500cd3e460348f8b89c2138c2974f7b81723de2582c8ab02e101a61988deb2232555a033c06900ce005a47bc5a71925237e97787ca8ee300ec10d427589c214da102c161084505de085857680571ee45048a8b02ee21dc519830310d63e2c13a87b714aa00ac28f820480571edc52a8a8b04ea05dc4358f8b00561ee4504887714660c0c33b871d0efe35cc36b87cf0ab24dc44dd4207991e26ea015c87710d61dc414c871d0056015435684d509a614ba102cbc5148900ae14c87b9141228cc1818a8d0e3a0144015806d11ee042435688df038e081c1028fe7210627c47d782a706f63eec1d88fdd1aa1237e7c888de91ef0a0451987b9160a2822015c2810f7228245198303151a2c1414980171b161ee41f980510e3a37b43569087097a237c0158207040a04347f38fdd204a14ca0bbc7b9141219dc38e8275151623dc14e8299052628cc1818fbf00aa05dc00b87b70a2e29543bd86d3151a323c7bd8181137505de47b82990e3a19dc7df80551f32237c7c881770d5a1dcc7bd4fbf8daa14743bd4f998f7223dc14e82990cee1c747cc86d319fa1abc356877b102a395c26890e49f332a2c5048a331f322d645464f998e3a3e643bd851f148a15547cfc7b714a93e666b9877302ee3dee85285ec960b37bc50f48f78cee1c7413a8a8b0efa1e0c36886d30a3e48243688a6f148a19743db8bc714a909d641e8f7b22923f0c38e8677053a23347f88d590f061b446b986d70a2e060c47b88df0f6e11ec006843b160a3e6400b8275169a2e4c01d893904313e660358f95047123de7bd91491f861c744668a8b107a19dc7f886d11ae6060c14e87830a2e1b5c6ac87b9038e078c00b8f95143e395c47b8e2d027e541429b48f794120a7447b842924d2513a7cad0e907aa10a27c8d083210d3dee41e8f7b0e3a19dc4ac8cfd00993e360c28d289ef72a2c70086348e531ca439380169e7b169c5304f0d90de2cb42134f09951240cc5454ee3848e0a8273ec65d0f9939ee42f85bf1075129e01b84a69cd71b8c5d141ed832607b2722c6690fa137760558d6d980606d48914cad81563b02631c58f200d310632e87d097bf33f45c44bcf8d1254a25d2c58f19592dbe0108023130a24aa134c81d04d220825a6c33d16992d863448b76872b43845a0859d072a20422a3c5a70a8d2cc65048d7f13f12ca619a9088963350b480380ab2056429256ec81710ba514a48dc6d9120f203430b84df123523d651f89b518a62742479c8110b3a38da477c0a911e5239e270852e89df219c27748c580de0fca411c823118a208246ec3b1169523163f4870314b922de297853309c21cf2277c391102213bc2c688b689df0e44407881109c613bc00488c11c6e01546b6808d2179230602781411f2922de1c8880f10223e641268cfc8e970e448758fec89df0e44407881116322d043778137253206cc8fa4017802e450c27788b6802f05bc73d9595002d041632f8ac6802f05bc73d88e71182005c73e816f1cf6239c3a58ffd1f3e3104082474b802e39f40b78e7b0632005c73e816f1cf6239c03e8baf250e2c9c46e44ef82de39ec00b8e7d00063ff418c865311ce003c59491428007005c73e816f1cf6194c4738007000a000c48384ef11de3e7c08283130fa113be483800f2286005c73e816f1cf6194c473883f0f950fc65c0871709de18c2016c8591f264414407400f805a05bc73d88e7118200b400b8e7d02de39ec32988e7001e2f3c7fe400f800e000c00280171cfa05bc73d8907167e003c7988adc805b005c73e816f1cf6194c4738e6b000e00147228003005a3ff448387d105ea0c1c5d288f4805b005c73e816f1cf6239c1fb831907e22c54082401782de39ec0028007000603c47fe802d250e005c426885111de165cacb9244802f005c462816f1cf61e843a54017805a4a1c00b9143022a26040b78e7b020a06e45988fc90f621ecc601901722663efc29180b921862d8446e4b31802e1ed48a148c5802e450c0788ffd02de39ec003800500060c0c56e402d81e23ff40b78e7b11ce23140164add8f6a23d2462c16f1cf61e7c00280070006005c8a180f11ffa239c56e800f10a223143e54add8b2e005c8a1885721de2fca1f8cffd02de39ec00380050006213442888ef17d64912016c02d20450ed61da90e0805b2134598401782de39ec0788ffd108e205c4738007000a)) (q (ReplayFast.packedGroup 6 0x1fa4a1088f528f21f7417c8a690c821e9c2f781a319b20a1c12282bca84321d462942878c9207440fe8151039e0fc41434c8983a20be43248c88a68f1eac5398c53068220f4a3c8a691bf61f7432087af1406036424088f505f2074415387a9150e3c3e16f8e1f903621f26fdcdfb107a2c644f54dfb98a637ec3428e109bf7314c1a087a9150e1eb452785a70f5e280c3d58a7313d655344e881d114d219248dd8dfb150a324c9f983852156157c70f899d28420e141b391050239387e763934698a70dc470f8a5d05ae3c3c629883d0f5a293c3d495f5950e32545a54e1f9c3e28b49cc890f13d6024c03f4f0f8f524e045168e1f13a21ebc5018a87192a29a43f9867b1cb627ac8d287ad149e2d2c9cc8a5c9cb70bfc1538f0e9c3f387c54287af270229a424087ab14e6036450195f518a623d472d8649076a29ec70d95f78f522a1aafac83d10aa2a1c64a8b4b2bd22972a41c0a90a7150e60d187a718b94e5e1cc84228cf31a44543904d0cf2275a2eec5dd0d2d4e562c7852f0a6645dc228873c99871774346887119861f722eed5e90de248a42ee534594de1e8c54645dd8bba330e1a1833917cf243c90c858326892eee0d4821e8bbb2eec48792190b061f743d7938722ee02342ee9329238e520c22580648bbb1eb490c858322ee463caf487ab022a52ec43a9545087e243c378939521aa3a0c66193970ae2168c2ee8be729822a045438a7914de291437f8f04a72f3aac66a84f3006e50e2661d21119b629b45428cc314ed4e5608a883d246a486419f80af0fb92eeeaf486f1022a48640578bbb107a48d419f87dc977757a43d59219087e484466d8bbb14da2a1453b8643272a43543035395abd248643d6890f0f564e1c7f2845123792eeeaf486f1243202bc4878583270e45dc08b808d272a4e6419c82cb0a623f949cb8451089616dc01d80651776005a9cad5e92bc648449ca55f38e5218faa0ad4151346276418689f4abe327741de89f0abdf014468893ca954f0ce455355ed90ce333aaf5c13f04aa0b2c1d255e3abc604548ff95e990ce3392af3ca2b0fce28caaf2c9e90fce27c2aeccdc12bb229faaf1c7a92ab62a043f68a62abc333d44f455df84f207ca92dc84924b557763108ba993ba27c472f8ba8a16701b40be85c121654e3e9c78a76a64b4c9451855db83463b9aa71d4e313755436aed89a72a1a2682aedd5db06220c344e155db93ba0c5c4de50b5934226ec85a89a4abb31fb453055d78e6a1cdc00b5427aab62072a0ad427282a2772aeac1650aa5574e4e485a713ad574656a899eab9f317c4f055cd8b362cb23cac7950a4628dc4e489fb18be2962ae5c9f90a4627ea723ca550a46298a5f9cbf30b2e391c76055c980da01ac3a255c793e2334e5378a1f146624c44eb4907944a0edc5084865ab8e2194483881119a614ca048c09100c9241eae386eb0da6241c5f04e619cc22792884c3e10851033650f82a913e100a60668028942f442450b87f114b5498e1e29262ab8f219479c4f5f9496169c52c4caf995e295a483c6e30cfe2194483426d84f609b43be474b87223d7c1b3808d02661d2a28dc1850a35522e340948aaaa7138c12b8d730de61be287cc25319f940ce14a83df0855273e4e786bd13953ca62718e2d2aa525764de8315133e1e846fc8df705ea0614ae38f2910de21dc43189d513a257244eb801d13821eec4e3882f06d60e2487483870f722734381895d1392169c819495d93ae27444e684831396163c6ae89cf09723a3c63c482f884620bc4ae82a09e53267c0c289bd0f4243e4ae4842b084e0a0412882a11e52572c3da89d6ab971e84ae489d1003a27041c587b913aa2734a6c864b0e06385c4e755c987ba0f444eb801d138143e64cf818522f643e4852829b085a10ac71683db002e145c41485eaa0cb419467e51218dfa361a87cc18522f643e400b80c7030a1b3c89055c79bf237dc3da89d7107e21144ea8b3f13a141961ce9064ab8b20542038828a2f70a548bd55c3830a21b4199839b085a42ac14d8b6719fa57029d8c59727614eae19b93aaab830e6c4378814aaef219c84752b5874655da6fdc869073637ec95a8e36a11f423c4798e2d257156fe4248ca8ab7b56f41d083a3168256eaadec8592b6d56ee67e8f92ab6f203c40886ef19f902860508064ab6b1bbca80545d8b865172642c305190938563688e14a56b0cd495a545d8b8a005aa03c50102ce005a8aac32b22a9380e43894528fc3287c300869f28a620f4a2e95b7056a185c22b8e03151a56d42c68e330fc20dca701c619033656dc4eb8a1f1c0626ec70894071465380e50f83750f4a18640cd95b71c06275aadbd5b72b73185c30c8457089e06dc0d6805500ca028ca4d55b7a8a620f450f86010d3e517635b945d17ee2a32adac6170c32507449095b39f5e13fc35755b18e421c8c00b4705a1063a1a274c6430e0a13a43a645f58bde17d40ec55af9696293a462c06d118956b657f8a24ab57429471a55a99c5a1d5aad3c6af09fe1acaad2c6af0d6a135c26155a382d2005aad0c4df0a693d6e1f18f5aab3f02a40a18532ab3b1a44acf959d13e1567e348833910ce1f72acec86728a53c0e7818a56ab3728fc5218a39090628eaacbc36706c205841f95595877a2d2aabbcd11101d555e1f583e9002d554e1b19343026e) (ReplayFast.packedGroup 6 0x3f0a3f2c7e5100537fe138923296371c746eb478b8b2e1e2a090c59716350476321931e814b04546ff4065814a0192086c10d00c9041e08380648227044c03240d181a2019204dc09b00c9027e04f8064813b0274032411982320192046c08d00c9020e04180648017002c08e400980120482933c0090239034e00480d281ab002406a40d78012035a903d0a90f993b2655787cd0ca627426edcddb0db229dc3f08a891d1e1b4476485990a66399ca8d80a91486488c4dc855b240d3b263d991489bb71b6436887e11512294c93389b91d924b5c50380b90da21b642ac80a314c2148c7478ddb0b4615226edc5992152060c6ed4ec98db21f8493386d1150a29dc74786db14a62a244dc85590c96431456092391462488c0568ec8a4cf1b640518a610fc22a2436892671d1d4b5e3da9148a51702a42cc84550a71499e5298523150a29dc32580a90b3214e422a8a430aaa119493380b12185499e05485990a7210fca259178956300dc5584e0594ba29844208a628fc31eb45d491c90d0e3bcc05186dd1d1e1b6c36c86d10d6e38142cc90c70a6622dc3d787a9027e516484f92351f7a499c3f0526f93d627c44f38bd313c1499e93389e115fe288a933d3590b4e56b44f151c98d0e422a8dcc81d270649ba87dc13b02625162789c01913692ea63d7938117523a3c36d86d11c0b21d42cc8ca1830638125d4c6d90f521adc36880a31de64e04a4f8ba91caa0ec474785990dba43ec69794d0975348d484f94af29c246e45d48a7313d627446508a02975353845d489bf1e2627fa5d4caff175146e6728881ea34b53ec5465183abe227628a6c00d08fd44b627e8faea24b294c4dc94ff1485431e2cc94d09b5b36b44d389c3060a27d285ac1b30331426e39b945ca10728a451189a713ea2b5451050498b4e27e41de8a229f7b2a145468a5314ee2f4c5304f0f86d6460a553c42d154e109a779d51b1d1d08cead78a5c83cf1c0c68a40a38dba3a3c6a78ef301463a3c36e858f235e08cc38280171e1e079a382c58f0e0908ce354817721ed043e087806483d351b46dc8a1c83cf08cc7de80091c4e04540f486d90da245246a78e8f0f7a079c0cc81b32446499c900811524564bdc03580d5216a156482483d92a1a2d4a824c2f305ea323a7dec6dd0b1e1b6c2da85750e7a14ca787c1ad267907a67de86dd0b1e3a3c8d781e902ee0016787800483d31b742c791af1f7a420c354800503d214bc30a81989f7b1b746a78e8f1de6028e03280a3121d3bce260844f1749389e7478fbd1c4e3bca7dec6dd0db61cf44874f0fa1ee53f2779c6dd0b1e15d42d187af121e3a3c09c86dd0b1e46bc6a781150db61b643688e67263a14842f687ab107a1f84765d205074d1f863f089f09a9f353c2dd85b71d1e005c11a919d121d37ee9c59141160d353e74781110dba4c2a631c1850bc9314e1c58ff9101e2ffe2718427084a04f412980549643197c5904b0f931a138c4074add814e2f42553c26f224923be7c893f4839f169c2a740198f5e280c55389eb003228b40e78a5d05bb243c049807f2bd22a120e7caa713d61ebc00c82dd0f56073c56e8a870fd21eb452785a726b220f491a85972ac214cc76a88ef1019073e0e795f690ab179c2f685c30a41073e00c82dd154e1ebc50181cf0f56205c42a883d246a165cab08b0f0d0e3b04054880d15964962587c64114e6274434b8e1b17c629ea42aca2d14060ef43d695ae8033384400c87a9150e0b743d78a030f5629cc0e788550bde29a434388699b5e1dd63d683410ee921563208a3f14e61eb45278465173a1bf495e824518221a1c4e840198f522a1c1a081cf147e1eac53988690f5a00643ee8a4f14f64af43208d6a85bb0b745928a8485bb3bcc29a80a90f520b723bac185299655d48e442dd8f5e1eac5398aa713d60b7442a87a5039e50dc50189d113d61dd4747861d03362c3a42ac7af14061eac53989d1039e28fc53487ad2a12293a16ec7af14062a9c4f581cf147e1eac539852f17d215ec5ff8a690c8e17bc42a87ad0f52293c5438c53150a0b748d290a5052e2e7488886fd1b964af2629ca4f150e4ebc52e85230fd23ef242ac52f17d22ffc2bd87af107a0b7454287ad275e293c42a8a5c85bb1fcc55482dc97ff1a1ca5e912d0c2d2aa654287e32136045452e42dd954e27ac3d282dd209228b242ac83d10d22154afa4aa7815614d40e787af11ea2aa4055833b180630d455381b500ca112cacf805495530024005950717fe401c0dc84df155123d6055833b1b5e431c55287ad1282115c61a92d705a11776055928a85bb177416e8e10848b3aac12245dd8f522a1c3d58a7314d217bc0e78a3f0c8e21a43d68019149e4af45ce42dd950a1ea454387ab14e629a40e78a3f0c8e0dc43d687d5149e11940c285dd14ba169c2918b4b0a9e0b748dc45dd8bba160c90c91af22990fc62918fbc848b25547d886ac839f0dc4629824514ba1eac1f889eb054e045497b8c63270229a4543848114e603640e7883d11ea074417c86491e1d318e54387eb2136578c50c8acb1a9d0fc61a08c6301560e5c16741cf98a61eac1228a5d270229a408a8a87090229cc06c898f129e073cac289d0839f074417c86491912073c1f881511d950916629834107ee12043d58a7301b2253c3d78a031bf60a9c9a387a9150e)))) (q (q (q (ReplayFast.packedGroup 6 0xa743c2851f0a3a408cb128b5305ea0bf4216911929515826b139608ac5705f443b87670a3a3e52b02d6271b4a1adc43b96050ef544de2e29136ac53589c6d286b71eed589e3f98da50c8219dc33a854720461e743e896258aaa588e3db8e4eac431b2c3608a66ac3f140427d8570ac3b19dc0f2863eac37156c3e856198e522dac31f5617907e323ab0ac1670bd549e6a999278a5fb218497e56138efa36443a2561194ca1af453848738f5621ca7a4c7ad066a393c7a48c5f204521ce3f9960d1b4a3e1401c89cf0f5e3794afc8a6510e61adc3d68e4f29fe408c345851f24ee5154281877a9f8b19047e290ccac1f21c43ee560d9b4a1fcc3d587af0f52372443491beac131adc6d28f7702fa21dcb0487850bda582e14d90a4ac1336943ce89cf0fe6151c28f960520461c943348b111b9158163db8e4f0fe61adc6d287ab2a2a147c8118555241221dc7f885471c8a273a7bbc8770e523ddcb02513787c244dab03c8770b7a1704b02c729002e0a543be56038b82005ab00c7290efd57eeafd8a670d9a2262afdc6c30d7a52d2908d4931c9d151eafd96010a8e0bd490855ff872e44642288b62a42330d405583972245393e52686bd1491151e2a389cf1c9e52a2811ca3d0d7a28e22a3c9d50a8e27bc727c2f9062657fa2a3c9d52c0257ec90885471bca0c1ca8a945111e9151eb00921110ee484417a95fb2c021ebca8a8a7f0f6a37242a38e4f018e408c0c2917a9c9f49b47f787b914ee393c179526d87b20f6c00b4547a422151c28a95fb2c021adc9368581223616546cd526d8a0a4ee2726c5db23d1151e3dc8daf2bf658045f28a7705ea57ec53687af1486545490489d514a6155423285dd0156066c726843f24da55ac29185470f6a2a32b00d60313aa58045185603939e580cb008a26ac07273c35e8a2b2c030c6417f95ffaa2a57f63d78de4abf757ec6f295ff2bf257f44e754a9a9522792affd5fb1bca27544dc95fd863a1ebca8a55fbabf6275418289b8abf7273c18295f993661af44d755f590ee4464213842503060a6c02a54c1a8ba20ea80bca770fbe1eb474a87af13ce205c3f090171ebe5304afa86fb2802239aafac7ad1ebe2e349a150178fc229dc74a9219121e160c2708093235e1bec03f8259049a28a49e2910507a6405a5fcc86317f157c60be9108abdb462c8f4945cab5f0a6483455ad8dce461a7abcb810e2e3d5a602c86b180955be3d087caa8db19f40fd52978aaa283a0a8c2fd054e054288ac7171165431e426946ca11319dc4564fb98b5a0efc4104f67830a21dc5a64329865242225b1d0a50a712a6630c91b1037606cc86341e78f56079a2d2d1850b4921763428b7683cf1ebc50a81e71382217450c864f13e607447b39381141a1ea43d68a1f141e1c0c232863090bb1ea442e89db1ece28540f389c113e61eb49c08a0f141a23d4a7f89a490bb3d9c33f8a1503ce27044f981d110ba1eb45078a99134a53fc9c08a0c90bb27cc5058e551f75079e0f387ad141d079e3d781e70672276c1a1833f141628544f98f670d0e217450c8fd10f52287c72a884916c521764d28a0b201a380a0f3cfb910e23ee441e8a150f5e28647e8885d10ea079c50f4fb99ece1a1c3ee4f678f523d9a2d2c55708ca148c2a585a5016e13227b3ca15143e445443287ad0f5e27cc7b3956f1f0a2704434929713b62ca43458fb890d33e14a288868a52f0be40e8929713093d9e3d789f30f5a283c88a8a1f10e23d9c3468f8529ca1f7450589a5067240344ed4f6793823d9c7dcca1514261ebc4f987ad141e17bc7dc4f67a22a21c43d787ad141e21949b58a1f142a56b472a8d1316963d9aad6c8710d161f7417a89f303a251445949297130a276a88aca1527e628742cb88671d8214bc408880d027e096488a558390ce165cabc46298f2e18a417154678d12519aabac51f299554360c283270855541e3cc89c0a9971a3c67354998cc61f32a25c13b10a93f469b58fd1142f512c50b536b943a07a408a8b229fa3165c7e88a1f10b252644064fd1a93237cc2c3936b14363f4443587ee9fa352647e88df2a9333804a4c87b5143e37cca6595ed1435532ea4c87b5143e1b4c3f754998db2284ca658a1b13e652643698a192aaa282aa65cacb10ce23cc09f87a9143e243c6f9529584961aba026c71f009a167467e8dcb11e5481609f8aca9c670c3c55647ef8fd6286442288170fde37cc902858d1c02532c4098e33252a53eeaf58ec09c6716347008a0b1426195c71993092a0e12e418794faaa0f4c245da84b929f74f2c4ed54cb9c02282c0518acb14264bdc4d2831b155952661818e01141513c62788261112d03c614e851f0d1e23343c286d30dc61bac5b38be11c6a060c2828c97085209f4078547996ea1b8c5968e3f102a51c60db8cfca7572c241cc93aa9ecf3d9c5084d07877e341aa36c30f1e69512e08a87ee83b322d40ec54379d1e46c2a10c8631b354ebe7c88eeea7073b042cb9359815239945a0912b2a6a027a9a3c5331cca027a5dec7a517793c463d28f10a63f205ca4c4cd98f4a51c23ccc7a719b11646321859086030c043cc52638f4a0af2274c5ef09d1239608a88e484ff045413f522ba8ae48aa63cc11518f145d63f3926286170c2c8ba530b8f3a560a919c115029d0f1e3f583c69e8f194c70d48039e8e) (ReplayFast.packedGroup 6 0x268405c89ed022a27c44ee88470f1a475293cc7b713c13d863d589bd13b2279c0e889a113ba52743d487ad23063d844f04ea1902e460c4ee88471d42207a8eac9dd08ee27944ec8af30cd2435e8af89de9d43277442387870fbe1fa44f789e313ba276423b8af313ca19a475089de9e9f277440b89eb10923d3a811c1b70431403e536884114d13db680789f5137e27fc50092a31ed9403e95f938d077a518c9c44f4f93ce57744ec4f4986da0afc4c88f4f07f51c1e383944089b3015485285e309b214ba73bc27d2549368e1d98621055e368a6f2c7a3201d36964ec89df2b9e26f2612c17d002d2fb62cb9258977f2fb42904b31a506293a4e7d40f13420c144ec47f583a233c22a3c54713fa28043fa87a914123e144df87ab13fe192401c8e770f562cc44ff47f59402151c3fa89cf00722efa2d2c0310b49305e3af85ea977f1eac4ff87ad0f5227e45048b318e1a308c6b5845b24ee27da4e7c9cf13ea2804346833913b21eac6618e030f5a27fc4fd87a910861c3459849cf8fea1eac4e78e7713fe27dc50084650f52308c50449cf8d16583a3fac7f50c82583a3fac9fd0a920ce44ec89f504221ea457f8a088a9326fc32487ab13fd151eaf182110f5e151c345945113ea1ea4504884310e203643ee833b157625222a3c7af140227f42f889f70f5627fc32387a90f5a282461289f884231fcc2a395152bfa1fcc2a39515042257e4b0687a30fea305c6d285492952396c4e745498fea305c3f985491b92151ca8a8843042257e4b0687a32bc602ac19d82cf200e0dac78b412b8fe6151ca8a8da51bca408c06c87f502561adc3d685a8842303646f290231b4a1fcc2a395150d1604ac35b854910e2147c5df87dd0f0a1dec10895890e8916a6345851f0f0a1f74108958c8a931fccb1685478fea305c09587f30f3a21342a39610816f148c2d480b70a91151e6d28de520461a3c3f985471b921adc28f885f19ce56bc727d45d2c61151e3fa8c17109a3794811812b1b4a151c32090cd1c9e2d4c17a831b061e3d22727c5472c12191409590cd0c824754afc85591c9e1eec86b521188de50a28eacde52046369428f8a670fea305c4268037095a111c22890d706564844054809f00aa077414c901ea1af1fd409591d5182e213486b8d86a42336946f290231b1200dc28f88170fea58240958d830302406c02a90d72a56374428187448a8f1fd460b8de5204636943f988fd05ea151c18d830f0d1e3d26afc94a9006e54e485290069bcb1fd460b812b0fe612047a492092a2a213493c921115e61eec6f242678c5e099c31543bf877e52fa908c48102561fcc7a4951524f21fd460b884d242130d61918c349e933d24afd49cfa9ca273a7e2c0510a3a137c0ae4f4989021fd43f987af1e9255ac08a8dc921ae1fd460b87f3022a372442195e31042168c90c85831d5615c27a4c7f30f5e3794b0484650256336c7a48c11139d3d2629187f30f5e3794b0484651b4a539468195f890e702e4a1847f58fe658bc6e48da51f8a5454af187f507ee58240958cdb0e8e21cc3d786bd0d9a37947c2894b139e151c7a49635854e068c143562f8fe63f14b16c7a92a2903de04f80f6a0d321dc14e90689f8b1e743fa812b0fe63f14b08c5471de13f166d288772c121adc14e9069204654cc7e250698a3e41a27e2c7f31f8a57e43fa855b23bd35a62bf8d68ac1304acb084fc59b4a21dc3fa812b0fe606147e293b92c52462c81180530536145c93c962d169a444493691191bca582479a562d8256408c93c87f50fe6151c79a4fc5830a369443b87bf02561adc7e2945d052a0f7c5a6962c9f8b1adc6d2812b10ee06147e2879d0fea1fccb1785470f9958ce2c090a4ac5f10543f98dc91b4a21dc0c285a30fea2e345a6560985fa52a27e2c641219a3f145a68ff109f209f441c87448feb36943f9883d2c12545441f8dc92c5e0a6c14a945d0fea57e4b14d0a518391fd6b1990230fe65824a8a812b2c5243342a387f52c3558ce3f996092a2a20fc6e48da52c5e0a54a2e829b107a58c628f90a50bc558be3f996092a2a04acb14883f1b9220f46d286b72c4658b4a2e801702fa17ac3f996092a2a3694095883f1b9258a486685470fea147c811937b0f66393ab16d1e90e5a147c34c877cac531fccb049515107e372408a956b107a369435b962907be47a4970851f0b4616fc2ed90231c9e45f45a685550a46379457295f8ac531adc6d287f32c12545441f8dc9053a588c3fa883d0256005c0be83e118ee10acafc82f52c52147c811855b24f21f42b14c7f31b4a0a74b0495150d6e20fc6e49623002e05f441e9627a8ba17aab12c0172c47145c97e56218ab2511ab04c7f90fea04ac66d8da50fe61ebc4398de51f0a1af44e7854714e231247a4cf49295131261538c48ac0b2be440d8ae6abf71eb4727412b8fe604ac3d5951482571fcc09587b11b9104aeb028c17109a1fcc3dc8de506061e746d286b721ae57ec57996090c82408c28f8b030dfa1dfc140812aac13581460b87f30f723794b128b58abf758143dc8c170fe637945ac96050f72435c60b87df109a2d54b1096092bf6341cb115609ac0a1ee486b8b03182e1fcc6f2884d04ce3eeca5487b71c9e15645a595f9273255aab02c7f31b4a58143928dc9107e58a4b1387b91bca1adc43b817d2c12)) (q (ReplayFast.packedGroup 6 0xabc58c92e313752bbe6d490d1070a267495d8367220a3f0400b85832ac503be077868b150e1a14537832913e2356c8478a8d0f5629e43d78e19161a066c3ec8d0b1fce0b3409f8519163219e62ca815c82c3058493343298f5629e434280ef0d160ca41978d5b293a334a197c9d7150e29bc7758a8c86531a1415a80ef0d16356c3d58e010cf22a32077c7ab14f203bc5948329065e27c2342c68515de517cad780ee95df1eac4388b951ab523060d18dc2865f18844608aef065e2a3415a8d5b1dfe2e565d4885c95df2194a4e8d5a91830ad44608a8d10ca219c6ad945f1c02571a460c6211c32275c43a945f14de3bac543832f8d16380a185c6af0d6613fc26142338f5237f484f949d1fa103be1858f390f5e1eac18580ef0a2614643ee80ed0f5208cc9c09219121e160ca5d844701260cbc99290310fbe230403f8f4e9183546c16382c900ca01543f28e49270e4e6caef8d408fcb377c3a1432f8f5e356c70c80951fca2bbc6a9801684671eb43d787ab061603bc28985190fba03b43d482331ab6386404a8fe51fb6354c3a18fff0d5a3ebc254423381da1ea491a87ad0f5e0cbc64a8232865f03b43d492350f5a1ebc3d5832f0e0629649c68b4b14950cbe3d4909f01da48d43d795730f5203b491a87ad0f564e046bf9544861703b418587dd065e50b435b87a90f5602549c087e5295e413457f93248fcb4964479959f15950c2e07785190fba0bd407687a906161eac1a287af0f5a12849c0873b8de21becaa2804f04ae093412c82d30e760d848d6959706ce486c492806b011a40fc005473ba9c652ec0f38f3f1c310cb61b083e507c6005a185ce2d007203bc289851901da1eac1a287af0f5a0c2c254847f08760cb4a5e8ba92b6e52ca196c00d1c5a15ec35b87a9118201541268597246a1bc449291ad03ce386491f87e526490c2e3d58e2d0f52111c185873b1de623cc5ca940086175204289851927021bc4a00858309862492077d1830f5603b400c87dd065e50b407787a9065a52bc7b687e1297641348e087df264a240c1de830b13953db69c086f0865b1f742cb85e30bda53d48db40ef8fba03b43d4927901de178c2f5813d00aa53d425587ab227a1eb427d85032b1a2494a1680192bc6165c3d792351eda52ba077c7dd236e00e47ed80ef0bda0cb43d5859701da1ea4a0c4f6d812a1ab47b65419a46a168c3ee8bfb01294c7e6bb8016a4f31f7407687a924f212b401c8fdb065a03bc2f685eb0b36168c91a87ab295e4c7c04a527980a21f7426f91810bc6057407791b79be244f63d587ad20012b6e02984e3295903b68db868b10e21f7428f913d0a6a03b456d513d90e21a2c3d687ab236e1f7428f87a9088e114493c927701da03bc48791230bd644f49c9c06f00d6174289ed13d2a3a130ca0c87450eb6091c359527989da01bc281913ca36f147c438868b230700e43d587ad2b19425e40b82d713ba27844f191831abb210c5a54d5b95022a1ca5f947f14de17c43d587af14f228243218d5b15f2275a6adcd5b2a361eb43d5947f1986391c6ae88752b0a01a458c91b700a6168c26c4d5d9ab6546ca3f94a3268a2a345408a8714de1ae4af19279212e1ff46ae95030af60dac02a852f0a66471c22580649ab751fca5186f113e22a345438a811ab628cc43a945324521ebc9a295e30f561eb453c8e472725528ea3f948124b3165c43395830a5e548492c54818b2e219c2978ed5257213840ce547fa8fe4e043d595dd195a1ebc01d94a3290157763d7947f10ce27c4a2986870f565202a3fca81150e2a34aee89f11ab628cc3d788751412514c3d5868728fe29e2afbc667186d57763d587af285e52026dec43f1b79573e7828a78ab5f2ca44f8525780de495a971ca5525c62822783ca3f14e629747838a4ea97f1eaca5f55898aae3de2ab5c3cd1695445e88b8a78a97f55ac95e94bf0f52445aab5d2bd2bed52fe3d48a78a95329dc54286ff14fd4c2618f82cf2612130425c91f900c95016a028a76a50f2a448ee87bf250d396e3d18a291cb627faa4ec8670769518e30087bf1bc619140158a78a8832bbc47f85750aee13f400b4aef822e2bbaa14d26d002e4bc40f09318a81f19a418e87d0a4f349e494843718aae366216eca2d05ba0dc29c4ce8320494a960cd82c0a5470c74b0d4b4785a206ec5a382cea5071e743cf87a11462289c42b89dca4f31fcc3d49234a44b1b1430450eba71637b4a76811721d547563268555108a1f2c3c38b7c9f9b11942ab8de89f6b11945104f61a6f6288a42bc8570b4333f41d085a090af215c750cb41015a0e8c7e648578a5e115c9e545a199fa06ec2d082d28f1b113c30e45a199fa06ec2d08b410a5a18723c4c9d913ba26f47b089ed0f1a279c3c4885713e2211c94f48578f1247544f789bd1ec227b43c689e713b2215c4f389dd10b23ed47e983b51f6d215e4ec81d113ba215c750918913c93a861ca8fb490af194c41e920e8f1347544de8f6113da1e344f3865313b21e249178ea113e22be44f786fd10ae3edc8e6c6e321e5215e6ed8be310ae1abc4908e81239a510a750d1d513de1e347b089ed137a3a8472f8c0520e147564de8f6113da1e344f3865313ba4894426920e8f1b1e347b089ed13ba1edc4f087b113e2460c4238b4a8f1b3d844ec89dd293a26f44f1927913b2) (ReplayFast.packedGroup 6 0x49d417a8315137606143dd8a55292629147c68037235e031c047942915f509fe5568a86848f09fc35b82f1012a2a2c3ce8247046a0f4c69c8360848f09fc123835b1e5247644b884b90aee0a3c08c435b848e0f548a184bf06b6249435a835906be23962c7944086b712fc13f91450af24f3c47a8118848f09fc051809515161e7411b88e5160e2b848a195b129da14145438a9115d60f445048f3113ae160c2b9835b048e06ac5d54aeb84fe4d0c9e74ae187aa4c1a472c6a5097e42f46f6427f84fe4f5c7f48f4f07aa12fc8a1427f84fe0ca42c7811911ca4f54a2048f5898237149a1914527a523560518afb082b08bc1b3427f870e09fa194c4c111ea08c2178c2f1148a025454587f3213e10546dc8329014629bc32e85831dd646bc00b83d329262954a6c86a51259200e19888d286533d3c19484b9097e43a4575801686533fa457042f18fe6427c20a8db90b063bac8d7914307a62d7c8ec42ef81de29bc17882ef0bde025454586450f3a0ca2178c6b70d8a41a454342ef81de02545458a6f0c8a17bc177879d16be0bc46018069137647c451942f181de02545458a6f0c8a17bc177879d048e1f344f88b5f012a2a2c17a831526da26ec0c28f8d006e360c17880a9042a1f5614b805485df1f540cd8a6f012a2a2c3ce82471a562d7c3ea893903360254545852f17d214d48528dc304ae200c177936d11a90bbe19581851f1a0bbc978480394de025454590310616084464847d5aa3606d40b74247812a49d2077c6892115025607780952b3a2a34ac28a3304661ebc50482f70f4a0ad4123909f121e024caaf4247812a03bca6891c914de56745468a870d8a56145198233246a2aea119c0ef012a567454695850d2227c419c87ab0fba200ca178a7910e229bc9a285ef150e1b14321951b02de14c40f491c482df42945ae8054812b03bc0b794d1150e356c7e78233012a219c54687d52b7229bc95c86c52a0627c204ac16f29a2356c1198fcf150e291407787af0f5a1eac04a8a0914aa391c53c87dd08ca19343438a6f0bde4ae44f88b9d0dfa1ab43578d031d5626ec2978597214a2a3412582472a414ae63d58a7914de17bca688a87148a19343d68a5508ca05bc72387af1412356c7e780ef25722a349a286c52ae5534607788710d1a02543ee4fcf82de08cca688601148a2a1c3d694f914aa391c3d5954113e256349a288670b2e3f3aac6ca4502de2a1ca68860129f21eb452a8e472a8227c453c958d0f5e28228e2c6090ffe066c1b591c4ab1b53442f784650d6e03bcab9c6091a06066c60189baaa83534453c85ef08ca1adc07787a72a061ebc5048607087e14bc6818597214a38b44dd8a8d04a6548648191111465540e41e886710ea550454654f595762a32a68ca6f29a2356c3d587e0a9a303bc34394f482df03bc0b78a6f0d0e53447138d5b29eb0254b0754d181de160ca3b832f835a06dca68416fa432160c077860119863aac8d7930f1d0e24b40b7832f14a923967f488e497771a441a192f7006e027c5dd8054999f0ed466754e18ae212e403454af8de61b9c9b854ad89e63ebaa07c55b281d528e8348e2d0d9d52760c2851b2937145c6c887831b2656a29a6c2b50626257417e89f51ece4d32a3fc29d28bf21dca865453ab621abaa0cd2e10e5630943ab4c178e5a51743958017182e186255cc95312222ae2a0bca5f109a28929f7c85f1076000cb1185170536104485285e8a66b29f44268a2aa61b44dc7bb4c1790be05f460b52f98d063fc2971c67f29362c224e7c2b5139e26fc17d899ea4f32104995523f908247063d4899aa36f19dc7f851838c822c52868c31305fa0c544b1896b12be0a741ee950ca11f0a5443b81850a3610ac7169146a0930a9c5735031888e25b429a409581de0ce404a5003948a3ffe3288f3491ab2a2c46a8f349fb700ec6c04fd19f06005a7b6c52d168d2bae08b8aea9e9f0f4c9ab84b923b13bfe05585369de702b45a04177828604fc0bb84c101213bae2c1811726093866006830a9c074c3499a4dc384aa04fc02a47238e461abc11491949a83350440e4cafaa8a32bc7af85a7090629826a0c81f209255a2685c51908a612b2669d4430db2248430b95b30d6506c60d88054961b066c6e141c18a6614bc0548acb03812b8647288f5a55e163a333c0ab168d03be4eb80ef148a1eac53c86670f5e23d44dd87ad19a519e628e86788ccf03bc52289d707722a1c3d58a790caa27c4701867f0f5a295423287af1819118e30e844f00c90eee04f853287731ebc0778a45161a29bc3d58a790f5a295423287471ab62ea44eb86671b5e266c48c895b1412074466989bb11ea30442fc85fb0eea28cc70c94e107620eec1dc84630c622adc37e887f0d5a1abc6f68083045e10e45704cd39412295497c941714a92e564338be2961b180407787ad14aa29144eb86670f561ebc9f78a788d0b05f47ca432f8c02291411a95050dfa1cccae74329998a4862077c7ab14f21a1453780ef10ce21d44388a8d268a28cc1978a871ab627c41948b0d213e243ca8d92190f5e11442238055279a019411795df035e0662586c7ab14f21a14077887110ce0cbc4f88a6f107a2a349a28a870d8a2c340cd87ff06d61f5c16643298d8a400c0f340ef8f5629e44eb8685065227c43d78a0903a203bc3d68aef03ce))) (q (q (ReplayFast.packedGroup 6 0x156c24a4aeb86b61edc4bd4ae195c22bac4cb82d3073625cc57dc84710a2266c8b0898e95d7212c426898f12e60b44169924f072e10648528b2a95c31efc03b8ae10c82199432f8669131e260c4bb92991fc61864a45833306461b8c74e897312d6265c6f7896e95c33cd449ec99705a60dac1cd944512e5071610887fc807b00f44cb893d038a1eac4c9879d0f722dfc4b54add8666091e0c28c70838b1c8c56e8247007a071449e89970cca197c334898f130625dc368948b0f6e540488d897b1df2257a56ec03d127a265c4b987ab13261e7418c8add13062e9c4c786d10f9a19a48c3897695bb1eac4c98973007a11dc49ec9970f56264c41f8498838b07144c7803d132e259c3d287ab0f62264c8a48e84838b07144b3805b00b2015c021803f0082390ca5a803d132e1eac3d88993133624d632f92ca838b259c0fb8921126a071412b893c8da71b44369493583ee24844b3824715ba24d444f898e926b259c01e8935132d2b7630a893d807a265c369898f126b1c8c3d283131237212c5d346d38e3a1aba336c7a11a0900f63368983048e1b6401e95b517be510cada86d90c2e50742698cfd279500f60fb82470cda260c5ca8993123620f436c86172886259c66989210f42157c35786b32afe1c74269803d12de161c86c91a28cdb19b44c786d31c0225cc42888492382264a369c6d30e471eac4c946d38cda263c32d879f0da625cc39187cd11eb0c74183831312be25ac4b38add073638da391c6d310de25ca369c66d1fb2263a336c24703ee21944c9879f0cbe19b441e886d179225ca337c7b912d519b638e86d30d5e1ab43be877b12b209ac268829f165a365a31dc96706262f6a1fdc07700ea0ecc1fd44998f62266a1adc5590929091e020804300ae016402d803f048e52d432087ab0f621ee43db8993133625ac4bd879f060e0d6c4bb86751a0a263a24ac0ab12bd0d6e18380410086015c02c805b007e52d43cf937a848f19b4335866f132625dc3dc87b712d625ec1838555131e091c4c942ef80e601e424a4247975e20f44258be3132d05d612f81a681432a349288a9c811f05d4047809515161e74050824706b629bc16a92750f761ee452a8a79178e0bbc522435b835a51da123c0a113e2023c04a8a8b0f3a091c1ad89bb062a12643e6435b81420254545879d06b6295431d8a6f05aa1eec93a463b811e091ca3b435b848e02840ba808f0b0608c404a8a8b0f3a0d6c24cc2d528ee29ba1adc095151649d45e380c31f1a291216ad4630cae2a1a123c583011e3dd412380a113e205d411880951516507425c82d5150e24948a1920305220d6c02a810f0aea16d452a849925ee26ea24cc315191d0d6e4f88095151606dc12a8a6f155a49a418a8f6913750b560478247283a12e42c18f75014227c40ba809515161e7414e82d5009e06dc12a872314de005ca319221196624d43e642d5811e160c1188055294214ca050c175011e160c1188247093202840da941d097244641ad40a18b06023c24c8f7502ea0cc4118892522864d5c25c911905aa4d9c0508054893305d40478583035618ec8d784988c7716eca704499a626377c8a14175811e160c11887f3012a2a2c4eb8175150e19941af89f10c7607ec47a86ad0d5e12e425f893d1c921264ac39286927b446449e4a91833645fa47ac63b02ea023c2c180951516275c543866506be27c48d7874304e209dc11892330972446447a825b1bbe0d6a47ac0951516275c0ba8a870cca0d7c4f8863b011e160c99991af246612e488c874304e209dc13e901d03f608c454888f514de54041ad48f5833618ec0ba809515162a1c47a8a789523446404a8a8b216a48c45378055030636dc9cb48f58bde45fa31dc08f0b0608c404a8a8b13ae05d4543866506be27c46c588f50e66005c5488705124a06bc31d81989523023c6c588f50e66005c2dd85830d5615c247ac08f1b16025454589d702ea2a1c332835f13e2160c11886ad0d5e12e488c88f5127b24948a1822906b52496996930491eb392438290f689331ab425c91190d5e08c430c9501032a0d6e02a80a1093105d64eb808f012a2a2c1ad871d0d5e05d44f8892106be190430c8de282eb0d6c047871d0d5e362c2c181750452005c2dd92c482eb0d6c047871d0d5a12e42c181752329126608794c882eb126405680af02ea3dda1adc9d70b06023c123809515161e7453c865306be27c41ad8925097223d2492c9d7012a2a2c32980552232446c24c80ad05a626ec0ba93dd254638340df48f59d0e4f7484c417580aa4464085817502890d6e04a8a8b048e275c53c865306be27c42c1879d06b50d7e3ce8e2286b7014c4eb80951516194c88c930923a64ada178c17d0bc256c48fe42058666146a047c2f1012a2a2c3ce86b725821adc1238a1f281a023c9e88d72811f028c04a87f3011e0d6c10291af0aee15d457d84c10d5216ec2da8257002e14cc03290370f79081612380a30fe6081437d84b909c22e92102c247011e025454580a314de2a1c6db8253072e42b48fb817d04090d6e04787f3048e0c7c8d7835b06be095c1cb82cc86bf0c7c05186fb0e0a014480a91f7002e40a4790893c86b70c7c05191af0aee15d457d926d09720e5c1298d3524f9023e04a8a8b014629bc54386570fe6091c50f879d13e20dd471589d70f9a) (ReplayFast.packedGroup 6 0xfc02087b9288e2412575c32128d10d6e1ad870192be1564575435b807a0d6c4b1463b85ea00f44b1863b172a25ac17e83090606259c4af8973030a1c0414e88771ece08141d89119073614744cb8b0f133620fc5d785e91793168c8094baf89c632646c34b0f8a3a21dc81983e128ba005c2f484e325f91c0601e89632a9a263c380899b10c62ebc425891b132e0e6c7008b0f256a41825d7c9770cc633344c18917175d1c0601e89632a9a25dc4c78663108a2f443808bc913152f46422803d12c655344bb86631dad2e5631d8b9512be0c5418d896712e62f445f7898f17be26244c7807700f221143a84bef807a258c02d805900ae010c01f8041053a21dc3da8c191336265c3ce883f0f9619043dc89050c8a260c0dc8b7505d92f8e3418b7497a300f44b186fd17a2263c14e88cd12ee00ec5f186410ca22fbc4c34be3807a258c5e8898f1832265c3ce8be30f95306643b829d15920e6c0da8c19196733f40c18b672b812f8e3da899b107e2fac4cb4bd18f6a2f8c4cd4b958c7623d44b387a1172a2f444c78bdf0f952f8e3818bda97bf192c5edc7b9130d2f465ca82f50c7623d44b3830f12e61e8401e8963053a21dc7b3926d272252725cac2f511ea259c1878973030a00f44b1883d151e263c14e8f670a364344936899b0a2e20fc4cb8b2d0dd24194ae285e8951f21144c4c7b5133523d601e8ddd12c518ee01e89630c7625cc18d8303061e257c4b5896706b71eec4bd835b1ad918ee17a803d12c618ec4bd88f512ee156c4af87bb12d60bf44b38b7f200e546c2ca916291eb00f44b188f512d60bf418489672a9a257a47ac63b12f600f44b188f512be00dc5f248f5807a258c18a896711332d7c034463b85ea00f44b1853b0ab215544af89772a9a00dc0c28f8d12ce03ec17e80a912d6031c31d889911ea4294a1485132a9d23d601e8963006e3e340c280fb015218ec29748998c76022c0ee889900aa34c428c8c2b095a19f46e74899852e4d0231dc451088e0154045829703ba4d0201ec63b13262a3c189830706320c744b3896b12e6257c5ca897b007a15541ad89772bfe30d201ecb9512f618ec4c98a8f063a257c18c897305ea262402b80590082016c01f8043007a24140c288f5113250ac4bb8bd1107a211441f898f132e41943674bd180ae0164020805b007e010c01e89050c76264c547831d12be0c4c4b386530f961e74656899691eb18ec4c98a8f063225cc02b80590082016c01f8043007a241432988f5179338045d7c97d132d23d631d8993151e0c644b98989107a20fc47a8996972b18ec4c98a8f060e1eec4b54a8f9312015c02c804100b600fc021803d120a18ec4c98653172a2a3c5d5c8fd132d2e564c4805700b2010402d803f008600f4482863b1326194c4c7884511092a3e5478beb12cd2b261cd82a4951f18ec4c987a1056a262402b80590082016c01f8043007a241432981f70f9a211c4b989171591262631d89931336015c02c804100b600fc021803d120a194c03b80730f6a25ac183941a919f1ecc4bd463b8c76265cac1863b132e21944c787a9133625cc20b805700b2010402d803f008600f4482863b132e2194467898e8c7718ec4c7923f00ae0164020805b007e010c01e89050c9e01dc03c87a9133619be38187508c7718ec4b9866f12ce015c02c804100b600fc021803d120a1ebc4b582f903a22a3ca2887ad12be26244bd4a8f80ae0164020805b007e010c01e89050f5e25ac0e8896705f201dc03989770caa0802337c63b12e607dc3d78a8f12ee36bc33787ad0eea25ec2ab895e8cdf18ec4b98a8f12ee015c02c804100b600fc021803d120a19543374a8f8d162ca2337c7ad26a118ee31d82ff151d18ee24a84010f5e25ac1de91c081c7111c297403d8082016c0218059007e015c01e889901c6066c33794b50be21eac4c9863b131e1ae4567463b8082010c02b805900b600fc33794b50f56264c32f863b1756265c020804300ae016402d803f0cde52d43d589930cbe038c0cd8b951ca62bec4b9831d2b86257a5cac0410086015c02c805b007e52d432f879f0f9a0c1c18c896b12e62f445ca87ca97570104021805700b2016c01f866f296a1eac4c9865f01c6066c01e8c33113119be3378722974b25cc1bd94448cdf19bc8af89770cd2038c0cd8e5295c3246c4c7883d108e20fc4b989970b2e1b8c8a5466f860e19ba49ec79d0f4232744cb89670dc616849e5491b9096214449e899681c7010402d804300b200fc02b803d1132038c4b387ab13262b844cb810513061eac4c980e312ce0c4c3d08ae1132e246c4c7866b0c362e94334845512ed2e963d5899301c6259c1898ae1132e23f424c4ae181c6259c3d5899315c2263c189804100b6010c02c803f00ae3a34a5a81a30cbe394a570c7a1062619945ed8ba710a224f648b897290932b944af44959086470220bc8492381038e3918ae1082e024c24a807300ea0c740714417974a257c18e8417127a105c5d2895f063a2b845a9441795f625cc20b8f2f132d105e57d8973107a2e944af831d15c2010402d804300b200fc02b883f1096266c4c791370e52493c20b8d590cd62c84a5a4ba5974a25cc18c8afb05a60daca224afb909a2bec4cb4ba586660b42570cae105ea0c1c4b582d1172b0d6c575c7bb12f52b865758ae096ff)) (q (ReplayFast.packedGroup 6 0x59c0b29629052e31da605c83d007a258c423883f108a25cc4cb898f01e341a40788afb8dd22cb2424c96f06b625ac31d87bf0a761ef4424897315f6259c1b683fa909320f402b80590082016c01f8043120a00f44b18c0b131e0a74347884917ae168c97080172be205f4a514c0b80ae0164020805b007e010c482863b1236302a424c8172afe148c41e835b12d600f44b1829d0d1e2f5c0018f67109124f63d8899b127a211c41f884512e6314e4cb8b3f131d2e9637e88cc927b1edc4bd893d12ee15546c5493d86b625ac069896f0f62266c1e2863b197200f44b1867d0f62266c3db897b174a15646b6895f131e432c06040d3927a0ec40698ccd12e60f5c4cd8cd318a6263c3378987174b1edc5d24c53927a034c1d88ccd12e60f5c4cd8c53167e265a629ccd30c762d4a5d2cd8b12f5034e31d803d12c6034c3d887b7133625ec66985550ab225dc4af867d1ada37744c7896721963f4c0608ba5132d034e02d805900ae010c01f8041120a034c4b9803d12c6314c4bb85550ab619444bd895f0f6637744cd896719a61e845ed4c53807a258c02d805900ae010c01f804117be03bc5af94b50c8a2f6c669884d133634ac4cb4bdb86b62bcc4b540d380ae0164020805b007e010c482893d06b61efc01e896307a60f541eb801713361ef4669866f131e0a7443b85bd0a2e178c207918b0b2a257c034855b12ee03bc88f868f20d2034ca6b821697a30cf480f493d80b6016402b8043007e01045e8893d120a2f6c6298bdf007a258c69a8cd30cde263c347863b0f9a1914845898297bf00f44b1879f01de260a337c07700f2192c3374bdb80ae0164020805b007e010c4828c5317b6334c4cd87b317be25ea5f7c8331e5250625efc63b17be511c4af898317de32625edc05700b2010402d803f0086241431d8d8b12f61ecc4cd8bdb197310044b94bdb8c762f6ca23895f1972260a49ecbd118a61ec44cd893d1ada263a6c5cbdf17b6257a6b6c8450c7600f44b1805b00b2015c021803f008203bc55694b4927b1edc4bd87b113362f4431d803d12c601d449e8d6d11ea15644af8fd31ece37744cb897316f2259a6b6c83f1fa6265a49ec79f127a260a629c9770c76314c666897312c2265c5a9803d12c6212c41f898f13363d9c6adc7b312be2f7c4bd4ccd9ab621344288ccc9ab718ec2004c5386b625ac01e896300b6016402b8043007e010469a85550ab625ec4af87b71bba24144b386510f42314c4b98d39908e2bca629c63b007a258c7b38b95131d2f461ad896b0c761efc01e896300b6016402b8043007e01045e88d35077a25cc69c89770aaa156c4bd895f12c21edc6298f67233e488c4828aaf131d34e61ad896b17a234d41de89731a7225844cb4d398082010c02b805900b600fc01e896317a203bca5a835b12d634d41de897316be01a487483631a7225ec3db89050906263c7b390691e52525a69cc35b007a258c29d8559231e3e344af4d358c7600f44b1805b00b2015c021803f0082266c3d987b112f624142ac855512be25dc6ee8b5f12ce1e8407794b50c8a34ac4cb8f37131e3d9c3e6884d12e534ae8728cb099a720fc4228ccd932e3f4c4c74cb9807a258c68e8967173220fc48b899698a70d6c4b5803d12c60ef44b9833d18a52f6e31d805b00b2015c021803f00821f3c5ed879f2969314e41e883f18a6265a60cc10d00a92f6e31d803d12c61f3c3e987a10c8254a44b34bd180b6016402b8043007e01045e8899b0f661ec44bd890517be257c60c8bda993300f45b0896297b7015c02c804100b600fc021890512f600f44b18bdb13060bbc5b0897697b7015c02c804100b600fc0218bdb1209306635b807700f230645ed89831932263c3258752993318ec3718b53132d306631d805b00b2015c021803f00822fbc605d44729692fbe01e89631236263c3718997109a3d9c4b94bdf86b625ac31d807300ea302a5edc63b288d2f461ad896b077a25cc31d89611972265a5d7d123131302a48954377867a0dda4b0c86f0e030e2c8708f2910210d6e31d835b12ce1e8438087cf12c21c063808973108e26225cdc24d116d25861ad89670f4218ec3e68bdb0c8200f44b187bb12f615644af855512ee00dc380897306b6259c32290c113062e6c4c748f58c761f3a380cbaf06b6259c31d8b1500ae0164020805b007e010c01e89630e022f443dc89050d120c945ef88f5131e265c14e887716ea41a44b0927c97a32ebc3dd897b12ee2f6c177c65108ca0bba0a0c185064a1a247c680371b064ff40638d0b00aa04fc0a09547002e144c6f88c62975f1eec4bd8701007a258c2ac855512be25dc945868927fa44aa547c83f0f9d2586380835b12ce1e8431d803d12c60ec41ee926d13362e5441f898f20361a0c14e88771b221b444c548f58e0200f44b18bdf0ca2263c4bb86e320d11c06020804300ae016402d803f296a25845d78701131e2a3c47a4701807a258ca3f8700975f2584020804300ae016402d803f296a0d6c4b387a10c7600f44b183dd24da266c3dc89050c8a2e544c7851711fa265c5d785bd0a0a25ec466855512ed2ebe43b85970bc52e564228aae92c30104021805700b2016c01f8b95296923d631d8aac86b723d44af835b007a258c31d807300ea2ebc4c1896104b92ebe1ad8b958c76016c02c80570086) (q (ReplayFast.packedGroup 6 0xfee307894286b7156448f8555126e0d0e22a8aa485ef18843df81fb04db24fc2918ed2841718843df81fb127e148c010820b0d12430c49b420b8f42253c31087bf0c82248c34d831308aa1f442ac891f251618740128e8f18ce252a069c6410336034c552892681a7248c011801f00f30c4c0ff4075a14a2d7c29985ed00aa02a483e407396461fc4530405b846e08bc0898109096e015202cc06b00da0cb4acb40578a3a2cb2021c17920aa34a2020cf3d14a500fe20f821d043e077c85f403d808200fc021805700b2016c01e896300ea264c10589050802265c1a1897f2afe01cc4bb86911d7a034c17b4073868625fc1059219087e09b41ad897b00ae0164020805b007e010c482807300f211942ab848e81a701d44c9803d01a6258a1a1c07513261ea44cd8343007a258c1fd898f01a73e14b0789730f5e0ce4069434380ea264c01e89630c821a3424a426d92be01d44c991c100ea264c1a1826d10e2263a069c96b01a6259a136c401132e015c02c804100b600fc021820b120a01d44c98483082e260c326826c868701d44c9803d12c60d0c3ee945b0c82125620b898e84db4e044bb40d38802265c1bd826d01a5100603a8993080257a44bf440180ea10044c9441784da015c02c804100b600fc021820b110a2412200c865131e0fee1ad897b04da015c02c804100b600fc021820b120a01d44c987a917a6266a1adc0750f5a264a17bd4b50906263a136c075132609b44cb8865131e105cac1897284db01d44c9803d12c6125491f89731f0a263a105c0750e45034e17b944480eb0104021805700b2016c01f8075296a082c32b898f0c8a261c32e89770c821e7c069863b007a258c28f826d132e0d6c4b988770f8223344cd87290c7a20fc0be8d8912790d6e020804300ae016402d803f00ea52d41058645130e12641368997109a1002136c0410086015c02c805b007e01d4a5a820b0cae263c7e980410086015c02c805b007e01d4a5a820b0cae263c435803d12c619744bb80f112e6034c0e3835b12d618ec13643b3a8421674830420b87f625dc10583b3131e21144cd884b132e21444b9849799622d7c59643fb84160ecc4c7885112e6212c4cb8845133620f4020804300ae016402d803f00ea52d43cf863b1962165c5968b1d09ba4decab2897a8767082c1ad896b0c760ecc4b98847109a266c4cb8cb11fa60dac1fd896e8767082c424899b107a0104021805700b2016c01f8075296a1e7c31d803d12c61f04467897684170104021805700b2016c01f8075296a1e7c47a407790ee10a43c1817d17b501d601e896300ee2d8401e896312ee246c4b381b900ea263c02b80590082016c01f804307662414325807701a63bbc30e820b087e2afc24b491b80ea263c02b80590082016c01f80430766241448d863b1b1d0ece03b8075131e246c31d803d12c64fd44b387a1076652644bb43b39d4601de03a898f00ee198c4bb83b322be261a03bc07712ce1e8403a898f123623d631d87cc876701dc4b387a100ea263c48d83b280ef01d44c7891b0f7e00f44b1805b00b2015c021803f008201dc4b98331131623d455f89772a9a4a641d98904957f00f44b181b916fe0b424c5c03d12c601dc4b9833103721e741688ef3132d23d603a898f123623d203bc0d3038e0d6c4b5863b00ee09b6678896e80ef09b44c586db00ed09b635b8075131e246c01e896300b6016402b8043007e01e4020807709c232ac4828dab18e901de01e89630372300c4af8075131e246c0698e9d1fce02b41058b410c36265c22a879d12ee156c64f407586b625ac31d803d12c601dc55f8973197201d437186e50de6265ca228def06f625bc4b381b9015a3a7203acabf197225cc01e89630d06034c1ad863b00ee01d4570899b18b609b2570cabf19722eaa136c85f04da53043928c5303e92afe01e89630d06034c1ad8877157e266c5708ff104da1c940fa8193182d2b8601e896310ee2afc4cd87c112ee52bc6698d5a957f00f44b1868310ee0a745ba8ccd132e1e7431d8ae10fbe2afc37386f3214a060c36789770f9e334e2ad94af12bd1d5e37e8b690ead2afe43b803d12c60a74069835b12d63fc46c887850dfa4074b158abf12dd33363718b2d276132e641e803d12c61a0c069835b12e6211c426899b132e1b8c13695bb0f6254d40fa4c5383261862605c5171b26178a467d37b119d2f7e69e962897b7145c00b4bd18b2a2caa5d5c40112e524f64af87cf0ab217ac2e0897a8f831a3c28f8ce728ba2334834829d0e56005c0be95f11c5a17a2200c35b12d618ec1de84008cdf0a745e843b38c762aba177c1b90599034e069805700b2010402d803f008624f448283b305de25dc01e89630c76016c02c8057008600fc02080ef17be315ca5a42ef80ae0164020805b007e010c482803d12c61944177897b0f66266c337898f0f82259c5d5897317b61e743cf89971cd6260a5d5c66f131e1944424c63b167e2eaa3e0c6510c762ed21d9c05700b2010402d803f008624141d989770f8225cc177897b0f66266c41f884518a50bbe02b80590082016c01f804305de24123e0c84713361ecc4bd82ef8aaa0bba1d9c83d06b625ac4b782af0c7600f44b180771816266c3d9897b109215643e0895f006e37744b38c9912e60ecc7a44c99806e0cf40c28f8d0092) (ReplayFast.packedGroup 6 0x274167426b84d63b8a019c4cb0065073e848955a824b3594537408986a20d5c092808881a71f7cabe40258a3e462c84780238b7a580a010c1850d9d007e1dc89530e4624cc00f8021004618ec49583070612248caa6891e804700841dc895301a6251c01289268043007c1dc895301a6251c01080231246073c4a7865722be250a0e7c01f0e4624cc0698947053a21dc083c51f119a1ca40be94a301e3325c2f540238042190400f83b912a6197c3328943129e2ddcad686f3003e1c8c49990a525b900861dc895301e2255c069894711fa1a4200fc3b912a603c44ab879d0e4624cc49b801f020e249c7c889230cd2008c1dc8953003e1c8c4998107124e3e444918021129e03c417a831d060e247c49580ab0bba30d46f5955304ea4462083c0d3128e041c3dc8b6e820f034c4a383b912a6009617e87b91255008e3e888a10aaa0bdc4ad4021926e008449383b912a603c44ab879d0cc6212c01280230c7900961dc895301e23cd44ab4021926e007c39189331f22248c6d7802115ba247a010c3b912a603c44ab884b2271007e49b83b912a603c44ab879d0042212c331863d126e00843d9895b020e249c00f893700421ecc4ad802505ea0ee44a980f112ae041c493951b0e4624cc2ca90a5039e250c6ce855b123e06140558c7122c636ba0e7c1bb1eda1872012c3b912a603c47a08956803f0ee44a98663003e00942979007087e247c2ad8492820f03c44ab83b912a61e743318d0500470ee44a982fd091d00864a789370772254c078895700420094011883f12b604543d9893f1276148c2aa854a804724dc01183b912a6250c32e80f10b9e524c49d402381a6251c33581cf0c2e113c71f8c9d126e1c8c4998f77083e015401194a12245008e0cd81ad0366248c011892680f35284083814480470ee44a98023003e19a403c441f8e4624cc0be806d10ee034c4a3866b07720a6c12a9485036e4f9c2168c9724da30741a541cf81a6251c71f841f107a073c12a90a4883f034c4a3866b0c2e14b420f8e3f0336327449b80f112ae1c8c49983b912a61e5c4978b13124e52149fa911b124644e448f479781a6251c64e8723126643a443b81ce883f1c8c49983b912a60bd45a3892706260c54491841f123d073e06989471c7e066c3358c9d01e2255c39189331eee42940be829b290a10b47ca892705ea2c4c49740f181e21c8c48b893281e31c8c499886f0b2e03c43cb880c81e3073c4918723126621bc4a183b912a6195c32e894f01e224da3cbc5970a5e1c8c49989431c02252c35b85f10772254c3cf8cc4839f1c8c499886f0b2e3fe449789430772254c011801f0042197c424891f063a1e5c493839b131a256c0ff819b054a073a3cbc3b912a60c743cb48498772254c424892706261e5a424c5970e4624cc43781850bda3804ae080ab2b860ccc85691b48f2f250c1dc89530cbe3b62391c3b912a618ec49580d3128e008c0109011077a1a463d8895a8c8721647d18597196232b4297959f1cf20e9231ecbc7127518ee06987b9128d173e06987b7128d125614e867728f1107e06989470cee0ee44a987b912560bf449381b927550ee606987ab128d073e82b892a81a7034c49d87ad039e254a1adc5cf25e90bde3d9893a839f034c49d81cf0f66256a0e7c49505ee24ac0e7891f06120ee4491865306b50ee618483b912860d6c328893708031a0c845435b80460084012862f0f2e0b8a0e7c2f7125618840118021039e19443298645126e248c4a1803706b60b941d883bd1ece24ca1adc92b05ea0bf4a338926839f073c011802120ae24bc1ad82f505fa0c0c18389271266248c1c28b3a86b7008401188fd130a255c5f58926839f073c4a9841f0802218c1ad895a8803100420f449986620bbc34181b907322c2220fc41f12ae073c4a9885910d6256c24ac35b129d0ee601180250771107e0e789530f3a20f4069893b092a33dc20f8942892b24cc4a98303091f1eec495441f839e254c41e87cd0c8219448458936880321dc4a742f781a61eec49d426d95b208dc9be41cf81a61eb449d40d38042009417b893f0a4610040e7895b04da0bdc49f8523004200944a9864b0ca219144a789371286217c06986e70a9e168cb1840d384da19144a186531246194449b80d31cd211540db8be92255073e17b893f0a46008401281ce882f21c43f094090ef6145c7d786ac84db0bdc49f85230042009413689530803153c2d387a901290fee0c293b90a3e1b3ca2e95ed214a0f7ca88426d84da155449b80d300460094307908b128509b613682f785ee254c2008957082e04544ad8023004a0fec7ae894e87f70bdc4a9840112ae105c011802525f60fea20bc64b0c8a253c97d894288030bdc4a9811512b61e7441f8bb9126e0bdc4a98023004a3af44a183b98c8a183a1adc023004a192c7ae42f7822a256c0698621004600942c182f7129e1c0c31886430c9a250c733893685ef160cb0782f50f5e0bdc8038b6f124d0bdeb0782f5121e024c29d801f0042247c1058c4b126d082e4388583121e147c21a9563027251540ae40d38046009432083fb01a6254c33f894f0d0e190401180250f523d741dc40d38c82008c01283fb05ee156448f8555126e0d6c49386810d121154069820a86b718843df81fb127e148c01080250a961904011802506b6))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x57a43d484e10df6096438287430d4a09f49e2930e8e0b082c3d595e90676486427086fb04a609643d485470b52243c2c180950f5e09144aa8bbb1d062cd4a2085a31d9516a690c951b067216a4270916d1fc116a619c87ab2a36082c2c191af121e57a43d49229046231e45948065097206ac8e38fe70fca4df22a3c33b04161eac2c191af2432243caf487a90a8e546c9cc8549046231e403284b900aa06bc3f28e488a931ea43d687af0f56138402a825904ae0b3417a83350e75151e19d820b0f56160c8d79219121e57a43d4809521aa413400e81e71dd6005c11a919d09da138402a825911aa4f1481f827d12a113b63d58583235e3bac00b82350416243caf487a9046231e49018d531e9e1abc25c90251b861f94046433b84161eac2c191af2432243caf487a9012a1ebc713931d08ae56e4a3b8a991242370c35787431aa6380c0f3420ba432160c1058e27263a399422b8e152b722a64490870484171eb43d5833b29ca1a34b07820b06723b9219dd21909da4bdc48d833b1d5113b63d687ab2432160c8d784ed007249dc7728eab2a363a1c21ad5b11bad0b763ef890305b9107e4e689cb090627421b8d39500a614bc2999177088e4e1c0468fe5045606bc49142398f5e08e450395e90f5202543d78239140e21941b8958329b90dc63d787ad13f21ea404a89fb0b4e0dc40f38239140e21943d5841e86e31ebc11c8a071d2a1ea404a886514061c0c3d689f906e220f4a6e870119ca0ec44fd87e920c50dc63d78239140e21945018e950f5202543d695e913f22f4c4fd42398f5e247c50187a9012a1f7c3d68e950f5621c41b889d90f4a152411c86f30fc252bc2cc8a0117ce14cc2fb95cb027e04e483f85ed0f364e4c28b931f205d08e62a483710f5e247c50188710f521eb42a38d730dae16645f48533015204fc09c907f0bda10d428b87591f623b942e89505001a4e4c6bb82388a931ebc48f8a0310e21eb43d58549124a217428f891b0b52151c3bd872128a924962a487af06e2247c50187ad13f23a543d4809513ee24c430b86192b72115c2278921137e195438291e714011c8e30b8457089e1c1430c88710f521eb43d595c9124a42948958533233a04e439149258f521ebc3d58255049e46b41b083d32c251c1618586af0b0656c449295350e0924c63d789f70a92247c50188710a8e24c449b8fbf12b2015249bce950f5e27f432387ad24d627e2498c7a90f5a0144027859917d214cc22c8eab027e04cc09c800d04622acc84c83630e4605a42f345498f5e0dc44ec891f14061eb44fc8e950f520254346867f0d1648a44df89fd0a8e27dc4fd95cb0a9221a44fa893103ce0ceca78937112650cee3d787ab067656c2499cea929e224be852852e8a93169c7ea89a286e31ebc48f8a0310e21ea404a87ad13f23a54a8d8b19134624ac2a38d730a921a2c91489f706e227ea2a4c7af123e280ca8d892b0a8e35cc4fe887116321eb44fc8e950f56583c59483390b5219e42a489f700aa11949058958925719fc493c6f32361247e3f987af0f5a27e474a87a9012a1d1c4209327123e2764a8d912b03762f4c4fd8583121e486498e94771cca50dc5948259049a01949c389238f521ebcacb921b06c1247e3d787a9012a3a543f98747264e1c0c42087df056a247c4fd8583121e486498e8e6508ae207c40e85a30aea5664046873d026639541159535292a45c248fc7af0f5202543d689f91d2a21045e9491ba9ca514407649058caa2e72442c5050ba11c8ea8e85d10bcd1a46438867f068a0cec3d687a90e4654742e886908e47178409e8adb284a0152348c8710cfe0d1419d87dd10ca54742f580170eb209dc30c819b0f52025406c82f50f5a429412a91ad22e240bc0f3869113aa281c5738a768d230bd4589909712910cee6d7877510e21eb443287a90dfa01b4ae4817b06761a443ec87230bd6179c3ac8583110a385430b89211f5e1aca442c8650f52025443885e70af6233c3d688f911ea1bf444248f9a8de278247ac9df148631ac51048cf93ca289c6358a6c910b3c14424c9e7139a396c53b479793ba32fc4e147238f7a36bc3ba817b012a168c2dd816902ce058c84f80f3204a3954412469182f621c407c86910fb90cee0bd8871067650b407c86918ebe585231ed5131c4a272a26aca9f1e6909d67f484d51c3108ce13a82330c7a1ecc7e1463d84ea08cc41e81af036618f446b85bf248918f641e81af19fa563c7e994fb102909d611981af214a18f434888d7196243cc1c8819d2bd609d2348cbeb0c7b06bc119883d1f864a4431e96310a3e171403a463d84663f0c3d88233036648247e181af214a06ac5ec863d0d221c8c3cb884d1486281c2778a528f2f29445208a75140a53fc80389b68e4708cc3da8fc28d23274c42689d48c7b2f649048a2f1446288427787b513e913be2aa88f90fa108ce41e81af036606ac00682b50f5208cc3d584ef246a03b46d7863d0f5a559c3d789410f2a508c42190828c7b4e6490c8fc508b113be15a87a904662194abb92bd09de55dc50b81e710ca0ad43d48233107a1ebc6e68b2f248918ee26e815c8b9f155c7bd44cb9efa286a249c68f0945123e35a84fd2b49107e3f583a6804b061401286ce80e701cc9b543b98ca629ca1abc86120650d460bc80c901e90bde06280f4813b) (ReplayFast.packedGroup 6 0x1ea404a807b270204cc11c91250416155c3818a4f1e2653fc51f45578f561eb43d4809500f64e04099823903a2527c84f87af1f7a20742768a35135648ac018881f076233bc3d5861b0c32115c3f093430ded1526057833f2b061ea404a87ab0a9227344e589d1090627522a4c0af067e560c19a90d50f5202543d5904d05ea08e43d695450682538c05c8549003a079c03d85b300721f6433d8a7314ee299452c86c50cb6148c3cc8cdb202e3de42a78d7f0aae116c37e8a3b095253cca5686ac8cf750c411c454984720a9c3d480950f564e3c6438548815f1ea4ac18875012a1eb43d587dd0c8202bca5f869719b655143a1938f0cf615246a68b9d2b351d0e3d587ad0f52025403d95830d2e16cc057909f26451a5e05788750fba1ea403d9583047202543d687af0f564e043438daf0eea46f410588d50d2e27444e38bd313911a5e3d587ad0f5208e403d958310ea1f749c086870f5e02bc6d78775237a082c84f874284171a5c70240af90ea1f74320958300f608e43d487ad0f5602bc1058e05271e074433d93810d2e501498086308d2f0254a2b88410a463c4c90f8a3e8cf707dc32095830f5202543d58697201e1ea4ac187ab012a08e49c781d103ee23ec43e87031e260c1433d48fb8472560c3d587a9271e074470f80948cf71eac3d687a92a8a21d411c8ae916b60a9c49181e6841702bc0fb88750fba560c03d87a90f5a1eac47d869716be243c48f89510f561eb43d4809500f6560c2d981f70d2e427c43a83f70472082ca028703280619ec7898903060a324c36681e7112e248e577904c8417560c3d587ad0f52025403d85b30415247e04a85b3213e2ec2487cb5f0f561eb43d4809500f6560c84f887514e629dc53286c50f46240c4a89333198e22142bd91a90a5d240e3fe857b0a5e44b48d448fb815e07dc3d4807b2b06427c43a8239012a1eb43d787ab270236bc3ba874311ab28ec5258a590b9f173c4d84743a70207dc3ee864100f608e43d480950f5a1ebc3d581d1048a13b447d8a47149e28d44d585ad0e060c143a1862d1a66207c1e5846b016618a244dd0e908491d0e11c81d10c6113b63ca85a721ba28dc68189ac848b4e040fb82390f5202543d687af0f5620743818a4f1e2628fc91380b9060a00c42ab8cd1168d02beac1807b0f5202543d687ab015e04ce4e889c70a9227245e989cc815f21d43ee86410f5201ecac1909f012a1eb43d58d4d0d0e02bc09985b309da29cc53286c50f462ec43d4807b213e0914960852e8b6755142d38caf14b913b63d480950f5621d46a695830fba1a1cacd87ad2a8a01ec27687031e26155c78344ed8f520254ac1807b0417427c40e413394ee50149808a9c815f1ea404a87ab2b361eb4aa2938f08ca02bc4208703153902be3d480950f56566c3d69545271e01ec70285230b4e3f54789407b8f52025403d883d015e333c1059235026615246a6833f09da1f722a4c9d110822752276c07b107a1eac0578ccf0f52082c91a8583235e486498e92290fb2091475584e10df61d0c987825921a504ce057820b0f5607dc2a48133263a1a5a099c0af041601ec41e87ad0f56333c3d4938f03ee15242c19235026608e404a87af0fba2ca417a8ee50fc2489c2768841205e3d2c57345498f561eb403d883d0b0602bc1058ccf0f5248d40fb8133271e08e40e88e672a8a538c05c83050a922ca42d9454984721ea43d587ad00f620f42c180af0416333c91a81f70266399ca7183052a8a02e45af938f03a2486491486fb009e15242d9c985209904ce90c8e11030a4c746ea8696815f160caf495e300f620f43d582390f5202543d78133015e48d448792191986024c9c3843f22ee03b408b8eab0ae2168c2db80170b664e647e2873d044e3f948b8882524a2210c92e45b3a1aa429c4218797237d00f601e8ab8808f00f4023401f803e00f42d945a5803e00f42d24897803e58d2383c01f007a1c1a278c03d003e13c2143c01f050d0f3e00f803d079d11ae00f803d08d50c0601e8300817b00f405e4881807a2202264c03d003e132238dc03d003e1c6a449c01f007a2b4243dc01f10f5224600f803d1e8914a600f8528911f007c7614467807a119a446c01f1cb1221e01e801f1c15220e01e8e7e8003007c000487f803e21fa42ec01f11051d8600f803d156d1cee00f803d11351c1601e801f112d16a600f803d110d15be00f803d1125017600f803d00b9151e01e889086e300f4447433b807a223216ec03d15e902be03d883d0a5e14cc8bb82dd015e1f7419a83411d050b762978533270e45dc09995e90f5e1bc445b82571b5221a47414133abd201ec3d4890f24324c748bb959905ba04cc379923480f71eac3d487af0b06243c90c833b22ee4e1c08b807b116e096412b824d06c20dc498e8e652b3202348c8819886e3578c90c80951986577c9cd811924c20a3c2d183d30add01ee3d592190b060cec8bb95e3121e1ea404a87af2452566416e8cc300f603b475585710b4615ba16ec1331cca44aca9a808c80f70ceca5f87ad0f56486421f85832bd21ea404a87af2a8a330c992807b291a1e8c16e8761209a120c7828371147d0cee3d5890f012648642c195e904721ea404a820b0676151c2d490d5209a0a9c3828c7909da3aac0f395852ab24c92382c33b04161eac2c191af2432)) (q (ReplayFast.packedGroup 6 0x4bc441433fa5a629da19cca7d13d20bf45004177822e01ac77a836328ea05dc1d74335951629bc8c48a78865f3fb453e42b38b6e15c427985e4856304642bb42398d861b0419d42019bee274c9ec8a0483ff06cc76341fd90b60f5c38041339a66119c5b840ed8f4a189a057d007233e02acad08b0a80f73c0c51b40418e0a0cea00cc07b0f5e1eac00c887100824e0433f80af01da04cca7294af175e185c30c9535089e093c04f877d0d2214ca099c0ed015e0064020867f2c1e0bd49c0887100f608e43d487ad0f5e00ec1a295b90de61664299832f027e04e42f6907f0a2e1dcc2e882191aee071cab640ed81da02bc0209381003201ec11c87ad0f5e1eac4348f85026627844d089df0f2a2b52099c7ad0472010405780ed0f5e00644348f85026607f433f960f05ea41220fec9c7282226f2099c0191f0a08e43d48095078a079c09987af01da02bc02093810f5a07f44f485f71b4907f600c8f850f5e21a407680410cfe583c17a938104721eb40fe8a35135221cc4e241fd80323e1411c87a9012a0f140f3813307621ebc438886901da010433f960f05ea4e0403d87ad0f5607f44d589c70062074432a81ff0402066c14092e31f362c220fec79508ca5744a7f8c110bee26ca099c0af0032010433f807b0f56105c5d48e1512421c8a076c01900824e043d4807b10ca427c11c80950f5a1ebc3d58a77149629647af8a3b01da21a42e740eda9a628a2057c0410032546c49540418032219403d87a9012a1eb43d787ab015e29dc5258a59008228a49c68d5c80831eac00c8041015e08e44388b1913621eb452580b900f629643d4809516521a2c09940af803201040768871163201ec11c80af16520cd4320868b0562074419c92bb059a066c4ce82b313520c140fe8281084a10b41d8815b16b63f041b381e68567006402080ed015e0cd419c82cd033608e415881d116521a2c320887116321eb41598c8513550ce6a8d801910e201ec3d487ad22320e5c5e884d9048a05f420e88290ba10ace11c81d100f61ebc3d5879508ca2b5430789ae8563006402080ed015e2ca4345887116321ea403d87ad0f5e1eac4e395d3133e27143ca8fd481db1a3419c960e815f0064432807b04721ea404a87ad01da270c4e389c9015e2752076c01901da21c40208b1904721eb41588a49067e26ba158c2390f56006407687af10e2010458c87a900f6219404a87ad05621e54a849423144202bc51b42b18f56006407687af10e2010458c8dad2a3608e43d480950f5a288c04092d90dfa24cc6d181e6815f0ef46ae40418f52006443280950f5a1ebc3d580410af602bca7288691236233c47c88f51092119403d82390f520254a8589c31392574c4ea8843178102be02090a500321ea403d8239012a1eb43d580af149629644f389b1201a02e45148f85053600e41598133ab1228ea057c041214a08f42bd80190f5208e404a87af056202bc1fb8f85053604cc01c85a70a460acc1a089df15aa26821a0c9cf068226a44d79509133d0d0615380b905c63f340e889c4867f53fc51c42b38d16147c93b8d210a0644f2057c019008215ec852823d056208e43d480950f5602bc2f793a5144e40344d740af8f5e01042bd801910ca43543d4807b213e08e404a87ad056604cc05789dc856721941de82b313c635744f742b3877a0acc05c8c0f1aba26e2159c3bd18da0cfa158c86521aa1ea403d909f012a1eb45248a5313c226ac1588c6d14450ac611c82fb0f5a219452987a900f6427c3a3809507ee3e144e3889718921fe414540418032219486a87a900f6427c11c80950f5a1eac2978533087e024c02082b11496292451189e11f0a32ec4e342b18f561ebc3d687a9012a08e403d801910ca427c297843f0a66024c02090d5056253944348797144d0ac63d587af0f5a1ea404a823900f60064432909f0a5e10fc29980930082435474182b113ba50541a089a6856314cc74187ab0f5e1eb43d48095047201ec00c8865213e14bc21f8093008204cc29190d51f0a13b44f388ed134226f405c830503a20b8c17282b1056640bc1d883cd0796525c2338d0113bd0d0605c834089db1ebc4e78239054e0d0405c899f187626ba1a0c239054e1ea404a82bf05c2383c1b583b106c6079a099c01900f608e43d687af0f56296451289e310d23e144e78c0f28622722020c865068204cc02085a700fe278a1a0ca5300fe2782099c3bd10ca04cc5bd833f980e27ba099c8650172230c42189b929ca429a057c5231899006603d87a9012a1eb43d787ab015e006409992350b662fea122d0a50417239c02a413380323b0443394810b2e2034408920524b1006600c8ec110ce165cadb8a9510190066057807b0f5202543d687af0f56427c91a80190d0e56e43f094bf1a81006605787a9246a01ec84f80950f5a1ebc3d5801914960cfc52740198f5602bc3d4923500f6427c04a87ad0f5e0d041058133067e0062099d3810f561ea403d909f047202543d687af026613b41224341a7021eac05787a9246a01ec84f8239012a1eb43d787d70fb20d04a8d942d286e52fc46a84ed10390d063ec87d70f561ea491a807b213e02543d687af068a0064105833f8e063502105d38d16962962057c07b04721ea404a87ad0f56560c05782f50fb20cd419f83410a924e0446a87ab0f5a) (ReplayFast.packedGroup 6 0x2c8e3dc8a58919f006452f883f119d2c7614e851a9633006452f89c91df226b458c82f50626199c4f14b198032297c3ce8b1892af006452f879d148e255c4e4831916332d4c3e685550ca605324abc01914be1e745238b1912ae2d4c59185550dce2c724abc01914be0c3c181831b13c627ec4d681b912ae0972591c01914be291c5a9855512be28da58ed187146d2c6600c8a5f0c821a045e38a3696271f34585c83d29812b8600c935d14bd0116022801914be0c3c3d08aad21821f3452b8a59120f198c04c40458032297c5708a63069e0fdc483836d061e1e841ff87cf0f9a011471586530cd22bd652b814d94b202668af8a36808b006452f8ae114c60d3c1fb8907121e3a4c654836d061e05341fe84f104c222ac45c801f050a1564022809895c3297400c8a5f061e1e8457a85bf28ba291c3e6864115c20a4c3d889c90ca6296257aca5d15ea05b400c8a5f061e1e843e787cd10be17ac28f8a37160b19442aa8a590f6e291a57ac36d0032297c18787a10f9a1904201828115c22bbe3d98a4695c3006452f830f0f421f3c2aa855910be28dc4d6851f17ae1e0c396945d20ba005a56ec8b9050921a64348b2295b71fcc3da909e95a3191452b4ab980322ae452f4abf822a006452f879d10a22ae63e6830f0636278c55bcddd13592ac600c8a5f1096199418c8f349533295c08a8a6e952b1acc357933309fe4072500c1ad0ce2411a4e7c71d0efd268e0b392aa933714bc2998451294201524cbc037043241bc0ef80171327027c432498fa51201524c6d3af0eea443a4c5c29d084a2e447f8815b0e51261e3288d6a84cf17bc307826703ad260e9ac853292ff4ed49d9497b939204544eb48698fe6427c6e0885f0e3e21a2107c5170a3a21dc35f91191722056c0c18b6b041d25ae42f82950eb653023d4c85f07be0f84a2e80170a2e178c4bd818307be0f8400b851708224bf45b38a770f521bcc9048a6510be1cac3c186411ae60f744ff8a75030a26c4184840d0812554c5f082cd13ce25ac4e687d1119a156c51d497b87be0f8400b851728ba217c2f5497787be0f8400b84071c5a4bf24b9c29b1f29122e245880692df0a9c75c496b8dae041453849678a3e47a4a2e96310bd60a6c0be962492c71a0422a851f12be12b40db803892bf4294733495b81ee374400b4957814e2c224aad0e506e651c4a214953867a36524a7c31f0a3a145c93695f4929730f467e4949853a44424a3c8770d060a74a6d8ff0926324c4358494384222bfa4a0ce3900fd24fe1de8fba927b3ee47258704810b021417041f382f6031c07c41f183e207ccaef827b1bd924ee57389c288a72e0413440fd81fa453a177c2ef1956114c88c4937980229da499c11306c509a67dc82690ec124c625f801684e7116c54e419784e6065a0f7c19303dd0f9e1f38dec83b310e430b400180020762495c465124b152c16d860e92470f8463b491f866654ba487cdfd1be6287a23cc4791a49240e91793148f7f02a4481420b8b2e04fc12c820a829704843df890f123e052c97780a916ce4b543e6491f8b2e204a0a5c597029614ba13fc27f14dd052e76a886b0242243c0a58acb0152246a0a5c44709c23b54435886f0242243c65887bf1a22246c37a8cad013e094c12b824d123e052c92687cd0c82172c54987b9159a0074159c0372009052e04f85970fe61efca75907902960cb4b0f82b301d21ee40fd84aa923f21ac4378cb10b2e144c2ec8cd50ae2247c83c94ea923f1efc92687cd0b962a4c3dc8acd220e007248dc3af155a4d52487c597107a2042090c597121e20f440881210b2e14bc22a8457165a246c2aa8a55108e288a48dca21108e2912487c7bf164e4bbc5d993828b1b167c67e858d045a3862481c33d2aa10b8e17188fb8a8a183a47cc4750a2a12aa287c0c7156103de01b832b0a1e015480c844711ea077406180f691eb086c127821c8a1f114428784ac91db0cac6c148d594be289442388cf8f6a298a434d09f2bb221a4464d4d92981225e1e28ae690eb068c3d182a705f20af2342d1fd0a2e1474342801690e71c243b0487187963aca0dec921037921a63f9909f2bb22c8c1f583e9002e1cd43f183e713f60f5c512878700321ec44158a5f282e2964181929f13924b4c52b8869155e2aa2434c6d10d061ab4279877a90cf28144db8cdf15aa29020ebc73b058a075a432c17b20aa03ca424cedf08ae01a2406c30515cd201e06f80e10e0a04a458247e1ab1e4ec23eec39b0c4d1bae37593b08fb31e1c92d47d780da01ac23e800d03e91ebe0b490448f5b168c8dc47ab80ca14ca3cbc80726ee2b2a3cac32f19511dd6055833703720b422a4c4570a911d0e51a865514951c8e12990228e03230c5034697809e4d6c1278b08864702ac1918b468d231a0c346c32121711a2ea7782ec8d0f077498c467f815a4ef402a467b9682204a32dd5eb0c39189e2d088108c3f194c4e2461b8cc6277a2e7c45709c916ce05481448aaf138426e8eff02b913ae63f89ac82a7168475040338c96054c2fb87030f3a3cb401941538fce1c0c275881c80671e743f3864b0e06054c3fe80330e99054e32585570fce1c0c464881d0e0a054c80d45578fce1c0c12f8e16865f52fc19745498dca187a276c1ab1005105e4d8855914950ebe4d7855914910d167f288fe8683))) (q (q (ReplayFast.packedGroup 6 0x1ed41c585110a3213742688a63142228dc422801d0522005c356915514b6079452c87bb173e291a00fc01914be08144f1801f119e0bf4189831514c227ec4e489ad10de0f741e883d924da0614531890f00f62974177815109ee179a177c86f0b3a33f42cd839d20c1054600c8a5f108a061459485e880f721bc14e851723fa2bec4a4401f876208144f1801914be01ec53183b314c2427c41f82ef0ed2297428b851f24da0f8451b89fb19c205446b38b530aaa007a177cb5b00f60ecc5308a630032297c10289e30f420bbc4854b5b8032297c03d8a630766298410289e30f4221dc485ca5d172a026652c8a5d0032297c04c88fc85df006452f807b14c60ecc53082ef1cc61e0a483cb67101f060c2f6476980f6298c00c8a5f0e8e08144f187a1172a296468280998cc6026481543b380f6298c1d883b28abb198c5da43b387662cfc52e44078ab62c521f0c3d321790ece00c8a5f108a3d3400c8a5f12162ab452b407b85de0ec41ee83e107be51744fd8017080e245c70087b30f62296c5238a590aba29748cd86ff13920ecc289807a8767218c3d98a4707ba27ec1d8820513c61da467e859b194a0e741d989ac8ed30f7ca2e88630bd21024408455d90c6145cb11878312961da42ae440793f6006452f820513c61e8453092a7080e1f748c587b3181d1f7600c8a5f14ba212c5578b76880f006452f85170a26297451b884b29310bbe00c8a5f040a278c3d0841304de101c177880f07c2005c28b851314ba28dc33187dd14c2212c3e6480f94c6006452f82ef101e29745ad820513c61e845ca8a59120e19b2407c20513c6006452f829d0a3e1de43b989c9146e417c334880e96b70bbc00c8a5f040a278c3d0839b053a147c3bc8773139218f482f880fa59629821cdc01914be29748158d0485df101c209801914be0bbc52e839b14ae1f746b28a608fbb204487c880e87370e6c48b8a608737104413784132c4e0bbc52e87f30822104c1d88a63213e006452f884b1042168c2f542ef8822101c13784130762006452f829d13920bbc2d1945d14c60e6c1e8890f0fba295c5ad919914c12d6e4a586e310291f7600c8a5f040a1f744f1439b85de09bca2e8169004617442d183b107364a123eec93514c2252c2f6439b94c6006452f8fd314c2427c8cc42ef8822104c2f542058032297c1cd87dd107e298c5bb82ef14ba21dc00c8a5f07361f7441f8a630f6a27ec10286fd0e5a1c7c3958a5b0006005c2fb817d17264f0c4e442058032297c1cd87dd107e298c3da89fb015e2d945ad82ef14ba006452f839b0fba20fc53187b513f607444e4829d040a0bbc52e88770032297c1cd87dd107e298c3da89fb03a227243e08a37015e1e749bd8aee96cb0bbc52e88770032297c1cd87dd107e298c057879d298239ec14a8a47040a2d945c2cd4913592d96199818506ad1f761cd80af0032297c3ce8b6513921f745c28a5896b70ec41eb8b5b14211f763ee8b7f8f62298a5bdc8770a2e147400b911925c20f7c14a927e96cb1f745318b6516ef1ec452c4b6585de297443b87dd14c61f0451b839b015e00647ff8a5e95eb006452f879d015e1f323eec39b015e006452f87dd13f623f400c8a5f15ea27243298b2295eb0bbc52e801914be1ee452c849915a12b2652b864514b1212600c8a5f0cd2194c32f8af48fbb0bbc52e8877073621a400c8a5f10921bf440f8cc1076228441c28afd13921f743298ac914b21d6c75d872895fb0a7419884249593190400c8a5f139219a432f8a3716ee295a424c39b015e006452f884911f9247e365837090930bbc52e839b015e006452f8205053a2724329865f14b2295c74b929916a5081632082ef14ba21dc00c8a5f0f0635646909119146e0814334803b041e27223eec01914be0e6c0b8c0af11f905260a4817085df0e6c3ee8a570032297c42580af0f3a212452c87cd0032297c3328663139228dc19882ee9093212c5b247dd8032297c1cd884b015e2ab21cdca6107361f746588a628fbb2dec00c8a5f108a2dec5308849159227ec3ee8a570736006452f891f15fa26b25bdca6117d62972424ca610fba066c52b8e0114b6006452f8f990336380452d87dd14ae17c41cd801914be21244e4865f0f3e182435b93b090930e6c98181b519651f7643787dc860f16540298245212614ba057c7f30032297c17a88cf156e289418389c9063a02bc4d64307919e212400c8a5f0f3a0c1c55b8a2500d216545a184ed05ea06ac78782cc90932dec52e88cf156e289436286bb14ae212452d4b7b919e2adc51282f50032297c59d89ad06120c744fd89c916c301a42ca894f167621dc59585e302fa2d842048b4303ba1eec06a82f296872d0c3d54b6f859614ca5b0c069053a109493688e710512cee0c28bd12232474a55bc01914be0c6418d8ab713910c1e46782f50032297c425883f282e297453187b513f60c2418389ad139206147b3829d26062c3c88c48cf919e278a56dc68f12b5143e0bc850e919f006452f8315135a0bf44fd831313920c3c51282f50f76233c56d818516762ca49c9886322f92cee3dd8a47119e061400c8a5f0f3a1ee452c8bb9146e05049dd87bf1a62295c52e805509060a5c5fc8a62966b061401b867d0f7e34c447a8054965f198c5e34b298b465174531881d10420ec47b38a5d0e06) (ReplayFast.packedGroup 6 0x6452f817114c6211400e80a5040a278c3d0818502fa26b444283150f9a0c2e52e801914be192c177c7b714b105c6052809914ba007400c8a5f040a278c3d085bf28ba291c39c8a590c9605c45c2801d014a517439c8a590e6e296c2fb809914ba006452f864b04e220e443186fd030a543421589fb067a2be44e44171803a0294a2e82711072218c10289e30032297c17a8315073610aa052c20513c6006452f817114c6029417e87b513f50296177817114c6026452e801d0032297c24b884b14c20c2caeb8405003a05c4531809905de006452f8a5d092e212c530891714ae029410289e30f6a27ec52c86fd054e006452f864b16e2006452f87a10f362c5429f8aee892f026452e801914be0bbc52c82051b1e278a202c1fd142d0c2e700873e85df05c45bf4289a6fe0c2a0b8c28902e22982144c28910de3ce2144c01914be08144f1817114c221bc1448313062a27244d682ef18390a260b88a610132297400c8a5f040a278c3d08d0520560a245a041718132297400c8a5f040a278c0b886630c9605360a6902a82e302bc00c866d14bd026600e801914be08144f187a110ee02643ac849714c202bc202857b09ee50642f48a6302e22c4227bc01d09ee298c396945c89ef007404c849714c210142bd8869015e006452f820513c61e8441f875702e21f3224bc7590eb621dc3748b67165a16740c184290bd2125613e81690a0a005a202c01d01321d6c43b801914be101441f8a630e5a1caca2e8017283238b4af8440590d2026435b801914be08144f187a10ff905c604c801d0032297c0c1817d0de61ca45644099813228dc83489c910922cfc530801914be08144f18099146e41a44e4831310ee23f44b38a62813305c404c8a610b2e08144f1817114ae10144e481a300320264530849714be21dc3d0881506d60e2c6658a10880b125452c801914be08144f184051ece25944d6440582e2026453088770b2e20541c587db053a007413e84f70faa10742028b0f02d20fd23eac1710132298443b84091f3913de0b8809914c221dc00e926d0a0a165c40a84090839125e43b820513c6006452f82fd06260c544fd89c9135a51fc0c282ef24da571420e4495803a1ca40be8171013229842cb8b2b0fb5107643b8d750fb5026600c8a5f14ae197404c417190ee007437e801914be08144f187a102e219a432889c914b21c9424a872914c629840be883f015e1f3c581855b07622d344d6417181322cfc5304151853a2f8a059ce0f016a02cc16e4099815e08144f1801914be2c5447e855515de298a00fc83f2a7d007600f801d14ba054420e8947139202645308877040a278c00c8a5f02e213dc52c8653092e28dc3bcc51f0d021dea27bc01f003a29740a8841d128e272404c8a6110ee08144f1801914be19ac3bd87b10a3e298c4758a3682e3007c00e8a5d02a210744a389c90132298443b801914be1bcc0c1842912d6298c41f81710ca629643db8b19148d05c600c8a5f0132298400f801d14ba21dc0a8841d0de6060c214896b02e2298a20ec01d14ba0264530801f040a278c52b841d09ee125c51b44f7803a297446684f713911da643b883b278e530227bc15101322984057801d14ba21dc00f820513c6006452f8b21126a298c73d94c1148e0a542ac839b0851107600e8a5d0032297c32e865f146e23344e441518132298400e8a5d003e08144f181510a3e28dc20e8497815e006452f8b1511fa15545318e7b148d107610289e30132298400e8a5d02a2147c51b801f0032297c328866914b227247b389ad0ab62e6441f8b7e82a30dac00e8a5d10ee054435b8e2d083a295c40786f2883b007452e809914c202bc43b801f0032297c10289e3083a27247b3829d119a26b43c18a370ab6460a20ec09914c202bc00c8a5f040a278c32f95da873706144d64151803a297404c8a61015e21dc00f801914be1dec3c08641052a530447e8a628133007c00e8a5d013221dc1cd841d02a2176c3b98428883b0e6c00e8a5d10ee252c48388148737007452e8877165a166c28e86e90f0210742f6409990ee0264596859b0a3a1ba42f4841d0f01026643b809902a22d9c3b98d5482a3147443b905f0fb61de48ae409990ee252c40a8e3516cd007600f809914c225841cd8a5b0132298400c8a5f142e007427b884514c61ecc3d88a59148e3c2c24b8a36803b0264530886f003a08144f1801914be0bf4189831513f627244d687b5030a0bbc531917d02a113de04c8a610e8e08144f1801914be245c8158bb4873702647008a6080b708d4117805b002e12cc8428c188133006452f820513c61e8404c801914be08144f187a100f6298a00ec01914be08144f187a1003a29841cd8a630133006452f884b015e1d1c55780988737006452f801d14c208144f187a100f702bc3a387dc803b1d1c00f886f003a245c41d8e010ba6176c7c98f232a46320a00eca630e8e007410289e30032297c4fd82fd0f42245c1cd401d8032297c10289e30f4200744d6831500f6272433287b507673414531407b803a26b4437801f040a0c940f2851900760ecca60807b14c50ece19281e500a60a440f089171e4a08520f2c86f165a3c3421281830fa901ee00c8a5f108a08144f183150a323fec51b401d90de1d1c00f801914be08144f187a1064e0614a8684271e1a)) (q (ReplayFast.packedGroup 6 0x1c7c007817b135a56b409587fc84e301ec42f85eb0af621a400c801d282e289441d815b1002562c1bd89e301564fdc6148780839f049c00c8a5f003a073a0fcd0a501c5073e512885115c627ea093c01914be1e7409340af8132296400e8a250032297c0578a5d10a2192c1d98a570f3e07e40e7859721e6298c138801914be28445c4830a84e3006452f801d144a214424b41f994ae006452f8a5d0c9611dc0fc86e104e107e623b8a570032297c52e864b03f209c6530848304e107e685286b7003a289436f8acb03f2038e071899a83f3006452f879f10a207e429c843f204d07e639e813f015a51640fc44778032297c52b879f14ba1bc468882450032297c00e8a2510a2093412b8fa314c611dc5088497808a0fb45ca44778032297c3a589e3061e2e521d9c09914b2006452f80af14ba192c00e8a2510a20ecc35b895f0dde1b745308a5b006609c61388a628767257c22a8a590c3a0074512801914be06ec185d0c113c502be00e80190a3e23540578a570d021154256830b109227247338037214a258c3738e68861701ec3c581cf95ea2982057c07b0f162984057801914be1e7400e88d50132315c52c40998f72457c52b801d144a006452f89fb0606026433a81ce8133006452f801d144a27ec181915f14ae073c03d851f0f162984185809914c6217c392877b2c62094c3c1430b8032007403d878b14c2505c52f8a2513f60c0c8af8a5700fa27220e7d55514b9026600e89fb2ad2026400c801d282e297c512830322be295c3cf87b7148e1f3c6478543135a377460389e281330074512915f14ae2b8452e88690032505c461407b803a289400c8a5f0b4602645318847061601ec52c87b92ae101ee03d830b003a289404c8a63039e0eca202c0e30f550ece057801914be211c47e895715a10c2e530801d144a006452f809914c6211c03d85a31fa611da04cc1cf148e0074512801914be1ed44fd83030132278c3d0830b146e15543e8865116ed0c2e00c8a5f28ba01ec42f851f0f622964a6589c90ca602644f187a1003a28943da89fb06061f34426814d14c1026600c8a5f003a28943da89fb060601ec0e7916114c21e74a0b89570f9a295c3228b7680f7026453187b500f509c600e8a25157e2ac44e442058aaa1f4a03dc01914be27ec04c8a6314ba0814530879d00f5081600c8a5f003a2894181809914c6297442888590409053665890f304163b0204cca5d039e291c2d1801914be05341858a5923aa28dc04c81278032297c3cf81271cce295a04cc01914be0c2c52c81cf148e168c52e91d5146e192c0a68a610032297c00e8a2510a209c404c85a3024e14bc2238c2f14b60ecc50880450f9a0fb655b89e2876737b4889899a8617007451283ed029a298400c8a5f14ba0c2c3cf87a107650fb600c8a5f06061ee44fd430b839e0c2a1f4c1c1013d0c2e00c8a5f003a28944288aad0f9e295c0908ec0829b006452f801d144a297442881cf148e1e740578b2f11fa2abc0a641cf839e006452f85bf14c6427400e8a25108e168c3dd88c313f50bbe3be85d90efd073e18582ef003a289400c8a5f0b7e298c42381cf13c601147e98a10839f006452f801d144a0bbc43585bf14c6211c2d181cf11850bbe177830b8f7627ea177ca5d0616006452f801d144a0c0c2df83ed14c509c62d1801d144a0ec40b4827100de0fa441b8a6305de17421f6c4051a090bbe00c8a5f14ba214441182ee840b0814aaa8a5687d309c41378099003a289400c8a5f092e16fc41883ed148e27ec1f48a570f3e14fc51b851f29961ec43c089c914b21adc94f828b109a278c8b08a608a7f006452f809904e2125c41885bf148e0fa452b879f07da27ec00e8a25060613de32e937a87d3006452f801d144a0fb44fd830307d2284413787b114b213dc51b8555123a2724341877d0dc62984a0b8b5289ef147c3408782892f168c00e8a250032297c531884708ee006452f801d144a298c42385a31fa60ec484e882088ef3a4c508427182d2026400e8a250032297ca2e8023130233e453183f30a02211c1388a5d092e295c27b853f08ee272229fc405003a289400c8a5f14c6211c55c44f78032297c32f86451392587452c4497803a289400c8a5f108e3f4c4ab8a6084e3101400c8a5f0e8e125c138864b1645125e00e8a250032297c17a80af06320c3c18d8a611392278c4d68391059a066c0dc81b519fa49c47e444058032297c3ce879f0f4229841d9ca570737215c4f1427180320ecc52f4099813220cc5314205803a2894ade839503f3278c0228a1081330074512801914be211c37e85a3013240b20b8c37b014b3eec15381f881330074512801914be211c37e85a304e202641da801d144a006452f88470dfa168ca134099803a289400c8a5f105a17545318099121e427caad80a506320c3c18d89c913c626b41c89270814b20b404c909f10d6298caad890f0f0e20f452e801914be1f345d386410cc640ac4e48955146e1b6468d4099905a298c41e86fd16d1007600c8a5f003a1bf404c8a5d014a168c0b88a63108a1254102886f04e3427440e42058132297400c8a5f02e2298c422801d014a14142d186fd040a4e4c3a0881d121e0ed484f42058736026452e801914be05c45318845014a007410289e30f42008c138830b15a610aa1cdc09914ba) (ReplayFast.packedGroup 6 0x377a051c019012a1f7c544408f8032028c08a81e90052045cad891490dfa001c08c83291c5a50043ef8d2f04ae023c1f49247038e07ac19a400781a6006408a8007012a157c0f480290e8205dc16a8a8d02221e1c2b582311ae64524554808f14663f644bd87cd15e603449b68a0904b24e8a003c7df003204540f480290e822a240888329046235cca8c9149001a25c415184c1022e1e1c3e680d105ea014c1178dc50a0a1254003901d279a53f4179904d05fa52ea0bbca6d0fbe2a62069c4c127a5034608a81e9259204540f48029022215ac02a823109c24862014c3b3022a07a40148367045e2392014c3e3022a07a4068826d003204540f483e300521f7c0688fc3012a27c40bb899909c6028c0698a6f05aa3d0a0bbc11503d20f8c01480d11b42160c4b89491051e3d6c00b816902ce05da147d49112e204543ef89f11466034c1478055027e02440588167002e08d41b483b1180d0a3e11782590d5d00a608a828f07c607a4014826d871a3f941c784b904da0ac2147c3e3022a07a4068c38721d212e458382b080530f8c08a81e909be3d6c2718029012204fc812949506b20f944984029803204540f483e309c63d6c54480c3005203444dc801714a652442ac828e89c72c1c9c584bf25d5137e51889ef06d60f8c08a81e90f0e469450384df09c62c1c25f941f022a07a49c592471dd62daa271ce890121137e09f9025292a0d6435743e3822a07a41f184bf0d561a941b492031dd6005a1f1c579022a07a41f18dfb0563163c1584435863626ea1f1c22f06ce096435943b3822a07a42608b390aee163c6e28505045e4abc12c83651e3609f40034329822a07a4088856d065204643a083b31bae465a1d9c11503d20ca408c856d022e0ecc003827d26ae138c71693c48767006408a81e9065204643a08a89022e56c4a8c8a6d0ada04443c787870a0624a421f84df00aa313c95743298ada04540f4811702222a3411b8b070d6656c42718e2d01462a1402a93c514da095c9cd81c716d653b449b428f851e04540f48329023215b4583432987c600641d98a31022a0ca48a481e90f0e2a2400b8f5b1e310ca608a81e9051e0ca46ec8d7302321ce478f8016865307a40a1813711fe1ce400b428f822a07a4260828f0222045c21a8019022a07a414787410e7d0a3e59c811503d20a3c6e2858e851f163c1478329045e096413e83648e83045c08884c11a9e531c9ab80551e3a005a39fd1492a910a8e00c811503d204640888a89046235cc05191492a32477c00c811503d2044408c82311ae6452405189710982045c544873f14a6350c8408555200e46bc1478a43236608d4a3681e1006e0cac35a876f05451cfe260892c876704540f483b3003204540f48787151215dc25c944121d23f945188fc32a4a27ba39cca8d23b6427c1f1c4bf0b6e15e21d4c23507c60ea21adce7b06b61c963968016827b00dc195851f28ba07cc2f585e3027a2b6a336c78328ba0a64b1845d98032488c34891dc815f2a9426f80af180645947f290ae8bab006451789a7221e588203ac51300e9163600c9283145d162e2c593a913b9162e1878b99134d150e74782888a7f00645288e1315c913e608a800e84932d2c0074195832a0922275d087154d125e3a189c688ef141427c85e488031ab455984b717d201521f6c2371c5a09d21f4d5d71ea90ece2c5858f21d210521cdd47326450c2e7f2921684e3210c6bf41e79ade01520e7c1e71435025604a8a8a837f33f4071418d87d214ca043cded170e1b4409586ad00b60d8a042c087010902be055924a81330ab442e4089961a186203dc18d011101161c282d3059e0cc40df401d8db216340d993cb08ae3a02007c01d0032297c0078a37015e026453181cf13c6011453094170f621ed452c89fb0ca23d0a022c1cf13c602bc04c8a6300f60074512801914be165c879885904e229744288045142252e46954271815e026453190f11961073e057809914c60074512801914be073c426885114c2458452e41cf815e003c0e78a5d146e006452f8663155a1f3452b879d10ae29820e7c0af0132298c00e8a2522c229840e78a570f66255a0e7c01914be29843ce80af001e39f451b412b9fca115c30e82cb0a6d02be00e8a250032297c18783ec813302bc52b800f013228dc00c8a5f0cc623f46828a610f420e6a093c6310bf6075a04cca5d015e295c00e8a250032297c423809913f6049c4e4869113c601145088fd314c21eec4ab4127815e295c04c89fb003a289400c8a5f108e003c51b8669024e278c19184ea824f006452f800f146e19a400e8a25108e2ed2057c00f146e006452f865d0f3e00745128847015e3dc44f140af801e28dc00c8a5f0cba1e7c00e8a25108e2adc3e64099801e28dc00c8a5f0132198c00e8a250606211c0578bb513c502be0078a370032297c04c8663003a289418188fd001e28dc00c8a5f0132198c00e8a250606211c5308cad09d5026600c8a5f003a28944238a5d013229847e98a11008a2fac4f14099803a289400c8a5f0606211c0078a370032297c3ce88fd160a1f3a007c01d144a006452f809914b202bc4fd8303039e29740078a6300f61e2c530801914be23f4322884914ae10044e4400f80f61e2c530886900320074a0b851f024e217c7e596310bd615ec138872d0e56)))) (q (q (q (ReplayFast.packedGroup 6 0x20c53681b7000e003c3f180cf010629b48528e648147001c00787e3140e034403980a306d6033c003800f0fc6020c536844f0032001c00787e3213e27bc014872f010629b46ed8a890f2634b430e40d18032033c003800f0fc601cc014909f010629b43978a7715121c7c554864b0dfa1e3c7f2844d096e39c431540cf8032001c039909f0052575c1f580cf27160d8c00787e30e5e29dc544871f1552192c3c387b30f6a294c50380a301a241546a489b881a3001c039800f0fc6427c01495d707d6033c1b18833271605ac048813b01a201944f740d1856a05f477d40cf800e01cc00787e3213e00a439795d7010629b46ed81630212055c0898543046e09d47f484d1104e17a2041c601000e003c3f1909f00521c7c03995d707d6020c353890906c20da4716825902ae01543da84dd140e028c0b085ec8107001c039909f0052575c1f580831a5e24cc0418007213e00a406780732bae0fac1b0822f0d5607aa041c019019e020c0688007213e00a438f800f0fc62a2455480d30032001c84f80290e3e1cbc300869300e604765af90e881a7555451840d1800e427c039800f0fc608c4051c01901462a22067c0190c02001c00787e3213e00a43978a7715121c7c554864b0dfa09ca051c30305fa28c41c289ee8107028c067800700e6003c3f1909f00521cbc53b87352bae09b40418163022604247f482891f5e13442a980d109464c02041c00700e6427c01495d707d64e2c04187b30032001c00787e3213e00a43978a7715121c7c554864b2bae051c37e891501a6294a067c019000e01cc00787e3213e00a43978a771512575c8c9815f046e07a482a80cf1372588452940d3823a04ca051c019000e003c3f1909f00521cbc53b8a890e3e2aa432580732bae1e1c05186b3255e07ac1ae81e901a6059c0ac87cd107a42a487495910879034e00c8007213e01cc01495d707d61c7c00787e315120a3c0b580d302fa42a2069c019000e003c3f1909f00521cbc53b8a890e3e2aa432580d2851f001c84f909b005109b6003909f001e1f8c11841e9800e003c3f1909f00e607a4118c7b5140d07a600c81e9151107ae003909f005201ccaeb83eb06c604243d98055000e003c3f1909f00521cbc53b80d12602111421e40d18032001c00787e30c02427c014872f14ee2a2438f8aa90c961bf454e40a3800e427c01480732bae0fac3558361003212dc0148007001e1f8c84f872f14ee2a2438f8aa900e643a47f2928c805300a4068800700e6427c7a9945c8053001c03980290146016e357805b0d59034600c8007001e1f8c84f80730f6a281c051802915121abc356805b01a207a618182fd14622cf44f740d1800e07a484f800f0fc603445368161107507a600c80a30d5e001c03980290d5a016c11a800f0fc6427c3da8a0715120ec41f583d7002e28c425e84b306060a243d98a530f260b8457480b103d226e20b0c019107a003c3f18a89213e2ab442f8aa881a3001c84f87b30032001c00787e31512427c03980a30d5e00a4356805b045e1e4452980d10872134c14481610f620d8c7ee8a77027e024405890c301c6290a0b0c019000e028c35680d11f5e13cc00787e302c228c4544909f0f6a281c18181eb0d5d034600380a30d5a01cc3578235213e03441f5801709e61ed40b08019001e1f8c5188a89140e0c0c84f81eb8f0e1ec44158a7722de2aa49488aae83d3026c04840d18032001c00787e302c228c4544909f01a21ed450380a30f0e20ec41e86170c822bca0b0c0d10032001c00787e3213e01cc05186ad0d5e00a402d87b5140e2cf44f783d7151220ec3d8934f107a29dc1bc8aa881a3001c039909f01461abc11a945c8147001c00787e3213e034405140d38f0e1f32051c007213e1ed400c8007001e1f8c54480a32a3201cc503816103d2034c0f582fd061227bc8cf89b883d70064003800f0fc62a2484f8787162507a6003800f0fc6028c503816129b201ca0bbc8632981034e00c8007001e1f8c0518a07151254643c380d282c30064003800f0fc62a24a8c8073213e1e1c1eb80d394624a4457940a38032001c00787e314da2a24039909f0dae028c41e87b314a61ed450387b114ee034c5188303026e20dc0b0963114850586322878726f5034e0698d728147001c84f87b5000e427c3d88007001e1f8c5368019000e003c3f18a8914ee19145038d7300e6427c3c380d3014504de42f88c881a70f5c1c4876881472bcc51840298032001c00787e3151201cc84f8787001a08dc1f38b071bda123cad28a0709e60f5c51880a328b20fb456c813b0052034c53687b1067d034e0038073213e003c3f180d11331028e003800f0fc601cc84f8ded160e003411b95a5091e266405180d18f62376a051c4f3000e427c0398161026e43ec484808f90be17a2014c83d0bd1001e08a81e90052045c0038119046e023c35a8b87133240fc25f83e125d60fca047c11503d200a40038119046e028c2b6808f0d65028e08a81e90052045cad88aa901a6157c003811901a205dc051878f235e005c5488dde81a3045c088858301a1034e014811503d2001c08c811702220ca406980d19a9e0342069c029065204540f481172b622aa40518007023204442af878f02ee034435b86a50ae2450428290eb0fca066c56740d191b63dd402a801725da) (ReplayFast.packedGroup 6 0x7ec17980ef264a01c42cb8ec10a5e02a4223816f266e030a0fdc3b104de08740fd82488c6b1e3c3da86348fbb1ee43c745738ae6003a3eac6b7198915e62bc800e8f7b2cbc4ef413d8f6a1e3a08ac78f0f7604544f092e713ba1e44426848f063626846fc878f0faa4fac7db813d0b1f2ee44ef411593d227743c8884d25ce04542c787bd26d91f564f089dd0f2221343c7800f1afe1ed44f8413d8d1e374442f813c8f7b27ac83d80328b1f27a44ee831b13424b9c6fc878f05ea04549f587bb13c2163c4c389de8b1f07ec01b8d890a3e40040f985b709f6140ca95858f0ae61794098895a8f27461c22a8be90de51e464f7833f061e28c200cc0191ce50ce600c83388f1f006454b4201803208023c5c01912051e1e00c90ba81cf0064073476f8032219a265c019099500f600c803c8ed3006499a475b8032235a3acc0191d151d5e00c92d680570064015474b80323c223a1c01925a91d0600c92ee8e7f006494c47398032494a397c019258d1c7e00c88ae8d570064a8a46a7803242820fdc01903f51a9600c93c08d3700646df46998032472a34ac01925211a4e00c92088bab00648a4456b803248522a1c0192459138e00c8c0889bf00648f744d180324a3a259c0192541128e00c90de892b0064949448f8032488a226c0192401111600c91aa8873006487643f380323f0a1f8c0191d7d0fbe00c8db087db0064703434d80320d321f4c01910f10f9e00c89d287c7006448843b3803228ba1bcc01914f90d2600c8348868f00641a3434b80320d2a1b4c01914090d7600c8a82867f0064544433580322902194c01914a10c0e00c89ec85c700644db42d580321ef2158c0190d350a8e00c8a74851f00643494275803229aa136c0190d29057e00c869882b700645494137942a33dc509413384320cf401d40d183564cf2057c019249101d60579006809b0064068871f022a003c3da885f0f6604cc87a9209009a04dca6087b100ea056c5178a0b144e27d451182af0c8a09cc510851f29962a844e1944703a20b8a0adc71f01a21ed442f87b3026643d402681370f6201d4a60815f02b62874503830304da1fd428f94cb13a9056e0af884d02b5057e00c871f01a21ed442f87b3026643d402681370f6201d4a60826d2aea49220adc0190e3e03443da87b3026643d402687b100ea48240ad89fd0c8a1f349078a971bba2a820adc01910be530490483031de22bcc14986411a3e54ca03ac01910be53049048a7514ee27fc514913106063bc45ac957523a1013602681330e3e217c3d987b502b61ec41f5955714ee53c400c8a2913fe29d45ac807523a1056e02681330f6228a400c804d10be1ecc09987b523c21ec44ff8a7514ee057ca2e801702b62d6400c8a7522d647420afc019009a1ed43d88a7513fe0c0c00c804d0f6604cc53a913114ee0344904800724061adc5a987fd082e47442bd82a2809b0064099885f0f661ed4068862102be555c026826d0a3e09d45028a51145e286c9248efd051226da13ac71f01a21ed442f813302be555c026826d0a3e09d432086450f0629b450989fd144e0a0442683031bdd09d600c80d10f6a217c099815f2aae01349048275143a27cc505884d15e509d63da885f026601343d9828f04ea27e2147c0d10f6a217c09983b102be555c026826d0f660a3a151c51f10be17b42f1818128ba35cc8a3428f8a3e188414782af0546289c2ea8289154224ea151c2af0a3e188418182a10fea2ba44ea828913710a864268f34851f147c50389f5109a3cd426a822905131a3c881426d8f6609b213aca53144621341818f3484e7148c9bd8555125509b600c8115001e4824003827304da0064904953304ea3d845104275803254cc904827526f62ad45214275956a294a139c01904e6281c50289f513ee27e4a99884d292509ce08a800f04e654cc1818a271442288c23285230aaa2492139c019022a003c904800704db132c5288b7314d508a600c910f140a545c51741eb803228149328a5082bf217c2e185170bc61c7c09987b510be170c1f794f1214904ce42f87b102661ea441b800302be058487f896683d3379c3e841618a2e178a0afc01902be04cc3d887a90006145c38f885f106e034434c877b12b256ac6b9415f82661ec43d480030a2e20dc14e96231ae61b5cad5413390be1c7c9a794c11f0e0a5421481330d5a375c7168f9b0a65056600c8a5113da0fc4535413390be1c7ca60934f1f0e0a5421485c3022a3ebc0998d731c5a3e6c29b4133a3d2174c29740d18e3e045436880d10d5a217c09992f902b24d3ca6084fd0b8a47a47d78b7b1299056638f81330da21ec43d4883727dd04ce42f871f0da21ab4068811522de145c7d78133289a005c1f5929c8267217c38f86d101a245bc28b86ad022a147426194c104521002069c007100103463688cc8819f00643e68e6e81475464039408380323142039c01925c900a600c92091de1001e00395d9022a47fa003c007213e1ed400c80cf000e003c3f1909f00521cbc03995d707d6020c5368ddb0e3e2aa439b8a890f0e281c05180d106c60d840848157045e0154226861d037227541508f31107a10a485440d1800e003c3f180cf010629b42278007001e1f8c84f80290e5e020c5368ddb0c3a001c067800d213e00a403995d707d606f4003800f0fc6)) (q (ReplayFast.packedGroup 6 0x1a0cb09877d04fa09dc1b04413a0360de20deccc106d104368af8c9d0cd6278c3dc90e91c7e04341ea83d30e5207b4af984f519fe104c3bd410d8cd638fc6b189e3037a0d8c08691b093c7113c30b49d39c620da24e4cf0b065126de3388d7c935b2d2c194499b9952073a4c6cf4d06b9262e15387b506d125c6320866b12e126068cd82a292f70d9c47f819492e3386c151496b80d6065402c4963a0760da24b0c86d276d17262e485c7002d257e18882e292bb1f9c41248eb8a460ca238ad01b05451c4e2b892f3001d1a866878cd5270a15d22b3c30306d21e3c1538ba080831f9c38987150d42159c08080ff008122ce42f94c08f7b4bfc4e88669147d1ae62aa8b208b370de41ae86b904e907f61bc86bb06b904f63d8811583fa04f42cd89e5022a01344f5830303fa55544ee446daaaa27aa08ac30313ce166c4f286450f1607f44ee846d13de045455a446d8606166c4f281fd13ba11b4aaa892b13d5166e4f381fd13ba0c0c2cd804d0f7a47344f78115109a1e4ca9f89de8fbb17dc38788b28f7b4734247476b8ca24dea2cdc1fd13d6166c4f7830304de277485887b513b1166e42c95b721e63b845a0446d83fa04f21fdc6170c3a1a2449041fd8f6a0c0c1fd846d0f2207f43b589bd0f82277c328859a8ed70c0c1fd846d0f221dac0fe47919ba63d9c100446d93d611b44f5830304de172c395c66321ad0fee18183fb1ba607f439587b104dd1cae320906710c60c0c39585170f060a744de876b8ca6166e3d889e687f70f7ca2e906710c60c0c0c283fb13be166c28b85e912ee252410089bd0cd207f22cdd06707be51741fd89df060627ac331846d8f6611b40fe830308ea51741008dd310c60bfc14b962888db27840fe859b060611d4a2e8dd308da419c3de83fb8a2641aa0fec46d06061f4423683030f9a218c0fe89eb0f6627842ac855513420fec4ef41fd8f6613e44f085230e8e11b44348e010f6227a44f387ed03fa40bcaf0459b8e8e21a470089e90f623edc4f389171cc21dac4f285cb13c211b41818dd30402166c8338607173a319c21f89df08b600dc28984a48b3708041818dd3030a0bd443488630b36079223ac20110c60f7c14882fe88db123c48b878a85ff0bd46a38dd283872a7c1b482ff07cd06a619e842d027e03d206bca23076615648af851f134e129c01b8ddd095a11440ba90a500aa06048bc80a911da17940b3940701ae0a4c0e188ea82eb129c23a80370a3e513c14c899704ae06a43bf809f10ca1ca2061c78f12ba1e3c6fc87dd13ba0c544d380c305ea14ec0ba8a210d1e00dc253851f2002140c2368dcf2a5603dc852939c8c6b03dc2c1939c82eb1e3c3da89dd062a269c061878f0fba28a46fc81750aaa28cc6b087dd1452030c31a83f314661e4441e85550b0e2ff440c8f05287a289a3c8c52309f224ac1f946358ca21e420bac45b0f76129c7da8a22818718d40618a210fba28a40ba878e8f2316345e34175945a192c2c687bb178e288a061c9dd062a269c6fc878f0fba0bd431a817501861e424aec7bb14451e4601b81f3002e257422a879092bb144c25686890f231e443da8a328f2328a4513804b145905d64ee8315134e37e43ee845b0f223a7c09e81748f231f745148455144e10fc4ee8315134e37e401b845b18561e3c3dd8a230c6a28b42c6895d0a82409c51686b70d8a1e442cb90f3102628cc8728e51219e282a4aec7dd183e28a23d3c235065905d65198b25264905ce0ba817285f30be43d3441b8cee106a105c20b21e5135642684d4905f0f44417493d8ce224f202dc99900b500ce35d80328ba3013ca63455f8abe1742004c55f001115de2af92668017157c00544c38abe130a08fc55f023d003e2bb800e8ae315c400745758aea003a08cc119001d043e087800e8ad315a400744bb8976003a2c9c593001d15b62b6800e8217042c00741118222003a08bc117001d12d625a800e8b93172400745bb8b76003a2dbc5b7001d16d62da800e8b13162400745878b0e003a2c2c585001d160e2c1800e897f12fc00745c78b8e003a258c4b1001d1306260800e897312e4007484f909e1fcc0038abc92b71e941bd80d38fe6034a4abc7f3000e2fd24aac74702b509ce32382728b4b19542d247a78f4e3122134c7e904d1106e198898a8417082c658403f883600fa417c327105d127e3c5849e88a71fa4229493d8d1a263249dc7e9127924de1988b60926b21dca4e47a38f461f2a33cc0510cf124c61929428925b0144650492b90d62fca2cdc59b2a4524a68d9833e924b1a548b94911959a0252487c7df1819242e34192b28067212c0194907861e4d3202cd10500b1240e3f48fb891f321bc83240c18cfa0302475c67d20dd2396029950e91b719d447c47c190c21f0246bc8632be123561909542919f38b45ff428d87a60a32464c0532999230e98b85d4875f0ebc13a48af8b3e2d7220bc4170545221636e950090f32d9caa9402b809a00aa434d5930605172e2e5830290cf4cc41944851a2620a8a424d519067d211e92081ce90734f841514833a74e0cd2418d2b104e920b6934809490474744151480fa6da0252400d10b06f11fd67f7833e8fbf378c04a444995360da2137caa3060509264ae83e683f7112474f40c38f1e37e44ee8315134e1eec51181e1006e1f7417a87b526da) (ReplayFast.packedGroup 6 0x1a2c247830306f20cfc852829b0b061fb443b83e30d6e0ec41ee83d124da02540e785db1b22051c15482a30c821a0c2fb895d07ce18ac0e591850f3616b4295846a812f025c43b80410d6e30744b089050a0a0f6493684090822145c9d891fd0d5613fc2e7811e8a0b1adc7d380410f760de435b86ab120a05f452e82a30bee010419487b50a0a0252482c09710ee179a1adc8770f0a36442f0835a916716143bcc58900a91cb6255850320011c9e01d8d8100a91b0e834803b2962584a319c9050669176e28b88770d6e1c9c4a5877b0cd61aaa2d2c17d0e51141600c82a300820de43558793066a11945ce89050c6619041f381c7064a0a747b3803b0439025e04b8b3f0d550d6e9368428812f245c43b874700820de404b866b0d061a0415183e71b5e0cd4282806b07b20a54a2f82e30bb613e41ad85a50651176e020833f012e1a0433582a30d060f9c3dd8095028e0cd41bc85f7120a0ca2282c33510ee010435b945d0046025419485db002e145c2db85050b02366485286c19b361d022edc5bb1b321d0419381f2812f21dc02083790d6e1ee4151890d24da025c37e870d05de025414a88b2812f010435b8877121a49b41bc833f0f720a8c36086c3000e168c1f18779002e0a54a2f87850efa0b8c28f894f0ba6176c39683350606123c4b0917d22f610a404a81cf07ce0bd41b586550fba20944438097194d243628b85050ef51de6151887700d617142dd85c12b92584c04a83290ef20a6c19a8d99175e1d020b5c66b0d020a8c0b0cbfd0669047e43b811f02c249b208fc11f02d50bae43b851709fe38d48f5416b90ee05ac0b0801682d721dc0be842705d605aa08fc90d20a6005c08f85171c69243643b8a5702fa042c4864a5790ee005c28b8e3500aa30b42c093ad0ae1258643b80410d6e0f444b086ab067e1ed404a814714ae29f451b914f06c2044454180550536089c34280170a0a13fc2b84a8387a229f41b08a3710ee147452d80170b6e178a53ec37921d205441f387b90f76522c151832914eb0cd4535c5f71209054643b815094af1adc4b080410f6a02543558a5721d21ee43dd948b0546298e1948a61866a297e3a08d9884f70a5413d878094bb19ac7bb4a5b852a09dc3c04a5780821adc4b086ab14ae1ed404a83d105c60d8452e829d14b529761e88877084a0c9452dc9210f721eec30c82a306521a0429185a714b33f5419a4a5787a221dc18f838511a610940dd81b3052a08ec7954a5180160232520c8771b221e141f0915c8bd3145c2db85e8946f045c1b14a258696109a50dc30310ee0da410082fb0d060a741718d9107c23d9a449c5b70bc9219633595f29087161c5c44239a476005a0a3c1fd10ee08441bc83e30d6e1bf400c866b1eee1df43bd8147053614744488055024608e241dc68310ee0a740be8b751f2917fe34185fe901b446428e918a8fef20341f345ff92e20f9a2fec2fb05c510ee21d8e90811302e44c840418d6e28942fe8089008219ac71f89e3290a06cc0329122808302242fe8041144a1adc2ff84cb0fee06ec0d990a51cca1eaa3fbcba309460e341c78de08bff022435b8a25008217f41d98a1b0bfe073c5d187148ecf2ba419447158d4e0f9a2ffc2a307660da45d183e7038607442ff84f90f660ca4291876f0d47401c0558baf0b2a48da2ffc3690d360b7a044c3790d6e289402085fd1f4e0cfc1d98a1b066a0c0c3c785ff012a0da43d987b106520a8c64d83e70d0602222ffc369054e1adc1de8843177a066c71f87148bfb01041bc86b703fa0d7419f90f3012a1a6c3ad8f4c8083289402081fd122e0cfa020ca25008201441aac0532255010635b8a2500820d5430e82551b862d8a1aacccd10ee0da41aa82e31676252430e8303091e080427ac2a703362bc429a4355999a14d4049867f0606123c15382fb254a18720f6cad505450106512845710ee286c35b804103da0254210962311ae0d5400b86130e5a1df2210c87705360a54852805528ba060c2f3435590ee588c46b86a5002e305c2148e4d107507b60f682a3066a0da41bc881708420d5443b89490d060a7497c803b2c2609ec10c4421902e115c43b861308420a7497c890b2c2609f46aa442185460da41bc8355a9560f9a0f6c457089e21dc3358e3f1eee05f40f68599214a14b448591b1053654d46d7842d10ca0d2a0f6cf7702fa01ac43b85e70bda325cb038767053a13d40f6863e80830de45128457199a0cfc36086c3000e286c1b483e30d6e0dac87481cf0996108402085fd0bfe1a8c44983548843115c88c90e9039e21dc1bc84f90b0602542998dc31c7e0a8c8ba85a30842307428b8e8319aa15ca020c877066a0da435b8041012a290415187f70b7e5174194872d193628da3fbca4105460cd43fb82e30f660ca4523c52315a92906335930c8fef21dcaf696290a2e09543528c171075010622b8ccd067e446487481cf10ee0cd41b483e30d6e01042d185a706521fdc05885530f6e116c1518b8b1822140c51bd2f907cd1fde181887706d2415c70781c705ea080417d8683053a2f7c1714041878a1b04361895d19261fdc0204a258d6e2892517c3291ef60b8a50dc6b7143628963558fa70b35286e3c981fd164e0cfa508ccdd065104ce16782d303720d32033c29d0266019a502c69b196d27ee3418cec93db))) (q (q (ReplayFast.packedGroup 6 0x18220ec3691ba61e3c0c282ff2642102c416884500ae010c41988310cba27643d08201083a21bc8888297052233f428a87ca883b0da417f9321081620b4422800710420bfc20594bb105a10742d884758f6e219a20ec36905fe4c84205882d108a001c4ec8043106620c45038edd11e208040fb878f07ee211440f870b16aa1c1445c87610d8a19743d081730ea614241b883830ffd102e2058a0700ae32c2205c36905fe4c8402b88311ba627643c782f50fe60614431842707ae13ac1ba89f285ff015c1b48dd304021e3c17a8b1c811f12e42b8405786d227643d08dd304021e3c1b5805705fe280c33b89ff120e0614047882d0716001c503883f1e2e06141ce85a30d390e761b4883f17190e2e43b8b2d073e0e2c5b395cd0a3a4a148a395a30839023e6e9878f030a11d4a2e80030a2e25dc04742ff80ae010c3a3828f10660da4418865d13b21e843c787af094a2cb41ce838b2b9a1ec44f9882d08160bfc5e3886685ff1e3c43783691ba6061402182010aa242cc2f38511002e168c1488b8d05fd129602b80430e8e0a3c3d7836906d620c44ec87a110d9015e1b58369106227643d08057264212943c78b2d2b9a0da46e9878f0a5e0614437918088171fc43f5957a80af102c4ff83691ba61e3c10086e900ae193a374c2010f1e0a741b489d91ba60bd40038a07120e061443b949b0762000c416883f11ea4dd4410440b86d2374c3c781851062010c1b482010f1e0bd4374829103c6085c0cd8939217e00343d1879105fe102c99047a380de09f431f87b708f5102e3c787af0402010c41983690cba21bc2058a071e4e1b1437e860b0e9a12343d146e986d60da441889d90f421e3c374883d10de21dc0038a071a4e4c82374c3691ba608043c782f50dd21e4414e949b0762005c89b8169105a307447ac36911f238b4503877d107e4482374c0430dd222563db84488dd30da499087af008620cc374883090db001c6938a068f5f0da442287b114111ba632e956f13b11aae07c91330bcd145622480230bcd13ae1b489d90f4212960038a071096349a24ecf4d0671010e1b480431ba5076e347829d00de1454b00933a8087080401b83690f1e0bd40c2866f0d5603ec252851903ca010c504886305fe109c14b813f21d20eb2021c3690d56144c33784a5040200dc3c78bd5030a0bd440b804303b61edc06489ff002e0a4427541db902e010c1b4866f04021e3c17a84a50d5614640f28037030a03ec5ea81db093a52ec34481fb043606b4045449d806e2f540c2804902ce2cd20edc201006e0bd43c7818506d21aac28c80fb093a23d444a404384021e3c17a83690cde1294355851903ca144c01b8bd5030a076c00b80c900861fb48a681f48087080401b878f17aa0da4355851305ea061433784a50a3207940ed80170dd219f40ef84a9088e010a374c201006e1e3c5ea83690d560bd40c2866f094a14640f2886d03b700dc03581e303b60124a5d890501891aae6e9866f094a080401b878f17aa061417a87af105a1ba4355806b0522078c0ed8049085627fc062886f264e241623781fa8d5700dc5ea81850d56059c01180488d5700dc0c280fb0d5617ac43787ed10db07d471494ba8fdb061401b87b703be11c402180488dd300dc5ea86e913fe19f4aa584ab280e2cd23d7cdd30f1e11d4a2e906a8dd300dc0c280fb09d60a5c2a893270d12342c255821b095a01540d68437013515464378cfd0bd913ae10e842b0d1221bc99344a585ea080401b878f030a03ec5ea816500921edc4ff85510dd22c5c25584a50d5620b434485bd00464c9c5b5829110de460427546e984021e3c17a85190a26005c0018291105a2dac275c21d042a1a246e1932710de13aa355c03718c614b42524551840200dc17a878f030a2f540b280490f6e27fc23784730aa2031400b8b6b00060a448ab882d043a06b424e932710de17aa337cdd304021e3c3c893bb094e1ebc337464f90da0a747e386e916ce2cb44a945df8222003a2edc64f0c960f9a2e7c5831ccd166e077859b056a1e84593908b0baa2eca15ac2b5062609222cdcb270baa399c1bc835d012a0ca461785a70b0510463e5826f173210444d8452b882e2d4a282c329062a26aa208c315158226d21eed117150d0f6618a8aae84e30f841b1411f804611f429080172556154a020c6b70082047c2cd81fd067e43cc04a87b90f760a8c197837906ba0ca4593947d06690896032951b216a0894895416bab7e0eca08fc0410f761adc020809702d60f64138811f0546168c7d2833f06f253541d9427187b20de435b809702d60f747d282a3082220f442f8095003209c41f383290bee1e4c3194271812a0cfc1d986b713361a0c19483b304e207662b88ced03b21022208c3d90d6e010404b816b07ba3e9419f8411039e047c1d984ff80324fb2208cfa506f20a8c3da809507e600647e58329066a1194632864106521e4c4f183350caa0f9c6768d7f08110eee1dd8740881304642ba43dd8d6e3e9c35543d98f7201020b5c59700821ee40b5809707e6025402080190b060d6e3dd81cb9afe0ca20b5c7b50081051e2ef877c823f1ed404a409780821eec04b90a50536010408f945f0b2e1aac3c985990b061adc19487410a461ed404a85a702d60d6c12a8b08823f025c2cb86ab0f260cd402085990b2a) (ReplayFast.packedGroup 6 0x19043e387c305f620c42e5865d0cde20ca17dc9e319da245c04f89ef068214ca162c2c526420ae4247820100360bf409e89f113de20fc021878f05ea06141a082fb106600dc7c68e671062413436287b70e9a012428389a285f7006c17e82b9091e27bc09e89f1107e0d041629321000e12045b482fa868304f483989f085f7010c3c78185004e1794283874d0d8a41ec4188baf1cca14cc029809f045a102a162c2b900360bf409e89f113de20fc3c78d8d0f210ae601380430f1e061443785970a5e46043ed40278f1e0804021802710ee07ee3748109830a2f449b940bb88c21532031c0370d1e018c12b821e8087006c6e985fd0605009e01383ed00860e7c08482010f1e061417d80bb0f6e15aa0f2d279039d02ee37081fa804f0fb44168043073e042400d830310621e2c100878f06520ae4013883d0dd206140fd40278f1e04241f6882d0036010c3c5883106060e7c19482b9004e0d740f28b4f1a1202ea0f2c02710e102ee3c7810907da20b4100801b00861e2c4188303073e0ca415c80270e860a9c1f186b705ea1d8405d879b0a4a149c43f819f0c1102ee0fb873b058a1d8419483e30eb222342fa86df017607941d882e685731d0c19a83e30d6e001c2ea833f08e23b7466387ff0572182c221834088e30cfc003835d07c6108c2be857f1dba1ffc19d82b90c1611c430480bb10f511c61b884710e161c24ab5876088e3355c2468f7888470cfc00387fc87db010c100878f07da242443186e904890fb627c81090f660ca4291804300360c0c153878b0f1e216c8e783ed0eb23d621cfc04304021e3c17a839f006e061443186e905f61ecc70094010d550e7e100810900861e3c17a82fb1c02108c2b542fb830a0e7c37840278fce1fac3f48379039e2b2c013817f0b26026a084c04300361e3c10082f505fa04f408482fb209a108e3db8037030a3e34024936502ce108c71692f12801108e33e85e70bca00fc28c92f10df50bee02182010f1e0bec0c2839f90de1ba437a84dd0aa10bee700878e81370444a2c8145013613040074109821208043c7818510de1ba40fdccfd10de154449684dd00a9042600d82fd00864c842e5813d13e220cc8268845292611d207ac0371b0634a4500808b08e207ea021c201008603bc41940438212374ca5784810402006c08482fd05f60ce46e980430f1e0bd4990818501ea1bbc37685210aa103d60c2813d13e227bca44803313ce19c4895829704b234f4a5e842303be113c5b58165013e03d217dc1091ba61a24747410982120c0c00d82fb295e0b8a084c39f0e4a1754003835d105a006c18182fb05c6010c100878f05ea0614084801705221e8c21183b11e9a1d4c74783788f471c941cf85d5091e20b435b94df067d1d4e410881f0b461bf438182a30ce21edcaa581e3065200dc31f85a71db616242b84109873e0cfc39285d5091e20b435b94df0f1e080400d804306060bec1718725105a0d741cf85d5067e1e8c0c282f525e204247478055067252cc26e8d85185d04263c782f500360c0c17d82e3030a08040218725105a0e7c00385d5067e1e8c035810900461d4c894835082130ca43f983c5039e04241b147f390422d2c2d185890f5f042c2ba47a38d6e0f842cecbf7039d0e7e00d830305f60b8c02182010f1e0bd45a086ed073e1e8c437859d22220a4400b8ffd02ca3e3429047a38f1e1bb410082f503c91d4e0648d288e4b1e3c02186a500360c0c17d82e304020bd40c288630856233c148801728ba4ce2021c01b04021e3c021813d05fa0bec17185c310c658a4374c29704b2444202bcb7d0545010e4168057003608043c780431ba60bf49908845122e27bc24786891d1e0ce407780331066279c3db8b2f13c11a2602793708a2300dc34485131b0637c46af4043905a015c00d82010f1e0bd41ae830305f60b8c0c286e916823a3c2ea833f06720cbc81a804300aa52cc2888c628087014c14b80431b0d1ba600d830305f60b8c0278bae8c9f12fc2b84057803608043c782f5053a1a0c02b830305f624d4171405784021e3c14e82f5126a374a021c3b1078a108c87481ce80371e3c10082f506d2374c02b801b14060a74341804314122184491841d0dc61b9493e83df126a005a20ec861053a3fc46c88724874f12fc356404386d2010c503883f0402015c00d8a030f1e0a744ec8dd305ea241c43b851b02a20ec48748b030dfa4be435b8c728087205c100801b14061e3c14e836913b2374c17a8907030a0e2c28d401b80ae0da43c7801b1096245c503401b86d2010c419866313b21e8400d8a09178e1ecc433401b874e010c41983690cc6006c5038b030e0610744ff449d80aa04442ba441d80860da44ec87a1112a1f2a00dc78f074e015c00d849c874f015c3c7891706d2281c42580070762010c41986630e8e27643d0841d074e1f2a28ac8b309d712fc252c5b70ae10e9e1b48dd30f1e061402b804304020bd422487b3175e20b402992f121d209644db83a6883b0da46e9878f030a281c42583b1008620cc331874700ae27643d0820105ea168c5e388670f6620b45d7805325e243a412c824b13e626dc4ff8033067239b4205c5e50a4213cc23b86b085ff0e1c1c4912a80af010c419836913b21e846e9878f05ea015c17f9321081620b40c2841d0762109c43794bb112a)) (q (ReplayFast.packedGroup 6 0x168c77b85e682cf00fc0ed8027008608043c7833f030a0fb41c58f6681ff08043c7803f053a009c02180ff107a06147b383e107a60596a8e868481ff20b40ed8019054600fc3c78339004a0cd4013801b01fe286c13a40ff8fce191c67982d9103d00963c7803f00860bd4012403f83b600fc04a80ff008608043c788630f66326202bc7bf0f6e19f401b818505f63e3201fc20d00ae15ec01f85a303b6069c40b8043040203fc3c7856b0f6e0ca42d38f8d231e15d202bc1db034e0cfc1ae8841091e083478a8830807f076c0d3833f06ba2104003803f0f6e015a01fc1db034e205c021820101fe00dc3c782f5030a3e34024816502ce08242bd93390bca1464106856b0cfa00fc97887bf00a9083607f80ef0401082607f804304020bd43c781db034e0cfc1ae8841000e0824362827501ea015a104c1db034e0cfc1ae8841091e331a0ecccc1039d069e3c782010086009c07f886f07da57346cd8519165903fe013804304021e3c07f818510de0fb4ae68c54800b0ae425c9099001e15c40b1800482f338c40e74177845e4abc1f0856d0411050e25f83e081ff076c19a835d034e0764021878f03b603fc0c2883d034e0cd41ae802704020bd43d882a30c9a05dc0a186a5212a20dc27985ea828720f4213842b231a0a5c1488055161651740a18735243905de66f87b105460f5c7ef8177084e10aca2e86fd21d22e74ac885ef04ea088c106861c81ff069c0ed833f06ba009c021878f05ea03fc1eb817910621cbc3628263030a218c21582811a9605da131c1db06ba069c19a81d986721ec43d989c9054505e60d380ff0f1e076c19a835d004e010c10082f503b20a8c3268179067217dc37f8b9d19bd05e61eb8fdf02f20614431945d0856109c10690e92b2218720bcc1772bae05e4111cfdf07ae218ca2e842721d2564430b41779fbe0f5c0bb41d98f62069a07fc1a70f62076c19f8303039e069c27c8007066a0d7400d83e3004e0a8c32681d900821b1c36486bb01fe088c37e86af0442449a111c1cf06ea0a9c699912723e6088c13182d90786227474d8760868334cc316862b03aa11aa07fc64d020203fc08183710a8e1c1c699885d0bf2117c31541d983b61ce419f41a783b6123c19a835d00360c0c013804304021e3c41685d5034e1bf4197870305460d040ec8831067e0d7436287b7065211c417b859c86831d0c0ecc48d136e42920d3c5d5105a076c003835d0606009c021801b04021e3c17a81a7070619043a18341103e0cfc00383b1078a0f2c1e681cf16d20762246c533136e26220ecc57b030a0f8c26381d90afe0dc43b0852f09ce3abc2f24383834e17540ed833f000e0d7418183831d6220b42bd80430f1e06140ed833f000e009c00d820105ea21c440e881f1982168c0e7848d0a0e1792246c3b1098e0f8c0fb83f70a121232263c185098e43a4293d2f1175d14262bf874d08860102246c8810ea10e0e2ea882d03b60cfc247835d00360c0c41886c50e9a0cfc3628007066a0f8c28483410ffe0e0c1b88871103a223c40f4341867e001c75841a78baa076c19f848f000e0d740d3834118f620c21a0c82d0baa001c40e81db105a17542838303091e0cfc5f881cf00861e3c0c280270402168c2f2834108c242921a0c1db067e123c1a0835c834f076c00d8303091e0cfc41685d500861e3c003833506ba009c10082f5034e19343a1848d068114560d681df042d1236151833f17e2073c0038443091a207226ec1ad0953077c923448d8b4e11d63db8328834f2fc40e781f707ee1ff402086c504ea110c438881d0b5a16ac0d34461852e0e1c11793c8888706141cf83e108160e1c978440b830a22cc1d384b921d2026c02a43a7a6ae005c2dd8570873f12fc2e88514834f1ff4364805d117e069c3a8434191b20ce217bcf8313321ab425f84c109720f8400b90e912650b9e3858872858b278c676809f05ed0ae639883a683b70e7c23a82f50f1e080402182c506d62c7400d82fd027a0ae424789ef03b620cc99089f1107e2cba0edc01b05fa0b9c4ed8201073e0b141b580430f1e0bd401b867d0f6e06147c680f503b601248c783651272086c0ef87ed20aa111c25441db806e1edc9b2804881eb061407a40c1818201b40ed42e786820e7c3db804300360bf43c7818526420abc100813d13e20f1415c89ef107e123c1cf82f513c22cbc41980371f1a0124058816705ce071c59a43ed90de444440a829719f90e7e00d82fd027a0d041cf82b920990e7e021839f26e60e7c22b892e873f080400d82fd027a27c41a09321108a397c162836b004e1e3c14b81b704b60e7c19c822f20b10e7e00d82fd027a27c41a0932113ce00cc15c89ee86830804162836b05ea010c58e878e85f701240b381651a62015464c803f25e10b16100801b05fa04f44f8878f004e0b1437e8341115a4c844228e5d1c02001c4f782fb0f16349c418434180860b14100801b05fa04f44f883410cee41c43c7829d0dfa0bd40c2851b17a2567c6e5805486830bec418878b058a006c17e813d13e21e3c9908e5d108a38040038d2713dd0bee162820100360bf409e89f105f61a0c3388e5e85f70b1400d82fd040204f44f880270086278c676809f06820bec72f4341804e080416286fd115a1e3a17dc9b722450b1600d82fd004e010c100878f058a) (ReplayFast.packedGroup 6 0x14ca235c153033a11ac1a081530722285c72a819d0b3e0e0c27392bf1221139e3db831782a606742cf83830e8600740f084c682a7165c18b8cb1195a054c76044718c8a29ba10fc00f1a1e15d20a9c0ad043e054c4578055003a07842cb87e1164e101413f84710fd201643dd87e103c2007410f8b2704fe138e3db8e55257d016611594eb00b215da238c5970a5e22bc02a85b506a213cca7585711d8a447c66a438b88e20e2c5114153843e2c9c10f80ad02de1bac2cb81e1003a054c1a884bb04fd0d4638986a10a5d054e2cb80ad003a07845c48fd302a6139c27183510f0e1f4a279c22b29d6016419692ad0aee144c44944e383c200742cb8b8902a63f4c10f8405015a138c0b744e7875e1e7c0a544e3835e08ac02c959700de4e7c0ad891b0fa5087e2cb821e89af0fac005421f862e087a25dc4bb09c5087e10f87bb043e30d43a0881302a600740f08beb09ad138e5158a231efe28b225dc4bb149a293c6d98a0e8977169c5a58e93259e3dfc50c44a58976129226bc7430fa5131e3a087d288e31fa42d3875c871729344fc8233149d087e10f801d03c2401c3f0852f087e0e2c3a184e315e61f4c3cf89af0ab628e21c5cec1015a19ea10fc01d03c2163442b8a271cfa288200ec01d043e42441c58391033a202c238447781564fc2238c7b5012a30143dd832906ba1ee41518bd309721c4c299438b843e165c18bd51b25d1087e2cb8cad076600745f5821f0722073c1d1819d0716216418b438b87661e5404a4383833a0e4437684570cb614da10fc21f19620254197899b04ea32c404a832f06f20d74af783511a2e0f9a1a8ccb106420e0c94081ab059e025c8fa896b00160d4210fccb1012a0cbc1ae8041286a2c9c1f395f706690076656821f0b2e0074202838b08d70e841d1816e87174ba405682d3059e06ac1a6401d843e424442c869b012a165c5f5801d1d8202b49748acb07220674af5818706522d2c25c8712830f14bc5a18eab0d5a1edc3f29333030e11da10fc01d043e02548b0859721e632c442c95ef0aae067219ccefd0651087e1bc836907660ef45f5898c803b1684ade8095043e0dcc00e846a843f0de410f835d06d20ecc119c3bd1e99087e3718fa6843726a418d8a2083c332b4238859716de0e2c028805305ea0ce4119897f02de11c45f587b9225600ec147821f043607847d6447197d6165c1c5805104660ce417a8c35059a4ba40cd880112fe06e4238831b136a25e44d74471945a25e4513438b84660ce417a819d186a0b3c16680ad00aa06d44bf434190d619e218bc63b21e508ce19c82f507660d0411982e3062e0f9c1c1838b06721ed419c8341046620f433c875a8467165c2ee8c35046611ae5a1819c86830ce41a085dd186a095467e900686830ecc19c82f505c60c5c1f3838306820e2e0ce8055015a0b3a1a0c2f506720ecc171831707ce0e0c67e8341059a06ac5a1434186720e440e787b50681087e01d828f043d0d061d98095076e0d041c58328868302545a5834087db12d4032438b8f760ce21c1c3a127450d665a18054868302541d982f50b0e0d0405680ab05c60c5c1f38beb06ba0d440e78713076e3d341bc92e9097206721a8c0ad0b0e0e4429888431022025c02a84d70896456c2b843418b0e14ca19cccad0451070e0e18aa1076502ee2d780ba85f7006478282a285b706145e842d987a20614a86891317a20a6c39e9362858b0084b05950c856f1af42f880950f42182408287d10336275c2aa8559053a29144dd868f20410a463d0879b0c120adc3e642639b9253d2111c5331d06003c2ba84d322b5088637a821580aa33f4299813f1025083632086770f320f9a100c093194d076e223860c820302b49fa86711956115c227805500ca077c39140ff842a085c347803a812f43f4032404380b62b1201fc38505723e0c1f08a37002d009e08881a71bb20462012c01b0b06076c3c7803f05ea08040218b1d030a006c27c8f670716025c8749285004e41a419a8877105a009419480ff236e4be415188311e0a00640d384590bce16ec29c9313013d03fe3c7803f05ea08040218b1d030a006c27c8f670716001c1d88877105a1bf441285a31839025e43b8585231a17a41f0401b84021e3c01f829d03b6010c17a801b067e061458e8f67165a2c3c1c5401b83b6025c0e7801b007e076c013804304021e3c17a8b1d1ece286c1ac83e12b4e1d6200dc1db00360c0c15380250f4a1f8c508409783b60094194878f0402010c013801b06060a9c01f87a50fc6025c41685a70a460f146498825107a1bf446691b7115a4be419a82a30c8220c423285ef0c5e0b6c2a74097853a01344308923083a1a0c3ac8a10804b1ecc01282010f1e00fc14e801b03b6009c02182f5105a025c59f8007067e1edc1518185163a21dc7b3836b01fe20c410491fd0a3a145c87480d90b6a179c45985891b95036619a86470bde0c0c0e783b10a760a9c06c81030606073c88a83e30a864b0c080822106821ac438c84c30e7610bc45182dd017e415a081c103171d08267b38b1d053a56c43908e770b820f541a88553231646346e187d70ebe085a07fc18501fd069e26086ac82cf0f2c5b640ff8d060b1204bc7b7105a0ce43f381db007e1e3c04b801b0606010c151801901fe073c0b387a519820dd441e818522ea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19dc0ef863e80b33a0c1b3400980121ed4495805881d7148c86d40e9948a13dc537405980121eec02c40c381860c6c8f640718f1603ac55683af0f9d01662cb8009030e00745938ec10a5e1e2c223805901d2073c22683b3060609d4154836d027e02a404f8037065605bc0ee8071266d04fe181809305c60c345d040e9803a00240c380590b2e14bc2238ec1164e04fc07480a9013e05bc0ce87b925d22b2c11695eb152a06620cec1870b2e0024593801d00b20c1c09fc80f04fd03a600e80090fde03a43dc815b061e169c8dc40eb93d626d49aa8b9881d31fbc760801d1d0600242cb85750f721eb202cc5970a5e111c2288ec1164e4394409813f071602a404f87b9044608841a0805904ae094c28985b70ae2179421d80eb01d212ac98d826c827f14bc228813f1d06088a0c3c01d033a02541d98009030e073c1ae95bf0e0607020c3c32906ba02542cb81e10f720a8c2358bd3030d0786194835d012a0cd413a87b91f660a8a0e0c7b9054506760e080090b2e06747328ec1130614bc04f80a90c22184c21c912b0332092c409419d803a1d042c581e0830f0e542cb818706e6204c0ce81111681070618b8597003a3b0429780a9087e07041a88acb25d20e9412583a086a31d0c3c58445042b1f345e395368383165c18b852f1d563b04004801d2ac20d443dc82150f2e07042504215a8764af410a8d7f1446293c7198a4886a3165c18b852f2ac20024755801d09a2003c2d185b706824394404844b0f72131c3a1943b2646579ca9695e48683204c5cd832c862f1d0c00e878b11bd0c3e4f0850517690ace18780c2842b27844f889e91efe27aa0c6ce830a6505363a087ce80130534004414b86d2190c19483350e820b8c05c84f90a46328c3d882a2805b056c3e640098b2e00b40c6800910d6147c2f68181042900260c6802d0b2e052c29988af0a5e399c0548447013e0c5c48882b3001239541a043178b2e14cc2978447013e02a4457805507162b2c11686b30d5e569c26185b50f6e15d499991f6801300b42cb814b0a6606342978447013e02a445782b306a200241c842b380aa4394115805906c216d446284c50ae1052e0c6801d02960ecc1b4809506060acc8af80ef054632d41f342b38566052c13a801d06060ecc0c6802d0b2e3b041c58093039e0db42b342b382960d7404a869b062d052e0c6814b164e24420a5c18d005a00740128597164e052c1c1838b0b2e00747608b5d0a5e02a402a844725d2095404f8ce3176a19040ad82b30f0d0e2e1da8b5d0f2e439a1c1c18d164e007401289e508da27720a5c59702960c1e25d8350829700743c5818d004a165c7608b5d21ca052c3e7421596ce3e9a0c6c92b003a06341d9802d0d360254012836906820c1c0e78383003a165c1b98cfb0db239943f5821487070c0c0e7836d054e1e2c75b43078b2e0704299852f08d602a404f830708b106360168597003a0e2c299852f01520e0c9748acb031a33ec1d2824b0742399435995a7098614842da85e527be15d21d0ceab0d650e0e00e802507460e8472a838b142e0e0a1d0c597005a0074012846b0741138e2da84d087170074012838b074727c4522855d150d0e2e2cb802d07160e8c23587ef003a165c1b98cfb0db2399410acec1042a027c11686af0dfa3452268cead0ae106362cb92e921ca0634183c237060d131e25c853309433fa404f438b805a00742cb83a3071627c45228a8714aa1e84597438b88d60e2c1a8446b8a5e260c22b861121cd0e8e00e802507431e2c08dc7430f9900b62cb811b005a21ac090c51f1c3a0572016c11b003a165c09083b306d21a6c04a835d07420ca4760802d0fd20e0c09f81cf1c5e1edc15143a186060a9c63e82e28243046c00e85970242399c3c5920f07271edc0ad4391803a399c457802504fe1fa42718223a1ca08847808812827f3a0c111813f072630e40df4223a5d2516402781be8243046c00e80250b2e088c22a80ef0a721e2484587a10c8204848b342238f16047ea8f920f075e195c9aa411b9256165c00e811b0d3602541118ec1005a14bc3f483911cca115c1c183730db2047c10a43918a5e024c00e834904ea0e44409836b0acd0e461818369007600947d8800d29ae1edc151828f209251941f3434186ba0c5e7a6837884470074268411b8b2e0c5c08d8ec10a5e0d041b986d91cca115c09f8055023f092c35995a70985046e00e859706823b042978457023604fca9886410721046e2cb8341044600747608e83023e046c4094391804a483c3d0915913bd046e72a8a17003a165c1a082231cca3b0401d8349004a2d04a50811b07062ed44f8411ba6a61ef4500811a87071edc95f411f8b2e14bc22b8e652aba23143db88ff023d088e00e802504450d0600e878b0e86483a18bc01d004a00b4111c74103c32d443e9861b13d504d609f8135043e14da0cec575043e456a0c3c59721ca088c57b8e791d4a003a016c5971d8216d47418574803b061c00e8597107a42440ce9161195a00b425092b50c75067600e8beb0eb5061e00e8597107a0e0c313415386d228bc04a401d995a054c1d183a102de054c0ce8341062e1eec00e8153033a167c1d188590c7600b200ec15307460e840b7815308d630140ce86df0b3e0e0c1d18391003a07843a184c71d8257ac0c3435186a2) (ReplayFast.packedGroup 6 0x4c2c18263145a2a142c987b91282280a0d3c35f04c6004c14f86770b26160c2fa83170e520d2426881a70f6e35cc2ef84bf1db6005cb0c94d889a3002434982110f9e180c2da84d08c07001c55d85f991a228821a4c583062e1ca433b81750a3e11242db801703c60a4c92f8bdd0f720d2410e849b22b517d62c990b70b9a1ee472a902f1792160c2b88eab1aa117360ba851f0f7239545e484498b0617949568574853f0024349835f053e00240ba87b713723234529435f8012001c1318593089229b45348a2706be2aea2c3c3bd02e10d7e0048a6d04221adc4e582bb0c7a0d7a224c0090d260304131844889a3160c26840e581ca1a72224c0090b261a4c2e684030f9a197c30544038d6e084415d83938c7a3cd215dc71d0d5e19d428f85870efe37fc82541a78e3a0ae40d38f831332052c20442638026098c15d8a690f6e00242c185c914721a4c5e28a488577098c00987b7057601c217bc4c10d6901c600486930f9a01c432080570e850aee00482bb0d26167c3db85f90f9d0aee00485830d262a142e4829e855b1adc17b821084c7004c13180090d260302131c0090b061a4c2c680d78c7a1f32009c01314de035c0d0c7b7144e29242d3800914da1ee482889fc81af06840098a6914de035c074c7b71491035e004869301ae2f1451c40d7801229b40319617135d004e00480070342164c0098a870056035c1318a3281af035c7cf40dd9cfa291206bc009000e2a3401582110f721a4c07492c10b91004e00486030d261f342fa80130726293c2d387b9192a404a009c7b70012180c34987cd0cba1f3c2fa8013146a28842d39013077a1ee422440138012001c30186930f9e1f3432085f50342164c28f80d71576002400385f50b261a4c3e686410c0606843e780d706f61adc10886cd0d9618144e782811ad2100c59b8ac30576151c15680dd0025180e2fa81a100121a4c3e787cd0c82180c3a180570f6e01c202bc33d0f7e3e3401b80572a96031c07b80168c070024349859f0f6e17e600388770ffa1ffc2bd836b0b9225243a0459f8cee167a2fac0090bea28c400480070f6e294c2d387b90e0117d60048a8503421a4c3e687cf0cba290c267c063137215642b1429f9cfa290a0d0c0090b2617d45368a6f03420a7c57f8a26853f29a4266863d001229b43498602834300245348a6d12021a4c35b82110d3e1334320863d0b3a147c51381a10bf2133c4ab41a18012273c51389cb0d2608f40d0829f18c23e0c50945f9800e35a402345f58bea01f44eb45f58012164c34985f50bf213343c3865f0c7a180c305caff1385180e82d858c8bfb21dc9e380228bf3002449445f58012164c34985cd0f9a197c30187b7138e148c66c87b9137d173600486930fea1f322cec8770cea163428f8e752149164e00489ef13ca35942ce89e513d6133432e89df001227bc3db89e10b2605d628f8677006e05d4256845126e5172e2dd87ae8b931b3c2d288cc8b8b145c2d0c18308d9167e35b82110e3a22b22cec9e500fa26f22cbc09f0a71164e64789a0899b0024039424390ee0c9c0c2917b0bd207cc00b412f825e182426682431105163633a8021262200e439488db1a42162e14a80168b0f147c33a877a877f001c1df456d82b63cd2051c0090145159e3dc802481831e1c3e640638f72018c060455d9246107217bc71d05ed155e8348063853a0cf40314551800e310a1c0c381034a3b9a2a6c00718b1150e28b80028a33191447e45138f6a53a2013c1111ae6009a284c5b50a3e3f2c2f2857510ee4ab2279c51f1f9617b47c3802289cf00241b4833f11820eca263c57109821022236c38908d9131643b871d0cea147c6908fbf12b20a5402a88b3030638d42f4814a800f002400344bb85e210a2255d0cd0fa103a6012878b01d20252250c2e30e822b92208c41113d10f6e0be83db085511b61f0842888d7071c6fa41bd8e0606f20bfce2f039d029e199817f014e03ea22cc44f021d11162dc87ca88731ef43e64411862a26ca1dac5c9074901ee3f58e2f1bea383c15783c500f50e963278575022e005a1d1c5710aea017c95442498a1a0922004c597001221bcabc4061908a018456087cf1476050420840f5867a03d21cac5a7146902fe43f88a50ec202fc4b74391864246821c5c57714a10e0e52493e91afd0dce2dd945286db25944dd43519ace1c6a1a0d07513c90c5e08b85bb0ae90c3e4ff8a4b11ee2852183c3e70bb630da155c1c30f9909fe5578ba7139909b653c824b955e2a1a119cf7f065108860fb82b08417044402a41bf9eb6005a0a5c5bb002d00763ad8a2714ce29bc534823313f9002600e8009107a082c1da88f319f6088427c85971f460e9409d814b0bce06fc2e185c5001a43dc26195d70d69082e0a58221001220f400e859719623e8c105853908aa55845f683a50a3e04ec2f6414b801220f40a58395003a08842cb8cb11f46309c67d944b0749052e110824b0f661ed40a5424b803a088409e82b30f6609b412587b51fa6190c3a085cd288e3cea125c26d04421ecc00e813d0566056c321824a84db1ec4110424b8e822c52111c09317410886004892b0eb507867648a7281330aac04c41db94f24e345e141c18bde1fc4704418f831e000200dc4f90f6a006a0cec4c103b5061e25c800f004f009c08b95b0827f)) (q (ReplayFast.packedGroup 6 0xb400887c11486511c4b282631372294c0c28f670b7e150c2f54011801200ac1fb8747002604f40168645102e1a4c4ea92cd288e3bc442988e111c6222c458805900120fdc3a385550ab2290c00889b90406008411e90a4805b0024349802d02b620e43e6402d8012001c53b804d042200b45148851157500b63d4802d0f823d9c51d927b080e26c2016c009009a29c453b8105139900ae00480130d2600ac2ea802c8057002434980e907e6315c01540a1ab620ea2015c00901d20fcc050802b00261a4c4f38a7914521f343e7864124f6147c0ed8583040e16d42f2816d16f21eec9c642078b06147c5148417051216dc31a85e5271a05b45bc41db8012001c00980e907e61a4c0508a790f9a49ec3208a2913ce0dec1df87cf0e8e00ac0ed89430d3e1eec4ff938d054e0d420edc0090a3e29e41f98a4b082e169c01b828903b603dc6f88599273903a624289f1040e03a40158877288e0d7c52a80f1148a25944dd87bb12923d9c1788a09205e0dac1d88222890b081c32288fd014111fe8fe86850a3a0a7e11a8f62840f03a401580a1002629e441f800900261a4c3e6820701e249ea100cd730b32060c1c485fd20fd03a600480e90026028414f883f14f219144f88cdb005621dc349847f148a25944dd87bb12923d9c1788a0906d60ec450f92a70162080488e447f880610c621f91c285e321dc17844038a3e2334618849281d3004c050829f107e29e43228a8101d227c21afc5590aaa26ec2ab8a4485e3252416d90e8856f002428f88cd20d2155c24985390a062eb44b6847e853f00243498c570012001c0098a7114f200ac14e887701421a4c3e6864124f6348437e881d0b4632f47e542078012004c34987cd0f9e49ec2ab84168143002401582070baa0fcc0508009053e03c4521801314ee20f44f7800912ca26e43dd89491ece281c1b583b1054e088e95380b10446447214fc009002629dc529944704c700242ac85551372155c52140a1801229fc0098a8d24a2081c1f985d5107a29dc32289ef00561a4c050826306920a7c004943f056d0a7e178845b053e002432287dd1486147c83484930d6e0b7621f90c8853f002429d864510fa17bc48a85a9118e0a7c521896508be26e43dd894905b63d9c503836b21d20ec416e8a1d010a329a1a4c5830b6a30747e587bb07450bc600380090b5a20941e682b78f76281a14fc48120d210c462742638012116c0098a770bde191434993010a3e41a43ea8492840f00240098a770237191403940f190ee13cc87f906880e3233498895b08057002400990cd00e2046c078802b107a17541f9883f14f2275c2f79447040e295413181251b5e29144b289bb17ca282448784891911098e37e8af90f762822103c5550ab229144dd851f2776008485286d70b021bf4ad88af902d20b1450441fb82be069e43b95b10ef61df428b858a81e303c4038412590ee04920d0c5a31f95046e038801301e200a441f8a81020a275a014c009005103c600990cd11fa27c2038c009002643344f78a7713aa2a342f7802b107a17541f98071034228740789447020e290c08d8a07214e1214608410789e642942ca86d70536041c1788f952b6103c6004883d14ee17bc4ea8a53288e03c450382a72c09068600489d519d6511c50380f10f76294a092c4f321fe041a08dc0091b5e290c5f2953a820f147cb1984f281e300242aa8559148626e403ed3bb00420b14852926d0dae0a6c4144071801200ac1f985d5107a004c0048a7f151a29dc4ea90cd1e8e281c3dd8009000e29fc5468a771e8e281c9288a530142511c98085590a8226e441283b1058900ae004802900270024009802b14da20fc3d88a6e8057002403880130d261ec42ea83f30e3a01f4466802b107e1edc52184f714a501f600480130f6217541f9883d01ba01f441f89d7148a1ae47cf407d80261ec400489d5107a17541f980dd0f6e002452186b914a501c63d88009002620f42ea83f300e220fc4f8807d053a03c432e8107148903c654087b701d30adc52a407d9502275c3ef8ac680e3002400983f30baa2a34465807d0f72281c038865d0f8a290c3db85c900c6294c2c18f7b137101c600480130baa0fcc4f7883d00e22c540748a430ab607ec4dc40e98012133a038c00920d201c203ec00913de004c1f985d50d264b343fa807d0c11037633a851f0b1a1674852825904a61e0c394817d01e101f600486b70b3a01c65218b150aaa158a009c7b1002501663d98a52803b002403e89d480270024009801d024a2a3200ec0dd01d2004c3a3801d00e21334320872f00b2284c08d81a080b300240ce8583062e1344877890916be0914299895104b208bc129825700b212fc4cb41a1834e2fdc2c9411b8b061adc3a484d10f724d2a038c1a71aca004a00ec013034e03746b287b700261d1c03887b9003903a600480130e8e1a4c08d800900261a4c55581a100121a4c00981a71556037433e8057135e585c07441a78012004c5568a6c82eb169c6d340dd8012004c349871f0f99004e00481a714de1a4c06e8009034e2a1c54687b714aa004c0ba8206802700240098583034e29bc5438a8d0b26275c2c68a3308063bb20d3c01304c60d7c0d38a69001229b4349829f14721f3c2aa80e8853f0d242e641a7834e0a7a268c31705730ae47e8429f8012) (ReplayFast.packedGroup 6 0x44194852305e241a452c82e282c30cfc36586cd0d6e0a8c1f1857b0ff615fc2a3816107ce068c2178099057910be217854d0be60cd22a6c8771f96147c36793110042373c0c195b1007230ac8f541618652148c2d382f120d21d040b044b38b4e0cfc1f181cf0966433c2bf8b4b0e2e221a096c01104ea0cfc18185830286073c1ba86cb0d9a186c3528303039e0f8c096888289f7004404a84fb0bfa004413a87590c361edc18183e306f20a8c0b680190de215347fb85ad0e761eec1b482a71a6614a428944fb8022025427d85fd8f6e15aa27dc4fb00220c0c39e87b70c3609d4391833f07020a8c3dd836904c6073c19f83e30af615f42bf85fd0e920b8a2fec87705b6307487485fc89f71edc008833f04ea1b141ae873d0d961b3435b830309f612cc3dd836910ee041c1518275067e0f8c30d870b01a60dac2fe874905c60bc460e962902be0a6c52047498676001c15385ef0e9512ce259833e89f709d415185ef067e1b141ae86cb0d9a0f8c30d87fb0afe01cc3a481cf0f760da4153800710ea0f9c17882e30a26158427d80b50ec11d2e05a86f10e091d262f786f10a9a221c3b085ad176d1cf63db816c8e7325141f347358a46144a398c84f06b91cbe020858c8e5b2b1c1f343cb91221c141e584d08e4b0c0c391cbf7067d1c6e66086231be918263dd836888d7305430486070a8e067c22085290132144a0b3c46b06d1001e00381668847001c5084291800e0a42081c0070205036600380d880130024211439d800e0e72104c00904111c2e0038d688e130024a674707801244fa0acc00702b1020e00480828bb300242ec439b800e0e6a380c00719ad1bee00388708df300249c440e78012039a0e2c00703891bde0038b828deb00249804173800e05ca378c0071ead1bbe00490ae8ddb0024a5446eb800e341a143c007050d1ba600494e28dc700243ab46e18012469236fc00926491b66004874a8d930024a4946bd801221a235dc00920491ae600495448d67001c68a46b180123432355c00924f91a960038c688d430024846469580122142349c007257d1a2600493fa8cfb0024424467b801252ea337c009209919b600488388cbf0024492465b80124df2327c0091185190e00393228c77002434a463580122c7a316c0092471189e00492508c37002434945d5801217522b5c0090ad5185e00492728c2300247a5460d8012477a305c00925a1123e004848e8c0b00243fa43f380120fca301c0071fd517d60038b7c84bf001c12f45df800e3ac22e6c00719e9171e0038edc8b53001c5a74591800e3b3a2c6c007157515960048bac8ac7001c6894543800e3422289c0070f3513ee0038b8089ef002437b44f3800e2072268c007103d0fa600483e8899f001c2b2449f801229fa249c007104912260048a06867f002419f4485801228c223fc00913dd101e00489b887f3002454243ad801229da1d5c00915190ea60048a42874b0024529438380120eb21afc00907550d5e00486f886a3002437d429f801229b2131c0070ff908c600387fe8447001c40242078012275208dc009143900ae08d802707c2171c01540738d9a247a008c0090d26004c0088a6d14ca01cc7998a68820b160c10183a509720a7a039c009000e0044039804d0026336c28984f90d26041466e8a48820b1ecc039c009000e00440828a4900e629b4537883f0026299434988fd093e1f3ca9983af0a3e129c01b828908b601b428084fb0406169c2918d9f0a9e2b6c05891788407160c2b841058012001c0088a6d00e6289c537883f002629944f288fd0f7627f41de893f0c46207a039c009002229b4537883f00260414039838300120044537801314ca29b447e90cd2a66076e83490ff00e101ce0048877002229b4537883f0026299403993e914ce23f4866953320d2406c7fb83b10b461eec7e5963127fe38b499f4073802600445328073219a03c4a99418790ee11fa082c009002229b4537883f002629940b68a49020a4334a998557191e26ba0a1c0270236050c007416d90ee0d2208dc02d004e2bb2039c009002201ca082c00900e729b4537883f00e50166004811a805b161436a8186805712fc2bc40118012004c349802b027a00b43228011240e00ac3d9800902da016401588630022004c09e802d0c8a1a4ca2387cd1096293c9aa8555020a28fa0b6c00900b20044009802b027a00b42f786450d263b2442589d103461ed450182a70f321fe45614059801200ac0088013027a00b434980590f660024431864514a64dec52194470ab226e4082c7b5193101660048a8513aa4b3402c40e980120a9c118405980121ed45568a0703a21642008c009002600ac09e802d0d2601340088059042203a43d985ef0c8a511c3e6884d144617e42ac851f0d1e181c4d38289087e34ea074c04d005221343b481051385016600480110056004c09e802d0d2601643d9800910be294ca2385550ab2290c4dc851f0d1e00dca65872d0cd9016600489d51462191409e8ea70f6a281c82483f9287100460158013027a00443d980590f8200b4a238741030a0cf47b383570006517428b906a80b300240268211005a1a4c3d9940b288e217c2f786450aaa156402c83d70f3227144cf89671e52008202cc4f90a4617bc3229507000e17bc66b4011801200ac42f8013027a))) (q (q (ReplayFast.packedGroup 6 0xc0c05a8274823b0c5c01384eb037d02ce00882a304ea0c0c01787470f7602ca05acb0106f102ce1f983b3012a0cfc1f183690d36139c1538007127e03b45de81d3034a02cc29488bd050a3d42059c583128101de15483b7176e3d442688bbd077e13c413081a3034a2b72017c011012a0c0c13a8077107a175401780b30f6e0ca405a81cf023a0da40c380dd1b5e08240c282db031a43a4027829b119210a47ca83e10e52145c34287830d6e35cc3ac820c84130ca40eac5230b4e12820c6d0a5030a0b6c874805522f2463c2d94187854e073c291861b085e1d64289411d8f7202ca05fc3d1030a0b6c19394e6816b00443db8329060609d419f87b906d21ce4031c01106063cfc171806300cd02ce008830304ea0cfc05a83790e5a004404a8275054601dc2ea802f107a0c0c30d829d01660ca42d38523030e073c05f82f106d20b8c1e883251faa109408e8334830f0044194852304ea0a8c2f783030c361c02059c011012a02d400c8379008209d415185ef00ee1754017883d06060cfc1f1861b0166073c17882e30f760da41538187214a166411e818d066a3464235418d853a147c834868f10f24d0c1d883e105be16f40e3840f042d061e5e583e100220a741bc8275067e061c01181d5031a4d0c473835683ab147460d418d85e2061c01185ed14b609ec081829d083203fc0cd8c32830f2f2c2f385e3030605f428e8fab002d0566178829d119a41a43478fcb1816008c1f0827702063e2c8744103831a0d9205fc2a70aa102ce00882750bde186c0598dbd080502ce008833f0606308c154853b04ea0f8c30d83350fba117c3dd8369078a02cc6999175020616b405f40d99f96168c8ba8608816b004413a82a3012a01dc2ea802f067e20f418180b507ce03644a281cf02b20da41e88187025a3ca425d4187867e0f9c4a281cf1b5e0b6453141598bde21d43fc8798825b147c367931100423f2c0c180390abe14046b98db50a99036641e80d9039e0804083815f034e05f42e083d50976179a06cc3e704ea0cfc1ba82f90c1102d600882a3012a01dc2ea802f107a0cfc14e80b50652169c06c82bd1ae6060c1c4842d08520c940ac839c81b300bc00883290a4609d42f783030c361c040e740b580ee175414e883d016a080406a83e1030e56c4b1584bb1ec9035603787210d0902d600880770baa03c419a829d05460254017883d060609d419f83e30c36073c1ba87bb06d202cc17182db067a44447b380d504124a1471680d8816737d40ea85ef222a0aa405a80b30ec211043038d1900e5035600881cf067e0c0c1b48e0f01620dd4078829d054609d40c282db067a30747b381a9041216f46b980d8805f20f4008830304ea0cfc017837901aa1cb4091c0110e7a0ca42c18303053a19dc3dc85c906d2019c0e783170e523ddc6ac878306ae145c12683e11e4e005a033c2a70cee0a741e282df05c22ba40e380b105c6019c16d91111b86447206ac011005e01041818275054604b4017801100321cf42c180d482131cf42c186cf1f9641a415b81830b6e114402a83e12685035600882a306521d6402082750c36181c5ce843f056e0cd2017c583107a00441818275067e1cf407e84eb0652073c01782a30e721c7400886770f7225641b48f3f021100be0088303039e0ca441e82750bde035414583e700e200bc19a86d708ca3c143178819038e02641b48fcd0213042417140d5802209d419f8303039e1adc39c802f802209d42f78303065211a4154883d07c60a74038833508ca3c1431786fd103620640e391fd0a0e02641b48e0f1f9a02f405882e308822f54017849081330a74192926d2a1a03fc179842507b6035485f407787ee004404a830304ea0cfc27d8329013201041bc838100ee0d741978c2f0b521d3c2d8825f0e0a22e4710817280ef00441818275067e0de409185a71afe1bf400c828700ee073a091c87700220c0c13a833f06f201042c181230e4a073c18b872900ef01dc39641a187a20d8203bc87700220c0c178829d0cee1ee48db82e31ab20da41ab8ca521d209341d88f2700ed048e1bc82a305f63fdc0d083348133004427d8329012a0c0c04c856b0246058419f827506ba1b141c083e30c361ee41b480090afa15fc1b881e59afe150c17341618b060c5c27590ef002e0f84a6c412380220cfc13a8303012a13ec04c81e506b902660088329060609d430d80990e3a048c2d38161050e073ca7890a5085e0f9c3dc8369054e068c62282c1087e024c29c442f8e3a21dc14e8677236e1e0c2e28d72850f324c0b3c7b906d1058638e8275067e186c35b859f0b3a0f9c0d18945039e53c435690a51d561ee41b482a715e214da091c011060609d419f84c501fa073c1ba81231dce066c0d183e70cee1ee40b38066824709d419f859f0e7102660088303067e186c04c8723039e03f4091857d04c5048e008827506060a8c04c8123025b0a2c1f3412380220ca413a830310ee0a8c04c8723039e03f42d3833f07020f8c178829d057a0b8c6b9812303060e243a4842d064a0da207ec58302850266008827505461d1c19483f706060cfc30d86b70d9a1b2c09685a70a4612cc0b082bd07ce068c04c828724c60da41b580fd099d02661f381a3067e0f8c153836907a212ec21780990e16151a25dc877214a0a6c1c384ba857b) (ReplayFast.packedGroup 6 0x40340b342718216073c02f810b012a09c417187b706523cfc0b3427180be06c4031410b80c6017c247810b0f6e064c1f9828a8473078ca5341a590ee16241c485e90471064e43b87b7193a160c0c981a50f7243a418b83e10e52005c4a3829506961092085c05f00c609ec1d5828914aa042c1f98c8f036226ea085c27b0512295450f806300be19ac247827104ee26ec2ac915f148a503c4eb87b9141202e47b981c70216168c2dd8de908b657ca13bc06304ee017a13dc28900be09ec1f98063091e0a2e0d8814d22be018a0d8cc9d0b0652bc2998e3f268e02a40d842898f6e017a13dc27b0f6e046c1d280630326101c3dc8f3f0911042e2c18877193a242c0c185e9053a19ac09a85750ae210a4085843b2c31064e2c1915f10ee19ac0c28c1d295e39949a385e90b7638fc23d81932be509ee41f87b700c6123c8af814d04ef160c43b866b183a52bc2dd8f7684e319ac36986d128c23e8471f42618b0e27fa121c51f0511085e43b8683053a0f6c0844159891e2a3a038c0710bcd04e623f89e70247277c072c65111f9017e031848f02460fcc02f833f0d3204e40728041046104e619f83b30606160c0e782a91c723c4202fc12307e6018c3c9848f042e017c0d1411d8ca619444e240e580be047416a405f8b061e4c3dd85330b6a08340ac857102722ebc02f953501ca154a10bc58307e61e4c0c7814d041b160c3dd85b50745063ea5789fb268d061e81782be82731bcc09c907e82b3160c2da93470745048e2c180630f2605b443b818f030e073c04a82a3066a0ca4232812307ce195461183790da213ac0ac8c1d268e16ec9ed41598da20f9c3c983350b060b8c3a08ce9087e14dc30e8e8312420dcc2ba412390ee160c091815906d20de48ba8f3f0b463074171418780c605b43c9848f030e0eb41d4876b0749061e031816d0f26123c0c3883f03cf29e4522876b14a9063e2c18143031e079a0c3c16d00c61e4c24781870345079e3c98daf02da0b5443b81a50b060c5c00b82950b42090c1e888770de606fc28e845714b6490c29b41bfa1d20154113832c834b160c28b85b71c6a15c437984b105d5068e3e687cf092e208c2aa861e830f05b42c18063091e061c3e7418f853a054443b90e913da1bcc0c185e908d9061e34187930e82061c732912b295e54d41dd418790ee1d04acf894882b31a0c0a885830212172c4854123853a1a0c0a885830f260c94091818503061c9a091c8770bd249b421541098da2069a078c48f0f9d03660138579097e09c205eca0b142a47944e040b58d6e1bda048cbe9294901de38d89f680e315ec35240638022018c02683030eb2262c27c848f0a261ecc4754063805e004404a830304ea186c0388077107a0fcc04187b900c60da40e782a7085e1edc3ac8423024501de038802f00220254181833f01221a643dc833f04ea02541d9874700ee073c1b480bd0e5d02460088275067e186c43b80830b3e1ee41b48063039e10bc17887b702460b8c1948263017215ec7bc85c90e81018e00887b906d221dc0318474810721dc1f380dd0cc20cd2038c02f0c82004404a830304ea186c15185ef0c8e192419a83e700e220f41f988cd20d2155c171808306d20a9c04881cf03b60424ae480b5084642941268e2d26860f8488f8ec506cd02d614e851f02b2178c605855e81230c0c15390690d6e233437e833f06ea0f142498ae90b460ca47e580f10af6322c1bc4083a0d21adc466829d00220c0c19f861b064a02cc1ed81cf2b620dd41bc80830af6322a041c0110166073c4668325053a0f6cad8837901b2302c03fd01d013101c600882a3005e0254181807f06d201c41d9869b127e188c26840718022025401782a300fe0da438d81cf04ea191c19a864907ce186c43b88cd20d21bf4038837909e6406c2d183b1268658c2038d0690d6e0cfc038857b04c501fe008802f04ea0a8c32383350c920f9c04a8303067e186c03f81cf01661a64041833f0d320ecc181809507ce01fc0e787bb02260574048858c816721dc834829d064a0f445af86aa80ff147c3a3833f06ea01dc1d98877119a41a419286fd09e613442d183b1119e178a017c011060609d419f802f07661cc401783f300220cfc34c83b3012a0c0c13a83e30c361d1c03b81cf0166188405a83690d36139c153893f00fe2ef40cf8085017a01043ac860719b210cc0c740bd867e01fc049871d29e2448a05ac7b90167004401783b3012a0c0c13a833f07c60a8c2f780b3065202d41b4869b054e03b42928469017902d60088095005e0fcc1f1833f04ea0c0c1d986990e8e01dc05a80b306520a8c0e7861b023a169c2c680d30afe061a089c33f0af6034a048c51f023a1adc0d1806d07ca268c37c8539088e11442618fe9022602420d1c68f0a3e1adcad889990efe0a64071418780e6114a050c0a107ca031c0bd91510d76058c02d87630bc90286ad880a1002e1ab40c38eab2905061ea7881e682bb147c3478037051203dc6f8939c82770ca408e80950b4e0fcc09d90a50db21b5c11786fd0d5d04ee194811d0a46169c151833f030e0b8c52c851f02ba17b4098813b207a0d8a0c3c187034a02840d141a587ca031c0bd91510bce058c35d41a3ab62005c28b85ed0bc6060427e8dd6830f147c2538fcb0a020a2208ec583023902d6008833f0766)) (q (ReplayFast.packedGroup 6 0x16640c1923b0196005c3b98e350b46140443287b9032e0d841d88109021601dc1718329187e0da2085ca55141230fc4dd407780ee20fc23f82a70911042624787cf135a0252063c09100c6007c8af805b00be01c43a087b9018e054c081d02f091e033441f80f9948a275c076d40f137503361d5861100ed031e02d805f091e1f3c04a81cf065223dc1b4409180c6007c02d805f0e5221dc64e866b053a242c8db87830b32060c28b855f20fd019e0e7832900ce0da203bc83f074a101c574848880e31ca443b866b175e52bc92a405b8f6e007e02f8063003e01c41818095054602441f983b3019201dc1d9833f06060254194852301da0da42d386d10f260cd40668a5f07ca0fcc0bd80c722a21aec02d86fd0db103361948793066a1b4482181092b62005c85289990d5a12f41dd8d9880ef0a8c19f87bb06d232d44a0807707cd0326397833e8123017c038809106520254151801f00c61e4c19a8a5f017f1e4c17880f91b5e02fa048c063003e1e4c43b8071012a03ac0918379019202442ff860881930bfc07588770a662f2c297801707c2115c14a91d70b4235ec081407180c6123c03880cd0216032209cc28b075503261f987cf0e8203240d141298d02147c12184a7006e0cac2818d0b2a5601540c08510819b01c41f9848f019a29e40858192819b042c09c810b019a04a41d68a3b02b322844e64129819a042c03883f3091e047475341238da256c40848999224644ac20094a0821356c4a7840cd821601c41f9848f021228ec06689b10ab61f3a084c10b00e20fcc2478271019a1eec0798fff13ee0ef449f88fd0c46361a079c9a712ca2882066c0630193063c03bc5950b32242a038c063091e03340388a5514f21e4c3b58a4480e3007c07580cd00c6007c3c98a79148a27c4038807705fe429414d80c906d90336079801f00be018c247810b019a0a2c41f81091076068a05fc17d10ee02fc16d89730319042602f810b019a0a2c00f806301f21d040ac40f990ee02fc178818505b636bc874818d24761b9c14d8165002d033600f80cd01d717040be887717a2179cb058f94819b042c00f8063019a0eb41d4807105fe01dc852829b019209da066c10b003e21dc031807100ee398c04840cb885a10a41e8834a819321dc0c2851b247610a400b802323c501de17f8877179614cc00b83e1052a475c21287bb069501c617f88770d060bc40488bcb0a660f847418362803f017c3a38071067e0c0c04a82a3039e0aa41ba801f07e60ecc65483b7177a1c641fe8b4b047e24ec19488b9050a1eec353401f80e2073c18182a90546025400f805f00c621dc0be810b066a01dc19485a70a4611946cc854f0e8202c45e880cd053a06a44854077855217040be8877054602543dd8bd10bce0da42cc889712160f9a038c063091e01c41f9807714f21f343288793148901de03883f3091e01dc1d6810b04e101de07580cb00e20fcc02f80630c02123c54788fd021601dc3dd82b7104501de1f9807704c228a203bc07711f901c600f806d00c6123c0388a7913e21e4c522865112ca1f444dd855514aa170406487bb295e154c504847d171613d43c6407180e203ca072c17d10ee147c07240f388fe03ae4f380630f26048a038c01f00be018c24780cb02fa21dc3c98071075a0ea407583a50b822f443dd85e7091216644858ceb040d01c63c9806d107e2a3c47e80710346208c3a08f670ca21c6c93689f680e30dd40be88770b8201c2072c5c10bd5032e08d80630f26039200fc05f003e0cfc1f18303012a073c154837501960fcc1d983b71d26240c6548f11177a2de41fe823f025213c419d857d0a1503361f38daf01f20c9c44b83688197123c0318303067e0dd4065857b019a010411140cd8b321bcc85288772b62160428b932f002d032e0d8833e803f017c085801f07560eb41d480eb074a123c03181870216007c23f827b07e620f41d483ad01221a0c6d78683040e046c1d5827717ca031667584888123429414d85990de604243c2877d1b22584c04885e1203a09f401d87bb08564f9c10c834a803f042c24780c5003e27c2062c10b030e018c24781e714f20334522865105423cd43e88965146620f42aa89bb030a295485294af053602443418daf13ae032ca9e8a0901622b9c07983b10a5a4f9c30e4091a14a0244a9a89e30f0a364406285d31716154a0f3c10b03ce061a144ca150ca228320f3c83f0af6142c07240778ca201da072ca1501ca28320c3c05f091e042c0c381e705120a2e1d683a501d60ea2144c83f05122a3c41188fd05160ade2fc8e930ca20e52145c74110ee1b0428b855f18390a2650a8a0f01d628320c3c10b030e04e44f84193aa7e29120c3c19307e6042c247818704f70eb4138d53f0751061e0c990b7091e14cc04987bb030d064e085848f032627c423f801f93ce007c4ef4193891e064c1d58a1f03630dd471e41938216017c0318193075a0ea443b852f1cca2f2c22b84c30362127c138827792ca101a138c3ad0f76063c2448f47040d064e085883f10ee018c299852f17962e2c00b8295032609c45fb8bb50d6e19043be86fd04fa13cc7cd85a311d2154a138ca15134a259450641b1802e1b449ab4193a95e2ebc9a38e632a69042e3c9806280bf018c02f810b0606025413887b7032606c419483b305c6) (ReplayFast.packedGroup 6 0x26a031c00113d629cc247807d00c600943da800100c600944f58315136a01fc0278a4f0aaa28fc3df818511da143c7c6803714e629a42478a87014207044b4808b8a46169c058854f0736116c0458c2b00164d8a050c001150e27ac0318315136a0614012807f009e293c2aa8a3f11da024c3df850f006e1f2417e82f501420f4405985a31a6243a4978805a8167018c01283d1000227ac18a89b5009e293c2aa8a3f0a1e02a62c1864309e613ac37e94d9002d02860008a87147e29cc53485ef13d6123c38486b1055211a44ba809f0142067c16140a18b0607dc539826703ae116c8dd8c2b09d624c402a409f8b620f245db40638002004404c80630f662a1a04cca4f0aaa0242031c00100c60042048c0ef147d01fe0a08a3f0f761554527407d856a3b22038c48f03c1018e07785b911f9017e0ad860c80b7082c9b140218b721f3200dc50d12be0c0a000c001004a1ee4010801b00010086000802505ea0084181805f05c60c4418683e707660a7443b805b042e054434186c310ee1bcc355818324da526c216405b80420c0c000805f05c60c341d9831107ce016c19482a3012a09d42f78063066a1d0417d8275065211943238877000200946cc860f0b06071c275809880c70c0c00082e3061a0ecc43b831107ce0a741948025091e076c466868f01660de442382a900c6302c2c185231eb1018e00082f510ee009414e83db00fd017e01083030002017c1f883f307660f9c03180c90d061b444f189fb0c32027c0db912280c70084181800100be0fc41f3805b06520254012827501220cd417d80210546016c1948001004a0c0c02f83f107ce024419a846504ea191c19f869907660fcc04a82d7091e018c0e7813b02263dac0504063876e3a4c5a585a30b6216bc2c1820304ce3aac26081890b2d017e000802505ea017c03180711b5e21dc0c2917b05b607cc07d80170152145ca8e86f323d501c63c98063830a017c02d802106520254000802505ea09d403183351b5e057c17d81f301f6069c0548d7280c721dc16293bb00fa0ec42d1801909250086000802505ea018c4f8847f13ce20fc010824901860a7443b80b7042e0544341841100e2406c1d8842b084a1aac0c1838320d23f6a05bc02100b6018c4f089a10ab227c423f883f22a6279a010c06313e211fc41f805b13c2279c0008025091e00846fc80b70252163a05bc001004237e403189f108fe20fc02d89e1004a123c1a082150123090c34780f70b320572010c06313e2016c4f089e7004211fc41f848f0f26163a010c06313ca279c00089f108fe20fc02d89e1004a123c5dc89df004201f42bd903880fb21dc03e406380b6000418a82b50566017c4d889bb00020c5415a82b300be101c4d58877053a009417a883f00c6085c0a884110e1a261c80d89a907621aac834407187a2226a031c001062a0ad4159805f080e20fc4d58877091e26bc322806311be168c2d385831f95018e46f8ba509e5017e43b829d000200947b38949030a49b428b951d0bda38b48fe405b8002013e3dd8024800715eca24400180021ec40018001009a0de409e898b09f2123c15185f700e2108a001c0010f6201c4031848f00060e941d6876b0f260ea2001c003000204f40318793009e016c42680f30d29016e03880630f26013c3a080f0809f018c3c980710002000c09e848f00be2ebc029804f1216016c426809080b7016c07840919452288c4fa8a21023a13ba02dc5f9104604748634003800204f4031805f00e2016c19483690f6213e429182a300060b8c0f68d3f066a1f041f34003854601341bc8003066a326c1f386830121016e00087b100b5000e0c288610a3e00849dd95ed1c5a170ca2e80030ce5024614e8f67067a24d400187a880b701c4031848f0f26024402d809100c61e4c038805f000204f424780bf205e02dc4118a3b1c8a273205bd4af2bda0b6c2109623030a2184001842906d6567c02a93e7182e44ec2e98e3a8123018c3c9807100be0fdc000813d09f2123c0488741019640bc0638a4b13fe28ec4d885230172152c75c8f8f016e122c3e840cb82a21a0c1eb883b21d210745f78946818f123c81780c70a4628d44b289aa818f1d043e88651146a27dc31289a881230a743418861295e1572038c7b30001019e2378d7880bf1ed4000405b8e821f4408e89b11476503c4e640478d3e011a024c83f0199007e5a583a48003016c031801f22be00040338071068e01243a083f300bd01268af8daf009101c6033800107e6018c00f915f193a016c4858599031e1d0402fc05f00e20c0c1d982e3065240341b4407187e61d04247951e8093024464e866b0e5201240c086f316120154a9a824f0d2e051c9a340678f72007a02fc3ab16a60252000c01f00c6327443b807102fa031c3dc800110760f548748a248003018c02f801f00b601c43dc915f018e1d040a98063003e016c03880c70f7200048af8741091e040c3e7400180c6007c02d80710f72031c43b915f00020c0c0338094800307dc817801f00b61d04310848f01e2033441f891913e229545228a091376287ca6280b907820dd475a8f7308ba062c00040c790ee327404889492b3e242a048d15f0cd636bca578baf13c654d44c94077a52e2832038c87700c6007c8af8c9d00b6017c03887410122031c874810d0de6)))) (q (q (q (ReplayFast.packedGroup 6 0x2f4c031407d80260ca403080010ad602541ae82a30e06175407783350c9a01f41718bd30b06371c2d1857502223a0c785853706f2115c048805480fb0a8c3268329012a1c0c03e8d6b06f101f65e9807e80c30254000835d05461c0c2b585d5091e11340e781f701de330419a864d08ca2e7404f8ecd0b52049a025c013000215ac15185d5012a0d74247804b05fe01841f385db013601f405081d1019d0286009860880fb00041ae870300fa429402d8d7081370004009835d054601842ed83e70ad6012c17f80950e06175424787bb175e0da40e884d1076235c406740618096004c000856b012a0d7415187030baa0c0c19f848f0f760da415380610142026c1bc88d90bee3fdc2b0851281370bfc03e90a501231b74230407d8a663994741945906ce5284117912a80c30bfc05f805b87621342025c013000202541ae82a30e0617540e78cc10c1100ce1c490e915b23a3c22b894c8027004c3d88032802700cc2b380330026012c02d83a5091e00cc00085d507f2457c048405fa9320ea202dc05b004a1ee4019405b80b600042ea848f00be10e202dc05b009600042ea848f029a017e019915f0025016e019804b002603d400085d5091e016c5438a45165e295202dc0330096004c07a87b900021754247805f00c201f401980130002016c2bd90a5016a26da02dc05b013313749a390a50dba26da03ed49913ee28d447b8a0c80c300cc009833d0ce2160c9a38515052e2eba02fc0330026000424780990f9d016e9a3852f091a077c0d6939b08ae13da025c7b700670004247803308fe0eb41fc864b009620f42ea80e909f2016c1d2852300be0ad400885cd0ed6127c1d48ddb0fa211541fd861d0d5e569c39b864f28ba01842ac840680c306149f3962880bf00cc02d83a5075a123c030802500221dac02f406180fa012a02fc0ef0751016e025800100bd012e000803307f20eb423f848f00960f64203404b800200cc1fc847f091e012c15a827e8097000401983f9075a123c030804b00b60e940a08091965e0ea2025c03300c20e9419e818500220094025886317f245f414b809a80970eb414f800107f2192c24783ab0bea1f2c2a0804a80c3000401983f9075a123c3dd805b804a2aba019c0010066175442586bd0cda016c03089d10ca600044da8315091e022e3e887b326a9018600086bd109626d418a801112ca024202dc0010066212c2ea866d0d7a018402d82b513a21ed450181d100021af415386530022212c52785d5091e2b9c4c287d1076215142aa90e30c6228fc53d86fd25162c2c747932f175d016e000803310960184247807d004a004404c80ef00b501f600086e280c30004019805f8f66175202dc5b90fa100ce03e80250066016c3da8a7880b700cc03e802513ce0ad43dd805f0002123c030803300fa00944f382b5062a26c43dd8a4b05ea017c000848f02b6299402d80a901162cbc51d408b8f76292c0c280011f1a00dc47687bf0a1e022a054c3d10f76061416b83f70b0602a405884eb1eb60a3445b840a8153160c18b834f0d8a292c95e874f0b5202a4349825f0b620f3a02dc05f006629944f39279142900ce02d8115000219bc02f89f1006627a403e80c313c202cc124818524de0454000866f13e2160c2e784eb13be0ac45df8d8523a902ce4f0848f165e03bc4ef405b80be192c03e8025091e0ad418a805b01661eec3da8a550a4603240638a6e8193192c2f786c5052102ce03e802501660f4402d8315056a017c17a80c3019203340c280ca819b26ac2d391d501de26a2065c2ff0a4d032602f805b01861c0c0008d7f0d41030e027807c816701f418a82b500be192c012848f01661eec06187b5018f26ec52a8141178e2912061c05f00fa009405987b5143e4cac53740b380b601f418982b500be192c01282d707ee123c38180b30f761f2c3018bd31c9616b42828a0f02820f1c51a87051172030c24380c6818709040b987508167205c189802505ae000402780c880b701f418a82b5004a000427c80b300b626ec3dd80c300fe0504a1d40c389f2016c03e802501660ad418a89bb0f7629541e8805f0c96000454c86c50d9229143df80c307ba1d3c1408b5f21d23da2061c583016213ac5af81be80b701f401280b307a20c5415a805f0c960bd4247803309061eec02d80c30196168c5e380ef020a28f2065c3d123aa160c07782ff1cca28f48a78d2f0231030e282807f1499016e00087bb07a213e44d786b914ce160c08281850162168c14691d500b62d7c51c40b389f201f415a805f0c96009424780b3143e1eec52a8bc701864cac54c40b389f201f4189805f0c96009416b8001091e00cc381804f0192032c2fa85b10b5e1f2c2a086310c562c0c13280b281970ad401280010a0a29340c281410c06168c2c182030bca13ac25c852081931c0c32593f30d72183430183c7013e16a42a080c78c6218ac059c19103ad01860598060818703bc52240bf830a0cf429340b7870e05dc69784088167208c0a0841680fb017c247827f0022017c24787cd01de549a02fc001091e29cc4f5805f00f902c618b84eb002d02862c18e670419018e0c284f905fe20bc16a405f80c600044f5848f0142009418a89b500be0504222405f8002018c02f40a180c603c204dd45d2c5101fe19e818508861b7474788b30712) (ReplayFast.packedGroup 6 0x401a8a4a80230004019829f075a191400983a50c3600442ea8b3b1a92101a008c0110067000401985d5107e29bc53c86450026295430d8b3b1a9226ea019c0010026186c0198a6514de29245ca8a69191e2cec4d740338c3600cc023801300b60164187405b8002004c2c1900700b214aa027c4050001011e00084cd02b624dc86640359bba323c4d8403398ae29e2012c001129e21dc18f83db0d6e0844ad887808027004c01283ad02360eac10387bb018900960008013219a186c01283f30baa20fc59d89d713761eeca078a450002282453c8a6f0bde2cec01c89d7121e2be422d86fd1f2e049421840258052004e000951b0036004c1d68033107a0fcc2ea833116760a7400a8937004900ce02c829e80270004a8d801b0f76004c41e83f30baa0cc459d829d002a009694280ff04f22dac01180e50fae575200dc001036a06ac8528358802b000414e8b3b06621afc57e8b930a3a16547c58b6f02fa2f2c8fe901d01fd004e00087bb00260054a8d84cd24f605bc11e805300d2377472a801b08e229e200dc9550c36006c01289010c362d14804857f0afa011c108402586de19144ff89b10f9e383c06d83fe803728a428c8a26802b00042c19007002a13340ad850924f5005641e83f306921752009ca1f107e04da008c61b00130eb462b829e8003000401a80248003005400880010f620252000c035002618040088817000200241d98303067e0054310863b091e0da434d817080270004008835d067e00241d9804f0605004600a8567002200044f58009002a18ec2c9872b00250046000801b07f200241598011002a18ec247915f00bd006e00d80090566004400a915f006a00cc00087b1150e2914a7b8a08803700241598011002a457c01a80330c021884000863b091e006c02d86630b0e27da02dc817006a00cc1bd80090566004430080150c42000431d848f192a029450140138002002400940358f720052019c00100120acc0088015145a006c331915f1441006e00480010566004a00ac033091e006c08a8035067e00241d9800106ba0a8c1b482a709f2016c1948523109e09d434c83e30c76177c2c6870b0d6e1b1c2a388a700ba144c2fd8c5d03360054110861880bb00cc00d833f00120ecc08a80010c76256c1ae884f04ea15ec733405b8f66006a027c84f04e900d63da801a8067006c019811480370004004863b006a0d7415180950e06006c01a809500020d7415187030ad600241f487bb06520004004863b09e635fc2d185830b9e15c49fc85e2806b0004004863b091e00cc337826f006a013c6fc89e101de085201ac00100660024137801280670004004863b091e0acc019827f00120acc000863b00e100ce00482b30022000431d848f01de008200dc69b09a1004e31d848f0f99002600480250f72002401287b500260024019801b00b60f9a019c0010baa004c04a803305460024012835d067e123c0c280350652016c2268bd3105e0dac874806303fa22ea02dc07d006b013c0044033802600240128001005f1ed42b5400980121ec400982a3001213e4181848f0f660ca429187b506d20a9c01785cd06f100be01a800907ae004c02582a3005e1ecc1948001214a00ca025c3871ae100d60048013054600bc3d9832900020d74181833f091e073c1ba803506f2329c78580931d320cd201ac013039e004c00487b506d20cfc1818375055213e4151802f0f660ca429183e30002123c01990a5006a0b8c05c8eb515d234fc4b7898507860f9c0e980ef08ce340c19a40358dba1ed41b488630546061401a83e715ce0ec49f386190c3a1154158403590c60a5c49191112bae4a52019c7b506d213e429188631cce0cd42328d0305c606145d7805310a900be00982a3001213e4181848f04ea17bc3da87b306d20ca41538734801300d40098095005e0ca400085d51afe01ec004804b22be36bc0098335006a025401783290b4e148c02d80010dfa0cbc3dc803306d241dc852805d268e2664a2c8e8f231e45e203fc22b06c901ee02d80350012012c00085d5002602543dc8369005e0ca48af8d7f00020cbc04c820880bb14fc171405b806a012c00085d5002602540e780578f6e0ca42d38286806b004c02580090002025401a832f00ae0de42ea835d22be160c61785a30aea15c408893f918c63a0c29b8457089e43a402a84090456016c1b04057800217540098095039e33040b3403580960584009802f0652012c00085d5012a0d74247844d039e07dc04f8ecd0b5201742b788b511521ee403d8368805f1edc0254009805e004c247833f000217541ae809500960c0c3dc836904ea1b143db8329001215fc2be83e3067e07942e38370805f004c247833f000217541ae802f0e3e025402583030e861ee41b482750c82015c1719279039e0a9c32c83ef07ee1edc0b0832906f20cbc3ac80b90b5213cc2a183cb111222ac01a85131a32052429e80e080c7161436d84b9073e0e9a030c5b500c2014c2e886dd098212fc1f080b680c316d4459808f0939012e009809500020d7415187030ad61754181804b0652018403e83e70bb6018c03f83790b3629d203fc01305c6018404a800106ba0a8c38185d500fe0cd4a7f8bd31b8e0da42d183d1020901fe00982a3000215ac2ea809506ba2f4c2e740638002004c1ae82a30652)) (q (ReplayFast.packedGroup 6 0x13c03290a527ee30a44e740dd8002077c0d58b5f033208b49b440db8f720022067c009018f21dc01b40bd800223342d29302806f000406e80219f2241a2004c0c7004200dc05e840700120eb437a83a9074a13e429187b51a06122201bc021017a031c1d28009006e046c203855907f20eb432587b509120abc3e8861b01de51ac10340bd806e00841fc83ad0c96022431d80c7074a02f410283a8817b000401b80890c76017c6ee802881133a5c00040218f3a00dc0448495004202f401b8089092a1e74077827f017a00dc0778089092a1e740f040bd806e022424a856c8117401c000408980021e7401b8089017a19b44258dab0116031451f961b1369022e01b80bd1096022400480ef00be1ed404540cd80a605ba05ec79d006e00840448f350c82422a045ca731432280c4da89d1055e51ac05e4089800200243ce803702b602244258e970115031600080ab0666061407d8ddd1b5d02f63d98a4e811300dc2b6405f8686000201bc00900be0eb408d8089006e081c05e80c50f261a2420383a90062156c1d68653090a013424f874709f21eec1d286f514d61c4438781550991031602f80bd006e031400440cba81e0ea2062c61b080e1ecc05fc3a50ab212aa05ec05f075a00dc04480b70d1100de02f8089090a0eb4004811b006e02f406584890e0e0abc20387b315d20e9205ec7b3053e191430d84071a920e9201bc0010eea017c1d6800909f2186c14f80b7091200dc1d48273016900de000833710be147c3478037299654e4727408980be0eb4004804d093e17dc3da84890112081c05e87930752317c01a83a4817b081c32980a9080e186c6a480b58f660e92044c001075a02a420384990f82186ca99961b0751017e02f80bd017e031405a828900b6032c0638f3b0ca226a451089f7011228d2062c001017e017c05a877500b502fe3ce80c5018e02d405f40cb8d061a3400040c5817a017c05a80c5018e03243ce87d109aa17e2064c7750001031e3d98008818b0004191805e817b000402f8499017a030e3c9805a817b1e7405480b5017a02fe3a087d0817b00d402f40b58f26017a054cb3b0001017e3ce8009009a084402f80a9016a191434a9413142902d602682110f3a284c513884d201102a602f879d01521a543e640a98012017c3ce80b5017a02a477840bd816a002402f879d016e3bc43e8884d1416289c4e189f503a21ecc51188fb1ee502de00080ab0bba30d412a9122816b002402f879d014a1f34054c7d1109a269c2ac87b3144502966ee800080bf0024052805f2199029600080090152299405289cd16761ecc20b8b2081530004004804d04221e7405490cd0fa22cec01c87b30e820ebc16e80b38002546c0b7839710c2259c12b851f01660f7ca2e840f059902ce000951b02de0e5c430896704a610a428f852f095a175c3aa913a8153002402f80a580123dbc000833110c22cec3e0951b0e8200ec00d80150b7e083c94d82cc8143000404fc331072e4ca204dcd4525b5017e3e0927a8013017c04d83ad0756197c04d83ab00be182c1d683f3001202941d480a10d120004004805f01360eb41f983ab0c1602941d4809f0143000434880a1040d02963408455113e189c65b849e8143000432983f318fe0c8c203409f972e189c359409b813e028404f879d00be0fcc004809b14e623f413f80ef0b71026e000809b013f017c1f98009013e29e43c99002813f017c1f98009013e00043c98a3b16a6156c4d8877502b1027e000805f0f3a0fcc00480a9013e23f43209009168a1adc2bd89e327421eaa04fc0a9014a1e7400489f3013e34e4341908b051102a6000805f014a39543ce83f3001227d494f89c3172e4832052c05f001202940008a290d221e4c02d82a0814b0004004869111fa1e4c08e409f8f3a017c1f980bc813700246d588fc80bf017c1d6809f07f217541d5811b013638bc244409b80be0eac04d809f0baa0eb41fc87bb17a60e9204fc00100be002404d83ad006a1e4c59d8093074a0ea42038a470911026e000805f075a026c1fc864b0baa00242e785830752401c63f84068137002402f811b00020eb424c8207075601ec062405f8f3a017c53c809f013502862ea879d04d9027e000805f001212644eb879d0f262cec0768a4481371754125406d88ae014c36d816f0131011e2c28051008e12e40368e8f029d01b603685b7202a15ca04cc001236218740dc82b08127000443b831f129e37ac379868b08ae1654691853709ca0194257861d24da0b2c213842502fa162a009c00108ae113c3098012812300042c18183073202b40a2853720161162047c927000101f60008877063e01440c185892bea17a4936407b8002253c18f8deb0b061bcc34584571a4613941f6853680e30004023868a80bf002447e864100be000447e864100121264845805a80bf422c2dc405d8772274202dc11d147619a44e640598982043a023c0531d1e12e484c40358002546c89580530d160e5c0dd88770de60a6c3c6825b2202493c112867f00462c242968bcb184a1a72009c065249d004600083330ccd002630d801107e6004c00440338002160c10184c109724da429986d71c920192009c01107e6186c0098a7918ae29ba009c00100220fcc009861b006623f486687cf1bba0eba019c01107e6004c28c88fd219a) (ReplayFast.packedGroup 6 0xc7420f4099801a002417a80991b5e091c00040998002474c855839701ed003600080f5013200842ea8009127a029430d91fb2082195c00687b711bd0036000800901ea029409a80212082026449e91fb0d8a413c30d85d505ea000466382310af60dac0279361001a025a07ac7b9013101de03b800881330264010800905ea029403c800103720b44056809f225502660008099286a44641cc802101de016a04cc0010012008405282f51bd601a4029859502de0a3c01d88d5168500160008f91000a01a203cc67b06121ba202dc4571f160262010c009004204bc02d4021800204bc0048079000204bc01080090cee0a7443b80a9209e04d441f80f50076083c7c8878481eb03ec2cf861b01ea02f209ac4890612101a097c7b9004104a6103831d080d008600480210252016e114805b154104a60108009025202dc4bf4129800200840048129090a0c6c6ee84068253000401080091bba1a4408d81290c8a26bc18d8a26825300842ec83f30f96000400482f50f7617641f98125021e006c2bd91a70599049e21a8a32823726c418d8a2881ff00046ee80fe821f00046ee874101ff0494202816f0036077414c80fe80eb121418c820680b701d40004021801200840548407063a0c2410380c10911008600080090042016c03ccb3b1bcd016e01080790f3a002405480a3107e016c0048021015200e403c82f5021300044a78109214a16541cb95f505da3fcc93681af0a5a553c0324109800221dc7e5804f001a373c615911923f23fca02dc05b11bd040e0008583009e14bc299845123f1029e2db814a80df0a7443b851f119a1a3c0ed80e509b6302c2f1806f0e89008601080a681f326c418489fe81cb000488c86bf26064a1413e8c24814f000424c80a900120304827883f00f21e74053402180420002060c9370001029e93d88de80f3000400480790f763a5c6f340a393ae0c744dd407980120bd43dd8015800201e414e88772a36006c00a80ff250a2dac0be8bd100d101e600081851ece2c7403c816907ea446428e908f165501e6000880d163901de4d2830913e501260008d730972507438982d080130394000807900ee046c2ea83f3075604240048489055e2cec0244009801201e42ea807707e6042404983a507521554051400980f20fcc2ea883d006e0022051c61b18820a7a03cc0090f6201dc004807907f2028c1d486630f6e08141d240a38012457c03b80a300f301dc1d5800900f2030407c80a700ee049a053c3a901f6081c6d786690cd6037464e8055014e1f4a07cc0790182000400480f90cd6037464e8055015a162429b844f021e04d480540c18012457c03cc0770c360a7c060810300ee0eac03c81278c16002400fc7b7003d040e03c80090f7203c607080f080f301dc14f861b00f2030673e83a880f3000403b829f00f23e4400e4079801241a42ce4077801201e403b87b107e501de093807701821e74004843900021dd40814127800201dc9a48008824b546c00041238b1214ca087c10f043d01e6000807900ee03043ce800911de1ef4008873f0fa104760008e41125d045600091b1000a044c02a8013045a18dc85a41138002390433f87790a6d042e4eb8669148901e6000800900ee19ac06e8c9d22320154056900b214a060c29b844f00f24de452e40fb800219ac9d740a78002029c39f40f98cd6037438e86d31c86227c72b8fa10f6e495c31f407780ee03963d8800880ef030403b874301c9035e2f8812e819f160c803407781ae0fcc03b821101821e7407c80cf2012288432e8a2681f3035c1f98f3481af0004060879d01f603e406b40fb8002002433b829d1f22042c060810901f62d4a085c83d0f0a4f8c20d40fb80022cec3a040d780ee0844060879d04620dac06b800100123e4443b841a819f283432e8a1280ef03043ce800901f604240678001009a0fcc060879d0f9e17e43a080771902401a067c00901821e7406780fb8e861f3406dc7b10ba9033e0008009009a03043ce80cf01b603e641f8b3b01f1036e06080090726033e000871d1f224222060c00922be000407d80cf092a1e7408480db1bba030206dc0fb01b6033c24a879d023d04263db8008820b4d5436283ae81f700243d880fa82071cfc5a940fb819e17543ce800922be0304076c899000103962ea8f34800b014c2c28004819f00243d880ce81bb5214000406f80de01ac2af40cf8002036c067800922be037407280ed0aca03ec01c834d1f12114456f835681f7000407b825704b2265207bc001214a11dc02a40ed8012033c06d80dd01ca457c108851f0cea03cc01c8f891dd2114407686390efd03b600080ed26d20002079c51f0cea0fcc3ce80f30efe1ca407b80fb0af61bda07dc00107e6013c0d780f5132903de000817b07e6429423b85e500aa058c2d980f586d608c2079c00101564fdc89140f18002147c33a85832a36013c803852f02de06bc1a6844908a2128c7f085bb04a25802076c251049e128a072c0012a3635cc15d40dd8002002428f8675289e457c06780db01ba039437e80e9214a06d414c877f049a30a4883806481d3000433a804f03be04fc5af852f26d2126c59940e584220fcc3ce86b326bd0386000851f0cea37742c184492a36013c2dd801b02de077c39481990532093417740dd8002147c33a944f01ba))) (q (q (ReplayFast.packedGroup 6 0x9400e862c80ff009430d801d021e035404f801d004a00e4004811b107e26ec2ac855b14aa2914218812502de03ac0a48f970a6a11bc239806507c215dc03f411b804a186c00e811b0e821f3400e803905ea04246f3411b804a186c00e811b01461f3208dc025003a1eec6f388fc820b20fc08240d5804a186c00e80d5023625fc3e8411b81aa0024012861b003a02640f440d5804a186c00e80d5021f25fc05040f98a12138a06ac009003a05b42c18877024a1d047e5816f009e029c11583d3038d027e00e809f0baa009430d80d5003a027c2ea80f8820f026416a410593ae29bc0518b2081ab25fc778409f803a009430d80d512fe027a016c02d004e05dc1b38363133a0614174815881fb00b4013817711fe0d9c1da822f0ef1035600480250c36007404c8de7016e03543e840b7840202da07cc025001202646f3802881ab002400e874101fa21dc09690a505361b5c02580d507c102de07581fb10ee041a04cc149034226740db409783ee013c02a822f074101de1e98235038d009630d801d004a01e404b8077109a288c4d387b50ab244343e84077812e01e403b409780f2009400e83f30132025c37486b90ab225f204cc3f30c360074907409780f20fcc012800901f60634852810f0c1901e60228008804b1ecc0124077803a1ed430d920e804b002401283f3008b049c0dc816700350096012801d0f7601e42664025804a186c00e87bb241d0096012801d001206e40cd804519b61eec2668c9123f5011603486d500890096108807710960264012804d012e18ea012c099107e0fcc01294b6813320fc10886b70f660fcc02294b680ef007403b874701320414306409980ee1b1453287470c3600743dd87b300f22e54a5b40778422007403b804d0f66026204bc4f9149e148c00e8009024e069c0b387b502de2cc203bc61b003a01dc04b8099a6aa183204bc01d0f7641043e6407784221adc30d801d0012063c26682f500ee0094114811b012e0c6c4d58bb900be086a04bc01d134e288c2ac860c80ef007402287bb0451017e85280fe804b0a7401282d4808b00240c7801d0292049c14e81dd00d2011404b87bb2086112c25b843d03ea11e423783e1007607cc6dd821c804301dc004401d803a017c1fc80210cfa026433280f9040d008601080f3001101d63ec8b948043186c02f8021003a18ec05280750f99017e05b801d014a1e1c02f87bc816f02dc3ce8021003a18ec05282aa813300740ad85b903da017604c805c81f303e40f242098b0a16240c3814100a900061c88000840b2e8c000403f807e0002021c0430001080ea1a8000812f025c000410182020002099c133000103460688000810f021c00041ff972e0002095c12b000107de5a1800083e72bf400041ed979e0002022c0450001079e20d800083cb468400041e196f600020eec4ed0001076e0ff800083af390400041d38d1600020e3cf2b000107065758000837f51ec00041bb8932000204ec09d000106e64018000836f0a9400041b5910a00020d9d5f5000106c65a38000835f2cf400041ada86e0002032c065000106ae7c8800083534fd4000406980d200020d3d5810001068e9bc8000833f0c2c000419984ba00020cbc8e50001064ea3480008323521c000418f8eda00020c6c5310001062e69b80008313467c00041879d3a00020c2c4a300010606176800082fb4464000417ba3a600020bbcfe5000105ce7fa800082e33f9c0004169a86600020b3cdeb0001059668e800082c732ac000415f91a600020aec31f000102b6056800082b30b340004155858e00020a8c2d30001053e1678000829b0e34000414b871e00020a4c3850001051e1cb8000828b0b2400041418376000209ec1af000104ee0d98000826f06e4000412f83560002093c331000103ee190800081f30cdc00040f78666000200ec009003a02ae000885f0156401c8918c291a6e4fdcaab883516910076004801d01e71a8c000400f9166003a050c3f30f99007601083f3014a028414f807500390286052861b00420fcc050863d016e0aaa067c0cf00010286052802101422a8430d83f31de2000405580a50042022c8528c290576084407940a1801200042ee8c3504aa0e3c07b400f8002009c007409f87e63bc204dc0010156401c29a85890b0a111c02a8e9d035e0464472407780021db401388b3001f003c05884b9068900ae01582d4804300048cf8008801b118c00040098012008403b800d0f6a08a2010c0a5001201dc0108aa080ef003403b800901121ed46f3407780020084006800900ee24f43ba849901f204d482080ef1b561e7442587b311bd01de00687b10c360084004809b02b6029407c813500ee41048fd85ef1096027c0508009026a45a44be40a1801a13e40048309055e1cd44d5409f8002003443185bf2a36027c26c409b8c3600840068009009a029407c813523f6191407d87c10142429404d800d09f2002418489a904e626aa07dc7b3001900863da800d80020024006802112fe2a842ee8c350dde022a010c00100120034052822905ea00840dc825d15d650d431a878d015a00ec032868706bd0086004800d014a08a401087b9024e1b7c18d86e88133192c897400d8002003400482f50132379c6f580fb06aa1a2a07dc00d001202646f380a300421ee407ac1292986) (ReplayFast.packedGroup 6 0x1e743d88a8f0215006e009800b0c7a1e1c00e803900421904004801b00ba0d3428f8f89289e11440bb8171029e02b4032813d02dd006e009800b0c7a1e1c06380208027004c3d880208027006c3ce8021003a00242ea80130e7e0594000951e8087002409b80210352058c2708187003a457c01d81008027006c2ea879d003a004c02e811f0f6e0082009c00b00261d0a00dc0210f621e7402183f3003600843db805a8037008400586410012147ca27805f009e1664852801b02a201940ef939a809f017c0108009009e04bc0ef80f480bf010c010801d001205dc0a6814b08a219e42ca801b0a72038c074815503be1d941a9405d8f72008202dc01d0e82010c01087b92a3d014e47f836316ae15d2021c07f004100de0c181a48043008400580370b7203bc02e40378042002c004802901850096056808e80430084005927b219a056c320801d0012009442f851f16be339c0bb945d2b1617ac1f592ad06c50096010861b003a0fcc01b80252a3e002c00e83af0c8a105a012c00b24f64334012815a806f0084005927b219a056c3208009004a147c092921102de006c029818700ca0024115814d01a2565a012c00901f6063402f4021801649ec86680138012069c093816702dd002e00987b1006e004c05a80370016008431d801d080e4314242400b801201b40058021806e0eb4004801300420f5c0b28025038e081c1358043093e1ed437685f715f2122201bc01300da1ed43ce805b003a00dc004800b804200a400581770dca1654095400b8012008400987b5003a0d3403c84f902660614056813b001625ec26b808c801713e41b0836304760234035800a80db016c0098021003a002402680750f6a04cc056806d035a3a3c02a8141045e01e412d8213013d01d60bb814b00d9016e010800902ca004c1eb81c7004a09ac0d7814909f2218c46b8429026215dc0058065031642947d4805480870f5c0d7814900b6010caeb882702ae442202dc1491d1e3ca40d1402580262184026800907ae071c0d784f90042009409881570de615dc00581e114b608ec032818a804b0524214923b053606540a880ad1bc1004e012801d0042004c39f805b026a01d4012801d00b604d401080130e7e028c2ea87d2814700240b281490cd6327406e80550f6e02b408681510c2a2f3203ac3f30fa5016e3dc8013804a0eac00e8407075a004c242831b01460fe402d80750911041607d818d0141028e00e8025080e004c242831b07e600843c98c7f0751016e012801307e6121400e84070f7643141d24013804a008400481650756016c30b800902ca07c408e80a10322004c0da405b81460082012c021004a20fc1f985d5001205944eb801d13761e743c9940f1489009679a82f50042007401281e5020d00960828f3505ea008400e8009004a25fc1148137038206640b880ad00b5009679a8021003a00240b28025020f1ee46f3402580120bd400e814902ca057c6f383d10f76453c0d080251f02484c0ca41059e6a008400e80090052379c049897e81b305dc06c40fd8b0a12d42b840d986c60d84088937e817f018c2c181770209028e004815d02e601e489540a1824a44aa03cc053028205c2014c1370d0608142a486f3015a061a006c125036200340a0912a804f082429b4025801201dc0a4801d036e05741e8914f03de3e04179400f801e05340138415001d0086012829f003a101c01083f90052121418d9554805300a43d8802500420fe400e861b0baa01e40504029804a00741d680290f6a1ecc09a80bf074900a601080090baa011401440a1840e04a45d3402180421ec400e8025080e028c05040cb8f721b82051c021004a0074203861b00fe081c06380ca8043009400e8407075a0084242831b014602d405fc025053e0074b1084068147007401284070143121418d861b01410086012801d080e186c004814900421ed41eb88610f6604d40f980be8043028c0128021075601e430b801d00f200e43dd815d021204e2014c025003a04a401440a3804a0074203861b09f2028c06c40d58292160c08781dd03e6046425283e08147009401084f90756189c00483ad053e01e41038099231207442444021803a0094203804d0756008406a87b90f6e028c24440d5804a013400e84070c36035406cc3f323e2121206ac025004201341d58009003a101c03c8099091202dc051c17507490086026800901fa035401081430292041c06c85890ad22c6a01bc63b241d009601b87b1004900de012861b014620f441f83f30baa00744dd803700fe2914a0789d6821f23fc0538574820b13ac3d380b081d704bc254406983ba01a42c281f68147009430d801d01461ee495b40a3801200943db80a30c36007402287b9023d00fe0d5803e8147028c012861b01d503d60a8939b015a05ba075c01d0f72483a06ac009004200b2051c0250c36007406388df004a01fc30d801d0f764ada03fc009029206ac43b81e6804b0074012807f01461ed46f3884d01aa270c51389a70f66288c2ac930a81ab186c012807f0146002427c8149035e0f5c0e3899d02a202b406a826b11ae0e2a06ac0ad003a1ed46f3883d0fa200243d983d7038e00743a08967049a0912051c07f004a00743da8de71e69027e3da818480ff009403f85d51e6a007407a80a280ff01fc00e8025020a)) (q (ReplayFast.packedGroup 6 0x761f385db1c35005e00481d906d10056004800f02fe0da2007c00700120d72006d59506d1001e003800d0cd60374050400d80420024007800d06d2005c1f983b3002a025200bc009001e0fcc1d98025012a00741718275000e1ee4021836904521a6c19480b901e20cd401d8741002e0f9c018866101be0b940e48c1301761bac04281cd0079005e00387b901e2160c18b8729002e00a4097813f273e3b6c28085708053002434d83f3012a00a408c8052802f001c33b8583094a005c14981e304720864af98145086e14da014c00b02ee404c2d180fd0811003e0048095003a0b8c00380c70052003c19487410b4e148c0068ae506d100a60058009000e009413a861b02c2160c15680690eb2020c0148c6f062e00dc43b800702be4e7c2db85e90ae21034258898e8053160c18b80370292043c08c84a507c2005c1b0822703ee0152013c00b0012004c1bc82750c36071406b80e6804b002401283e7039e025400e82e3001a0da426583c5060a003c3b340258012073c00e82e3004a0ecc0068369001e0ce2012c0070cee0a743dc81ab10ee22b43c2851d01c9007600e80218f62001a00ec00901520ecc04a83f3019e00341b48015801e5654194400f8f6e001a006c7b9000f00240108369001e1e4c19a800709f2003419485230546005456a82e2802b00240108369001e001c00a83b3054602ac06481cf123a0f9a007c009000e13e400683290a4600541d982a3003a0b8c0108369045202e44c881cf001e001c42f80150a3e00945af90a502ee1ddca2e958b0bd60fac9568ef4804b001c42f8015024100863da8006803b0024005861b000e00541d9804d008202ac0e7836f044615ec04540158012001c27c82a3002a1ed41b4801d0652148c00480110f260b8c56a8334803b00d400a401980120da47b981ce802b002400387b506d213e400683290a4609d430d82a3009a0de42fb804101520b8c00a83e70072192456a8335198a02ca00ac009001a0ca400387b506d20b8c05c84f90a460a8c3e0800f866a1d04651400d8f66001e004800f012a00741f9800d0032072c003801d002a00a4050814d02821eec0c2400d801200741f98015000e00a41f3800f012a0a8c3689187066a195400683290b4e008437e8dc701e60b8a010c009065253c485288dd010d003600a800700521b4400e80f30f7607c41a68191001900760048015000e003c04a82a303121e4c01a8a62802b00240e78095003a00541d983f319510056004800f000e0254151801506521e4c0088a60803b00240e7800f012a006400e83b307e60edc4d68009012a006400e800703fe1bf4050812502821eec32d8184803b0024003800f05460054194852300121b448c383350022024c1718ad506d1003e004801d00420ca400382a300520f9c015800f06f217dc319868108aa0094013400f801e00760048095039e00741d983f3195200ae004809500420ca400382a30dfa006436881ff0d5a461c1f384b9066a044c32a8465087e033c171874119d100860048095003a0084007801906f20fcc3dd8a048043002400e83b3039e0084004801d0766073c00381ff0f761c5200ec009000e06ec1f38095054601ec008836905c6074400e81cf00560de400c8cf312e219548458334803b002400381bb07ce0c1415181d11bea0252003c0090066001c00e82a300120ca404a83f31afe002430d8275012a0fcc1d9800b06fa1c5c38c804f04c6034c1bf802c809f002c009857f0afa0dc400483290b4e09a2016c0090016004c19480730dd61d82003c009000e00cc194801d07e60a8c13a8095019e013c0168379291e00242c18575255a0bec8368334809f00240198329000e00741f982a304ea0254007858306f20064502800901f603fc78283348067002413a80950546013c1f380070f760da404086fd003253c4019404f8012001c00e83f3054602543dd869b0826063c019d0a5024a14bc6b9805509a63fa404b4007801200741d981cf012a0edc1f98033135a0024009800b0066186c00e83b3039e02541b783f3054609d43dd8369000e013c80485ad0b561d84039857f01a5013e004809507e6158a019c009003a0ecc0e7802107e6025474985a327ca00ca021c58301f10086004800b09fe025200ec009003a00840228095009e0ca429185a700860b52027c009054609d41f38649016e1eec00f83788093132c28940218012073c00e809501520b8c00a83290a46169c01083e700860da4265936e8087002415180a900720ca4171815d02122962010c009003a025400a83290b4e148c05480c103d601bc3a04015801202a417181cf054602543dd836909960f143fb87bb024e005200ec00910ee09d404a82a3003a003c06a837907ce02644b1401f9c360da200ec00902da025416a800902da0ca413a8103066a0bec0ae807d0b0613ac93681b30b0a012200dc17b011616140be401380120f8a005c33f0013002c009800907f219f43328043040d002601087b10036004c010800b0012457c01483a90cd2081a00dc0130756006c1f980210196007c009801b0042002c302829f0cba03841d4401b80260084005800900360594103866922be0ea200dc013001200840a4800b0c0a0a7c32e80bd0751004e00e80090042006c005801322be1ef464e81770c8200940a782f50e7e) (q (ReplayFast.packedGroup 6 0x40028009002e025419785d5140a001c000800900260014007800300161edc194816507ce0fdc00b8369012a0cbc2ea915f03120cd4171873f0b5200c405c8305196e1bec1e688068017001c004800f000a005c1b480950baa05e2001c0090002001c0028017012a0cbc2ea8a05000e002400180010016073c2ea80690f0e009a005c00f00120014003801706d202542ea8e30800b00040048378800700040058007001207f2000c0130f62001c004801301b6025400883b3000a0ca40008017001900060048013012a004400080030f72005436d8e8f02ee036408888ff06ce2d5c3548578802b004c004800300021ee404a801105723e0c08b8063014e05dcacb9459045e0072008c0090026005400b801106d1005600981610003004c3d8800f001600240e7800107ce005c1b4801518420eca00ac009012a005c1b480150012004c008c00300220b8c39f8f7b08e90056009800301223a3c08a400380261ec400980090016001c00b8019012a036c3db83290b4e000c34d90128007004c00480030f6e0ca400b83690032005404a818903a9006600180090026003c0058161076600641d8800107ce1ee42c181c30162311c1b5801a802b001c0048013002a025406d87b70652007c5a587b90d35007e00380090026025400a80030f6e0ca406d88dd0292012c69781f8803b22cc263401b80261ccc00980071f0608d447f82f70d6a046425c8ad706a100660038009001e002c00083e705061e1c13a80190dfa3f5a00cc0d90b0a2e1c11a80b0802b004c007800b0012000c00083e70f72026c1b482e3060a00641d980150d360d34623823706d646b43578b5f033d006600981610007004c0038009000600640e740058f6e004a001c0090016073c04a861b000a0b8c00d808b00060eca002c01300121edc19487b906d2000489a83e68003004c3d8800900260074002800101921cfc3db8152803b001400981a91d1e02b40914005800e004c0048095000a007400b80db0f6e0ca4022869b1695007600980070012073c0028019812a036c02b40178f72004a002c0070012004c0058005012a036c3dc803f0d3644840098005007e1ee40758583005202c411a82f6802b004c0ce8065023200a40cb88b2800b003c0058009000a0ecc00b8274800b004c0b080050027001c004801f002600541f380ef09be1ecc01040158012003c1bc801913020da2009c0070012003c00f801906d200541d982a300260f9c05785db03860a0c0e8801d056206b402880ad2146061a00ec01f08aa0072009c009003e032417180ef066a00843d983290026003c00482a3002a0ecc00c830106d100860038009001e005400c863b0546025434d870309a1007e0038009003e008426f8481000e0024007800b002609d4362801507660a8c31d801f06f21bfc0ad861b09d216446ab401f800e002400f82a304ea17bc0ad861b00320da400a80210652008c1f38025033606140bb814d029616540b7808b066a53fc17140258016489400740238012003c009802106520a8c00c8369002a0ecc05282e300460c0419a4023800e002400f856b002a0294092816f045e05343bb836706c25174956955710563b42010c009000e1ecc2b5401f8012002c0078275002a005c1d940198f6a001c005800f00120a8c04a8703002a0ecc31d801f039e00840fe83070012006400f8105039d00860038009001e006400a863b05461eec1948bd3017d007e007800905460254381801502d500760eb812502dd00660038009005d005e6f281ce802b0024151801500320de400e8017003e002400783350f66272200fc00f00120da41bc86ff0bee03bc1f385db15f100760048007054600641bc801502b6005c431801f07ce007409380ed02920f5c0e390d3051e0ddc88081950ee1007e0078009247a0da200ec009002e005427c801d0652148c30d82a300320de42fb8048803b1ecc00a401980120a8c00b801d002a1ecc194800909f2148c1b483e703a20064062876e803300241b48b5f024a022402a82e3060a02e400c83d70095007600482a3002e0da400a84f90f660ca429180ed066a11940528d0305c5005e3da8015800e002400782a3012a17542b58015066a193400b8369003a0de400f81651c360f9a00fc00906d24b7c0e7401d800e00242b580150546005c00e82b1036a028200ec00f000e00241b480950baa05940bf4017800e002400780170546025438185d506b5005e004800f0546005419a864d012a005c1bc801d07ce007c0078009002e0de400a833505461eec4e4401d800e0024007801706f202542ea856b02ca073c4e98203028e028200bc01d05aa0024003801d0ad601840038009001e0a8c04a87030baa005a00ec0070012003c2b58015003a0ac40da85d5012a0a8c0ae8169116617d42d184c70aea15c402c8070803b001c0078009054602542b585d502ca073c0de8007001215ac09b8165008e060200ac0070012003c15180950ad600941b4801506f203bc00e4015800e002400780210546025438185d50396003c0048007054615ac01583e7004a0da404a87030baa005403b8023005a0b8c182800f00120f9c0e885db15f218c422d93bf0c5100b60a480f703b606fc04e84b700cd00ae0938192804b001c004856b02ba059c06681d28043001c00485cf0ad5) (ReplayFast.packedGroup 0 0x43d880128003001c0098009001e001404a80010baa1edc1194001800e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474032 : (runProg 6 (evenMask 217) (s2474032,get4 s2474032 0) p2474032).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h106 h108 h112 h122 h123 h181
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u210 := (R u181 Z3805 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3462 u208 208)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3625 u209 209)
  have u164 := (R Z3652 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have u184 := (R Z3826 u206 206)
  have good : Claims4 f s2474032 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3181 u190 190),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z976 u148 148),Z4072,(R Z976 u148 148),(R Z976 u148 148)⟩,(R Z1612 u160 160),Z2541⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3320,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1163,Z4161,Z1163,Z1163⟩,Z1799,Z2685⟩,⟨⟨Z596,Z3925,Z596,Z596⟩,Z1381,(R u71 Z2002 71),Z2808⟩,⟨⟨(R u112 Z778 112),Z3998,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1499,(R (R Z2351 u42 42) u48 48),Z2909⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3234 u59 59) u191 191),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1004,Z4090,Z1004,Z1004⟩,Z1629,Z2594⟩,⟨⟨Z453,Z3390,Z453,Z453⟩,Z1212,Z1841,Z2703⟩,⟨⟨(R Z631 u69 69),Z3944,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1403,Z2060,Z2835⟩,⟨⟨Z856,Z4016,Z856,Z856⟩,Z1525,(R u106 Z2374 106),(R u57 Z2950 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3266,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1073 6),Z4110,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1696,Z2647⟩,⟨⟨Z501,Z3551,Z501,Z501⟩,(R Z1293 u154 154),Z1895,Z2761⟩,⟨⟨(R u70 Z677 70),Z3962,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1420,Z2175,Z2856⟩,⟨⟨Z895,Z4034,Z895,Z895⟩,Z1545,(R u112 Z2415 112),Z3064⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3299,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1120 7),Z4138,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1751,Z2663⟩,⟨⟨(R Z552 u140 140),Z3891,(R Z552 u140 140),(R Z552 u140 140)⟩,(R (R Z1345 u59 59) u155 155),(R u70 Z1950 70),Z2788⟩,⟨⟨(R u71 Z726 71),Z3980,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1476 u89 89) u125 125),Z2277,Z2892⟩,⟨⟨Z929,Z4053,Z929,Z929⟩,Z1570,(R u112 Z2476 112),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3199,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z984,Z4076,Z984,Z984⟩,Z1616,(R Z2563 u178 178)⟩,⟨⟨(R u1 Z379 1),Z3351,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1187,Z4165,Z1187,Z1187⟩,Z1808,Z2689⟩,⟨⟨Z609,Z3929,Z609,Z609⟩,Z1385,Z2023,Z2814⟩,⟨⟨Z792,Z4004,Z792,Z792⟩,Z1510,(R u112 Z2359 112),(R u57 Z2916 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u123 Z3243 123),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1034,Z4096,Z1034,Z1034⟩,Z1637,Z2610⟩,⟨⟨(R u106 Z460 106),Z3446,(R u106 Z460 106),(R u106 Z460 106)⟩,(R u57 Z1223 57),(R Z1849 u108 108),Z2736⟩,⟨⟨(R u6 Z644 6),Z3948,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1408,(R u57 Z2081 57),Z2839⟩,⟨⟨Z872,Z4020,Z872,Z872⟩,Z1530,Z2395,(R u123 (R u121 Z3026 121) 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3273,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1089 70),Z4125,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1722,Z2651⟩,⟨⟨Z507,Z3689,Z507,Z507⟩,Z1309,(R u6 Z1918 6),Z2768⟩,⟨⟨(R u7 Z691 7),Z3968,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1424,(R (R Z2193 u59 59) u171 171),Z2860⟩,⟨⟨Z900,Z4039,Z900,Z900⟩,Z1550,Z2421,Z3072⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3303,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1130 7),Z4149,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1763,Z2667⟩,⟨⟨Z564,Z3905,Z564,Z564⟩,(R u123 Z1355 123),(R u7 Z1965 7),Z2793⟩,⟨⟨(R u71 Z732 71),Z3984,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1480 u89 89) u125 125),Z2304,Z2896⟩,⟨⟨Z937,Z4058,Z937,Z937⟩,Z1575,(R u112 Z2485 112),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3207 u122 122) u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z994,Z4081,Z994,Z994⟩,Z1621,Z2579⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3375,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1194,(R Z1822 u164 164),Z2693⟩,⟨⟨Z616,Z3933,Z616,Z616⟩,Z1389,(R u112 Z2039 112),Z2819⟩,⟨⟨(R u1 Z808 1),Z4008,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1514,Z2363,(R u57 Z2924 57)⟩⟩,⟨⟨⟨Z161,Z3247,Z161,Z161⟩,⟨Z1041,Z4100,Z1041,Z1041⟩,(R u1 Z1644 1),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z474,Z3498,Z474,Z474⟩,(R u57 Z1231 57),Z1880,(R Z2750 u125 125)⟩,⟨⟨(R u70 Z661 70),Z3952,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1412,(R (R u106 (R Z2165 u105 105) 106) u108 108),Z2844⟩,⟨⟨Z878,Z4026,Z878,Z878⟩,Z1534,Z2401,(R u123 (R u121 Z3036 121) 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3282,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1097 70),Z4129,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u106 Z1730 106),Z2655⟩,⟨⟨Z516,Z3756,Z516,Z516⟩,(R (R Z1319 u89 89) u122 122),(R u70 Z1935 70),Z2780⟩,⟨⟨(R u7 Z704 7),Z3972,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1450 u157 157),Z2214,(R Z2884 u184 184)⟩,⟨⟨Z907,Z4044,Z907,Z907⟩,Z1561,Z2434,(R (R Z3076 u59 59) u188 188)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R u112 Z3307 112),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1146 71),Z4153,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1775,Z2677⟩,⟨⟨Z574,Z3909,Z574,Z574⟩,(R u123 Z1368 123),(R u7 Z1978 7),Z2800⟩,⟨⟨(R Z761 u48 48),Z3988,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1486,(R (R Z2323 u105 105) u125 125),Z2900⟩,⟨⟨Z948,Z4062,Z948,Z948⟩,Z1584,(R u57 Z2493 57),(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3219,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1000,Z4086,Z1000,Z1000⟩,Z1625,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z443 u42 42),Z3384,(R Z443 u42 42),(R Z443 u42 42)⟩,Z1202,Z1828,Z2697⟩,⟨⟨Z625,Z3937,Z625,Z625⟩,Z1393,(R u112 Z2048 112),Z2824⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4012,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1519,(R u112 (R u106 Z2368 106) 112),(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z188,Z3257,Z188,Z188⟩,⟨(R Z1051 u69 69),Z4106,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1673 65),(R u123 Z2637 123)⟩,⟨⟨Z484,Z3545,Z484,Z484⟩,Z1280,Z1886,Z2754⟩,⟨⟨(R u70 Z670 70),Z3956,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1416,(R (R (R u106 Z2169 106) u108 108) u122 122),Z2850⟩,⟨⟨Z886,Z4030,Z886,Z886⟩,Z1539,(R u112 Z2411 112),(R u123 (R u121 Z3040 121) 123)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u112 Z3293 112),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1103 70),Z4134,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1742,Z2659⟩,⟨⟨Z527,Z3824,Z527,Z527⟩,Z1327,(R u70 Z1944 70),Z2784⟩,⟨⟨(R u71 Z717 71),Z3976,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1456,Z2233,Z2888⟩,⟨⟨Z921,Z4048,Z921,Z921⟩,Z1565,(R u112 Z2469 112),(R u123 Z3087 123)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3312,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1153 71),Z4157,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1783,Z2681⟩,⟨⟨(R Z578 u108 108),Z3916,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1377,(R u71 Z1994 71),Z2804⟩,⟨⟨Z771,Z3992,Z771,Z771⟩,Z1492,(R (R Z2328 u105 105) u125 125),Z2904⟩,⟨⟨Z952,Z4067,Z952,Z952⟩,Z1591,(R u57 Z2502 57),Z3173⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3182 u190 190),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z977 u148 148),Z4073,(R Z977 u148 148),(R Z977 u148 148)⟩,(R Z1613 u160 160),Z2542⟩,⟨⟨Z368,Z3321,Z368,Z368⟩,⟨Z1181,Z4162,Z1181,Z1181⟩,Z1800,Z2686⟩,⟨⟨Z599,Z3926,Z599,Z599⟩,Z1382,(R u71 Z2003 71),Z2811⟩,⟨⟨(R u112 Z781 112),Z4001,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1500,(R u112 (R u106 Z2356 106) 112),Z2910⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3236 u59 59) u191 191),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1027 u5 5),Z4092,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1634,Z2601⟩,⟨⟨(R u106 Z454 106),Z3415,(R u106 Z454 106),(R u106 Z454 106)⟩,Z1213,(R Z1846 u108 108),Z2707⟩,⟨⟨Z633,Z3945,Z633,Z633⟩,Z1404,(R u57 Z2076 57),Z2836⟩,⟨⟨Z860,Z4017,Z860,Z860⟩,Z1526,Z2382,(R u57 Z2951 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3268,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1074 6),Z4111,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1705,Z2648⟩,⟨⟨Z503,Z3610,Z503,Z503⟩,(R Z1294 u154 154),(R Z1900 u69 69),Z2762⟩,⟨⟨(R u70 Z679 70),Z3965,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1421,Z2177,Z2857⟩,⟨⟨Z896,Z4035,Z896,Z896⟩,Z1546,(R u112 Z2416 112),Z3067⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u112 Z3300 112),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1124 7),Z4139,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1752,Z2664⟩,⟨⟨(R Z553 u140 140),Z3892,(R Z553 u140 140),(R Z553 u140 140)⟩,(R (R Z1346 u59 59) u155 155),(R u70 Z1951 70),Z2790⟩,⟨⟨(R u71 Z727 71),Z3981,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1477 u89 89) u125 125),Z2280,Z2893⟩,⟨⟨Z931,Z4054,Z931,Z931⟩,Z1571,(R u112 (R Z2482 u108 108) 112),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3200,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z986,Z4077,Z986,Z986⟩,Z1617,(R Z2564 u178 178)⟩,⟨⟨(R u65 Z396 65),Z3357,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1189,Z4166,Z1189,Z1189⟩,Z1809,Z2690⟩,⟨⟨Z610,Z3930,Z610,Z610⟩,Z1386,(R Z2033 u48 48),Z2815⟩,⟨⟨(R u1 Z795 1),Z4005,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1511,(R u106 Z2360 106),(R u57 Z2917 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u123 Z3244 123),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1035,Z4097,Z1035,Z1035⟩,Z1638,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u106 Z463 106),Z3469,(R u106 Z463 106),(R u106 Z463 106)⟩,(R u57 Z1225 57),(R Z1850 u108 108),Z2742⟩,⟨⟨(R u6 Z647 6),Z3949,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1409,(R u57 Z2083 57),Z2840⟩,⟨⟨Z873,Z4022,Z873,Z873⟩,Z1531,Z2396,(R u123 (R u121 Z3027 121) 123)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3275,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1091 70),Z4126,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u106 Z1724 106),Z2652⟩,⟨⟨Z510,Z3696,Z510,Z510⟩,Z1312,(R u6 Z1920 6),Z2770⟩,⟨⟨(R u7 Z694 7),Z3969,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1425,(R (R Z2194 u59 59) u171 171),Z2868⟩,⟨⟨Z902,Z4041,Z902,Z902⟩,Z1552,Z2422,(R (R Z3073 u59 59) u188 188)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u112 Z3304 112),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1139 71),Z4150,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1768,Z2674⟩,⟨⟨Z565,Z3906,Z565,Z565⟩,(R u123 Z1358 123),(R u7 Z1967 7),Z2794⟩,⟨⟨Z735,Z3985,Z735,Z735⟩,Z1481,Z2306,Z2897⟩,⟨⟨Z939,Z4059,Z939,Z939⟩,Z1576,(R u112 (R Z2486 u108 108) 112),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3209 u122 122) u125 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z995,Z4083,Z995,Z995⟩,Z1622,Z2583⟩,⟨⟨Z421,Z3376,Z421,Z421⟩,Z1196,(R Z1823 u164 164),Z2694⟩,⟨⟨Z618,Z3934,Z618,Z618⟩,Z1390,(R u112 Z2042 112),Z2820⟩,⟨⟨(R u65 Z821 65),Z4009,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1516,Z2365,(R u57 Z2925 57)⟩⟩,⟨⟨⟨Z163,(R u123 Z3254 123),Z163,Z163⟩,⟨Z1043,Z4101,Z1043,Z1043⟩,(R u1 Z1649 1),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z477,Z3501,Z477,Z477⟩,(R u57 Z1232 57),Z1881,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u70 Z664 70),Z3953,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1413,(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z2845⟩,⟨⟨Z880,Z4027,Z880,Z880⟩,Z1535,(R Z2404 u48 48),(R u123 (R u121 Z3037 121) 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3288 u48 48),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1099 70),Z4130,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1731,Z2656⟩,⟨⟨Z521,Z3757,Z521,Z521⟩,(R (R Z1320 u89 89) u122 122),(R u70 Z1938 70),Z2781⟩,⟨⟨(R u7 Z706 7),Z3973,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1451 u157 157),(R (R Z2218 u105 105) u108 108),(R Z2885 u184 184)⟩,⟨⟨Z913,Z4045,Z913,Z913⟩,Z1562,(R u112 Z2463 112),(R (R Z3077 u59 59) u188 188)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3308,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1148 71),Z4154,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1777,Z2678⟩,⟨⟨(R Z575 u108 108),Z3910,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1369 u89 89),(R u71 Z1988 71),Z2801⟩,⟨⟨(R Z763 u48 48),Z3989,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1487,(R Z2324 u105 105),Z2901⟩,⟨⟨Z949,Z4063,Z949,Z949⟩,Z1585,(R u57 Z2496 57),Z3158⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3220,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1001,Z4087,Z1001,Z1001⟩,Z1626,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z448,Z3385,Z448,Z448⟩,Z1204,Z1829,Z2698⟩,⟨⟨(R Z627 u69 69),Z3938,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1394,Z2049,Z2829⟩,⟨⟨Z845,Z4013,Z845,Z845⟩,Z1520,(R u112 Z2369 112),(R (R (R u57 Z2929 57) u59 59) u185 185)⟩⟩,⟨⟨⟨Z189,(R Z3261 u125 125),Z189,Z189⟩,⟨(R Z1053 u69 69),Z4107,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1679 65),(R u123 Z2638 123)⟩,⟨⟨Z490,Z3546,Z490,Z490⟩,(R Z1290 u154 154),Z1889,Z2755⟩,⟨⟨(R u70 Z673 70),Z3959,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1417,Z2170,Z2853⟩,⟨⟨Z889,Z4031,Z889,Z889⟩,Z1540,(R u112 Z2412 112),(R u123 (R u121 Z3041 121) 123)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3294,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1105,Z4135,Z1105,Z1105⟩,Z1746,Z2660⟩,⟨⟨Z534,Z3854,Z534,Z534⟩,Z1330,(R u70 Z1946 70),Z2785⟩,⟨⟨(R u71 Z720 71),Z3977,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1457,Z2243,Z2889⟩,⟨⟨Z925,Z4049,Z925,Z925⟩,Z1566,(R u112 Z2470 112),Z3096⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3317,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1155 71),Z4158,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1794,Z2682⟩,⟨⟨(R Z579 u108 108),Z3919,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1378,(R u71 Z1997 71),Z2805⟩,⟨⟨(R u112 Z772 112),Z3995,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1494,Z2329,Z2906⟩,⟨⟨Z953,Z4068,Z953,Z953⟩,(R Z1608 u160 160),(R u57 Z2503 57),Z3178⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z3183 u190 190),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z978,Z4074,Z978,Z978⟩,Z1614,Z2554⟩,⟨⟨(R u1 Z370 1),Z3325,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1184,Z4163,Z1184,Z1184⟩,Z1801,Z2687⟩,⟨⟨(R Z602 u5 5),Z3927,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1383,(R u71 Z2004 71),Z2812⟩,⟨⟨(R u112 Z784 112),Z4002,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1508,(R u112 Z2357 112),Z2911⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3237 u59 59) u191 191),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1031,Z4093,Z1031,Z1031⟩,Z1635,Z2604⟩,⟨⟨(R u106 Z457 106),Z3424,(R u106 Z457 106),(R u106 Z457 106)⟩,Z1214,(R Z1847 u108 108),Z2729⟩,⟨⟨(R u6 Z641 6),Z3946,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1406,(R u57 Z2078 57),Z2837⟩,⟨⟨Z863,Z4018,Z863,Z863⟩,Z1528,Z2393,(R u57 Z2953 57)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3269,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1077 6),Z4112,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1720,Z2649⟩,⟨⟨Z504,Z3613,Z504,Z504⟩,(R Z1295 u154 154),(R Z1901 u69 69),Z2764⟩,⟨⟨Z682,Z3966,Z682,Z682⟩,Z1422,Z2179,Z2858⟩,⟨⟨Z897,Z4036,Z897,Z897⟩,Z1547,(R u112 Z2418 112),Z3069⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3301,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1127 7),Z4147,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1754,Z2665⟩,⟨⟨Z554,Z3902,Z554,Z554⟩,(R (R Z1347 u59 59) u155 155),Z1952,Z2791⟩,⟨⟨(R u71 Z729 71),Z3982,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1478 u125 125),(R Z2299 u173 173),Z2894⟩,⟨⟨Z933,Z4056,Z933,Z933⟩,Z1572,(R u112 (R Z2483 u108 108) 112),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3205 u122 122) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z990,Z4078,Z990,Z990⟩,Z1619,(R Z2565 u178 178)⟩,⟨⟨(R u65 Z399 65),Z3372,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1191,Z4167,Z1191,Z1191⟩,Z1810,Z2691⟩,⟨⟨Z612,Z3931,Z612,Z612⟩,Z1387,(R Z2035 u48 48),Z2817⟩,⟨⟨(R u1 Z804 1),Z4006,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1512,(R u106 Z2361 106),(R u57 Z2918 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3245,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1037,Z4098,Z1037,Z1037⟩,Z1639,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u106 Z466 106),Z3488,(R u106 Z466 106),(R u106 Z466 106)⟩,(R u57 Z1226 57),(R Z1851 u108 108),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u6 Z651 6),Z3950,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1410,(R u106 Z2161 106),Z2841⟩,⟨⟨Z875,Z4023,Z875,Z875⟩,Z1532,Z2398,(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3277,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1093 70),Z4127,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1725,Z2653⟩,⟨⟨Z512,Z3727,Z512,Z512⟩,(R (R Z1317 u89 89) u122 122),(R u6 Z1923 6),Z2771⟩,⟨⟨(R u7 Z695 7),Z3970,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1426,(R (R Z2195 u59 59) u171 171),(R Z2880 u184 184)⟩,⟨⟨Z903,Z4042,Z903,Z903⟩,Z1553,Z2424,(R (R Z3074 u59 59) u188 188)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3305,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1142 71),Z4151,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1773,Z2675⟩,⟨⟨Z567,Z3907,Z567,Z567⟩,(R u123 Z1366 123),(R u7 Z1973 7),Z2796⟩,⟨⟨Z739,Z3986,Z739,Z739⟩,Z1482,Z2311,Z2898⟩,⟨⟨Z945,Z4060,Z945,Z945⟩,Z1578,(R u112 (R Z2487 u108 108) 112),(R u57 Z3122 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3210 u122 122),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z998,Z4084,Z998,Z998⟩,Z1623,Z2586⟩,⟨⟨Z424,Z3380,Z424,Z424⟩,Z1198,(R Z1824 u164 164),Z2695⟩,⟨⟨Z619,Z3935,Z619,Z619⟩,Z1391,Z2043,Z2821⟩,⟨⟨(R u65 Z824 65),Z4010,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1517,(R u112 (R u106 Z2366 106) 112),(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z164,(R u123 Z3255 123),Z164,Z164⟩,⟨Z1045,Z4103,Z1045,Z1045⟩,(R Z1661 u161 161),(R u123 Z2625 123)⟩,⟨⟨Z480,Z3505,Z480,Z480⟩,Z1269,Z1883,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u70 Z667 70),Z3954,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1414,(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z2846⟩,⟨⟨Z882,Z4028,Z882,Z882⟩,Z1537,(R u112 Z2409 112),(R u123 (R u121 Z3038 121) 123)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3291,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1100 70),Z4131,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u106 Z1733 106),Z2657⟩,⟨⟨Z522,Z3817,Z522,Z522⟩,(R Z1321 u122 122),(R u70 Z1940 70),Z2782⟩,⟨⟨(R Z709 u143 143),Z3974,(R Z709 u143 143),(R Z709 u143 143)⟩,(R Z1453 u157 157),Z2231,Z2886⟩,⟨⟨Z916,Z4046,Z916,Z916⟩,Z1563,(R u112 Z2464 112),(R u123 Z3083 123)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R u112 Z3309 112),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1150 71),Z4155,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1778,Z2679⟩,⟨⟨(R Z576 u108 108),Z3912,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1375,(R u71 Z1991 71),Z2802⟩,⟨⟨Z768,Z3990,Z768,Z768⟩,Z1488,(R (R Z2325 u105 105) u125 125),Z2902⟩,⟨⟨Z950,Z4064,Z950,Z950⟩,Z1586,(R u57 Z2497 57),Z3169⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3232 u59 59) u191 191),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1002,Z4088,Z1002,Z1002⟩,Z1627,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z450,Z3386,Z450,Z450⟩,Z1207,Z1831,Z2699⟩,⟨⟨(R Z628 u69 69),Z3942,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1395,(R u112 Z2051 112),Z2833⟩,⟨⟨Z847,Z4014,Z847,Z847⟩,Z1522,(R u112 Z2371 112),(R u57 Z2947 57)⟩⟩,⟨⟨⟨Z190,Z3264,Z190,Z190⟩,⟨Z1057,Z4108,Z1057,Z1057⟩,(R (R Z1687 u105 105) u113 113),Z2639⟩,⟨⟨Z493,Z3547,Z493,Z493⟩,(R Z1291 u154 154),Z1890,Z2758⟩,⟨⟨(R u70 Z674 70),Z3960,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1418,Z2171,Z2854⟩,⟨⟨Z892,Z4032,Z892,Z892⟩,Z1541,(R u112 Z2413 112),(R u123 Z3050 123)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u112 Z3296 112),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1116 7),Z4136,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1748,Z2661⟩,⟨⟨Z540,Z3866,Z540,Z540⟩,Z1339,(R u70 Z1947 70),Z2786⟩,⟨⟨(R u71 Z721 71),Z3978,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1462,(R (R Z2249 u42 42) u48 48),Z2890⟩,⟨⟨Z926,Z4050,Z926,Z926⟩,Z1567,(R u112 Z2471 112),(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3318,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1156 71),Z4159,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1795,Z2683⟩,⟨⟨Z580,Z3920,Z580,Z580⟩,Z1379,(R u71 Z1999 71),Z2806⟩,⟨⟨(R u112 Z775 112),Z3996,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1496,Z2337,Z2907⟩,⟨⟨(R Z973 u148 148),Z4070,(R Z973 u148 148),(R Z973 u148 148)⟩,(R Z1609 u160 160),(R u57 Z2505 57),(R Z3179 u190 190)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3198,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z982,Z4075,Z982,Z982⟩,Z1615,(R Z2562 u178 178)⟩,⟨⟨(R u1 Z376 1),Z3328,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1186,Z4164,Z1186,Z1186⟩,Z1804,Z2688⟩,⟨⟨Z607,Z3928,Z607,Z607⟩,Z1384,Z2011,Z2813⟩,⟨⟨Z786,Z4003,Z786,Z786⟩,Z1509,(R u112 Z2358 112),(R u57 Z2915 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u123 Z3242 123),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,Z4095,Z1032,Z1032⟩,Z1636,Z2607⟩,⟨⟨Z459,Z3425,Z459,Z459⟩,(R u57 Z1220 57),Z1848,Z2730⟩,⟨⟨(R u6 Z642 6),Z3947,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1407,(R u57 Z2080 57),Z2838⟩,⟨⟨Z868,Z4019,Z868,Z868⟩,Z1529,Z2394,(R u57 Z2955 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3271,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1086 70),Z4123,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u106 Z1721 106),Z2650⟩,⟨⟨Z506,Z3651,Z506,Z506⟩,Z1307,Z1905,Z2767⟩,⟨⟨Z686,Z3967,Z686,Z686⟩,Z1423,(R (R Z2191 u59 59) u171 171),Z2859⟩,⟨⟨Z898,Z4038,Z898,Z898⟩,Z1549,Z2419,Z3070⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u112 Z3302 112),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1129 7),Z4148,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1760,Z2666⟩,⟨⟨Z558,Z3904,Z558,Z558⟩,(R (R Z1348 u59 59) u155 155),Z1958,Z2792⟩,⟨⟨(R u71 Z730 71),Z3983,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1479 u89 89) u125 125),(R Z2300 u173 173),Z2895⟩,⟨⟨Z935,Z4057,Z935,Z935⟩,Z1573,(R u112 (R Z2484 u108 108) 112),(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3206 u122 122) u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z992,Z4080,Z992,Z992⟩,Z1620,(R Z2567 u178 178)⟩,⟨⟨(R u65 Z405 65),Z3373,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1193,(R Z1821 u164 164),Z2692⟩,⟨⟨Z613,Z3932,Z613,Z613⟩,Z1388,Z2038,Z2818⟩,⟨⟨(R u1 Z806 1),Z4007,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1513,(R u106 Z2362 106),(R u57 Z2923 57)⟩⟩,⟨⟨⟨Z141,Z3246,Z141,Z141⟩,⟨Z1039,Z4099,Z1039,Z1039⟩,Z1640,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z468,Z3491,Z468,Z468⟩,(R u57 Z1229 57),Z1879,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u6 Z653 6),Z3951,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1411,(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z2843⟩,⟨⟨Z876,Z4025,Z876,Z876⟩,Z1533,Z2399,(R u123 (R u121 Z3029 121) 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3279,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1095 70),Z4128,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u106 Z1727 106),Z2654⟩,⟨⟨Z513,Z3746,Z513,Z513⟩,(R (R Z1318 u89 89) u122 122),(R u6 Z1925 6),Z2776⟩,⟨⟨(R u7 Z697 7),Z3971,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1428,(R (R Z2196 u59 59) u171 171),(R Z2881 u184 184)⟩,⟨⟨Z905,Z4043,Z905,Z905⟩,Z1555,Z2425,(R (R Z3075 u59 59) u188 188)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u112 Z3306 112),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1144 71),Z4152,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1774,Z2676⟩,⟨⟨Z570,Z3908,Z570,Z570⟩,(R u123 Z1367 123),(R u7 Z1976 7),Z2797⟩,⟨⟨Z745,Z3987,Z745,Z745⟩,Z1485,Z2317,Z2899⟩,⟨⟨Z947,Z4061,Z947,Z947⟩,Z1581,(R u57 Z2490 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3211,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z999,Z4085,Z999,Z999⟩,Z1624,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z433,Z3382,Z433,Z433⟩,Z1200,(R Z1825 u164 164),Z2696⟩,⟨⟨Z622,Z3936,Z622,Z622⟩,Z1392,(R u112 Z2045 112),Z2823⟩,⟨⟨(R u65 Z830 65),Z4011,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1518,(R u112 (R u106 Z2367 106) 112),(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z187,(R u123 Z3256 123),Z187,Z187⟩,⟨Z1048,Z4104,Z1048,Z1048⟩,(R u65 Z1670 65),(R u123 Z2629 123)⟩,⟨⟨Z481,Z3519,Z481,Z481⟩,Z1271,Z1884,Z2753⟩,⟨⟨(R u70 Z668 70),Z3955,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1415,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z2847⟩,⟨⟨Z884,Z4029,Z884,Z884⟩,Z1538,(R u112 Z2410 112),(R u123 (R u121 Z3039 121) 123)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3292,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1102 70),Z4133,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u106 Z1736 106),Z2658⟩,⟨⟨Z526,Z3823,Z526,Z526⟩,Z1322,(R u70 Z1941 70),Z2783⟩,⟨⟨(R u71 Z714 71),Z3975,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1454 u157 157),Z2232,Z2887⟩,⟨⟨Z919,Z4047,Z919,Z919⟩,Z1564,(R u112 Z2465 112),(R u123 Z3085 123)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R u112 Z3310 112),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1152 71),Z4156,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1780,Z2680⟩,⟨⟨(R Z577 u108 108),Z3914,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1376,(R u71 Z1993 71),Z2803⟩,⟨⟨(R u112 Z769 112),Z3991,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1490,(R (R Z2327 u105 105) u125 125),Z2903⟩,⟨⟨Z951,Z4065,Z951,Z951⟩,Z1587,(R u57 Z2499 57),Z3172⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3233 u59 59) u191 191),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1003,Z4089,Z1003,Z1003⟩,Z1628,(R Z2593 u122 122)⟩,⟨⟨(R u106 Z451 106),Z3388,(R u106 Z451 106),(R u106 Z451 106)⟩,Z1210,Z1837,Z2700⟩,⟨⟨(R Z630 u69 69),Z3943,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1402,(R u112 Z2054 112),Z2834⟩,⟨⟨Z854,Z4015,Z854,Z854⟩,Z1523,(R u106 Z2372 106),(R u57 Z2948 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3265,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u6 Z1069 6),Z4109,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1693,(R Z2643 u113 113)⟩,⟨⟨Z496,Z3550,Z496,Z496⟩,(R Z1292 u154 154),Z1892,Z2760⟩,⟨⟨(R u70 Z676 70),Z3961,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1419,Z2172,Z2855⟩,⟨⟨Z894,Z4033,Z894,Z894⟩,Z1544,(R u112 Z2414 112),Z3052⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u112 Z3298 112),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1118 7),Z4137,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1749,Z2662⟩,⟨⟨(R Z551 u140 140),Z3868,(R Z551 u140 140),(R Z551 u140 140)⟩,(R (R Z1344 u59 59) u155 155),(R u70 Z1949 70),Z2787⟩,⟨⟨(R u71 Z723 71),Z3979,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1468,Z2276,Z2891⟩,⟨⟨Z928,Z4051,Z928,Z928⟩,Z1569,(R u112 Z2475 112),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3319,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1158,Z4160,Z1158,Z1158⟩,Z1798,Z2684⟩,⟨⟨Z590,Z3922,Z590,Z590⟩,Z1380,(R u71 Z2000 71),Z2807⟩,⟨⟨Z777,Z3997,Z777,Z777⟩,Z1497,Z2339,Z2908⟩,⟨⟨(R Z975 u148 148),Z4071,(R Z975 u148 148),(R Z975 u148 148)⟩,(R Z1610 u160 160),(R u57 Z2506 57),(R Z3180 u190 190)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474032 ok2474032)
