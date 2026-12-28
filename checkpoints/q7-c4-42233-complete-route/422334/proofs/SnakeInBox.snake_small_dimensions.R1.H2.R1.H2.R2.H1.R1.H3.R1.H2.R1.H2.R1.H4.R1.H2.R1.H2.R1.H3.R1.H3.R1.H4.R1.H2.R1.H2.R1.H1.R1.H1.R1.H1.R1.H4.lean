import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s1835067 : Store4 := (node (node (node (node (node (node (lf 141841429446674) (lf 1474612) (lf 141841429446674) (lf 141841429446674)) (lf 16174686381) (lf 62128917192777) (lf 1135039063399416012)) (node (node (lf 118208171532435) (lf 126458870415456) (lf 118208171532435) (lf 118208171532435)) (lf 12416622761) (lf 972895731106496662) (lf 1859763)) (node (lf 14966595743) (lf 140200551866527) (lf 139103322218709) (lf 3195149)) (node (lf 128104447402149) (lf 99135754527527676485877828) (lf 15772475619) (lf 3457383))) (node (node (node (lf 1695903) (lf 138550679928886) (lf 1695903) (lf 1695903)) (lf 12550824099) (lf 5704933395) (lf 140203907735787)) (node (node (lf 119307817394327) (lf 139653681234026) (lf 119307817394327) (lf 119307817394327)) (lf 105015911211163) (lf 14564384981) (lf 15571026104)) (node (lf 15100813465) (lf 104466222547104) (lf 53332690001951) (lf 3227943)) (node (lf 129204227498147) (lf 58829979623499) (lf 131407277777063) (lf 3449251))) (node (node (node (lf 7748434236364146507923) (lf 123158724870216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 30239992635415) (lf 102762974708232082422267924) (lf 9372026984762366017710)) (node (lf 120407194837147) (lf 103916399665325) (lf 122610379350219) (lf 8389501021)) (node (lf 1315075283132653602) (lf 46734412161093) (lf 140202699612367) (lf 3473719)) (node (lf 12685025453) (lf 5167996997) (lf 16175145161) (lf 109961363914776))) (node (node (node (lf 117110136348821) (lf 119861129461846) (lf 117110136348821) (lf 117110136348821)) (lf 31339772813353) (lf 47834326425623) (lf 1085498367919587536)) (node (lf 14832345243) (lf 69823216705591) (lf 68725718605909) (lf 140203706269886)) (node (lf 100617059377319) (lf 118210990497987) (lf 123710025113761) (lf 3490133)) (node (lf 11745452199) (lf 100949364644900102929465414) (lf 1071986469458690218) (lf 117659019165736)))) (node (node (node (node (lf 13020446866) (lf 138550545711156) (lf 13020446866) (lf 13020446866)) (lf 3691421747) (lf 132505178595529) (lf 1135039063399170220)) (node (node (lf 963857191877664914) (lf 139653010145376) (lf 963857191877664914) (lf 963857191877664914)) (lf 1515673) (lf 53332287348821) (lf 8389566517)) (node (lf 12819095703) (lf 12819341497) (lf 139103053717709) (lf 3260687)) (node (lf 6789194545579406164104) (lf 128106595147973) (lf 15772442787) (lf 3441003))) (node (node (node (lf 3422724115) (lf 117660227125306) (lf 3422724115) (lf 3422724115)) (lf 33538661834773) (lf 14698586323) (lf 132507192058063)) (node (lf 119307817394313) (lf 855787295844155546) (lf 123709622493385) (lf 8389615723)) (node (lf 3422871587) (lf 5033730115) (lf 123710025195735) (lf 3244331)) (node (lf 129205167055019) (lf 120410282221763) (lf 1044962122311188646) (lf 3391869))) (node (node (node (lf 46732801122323) (lf 131954818023496) (lf 46732801122323) (lf 46732801122323)) (lf 93696104730989123407757334) (lf 119311307530389) (lf 9372022478413690945710)) (node (lf 120407194820755) (lf 139100906021021) (lf 122610245066907) (lf 16980476124)) (node (lf 98967322140834) (lf 117111747322053) (lf 9371954918371161194702) (lf 3440955)) (node (lf 15906349229) (lf 13758980293) (lf 61030211084363) (lf 123155503644696))) (node (node (node (lf 954862087519273109) (lf 128657222615126) (lf 954862087519273109) (lf 954862087519273109)) (lf 12416639157) (lf 103367511405016791359471638) (lf 1085497268139327664)) (node (lf 12684861589) (lf 12819325103) (lf 53332555767837) (lf 8389533793)) (node (lf 127005875298467) (lf 127008023060679) (lf 1013431976714764496) (lf 3424599)) (node (lf 16040452263) (lf 16040730831) (lf 1941613) (lf 126455112319016)))) (node (node (node (node (lf 13423149193) (lf 116560447045686) (lf 13423149193) (lf 13423149193)) (lf 3959840803) (lf 1008921229322191048) (lf 62129856929871)) (node (node (lf 1253401) (lf 2064508) (lf 1253401) (lf 1253401)) (lf 94905178124558541550665754) (lf 53332287348761) (lf 8523800631)) (node (lf 1318945) (lf 12819308705) (lf 9298167940976811344028) (lf 3490073)) (node (lf 1400875) (lf 128107668906181) (lf 108203214782563847118798918) (lf 3482023))) (node (node (node (lf 10403094675) (lf 126456320278586) (lf 10403094675) (lf 10403094675)) (lf 93091568025196665124454420) (lf 14430134467) (lf 140203773485287)) (node (lf 7969822190145161576584) (lf 33539064504365) (lf 14564368537) (lf 8523833435)) (node (lf 11476983971) (lf 14161584323) (lf 123710025162959) (lf 3391797)) (node (lf 1053944579064430763) (lf 129206509461699) (lf 62129454243913) (lf 3383707))) (node (node (node (lf 46732801187861) (lf 119860995244116) (lf 46732801187861) (lf 46732801187861)) (lf 105015642841239) (lf 121510330671253) (lf 132507192107217)) (node (lf 981871590655615122) (lf 16980091053) (lf 999920078253801626) (lf 139104060407996)) (node (lf 30239321546787) (lf 116561924391109) (lf 9371954918370892693662) (lf 3457353)) (node (lf 3154468903) (lf 14832771277) (lf 131407546245323) (lf 131951596797976))) (node (node (node (lf 47830836387863) (lf 123159932829786) (lf 47830836387863) (lf 47830836387863)) (lf 12416639129) (lf 122610110881991) (lf 958515)) (node (lf 1302559) (lf 12819292319) (lf 139103322218715) (lf 3227907)) (node (lf 1035927981128999074) (lf 127008023109831) (lf 1013431976446263456) (lf 3359067)) (node (lf 62125695672361) (lf 14966972615) (lf 68726792478765) (lf 139649252048936)))) (node (node (node (node (lf 1679533) (lf 1490998) (lf 1679533) (lf 1679533)) (lf 12148170899) (lf 1728595) (lf 61030076833839)) (node (node (lf 84628054252200188107194376) (lf 138553901154406) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 103916399648923) (lf 48933972287513) (lf 15638143161)) (node (lf 10805829785) (lf 12416589985) (lf 1826911) (lf 3440927)) (node (lf 96218878664867) (lf 8560262138234951729288) (lf 108203214782563297027211302) (lf 3473779))) (node (node (node (lf 12013723795) (lf 139650460008506) (lf 12013723795) (lf 12013723795)) (lf 828761849185206420) (lf 8043744303020015894674) (lf 140203773485231)) (node (lf 50031738740763) (lf 12685107381) (lf 8265118743802991411352) (lf 8255135803)) (node (lf 8338730055520019054755) (lf 15235342531) (lf 140202833862815) (lf 3522869)) (node (lf 11611234469) (lf 1053955576194228418) (lf 16175145191) (lf 92369177608216))) (node (node (node (lf 117110136283283) (lf 128657088397396) (lf 117110136283283) (lf 117110136283283)) (lf 828762948696850582) (lf 990909030104334484) (lf 132507191877809)) (node (lf 6241624093) (lf 9298010295745849426076) (lf 53332555817045) (lf 17114710238)) (node (lf 56628540137507) (lf 56630687899719) (lf 123710025212121) (lf 3342673)) (node (lf 11879702699) (lf 15906611405) (lf 131407411962027) (lf 100066832859176))) (node (node (node (lf 10256632915856673923090) (lf 131956025983066) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 12416622761) (lf 122609976631447) (lf 811059)) (node (lf 86441664369572614550798358) (lf 105015911309487) (lf 121510733455517) (lf 3514795)) (node (lf 26940786663433) (lf 1035945575865450695) (lf 6913024067) (lf 3514795)) (node (lf 132503030849709) (lf 1712209) (lf 139104127639757) (lf 116560312827956))))) (node (node (node (node (node (lf 1335443) (lf 126455917625396) (lf 1335443) (lf 1335443)) (lf 16174686377) (lf 12396716473473078771788) (lf 1135039063399415980)) (node (node (lf 118209782145171) (lf 128657893703776) (lf 118209782145171) (lf 118209782145171)) (lf 12416622745) (lf 999917878962077846) (lf 1728691)) (node (lf 10671579287) (lf 140200551833775) (lf 123709890928797) (lf 3244301)) (node (lf 128104984289447) (lf 99135754527523827993837576) (lf 15504007363) (lf 3506535))) (node (node (node (lf 1695919) (lf 139650191573046) (lf 1695919) (lf 1695919)) (lf 12550824083) (lf 6107619411) (lf 132507192090831)) (node (node (lf 119309428007063) (lf 138554572243056) (lf 119309428007063) (lf 119309428007063)) (lf 102816351084699) (lf 15101272279) (lf 15571026104)) (node (lf 1008894837821505688) (lf 104465954111648) (lf 52232909938767) (lf 3375401)) (node (lf 129205167038635) (lf 58829979639883) (lf 131407143297191) (lf 3187075))) (node (node (node (lf 1220629) (lf 1638472) (lf 1220629) (lf 1220629)) (lf 93696104730989123407855654) (lf 102762974726246480931749908) (lf 8855513644349823500462)) (node (lf 102814874558611) (lf 103916399665309) (lf 122610379350171) (lf 8389500989)) (node (lf 99517413499043) (lf 112713432342723) (lf 140202699612319) (lf 3506487)) (node (lf 15906250925) (lf 5436448837) (lf 16175145129) (lf 116558433779736))) (node (node (node (lf 810733705035423890) (lf 123159664394326) (lf 810733705035423890) (lf 810733705035423890)) (lf 31339772813337) (lf 52232641372183) (lf 1085498367919587504)) (node (lf 10805813397) (lf 69823216705583) (lf 51133398294557) (lf 8523849841)) (node (lf 127005875314855) (lf 127007083520195) (lf 123709890961617) (lf 3539285)) (node (lf 12819226795) (lf 14027448523) (lf 1071986469458493610) (lf 119858042454056)))) (node (node (node (node (lf 40134926082057) (lf 139650057355316) (lf 40134926082057) (lf 40134926082057)) (lf 3959857203) (lf 132506252353743) (lf 1957999)) (node (node (lf 963870386017198226) (lf 1884262) (lf 963870386017198226) (lf 963870386017198226)) (lf 12416524441) (lf 48934106603593) (lf 7852433461)) (node (lf 14966579351) (lf 12819341489) (lf 139103053717661) (lf 3326223)) (node (lf 8560118005452542083208) (lf 119311039013063) (lf 1053968771877191842) (lf 3285391))) (node (node (node (lf 1812127763) (lf 119859250413626) (lf 1812127763) (lf 1812127763)) (lf 93091568025198314593337380) (lf 14295916739) (lf 132507192058031)) (node (lf 6789122479188201341064) (lf 846779546229620890) (lf 15101272277) (lf 8389615707)) (node (lf 11208532131) (lf 5033746499) (lf 123710025195727) (lf 3178801)) (node (lf 129205167022243) (lf 129206375243971) (lf 1071984270166769830) (lf 3416479))) (node (node (node (lf 29139004497941) (lf 138551887888456) (lf 29139004497941) (lf 29139004497941)) (lf 93696104730988573316399126) (lf 121510599237829) (lf 1974385)) (node (lf 120409073901723) (lf 12685058221) (lf 122610245001371) (lf 16980476092)) (node (lf 98967590576290) (lf 112163609419970) (lf 8265145767599913156766) (lf 3547567)) (node (lf 8707709976289488486564) (lf 14832738507) (lf 109412288176133265261609034) (lf 1245208))) (node (node (node (lf 1237015) (lf 131955757547606) (lf 1237015) (lf 1237015)) (lf 101717107974313) (lf 103367511432038939215052822) (lf 974965)) (node (lf 14832345237) (lf 12819325087) (lf 68725718556749) (lf 3162371)) (node (lf 127005875364007) (lf 118211393151171) (lf 8302034753247350751392) (lf 3473751)) (node (lf 16040583343) (lf 13893198023) (lf 68727060930667) (lf 128654135607336)))) (node (node (node (node (lf 147339658756124) (lf 117659958689846) (lf 147339658756124) (lf 147339658756124)) (lf 12282405043) (lf 1080978823360118984) (lf 62129856929839)) (node (node (lf 13745439023113) (lf 2080894) (lf 13745439023113) (lf 13745439023113)) (lf 105016045559987) (lf 48934106505241) (lf 7986798679)) (node (lf 53328528777241) (lf 12819243169) (lf 9298167940976811278492) (lf 3522841)) (node (lf 58827831877675) (lf 128106595131529) (lf 108203214782563847118798886) (lf 3359091))) (node (node (node (lf 12013707411) (lf 128655343566906) (lf 12013707411) (lf 12013707411)) (lf 103915996881045) (lf 14430134419) (lf 131407411994831)) (node (lf 7969822190145161560200) (lf 33539064504349) (lf 15101272265) (lf 8523833403)) (node (lf 12013854883) (lf 15235326147) (lf 140202833862871) (lf 3424565)) (node (lf 3020251173) (lf 129207314800843) (lf 62129454243881) (lf 3408255))) (node (node (node (lf 117108257235091) (lf 123159530176596) (lf 117108257235091) (lf 117108257235091)) (lf 105015642742935) (lf 990910679573217476) (lf 132507192107185)) (node (lf 2214830107) (lf 16980091037) (lf 990912328639266970) (lf 2089087)) (node (lf 56627600613411) (lf 1630279) (lf 1843297) (lf 3490121)) (node (lf 7449468971) (lf 15906513101) (lf 131407546245291) (lf 138548666662936))) (node (node (node (lf 47832447000599) (lf 1785946) (lf 47832447000599) (lf 47832447000599)) (lf 1515703) (lf 122610110881943) (lf 974899)) (node (lf 2214846487) (lf 17114325175) (lf 123709890977949) (lf 3350935)) (node (lf 1035927981531652258) (lf 963883583378350274) (lf 1013430876934635680) (lf 3391835)) (node (lf 1369121227842879528) (lf 16040714439) (lf 139104396091627) (lf 100067638165556)))) (node (node (node (node (lf 13691617436) (lf 126456051843126) (lf 13691617436) (lf 13691617436)) (lf 12550856883) (lf 5839167571) (lf 69826438291535)) (node (node (lf 88520954929301) (lf 139653412798566) (lf 88520954929301) (lf 88520954929301)) (lf 103916399583387) (lf 53332287234073) (lf 1900760)) (node (lf 15100813471) (lf 855787295642878112) (lf 53332690034775) (lf 3522847)) (node (lf 102816082665643) (lf 8560262142083443769480) (lf 128108608643271) (lf 3506547))) (node (node (node (lf 14161207443) (lf 116561655005256) (lf 14161207443) (lf 14161207443)) (lf 846776247694688404) (lf 1744981) (lf 140203773452495)) (node (lf 50031738707987) (lf 12685107373) (lf 104576584825608357357961290) (lf 2072701)) (node (lf 1351717) (lf 8338874188302428700867) (lf 122610245099727) (lf 3359031)) (node (lf 12684992683) (lf 1053962173263995074) (lf 132506789404873) (lf 98966247473176))) (node (node (node (lf 99516339658901) (lf 131955623329876) (lf 99516339658901) (lf 99516339658901)) (lf 855785096552431766) (lf 990910679573102740) (lf 132507057856689)) (node (lf 10805813403) (lf 1564735) (lf 68725987057755) (lf 17114710206)) (node (lf 56628540203047) (lf 56630687883331) (lf 123710025212065) (lf 3375445)) (node (lf 11879702695) (lf 8707854109071898132676) (lf 131407411765419) (lf 102265856147496))) (node (node (node (lf 100615582834835) (lf 138553095848026) (lf 100615582834835) (lf 100615582834835)) (lf 12416622745) (lf 122609976533143) (lf 679987)) (node (lf 10805829787) (lf 105015911309471) (lf 139103053766861) (lf 3547567)) (node (lf 89464347826474012186542088) (lf 1035945575865442498) (lf 6913024035) (lf 3359079)) (node (lf 11879702697) (lf 53331750412361) (lf 139104127639725) (lf 117659824472116))))) (node (node (node (node (node (lf 1597587) (lf 128654940913716) (lf 1597587) (lf 1597587)) (lf 1080961229026328744) (lf 132505178595533) (lf 1080994218401956012)) (node (node (lf 118209782210711) (lf 131956428636256) (lf 118209782210711) (lf 118209782210711)) (lf 12416524441) (lf 999917328870719638) (lf 15168323762)) (node (lf 12819095707) (lf 140200551833759) (lf 139103322218701) (lf 3162383)) (node (lf 128104984289445) (lf 99135754527527676485877768) (lf 15504007331) (lf 3539303))) (node (node (node (lf 13825851550) (lf 109963645616186) (lf 13825851550) (lf 13825851550)) (lf 6863008549520194945170) (lf 6107586627) (lf 132507192090799)) (node (node (lf 119307280490633) (lf 139654083887216) (lf 119307280490633) (lf 119307280490633)) (lf 855787295844221098) (lf 14564384969) (lf 15571026104)) (node (lf 2617548835) (lf 103366442483872) (lf 69825364451415) (lf 3457321)) (node (lf 102816082649251) (lf 58829979607107) (lf 1071984270166999238) (lf 3219847))) (node (node (node (lf 29138736029715) (lf 126457259802696) (lf 29138736029715) (lf 29138736029715)) (lf 93696104730989123407855638) (lf 121510599237843) (lf 9372026984762365821102)) (node (lf 120409073885339) (lf 139100906021045) (lf 121510733439179) (lf 114852565098911132447113276)) (node (lf 99517413531813) (lf 117111478853827) (lf 140202699579599) (lf 3522871)) (node (lf 12684992677) (lf 100344827939109294114947140) (lf 15638012073) (lf 117657945423896))) (node (node (node (lf 954848893111279762) (lf 1753174) (lf 954848893111279762) (lf 954848893111279762)) (lf 31339772715033) (lf 103367511432038939215151174) (lf 1085498367919390896)) (node (lf 12684894365) (lf 69823216705567) (lf 68725718605901) (lf 8523849825)) (node (lf 100617059360931) (lf 118211393167559) (lf 123709890961569) (lf 3359063)) (node (lf 16040452267) (lf 14027448519) (lf 1062978719843958954) (lf 123156577386536)))) (node (node (node (node (lf 11275534473) (lf 102266795671606) (lf 11275534473) (lf 11275534473)) (lf 3959873587) (lf 132506252353741) (lf 62129856929895)) (node (node (lf 963870386419859607) (lf 1917034) (lf 963870386419859607) (lf 963870386419859607)) (lf 1531963) (lf 48934106603545) (lf 8523800679)) (node (lf 14966841503) (lf 12819341473) (lf 9298167940976811344076) (lf 3277079)) (node (lf 8560118009301034123400) (lf 128107668906183) (lf 1892455) (lf 3441009))) (node (node (node (lf 3422740499) (lf 123157785346106) (lf 3422740499) (lf 3422740499)) (lf 93091568025198314593337364) (lf 14295916691) (lf 140203907735759)) (node (lf 7969714099905612644488) (lf 855786745484361882) (lf 123709622493337) (lf 8389615675)) (node (lf 11476967587) (lf 13356277955) (lf 140202833862875) (lf 3244337)) (node (lf 837765199746654370) (lf 129207314784459) (lf 1071983720075411622) (lf 3441021))) (node (node (node (lf 46731190542357) (lf 139651399532616) (lf 46731190542357) (lf 46731190542357)) (lf 105015777091751) (lf 121510599237781) (lf 111225344864161882050265136)) (node (lf 120409073868947) (lf 12685058205) (lf 999920078253867210) (lf 16980345020)) (node (lf 98967590600869) (lf 116561655931074) (lf 9371954918371161194654) (lf 3375433)) (node (lf 3288719399) (lf 15906480331) (lf 109412288176133265261609002) (lf 126454038577176))) (node (node (node (lf 30238247673875) (lf 138552827412566) (lf 30238247673875) (lf 30238247673875)) (lf 12416639157) (lf 122610110882003) (lf 958563)) (node (lf 14832607389) (lf 17114325179) (lf 123709890978005) (lf 3195139)) (node (lf 819750800968704162) (lf 127007486173379) (lf 1013431976714764448) (lf 3490135)) (node (lf 8781505959783715651750) (lf 14966972619) (lf 62129722712141) (lf 131952670539816)))) (node (node (node (node (lf 1417373) (lf 119858981978166) (lf 1417373) (lf 1417373)) (lf 12550840499) (lf 1080987069898670284) (lf 69826572574823)) (node (node (lf 84628054252200188107210772) (lf 128658296356966) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 105016045559963) (lf 53332287332425) (lf 7986798647)) (node (lf 1297054836638056472) (lf 12685090993) (lf 9298154428528259072156) (lf 3162395)) (node (lf 58827831861283) (lf 7969930299079227113608) (lf 108203214755541699262988326) (lf 3391859))) (node (node (node (lf 14161191059) (lf 131953878499386) (lf 14161191059) (lf 14161191059)) (lf 846777897163571364) (lf 14698569923) (lf 131407411994799)) (node (lf 1269787) (lf 68723570860085) (lf 15101272217) (lf 8255266907)) (node (lf 15235080355) (lf 13624729795) (lf 123710025162911) (lf 3473717)) (node (lf 3288703013) (lf 129207314768067) (lf 57731273269289) (lf 3441023))) (node (node (node (lf 99516339626131) (lf 1736788) (lf 99516339626131) (lf 99516339626131)) (lf 855785096552530086) (lf 990910679573217428) (lf 132507192074449)) (node (lf 1946378261) (lf 139100905971885) (lf 999919527894007962) (lf 115457101795695841518534718)) (node (lf 56628003282983) (lf 47834058006599) (lf 6510338081) (lf 3375437)) (node (lf 4228243495) (lf 14832738501) (lf 130307900334251) (lf 139648178307096))) (node (node (node (lf 47832446984211) (lf 126458467762266) (lf 47832446984211) (lf 47832446984211)) (lf 12416639145) (lf 119311441649815) (lf 1007715)) (node (lf 4228128799) (lf 17114325167) (lf 121510733455565) (lf 3416479)) (node (lf 1384489) (lf 1035941177416278210) (lf 1859683) (lf 3440987)) (node (lf 1369155862660497452) (lf 16040845519) (lf 132507057873101) (lf 102266661453876)))) (node (node (node (node (lf 148439304618014) (lf 128655075131446) (lf 148439304618014) (lf 148439304618014)) (lf 12282388643) (lf 6107603027) (lf 69826438291503)) (node (node (lf 101715094462613) (lf 131957099724906) (lf 101715094462613) (lf 101715094462613)) (lf 105015911276715) (lf 123709622509781) (lf 1900728)) (node (lf 10805813401) (lf 104466222612656) (lf 69825498701915) (lf 3178785)) (node (lf 129204361732267) (lf 8560262142083443753096) (lf 128108608643239) (lf 3539315))) (node (node (node (lf 12013756563) (lf 117661166649416) (lf 12013756563) (lf 12013756563)) (lf 846777897163456660) (lf 102762974726248130400632900) (lf 140203773452463)) (node (lf 10404224882845128286226) (lf 12685107357) (lf 104576584825608357357961242) (lf 8389615725)) (node (lf 29139809902627) (lf 1613893) (lf 140202699612375) (lf 3408183)) (node (lf 15906218155) (lf 1053962173398212802) (lf 15638257865) (lf 100065759117336))) (node (node (node (lf 117108525703317) (lf 138552693194836) (lf 117108525703317) (lf 117108525703317)) (lf 855784546461073558) (lf 1761367) (lf 132507057660081)) (node (lf 10537361557) (lf 34638576148527) (lf 53332555816989) (lf 17114579134)) (node (lf 10847144907794660253730) (lf 56630687948871) (lf 123710025179345) (lf 3391829)) (node (lf 12819243183) (lf 1695823) (lf 129207851638955) (lf 109962437656616))) (node (node (node (lf 100615985504407) (lf 139652607492186) (lf 100615985504407) (lf 100615985504407)) (lf 1515701) (lf 999917878962176198) (lf 111830139851395718072385586)) (node (lf 10805829783) (lf 140200551866551) (lf 139103053766813) (lf 3383707)) (node (lf 89464347826477860678582280) (lf 1646665) (lf 7181459523) (lf 3408231)) (node (lf 16174686383) (lf 62127843434569) (lf 139104396091597) (lf 119858847760436))))) (node (node (node (node (node (lf 1597603) (lf 131953475846196) (lf 1597603) (lf 1597603)) (lf 1466419) (lf 123709085573321) (lf 1135037413930401964)) (node (node (lf 819742003801809042) (lf 138553498501216) (lf 819742003801809042) (lf 819742003801809042)) (lf 1515689) (lf 1777753) (lf 8389566549)) (node (lf 14966579355) (lf 9371806279240076607646) (lf 139103322218653) (lf 3211535)) (node (lf 128104984289417) (lf 99135754527527676485861384) (lf 15772442819) (lf 3391851))) (node (node (node (lf 1812111379) (lf 116560715481146) (lf 1812111379) (lf 1812111379)) (lf 1482805) (lf 14430150867) (lf 140203907735783)) (node (node (lf 119309428007061) (lf 139654889193596) (lf 119309428007061) (lf 119309428007061)) (lf 855787295844221082) (lf 14564384921) (lf 8523849851)) (node (lf 2885984291) (lf 4765294659) (lf 52232909938719) (lf 3522857)) (node (lf 129204361715875) (lf 120410416455883) (lf 1071984270166999206) (lf 3375485))) (node (node (node (lf 46730922074131) (lf 128656283091016) (lf 46730922074131) (lf 46730922074131)) (lf 93696104703966975552176150) (lf 119311307530437) (lf 9372026984762097385646)) (node (lf 102815008776339) (lf 139100906021037) (lf 121510733439131) (lf 139104127525053)) (node (lf 94569275629730) (lf 117111747289283) (lf 140202699579551) (lf 3391803)) (node (lf 15906218149) (lf 14027432139) (lf 1080992019110232232) (lf 119856968712216))) (node (node (node (lf 954862087519248530) (lf 126458199326806) (lf 954862087519248530) (lf 954862087519248530)) (lf 31339638497305) (lf 103367511432038939215151126) (lf 1085498367650955440)) (node (lf 14832378013) (lf 12819325111) (lf 68725987057749) (lf 8523751521)) (node (lf 127005338427555) (lf 127007486189767) (lf 123709622460577) (lf 3408215)) (node (lf 12819226791) (lf 14966989007) (lf 1071985919098699946) (lf 1376296)))) (node (node (node (node (lf 13423018121) (lf 109963377180726) (lf 13423018121) (lf 13423018121)) (lf 3691405347) (lf 132506252353737) (lf 69826572574827)) (node (node (lf 963870386419851410) (lf 1966192) (lf 963870386419851410) (lf 963870386419851410)) (lf 94905178124558541550665770) (lf 53332287348809) (lf 8523800663)) (node (lf 8191210140627843104918) (lf 12819308721) (lf 8265136760400524181660) (lf 3375385)) (node (lf 8560118009301034107016) (lf 128107132035269) (lf 61029808365607) (lf 3457393))) (node (node (node (lf 10134659219) (lf 1523770) (lf 10134659219) (lf 10134659219)) (lf 93091568007182266614972436) (lf 14698602707) (lf 140203907735727)) (node (lf 7969822186296669536392) (lf 1548349) (lf 14564368585) (lf 8523833451)) (node (lf 15235063971) (lf 13624713411) (lf 123710025195679) (lf 3375413)) (node (lf 1053937981860438178) (lf 120410416439491) (lf 1908841) (lf 3359103))) (node (node (node (lf 46732801155093) (lf 117661971955796) (lf 46732801155093) (lf 46732801155093)) (lf 101717107859607) (lf 119311307415701) (lf 132507192107241)) (node (lf 837756402579759250) (lf 16980091061) (lf 999920078253867162) (lf 139104060407996)) (node (lf 1368103) (lf 116561924366530) (lf 9371954918371161129118) (lf 3408201)) (node (lf 4228259887) (lf 14027432133) (lf 131407546245347) (lf 128653061865496))) (node (node (node (lf 47830433718291) (lf 139652339056726) (lf 47830433718291) (lf 47830433718291)) (lf 12416639145) (lf 119311441748119) (lf 958547)) (node (lf 8117414157133615939732) (lf 12819292335) (lf 123709890977997) (lf 3219847)) (node (lf 1035923583082487970) (lf 127008023044291) (lf 1013431976714698912) (lf 3539287)) (node (lf 1450033) (lf 16040714443) (lf 68726792478797) (lf 138549740404776)))) (node (node (node (node (lf 1679517) (lf 123157516910646) (lf 1679517) (lf 1679517)) (lf 12148170915) (lf 1080987069898670280) (lf 69826438324327)) (node (node (lf 84628054252196339615170568) (lf 131956831289446) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 103916399648939) (lf 53332287332377) (lf 7986667575)) (node (lf 10805829789) (lf 12685090977) (lf 9298167940976408625308) (lf 3195163)) (node (lf 10994736874783114616866) (lf 8560226109437932765320) (lf 108203214782563847118569510) (lf 3424627))) (node (node (node (lf 10403111059) (lf 138550948364346) (lf 10403111059) (lf 10403111059)) (lf 846777897163571348) (lf 14698569875) (lf 140203773485263)) (node (lf 50031738724379) (lf 68723570860077) (lf 14564270233) (lf 8255266875)) (node (lf 15235113123) (lf 14161600707) (lf 140202833862863) (lf 3506485)) (node (lf 11879686315) (lf 981897982156300482) (lf 62129453998121) (lf 3473791))) (node (node (node (lf 117108525670547) (lf 126458065109076) (lf 117108525670547) (lf 117108525670547)) (lf 855785096552530070) (lf 972894631594852500) (lf 132507192074417)) (node (lf 4093878293) (lf 139100905971869) (lf 1810525) (lf 140203773386943)) (node (lf 56628540153895) (lf 56630151028807) (lf 106389051217826615441096736) (lf 3539279)) (node (lf 7449468967) (lf 15906480325) (lf 130307900137643) (lf 98967321215016))) (node (node (node (lf 47832447049751) (lf 128657491050586) (lf 47832447049751) (lf 47832447049751)) (lf 12416639129) (lf 122609976631495) (lf 811091)) (node (lf 4228112411) (lf 17114325151) (lf 139103053766869) (lf 3482023)) (node (lf 26940786663461) (lf 1035945575462789314) (lf 7181492323) (lf 3440993)) (node (lf 11879702701) (lf 8781650092566125297862) (lf 132507057873069) (lf 109963242962996)))) (node (node (node (node (lf 1433759) (lf 131953610063926) (lf 1433759) (lf 1433759)) (lf 12282388627) (lf 5704933443) (lf 132507192090855)) (node (node (lf 119307280507029) (lf 138554169589866) (lf 119307280507029) (lf 119307280507029)) (lf 105015911276699) (lf 119311441764553) (lf 1769656)) (node (lf 15100813469) (lf 104466222612640) (lf 69825498701911) (lf 3178789)) (node (lf 102815948431523) (lf 1663051) (lf 131407277777095) (lf 3252619))) (node (node (node (lf 14161240211) (lf 119860189937736) (lf 14161240211) (lf 14161240211)) (lf 1499191) (lf 102762974726248130400632852) (lf 9372026984762366017742)) (node (lf 102815008792731) (lf 16980091067) (lf 104576584825607806998102042) (lf 8389566573)) (node (lf 29140078370853) (lf 46734143692867) (lf 122610245099679) (lf 3424567)) (node (lf 11879686309) (lf 1679437) (lf 15638257833) (lf 102264782405656))) (node (node (node (lf 117110136316053) (lf 139652204838996) (lf 117110136316053) (lf 117110136316053)) (lf 1515577) (lf 52232641470487) (lf 132506789224625)) (node (lf 12684861595) (lf 34638576148511) (lf 51133398294605) (lf 140203706269886)) (node (lf 127004935774371) (lf 113812943986883) (lf 123710025179297) (lf 3424597)) (node (lf 16040468655) (lf 7449731143) (lf 1071986469458690250) (lf 116559507521576))) (node (node (node (lf 118208171548823) (lf 1835104) (lf 118208171548823) (lf 118208171548823)) (lf 101716973658265) (lf 999917878962176150) (lf 1859795)) (node (lf 12819112095) (lf 140200551866543) (lf 123709890928845) (lf 3178765)) (node (lf 97318121824421) (lf 40136939708425) (lf 7181459491) (lf 3424615)) (node (lf 11879686313) (lf 62127843418185) (lf 139104396091565) (lf 123157382692916))))))
set_option maxRecDepth 524288 in
private def p1835067 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x204c3478822946b226c3478866946705a412e4a31802e00543024a2f885213dc36689a1099a072406f88ef003528b6084810d120528ae039849308d128a628585090035289e28285070035289611c823501d20192511c3d3082128862e189be8f2b1e5433e492192420e0a50fc47111b616aa50ec62f14370bfc36d4a198a8a23aa50ac4a51295283e507862f0c5a285450bc54700492856316862f14271b74508c2f70049283e36c86db0a8a151c5044a0d841608244064a0b884e128422a4a0985ea0092503c3d10cc9280e01288ed1405281601283051407151c36e49c981be134a3d2c6970f4a27243b247058f461c12500c32f077127fe074895e8f1719f44e484648e1b2004384c68b10a901e600e80790e121e2c38649fd841608aa4f6c69313d927ee4f5846493f31e0412149f7841223923afc7a10ebd27d610d86848e8b1d2c3a249f38bba0ab24f8c03d019d27be31386d893db11942c889eb82b61daa3c8c2250d091e3e3c8878e87030d6420083809247109c23e47618ec2248c11644398006001c21c4159848a056412149e98d320c8a4f3c9d5048926de00280cd136d279634183b511820a8c26a48bb84e60c8a38ec00111761c724f1c215054d278630685770b21277e16d824293bb272c34245d98bb20ab24edc4a712e52766027822e93af055c2c946f582ae19f42c986f50f2927563da873f8f421cfa4e9c7b50eff1e843bf49d18b02177a4e7c76d0ef21d0a4e6c0a7014601024e5c003000a162a4e4c7670f561e524b6c96d13791d9634b8764938f1a2c4d3476580e6119a37ec75b0d2e01cc37e876508cd270e4e1822c938b106c21e49c392d61cba4e0c437019d26fe140869c937b106c21f49bb82d216b24dcc4f10d9926de1dc84d4936b185c2c849b384da084c11a49b186b216524d7c6170b2526b613483248e7716e434e470f8e761ec438747a58d6e083433e437f88d20dfc04b46ed8f4a1bb2377c6ef003926ae03982468dff1bfc00949a98a3215ba4d3c41b134b013c21f494786b211921d2c04f0459065621789468327064c0ca84bd097602dc05d83a5074222f24d1c32f07920d3a127c12b049e08e24d0c429099d24f64d089290bfa24f24d0c6cd0d96142c4af499f8072021a494c2d31251267631581670b4d266e36c86dd05ee24024bbc37112ed26661ec801b0a0e181a4cbc43106de26542d284850c5618a40428024932b001c1b785a50b5218ac0b6499390fe26462518864931f263c42084a31079263e25284b310c526361ea834e8b6f223c42185b70fcd262e315866692f325e43f687dd004a16c431d87e892f3262c2db85b512f2225a4c5c849004a16cc31d8844931326142ff85fd11a6006c4c3c2d30d99261636486cb05a2234a4c1c267001602624c0c0fd02120c82469c4fd11a525fe17986dc92fb0b3c11b497b86ce16924bcc63b004923e631588f8929b039c1ec894c8ea31e443a849778c5216924bac575029e169a4b9c2830d3d25c6141869c92df188436c47698f421da24b6c8df08c925ae3d8876492cf0b5c16a896692d30d642c849678bfa006a385c215057208d2379c01d0de61c2a3bdc2b505211d363bd87b10e99259634085e0929f10bc4a74963865a0dd24b0c0cd05591c9e16786cc8df71bec393495f8bfa25324aec2f312611c96173872492b70fcc33349598a8a255e31d86d891b7079c01247af91b61eba4aac5b90d35254e136869e92a309f434f47318f561cc24a7c52908fd25362ff801a917322e439147118ef21c424a5c5c10d351c563d187148e2f1e9438b47258436095a37bc73502f61bdc39249498cfa1cbc3d88792928f14ec4a2c3b309a9250e2df8941850e1a7249fc6270db524f628486c88f531eac3d4493b89461a6a49cc4a10d3d24de252869a926b22e4397493385da22da37ac6f50ef924c6109826904ad24b6214892c925f0ed426a492d89da133a39cc6fb0e7124ae317802492530b4400d46f98df21d82493c22f124b1d84491c7790e6d24863a7875d8f561d7248fc7b10f5d247629e84848e431e7c390491b84e61a7248cc2730d3d1d4e37c8752922f119448ac6d50ed21e843da491384fa1a72488c6930846148c1ae8464921f0c141818024893f109c24f8480921b084c13682589217082c15a822a921312d434f490780b21152482c2cb003523be1e588ee9207109c250847e92030fcc47a48ff87e6009247ec1ab0bcd23ee0af85bf0b5123e6314802491ef187c2f348f583d60092479c3cd037a006a478c3cd09a523be1e686c891db0c0417f802491d718b436c415980ee01d40ac47818e82056e3c8878082b305640ad88b391660002474c043087d239e06684ce91cb01cc12248e382ae090a470c3590f9212dc42048df91b61d9246ec5410049236e37e875a91b3134c46bc43711ab10d400448d389f6006a468c2c90bf1233e16482c70035233611088cb84460022464c5e10bce07241e6801a918f03142fc48c5875a006a383c6390e0318dc01246ef8e0e004c3778700918718342c948c18b0e0ed42f248bf8b0e162400448bd8002004c37587a30dfd22ee3d186ea91731ec439d45f98bf617e400d48b7842a0ae4153436986d211f245ac6930b2122ce00e86ed0f4a1c1a458c707003922be199832f0bbd22b621888ab88660022454c0dd0035) (q (ReplayFast.packedGroup 6 0x15dc45a49c38d16106c246804f13861d925afc69711c92d7617686dc96b717143504b598912106c3b288df13492c5e1f684d2928f1a4c4a348b58c1a22d224ec49d162d2d5e00b80150c0d2d56349846916a727ac2ca4b518e9a0e125a7c5c107392d3616a82d700352d2e3a2867c9693272427b86cd0d920b1c1648b4787ae006a5a2c41b091a013c3b084409687103c1cd4b41865a0dea4f1c2a703760ab23ccc9e30556078c532450188522c7427688b1099e1e64269445b8a021b2436681c908b6006c1e983170ae5116e07280e908b52cfe1e5801a95a716045694b3d84da095259dc68b056a1384492c22d124a10fa59cc103010d07562c185850011062e12281d5048d058e0b182750315230e2bb88c2966f04840594b358c3e169a599c48107e2258a598c4ab12312cbe292886484e3048413880b2965b08041904b2b883a12f2594c2010cc9065e09381b3032d2c9e389876e838307041024b258e9612ea591c6f90ea9116e280845b0ae615b41f383cf0d360e3c2094b2184be1a7a58fca0b08ae13fc5814b1d885213b422a4b0d8efe1da42498b0c963712ac34f4b15954a141c58a4b198a6a14c40124b17884e115258acaa515aa2c4e1688a26962315dc3b84b0f875a104a586c3590b2219dc2324165843a0592585c15715312c261978b0787920d2a1d2c26707490da62528368885b10b40044b059506134a581c32d07120d2a57ecafd09992bfe21b821f0d09137626e8afe960316243424aff816e12f257ec10709a52bee035809682cb059412a48b181ba00c403142e581ba1162171c2e505c622c255fc20d157d29862738a6095f312c434f4421827a22f2024c421009210fa57bc15b0e052bd626b82af0d992bce44086171105107e20f84210dd92bc609881ac95df0bbc0124aed95ba17e44c24aeb883621ba574c4a715691e4e10e879295cf14ec0124ae586e20092571c40110852b862528aae95bf223c307888c95bb13f44c34adb8f962194568c28915a127f6158813f13f92b6625b8aae95af106c23342b384160acc028822c95ab17e43654a2f87da1baa4e4c4f70d9a1b240e48429145e2724074801b11de134c0188a829393072421484f708aa116425783d70696006c19789c895a7187c2d24ad1894e1a7a493c04f124e269624b89a48a171b2c366850b0bf12b3e28e8872959b128434d4acb8afa109621287709593055c4d741938e921dd40c9828e958f03b42874ac5958a214c2458840958b1224247883a95870d644f64ac185c2238a352c2890d492afe1708244957b0fcc1b94abb8eca207a55cc2e505c61bba55bc4b1156b09dc34f4ab3840e01ac12b40bb817622f2558c4b101a52abe2de869a955b2a9428585090bf224a43654aab90fe219428d88729553082c3b840d385121a7a015c0f30056034c05e4aa791261a3c4324aa58d921b3416985f8954708740b74aa18ee21eca54fc8ef06760f5c1ea86c88e2f1c5c4584a9d8d661ac44154a9b95362a74438852510c52a7628e851f10c12a6e444886f0a3621f254cc20d048506760ce85e2952f115c1968480942f151450b46038356180a54ac061059a08da549c07308d52a460808122951f07940f48138951b059c2d64a8b80460fb42f3879503592a262dd85a4950f1ab43548832950b0f9c20b49af8aee1a344d74a83820e033a519ca33111d2a0600f85508a9b162410b86848a931534010854894ff1ab4353883894fb10ac2c3868494f7042c0444a79846e08f410b8146946717ac4464a2b90fe136c4394a01932e144c229499788ae03ac2294995836e17823d8c32f068e1e823cec00304321e723d5c017019d118623082468f43177c3ca86088f3f206413b87ca8f3b01643cdc239046e07140a3479988520ed41d684c10696114a3cbc3b506751e562ef81bd0bcd1e4e10f80088ef3160c4cb47738b062652000c79f00011c6e3d0871a8ee31eac3ca476d8f561dca3a3c7ab0e8d1c663d887188e971ec43b840f98e9603e2389c74b0e251d5e3bc876c8cfb1e7433e47558f3619f238dc7970cf91c663c9867c8e071e6433e43e18eae0f821e2c755078903e638d80f88de31c6407c40138e06004a000c6f1000123f62c488fc82b31a540ac41938d6e064a01fc03d007d26de21b89b6933b1a5c515424f843a093a485c21d146523ee2c2899c91ef1a2448547a38b0223da38fc58511f51c2e13e870a8dd70f2450041418002050437587a30e3d25364a6832494ef0fd41f3866694eb198c1f4866894e70ecc1fb4a718dca214a399c7a10e651e1e3d5878694df036c18f4a6d8a3e2962535c107054d29a6206856e929b1b2c4a686cc94cf17d42fb801a8e0b0dc41fb401d8e0a0072532c1bd035d298e29986dc818f031c0044a6189b6214252fc5670cd1297633183d30ccd296e080832294b3082434b807304c6091c4e7846a94af039c00d46ed8dda00024b2c9650549073e0e781cd04852956021822c94a70afc3654a51896e1a92527c03101ba019a526c13302620a92525c1b9054929260d582a4948f0fd40124a45885e1a12521c0fb01b6048a520c11b0196043a51fc323063a03940914a3d87620cea51dc42310a12776035825a8c070ab415280df1191118e23182468c03180400c8602807f00fc4ee4a39841a0b841484a37946e1a4434b886e946f) (ReplayFast.packedGroup 6 0x2eae15582a5020a2eaa648c2a5054e068c062801a8b7716ec314836786ce16aa647c4f909ea006a646c4230a36251a645c1c50295322606f80d0990f2d3436581c70475321628c86dc99071b6c4e1825c9903205c0ab888098ff15b42b883d1082531f60e481c7047909ee02d827b14f10b2616482c7052a006c46983ad09a124761f7842f09aa24742668c7b81c23112535c02f010d0fee0868a6a86af0d5c1fd838498f307a40b6450389fe140c00d4c7789ea134a63acc75114e1aac43e4c758d4e1ac443d4c738bca177c0f281ac98e3022c0874c6f8bbe178c2c48c6d83c606b25e9cbd30d912e7e0ab85b50b2927ae1438b9e88d70d642498693116a27ac2354c6b87d60cd41db4c6981060972633c22100113196002808898c718f43704c4582063112630c0c50555317e30b880498bb04240204c5b85c208341254c598ac2047c53386649243002c4904c57894611f262ac7710f661b525bdc27304a92d0625986e3100e17042078b7b05120a1c0068b4098a701cc5aa4c5187660ed41b94c4f8b82103c2598b7b0ad20a24143800d169e0e6c196898c989b1fd410687f298970f2c1dc4c4989aa133407080ce988f005428b4c45806e033a4fbc6dd13ee1b62530ca6110a613844384c439346135426680e107aa145a620c6b513c32bdc4f0416182c2095261fc27506bb0ab4098816e86b7106c244878b0cfa0d741ad874502b130f608589c298770c0c61a4c398a8a30de31b86d8986b18e436d471183d6190a04ac209083601cc027848d04c62d7c39e87430eba1c443ab843f09ae025249ac93516bd2f8e17b8a0893ef042448049c383d2009237ac5b30de926d610489c28c83098c4fb463f8d1a26d2288c63f00461902286c50d002e14421fcc68b07f11bd634a86f4924f1a2c49349bd841626f23b0c68b0ec12c363498b0c968b1a2c5a24b598d162d624e1c26313851ec619987b0952f10ac54b49d98d1627624fbc69713ed269634589a489bb1ae426e43a58d160e92565c6b515952a2e1fa8a8a95271a5c54949b58aee26d245ac5b111692e163438b84972b1a3c5ca40498d160122159c68b05652a362c28a8c94731acc51c4ba98b122f8a5b4c631175109be1378b6895e307845784c0987d6302259cc037167125ee4bd8024973700dc5cd4c338e261d8a618c2bf0d9930be10d82fd04a930b60958be49857000c03149df8e8a277c36d46f78d16002c37b89d89853084c5128bff00062f92613c005019d309602782630459308e099816c88c311843b24c2196e21e1260fc12d028d2476217891c983b188460dc2ed0db53066001812b1449305e1048246982b001c1b948b9848e22e40bd4c13956225440314c11800a018a607c91915a2021a5a0cb4f16820e6a59ec21316793036095814698171ed43b48ad698130cd41ba4c07884614944a344eb8d0e13ac1a0843c9547095c551825a980b01ac4984c03886a1a12473c43711cd30061da84cc97ff08e40178a2486730ce41ba437b86720dea5fec0cd05552fee053806897f3106c5614bf786660d3a5fac0cd09a52fce199834a97e30ccc5db4bef841a2bda472c7710e7a239201dc7670ec900e601d80390d092fb605980b1005e023a1cec39b16820e725f5c5c317d309d434e44618d2e19ec2304b07915e2c1a5f3c80d10722b244194be584b22e3412b4be383561792161c2c10586006a5f0c281050600324e3c48d138d2f7e2498ac297bb109c250845297b70f64076801a97b308443b84bd797aa141c513895f058e1b2a5eac6cd0d920b244af4bd38bf20b5c3664bd1979e0c7c08b801a979f080418e4bcd92b22f1c5e5c0250a8e2f2617b86dc978f18f417a86da978b085c10c8008962f10a458b89a0978700ec53d4bc18d06095412c810901112efe0748062977b1fdc40387fb0b620d644f6860d10092eee5858697048609140ab80730f992c2e43388290d2a2c2a5dcc0ed01c20aa25dbc3d706952ed606f80ce976709f41924bb1859e039c3664baf81c60c825d6c0e702452eae07080d0975316042d649a9846e08ec1408146812b119c4d48094974f17045d2c4b30d352e8e2598aae974312cc5bd4b9f8b861a8a5b3c5810c6a2d9a5cec6310db52e6e08180888ca319442b74b99810a09725cbc1db06452e56211852508cd2e4e211851b08cd271627389c482c716fc0b14b91899a0fd42ef4b8f93d611a25c6c1e702dd1cb617986da8e431c843964b8b867e22f24d4c11113512e263548b10970f12343b24b85883a138421f4b838b361a12210c1a90bcd04fe09f8420970303f40474b7f8b7e1a824d3c6b50aee1d521bfc41b091a013c3458b45045a1cbc39b896b0e220dfa3b0c04f091a1d844d346fd883a1a2c24689a70a4a1bf25bec0970e1e091a5bdc5c10d452de60b685a696ef05b42d64b758852116249ac93504592cde25a8b3696e708e4184823a96e31d1412349bd883a26f25b7c3110ad92426144890896db01dc2334b3b86b226724dec04f16751bd630685770de903660ef820481af036406b89bc96d714b436e4b6982c20bbc12d4b67835217825b2c10d020e0aa25b1c53711d52d862518950964f129c4c1c28b0d3d1cd6593809687f30d6400585af009e123420d87350e5e1cdc3a8896b0df21c441c28947087e260c1fc851909ae04442b748b586b2))) (q (ReplayFast.packedGroup 6 0x358e22a8d190175358669c842900461bac2664d5f865a0dca692cd39017604146928a098a8228226aec88f10862064446888b10ca11ac3e54d5b871e0f3c2084d259a7202ec0828d19085213341e4832f1a4935660a481ca9aaf106c4f64b778b7e2dda6aac52b0049354e24a88629aa3235c2698d4f819a0022461c157118534e669c8d4b93460e4c46b84d3019a0a7c6a4c00906661a1269cc3931a721b246a4497d842625f26a4c9a31a2a35246a587ab004a235c266852b1a9b17046744d4b934623626a4c9a3004a150446b84cc9a8f351c538885c9a8f343c41b884b10da2264404820b1a8b0d6465b4d43861a15ca69cc9a30726235c2698d39003e1eac2de803f176a1b3a69dcd3b0d661abc4194d3b90721adc4504d3993460e4c46b84d3099a34e469d8d41912634fe4488d3d8dc6223a68cc0311a3134ee543801f0f560e4428c88d705b60c0c296853d0b7a34ea543ca87106e1adc44f4d3b9a3a339c01f835b066600221adccd30d0a1a7c103825f1032222c432887f06b6215269cc01f0b821eaa69bc69f062215ca69ac88f1a671b8c4494d318d1a222a3d5c34d06a200143d54d27871e0f3c1a84af387120cb41a643939a4e0e4c5798d2d19e934be68f88230d2a226a693c39315e634b4693802488d701cc235447188e20dca696c10d020a2682695c4ab0aa134a651988909a4f349c2c48d1a9a4f007c5798429000e000c05d80cf1a32005c692cd0b0695348e0d2813899a30c040124af395e60e4c003834f13460d341e7839119a2043467ac2e90049334666884d10196009417f85c10ad233a2670c9d315912c166708cf495e7001c0018af30cfe0d3c4d18017160a1332690ca7f0d6620da68dc1eb03c61782579c3931a360e44003834f1346005c57980190b8a25440a64cf599ea229a68fc68d0d22206a68eccd91121346e003834c95e72bcc68ac10d020a1342579c003004a236c06781e309a61a0c09c439387262bcc68a8391004210a40018b1708aa346606e80ce9a2f0fbc3324d1580420e4c579800700060d2c00b80cf162d344e6888890936328d4437889b13622132688c8931a1f1b9443f4d0d8ffe1b944054d0b87221152684c8030ff6201445a87f69a0f16b409986849a0b15dc2c94d0390b6106c4354d0190b215dc42b4c8199021f9267fc42f08f933f64828cfb84d208d267cc8290836209a66ec391071211f2579c393004600840038003069e268c1a680170722033c5798cd592320c1a667ccd510a92bce2a084d0872733741c980070b820d2c1e48ccf0852133429d85b9146a14ac28c8ba90b822c5c14a86cf05b616bc4488ce1112633dc3da86d50dca2bca67bc77f19bf2234432888b108618fe1ac863e946b337c51a886e99eb1a9c357889e99db223430b888a99bb0e4c00385c10699333e2a0862d199d0e4e66e8b17052a1b3c17683930a5633a64448ce91145339614082348727088466e8429162e0a5406282a1000e000c26683a707d60d2c00d892307220e4c22a8ce519d933ce453886d0a3e221a678c89319b7336c4324cef914a21ac28f888499db00840e5830f06260b9c3858bed00c533ae2c2868499d3229c373888699bb0bb4003834f13460d341e783890b7a337429588890d92224251ac68d1469339e44685771115339609786849113222445286e511092226371888899c7088434248898dd22222670c6a70d52228266fc693146933765d4851107ed336e28f887e99b31a1c42a4cd799ae33643e1849110a53366244848d0f91335e431884f092e1f1266ac4e710fd334e66986970d2a219a669c8130d26206a668c4d1052a1b3a667c4cd08520d3c1a683cf07120fda630c2c318c1316e3488c5a999b2264270887485b3005c00c82d89803088c1564619886a30020aac1550c32164a661c3cf07aa15ca4f0c57713c131a6177832297330b542ff86ca88c31d9c39e8460817710a458b86eb09a502de05b80ba88f7079c0b6416b8a8e1514634816b08f61a0410e8b9888f705ac12e8cc308f62a32634c21f004a05ac6344ccb89b22692664c62f0db5331e0078188998b115c4cb806286cf18ec1b34cbb810a32ea661c2fb18d232ec0ea8b999986002217dc30517310be617c82fb0049330e1b785ac99830b9c1534413882615ca65cc1dd0cc92bbe1fa810d11e922ae1788aee8b47151c0428305003e242c2d18cb911561212135c6270dbd0586109826b02c132fe5128065002a051a0dfc1bf040932f61f28372895b12b42818454997718ec31e80249973285c2188484996f106c347878a996b076c1024cb387b232cc190831d01ce0a2400d81bd05520a9452180fb044613c40684cb387b2070c00d80e117720a9c0ec8221040a17cc0d74a57850e0c7418f81ff14ad32c62f185df026e06b2657c2f70db532b650e86db0c5a0092655c05b046d24161668904968f282c5ee80e9168d231646284ce995310a44d088c5899a031446241598e7e1c6c2bc815892e325c44b984b70b8d248e250892290571adc35a882a929712bc4a54ca784fa2c6a652c5bd0d39259e36689670d912af62d38abd0b51328e0068394834f069c0124ca18db21b6c08685371411327e31e86da993b0af415d801a99370e843774c998cfe23f42f088d103920f343044c9785ce095264ac6891001324e31186250049) (q (ReplayFast.packedGroup 6 0x2296452885e9b6b1f5c4eb87f29b6712d44a84dab9b5627244c686c89b5709445b58dab1b6322446d7c88f1b5b1ba443f4dab8dba24ae36d85430a8224aa6afc21304da357c342812f0f35354e2a68d66958b2b1441e8d53109d36a645184e7110908ee11d8235050601924f8c68309a62bf44f84381913221b445188870702212a6d3c42f0a5213326d2c7930d0926c641c88a111361fc44118aeb041a055c2bb89b10e05368e32f83229b430fc41ba4cdd885e14a466e4037806e00224d8c15b13612bae575885e9b3f14bc26880fb0add2e461d98b90839707dc0e54d9d9386096a375c4cf09a615043754d9b90ce1d943e64d9990d21d943e74a6f81be29ba6cbc6850db627c432b80df01b60c826cac80f128e206a6c9c683151e235a5d7c0e9175d36460128a8d0011363e2ef81e50bc9363600f86469b1707ec18e4d558a5e35521c9c393017611542a18d189b1335a424041a18b1206842f24d83899a360c2694c4d941a31326c3c2e11021360e0838d1893a7212c44c886d1afa25a44e986d49afb20dc170882097032064170882e815f02cc3ce8b81015d35ae1c8838f0ad1291e27b898c91bb07f4332479189da26321c9c4cd1afe008437542938526185430788948527225c30b889c84a309446c18a47086a1e44199832f072635f427684f705262374674429384a2360c1c98d7d191e114400385c305760a4c6b581491a9309f411b4293872635f464782511b0610d41008007000a0a4c6a44d7d84a2360c52384350f220ccc196832f07260f541a88d270b8216f446e8d7d002a1444529851705d200946c2c52b07ed35f6469801b09e633a246ec43511ba35f2573cae71245360e1c983d51b0209441a784ed09ee0bb46744d6b842a35aa6c0c5c10695346e0f181dd0395291e199832f086a179468d88af054213540868a4691bb0bfc46e4d7d89aa0a7c3424d7b834617923c8c10d0f2135de46686849ad708840a44619842a1862149c29d0526072a6a6c10d0049352e11a823d043201926a1c4f3003534b607580ed04750c1e01083069a1720a403987be99fb227c425886d113222d44514a7383d61b62188c3110ae128261098cfc812b202404a87d284a30e4c1288a09021a13046bd8a73148e22ba539c251072628242608d7b021a29cc27b84ed07aa0d2c2e08ce9021a2372539c3d5131a2fdc0038a8b004928261c9835b141213b427b8a731a9931ce1098d6a94e70e4c128835b071e0f5458182f705ea29ca637c041001129ce3808a73004928264d1898d000a10d4639435b87aa28241a8425187260944276844b06b6342c0868c6f07260d6c12884f709da33a4685853b021a0e4c128802503d613b46ad8b29191d32e60f58cb89a170d6c1c9825109ee13b46a6839307aa0944504c42916120d2c0028c72860f008c183435b86b604345044cd58aea16b4673435b84a210a41c9835b000a0cbc639435b84a210a43c8839309f20f541a5835b19aa16f436c83ef09aa00fc0674cd58f220092639cb0709a91e4601081050dd613521adc39304a213e42148023003e1bac26a80cf0b7a00fa128c39307aa268c579898d17ee0d44002843507222c1c1ad84f109aa04343c8825118df15440118cd484a31204342825115a2267a3c8c435000e00142a0890f0d962d343c8435b87260f541a8839117ee263457989a306b617046a04b0d8ae21b5e188869e86b72a1c68e8005160e10d416d84d50a32043436b853d0a8214b446d890f0b5a339c1ad4b0781c204140674619858608ea1c9cd0b1a5a2c1c30c8d431aee2c341c98c73161231ba6a1c2e9160d18665838b0d0726186447380089a17352c5834c6f95de177c2f1867f0542134a583cd4307262c346be8d2d085235fc6378005004a2c5c1fa8d191a162c1a637c393161a35f4696842918de31ce1a2800898df2c2426980cf002e00545f98c72960f2c1c637834a9aff10a426684cf161234646854d4387262c346be8d2d0852008c0f581e303ba35ec4578b07075a00241c88389071e115468c8059005e015c4d0849f00360bd42a885c50292350c0e54d7d934634546bd802511ae133454583f517ee31be00c8c6e9af707ac0ce8c6e9af3239c69284cc9aef00941f68bf5886e2fd26bacd7510ba1a2c4044d758d121a1c3fc4d73890a11f42538b389ae308f468c84d297cf20c45f387da9ac7358c42f4b0b90262c2c3f04d6f910a2204441881711861f926b1c84d091621ba452c8a1109a2294437889b06b2106c2bb860d13d934e61098bff04b111ae42c884f102220ec42b87c308d6216a586cd39161a0e4c05d80cd053e358a6b6c6170da9358e2148d489a4b0cbc0044b0d8d9234e469684291a4a2c346b14d618d2220626afc213047133de64a8890961b34945438d391a5a0b6c2d78b0d1ada0c1c01181eb03ce07746b086650a3214a41c783cf146e2fcc6af889319ee1ed467686d498bf317c40149d5913e2084404886d11321f4c30b864113aa1b526afcd5f0b5935b65868b311a7135ae134879a961b349469c8d2d161a0c1c01181eb03ba356c3324d69805e0022586cd25150e34e416d85af1ad2146448c8391094216e42588a351a22227c453886d11321f4c42586170daa2c343da4d698852170458484cc9ac733a42558d629acf01640044d5f8712357a6b2c0830011) (ReplayFast.packedGroup 6 0x1924594438184023274190831d0512290a0ddc5c1161210a404a84d500b20f545f98d81191e094445788c11b1e188c32b81bb004a036607d8320812b01641ea809501b205c62de835081b301641ea809503ee09440b88b6b06a217144c28517002a039c07680d882e301641ea809503ee094416c8bf706a20d3c2e2817085b326146744171800e13042ac84f30a56156c6aa801b0f2214440b841f78b820d4204ac05907aa0944225845109ee13b40fb80950a7a14fc6748d81000a303c54b41f78b720b64674409580b213b464784f90896130c1ea825103ee1a7c4958ab1050e2a442e38345012a07b464e81b7064107de02c84ed09ee323c26083d504a233a454082010b822fcc1e48d5b0aa22ca40808649064206ec2f241ed993a0aa20b8c1f712320c840b881bb03d90cce0f281e10b590b662a08543193e009202cc059000a10d4197833307020b6426646eb958a20dc425889910da221c410885d06b2147c1068cb6872712ac2b643818d9e134c57e868505322ed216cc2d900b20cbc199834d086a0014128838118261bac2a0854315062ed4012801501b60e4c2e280d98642036436d43938dd62a0c00b853d0a86150428c8351072612c434c8a7b0db6327c4e1825b1ab9304e16c8d4095cf0fd432249d58a5e00921c0c2d900b20cbc199834d086a094419e85af09a62bf406289d519d2150429e80250f56327c57381cb0b8a2b146d78380979f1ba44474b9193da0d0e1ac88428397001c0a485c70686072a573c345068e2ac42e38c9d1486331a307c60f111d275616c825116d635023d5c215057209f40ecc2a503b20c720e5cc9d0396006a16cc6c917221eac2dc85c30b8201641978333069a0cb421a8007000a09444958ae706a20b6444949d383fa0c8216cc0170032051c4f88a8719ce14642d782d904fa28943cd8951094e027c6878a351262274a16cc017150e339c16c8bcf123227525e7cd1d0a32121c34c831f1522129c6a349d58a321a7c14489d50a7e304a573c333065a0cbc21a8007000a0d1c2e18bcf15ce1bac2a18d9695cf35c457388929ae309cc6e54bcf920a09f45e78bd1028e35c2573c5b90a322b9c25884a113a92b9e2dc851908aa1a7c1448d5703fa275429f8ae693ab34bc54389d49b97134c5378a8297231b2402c832f086a2bf45c888930f56358e68788909827303c2404b918a82287401247ab8d920164197852f04a2170421a8b910f5610d400284ab08aa304c2b9865f1aad304e21a800508aa038c60947ab8f56134a6abcbaf18252e4602c832f066614bc29580251b1e14a41288b6b0b72170421a85af09a603145c8855f1aae1584582851903fa0484332860b1126339c6b1867b1b953736245848d0f81372e421886511162f7c3e54d639ac635ae421885509321f2a6b1cd1d19ce3516421885510ca35144454d57800a304c22a4b91865e10d4269852f06661a1414c8b9093a7227c44c861713a534ae0718a90998f07ec19049ab902226ac3e14b918a560c840fe802495e70d642458d5694970aec0e5c19b039527ce20d894687930f9c1fa8664869b10d457e8b911b1e009202cc25115e61b2402c84cd0792360436e8ce91ad62c2202cc0950d922bcc02c82510a3227cc5178bf515fa34ac5b585410a7a1b6c4e18009044233ac01281a5143a0a943428c9d025e0d341c883490d3e246414488911b5a201c442886b10b6292c40f8b590fa10d36663834c9a571b246958d40914b358c4524d2b812a2bcc02c86c913e628bc5fa84d3018a2bf42e0834d1a5614ac6894dc98d5e224a6e3c88f1b8b224c6e1c6e710fd370640c89d70fcd331e2e38ab103f60a1c6634dbb903a21a44da87ce9a572ac40318455141634aa4f9c251012a36ec6a88251012a36ec57989f31197232c3424dbf854617926ddcba9099618624f9c681099627ca524c2211491186611086189b7318bc46e4da981960ab2691c3f107ea16b25a0c2210b0a348c0b3802495e70254214843713462d0436484291b760d342e08ce91b7610dc2148da9069a1704004851115e6268c6938683012a09446dc8d85004a069415684c91ad536ee214834d0b8a17041a780191b520164128814d086e1a0c33f8dbb00111d3610486f487030e043a68cfc9b771b7436d8541151e190a6d4c5bd0699292e6d4885a8c3306ac1564059812a094410a8dbb00b20f542288c8f0586292c30c40599b7610a404a821500b20e442278699161208e43428bf5025e002202ccdbb0852115402c8009012a36ec2148dbd025e1c2a6dec2150d0936ee4c6809504a2268c5fa834f002e002415c8215054a04b411d4db9819614bc2684d239a4600926d5c15b15912d065d480088f23177c6c78646812b025452386c8812b36ac3c88095035b16e467440958f2202542148dab168217046c08b09002e00641ea8cdd094213342698afd15061544001803f0046188c0d649d59a222752540c023150106b60d685e299bb10a46c184548f2302542558b1d0f2210a45a085c119b936de170881899bb2c246c14b45850e1a7a5a0cdab1a8102566d5834d0b8233a46db834d0b7a17041c88d27131a34746d5833d19ba28d46b585730a56048448c88930d3e097c5a0885d104235f404a886c968331345a086e3105e216c43587d1056a2d124eacd7d13a936de1a6839112a1)))) (q (q (ReplayFast.packedGroup 6 0x23d24d8c891136202bc616860100b234d45b586d90c861c444808df907d20fbc65182810d3e24146f0801b138207fc2b283249947171c4b884b3194530b622f80af1a692dd6259895093631314448470190a61ba442d44c5815e36ba22fc6dd0db20bd417b8700815f02bc44543f991360d6e3728880815f0d6c4b7889307f2224202fc05f050612c405743f987f2131468743f98b820d6c687845f0b86210c42a882f0fce21944d8880104160ad41fc87cb16ea2f021fcc3f9074926c642a88650836170442183590b861f9c34689b110320b840ab8bf91b661f2a5fcc99d00e609946cb876e956b12d455a4bef8eae1d524d8c95304da253c25a8437086a26c46144bc18b82170c0088289024212d4058857117da04246d14b7584e617042e18011024212d405880b30ada01ec279c4f300cd2ace24584930f852aa609084b501622fb4084831e93632f040958008929f09b42a682131abe1a145f285871ad10d6e448835b142234423dbc85510862b14673889310ca37f466d8bf88c2f001404344c1905e2aa4400435b9422170c2e085af08be0d6c26288650982222a262c42909da24b425583931a321152260ca35150e3474260884304e6339c1ac8dfd12d21df43c1875710aa106c2458771156611a2260cd1d146a2a1c1258b811361100e6c3882686b716bc2e085c31422117c1ad8c2d0806219222fc4a3085e253c23e8c090989100e16d88ab0496222a1adc5c109da24b45ba810506b5092e22e8a3519ce2a1c68e89b10806092c3ee884710762094407841b17de2b22125c9690efa1e140ad87450f6e1b54125841b1bee1dc2125c82710221304106824b08be1c0a201c45d146a37ec6ff84030c2e106c1ac87eb1be62072616cc2d10ca128c217894f19fe0fac2624c2d911628441838b311a3a22446fc83071662170c2e085af08ba28d41398ce71126210c42a888d105e337c1ac841b09161df43c18b8915521d5c103880108d228240358c2d1219317e62f880a9bff211c30b884c9bfb33b44494dfb90b2185c42f4df98042005c27783a71381284636e8c130db218bc5084df7905e083440c491d8db2247436e4df586b227826f9c20d18f72bdc5cf491d923a1c42262c4cd18f613520d0c8d3098a17ec0d043b987de0ee26f8c4f10db2190c6f8843713721b745da8df30e2137c636c84f11be137ce1f784d09be313341f787110db9033e0108005075e033c26a4de7902e20443f989a50f79190e010801f0c8524761f9891c8f2b0ecc3ca4d7f9afe379a6f7c01707b227026f6c62f05ea1b7a60fc437183d346607d8d189bd70f2c26a4de990ae13044d5428f8d5a0a3a5bac9a116ea041468c4de7934234645ba435b86b635fa288ca670a21374635b8dd0995b0bf46564de585fa1b726f1cde3108507d626181f49bc7222c42a89f310c9376e217853d1bb6304c36e862f004a0f0e29e8109020a13541e186f69bc314b4279811f0add377e1428322869b161c1da834c9bbb178434082ac9bb714f436c4759886a1d626c1c4f708521b3436482c5169a0f5c1e68d8316e937662fc84fd1baf234436640bb916202ea6adc1a313d92aa63598aa884f309e416784fb11a605140ff8d5b141208d410b817303ce0c726a5c279059e13dc46984fd028a352a6eac0e301ca08da630c147025e04b46304dd384420aaa0f1c1e3054d3746105871894d30aec64e872b14d1372e1d38dcb07b5373e3ad89c698b307f43128c58938313344e084d09b97193c1fb4d978e8a09226c2c41b102136062ff82d10da106765338625033935c664e82e90641356e13c81450311351e4e58d4384461a12693c42908a53246414820b0ff5317664e8c90895310342544787818a1cac3c380e50add268e11189a318ba0092630cc61075a1792663c0c509a9318610a8c610035065621780cd0446268c0ca82ad0a7e32a60d480248c0716241108602983f088c4d14797991e32a2254c5f500b212a23acc5870f2d12a62fa83ad09de0f6a1a7c42909520d3a0dcc1b9183d1bce4558256880720c430b8832847b016c11e43c3890a0e3423f43838de61d641c1428f856a082c147438387060e141e18402998332746234787918a134434185d70555172e3c385ca988f086c6604c43991e2682609c54111d52ff6425835910d92cb614f83af09a92a0e16388d293db088c5fe49d3886a133c26680c50752006a4d1c0cd11ce278c15384d5191e1cac07683cb0a2d1cae2778d428def302424245118766188c2ef439185d2274a1a7c4ed08a509462458ac283eb278c647401d803a1cac0fa41bb8c2e27b20d6c019188d05c6130820902ae1bda04ac27d0f35016604a82510dba06ec02c83d502e213b427b81ac839710d401280cb09a906ee04a82510dba072c0dd805907aa07dc27882d8839701641ea81bb069e10d404a825103962dac62141cb839606ec02c83d506a20d3c21a80050722349c4d180951886135427980cf01f615c20e5c1bb00b20f541a885c503ee0d3c21a8d2717ee268c581809504a2310c26a84f30196006c6bd851107ee00943d581ca925713cc2b28b2d00351e463f0886710d2204c0ab8d0489831f7c0ab88108703102c6c241bb812a094436e805909da0b6404a805907aa360400285c1161213b464784f90852094426a81bb0702033c010801f1ab6) (q (ReplayFast.packedGroup 6 0x150c56e4b9195da339a56ec02505ea1b6c31c8ce694471e9401245cb8cce288c331403f807e222a10fc5e90b9500fe0c7803f184a371a01fc5410a8600fc669827305e6246401286db1386077c12a825b0646087c0508a7a807f00fc4174abb905a1ba441b403f984a15042a188550a3200fc432841b004a0a2434f84b7090e1a742d782f50db6182c5c847a585ea30d201fc5430a82146411387a515ba2a44012898515da0bd436d81df06460c84143892905a2297c0a683cd1576134c01f8bb48f4b335c3d289dd90c621b4374886a8f4b082c345841b1a0600945f187d30db6270c31c8a87113e1dc43d2876710422b5c13989dc9a07106c105868b056a1ab43b8867d0ece1ce456b806b1a061f240128765074a205c13787e49a07082c345841b0d5a1c643ad84e7138e1ba43e84c25984a33fc51a4c25905e089c4c48d750a32340c6938cff168e2b146a5820b1ade229c612884a9adf106c10586ad0f160d6442686e51081349e4c4885d19fe2842681c98919fe340c6938d4b90de218c372886c9a4f21fc1138d751122106c10584e70d5a1c64372875b1a43271c3ea4d078faa1d944114d039422217267fc5410a8632ce0128c9985ea332257ac9b515ea2d625f4c5c517d130961ac86b3196d2d1e2e086f6844b00140038224926b1a2c61244e98d160144274843e8d8f082449a40838006020a0b5c30302d50b363638a5284f70b3413d48c38b66230a4e2c489138929c652f8b468517171414541598d2e05620c9c6b503251bae53886ea871f1a4c1c749a3819a268a620c57718811ade33886b68f23334c3c84787802a1e1a22dc4ab08b524d634589348107087c0414bc19782164a0ecc2e903b124ae277892a82d718f40b54c8d8b0a341a645c1ab19311b1e3638cb2990f0064643427b802a09ea3ccc2150f311eae17487aa93af1a544eb48c38d2a230a4e2c687138905562bb815492d31a4c4b44b9f8d2a2e7a0cec015033927ce24589f298ef14e45e44b4783922d1a5edc41d199526ee2c289ba9787123c6464b99885231da55fc691157d2c1e27b8d26957719fc6c9497d84d225f2238c3f108e129c63698d2088f311e45e14a5f83922f6a145c28b14a1293e66b8d0310d61f446778aba9037366c40d4395813e2f920c7c18f13820e52523c87f13371b9c4474395872a293c6e346f7896e1a6a208c66914ea10421cac18f15da063c054869b149e1bdc34e86dd0db237c43888643130a0a1c144899b06120fa41f78def001a12e43668397072a2c1c523843509a9293e4c4818e923b02a434d862f0def1b6448e86dd187218e437b462f8db21b74609862f0ded24d6027826312692846538885e925b219c43587e10b6624b24f0c1eb0c9123d625a87da8623039c087418f91222844054893b031e284468e80a911160c4448d886510860d6444785b110aa106c349882f0d5a206410689e11a650c4644783111a65164e25a86a4862312cc3518b6b17920bd4188840700490dfe136869c831f2844054859304be21541398c4f04fa0a2449d8c4d19a620bc40c886510021f2c4218073056a0dfa0c6c6a3094628d425a84b3001e154c0b988f51115052e101818d031e04ac645814b064a071c52f48f590aa264c40c87cb1086224c3f3841b05c20d6447a4173840606340c7812b02e607a40f386670ace0c8a508c8911b5e284468946f7885e1294012810502121bdc26a48e9806203740324825894e1f6e14586a08d6f081c33d88e9046d16461ec85908b2702a434e459187a219a21e1c18911210d3e52780aa84f316d43f341898dca224a054c34f139202a2067c8290fb620943df83590802002c2c840a9869e270406785c304f217141e18cff069e1b7436c860b0b5e25fc4c2828715da0bdc6268cd30d3e339c38884b907de2e646f788d30d8e0e540ff81c7160e0c9426a80a9083206240a788010e12222c2c9877d105e1dc435b888c872b00fc1dc40cf9a96171c13c834f0dba1b644c2899b15ba2bb417b871107de0fa45cc88d30d8e070c6b78699051200341ca898d086a033a6b7c69f064a12dc0914d4b93120d3a68cc69f015612e21dcc005086e0ee426a4cff869e02944b3834e97331b743648a31173131f60e386ca8107020c5f24279869e09e44e0c4f10d9226e42788add125223bc1e98d9f138109e66e282790b86223a4b9cb23087909e613c85c1111d09e61a789890b8d029614089850e4e352c13c88d312e6029463e4b999a2a27024b3c967130a09f456e82cf0e4e234c4b88af7838e31f457b823492cf2e64469896695ef00cc032434f869e222a3bdccd30ef61d243bf86e91add26c640386e90ffd24b666987910f022c2a262c26104ce1ef21c7caf712d10d3e44880af098a26c46d784ed069e0e3c2b7892d01f635fa262c4c51121337e1bb83f6898b26c4262842909da2d446bf8b0915f926c60578cdf13620f0e21783c2936326c467f8cdf19ee02bc6c388910b8a313441786ad111e21543f3881910ca106c37a8d189b0f22440578cff19a626c46268cdf19ee16bc4478855105e210c43286ad06b2106c4f0c9e11a33117c4464cff92fe337e0578d409147228c30a88a697f32fe44474ca380423632616c3d90c112fe630a889296a310a427684ab08a523d60ab8bf88b232d442c843c38dba247436c83c31872) (ReplayFast.packedGroup 6 0x943118b05073a16bc42a84a99086339c40c88651116200420d8209071d0e7603a80a517ae0d440a5835d1aaa19240128623160a339c1f7840b0c160e0453a85e9073a223425487890b9a06441528683099a24ac34d44a999ce1dfc43288431116206445987e6873b29a418b869c87030804395856f06321a721a8c075014a2f5c6ba814b00220d442d7835d073a2c142548d55183e022c52080250c0e2d5c4798381193a0a94103885519ce210c432888b1bfa2ce21c0c01909de0e02303c40b1652016439589d30ade0ddc08f8dcb003512a65e0852f0e110e762548c5d0d021a0c6aa839d0c3a00921aec21b04e62ad4392825517360d721a8c0a517ae164c48d8d55183e0d440458a41004a102c333866104021cac303838193a60e9c1c043519aaa1874012840b0f0e19820a5c5c3029623d40074173850e05cc4f542c385860a5452f83cd09a109e613c888a83ef06a4254835103ee3774066875886a317d45338351018a30043ac4cc997360ab2663c5630d351d663018759001123ce53288f3000e00941c0c37707011e1e3c38a669673106c1c7464980421874324455d8aba1a6a411c72b13a51f5642f886f1046202c4da87d480eb029459c803f807e200403a882e98b70a1c6c54709851204843844c5981c60c92554c2891551229e48c82e704e6157c19188a703b60092409cd8510252ce60528b0f86ca350249ac20912691c4639588c48c5f03fc0108d15161e15aa30ec4890196307c30c80088913007c010861c86cb13c461840a5814a0d9429e84891bb618bc34d4489814a0d9429e818f1b6214f436c84890dba213417e871112020fbc59c4231809e08c251fc1fd05de28fa5fdc017002a18224d1c223019a009402081e301d22fea1b2cc591a250656252842f08fa11fc1b28361160210bc0048d69032a0ba44d14c599312371a625c6e7112530fe1758cf4986b098c4ec4be38042007c0658009039606bc1e581ec859b0b3461848258b8620920f1c1e305552ce62178d7309a92c061108b00964710bc23e847f17c60d9459c4415882a20ec24b87c0882b125424d87c2873710bc23e847f18122c8a1ccc39b07320f3c20a4b399672300e26a8c4b099d2fb62e3869a80d303a40344be3885e11f423f833516472ce426a41c5838a0532470c1c911c11ede1eb8350891337643db43c396462692052cbe30912029443f8be313120f0a4a0c5c312812f8e2448dc717aa36c25f0cbcf11212f5617682bf186213ec5cbca57059923661d988d897231a6c55dc28909712a0e43f86e9112127763da896d8ed2378a4b3c41b12d923c60dc8147038a27b2470c609185a23c2459c359173d22ae4f181ae914f086c12a484d8a860c0436e47b78d922a0c365461d876a072a30dc3b50bcd163e5ea84fb09fa233c4af86ca84bb086c12b8c3f04b914462c38c02873b0ecc66385108497082440c40a5943a304c05285430049029650e8cd10db901d60c7852d00ea02946a040759116063c297852b031a01d442a418d84fa246410988ab04aa157c5cb802480eb21940c7852b073a029468e852d0dd628d428c841b112606344f987670ede1da43a287b51032083417087710daa15e42bd858f0c36187462d807700ea22ca0c6c0a504fa063c296852b0a5e203c01282e1031a07f42d785c304963164254890506491c2625a8bec873b1704259840f0d462f841ce46eb8d5a1acc4534489911600fc2448b91112200fc2448d110aee2e440c785410a861bac5f1889f186a0092375c18f0a82150c6598dae8913222c4008709091202946744489905e1c240c786eb0aa2122448d891917d616bc2e084b904f623843db448990ca02940c787091a3a215451a85190836122442a86870d5a106c3848a35031e146448985c1158a21fc40c820d0f160d64372884c8dd7215438480a5031e043408589311a96347451a818f0a32106c6888489910e229c41086eb09121acc5ad8b470fa5253e3af843e91c3253c33f85108e1302940c785190a82150c6648709157620d2052c0a512cd1c26384895119fe277466988e09a7f1df45cf48e18836121c68e88910d5a2f3c40b820d16b623843c5470985e62cf438480249a4f12dc3e54cff8e022172664ccff031d2dee1038b7b189905861818160984b0a042e2869c96b708345f7876495bb0c0c664470983d21b6a01fc18f007e1c24417852d0a5614bc28c888b172219e442a889316b634fc1138067001e089c448886510861f2c15a89f30ece1cc41d28add0fcd2d6e1138c251a7d228e1438b5a8e131c2444547db8b861f6a384c82f031e00fc2968a350a32082c45184f10d921b3457689290e1234ec1e988551a4e219420d87550eae27cc4214d27896615cc681c3170d3d2ed630a86d49147082c0c7803f0a5a28d4295852f0a32089c6ba8855176a21b4453841b0d661d543b887570f6627cc42584b3184a228c36a89191af9309603385c101652ed6297852b0a5a146469a86ad044e21546ba820b146a019c432841b0eaa1d5c4f98bb50b82210a5dac0b3146a106c6e687550eae378a059c4b3081e27ac03dc00d0739019e2c98121051212d45a385c300222fb405980b100f6009403381fd05de2eba56ec5c302970a1c0a589ea807f063c01f8b9115ba33a44c48d1294b70a1c1018a770aa2043452d4add8a82))) (q (ReplayFast.packedGroup 6 0x27540cfc62b03fa262c52e85611ae1063e033818f007e04343c4852f19d1063e033803f033e063c21a8437085e078c00484fb0aa1078e264842f086a1a0c01f852b0586235a0c7c19f15da019c01f81e3031e13ec012418f807e019c0cf8aed05f2078c0128aed03c616fc0c78d2285f30b640f18024833f019c01f8d410f1230c417382e909860094573819f07e22ddc16c40c5818a01d216cc3f107ea1692161c025034a0ab40f381eb0b7a0b061b98a8c83c72d9c31a81a90bce132c1da88e103c507e62a88ae50739076e46688ab0559057e0ef81db0b4d03160f081e50b4d019e01f80c506ca019c33f85830b0a16040fc85b90582057c00442c1801218a40fb8c1e80cf031401f806703f216e4314840b0702199a0fccb0f0189072e3da81ad8e7e06864008865103219043e5419b86e2315a0c7c9f502d905264d5884e815b217c690886e80cf031401f80670b7202b40a48007044223ec01280cb180610bc34e869b09660dcc2d4813105560c241564149807e031403380ad0b72235c0af8009099a208c2778c9d0402052401282eb130229020a4c5b903f2331c4c540ad8b72187c56980ad0e22208c217819a815b068c2fb85e080cf031401f8067015a001c0a4842f128606842de8373035a00945a087ab038a063a0d6c221000e000c00f82eb0c8a12a20d0c64903371a6c2598372831f0884095812d0b5a0b24152414989fa02b646b80c506ca019c01f80ad0c0216fc6de815f02920024411801914960aec01280cb1982057c00485bf1b7a05241b2860109aa133c19a872b0ace066c68d82a8815b019c0628365007e235c3248dbd02be0024266833509de1cac0e5801f03ce18045258c9d14ae0522033c03f00ce000c00381a10b7a1d6421783730c1e00fc062806703421d6421785bd0b7e0d940c782f903560884003800301960aac1578c8b0b4202b409c82c3058231820d0c03f018a0d9403382d9031d02b607f810905b600fc1cd8011034212d431784f30159068642a88651002206436387ca831f1874303406791ae00fc062836500ce1c440c781a111ce356c0128a5f16cd068600483b5004a18d43d0418f8912232a062c03f0342163c062867f0b0a16040ea80cd11ce057c26a81ad00460e9c28b415f819a0fac47340c5807e06842dc80c506a2000c003822111f6131c010862912ee063c4bd85a502be05a40958131197a0044047870b0cce0c4c187830b0d460aac1a784b886a300fc0d085b911ae131c31483510b4a13541b68d4e898f0684062803f0b720b6617581e6834300fc0d08023098e19fc2c185850b02002406688e709aa0f2c16c81ad0a2f145c0d780ed13d90b660d084c70cfe00fc2c285830012033426a88e70796160401188cf13da299416c44c7898e33a227dc3b309f513f61108ceb007d13ee31988fc898f13f411086851862131c0cfc22109f6234c467819f055513f606281a111ae23a43428b2d00110fae6f589b68343068467441e7873a236c48085a6834300fc2e680c5007e23a40f38007044233ac52281a105920fac2de83731b2216b406581310556233c27d88ef09a10fae062803f03ce088467581a10592169c17588da859307ac32241a184420b240d081ab0d9e231c15541e791d22354474871f0d0a27d414f84cf09aa13f41f58009066a159c0f581e70b590fae1f5800891d310dc6a1471f801210d434284cd053e13f426a83eb066a1922062c03f11d216e42c78c1f0e3e10bc0ea89770eb2031238fc8e90b1e307c01f85b903aa1c7c314818f0b4a0db41f28009149a199c18a869c8e3f163c60f803f0b72031411088fb004a032c153891b0d3a0a2418b8c70818b163c60f803f0b7203140048435099a06b45f1839d004a0d8c0fe862b0b95133626684cf01960e7419a8008818b307c38f8a670012031446b892e91d300fc462cce90f13250c166478799e621b441087d3136a20223acc22119d5092e12588008e3f18745b380248c9316a42d281e90c89181e30386028c1f3644303c635004917362c085cd09f626dc0ea45cd807e239c0ea45678c8a2dda254c5ad1b2204c46d44407911a183c44943eb8bf227921cec5a9138616921cdc3730e3e00221a8c3ef07d616920c7c5a707e616a201fc0a5007e14b45ae818e832b013c3e540b38b8623d2033c01909de231201fc0a5007e14a4251818f06ca2b4448c839b032a2c8a01fc0a5007e02940338351168e1704059852b189d0d46052806709660d4417582e9004a14ac2038b0c80f712cc451859300f50d7643289b50f950d4605280670966228c1668d4083c7078c4f68c6682e70824550406980d2078a090c41b170d01d6111896080cf029401f80a500ea019c10a870b057209f411b812105ce0d4400788e9055606e42e1817286a3164c55485c30021048615c88b7063e0484474406780ea02945eb8d7500ce0bac17382e9029600946aa885508160d4431187870c0e07da1a8c2790acd07de205852b0cce0804189872b0add019e03a80a517ae35d41a88023003e019c0a5839d10aa07dc3058625160a12a413cc279108507de03a8351014a008c00f806717ae0e7442a83791aea0d742d781f70acf2c144498ced09510e7613988a70e4a307c044435d83fa29743338d710ace1a6a1a8c075014a2f5c6ba83510c16052c1ae8d550c92) (q (ReplayFast.packedGroup 6 0x2b5400d87990062321a11dc01501d626a2096c2c50d961b341ec8215175606f4514801b047603ac09689a88e5709f40ae82cf12a21c9c4b8872b0966171a395c72b063e1b740738a908e570bdc17a8bad064a070c10242d585aa1b2a390c6b5162113ee27d84cc8e3f136420e892689f7234427d45978d2627ec2cb40598a020162388c2730e170bcc12d470984122fba1a7c15704c20824039834f0d8f273c60b4479896617045a1428588ae0f5450541878216022423c8906815703b428a408f850a0c7c19282f305ee061c04780aa8c8b1c9c0ae8a31095118d6109827d167a24c40b4802e8b5331e42d4462f8f4a30e45e5462b89562c72314c893007a21ca30ec0150a25183e27e87ca8c0f24c42e6c12b005d16ee0ea85a4833f042459e402f8f3600bc0cf4249849220622c7caeb007a150a2b3c5b91225150e2a18489109d092654c8d0b049115465c288908a97019407586d08a87122451d454182be262a29fc535094611fa04ccc33013114f613a8963004229aa29dc45508ae0f541a58005065a2a5c043810b08f91486213848108fa042c29045298a5229aa296c6af0d6221da13ac4a1084e14ea110c4a1084e033c566869f044216fc14082750a2e14b429dcb33120514b625084270a4214a6010810b12c6248a290ca6b010e115400285090695145e2138457198a00bc00289031b42120227ec0730d2e12445c944fb8d9a17ec51344f389561a6a277c85510e6136443f44cf94c221ec44384d910b9105620a884109321f22266c6cb0d920b1c51344cb907220a4406882d0fea29b43df44c98216131a19dc6810d060cea1afc36106be131e2a5803d0aa112a61ec850e8913107420d8860885b21e44428b9310d510ae1f483f50ae10fee215842c83e709f454a415d859e1b2a092c505169903d609281cd036a057439081f281e703d4079824487d717dc4ca866283c71dc44ba8242815304646ef403d807a00fc0f180a88773121c5578ac4875f16fc4df423b9a5a08ea1d3c75708d10e760658c02826304c40b6439b8a422db209bc1370d090e6644a8869108e22cc3f540c98192300a1c0c90313ee248a02cc059169218021bdc79d03a90d9610e8cea86c7167412c435188a62c2466e42f980b21a82164c63711d90b0e58485e316122fc42f342218962260a10bcb49160d07ee21484f71b061b345a48bbf08b1033e25788a2807b00f406781e38a82255a067c03d01532f1c0f1802480c71b74695831e807b0b2403182c303c62ac4214803d0aea07ec011854116ba25fc36e86d9123a02a416d860b0c6e0fbc489869d0d362a1c26a8c4d04be0a1c24384af016a24b44bc80cf11321fbc425882103ce1f4a067cc4d019e225c418877b1005033e62689b1019e1fb43e8884903ce207a067ccd30ef6033c41641fb83f600f40f180250f4a272a0fdc1e3085207ec2a08b5d042d07ee110803d0592018c16181e315620be401282f503f61b7436d800d0a3214f40ef837b1aba12bc1cc8d5706c50b265ea89c8844322fc01e406389da12ac2968b6b16de2c6a01ec1e308521a1401e80030442018c0128541042f1b641f78c4880c7078c01e82c908521a1411089c9042e087400182c315620bd45b586dd0db6146429e81df06ca2ebc03142c98f4a00942a08c36807b10a434281e3059200f41a883810a822c5c36c84f507710e0621481e305921a1401e8351044627240198aff000a0b0c558802518060bd428c853d0a5a1b6c0ef836586c61a6c2578d5c86c710a41b1860100b10d8e22c8457175a27a21a8c7a5004a15044a242c983c610a4164854100120ebc5ae8c488593078c55882f914460b221a7c1e706b219dc4ce42f983c625fc17982730a7a1b6c53d8d9c83f70a1c17a8c5b03f61b7419180e515210b2621482c303c62ac401282f500121b7428c853d1aba2ac41a284af12a23312161c1e3182632ca0fcc2f304e62a8a0f3c3590d26055c132807318422e7a0f1c5431791067e65f879a819b20a44138cf9101a2e1c3df40698082213402080690a8200fc01280c58c7a286a034c03f008201a403ac957004901a617f8c6280cf255c4764041807e019c06285830b0a160402080cb021a076a020c03f008216e448d803f008216e406285850cfe019c034894112261a7434d828903aa01d429d8473134501d62a88a81097205b42dd4069807e01042dc8067033e3552020c041007e019c034853b004a0ba44624069807e010406285810b0a160c0338a81001233a44c282bf14ca27b2020c03f018a1614340867f00ce14a429588a7128601d42de80110e1202340ea80cd11e20094020870b00d1063e4778bf480eb00fc06285810b0a160c03385290a562e941b9807511b60b242d54075831e00942d5800903c201d20c7cae703ca01d400440c580ce146401f818f0b72163c48980c50a5e14fc0f1868312361a741fd8289055e1f540fc81e71a19078e03380c50a5e00fc0c785b90a7e296c08680cb003e27d40f1861f0c322de20f1c03f031e031400f80670a5e14fc065810d0b72296c4fa81e319c6076a0fcc78710b9079e50886e510c6205c4da87c883b7007c0ed41e38b72001c0b685a906c6255455d869c818b00fc033818f0b720b6406288fb0049031601f818f0b72019c16c839d03c615441b781e703f2031400441e385b2) (ReplayFast.packedGroup 6 0x20641048d4483970c8413d83070d36072c25c427b93c2172a0e5c32105b635c43d5802514ee072c20c8d47010e12141f289010ccd072e697824b0395033669785f319ce1a6c2ff8a2900b6257c07388d31332297c26b85fd094a12dc2a18a9b11260034066852d064235c43d582db004a1024333860b07e631541cb820717ee263419886848397224c2968ce700b61dc43d98dfd0faa1b52051c91b014502b63288c548147244c34d84a912be039c07085ff1452234c2f9899914be135c051832105b602b422e84a5141e072c30588f905d616a440c89931126088c42a885f10021f5456d86d50f5e2692111c6911125072e2e5802306e225dc2d5858502d902b624384b9015a199c1c58a890b56161423d40ad85b6182c31388f9153628dc17585a9015a072c36a40a38d36121c34e805b094e2b640518543066e1a0434182070c6a1d64111827b00120d4c1b685cb0c16189c47c8a9b146e152408782db112619442968c548ca319d448b8864866f194400385830d0a0cdc13d46518bee194433f8585139a0022328c685087209ea31ac681044a17dc55e85a503d2308a2d4c82b10661ae443b4591904e1f32066cce700b634ec626871b0eaa1ed437c8757168e34ec66b8de7019a206c6cc80ad0ac30b846b6455b965e21ca254c6c90d9624a434e83150b2109ae00f8a3e830f084c1798255030e189436f826b0c5a270c0b7811b02560c8c5048c290cb213fc2b7418785e625741098ded04fe059429985610abe156c6dc8187038e2ffa16bcadd11a90a0e44386da84ff07f4634427b8b52169211ec27f047908d616786d084331b3425486ca80cb0b5c41c405b80b6210c3868d1d116a192c04787bf00ca224a047c2cf154a057456a85fb0ca10196386805b108622d44a884b31b85016e42a870d1a3a04b441788b50c9619bc1be88c510ca122c13e82cf00b6224c37388cb10fe21cc292891312a236cc09287cb0fce171c4268819042625f431a823505de06fc1928bb10aca01943688003038d016e68e870d059e09f4462837d116a192c3df89510d3a2c5456a84b90506016c08e827b0432023a46ac62512fd232e16789b91b85231638688b5118a224c5b08dc2918f30e461d8a04918b22d4325862f0f7d213603982650eca273c55f4133826621322a5c4a30d3d08ce119854a916b22d444748bf8b82244a45ac70d1a3a22ce510891304fa22ae16786cb11530b3c4af85ff0cb6316453c48a78d922b1c36548a5802a143a02ac0550011189629b86248f7f00f468e870d0c8a36cc13e82cf0e4e1efc0ae489b8dba1b6c321888787ea131a438c901090521864e784fc85070a0c65546a7863e0c940ee82048ca303ac13e8c2514f1189629c80248bef0dcc65e895a874f0e9c3aa45738caa15cc0808568815b02b440540618be622442f98a670c4a1884311802510c203fc08285f70ca2336464a889300c203bc2818d0e8ca3188444986210c3e17cc3128623004a21841788d2f111603fc086865305b60bac1928871189a20bc32887ad0e7e097c40c88e3050e1f9a328c6a70bd2200415a86c50dca135c328887e90e3194c07f8bb290df08345a58a9890c303fc0868a5f0ca2344a282c67f0bc20fbc2f244158cfe10c421783d78bc2179c1e683b685271b6436d8a1d1a990a0620a8a1519ad05161ea8456824b16fc2e1814505022f4c09283d685031174255803f0a8612d4243816188ba334c447884311161f2c446881906b222d40398b8e828b12ac25a8281090e084c0b0829317fe06040a242938b7e11742558161146a084c01f85c3025a0a04243893104b20b6c0c08ce5169a14145e98d3b11260a4c43789dd0da9051622e85bf007e150c2e185af025a0a0469c8b3d121a051416d806b144e2f4c69d8861112621be292887290c3117451a88a508ce0a4c48a416192fe14dc29c816100491efe28287be90bf1074439484d887233aa41cca310d9520c63ff88630f92271c46f8b86905b18e450b450d8f8e1ef43e687cf04121a544d3428b80d2143414382bf14a60f6452b850f05da039c1928203051621f443886e710f10a2e43f80690a1a294c1ec82bf14ae0bb43ea8855051601a4286812d1286294c1ec82bf14ae0b6c17682e7050e143c0738325040620b441c87b5112634bc41848398ebe2f6c400428b8f9601a4286894314a60f6415f8a5705b60bb41738d2f050e143c0738325040620b41458ad1158a2a6c4b687b5112620c63588bf90da920b6440889b0dce225a414cc9d172d015e02b8008904f00fc42b88750dfa135c6188ccc9047082461a4735891a1cd456b480d842609b45f2801f021205bc59e404d9baa048a023c687083a12645c2843d09d601340238b8a8af306ac6e944258af210923fac58502ce2a3c2d341c7838e051a3eac893159e21fa0c2c18506491efe5188af70c09030606084d28beb17d420686608f57327417583208f3b12d44aa40ad8b1e21bc05688df1a0d1bb62c08b3488cb1a3c2328ab31b9a20ea20fc9cf17290c9e376841f064e11023cdc423071d1e6663b87a50f13009429b8c368f0f0bb4166472b8e56244a128c41d0a4a09420ddc5250375141e13e86a287af1b342838ad4858b0f5c229423b88a611541eb88a8825b0b14366823b025a00f43bdc4f7008108ee16286cb0d9a0f6410a80030476))))) (q (q (q (ReplayFast.packedGroup 6 0x641db819d19ce088c33e873d0efa1ce45f388f71032200c56087d6833331340128d2f084e016c21788ad0d06106433f8a8f034e088c673877d0f661c6c5f3874910320b8443786d5029e317c09c8191051d02ae03e893b0946109c21784330906303c07e856d0ae2103432f80ab1301021e213842f08660084298840b010e120c2b8856907e60c6408f851507b219920b3c4a30d3e0a1c48c893b08660eec2e3840302ce14c419b416787a222b4341867f004a059c09c8333033211dc5138c7f062e1b32201c14d038a31f21ddc4a307a21a7c143825f127624640b88427085e10cc45686830b8e224c44884030a620eea201c4271122224c219842f115a1a0c19b83bb804a06941dd83e58dc6216a1e8c021023614d463f43bb8dc621e442487d1100e20d424c89bc834b069417482ad19120a9219bc021066d0e5e40b87e511061d3444241a7915a069c20a438b921e0dc44dd433786e2021c2414171979a0e2c19b8427085e22b434184190cfe21fc1dd851908da151c2a2869b0d3e00942d7825f050e1e9417a8c990db6182c0f28a8f027605c41cb88590f9e201440e82090e3d05c63e3887510a220fc3fe881502e21f8a1cbc05b0d6a0e5c40188070fae1fcc37a86e9189a1e1c40443978d6a0e5c408820906610e5e35a805b09b20f4416b8de70aee08241cb43d18eb61d8c37c874b0e72143459589d9016a0ab462643bb866e206419b86dd05ee0bd40128c3916ba109c1c5887f085e106444585a9189a016c34a8ce70e321d6c400887310aa2f6c3e543978d2a1dc438c877d0eb6275c6da87b917b61f8a1c5c43318ee298c25185331942303c4384337923211b44bf433180b6216c3ef885910ae1bd440842d78f9a21d44408ccb100509fe1d18c9a84b701f4255845b0d3d08ce556889d0dce220a03ec93d00f9080e3dd87fb18be2f7a050c35916a6251a042c7e30a4a1fc203ec07d10a902060f387fa80fb0cdc4c480810b72170c2d7843b00b60b5c03e8d2f116602145eb8b15189a339c111877d111637f46e04085916601f416b89890faa080a041c25704aa29ec001816e80fb09cc04080a10d961b24589808104e602843648919087626242dc85c300fa2ba413588a711de0f440418aa308e6021423a8025175a0fdc32b83228107020419b807d15d20b5c2e1843b04e616e40418233112626240508a531a620b6c178838b0c16324c67387d5153a10ec02d86d509821eca050c5fd0cb624a44a6407d931210ec198827312320b5c04085c11536152425c825b072e027c050807d12fa09fc01283bb071617f432d892906490eee139827f010216e416b8919090e10ec02d89890b82170c166831f064624a432f865b11de32c41fb8ce70b52224c1bb800702de2dec6a2439784b609cc21d8989010216e42e183970d92229c1c583d111ba2a8a1cbc9190102170421d84b912be0474040865b04e610ec2e085c3002234644ff8324871710ec4c486cb0d92229c1858a0684b7246404085c1087612e44c482d7153616e451a848704e6016c19b85c30022182c327865702ba294c36586c909ae096c1c5862319ce16a4449839715460b6c18686d51a321ed4021894e872f121c21d805b00d6028419182db18aa1b546058c9084b707ac0f4827f0142096a1c5c02500fa0bc455142d7810216e42e18a0f19320e2c4bf872d05ae07e431684c8871702042e183bb051222ac64c8397004a0e2c47543bb810232641cb802508762d8c4758519141e170425c895104050e5e0408caf05ee193c36e815d071714641014337931224f40f14331803200542878d80846725f410988a904662892187c47d090214840858a6b08ad0c1e33d8677084620fc3f187c7102a079c43a422399ce16a43b84203931202042e085b90b8616bc400824b0fce2064421888b02ae098434a82031126283c49e88650a862154245835913e6165c3b7860b13bd080e04085b911161a542e187e704c2055c101824305b60b84166882e840702042d785b91116170c3f3815704c2080c43f898910e61704421873d0e821d0c3ae815b0eae2b245e1888d15b62ab45ed885484071a545eb8b15105e22341708a990f0226ba0fec42310e5078e439841d10a9072e1708b5e810312a44af8081130d03363f587dd0c7e1f82051c6250db9020625480a30ca6020436d830f0d3902060518203095217cc2ff899911a6020451480cd1236244c26b824b0d3628d46738a9b0a86078c405887d11421ad40e541e399ce150c29688010397016c3b88767090e21fc42a8de30786349a066c4a90be617fc4cc88d3010228a4051865309ae1cec2b383b904be2a6c2a18273061e0a2451b82cd0b5221940e580cd1125072e1398818819b313402d87cb0eca1d9c3b7875d0e8a20044e3840303c5020625480a30cba194c4af80e701c217fc51488d30be6135c2fe845d142a1a7434d8913094e09cc4a081fd061e0b3440c8223019a1dcc04084710b56169409a816c819b16a4626885513262004673805b10e610741e187ca81031de41dd8705004a043c23a80810b75028e4a084a90be617fc4cc80a3141e03340e5827b804a131c6f641cb92be039c52f82f70641033653b88ea814712a42f980a319ce244c34d84870bfe28a402d895f01ce234c4cc8a5f0bfa246c06681cb094e2a6c44988010a5a) (q (ReplayFast.packedGroup 6 0x224c6fe825110ca264c5b089eb1002004c3f3804f137a002c21f882f0ec61c943898afa814b09cc42a87cb146617a405282171282152c4008095105d0296179821312ba09a408f825517fe061c206817f030219a2014c289005228cc3ed81468053222c673888d0bde17c43548487096a129c25884b710fe333c432805b10aa00fc42181430d26106c1ac887300a202944b387670ed600a43ae876d02b6271425d81fb0b9204a42cc4147828e16bc5288278828f2be442a803f10e613840f1888b19ce2234354869f090e12d425384b71556014443288430ece2bcc3b685c90975050e28f81a7155502be49d859309e61f2c0578ba3108502be42a8a330ace200402788650d760df40a580130fce002c04a882f08ea01a44498aa710e6156c27087350dfa01ac40c82730e49025635d801310ca0ad410586c10ec100b61b787928027004c44880af0122097c694819d168e1cec568884319ce09e404a881900be334c42a803f10e613846d9873b007e2b14052820d105e0ae435b886511161d7401640a5958a150c02d809f8eaa1d5c028409595a21cec48c8ab5156e029404a84390286027c6af4143842606fc342409584260e5404a401384be34a439d8891015e34a43f3880104be2be442a8b4710862b4464a8279007e21cc2a184e110ca122c48480130eb625ac028caab1bc5004e5c2843d009213ac028833f111a219455585f1002600042bf888b02a60282097c2130de502be26088190f961f9c133880104be34a42f4812f015e013600c82cb17a20132057c7e70f9634a413384c11032246c2e0884304be1cec44588010bd204bc498806b167a053c6738919090e16bc10984a90906303413582b91852128404180af10c904be17782f1004a1cec48c8213009a04bc4d98b73141230a41858405089a113c68b83da825f084c0a38c0d025e2434044846f0d09013639d821300320b2c1008a09135a050c0268be5166200ba057c359015e07f45aa44c18fce09943e544a996622cf46068c2889071f9c3e5826510322cf460689b2823f241418f831d023e080400d44778c4e19841f389ee88eb189c60d410388ea040c0014475806e040c002446d84e61a8a233c4ab12a905a6136821302d2119a1b2c21306ca1a142c18d6688cf095448681098212022222dc4b1182105562578aae80e30554038438389621a92038c49306b2108c349874f0ece11a44888071070510de25b80d2886b016c3ad87a7087e1b1442e44339636128426344318b3a05a4217c3fb0d09026604c843e8407080c40143c38d160f0a20ac69716b50c5e22e831681431a4c050440980fa226a0ddc5770375100e3578560850310ec140433388620cca055c0ab18ad072e10681ca879b1a54471434f8d2a0d3a1cdc697073508c6345823083b7031c0ed43bb915a36221bac8d71af10a46214829081a318c44e840c395da0102004c0c30011014e0298008806700cc0044035806a0022018c0310011001600280d081170014045400380060342044c00301110d8e3f184e10fbd039626f843e81b7039406d8578866f219c2d987e08667285c23e43298d32020c36e40398072022a18bccd310363654233894700e61f0217cc27d0d4d0b1e124830105fe1e22124c6dd0db618e43124241999a215a03cc32500f20c7a0eec6eb14fe20da0ebc45d0aa6146c1248cee837f1a0412c813517c901e60ee81be805b19e424583590d2610743b3877d13e6244423489690b2a149c016824103ae01e2160c35908461a542bb87211a7d0a4602e84f908a9092601e887880bf00444ed805e842f30bc17e86dd0db614e429b89c283f712f425d80d5065222f20eac50b058e234451486c8838b171c0e280410c0200f467484ab16a20a1c17c40bb96a213b405d40c98852032426a8d25198907164a1803e819310dc0028021019106c6080831e82730c9418e80ff1759010602084f1027106b601e8dc6808301044848139807a02b603e8dc6808302b421b807d03f600fc01e8041130a28c43668727055e24a447784d313e202d462286850272369c6e34139835a28dc44981ad189a04e441741ad84e60d8c48d41398aea06740d6891b027106b62ba819d0b3a04e41398258827304e440982e1147206b43a4413980b61c6c3a48a39103102b603e81fb007e00f4020821703aa26144a18a310d9a1c9c4f881c50d0a10d400480ad0b7a224c09c8685086a29144e08d550a562a3c160413980fa291a056c07d03f600fc0ea8217007a01044c28a3113e21a1421a800908321b3449483d3148a0b444a18727038a0abc02d819d12361a7434d87f5146e313412f8487036204e40a783170c9200941a98d9f0996224c6db8249016a134428c84070159092662682910e921cfc124431780420b646f742178d9201f41e6860503921b320fdc18f1391069e01e8892833b067401e8dc91119063e01e877b00d2085c36684b1119e063c0fd406780ce1b720d2cc3114a60bb41ec8828833b06940ce8876834b1ad4446419d8d6a21ca0b8c7d70dea20120b3cad1010f021c43f81711126059c4cd41998dca1f920b3c08700fa05c4689414d934a1f2a043c171084e016c2178433086222b43418419094624ec48c85af0d3e097c143816700fa16e463a8d2f1126224404383750156146429a8025034a31340cc813b029a) (ReplayFast.packedGroup 6 0x16340c68160808f1384023418d8b1a12ac25a8189967a0dfc136821312622ffc0c0812b101a05bc01181e9031a1b7a0c3c0710c9620bc4c882490da6128c255858f00b612cc243803d018a061c349818919fa227c43d884b0efa1e0c39083590eae082c10684691012301441041899322061c34980c500e2192c124819d0da6128c255858f00b612cc25a84870db61b7428c86250ab2157c0ef86cd055e22ec18b846b0ece1c9c62681890ee215dc6dd4189900a15dc5de4187818a222a038c071111d050e270875d0f521c841088047056e17c4362407184922234038893f111501c64c88249033a128c25584b3096a050c139858d13221a4c2bb8553094612ac25a84b3049206740a1818902ea20bc369858f007a1a742d78071030e2002038c5770d26016c105877110e61f2c0388842831320bc4c884b50da6128c255858f007a09cc5f5807d00b61fbc3ef87b906c606246e88dce83131f5c0c3cc29167a084c30341438aee1a4c03e882f0da6163c02d8487007a050c0c48755030e1d5c12f869903f625043dc8b3b0fb907ee41087bd102a20443ec89bd137e1fca0c4c82f189a083451087d8830f1a4c2c687550eae0c5c28c86df0c161a742d785c3071e1f720a1c5770d26163403e882f0da6163c02d81431032055c10687550e061d5c0ad83170a321b7c305869d0b5e34120a1c1750aee1a4c2c686d30b1e016c01e825f04fa313438c87550e0619f43ad875702b61d1418b8de90a321b7c305814310421fcc3cf8815009e2e120a1c69302ae118c2cc40a3943a028a062cc9f0145019e03380c50c4904a62518918815f20640578b31123624644a084a11a22044e2dc827304d607e44bf872d07ea1322038c00b0efa01c2057cab7103102961ea8bf28107287450c8a0280c728843f3404d8a3e146c314404b956e0e0c2e1805e805712844a8402992a2145a009ca0f10c90036006802b005202bc51985e90d7621fc3728893007a21cc4a08013009609cc48d82f3123209ac2508865009a04a4417821b0651013648c84a1128207e4179891b04e600f4109804d167a07cc041816f00361b7c003824f0c5a19541de844d089e0f6a025c02b0f9621fc51980290dca224c4a58843093600f443986bd0d7e02bc67388190096200413e895109422194211851b082a20bc15c821505da018c11b404b903228cc01486e51126252c421803d10e61afc0578209141e0294432402b956200a60578029001a1f2c01588011466012c2e0887f0dca224c4a88a0f097100ae519804b0b82210c2e187e70016215424c86bb002602bc01f8873083a1af436086bf0286013c00689bd170a026443f888d0eb61d8c2aa81130be21d2c3898b2b0dfe025c38a802a80972154057803f10e6107436186bd0d8228cc006887f0dca224c489880100962694417875b0ec6306c50e82ed16ba1d2c39c83f5190a12f449a8025016a2064085825c828f1a541048949126902be51985b9028e189c44986e5015e21fa0a3c147112600346874147946616e42f48661028e21fc0c48187105d062603383e70525061e51985b9009605fe4898800828f28cc2dc803d10e6051c2338567127605fc42a8801189a219441784e1056a1e7439d87cb04be1d820bfca1d02d7189436c414d819622da0a3ca330b72246a0a1c5ef111902ae0b58a16812b26ec6b282530b0616b2025ca33012a16e40258855007e050c439404b80962ac43e5404b8aa6012c439803d1a21012e34480910d760534009820b146602542e0884309361f9c00585b90b5e089c05588650942145c48c8275103201ac344888d111617bc0ab86951172305c5be873d00960114565813e828728cc04a85b90b82210c35d814d002612544de80290f95025635d814d0026089c2a981530f96062401e809510e604a40a18865028e210a0a9c2890d3905364a08a32828f126c4de8acd10a9050e5198b4712961f2c42a8497137904a643f84db10020ad41058c95146602ac4218b4712961f2c3b088548157082c052c423111a222c5e186930e421d9a04aca3300fa22443f380951002219410582b510fe16e44aa8acd094e21543e584e7074a1cdc05286f90299025622e80ab0ace119c3ce880110aa02543e540ab88ba17a42dc8d110c4e11dc657827a814b21fc0f1807b807a0622006ca33001a16e4057400d911a1aa45198ce7111600a43e5807b00b6215401f887303c613840558801009e029440c824b0d2a1c643ad8b850886121c6b5833d13d6103c0068b4e814b02ac03d805b146609cc0528ba1029609e2055c07b007e078c439885500b600a43e5888b19ce28cc44685f10d522d8413e886517421a4c42183590156206405285af06fd02ae24684e100e626741d38767041e1d74023407b80521f2c4458ce714662cc4255881913d61f9c0ab807b16c209f42838865174216bc039884303ce124c1ac867b16a901ee35d80ab112600a451984ab13d600343f38013166220643e5888b111a17a4400824b025221941a788430b82103c23c807b07e61982094c1570d2a12ac5668a150a2e16bc13a8ac900d63082055ca33095627ac3f38b31103200a43e5888b194e252c34d880110860d3c43285330156145c29e8b03023f13fc50540a590aa1aec01f887309c2078c01487cb1116339c2a98a3304e62e844218d6b014a))) (q (ReplayFast.packedGroup 6 0xf432241038206120204dc09b046d08b616786a705aa086e19281c30d4d076615c821516ba076450b41f9900e05c440141d39032074637e87ca8367124452c41a7928222120cbc21b192d064610982cf19f5061e1a2845282c729bc081415f8cc2198c2d385a50816103c0af8c1502d904ee3a387a90d5a0ad4344813b02c61b142f4800d030e1ba40a0c047111e18843178140830f04ec0b5c04710fd058e09d8047027a28aa0a0c1410db100060008893027a1d1c3d486ad056a1a2435d8047099e1b142f4800d1b5e25bc31086db05b6043414781910bc2178c2c383ed004a0edc1e38cb882831b6c16d810d051e131c0c883ed0bc504f600081a682770004449412790d61ba443140458db607e431b84c8801f22043748896800334f4687800f08ce12ac3a387310d5a0ad4344820b166227ac68f8ab1016623dc1168043163a01144398127103228e41708001051d049e212888a80031cc43448b31095627ac55880b3045a009c06a813d0086119c68f87a9027e00041df84e50e521b142f7819703a2074c121873f0f6a1b542558b1d16622ac42ad893b142a05ac06240458e620ad4344820b016608b447b8d1f0e8e1ab43ec87b90fd21f8c1708045084a0a3c0d98127028102ce113811b0fb2098c3dc400f9a1e2154059803f0e6209c400785b91a79003e15a820b0b261a8c3e584b3030e08c41d2800f103204ec0b187e684e30ad4344820b04be0a240ca822c816721cc42a86e30dca223c15a820b10fe1cc43ae8689044e02cc40c82731742210c0a587e700220e943e584b515a209c4432804309162e12059c9350f960a245a380b300221f9c59b826114a909ae1a28c1108ad09a646b8375145e134a129cdd70d91030646b80ed01d203041da8c6e84a313b4065852f1341093e003858903f901965ba89130b7a00fc67482cf011e019410c41dd98ea01a40ee424d9062214a124c7ed0fa2207c426886a8483027413a40298942255401440c5884e1284491848102160312108c05308a90416082800283fb17842f283ef076d07ee1cb888081ff0cdc3c840a384fa0b3c18e832501fe2ec4091405f95be028c0fd805f0c160844305805f03f607f410284070db21b6c08684c700460b641b38585128605b2108c4070db21b6c181810d0d3a009412683f10b55081602f81fd040a2e4434e420580be0e0c02f817f111e2b7c02f8227112621fc48d8a8303fa090443240a5884e128450580a508ad07f60fd805f0c16101c34d86d90db632bc4ac8a1e81af124c426405f83f6182c20386d900be2f1c50b405f8b7a210c4478407008e07f42de85bf040a010410880d700be191206bc1fd008221cc102881903fa101c30586db195e1b6428c8205008e131c01183dd10ca108c0ce804110fe123c10883f105b61a5c446824b1002184c12481a5156220bc02d84ef10aa37443aa871b032625cc3ad875701ae0ac41a0839b0ddd0926305857516ee32345588438842307f4203860b0db208142df804710ca084443f82418c161b6c16d8041034321cc3e5881910c20682038c42304c60824038421789fa273c5af420f9452297c1074211808e01941678a910d9a1b2c17c827d041f070c09c4205880e182c39641fd9122101c44780471b5907ee447888b0c1a22320c6c01d02f906261b28d5e830f0ad449a416186b2124c54941438f020f3208fc42715a2128c0b08c57090214d4094814314d6047a0b0cacd02d604a40b0416b884e128c58f4161959a329c2138ad102d60cb4581853d002e166c0b0416b89462b34653842715a2145c4cb859b06de058661580330d09050e21384a318ae120429a80c594d6185c1a584568147011c449408181d20aa203ac3fd0c220d541d1852307c1019e3f987f70f7602043eb404780ea1b6c30580750492019c023869b0d3e242448c85af04be0a1c3e5824b10321f9c53180c510ca334c4458ce700e6055c61089d680eb011c17a82f7004a01d436b842a80eb0bd40b5406792a2011e033804705ea189417b807480e31a5c47240679322011c17984a319a6019c41786d30956163c02d84b3096a00f4421888b10321f2c1ac820d133a1d9c3cc822280cf12cc03384a3008e0c0417f80250c4a1b6431682c70aa612ac25a86d30b1e0bf424381611325011e25184ab096612d424382491322011c03386db01461b7432186250a6e07940c4821b1992320a023c99104921b4c25184ab0b1e12cc25a8487007a20bc0388187008e0314445819d00b61a4c0c681fb100a34243fc87bb02861fda0fdc05b0d26063435d819d04160ad40fd884710761f042bb85eb09c2013c38c843483f7016c349818d03f60d64620888c831b06743fe883f041607ec0c6414382861df20fdc5b11115063643a8df510ed0626369858f02c106063f3811b898a1eec13287f2808f031402384ab096a128c0c48cd2808f06340c38071105e09240ce86d3094612ac2c7805b096612d401e811b0ece1d743d4888d0bd6031442280470afe2f62023c6bb00b621d442b87cd0482011c15b86c4823712d43e5818d1116244c24384ab096a1b4c251858f1322060408d86df0a321d9440c411b8d320ebc038864b0c7a18ec012811b063e0c8c165820483032cf41bf826d042624c45ff81810b990636038864b1322092436984a30956163c25984b5090e) (q (ReplayFast.packedGroup 6 0x97c4a8888b0496035c40c421d8f661db43da875f09c610fc06a84bc83c31284014811b0d3505be24c8921088104c60f08130808b05bc022845e82df0bcc023889a825704ac0b7420592722b34100c2870b8d07060e0831e83eb1f44442886b103e201c0f8c4fd03d304ec3b341d783ae22120efc881009a219a0ecc7e5009a1f820e6c883009a21a20dfc1f519e102a617b80a883770dac51e41b98cfe11520d8c6cb146208620c4c04702ba028c0c48230834309f4023893316ba07641478c1a814309b42b380a11b6630a20cfc0190402068c1278d5882c709cc39282e702c6311a0c4c07d04fa0b3c1168bd301ce086203bcbdd00ee282a0bcc2fd15ba32b4085810704b9011631787a5008e0bcc0224151808e01f4179897f12321b6c44d8a1708e607a438841438676233207cc4390a9903ce13283cc819f338420140ad86b206ea044c0fd04ad01de294827480c702b444880ad19ee018c40c8077028603cc067805b1086022407c414f994e21fa044ccf700b602244498d0f014312ac4a940898f9633dc109826d1116016c337866d007a011c5f5887f1272126c4328aab011202841fd814f04e1042610e81088287016c2578063015a33dc4a988188113084c136805b0d0a357c0df80891ace20346324089811204d40cf4063815a018c67b411b87aa2c0c062406380c6046c05688908237016c07ccca71b5d018e07c80ad00c633da07cc0f3015a01dc08d805b0cde19ac4a580f911161f2c43282d9108503e607c805a8237046c44786e90dc605ac449411b815a03cc03b80cf00b619bc33687d31132055c67b8951090e12842578bfd18a621b207cc4a112a233da079c0ad02a233da056c05b155a02b206bc143118502b603b80ad01e6035c20482db0082016c09b8ab101460bcc43281a110fd03ce05680d700fa01dc02d8221159a0e042e38a17086e04dc17a8a7114621b6c54881df064102b605680d784b6016a051cab1014503265b2854e8183006430e40b78cde19b45614077818202dc67b85b90b7e16f402d8ab101e6032448c807710ca109c5c1830e80ef33dc02d825b10fe32540b080d700ed032607980b70182016c67b825b10fe32542dc81610b7e16f434c80c9086209541798c4a81e702dc2dc80c119ee016c556813714622ac412d887f0b7e16f4340868301e61a640648da51822083c22c86cd068e24a2079c05b19ee2ac4556891901e60894341805b176e28c422b8c2b006501de67b805b155a017c3f38c9502c22b8c03b40f399ee32540b080d7834a312a064c87f19ee016c556805f15621f9c64a81610d3212844328843080201dc52982bf18620b3410d8313027101de67b80c300b62ac40ed87690ede1d1408d881904a221cc28d8aad0ce219ac41781370bd2073405c807705be03cc37840c1816e0e7c02d895102a216f434c85bf0b7212ac25080f90182085406480d68147028c39381c3145103265e286990b7e0dec25084ab178e308c06485ad195e1b641b6843281932f142cf863b067606bc1a382f7120a06c436e40c180b6128407c837b09561a1421781f3088e11142248727046e08e448282b90372035c06086010c622322060c0c907b60304542895682a32544258805a81af224c432866f105e1f2c3f388191086336c06b40f9831205a41fd40b7922633dc067805b0ce219ac35d807d09e6246c489881910fe09a456688650d361a740aa848704be04dc2f480c312862ab4102887304a2210c28d87e702a2076c3b5876f0ed21e3c3a8874502c2100432686e702f207c44498385070e1e1c19583c1105e02dc13f82df01e601dc07c427f88020736067866f0eea1e3426e864d039a07c413f888c84d30e0c02d41d783ae21aa128c66b10021f2c0ed80730d8d076e439860f103106be263802514e61b72067c1af0b5e016c03e81db0d76058406788430b62250c44541f5807a2aaa067c0cf00b506be2d78cf7137e06ba0edc5b7095e1a6a0d7ccf704fa16bc02d86a1095e09e439d85b6829b20f42da8866826f016c065c6c90d96142449440c98b121792060c4170c020f6a053c0c1000e0944065803d05d6053409b80a71342310c27b84f5057607b40de81b7035e0464064831d095e1a642088ce8835f0bac06580a7134213d40f681db1885029e09b82eb029a030400380cb085204040fa8afd04d20ea422c8453035e32740f68015036e3044053831a83eb040417580cb191e13d40f681db836e1eaa09bc2eb0182032c21483b515fa2e6464781a303d9030606580c11886233417589e2818304dc4668429021a042c0fa80c115f904de46680cb004210a41ce810d055a04dc0ed40c181960a9c4f183ad0c32030400d41af800e007c2148c8f035e2bf45b283a919390c2e25883058dca1f22181c7fb08461ff2180c6150dce22020dac7fb0fee0b643dd401d836a007217fc7df0f86213c41d82d98b6a0b620b0c88f00fa2242042c7e1010a1f5c3dc87dd0c82273c0b042f9860e0d6417c834f18f615dc3e742f986b21ee43f58073092615dc1d342d986b2055c039849304ca26745aa876f0cf22dc216ac7cb0fce0d3c421419983321fba165c3590916259a163cba90796093a138c25904e20952084c25902120952158c50309390a4e4868b3d156a0422147c107110d09c618280888487179c1f683d68463) (ReplayFast.packedGroup 6 0x11c44986e30876128c04c803f01ab25544474099805a2d844008873005a02f45b081670946007c02388930dc61aec21d81dd0d0e042406a8125111e16e4351859308da097c6b081290d761a1c0168047112602f43718b61111e138420e8167087619e442187e71ad61f2c005804f137a02642a88925105e04443b182af07221c4c012809700d614fa094c41d087635ac3e5824b009e1c643ad8550824b0a1c5bf410d8296223a084cce710e62d8421d804703ba224c484888b0d1a03e4094824a81f3107421d87cb0e32013c3ad8d6b0aa1007e016804711261b8c07c801f008603962b3888e808700b45b0895104fa36cc05e80471126154c343843b007e28d4439848909c2210c3e5888b0fce264c2ad82d905962064021821318e63064084401f805a2424400802d008e224c05e80f90d761b8c447801f087600fc439888b0aa6210c6b587cb0fce013c00582670aa226f43ad8763105e25ac3898c07012e21944c9806b02ce0394240847f0a7e30242988c930842009200fc73b005a011c44986e3111e09cc2c080f9017a00b421d86bb0c3e16e437685f50b4a04c400f8c6b0f45007e30f858104e601a400f40f981e600b405e814b010503ce016804711261b8c510888e81cb19fc240847f0a620ce2050cdb31442159c050821302562434149802e81ab14c40cd401f8b72255425180d50e7616942d3815f16ae0394003833502da007c2a08c270aba158c26840e5894611c41b98cbd0bee07dc18a8319125615ba06ac5810c3e1bb456983eb15e231443d140bd805a2e9c04140ad83a6219204ac75f0f96271c4324093808e34d2041c88f005a011c6994055820a0aaa016cdaf015a22fc21d8083158a00b404a8cd3037e344401e8873017a0154673881901aa024c41740d58d5610743438865041a0d0c3c540939a2206840564055810634440568a21007a10ec4b786210db6043413d809314ce015407c81a11515015634085890b0e071c02a8b72812725bc1f686210db6177c2f183c90b1206dc0d08c6c8107344431780ad1a22276c1408083105e28843258095005a00f443986ab083a21fc273868704f2339c0068819041a222c34a871b0e321f2c11187ad0eb61c8c39e877d0d8a10fc15b87e70d2a08340ab826501e6275c2ca824705ba0b7c1ef8093031902b60568dae817b025444540ad9a2202b404a880101aa00b407280bd10321a5444540e58106283206ac62f19cd02f6688864b007a21cc355841d10fe139c343871b0e921eb4041882f056a1b142f48141001902b643f86e910ca02f4447802d012a334c688803d10e6107443f8687100202b44458bc30ece092c09d8721105e307444640ad968e210a055c1db10c902560568095015602f60df802d10fe139c43288190f962d6440040ad8156025421d891312a216f425c40ab979a344204dc13308f502566d782890e7500b604d802d04ee21fc39d8bce805b026c68880ad0156344404d80ad005a0254370402d8c7618f465d890f004a242c2d188ad05f600b42424095921e0e2c1b888ad012a1212056c09b087609cc48c8ca50971026e68880bd013610ec48c80450971026e48c84b7090e02f40df8d1110fe139c343843b01361ba44478de30ece1ea406a409b9a2221fc5e782af04ee02b441782b510020bcc4ae831f0426026a06ac03d10e61aac362800d0c421cb2022c2730d3a2fa42e08044817b246468880bd15ba286450240bd9a22129448d897f0b8e285c239826e815b05e46f24027804e035405e406f983609cc6f281970e4a0fd461e406d91220894036806f010f063c15f816280df04b440c824b099a01f4037825f0d3e0afc6188565144e0c940ff821a80df04b4400825b10aa011c0c788731212224c2a9808710ca264c5a2806e810f1f2c61884d70df901be02388930d2201f427d805f033a04b4484893b0946021c2e382cd07a20b6c1748ae5015901b644882251212011c449807d105e1acc58a80c300be21cc092806f1276128c09480870b5e1a7c626825f050e20043e588431032047c6b087e705c2016c42a8d6b03c6002c056804f01ca0d4c035806d02de11fc19f83410a321b543da821d0e6604fc41140e5848a1c3c04b40ad8946011c4498c570902146403589e70da901be44880c310e601bc03ac42310c901be4488225105e049402380c310e62424449806f10021f2c42188651032098c0e580730926107a037c82f1662016c448891b0b5e24642438225024a011c061887300fa2c5402f88930d66242455388010f96058442188650ab6223442a820b009e02b444589430fce002c133873500de01d411789fd056603942be813f09be17b41d08b25046d01d602d86b30e5e1cdc39c891f12d6374437c80750daa11942bf832705c5049602380c310e62c54484889300fa329c4a8891316c209f424385af0a86210c432888d045a02b4092819102d2222a116c4871212011c44988190f9621942ad884d024a1f9a0b4c22d02d215940e38234846f137c1a083ff07420f12072c52504161acc6e88cb718aa1d6c1aa80e51571089644884b31232035e259869b0b8a011c44980d705b60b345c040d780fa2e8c25980470d36171434f825f1a5e254458a888b0b5e224c06b889d0fda207c4038ac902ae08244fc40d7962a2234259869b0b8a1f9c5d184b30d3e)))) (q (q (ReplayFast.packedGroup 6 0x8540408083096200e42578c1b0a922ab44488893054606a440c85d707b2050c00d80e7021e00941b68c2d014b2504432880105aa0d6a046c0350c060fec01b81a300c2014c34088cd052e08540408083096212bc2438c1b0a922ab444881bf00de28dc44982a3040e21cc0d48819068e112c3d8832f065a22bc00d894101de05b408b85ad004a0fdc32e831d04be02742118317011a1dbc3a282470dca320204ec6e510c5020e556809d068e1ec4457808300361154073869b0cb60c8204ec45314020f641e585de81072ab41a387b1115e006c5d7865b0d35020655684ab0a0613cc558845308aa30443d888af0cb62eba029c0350c0600dc03081a903460fec0378a7d085e16042ee8081054e014c079809d08a611540418bf3079e35a403b83771836340c0528cc30a9102961fb810f004902760ea8c1b010d023625580730615021e2558d1280a700d404082a70c060fec53e8037034603b451485030036021c0298c6f022213243708d1280a700dc0d48087004a00d43018061034628a44488081054e03b400d83d50a0610bc2c083fb14fa354c6b48053089a306c681810f0a9204ac28b4087806a180c01b8061034628a44488081054e03b400d8503085e17742c08a7d00de00840438d69089a306c0468903021a2222046c3f10249021e1fd812918dd020601b806f006a180c21785810aea0fec53e806110e6068c40c800900620a6c00d89a90222334c0438a290a060f544488cf7037e115c3558487095e12c40404087806a180c217858100de0fec53e8031006e068c004801b0222334c14d89a90baa15d40308873103203cc0dc86cf090e12ac257889119ee06fc355808190ca20042118709062d01860d481a3014e1e5c647802507da2c5c6a882a30a2100de01a8603006e0184340861b1199018653e8d4f055900de01a8603006e018453e8031055901860308037006a180c1fd8681042a23342f3832f08a612c460888b10101018601b80351772021c00d806103920a941548215156222c2030cc9d12c900de01b8061010f0f641e585e280c300d401b8bb90c060fec5568c9d0a260a944b284ab119a299c3d88456806f00d430183fb08aa116425782c2806b00d414f8061085e16042ba8a7d1a9e0fec004803700620a8414a806f10322ab41768d491a5e021c6a0894b1282299c161819f0bc62cfc22c4087955a31d44498cf710e60b6c3058aef1206156c43288010daa108c0b94061806a0a7c53e82a1160216242148105002e07f455680611602109c03782ed08522ab463a8893112200d4082829f03e630fc07080db10e610642c48a7d054202d416d881911fa090c1cf83e302162a6c25f87750e7e1b8c3728d0d1562069c3e48863041202cc5af4035806a2c040d580870a0a30fa043c087006a15e403881ab0b12234444882ed057a3274186889311920f4c577856f1a1d01860308bfa80e306ac52f82c680af027434f403587f600d4043887305b601bc40c8aad05d60bb463a80a51aee015c2ba830915f21a7c49c808d0956152403840a585da224c5568891187e29f42c383b1053a179c57783e90dca21fc2558b0c80af01bc40c82ed010e2ab444882eb187e0fec01a88cd1aee0aac2ba81a30baa177402b8c6f1562023405282b10257252c444412987f6044404684b1028a03ca088c4a10509015e63a887305b6015c6b48053003601c41f383f10222140c226812587761522088c3db089e0eec69b854880e3224464a890310021f2c0388864821b252c2028cde806b085453e82b91a9215e401a8d52821712ac2b5408788522c042148c3f11b20ecc27a8c8f09aa32740d18aef05561a043ca406f80de021a079c3fb09620842043c08701e504260b0888b0b661f9a07ec0fd0245021e043823f015e22245988086820f161c2ea80090555021e04380f9801a2242079c0871121015602a82a481cb114c22d845881ab162c21740bd978e255c50940ad9492186408380df000502861fa8ca30a9d0266179870b0216008a041c3fb030e020a04ac0011121020e1fd845308aa0d2402b801a805f029c1a688cd1a9e0ab458b8ca8805b078403b4023850625fa00fc2090315003642a8001805a011c44986e3017a0004079810c800300b42a980d50212000401680d5096a026402388930dc602f42a9800d10e6008c51b880104fa244c2d7801f005e223c3f387cb1032219439d804385b2222a017c7c110921f744c7880f0e76149409088451b561daa00fc01f005a011c44986e3113a1cec021402380022004016827301aa12d404c843b0426020c050802305de0594017812e801b10ec01f80e51001000601680d5096a026402388930dc610ec4478865001a1384439803f00d216e439d882f1236097c000873d0f96072c40c400d8876026401680d5096a089c05e8865008e224c371888f090e007c00686bb03ba1a1c04a87ad0d8a0ad4417806910e61494056822904961544139875b0e7625ac6f140ad88761aec016804703ba1a1c00f800d017a026406a84b5012a1eb436282b5105e01a4439889310ca1a3c371888f015a09cc39d8ce701f1042620d899281ab026400f802d008e02f435d843b03ba1a1c4a8810910e603546738a351002242448c812881ab00b402388930dc60352084c02d008e224c371888f0876255401f4099805a) (q (ReplayFast.packedGroup 6 0xe6456480cc806f24240368001002200bc0378819041200146698003033a01a42a1885705fe2e9c198402f805e20040368001194e2152017c02f00fa2244000801100de001466980031032250401b880510061fe43eb857712962ac40da867b00cd00de03e88910342344201ac18500f100c60028011000600c2017c0050022000c0178ce900630bb444d402f825a06943ff8c4b100d00b63b38bc2804b01f407c4005800a01f4448800110aa001450a801100de0086568802c800b008425084a3000a22440008700804300840088003004a1aec020812d15a20afc61882cd14a601b40d88a29145a28c42138205037a00bc135805501a90096448800110aa2244049802519d100be213801100de0854466899f09020d841968516804b109c008806f16ba2ac41028547004a23344cf835f0901009660d8b5d142e079455882ed0342109c15682a51162044464e4021804212845a2402190aa00444458001112201b4145812d00d200440018ce7033a01bc40c8b270d9a0abc4008873083a016c00dc1470f950046008801b00fa224423a8d108037250c0088a4711261e1c6d840118022011c03684671a69005e3b380aa802b1284213853a80232154000889100fa01b4002c06900060afc0d84003800a01b4000800310a90016002800301f100165298005025a01f400188d10bf217ec00a825309ae0a2c07380e100221a141558419115a174c60d806900de224c54d888f10321a9c14486e7049900462fc825301c2234403e806f0d06006c2e982a903d60b24012801700420fd41f98010802f174c2e888cd000601a432380c9002d0096001801b0bf2094c07088d10ba60aa416481eb05b6081c073828b0bf600943198c3e804b01a454d854310e6224c358860b025a01f402d806f1032334c32386a705120f7436a825f10ca20043da81590b21006e2fc825300060a2c00288d1002a2334166829d187e0ec42f340178d060dbc1b487b7067500563408106802311f424284a7133d001600288d10bf215e40708252800b000c03481ab058e1b22001c1d5000600d400283fb085202b4448845f1a210026055887e800700d400283fb0c3210a452480df000603ec03880ad072500165808005001200dc0638707192607546a04005801200d453e8587054600142f2832f00222ee41724011801229f41518587000a179419783ab1602005c10a801101ca07542894011801229f41518587000a179419782150956009422b4005801229f414c82a3006a00445dc83d90bf2299c00d8891038600540028513007a2222002c62b01b2001200ac035001229f41518011177200ba008ca7d042a0024008845908a6037422d4011868e004400d81c3002a00c422a401594fa002414c8035095612c45218320802300dc0048015017e324c0ea8608801300dc01a808314fa085400485d30552297c008834703d9004622c845301d2116a004c035006e020c53e8b01002200e4029845708b20754255800880a70d1c040801a801312bc00b8891001229f401b844b0a260eac0a183f306f218c430f8888807300d401b8083002200c653e802f842a00965588c10802f01844604011806a00dc0418587160200240378017002203a4075805d01c60aa401786cf007206a42ed8053068a113c0188057004a104c2b984f280af0fd41f4856a806300c402b889080a700d401b808314fa00240a1899707e612ac2578379004a18c40464011806a00dc0418011065e176c5dc8458802300d401b808314fa161c00485e5052e0044257805301a21c1c31b83790676112c07781010db9014e004806f006a00dc0418587002212c401c84ab160217940308a7d052e363c2a4807f0d9e03bc08b88910956014a03fc44b01ce050c08788fe80232c0401a80370106161c2f28061002a00244cb8455068a28a428180e71122004401880578a92043c029cc93111100c606886210d3e080434d4011801201bc069808a801300dc01a806f084e2c040298011006200240414031884e12844cb8015002e161c1a2832f065a03146c7848108fa0a4402e84ad066601fc1fa854e8023014c2138b01006e00d402b801b022200c40088083919a17646bb4011884e2c0402980570036044401884a1006e29f42c38347075608545ee81430376363c5cc8c110a060d841b7802500fe240c4168101014220940088289016100c60188a7d0b0e0eac6df40818d0223341978d7a80af00d421384a100a60aec0d182a505521a044668d7b11820cd40814053884e128401b80350b9e029c2e98a711b7a35dc1548053003617e402b808108ae2b4445840818942109c1a2832d023e11f426180c080af1284213845314160cb445880570901014e00a8bb9047500de01a860307f600dc0d181a900c2014c34088cd052e020425080a5014e006c4cb832d08fa2c6404140a787b20b12052c5df115e0eac4cb801a811b15240874081806e014c1518297119a085434080350c0601840d481a307f601bc40c8aad1836224444980810a92020c25784b1007202342278c11002e038c08780250762050c1b680a50f41023603780530d0200d430183fb006e068c03088cd052e08540408083096200e460d8549054606a40468459014e177c1d583b100360c4401240a7806a180c1fd808d08b201bc0298681006e068c03088cd052e) (ReplayFast.packedGroup 6 0x3404c80230b8e060c0544027800e100400d8027005e117c3178519100210ec0008b4500da001c1be84b9012221cc001882f041600c40198007092a136421d805b083a0084001882f0ece1da43ae876d0eee10f402484e91656155c19f888b017204542bd871c8067001c24a800100da10ec1be80508063001c24a8873000201b421d805b083a0df4010809e805f006c003849510e61364000889100da10ec02d841d06fa0084001815119ce31343b887550ece1be4028843f10022b440ca4027803621cc26c8001112201f4036843b00b61074003837d0042000c2e3891b0d36054c40c8c4d0972222c3e5862f02e2339c1e1401b9126006600086e702c1001e421800700322064139869d123216f425280448033001c01380190b8a16f42e0801b0e5603e200dc027000e006c00c85bd0b8a00cc07c84371002011c02d86d30b1e00bc42a8003105e083401b87c900621f1201bc23f19a600dc432402f800620bc106851908be00ba01bc23f024201cc57a876f19022dc2019c23f030212dc590401b886e009c00380190b8218bc2de8ce7094a25442e28003105e0834023803d10e6016c010888b01f206c41578855083a006c0fc40198dee24dc4898003105e083402386d300b6163c00c80331122146434e845f050e00ba019c17f0da6163c4898047007a0064448807d006606c4157835d10a900ce02386d30b1e244c00c889102fe2a9442a84d710622194018caf50f9500be03e8047004214640eb81d9039a02f437a81de8033335c001882f000206fc42787c30ff207a43b24007804e00c45f4891b005e00cc51a8037007e224c2e080f90d7610dc48c806d071a2a6c020803900320b441698cb500a62e340038439026a3692029c27304ae03f445d40198d7601b41398019154a1b4410d8a3102460bc40444019827232d400c88a480831aec03682730d021a0c3c98a9f1252229c10c86cd01ce086a01cccd7007e150c439827304aa096416d806b10aa00e45ca842d0dce218a01cc03f00421d9c3b4875d0f6a0b5c5da888e806f01942e0891a806709cc6524031804e00bc01880f90b7a20644498027000620bc03e80c3174610dc4a183b90d36150c54d82490dce263c3e4884d0fc900c640c802f112600fc439802501f210dc06b885500622194673808f154a200426b81d0806300fc54d85431126000c417881905c2083451b805b00421dc462a87670602293a017c02f00fa2e9c4488001142100be017889301f2035c523402f894a2462013c027108600c4432889300662244372802e8067252c5708893095e000c41786bb0186088448c806d021221cc01788191a3e147444582330dce033c3f6403190ca12bc45187e7095e246440c894b156225440018c4d02aa1a7c12f862f11161a54673805f084e1a6c2d789d702ae1e143a2824700d6127c1b08389132e115c615803301a9009e001882f004e00c4420804700da2cc45588ca70956224c40c869f0f8231343fb82e104be04ec39e8b5e806305ac017c94b112621fc69e806c804f009c42184af1231009e55888190aa61174001882f108612bc01780c3155a1a7c0aa825f00620b6c1708026806321cc40c8003105e083410b87ca805f12bc4a58003105e154c22e8891005e00f443989510dd207d2017c55319d1009e20488928043000c41786b90d6618a200fc01f00421f1200fc48f003d008624d883c803f12443e0400d8d3e231c25c400b801a01b2002c0050016219200ec0110236145a005c00b04090046250842708aa2f7412080768017128434d85c30fcd001643284a102ea08fc0108bec800701bc40c800300220014669802f041200dc01c804111220004018864b00a6007c427886710d21f844a58ab102ae0534130883d0f8a126c00586e511262d7460d860b110e341407887830f0a1d4c37d874506ae05f40bd81cf0039007e0298031000a0104448802f0d12000401c806f103208240088cd30006067400f87e90fbe252c55880570fb9007e0298031000a00dc0208891037e000401c802f002201bc6698003033a2064146826100aa225442b894b156221143e6848f001601ec0398873060e136c27e87670ede1db43898745097a12ec04b8641003e03dc01383a30e2d0156017806f10320984018804111221a240008209002200146698003033a055c02a80690a8621cc42c8d010ee20b0439e883b168e052202ac053006200bc02088910d1200e40378819041200440028cd3000606744a58ab100aa1f0402bc07b05f101560188ab1129601bc40c8157005e09840298005006e010444881bf0d1200e4104801119a6000c24881b3069e11844238b8900f60c1a029c031008222440008039006e01bc40c802f04120014008800310c6220444188530fca15dc4a58ab11082079c3e44031806e00c4020c039006e01bc0178011000a334c001819d00fa010461881a5059a017c43984d711262a6c16d888f0daa1ed43d9877f0eda03fc21184bb00c61b9c0fd4039806e00e414588551862025201cc03700722504018c03119d100e65a284b1006e0a1c618820f14a500de0368001006e21541438b1a806f24240178227000600dc255803901762c7201cc011111621cc0028075002201b4017803709e616bc3448047112601bc40c8209000a334c001819d19ce1c0c0ad8d3d1296))) (q (q (ReplayFast.packedGroup 5 0x26558800d00420024336806310ca33dc64a807d155a01b40b0805f111a21fc00b81db0ece087c09b4009800a2ac4006801500fa119c2dc891b112200244004015802a011c69a806c802b00544478017801a001443f82730dce003c44940159b8e21cc00a8aad000631340028943156200342c680bd019617a4518888f152221fc400800706fa017c2db80b3000e100440c8873002e1cc443287cb0d2e13f4039876b0ede1e3c3a2864d16be305c0f782db06420abc115817701e9005640c8ab1001a001c001882f1122049c0df81f508461ba43ff87c90276124c01d4009800620bc09d8767001100460e08322801f246c17980bd0db6168404c400d894200145e68893000e0df44aa811f148d001600280c3007a0034007803f156225044488893000e005448c8011103213b41fc8d0d0dca0664431834f0f910056002803f018600f40434011800a00fc214800706fa000c1a8400f807e2ac4003837d094200a449c8acd1232046c008400d801a003c002803f000e0df455884ab0a01003e0d68004801b0014006887f007e001c1be81c509e5003600280c300f62242002c00d10aa006c439800706fa008400180150046224c558801f001e01f4556815100be339c40c8c4d111e222c00285b1009a02dc3cd400f8046224c55880150036154c4398003105e2244007802710320074401886703e21f3200ec0150036154c011889315622244007802719a620644a08873000e0df4001882f000a108c5e18767027606d43eb400f80361ba42a98873003a003a013c91b17d6044a011c01b004601f44cd402380361b94448401d800e000c417880710d604ec01640158942001c1be8ab11232005200dc01b003a21fa00ac51700ee114400a401d803a003442a401d8946001c1be893915622b34598801c803700344398007003621fc023889300461fec3fc8803100a0c0c484852509e615dc2d782028037006c4008023808e224c036800d10e6001c1be8003105e04ec3b3802308461494013885715622cc43e68493062d009e0068855000e011c4498003105e01b409d876710e600340118c07090e1cf4105837d15622cc434f881904be0a1c1708bbb0109008e001882f00da04ec39e80471126213c5588b3109561f1440c869f05c2098c1438b0a803700344398007000620bc42987ff1102218c5568ab1084622443e481bf0276124c3b38946801b0004036887f0002224403e888f0002224400d8007092a21cc26c807d00da10ec02d841d004e19cc006862f15a205440d88819055e1a543e58803009e098c492400d8002224403e806d0876001c1be8cd304e60bcc48d897f02a2) (ReplayFast.packedGroup 4 0x4003837d112601f444880030096329c182867b0cee001401e8001000e224c00480030056329c03e889103ce0272004c07d112202bc0004005800a00040018893194e01f46b1400590e6000c13e873b0002001c1be804b1442244c0158ca702262064669801308461f2c02187e6800300940058005000603e4167891301860004005827d0312086408e803504790006005800706fa000c42a80011122254425c807d001218bc11840098016001642a8893003221fa001c00300da00240008047112600341f240038006224c0068a468007002407c800f1032001401e800d00122f3405e851900060a2400881b110aa0abc1ae88008023001405e8bcd001e250c01e80090b0218c45ce8caf0136348c0d74003800a02f45e38bcd001e250c01e800d0012001c1be869f0972004417b809b035e0fc45b48005017a2f340068943178e0024003837d0d3e12e400882f7035e0fc4577800f007a026c16d85190a86000c626881910e6016c010882f10fe06c41578cd510aa136443286970e36064c44640118db6004408c8886801f00141398bcd001d00360128009800a000c417800d1562002401e80c311262244372801508ce16e439d891b1a1a218c3e4825f103204f439e81ca802b00240618891007a2ac4003837d111213cc255805916a1)) (q (ReplayFast.packedGroup 2 0x160018001194e01f45108005007a224c00380090331001e002803d0002001c1be889300fa2244001804b194e0c12004c009001a002c0038005007a000c000802b04fa1cec51a82d910c90036002803d0002224c03e8891000609f439d8ca706b5002e002803d0002224c0018a2100fa329c0cc8005007a) (ReplayFast.packedGroup 0 0x1c0028be10006000465380a302b9001e001814f0001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835067 : (runProg 6 (evenMask 217) (s1835067,get4 s1835067 0) p1835067).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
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
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h50 h60 h64 h96 h114 h122 h123 h125 h128
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u124 := (R (R (R Z4150 u50 50) u60 60) u114 114)
  have good : Claims4 f s1835067 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z4056 u50 50) u114 114),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u96 Z1204 96),Z2028,(R Z2800 u114 114)⟩,⟨⟨Z513,Z4141,Z513,Z513⟩,(R u124 Z1416 124),(R Z2220 u123 123),(R u121 Z2943 121)⟩,⟨(R u71 Z721 71),Z1576,Z2367,Z3373⟩,⟨Z981,Z1820,(R u121 Z2525 121),Z3789⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4075,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1260 121),(R u57 Z2074 57),Z2834⟩,⟨⟨Z560,Z4161,Z560,Z560⟩,Z1468,(R u124 Z2252 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨(R u96 Z784 96),(R (R u96 Z1637 96) u128 128),Z2389,Z3501⟩,⟨Z1037,Z1860,Z2627,Z3861⟩⟩,⟨⟨⟨Z417,Z4105,Z417,Z417⟩,Z1336,Z2141,Z2854⟩,⟨Z610,Z1512,Z2304,(R u64 Z3172 64)⟩,⟨(R (R Z868 u2 2) u50 50),Z1704,Z2422,Z3577⟩,⟨(R u70 Z1097 70),(R u6 Z1912 6),(R u124 Z2690 124),Z4020⟩⟩,⟨⟨⟨Z466,Z4123,Z466,Z466⟩,Z1377,Z2185,(R Z2906 u128 128)⟩,⟨(R u70 Z668 70),Z1547,Z2335,(R (R Z3263 u123 123) u125 125)⟩,⟨Z929,Z1774,Z2470,Z3713⟩,⟨(R u71 Z1148 71),Z1979,(R Z2748 u125 125),Z4038⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4061,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u57 Z1220 57),Z2043,(R Z2805 u114 114)⟩,⟨⟨(R Z522 u67 67),Z4146,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u124 (R u96 Z1420 96) 124),Z2224,(R u57 Z2953 57)⟩,⟨(R u71 Z729 71),(R u96 Z1614 96),Z2372,Z3386⟩,⟨Z998,Z1828,(R u121 Z2532 121),Z3805⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4080,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1275,(R u121 Z2096 121),Z2838⟩,⟨Z571,(R Z1478 u125 125),Z2260,(R u57 Z3110 57)⟩,⟨(R u1 Z806 1),(R u1 Z1647 1),Z2409,Z3521⟩,⟨Z1045,Z1883,(R Z2644 u123 123),Z3874⟩⟩,⟨⟨⟨Z431,Z4109,Z431,Z431⟩,Z1347,Z2147,Z2858⟩,⟨Z619,Z1517,Z2315,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨(R (R Z895 u66 66) u114 114),Z1730,Z2429,Z3593⟩,⟨(R u70 Z1103 70),(R u70 Z1938 70),Z2703,Z4024⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4127,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u96 Z1402 96),Z2194,(R Z2911 u128 128)⟩,⟨(R u70 Z676 70),(R u96 Z1562 96),Z2342,(R u64 Z3278 64)⟩,⟨Z939,Z1780,(R Z2482 u128 128),Z3719⟩,⟨(R u71 Z1155 71),(R u71 Z1994 71),Z2753,Z4042⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4066,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u57 Z1234 57),(R Z2059 u72 72),Z2809⟩,⟨⟨Z527,(R (R Z4151 u50 50) u114 114),Z527,Z527⟩,Z1451,Z2230,(R u57 Z3012 57)⟩,⟨Z739,(R u96 Z1619 96),Z2378,Z3437⟩,⟨Z1004,Z1839,Z2615,Z3830⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4084,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1294,(R u121 Z2104 121),Z2843⟩,⟨Z578,Z1486,(R u124 Z2265 124),(R u57 Z3117 57)⟩,⟨(R u65 Z830 65),(R u65 Z1675 65),Z2413,Z3564⟩,⟨(R Z1054 u69 69),Z1890,Z2653,Z3881⟩⟩,⟨⟨⟨Z440,Z4114,Z440,Z440⟩,Z1360,Z2161,Z2888⟩,⟨(R Z628 u69 69),(R u96 Z1522 96),(R Z2326 u125 125),(R (R Z3210 u122 122) u128 128)⟩,⟨Z900,(R (R Z1745 u66 66) u114 114),Z2433,Z3656⟩,⟨(R u7 Z1122 7),(R u70 Z1946 70),Z2729,Z4028⟩⟩,⟨⟨⟨Z481,Z4132,Z481,Z481⟩,(R u96 Z1407 96),Z2201,(R u57 Z2918 57)⟩,⟨Z686,(R u96 Z1566 96),Z2358,Z3321⟩,⟨(R Z948 u67 67),Z1789,(R Z2486 u128 128),Z3733⟩,⟨Z1176,(R u71 Z2002 71),Z2762,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),(R (R Z4070 u50 50) u114 114),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u121 Z1252 121),Z2064,Z2819⟩,⟨⟨Z553,Z4156,Z553,Z553⟩,Z1460,Z2238,(R u124 Z3098 124)⟩,⟨(R u96 Z771 96),(R u96 Z1630 96),Z2382,Z3463⟩,⟨Z1031,Z1849,Z2620,Z3839⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4089,(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1319 u122 122),Z2112,Z2847⟩,⟨Z596,(R u96 Z1508 96),Z2271,(R u57 Z3124 57)⟩,⟨Z840,(R u65 Z1682 65),Z2418,Z3570⟩,⟨(R u70 Z1089 70),(R Z1901 u69 69),(R u124 Z2678 124),Z4015⟩⟩,⟨⟨⟨Z457,Z4118,Z457,Z457⟩,(R Z1372 u123 123),(R Z2168 u122 122),Z2895⟩,⟨(R u6 Z653 6),Z1532,Z2330,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨Z913,Z1754,Z2462,Z3696⟩,⟨(R u71 Z1139 71),(R u70 Z1951 70),Z2739,Z4033⟩⟩,⟨⟨⟨(R Z495 u3 3),Z4136,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u96 Z1412 96),Z2209,(R u57 Z2927 57)⟩,⟨Z709,Z1571,Z2362,Z3337⟩,⟨Z957,(R Z1797 u67 67),(R u57 Z2502 57),Z3763⟩,⟨Z1193,Z2011,Z2787,Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4057,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u96 Z1207 96),(R Z2035 u8 8),(R Z2801 u114 114)⟩,⟨⟨Z516,Z4142,Z516,Z516⟩,(R u124 Z1417 124),(R Z2221 u123 123),(R u121 Z2944 121)⟩,⟨(R u71 Z723 71),Z1578,Z2368,Z3375⟩,⟨Z984,Z1823,(R u121 Z2528 121),Z3791⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4076,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 Z1261 121),(R u57 Z2076 57),Z2835⟩,⟨⟨Z563,Z4163,Z563,Z563⟩,Z1471,(R u124 Z2255 124),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨(R Z787 u72 72),(R (R u96 Z1638 96) u128 128),Z2393,Z3508⟩,⟨Z1039,Z1866,Z2639,Z3866⟩⟩,⟨⟨⟨Z421,(R (R Z4106 u50 50) u114 114),Z421,Z421⟩,Z1344,Z2142,Z2855⟩,⟨Z612,Z1513,Z2306,(R u64 Z3173 64)⟩,⟨Z876,Z1720,Z2424,Z3578⟩,⟨(R u70 Z1099 70),(R u6 Z1918 6),(R u124 Z2691 124),Z4021⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4124,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1378,Z2188,(R Z2907 u128 128)⟩,⟨(R u70 Z670 70),Z1549,Z2336,(R u64 Z3266 64)⟩,⟨Z933,Z1775,Z2472,Z3715⟩,⟨(R u71 Z1150 71),(R u71 Z1988 71),(R Z2750 u125 125),Z4039⟩⟩⟩,⟨⟨⟨⟨Z161,Z4062,Z161,Z161⟩,(R u57 Z1223 57),Z2045,Z2806⟩,⟨⟨(R Z524 u67 67),(R (R Z4147 u50 50) u114 114),(R Z524 u67 67),(R Z524 u67 67)⟩,(R u124 Z1421 124),Z2225,(R u57 Z2956 57)⟩,⟨(R u71 Z730 71),(R u96 Z1615 96),Z2374,Z3390⟩,⟨Z1001,Z1830,(R Z2537 u114 114),Z3823⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4081,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1291,(R u121 Z2098 121),Z2839⟩,⟨Z574,(R Z1479 u125 125),(R u124 Z2261 124),(R u57 Z3111 57)⟩,⟨(R u65 Z821 65),(R u1 Z1653 1),Z2410,Z3545⟩,⟨Z1048,Z1884,(R Z2645 u123 123),Z3875⟩⟩,⟨⟨⟨Z433,Z4111,Z433,Z433⟩,Z1348,Z2154,Z2859⟩,⟨Z622,(R u96 Z1518 96),Z2317,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨(R (R Z896 u66 66) u114 114),(R (R Z1742 u66 66) u114 114),Z2430,Z3620⟩,⟨Z1105,(R u70 Z1940 70),Z2721,(R (R Z4025 u50 50) u114 114)⟩⟩,⟨⟨⟨Z474,Z4128,Z474,Z474⟩,Z1403,Z2195,(R u57 Z2914 57)⟩,⟨(R u70 Z677 70),(R u96 Z1563 96),Z2346,Z3317⟩,⟨Z942,Z1783,Z2483,Z3721⟩,⟨(R u71 Z1156 71),(R u71 Z1997 71),Z2755,Z4043⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4067,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u121 Z1246 121),(R Z2060 u72 72),Z2810⟩,⟨⟨Z529,(R (R Z4152 u50 50) u114 114),Z529,Z529⟩,Z1455,Z2232,(R u57 Z3013 57)⟩,⟨Z752,(R u96 Z1621 96),Z2379,Z3439⟩,⟨Z1013,Z1841,Z2616,Z3833⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4085,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1312,(R u121 Z2106 121),Z2844⟩,⟨Z579,Z1487,(R u124 Z2266 124),(R u57 Z3118 57)⟩,⟨(R u65 Z832 65),(R u65 Z1676 65),Z2414,Z3566⟩,⟨(R u6 Z1063 6),Z1892,Z2654,Z3882⟩⟩,⟨⟨⟨Z451,Z4115,Z451,Z451⟩,Z1365,(R Z2164 u122 122),Z2889⟩,⟨(R u6 Z635 6),(R u96 Z1523 96),(R Z2327 u125 125),Z3211⟩,⟨Z902,Z1746,Z2435,Z3658⟩,⟨(R u7 Z1126 7),(R u70 Z1947 70),Z2730,Z4030⟩⟩,⟨⟨⟨Z484,(R (R Z4133 u50 50) u114 114),Z484,Z484⟩,(R u124 (R u96 Z1408 96) 124),Z2203,(R u57 Z2922 57)⟩,⟨(R u7 Z691 7),(R u96 Z1567 96),Z2359,Z3328⟩,⟨(R Z950 u67 67),(R Z1794 u67 67),(R Z2487 u128 128),Z3735⟩,⟨(R (R Z1184 u8 8) u32 32),(R u71 Z2003 71),Z2781,Z4048⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4071,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u121 Z1255 121),(R u57 Z2067 57),Z2823⟩,⟨⟨Z554,Z4157,Z554,Z554⟩,Z1462,Z2241,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨(R u96 Z775 96),(R u96 Z1634 96),Z2383,Z3467⟩,⟨Z1032,Z1850,Z2623,Z3840⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4102,(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1320 u122 122),Z2117,Z2849⟩,⟨Z599,(R u96 Z1509 96),Z2297,Z3158⟩,⟨Z845,Z1687,Z2419,Z3572⟩,⟨(R u70 Z1091 70),(R Z1903 u69 69),Z2679,Z4016⟩⟩,⟨⟨⟨Z459,Z4119,Z459,Z459⟩,(R Z1373 u123 123),(R Z2169 u122 122),Z2898⟩,⟨(R u70 Z661 70),Z1534,Z2332,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z916,Z1760,Z2465,Z3707⟩,⟨(R u71 Z1142 71),Z1952,Z2742,Z4034⟩⟩,⟨⟨⟨Z503,Z4138,Z503,Z503⟩,(R u96 Z1413 96),Z2214,(R u57 Z2928 57)⟩,⟨(R u71 Z714 71),Z1572,Z2363,Z3339⟩,⟨Z975,(R Z1798 u67 67),(R u57 Z2503 57),Z3784⟩,⟨(R u96 Z1194 96),Z2016,Z2788,Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4058,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1212 u72 72),Z2040,(R Z2802 u114 114)⟩,⟨⟨Z519,Z4143,Z519,Z519⟩,(R u96 Z1418 96),(R Z2222 u123 123),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨(R u71 Z726 71),Z1579,Z2369,Z3382⟩,⟨Z990,Z1824,(R u121 Z2529 121),Z3792⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4078,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1263,(R u57 Z2081 57),Z2836⟩,⟨⟨Z568,Z4164,Z568,Z568⟩,(R Z1476 u125 125),(R u124 Z2257 124),(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨(R u1 Z795 1),(R (R u96 Z1639 96) u128 128),Z2394,Z3512⟩,⟨Z1041,Z1869,(R Z2641 u123 123),Z3868⟩⟩,⟨⟨⟨Z424,Z4107,Z424,Z424⟩,Z1345,Z2144,Z2856⟩,⟨Z616,Z1514,Z2307,Z3183⟩,⟨Z882,Z1721,Z2425,Z3579⟩,⟨(R u70 Z1100 70),Z1926,(R u124 Z2693 124),Z4022⟩⟩,⟨⟨⟨(R Z469 u66 66),(R (R Z4125 u50 50) u114 114),(R Z469 u66 66),(R Z469 u66 66)⟩,Z1383,Z2191,(R Z2909 u128 128)⟩,⟨(R u70 Z673 70),Z1550,Z2337,(R u64 Z3267 64)⟩,⟨Z935,Z1777,Z2474,Z3716⟩,⟨(R u71 Z1152 71),(R u71 Z1991 71),(R Z2751 u125 125),Z4040⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4063,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u57 Z1229 57),Z2051,Z2807⟩,⟨⟨(R Z525 u67 67),(R (R Z4148 u50 50) u114 114),(R Z525 u67 67),(R Z525 u67 67)⟩,Z1428,Z2227,(R u57 Z3010 57)⟩,⟨(R u71 Z732 71),(R u96 Z1616 96),Z2376,Z3427⟩,⟨Z1002,Z1833,Z2594,Z3828⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4082,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1292,(R u121 Z2100 121),Z2840⟩,⟨Z575,(R Z1480 u125 125),Z2262,(R u57 Z3112 57)⟩,⟨(R u65 Z824 65),(R u65 Z1670 65),Z2411,Z3547⟩,⟨(R Z1051 u69 69),Z1886,(R Z2646 u123 123),Z3876⟩⟩,⟨⟨⟨Z434,Z4112,Z434,Z434⟩,Z1353,Z2156,Z2882⟩,⟨Z625,(R u96 Z1519 96),(R Z2323 u125 125),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨(R (R Z897 u66 66) u114 114),(R (R Z1743 u66 66) u114 114),Z2431,Z3652⟩,⟨(R u7 Z1116 7),(R u70 Z1941 70),Z2722,Z4026⟩⟩,⟨⟨⟨Z477,Z4130,Z477,Z477⟩,(R u124 Z1405 124),Z2197,(R u57 Z2916 57)⟩,⟨(R u70 Z679 70),(R u96 Z1564 96),Z2356,Z3319⟩,⟨(R Z945 u67 67),Z1784,(R Z2484 u128 128),Z3722⟩,⟨Z1158,(R u71 Z1999 71),Z2756,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4068,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u121 Z1249 121),(R Z2061 u72 72),Z2811⟩,⟨⟨Z550,Z4153,Z550,Z550⟩,Z1457,Z2234,(R u57 Z3014 57)⟩,⟨(R (R Z760 u8 8) u32 32),(R u96 Z1624 96),Z2380,Z3441⟩,⟨Z1022,Z1847,Z2618,Z3835⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4086,(R u65 Z403 65),(R u65 Z403 65)⟩,(R Z1317 u122 122),(R u121 Z2107 121),Z2845⟩,⟨Z580,Z1488,(R u124 Z2268 124),(R u57 Z3122 57)⟩,⟨(R u65 Z834 65),(R u65 Z1679 65),Z2415,Z3568⟩,⟨(R u6 Z1069 6),Z1895,Z2657,Z3883⟩⟩,⟨⟨⟨Z453,(R (R Z4116 u50 50) u114 114),Z453,Z453⟩,(R Z1370 u123 123),(R Z2166 u122 122),Z2891⟩,⟨(R u6 Z638 6),Z1525,(R Z2328 u125 125),Z3237⟩,⟨Z905,Z1751,(R u64 Z2445 64),Z3671⟩,⟨(R u7 Z1127 7),(R u70 Z1949 70),Z2733,Z4031⟩⟩,⟨⟨⟨Z490,Z4134,Z490,Z490⟩,(R u124 Z1410 124),Z2205,(R u57 Z2923 57)⟩,⟨(R u7 Z694 7),(R u96 Z1569 96),Z2360,Z3331⟩,⟨Z951,(R Z1795 u67 67),Z2488,Z3737⟩,⟨(R (R Z1187 u8 8) u32 32),(R u71 Z2004 71),Z2782,Z4049⟩⟩⟩,⟨⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4072,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u121 Z1257 121),(R u57 Z2070 57),Z2824⟩,⟨⟨Z556,Z4158,Z556,Z556⟩,Z1465,Z2250,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨(R u96 Z777 96),(R (R u96 Z1635 96) u128 128),Z2385,Z3469⟩,⟨Z1034,Z1851,Z2624,Z3841⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4103,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1321 u122 122),Z2138,Z2850⟩,⟨(R Z601 u5 5),(R u96 Z1510 96),Z2299,(R u64 Z3160 64)⟩,⟨Z847,Z1693,Z2420,Z3574⟩,⟨(R u70 Z1093 70),(R Z1904 u69 69),(R u124 Z2681 124),Z4017⟩⟩,⟨⟨⟨Z460,Z4121,Z460,Z460⟩,(R Z1374 u123 123),Z2170,Z2901⟩,⟨(R u70 Z664 70),Z1545,Z2333,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨(R Z921 u3 3),Z1763,Z2466,Z3708⟩,⟨(R u71 Z1144 71),Z1958,Z2745,Z4036⟩⟩,⟨⟨⟨Z506,Z4139,Z506,Z506⟩,(R u124 (R u96 Z1414 96) 124),(R Z2217 u123 123),(R u57 Z2929 57)⟩,⟨(R u71 Z717 71),Z1573,Z2365,Z3341⟩,⟨Z976,Z1799,(R u57 Z2505 57),Z3786⟩,⟨(R u96 Z1198 96),Z2017,Z2793,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z4059,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1216,Z2042,(R Z2804 u114 114)⟩,⟨⟨(R Z521 u67 67),Z4145,(R Z521 u67 67),(R Z521 u67 67)⟩,(R u124 (R u96 Z1419 96) 124),Z2223,(R u57 Z2952 57)⟩,⟨(R u71 Z727 71),Z1586,Z2371,Z3384⟩,⟨Z996,Z1825,(R u121 Z2531 121),Z3803⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4079,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1269,(R u121 Z2093 121),Z2837⟩,⟨⟨Z569,Z4167,Z569,Z569⟩,(R Z1477 u125 125),(R u124 Z2259 124),(R u57 Z3106 57)⟩,⟨(R u1 Z798 1),(R u1 Z1644 1),Z2395,Z3515⟩,⟨Z1043,Z1880,(R Z2642 u123 123),Z3873⟩⟩,⟨⟨⟨Z425,Z4108,Z425,Z425⟩,Z1346,Z2145,Z2857⟩,⟨Z618,Z1516,Z2309,Z3204⟩,⟨(R (R Z894 u66 66) u114 114),Z1724,Z2427,Z3591⟩,⟨(R u70 Z1102 70),(R u70 Z1935 70),(R Z2696 u114 114),Z4023⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4126,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1389,Z2193,(R Z2910 u128 128)⟩,⟨(R u70 Z674 70),(R u96 Z1561 96),Z2341,(R u64 Z3272 64)⟩,⟨Z937,Z1778,Z2479,Z3718⟩,⟨(R u71 Z1153 71),(R u71 Z1993 71),(R Z2752 u125 125),(R (R Z4041 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4065,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u57 Z1231 57),Z2054,Z2808⟩,⟨⟨(R Z526 u67 67),(R (R Z4149 u50 50) u114 114),(R Z526 u67 67),(R Z526 u67 67)⟩,Z1450,Z2228,(R u57 Z3011 57)⟩,⟨Z735,(R u96 Z1618 96),Z2377,Z3432⟩,⟨Z1003,Z1837,Z2607,Z3829⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z4083 u50 50) u114 114),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1293,(R u121 Z2102 121),Z2841⟩,⟨Z577,Z1481,(R u124 Z2263 124),(R u57 Z3116 57)⟩,⟨(R u65 Z828 65),(R u65 Z1673 65),Z2412,Z3563⟩,⟨(R Z1053 u69 69),Z1889,Z2647,Z3880⟩⟩,⟨⟨⟨Z437,Z4113,Z437,Z437⟩,Z1356,Z2158,Z2886⟩,⟨(R Z627 u69 69),(R u96 Z1520 96),(R Z2325 u125 125),(R (R Z3209 u122 122) u125 125)⟩,⟨Z898,(R (R Z1744 u66 66) u114 114),Z2432,Z3653⟩,⟨(R u7 Z1118 7),(R u70 Z1944 70),Z2727,Z4027⟩⟩,⟨⟨⟨Z478,Z4131,Z478,Z478⟩,(R u96 Z1406 96),Z2200,(R u57 Z2917 57)⟩,⟨Z682,(R u96 Z1565 96),Z2357,Z3320⟩,⟨(R Z947 u67 67),Z1786,(R Z2485 u128 128),Z3724⟩,⟨Z1163,(R u71 Z2000 71),Z2761,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4069,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u121 Z1251 121),(R Z2062 u72 72),Z2817⟩,⟨⟨Z551,Z4154,Z551,Z551⟩,Z1459,Z2236,(R u57 Z3015 57)⟩,⟨(R u96 Z768 96),(R u96 Z1625 96),Z2381,Z3443⟩,⟨(R Z1027 u5 5),Z1848,Z2619,Z3837⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4088,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1318 u122 122),(R u121 Z2109 121),Z2846⟩,⟨Z590,Z1490,(R u124 Z2269 124),(R u57 Z3123 57)⟩,⟨(R u65 Z837 65),(R u65 Z1681 65),Z2416,Z3569⟩,⟨(R u70 Z1086 70),(R Z1900 u69 69),Z2666,Z3884⟩⟩,⟨⟨⟨Z454,Z4117,Z454,Z454⟩,(R Z1371 u123 123),(R Z2167 u122 122),Z2892⟩,⟨(R u6 Z650 6),Z1526,Z2329,Z3257⟩,⟨Z907,Z1752,Z2457,Z3688⟩,⟨(R u7 Z1129 7),(R u70 Z1950 70),Z2736,Z4032⟩⟩,⟨⟨⟨Z493,Z4135,Z493,Z493⟩,(R u124 Z1411 124),Z2207,(R u57 Z2926 57)⟩,⟨(R u7 Z700 7),(R u96 Z1570 96),Z2361,Z3335⟩,⟨Z952,(R Z1796 u67 67),(R u57 Z2499 57),Z3760⟩,⟨(R u96 Z1191 96),Z2005,Z2783,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u71 Z311 71),Z4073,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 Z1258 121),(R u57 Z2072 57),Z2833⟩,⟨⟨Z557,Z4160,Z557,Z557⟩,Z1466,Z2251,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨(R u96 Z781 96),(R (R u96 Z1636 96) u128 128),Z2388,Z3488⟩,⟨Z1035,Z1852,Z2626,Z3854⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4104,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1322,Z2140,Z2853⟩,⟨Z609,(R u96 Z1511 96),Z2302,(R u64 Z3169 64)⟩,⟨Z856,Z1695,Z2421,Z3575⟩,⟨(R u70 Z1095 70),Z1905,(R u124 Z2682 124),Z4018⟩⟩,⟨⟨⟨Z463,Z4122,Z463,Z463⟩,Z1375,Z2183,Z2904⟩,⟨(R u70 Z667 70),Z1546,Z2334,(R (R Z3262 u123 123) u128 128)⟩,⟨Z928,Z1773,Z2468,Z3710⟩,⟨(R u71 Z1146 71),(R u7 Z1977 7),(R Z2747 u125 125),Z4037⟩⟩,⟨⟨⟨Z507,(R (R Z4140 u50 50) u114 114),Z507,Z507⟩,Z1415,(R Z2219 u123 123),(R u121 Z2942 121)⟩,⟨(R u71 Z720 71),Z1575,Z2366,Z3372⟩,⟨Z978,Z1803,(R u57 Z2506 57),Z3787⟩,⟨(R u96 Z1200 96),Z2023,Z2794,Z4055⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835067 ok1835067)
