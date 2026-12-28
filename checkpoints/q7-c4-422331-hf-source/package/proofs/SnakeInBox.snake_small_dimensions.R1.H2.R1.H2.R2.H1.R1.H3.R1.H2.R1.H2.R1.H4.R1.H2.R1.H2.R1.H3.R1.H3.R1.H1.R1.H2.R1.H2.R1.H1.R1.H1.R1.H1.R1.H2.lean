import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2398605 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3375481) (lf 286739) (lf 286739)) (lf 105015911211163) (lf 69825498701915) (lf 958547)) (node (node (lf 101715631349897) (lf 1835104) (lf 101715631349897) (lf 101715631349897)) (lf 56630687948871) (lf 15772442819) (lf 8255266907)) (node (lf 6778298403) (lf 15906513101) (lf 132506789388489) (lf 3482023)) (node (lf 7449468967) (lf 1108007568621101254) (lf 62129856929895) (lf 3227975))) (node (node (node (lf 647199) (lf 3359103) (lf 647199) (lf 647199)) (lf 1564735) (lf 140202833862875) (lf 8121131061)) (node (node (lf 120409073885339) (lf 138551887888456) (lf 120409073885339) (lf 120409073885339)) (lf 1035945575462789314) (lf 129757943210180) (lf 115457138711704186634747998)) (node (lf 15436406946) (lf 16040730831) (lf 130307900137643) (lf 3293455)) (node (lf 11879694508) (lf 66526426767385) (lf 110620845065368920025317422) (lf 3473751))) (node (node (node (lf 84672462880915) (lf 131951596797976) (lf 84672462880915) (lf 84672462880915)) (lf 4765294659) (lf 9371950412022486253726) (lf 16712130791)) (node (node (lf 2214846487) (lf 136354072559706) (lf 2214846487) (lf 2214846487)) (lf 8560262142083443769540) (lf 8781695141208057757862) (lf 2105473)) (node (lf 10994736881380318609451) (lf 12396716465226540220488) (lf 59930565189677) (lf 3408169)) (node (lf 12349513876) (lf 136904298930329) (lf 140203773485231) (lf 3375461))) (node (node (node (lf 10256777031044749778962) (lf 139650057355316) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 1459221259950268482) (lf 7181475939) (lf 141303956185305)) (node (node (lf 14966579351) (lf 128658296356966) (lf 14966579351) (lf 14966579351)) (lf 120410416439491) (lf 62129454227529) (lf 141304224751857)) (node (lf 3288703013) (lf 1777861) (lf 130307900350669) (lf 3424567)) (node (lf 8120639513) (lf 1794253) (lf 141303419363561) (lf 3162479)))) (node (node (node (node (lf 1597603) (lf 3473785) (lf 1597603) (lf 1597603)) (lf 104466155389082) (lf 53332690001951) (lf 974931)) (node (node (lf 7969822186296669536392) (lf 1966192) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 113812943986883) (lf 107598678076773038304280644) (lf 68727732019261)) (node (lf 6778429477) (lf 1695823) (lf 1117024664621465828) (lf 3178761)) (node (lf 11745452199) (lf 9076798002144061472918) (lf 69826572574823) (lf 3424585))) (node (node (node (lf 1695919) (lf 3473791) (lf 1695919) (lf 1695919)) (lf 69823216705583) (lf 140202833862863) (lf 2023543)) (node (node (lf 120409073868947) (lf 125358687682646) (lf 120409073868947) (lf 120409073868947)) (lf 44535120453701) (lf 108203214782563847118798918) (lf 141304358953151)) (node (lf 3825606695) (lf 14966972615) (lf 129207851638955) (lf 3227927)) (node (lf 3557187619) (lf 14564384921) (lf 140203907735787) (lf 3391835))) (node (node (node (lf 1243008891927830546) (lf 102266661453876) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 6644359235) (lf 106390194929471083827036192) (lf 16577781975)) (node (node (lf 6375596059) (lf 126458870415456) (lf 6375596059) (lf 6375596059)) (lf 8560262142083443769480) (lf 1908841) (lf 70927023808625)) (node (lf 129204227498147) (lf 132505178579145) (lf 62129722662989) (lf 3195179)) (node (lf 3825524759) (lf 52232909905947) (lf 9372026984762366017710) (lf 3539301))) (node (node (node (lf 118208171532435) (lf 119859250413626) (lf 118208171532435) (lf 118208171532435)) (lf 15369543875) (lf 6913024067) (lf 1153058410315186392)) (node (node (lf 53328528777241) (lf 139653412798566) (lf 53328528777241) (lf 53328528777241)) (lf 981897982156300482) (lf 7047258185) (lf 1157564759124345056)) (node (lf 7315365933) (lf 1761367) (lf 139104396091621) (lf 3359035)) (node (lf 8120639513) (lf 16980336797) (lf 141303419314385) (lf 3375473)))) (node (node (node (node (lf 1245321) (lf 3219847) (lf 1245321) (lf 1245321)) (lf 33539064504349) (lf 69825364451415) (lf 811091)) (node (node (lf 50031738724379) (lf 117661166649416) (lf 50031738724379) (lf 50031738724379)) (lf 127007486189767) (lf 107598678076773038304034852) (lf 14020102025499227619388)) (node (lf 385063) (lf 5302214727) (lf 1117024664621449416) (lf 3244301)) (node (lf 16040452263) (lf 66526963769431) (lf 69826572574767) (lf 3244363))) (node (node (node (lf 1812111379) (lf 1245208) (lf 1812111379) (lf 1812111379)) (lf 11732696719070832476190) (lf 122610245099679) (lf 991351)) (node (node (lf 1946378261) (lf 136353804124246) (lf 1946378261) (lf 1946378261)) (lf 99135754527527676485877768) (lf 108203214782563297027211302) (lf 140204310388927)) (node (lf 10920940896786848202760) (lf 1712209) (lf 1062978719843958954) (lf 3244315)) (node (lf 417811) (lf 119311441666201) (lf 132507192058063) (lf 3318163))) (node (node (node (lf 12147990677) (lf 119858847760436) (lf 12147990677) (lf 12147990677)) (lf 15235326147) (lf 123710025179345) (lf 113643749955258445950943288)) (node (node (lf 86441664369572614550798358) (lf 138553498501216) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 58829979639883) (lf 7047274597) (lf 70926889590881)) (node (lf 129205167022243) (lf 1080987069898670284) (lf 68726792429645) (lf 3309873)) (node (lf 11437512781245633052694) (lf 12765696389844702937114) (lf 9372022478413690945710) (lf 3457383))) (node (node (node (lf 1253401) (lf 128655343566906) (lf 1253401) (lf 1253401)) (lf 1026932878649893058) (lf 106993846205060452603936802) (lf 1153058409375531192)) (node (node (lf 123156108132508) (lf 139653681234026) (lf 123156108132508) (lf 123156108132508)) (lf 5436448837) (lf 8121032777) (lf 3187075)) (node (lf 129754184655018) (lf 103367511432038939215151174) (lf 139104396091565) (lf 3178813)) (node (lf 16644513944) (lf 16980385997) (lf 9445818464107210014896) (lf 3482023)))) (node (node (node (node (lf 1417373) (lf 3441021) (lf 1417373) (lf 1417373)) (lf 68723570810925) (lf 69825364418639) (lf 2023651)) (node (node (lf 10404368998033204142098) (lf 126457259802696) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 127008023044291) (lf 1062977070778040516) (lf 17181941996)) (node (lf 6912532515) (lf 7449862223) (lf 59930565173323) (lf 3162383)) (node (lf 7583703087) (lf 66526426882073) (lf 69826438324303) (lf 3227987))) (node (node (node (lf 5570224147) (lf 123155503644696) (lf 5570224147) (lf 5570224147)) (lf 139650796044462) (lf 140202699579551) (lf 7986798679)) (node (node (lf 1286299) (lf 125358956118106) (lf 1286299) (lf 1286299)) (lf 128107668906183) (lf 131407277777063) (lf 1153061708850118846)) (node (lf 58827831894059) (lf 62127843418185) (lf 68727060930667) (lf 3359011)) (node (lf 93091568025198314593337364) (lf 16711885001) (lf 140203773485287) (lf 3473761))) (node (node (node (lf 47830836387863) (lf 128654940913716) (lf 47830836387863) (lf 47830836387863)) (lf 1017924579749298371) (lf 17248821409) (lf 113643749955257345633878072)) (node (node (lf 10671579287) (lf 131956697071716) (lf 10671579287) (lf 10671579287)) (lf 113813212455107) (lf 66527500755017) (lf 141304359002353)) (node (lf 1053944579064422562) (lf 5839151123) (lf 139104396091627) (lf 3473717)) (node (lf 3825639449) (lf 14698504347) (lf 111225898279995991730552880) (lf 3391851))) (node (node (node (lf 101715094462613) (lf 139650460008506) (lf 101715094462613) (lf 101715094462613)) (lf 47834058006599) (lf 15369789603) (lf 8389615675)) (node (node (lf 15235113123) (lf 138555109113976) (lf 15235113123) (lf 15235113123)) (lf 1679563) (lf 136905372803303) (lf 3326211)) (node (lf 4228259887) (lf 103367511432038389123694614) (lf 9298240007368016167084) (lf 3547567)) (node (lf 33539064487963) (lf 1135030266031079580) (lf 9445818463007429755056) (lf 3473779))))) (node (node (node (node (node (lf 141841429446674) (lf 3408249) (lf 141841429446674) (lf 141841429446674)) (lf 104466155389082) (lf 53332690034719) (lf 958515)) (node (node (lf 6789122479188201341064) (lf 1867876) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12027664488512367419458) (lf 15772442787) (lf 8255266875)) (node (lf 55528894275619) (lf 1679557) (lf 136904835899593) (lf 3514795)) (node (lf 7449600047) (lf 999917878962077846) (lf 69826572574827) (lf 3342663))) (node (node (node (lf 148439304618014) (lf 3383707) (lf 148439304618014) (lf 148439304618014)) (lf 4228341807) (lf 123710025162959) (lf 8389566565)) (node (node (lf 102815008776339) (lf 139651399532616) (lf 102815008776339) (lf 102815008776339)) (lf 1035945575865450695) (lf 1892455) (lf 115457138711704186634747966)) (node (lf 15436464295) (lf 13893198023) (lf 131407411962059) (lf 3326223)) (node (lf 16107577518) (lf 15101272279) (lf 110621361578709332567638062) (lf 3490135))) (node (node (node (lf 1220629) (lf 136349643374616) (lf 1220629) (lf 1220629)) (lf 5033730115) (lf 12987084341976450662480) (lf 16712130775)) (node (node (lf 4228128799) (lf 138553095848026) (lf 4228128799) (lf 4228128799)) (lf 7969930299079227113608) (lf 9076843046387410583718) (lf 70927023841401)) (node (lf 102816082665643) (lf 123709085573321) (lf 68726792478797) (lf 3457321)) (node (lf 12349513876) (lf 136903761928345) (lf 140203773452495) (lf 3391845))) (node (node (node (lf 87421443301523) (lf 1523770) (lf 87421443301523) (lf 87421443301523)) (lf 13490495683) (lf 6778806339) (lf 141303956185273)) (node (node (lf 14966841503) (lf 131956831289446) (lf 14966841503) (lf 14966841503)) (lf 129206509461699) (lf 7584161893) (lf 141304224751841)) (node (lf 4094042157) (lf 1777813) (lf 130307900350637) (lf 3473719)) (node (lf 3825639449) (lf 2072795) (lf 132507192074449) (lf 3285391)))) (node (node (node (node (lf 13020446866) (lf 3506553) (lf 13020446866) (lf 13020446866)) (lf 12550750362) (lf 69825498701903) (lf 1007715)) (node (node (lf 7969822190145161576584) (lf 2031736) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 118210990497987) (lf 107598678076773038304280612) (lf 70926889492541)) (node (lf 55528894341157) (lf 5436465223) (lf 1080992019110461640) (lf 3227913)) (node (lf 12819226795) (lf 1108007568553853078) (lf 62129856897103) (lf 3457353))) (node (node (node (lf 13825851550) (lf 3506559) (lf 13825851550) (lf 13825851550)) (lf 69823216705567) (lf 140202833862815) (lf 8523817079)) (node (node (lf 837756402579759250) (lf 126458199326806) (lf 837756402579759250) (lf 837756402579759250)) (lf 48933703852101) (lf 108203214782563847118798886) (lf 141304358887647)) (node (lf 3288637449) (lf 16040714439) (lf 1071986469458690250) (lf 3490073)) (node (lf 3557187603) (lf 123709622509769) (lf 132507192090831) (lf 3440987))) (node (node (node (lf 10268876947) (lf 1474612) (lf 10268876947) (lf 10268876947)) (lf 6644392003) (lf 12987084341976047943712) (lf 1144050661371723990)) (node (node (lf 4228112407) (lf 128657893703776) (lf 4228112407) (lf 4228112407)) (lf 8560262142083443753096) (lf 62129454243941) (lf 70927023808609)) (node (lf 129205167038635) (lf 132506252353737) (lf 62129722662957) (lf 3309867)) (node (lf 4228177943) (lf 50033349713947) (lf 8855513644349823500462) (lf 3359079))) (node (node (node (lf 86871620378770) (lf 123157785346106) (lf 86871620378770) (lf 86871620378770)) (lf 13758963909) (lf 6913024035) (lf 1153058410315186360)) (node (node (lf 1297054836638056472) (lf 131957099724906) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 1053955576194228418) (lf 66528037642313) (lf 1157564758855909600)) (node (lf 11879686315) (lf 48934106488855) (lf 132507057823949) (lf 3391803)) (node (lf 136901614280857) (lf 1843405) (lf 141303419314353) (lf 3408241)))) (node (node (node (node (lf 1638537) (lf 3375485) (lf 1638537) (lf 1638537)) (lf 68723570860085) (lf 52232909938719) (lf 811059)) (node (node (lf 50031738740763) (lf 119860189937736) (lf 50031738740763) (lf 50031738740763)) (lf 127008023060679) (lf 128108474425541) (lf 14020088513050675347516)) (node (lf 6912598055) (lf 7449731147) (lf 1925227) (lf 3260685)) (node (lf 16040583343) (lf 53332287348761) (lf 69826438324327) (lf 3178833))) (node (node (node (lf 5570207763) (lf 109961363914776) (lf 5570207763) (lf 5570207763)) (lf 140200551866543) (lf 140202699612367) (lf 8523800679)) (node (node (lf 4093911069) (lf 138552827412566) (lf 4093911069) (lf 4093911069)) (lf 99135754527527676485861384) (lf 131407277777123) (lf 140204310257855)) (node (lf 10920940896786848186376) (lf 53331750412361) (lf 1071985919098699946) (lf 3440927)) (node (lf 1482805) (lf 136903762043033) (lf 132507192058031) (lf 3375457))) (node (node (node (lf 810733705035423890) (lf 123157382692916) (lf 810733705035423890) (lf 810733705035423890)) (lf 13624729795) (lf 141302345490641) (lf 113643749955258445950812216)) (node (node (lf 10805829783) (lf 139653010145376) (lf 10805829783) (lf 10805829783)) (lf 58829979607107) (lf 66528037642343) (lf 70926889525345)) (node (lf 837765199746654370) (lf 1080987069898653896) (lf 68726792429613) (lf 3375413)) (node (lf 11437512784544570589206) (lf 104576584825607806998102042) (lf 1974385) (lf 3506535))) (node (node (node (lf 13745439023113) (lf 131953878499386) (lf 13745439023113) (lf 13745439023113)) (lf 1630279) (lf 15504023779) (lf 8523849851)) (node (node (lf 6644080675) (lf 136355548954736) (lf 6644080675) (lf 6644080675)) (lf 7315497029) (lf 132506789404901) (lf 3195139)) (node (lf 1433647) (lf 103367511432038939215151126) (lf 139104127590605) (lf 3277117)) (node (lf 1531963) (lf 16980385949) (lf 8892402629997261095088) (lf 3359091)))) (node (node (node (node (lf 1679517) (lf 3473789) (lf 1679517) (lf 1679517)) (lf 68723570810909) (lf 69825364418591) (lf 2015458)) (node (node (lf 102815008792731) (lf 128656283091016) (lf 102815008792731) (lf 102815008792731)) (lf 127008023109831) (lf 129757943210210) (lf 2089087)) (node (lf 6912598055) (lf 14027448523) (lf 61030076801099) (lf 3211535)) (node (lf 7583703085) (lf 66526963769417) (lf 69826438324271) (lf 3359063))) (node (node (node (lf 10134659219) (lf 125354526933016) (lf 10134659219) (lf 10134659219)) (lf 139650796044446) (lf 8265145767599913156766) (lf 974951)) (node (node (lf 1319069) (lf 126458467762266) (lf 1319069) (lf 1319069)) (lf 128107132035269) (lf 127008828350631) (lf 1153061708849987774)) (node (lf 58827831861283) (lf 62128917192781) (lf 62129722712141) (lf 3391779)) (node (lf 93091568007182266614972436) (lf 14564270233) (lf 131407411994831) (lf 3490145))) (node (node (node (lf 5838675991) (lf 131953475846196) (lf 5838675991) (lf 5838675991)) (lf 1613893) (lf 9445746397715736690848) (lf 141303956300009)) (node (node (lf 12819095707) (lf 136354743648356) (lf 12819095707) (lf 12819095707)) (lf 129206509478091) (lf 8121032807) (lf 141304358969585)) (node (lf 1417261) (lf 6107586627) (lf 132507057873101) (lf 3522869)) (node (lf 8120639541) (lf 122610245001371) (lf 132507192107241) (lf 3441003))) (node (node (node (lf 101715631349911) (lf 1638472) (lf 101715631349911) (lf 101715631349911)) (lf 56630151028807) (lf 15772475619) (lf 8523833451)) (node (node (lf 124256223805603) (lf 139654620758136) (lf 124256223805603) (lf 124256223805603)) (lf 15906480331) (lf 132506789404873) (lf 3350935)) (node (lf 7449485359) (lf 122610110881991) (lf 9298240007368015970476) (lf 3178821)) (node (lf 94905178124558541550665770) (lf 1826911) (lf 974965) (lf 3506547))))) (node (node (node (node (node (lf 1335443) (lf 3424633) (lf 1335443) (lf 1335443)) (lf 12752216234) (lf 53332690001999) (lf 1007735)) (node (node (lf 7969714099905612644488) (lf 1884262) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12027736546106405347394) (lf 8634112179769926238370) (lf 8255135803)) (node (lf 3557138469) (lf 15906480325) (lf 136905372803273) (lf 3547567)) (node (lf 11879702699) (lf 1108007568621101206) (lf 62129856929871) (lf 3375433))) (node (node (node (lf 1433759) (lf 3408255) (lf 1433759) (lf 1433759)) (lf 4228341791) (lf 140202833862871) (lf 8389566517)) (node (node (lf 120407194820755) (lf 119861129461846) (lf 120407194820755) (lf 120407194820755)) (lf 1035945575865442498) (lf 61029808365639) (lf 115457138711704186634616894)) (node (lf 3288653861) (lf 14966972619) (lf 131407411962027) (lf 3195157)) (node (lf 434227) (lf 14564384969) (lf 110621361574202983892762670) (lf 3539287))) (node (node (node (lf 29138736029715) (lf 138548666662936) (lf 29138736029715) (lf 29138736029715)) (lf 5570601027) (lf 12987084341976450662432) (lf 17114783975)) (node (node (lf 6375612447) (lf 139652607492186) (lf 6375612447) (lf 6375612447)) (lf 8560226109437932765320) (lf 9076870068535266164902) (lf 70927023841393)) (node (lf 129204361732267) (lf 132505178595529) (lf 68726792478765) (lf 3522857)) (node (lf 1482900) (lf 9150593986187843141784) (lf 140203773452463) (lf 3424613))) (node (node (node (lf 118207768879251) (lf 109963645616186) (lf 118207768879251) (lf 118207768879251)) (lf 13758931139) (lf 6778806307) (lf 141303956054201)) (node (node (lf 1318945) (lf 136354877866086) (lf 1318945) (lf 1318945)) (lf 129207314800843) (lf 66527500738633) (lf 141303956250849)) (node (lf 7315267629) (lf 1613973) (lf 139104127639757) (lf 3506487)) (node (lf 8120639541) (lf 1794205) (lf 132507192074417) (lf 3309935)))) (node (node (node (node (lf 4899151881) (lf 3539321) (lf 4899151881) (lf 4899151881)) (lf 104466155389082) (lf 69825498701855) (lf 1007699)) (node (node (lf 7969822190145161560200) (lf 2064508) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 127007083520195) (lf 107598382910851810972958756) (lf 14020102025499227619436)) (node (lf 1368103) (lf 6376005711) (lf 1117020816129425608) (lf 3178765)) (node (lf 16040452267) (lf 1777753) (lf 62129856897071) (lf 3490121))) (node (node (node (lf 1204243) (lf 98966247473176) (lf 1204243) (lf 1204243)) (lf 8523341871) (lf 122610245099727) (lf 8121147495)) (node (node (lf 981871590655615122) (lf 128657222615126) (lf 981871590655615122) (lf 981871590655615122)) (lf 99135754527527676485877828) (lf 108203214755541699262988326) (lf 141304358887615)) (node (lf 10920940896786848202788) (lf 16040845519) (lf 1071986469458690218) (lf 3162395)) (node (lf 483379) (lf 136904298930391) (lf 132507192090799) (lf 3490139))) (node (node (node (lf 12147925139) (lf 109963242962996) (lf 12147925139) (lf 12147925139)) (lf 13356277955) (lf 15101321425) (lf 2039929)) (node (node (lf 6375596055) (lf 131956428636256) (lf 6375596055) (lf 6375596055)) (lf 1663051) (lf 66527500755045) (lf 70927023743073)) (node (lf 102816082649251) (lf 1008921229322191048) (lf 68727060930637) (lf 3178801)) (node (lf 11437512784544570687526) (lf 12765696389844703002698) (lf 9372026984762365821102) (lf 3408231))) (node (node (node (lf 117658348617879) (lf 125356808634426) (lf 117658348617879) (lf 117658348617879)) (lf 15369576645) (lf 7181459523) (lf 1153058410315055288)) (node (node (lf 123705863954585) (lf 136355146301546) (lf 123705863954585) (lf 123705863954585)) (lf 5167996997) (lf 8121098345) (lf 1157563659344281824)) (node (lf 15906218155) (lf 52232641470535) (lf 132507057823917) (lf 3440955)) (node (lf 12416614552) (lf 2072801) (lf 132506789224625) (lf 3441009)))) (node (node (node (node (lf 630813) (lf 3391869) (lf 630813) (lf 630813)) (lf 68723570860077) (lf 69825364451407) (lf 679987)) (node (node (lf 50031738707987) (lf 123158724870216) (lf 50031738707987) (lf 50031738707987)) (lf 118211393151171) (lf 130307497681093) (lf 14020102025498824900668)) (node (lf 843815) (lf 6375989319) (lf 61030211084363) (lf 3293453)) (node (lf 8781505959783715651750) (lf 66526426882121) (lf 61030076833871) (lf 3342673))) (node (node (node (lf 1812127763) (lf 117657945423896) (lf 1812127763) (lf 1812127763)) (lf 140200551866527) (lf 140202699612319) (lf 8523800663)) (node (node (lf 4093878293) (lf 139652339056726) (lf 4093878293) (lf 4093878293)) (lf 128106595147973) (lf 128108608643271) (lf 140203773386943)) (node (lf 1400875) (lf 62128917192783) (lf 1941613) (lf 3178785)) (node (lf 33538661834789) (lf 15101272265) (lf 140203907735759) (lf 3408225))) (node (node (node (lf 1237015) (lf 125356405981236) (lf 1237015) (lf 1237015)) (lf 15235342531) (lf 141302345490593) (lf 113643491687329514818043960)) (node (node (lf 12819112095) (lf 126459138850916) (lf 12819112095) (lf 12819112095)) (lf 12175256455500821782594) (lf 62129454243913) (lf 70926621089889)) (node (lf 1053937981860438178) (lf 6107619411) (lf 110016382146554406048989228) (lf 3391797)) (node (lf 1515577) (lf 14967070923) (lf 111225898279995991999184976) (lf 3539303))) (node (node (node (lf 84628054252200188107210772) (lf 136351925076026) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 47833655337027) (lf 15772459235) (lf 8389615723)) (node (node (lf 87650737709102135901454371) (lf 138554572243056) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 14027432139) (lf 136904835916005) (lf 3219847)) (node (lf 3288719403) (lf 103367511405016791359471638) (lf 139104127590573) (lf 3277119)) (node (lf 34638710399019) (lf 2072781) (lf 9445818464107209818288) (lf 3391859)))) (node (node (node (node (lf 1679533) (lf 3506557) (lf 1679533) (lf 1679533)) (lf 11658617006051033448476) (lf 105785658228184424664121374) (lf 8389599349)) (node (node (lf 120407194837147) (lf 131954818023496) (lf 120407194837147) (lf 120407194837147)) (lf 963883583378350274) (lf 127558718603460) (lf 70927023726655)) (node (lf 127005338427555) (lf 14027448519) (lf 109412288176133265261609034) (lf 3244303)) (node (lf 1369155862660497452) (lf 53332287234073) (lf 69826438291535) (lf 3408215))) (node (node (node (lf 10403094675) (lf 126454038577176) (lf 10403094675) (lf 10403094675)) (lf 139650795946142) (lf 9371954918371161129118) (lf 974935)) (node (node (lf 1286293) (lf 128657491050586) (lf 1286293) (lf 1286293)) (lf 128107668906181) (lf 9076870068535266394310) (lf 1153061708313116862)) (node (lf 10994520702001000833058) (lf 62128917192777) (lf 68726792478821) (lf 3457315)) (node (lf 12349513876) (lf 16711884953) (lf 131407411994799) (lf 3514795))) (node (node (node (lf 5838659603) (lf 136351522422836) (lf 5838659603) (lf 5838659603)) (lf 55530505183301) (lf 1859683) (lf 136905775456441)) (node (node (lf 14966579355) (lf 138553766936676) (lf 14966579355) (lf 14966579355)) (lf 129206375243971) (lf 7047274569) (lf 141304358969569)) (node (lf 3288703019) (lf 6107586579) (lf 132507057873069) (lf 3359031)) (node (lf 466969) (lf 122060489179290) (lf 141303419363565) (lf 3457387))) (node (node (node (lf 101715631349909) (lf 1753174) (lf 101715631349909) (lf 101715631349909)) (lf 56630687899719) (lf 15504007363) (lf 8523833435)) (node (node (lf 3020202019) (lf 139654889193596) (lf 3020202019) (lf 3020202019)) (lf 14027432133) (lf 136904835915977) (lf 3416479)) (node (lf 7449468971) (lf 122609976533143) (lf 9298240007367613317292) (lf 3342661)) (node (lf 94905178124558541550665754) (lf 53332690034775) (lf 1007733) (lf 3539315))))) (node (node (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (lf 12752216218) (lf 69825498701911) (lf 974947)) (node (node (lf 7969822190145161576596) (lf 1917034) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12027736550504854511682) (lf 1876069) (lf 2072701)) (node (lf 6778363941) (lf 1941709) (lf 9150666052579048063176) (lf 3383707)) (node (lf 12819243183) (lf 1108004270018969750) (lf 62129856929839) (lf 3408201))) (node (node (node (lf 1695903) (lf 3441023) (lf 1695903) (lf 1695903)) (lf 8523341883) (lf 123710025162911) (lf 7852564533)) (node (node (lf 120409073901723) (lf 123159664394326) (lf 120409073901723) (lf 120409073901723)) (lf 1646665) (lf 61029808365607) (lf 141304358953183)) (node (lf 2617548809) (lf 16040714443) (lf 131407411765419) (lf 3227925)) (node (lf 3959857203) (lf 16711885015) (lf 132507192090855) (lf 3359067))) (node (node (node (lf 29139004497941) (lf 139648178307096) (lf 29139004497941) (lf 29139004497941)) (lf 5033746499) (lf 12987084341976450596896) (lf 17114783959)) (node (node (lf 2080595991) (lf 125359358771296) (lf 2080595991) (lf 2080595991)) (lf 8560262138234951729288) (lf 9076870067985174806694) (lf 70927023841377)) (node (lf 102815948431523) (lf 132506252353743) (lf 68727060930661) (lf 3162411)) (node (lf 4228325399) (lf 1794139) (lf 9372026984762366017742) (lf 3457381))) (node (node (node (lf 118208171548823) (lf 117660227125306) (lf 118208171548823) (lf 118208171548823)) (lf 125907840311491) (lf 7181492323) (lf 136904835801273)) (node (node (lf 53328528793625) (lf 138553901154406) (lf 53328528793625) (lf 53328528793625)) (lf 129207314768067) (lf 8121032805) (lf 1157564759124410592)) (node (lf 4094009381) (lf 14497120404) (lf 139104127639725) (lf 3522871)) (node (lf 66524279119897) (lf 16980336845) (lf 141303419347177) (lf 3342703)))) (node (node (node (node (lf 145140366901257) (lf 3187075) (lf 145140366901257) (lf 145140366901257)) (lf 33539064504365) (lf 52232909938767) (lf 1007667)) (node (node (lf 1269787) (lf 2080894) (lf 1269787) (lf 1269787)) (lf 118211393167559) (lf 107598678058756990325784612) (lf 114852675792889672658419772)) (node (lf 319523) (lf 7449747535) (lf 1117024664621465800) (lf 3195149)) (node (lf 12819226791) (lf 53332287348809) (lf 69826572574799) (lf 3162443))) (node (node (node (lf 1543675923) (lf 102264782405656) (lf 1543675923) (lf 1543675923)) (lf 8523341855) (lf 140202699612375) (lf 8121147479)) (node (node (lf 2214830107) (lf 131955757547606) (lf 2214830107) (lf 2214830107)) (lf 99135754527523827993837576) (lf 108203214782563847118569510) (lf 141304358756543)) (node (lf 10920940896786177097736) (lf 8781650092566125297862) (lf 1071986469458493610) (lf 3195163)) (node (lf 417827) (lf 136903762043081) (lf 140203907735783) (lf 3162463))) (node (node (node (lf 12147957909) (lf 117659824472116) (lf 12147957909) (lf 12147957909)) (lf 13624713411) (lf 17248821471) (lf 113643749955258445950943320)) (node (node (lf 6375858207) (lf 136354475212896) (lf 6375858207) (lf 6375858207)) (lf 58829979623499) (lf 57731273498697) (lf 70926889590897)) (node (lf 129205167055019) (lf 1080978823360118984) (lf 68727060930605) (lf 3211569)) (node (lf 11437512784544570687510) (lf 12765696389844703002650) (lf 9372026984762097385646) (lf 3424615))) (node (node (node (lf 117658348609682) (lf 126456320278586) (lf 117658348609682) (lf 117658348609682)) (lf 15369609413) (lf 7181459491) (lf 1121531562716496056)) (node (node (lf 88521290514584) (lf 138554169589866) (lf 88521290514584) (lf 88521290514584)) (lf 7315497035) (lf 7584161865) (lf 3162371)) (node (lf 15906250925) (lf 47834326425623) (lf 139104396091597) (lf 3522875)) (node (lf 16644513972) (lf 1843357) (lf 9445818464107210014928) (lf 3457393)))) (node (node (node (node (lf 147339658756124) (lf 3416479) (lf 147339658756124) (lf 147339658756124)) (lf 68723570860061) (lf 69825364451359) (lf 111830139851395718072385586)) (node (node (lf 10404224882845128286226) (lf 125357748158536) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 127007486173379) (lf 130307766132933) (lf 17249050861)) (node (lf 56628003266595) (lf 7449731143) (lf 61030211084331) (lf 3326221)) (node (lf 1450033) (lf 48934106505241) (lf 61030076833839) (lf 3162451))) (node (node (node (lf 3422740499) (lf 119856968712216) (lf 3422740499) (lf 3422740499)) (lf 105015844126878) (lf 140202699579599) (lf 1040503)) (node (node (lf 10537361557) (lf 123159932829786) (lf 10537361557) (lf 10537361557)) (lf 128107132035271) (lf 135805726957799) (lf 1153061708850118878)) (node (lf 58827831877675) (lf 53331750395977) (lf 62129722712165) (lf 3277089)) (node (lf 93091568025198314593337380) (lf 16711950553) (lf 140203907735727) (lf 3440993))) (node (node (node (lf 2080579607) (lf 126455917625396) (lf 2080579607) (lf 2080579607)) (lf 15235375299) (lf 17248821457) (lf 113643749955258445145505848)) (node (node (lf 14966595743) (lf 128658162139236) (lf 14966595743) (lf 14966595743)) (lf 12175328513094859710530) (lf 7584161895) (lf 141304359002361)) (node (lf 1053944578930204834) (lf 5839151171) (lf 132507057873125) (lf 3424565)) (node (lf 466997) (lf 14967070875) (lf 111225898279995991999184944) (lf 3359083))) (node (node (node (lf 84122774184073) (lf 138550948364346) (lf 84122774184073) (lf 84122774184073)) (lf 56629748359235) (lf 15369789635) (lf 8389615707)) (node (node (lf 11476983971) (lf 139654083887216) (lf 11476983971) (lf 11476983971)) (lf 13758980293) (lf 128108608659657) (lf 3227907)) (node (lf 3288719399) (lf 103367511432038939215052822) (lf 9298240007368016167116) (lf 3350935)) (node (lf 34638710399003) (lf 2072733) (lf 9445818464106941382832) (lf 3424627)))) (node (node (node (node (lf 13691617436) (lf 3539325) (lf 13691617436) (lf 13691617436)) (lf 11658900734477227884572) (lf 123710025195735) (lf 8121131109)) (node (node (lf 102814874558611) (lf 136352864600136) (lf 102814874558611) (lf 102814874558611)) (lf 1035941177416278210) (lf 129757741859012) (lf 69826438225983)) (node (lf 11678310562) (lf 14966989007) (lf 109412288176133265261609002) (lf 3260687)) (node (lf 132503030849709) (lf 66526963769369) (lf 69826438291503) (lf 3424599))) (node (node (node (lf 10403111059) (lf 128653061865496) (lf 10403111059) (lf 10403111059)) (lf 1144019321196232862) (lf 9371954918370892693662) (lf 17114800375)) (node (node (lf 1302559) (lf 131956025983066) (lf 1302559) (lf 1302559)) (lf 128106595131529) (lf 9076870068535266394278) (lf 1148553160883421374)) (node (lf 10994736874783114616866) (lf 12396644407632502292552) (lf 59930565189709) (lf 3522851)) (node (lf 1507509) (lf 136904298930377) (lf 140203773485263) (lf 3228003))) (node (node (node (lf 5838725143) (lf 138550545711156) (lf 5838725143) (lf 5838725143)) (lf 1459208065542299714) (lf 6913040483) (lf 136905775325369)) (node (node (lf 12819095703) (lf 139653278580836) (lf 12819095703) (lf 12819095703)) (lf 129207314784459) (lf 66528037642341) (lf 141304358904033)) (node (lf 7315234859) (lf 12470404365078690807826) (lf 139104127639781) (lf 3408183)) (node (lf 991289) (lf 1843419) (lf 132507192107185) (lf 3342701))) (node (node (node (lf 101715094446217) (lf 1785946) (lf 101715094446217) (lf 101715094446217)) (lf 56630687883331) (lf 15504007331) (lf 8523833403)) (node (lf 3557072931) (lf 1712333) (lf 136905372803301) (lf 3449251)) (node (lf 4228243495) (lf 135804653068439) (lf 1957999) (lf 3162439)) (node (lf 94905178115550791936065562) (lf 53332690034767) (lf 958563) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p2398605 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2952551ca4f0d4124ee324893a954313d425f4a9f8fe21fba54ec47309352a6e13e833d05592a6627a849a952f191c1c04a958c8e186a549c569147d2a4632386b6951f14dc54649938b1209f44c986a0951b118424541cb839612ba545c1cf12aa073238ec71d00451bc6378864e951311d424f4a8789e61262542c57f0be927360f389cc8f771ef43dd4a838cea14e43464a81800e02a45204525840a149430d4a7f8fae147a53ec647070929ee53b844494f319e4109869094ef28443d9492f800624bc39a49b58c8626d253ac61d121e151c3784a739306204a3f4c8230fd129c650b86a094df26e43da4a6d8b0229ae23384a88dff1b541cd84eb14ce1bfc3274a698906186a533c6d5067a0e6c2214a65811e0f3a531c2210d7129860218a6083e307bc02781f094c3096c1b34a5f9492186a509c627021226023aeca130eb929761d98a1a948b19ec5224a5b824a175a4c8c9910045296614984fd075e0b2252bc1150955295619e84428dfb045430b84ab0dfa1fd2529c1cd14a3209c3b0c8070ec1293e41387cf900e1f3a526c47b0a55292e3d187bd0ec929260028007090920163ce88170fe91bfe37f88048f3718f43cd4a47942220023cdc05b06e51c1e31e805b0e0e1e6c1b94a458b061a82501c4610a6e160c3668a030915288e511848a948725642454a4185d60f7251fc6d90d31266e323899a947b164c2544a3b880e1a8248ac9150f8928e619e85d4946f187c31684cd0c9d28d62c984aa946709742444a31822a12b2517c683035a185a516c61f08c214dc26f84888de720443794937926e008a515c047037128a61b181c4922f18b432a470d8e1a005a378c91710091bbe37886ee926309f41b842cf8046168439087b10fc904de09b813b079e0f34048809505a60b3c498456f8d320fdc2b74a27823a12fa510c29b1441289651284ef09c6225a512c8d909d222721f4c4d109d222621f3c3e907cd1d6e27d84be8e0b1d6c382865094472564327478b8fe21e2a510c5b10979287e239849c88ab11540454a1d844e27aa50dc1eb0cd928660ea866c942f20844094a158b522592509c8230f81264e4c983708f3f201c3cf4a1190461e6a507c3bd0cdd28364c187c08eeb1c7c3f18774941709f42544a0988ea186a4eec30d13b91ebe1b281c48e0b1c144064723901e1eba37dc0230df61c8a503c21303f9281619e8448940727dc3504a0181520f724ffc24d053d27f6319859d0d4127ee2b5801e93f3203409787458e0a1d124fbc8210f8127d64f8869093e715a42b8c26d093115be2b7857093e324543ab49ef8b1227b622f84a88923117c256448d891a17fc24849eb880e18d435249e9886e279e2e186b693cb0a4c25e49e3831e00aa37fc6ff0f6d278627c866893bf09cc25449dd861e1a823b8c771043d1d5640b875493b7107c1c247c3902e1f0a2b8c571003d1cae3de872a93b3141433449d784da12724eac5930961274e37f88048e5b203c39649d18d4a0c6435149cf8c8625ea397c02301321c6c408872e939b188432949cb86e20c5c35049c98c5e194a4e3c7d109591d0e40487d109551c063808742938b0b941ee49c38d320fd41fb89c18aea007a4d5c647135526fe2d786b8937b1a444ddc8031373205c40a49b7874e19ba4dac3a70cd91bf637e87cc93671b2c20086a493630fec1c249af884a0e124d6c431071526ae21283a3070926a60dd89a78e0a1d6a4d2c7c70eb1268e36485890cae1a8c4d0c8011043208c410499f930620024cec805100e1fb24cdc42f0715266613d84a88ed31c1c3b4478d89ea19a2381c7030f19265e2af8698932b0ee433449938f3e201c41349918e3a1e063ff8780931f19244c7440f8c720d54207828106e1263e14983a5070d255e4ab8754931b1b94334498b8c4219524c4c1a7042606da4c3c6c30ca126160d281d7022a06ec25687531307208c3e5498188be122a4bfc04f03d607024bec63f0dba0f04336497b874e0e124bcc17502791e3e3c7880f0ef525de24e849b060a15b400f49758656259a4b9c1510a6525c623085370a3d25be320861a92db1b0c4b5c62b0d4525a6230853d0a391f5e40988230fad259e0c9802a92cb18fc36d86b692c72504119820692c3029c015495f828608224aec235046600aa4adc4790c3525663e18957902e200a4aac05f00ba25424a9c7630fa31fc43e849518232046c48dc91b0005253e378805f0e32008a4a6c647046a10e435f47c78e021f1a4a5c05b039d252608a81cc928f0fdc2b2494587ea007a4a1c6b30c35250621a893f886600aa49ec645127711ec30d43e787ce007a49cc5c10b7e00aa49bc71b0deb005c37a870e926b160425546ef8dde000a499c48105ce14c2498c003002e1bbc407870c925f203c377492d839a2004495c8230eb924a60b682048acb159c2b2801e924f18840db492589a6193a491c637044e1a8a490c2930701247e31c84a885130a2448ec2e104b1246e01186f310221c6a48cc71b0045245e34689158dfe206232cc251049e14aa32bc6590bf6195a489c4d30c5a1942488c04d0389243e30f84df0ca1243602783669217013c0e14909920e229c1cd8890920f0e441ca8894920b07540df890383b6212a480c90111b6239426588f29203240446a84d311b1240626684df11c523fe4548391118d) (q (ReplayFast.packedGroup 6 0x13f43344b7b878619b25bcc45f08ca2dc2188c67f0d0a231216bc31116e20b5c274825d05de12325bbcb3716eb1e9c4124b7381d61be439b4b7186220a1400187828f231bdc3c84b6f88be1e9a5b6c35506e52dae5a1867f0cfa21a2452cb6b114a22dc20888a6914b100420388a496d7234c45a83fd11892da60d681cc96cf05142974b65886e2d8e21c802a96c30c7c19482c896bf138c4444b5d82a208125adc6530ca2139c47f4b5986760cd449b4b5780b60dda5aac18d032203ea5a9c875166e23ea5a8c1510ab614b25a7c55b0a552d3627d84bc969719e433a8870969318c43274841908220f45728832968f03840364b458cee19d445e4a3588ce18cc51a4b43966e218a59fcb3f11e214f446f4b418b02147259fc8f11672237a59eca2f167714f42444b3988c2122256ccad911d614f446c4b378c6e089c3524a3191be23a422f863b14612cd619685cf004a10fa599c5e10bce14aa598c6790ce621e2597c4810c352cb65968b2f07360e8441c4b2f912a0e7c4194b2d919e210c1ce889e9657098c1614987906a261a594c0e100dd2c9e23e84bc95df138c27688da95b314e42a388d6906b20d4453839910712b2605e83668ffb0f843fe49ef8cee19e443449d582d614b241ac391073e20d2132c24f04ca203a4d1c67914261a342a38854930f233c45883931085208e429884f0722217240bc2130cf2151c3ff89f10d1d20463d384ad06df0dbc0e8480f8a561fc42be480789da18bc32847ff821225e23fec3d507ca1fc400f47fb87721fe627e866e8fef0b9c12c47f587721fce281866e8fe314ac0b68532820f041c4c047e38d8a27ba3dfc62d15dd1ef62688ad88f63134c4d147ad8d8e2b223d4c63313a91dde30e8986802f1ddc00b40038eee000a011c7b100451c4e3f187128df31f8c37c44718ffe11c2399c7ff0e651bde3ff86f68e531ffc39447278ffe1c9a385c7ff0e151d2640887488e4b2044392435f901e0d7a3a3c80f0e8d1cf6403873c8f4f205c3fa4721902e1c823d1c8170f511dae40b876a8e77208c39d471790461c5a3bcc8230f4d1c7e3bc871e8edf1de43b747998f7a1eb23cbc7bd0f4503d63f880f48c2f1ff430b473f8ff6185a39ec7f70c2d1cee3f986168e731fe430b44718f7e11c21afc79706bd1cce3cc835e81eb1cf407a47218e7603d238fc73f01e91c5e39c80f481a31ccc06840238e42008a389c71f0045005e38b80168e231c4400b46f98e26005a001c6f900051bde37b800292e7120c4b94a8b8c762a2a09bc683026d27be26589ee940719ec50149858c762612118c58904612bbe1ca8aee95eb18e457a4ac18a8e2b0256cc62715b1283622f8a0c934718ac4d14aa78c562a9a53ac6cf14e92c2e3128b0a961b18dc5864b1d8c4a2c42572c6d315c92bce23a8b1c95d718ac5754ae98c7a2ba2564c6351591287633f8a1c93ab119c4ea49878c56261a53cc4cb15e526fe32289be9427189453c498989a2284a4bcc6251311248e33f892292db19cc4b649698cea25a211dc643047505760ae897895af0bdc56b4b2587321e6a591c29b098d2c86172847b0b7614aa58fc2e5065d1f763f887dc902b20543294a218c9228824f2c64913c91d5e40387568fb3192430d471b902e1f62387c67316221664011871b10221c3c34685450a86005a58ec5610a560bdc24c4815902a200a58dc0dd040d156e2ad855d003d2c660a582048e331c640114b1782da055258ac647084a1aea535c27d14d52c4e15882b304820982588c21b0d212c3e0c1818103992c36117840d0d492c2e023821b03711c5600b87b10e292c262088b0786aa0dc23f7c5390d1d1ee63f787f10f712c160d2863d00b607640e88a4b06ed1e26403878905612c0e339868e8de71bcc0014b018cee1a3240ac817102a1a3a57fc63b0eeb046423584aa8463162c2c680230eea08c257ec5930d412a9e2008aa695f7190c3374af9885e1afa57acaf509511fa62ea87cb8fd21f2a57bc2e304b12bd6308837493f726e43f545798ada27ea2bbc577003a15e23bfc80f0efd2bce22f86330b1212aa578c6370c7a22d24bdc8e90c6a22aa11dc0df01c625ea11cc23b004a08e2577c4d904fa193c523837695db20643db869101661112575c6c90ca12ba602d839706e91816302860f0ca6255e4ab8926928b0fdc4a243f187e20fcc00f430b86160dc2573c63f0db619a2572c33d0b02135429c85d495c70c041a647f58fea185a570c5b715bf08cc35c49d98c860ebc4ec4add89fe128256cc10915b2284a56dc0df071528be22f846111c1201631e8a2f100a1e6a38cc80f0e312b664d281b695af093c1754a0d895228342444ad58c2e20141b84ad38dda1ada3f0c80f0fc12b460d381b6955718e45554acf8dae18fc35b4acd834a252a565c6750a7a1a32564c67314752b1e339868c958b132c2444ac38b721ada560c6230da61384346891509151f1640387c4957f1e7c1b84abd83da19ba4f7c6730a8e27bc539868c9577201c3c44ab1874a2ac255cc4730c35070602681c08ecf1de43b34a41800e00fc5204ab78cf61a8a294c52904192ad63248007053201ac1c54ab387b2081a558c64912412abe08481ba955b1b642d786450d6d2a9e33e86cb154d2aae1b884a915531f443d04aa78c9e26864d086a093c319044f04aa5871e) (ReplayFast.packedGroup 6 0x6ea00ac00306222e1425283fb002a234c46888b7119e214c4cb81e5082a105c46580f515621cd446440f5919e079444a84f10ca2200c404880101ea2084464847302562e4c466412b8b06248a00ac4a507f62e140018015080210342058851118623040f28997117a04ac55888bb09b6164c3288b9790022084491412b932e22f40f2848711260e6c3298803101220043aa8a9f0f1620841ff88bb08e604ac45f8b938ad22e3e279849a82570e6c19e858302550ffe2c98922802b12941fd8b8500060c4447d88fd118a21844cb81e507fe100c4788015156223a439ac4db0ca2200c07a8808802b069c0f288a3073613c432988031012202c3aa8a9f0f161eec07a88e904c2005447b846d89e6288200ac8a309e20e6c243833d0256161c38c86fb0e6a1dec3c1801484c311b40cdc35b0f4d0056451833d090e0da414382b1055a0034130801501d6112a095c4f1034e07942ec85d50336066429d87190ef61c3458982110256249a07ac7d1034e119c3d3835d06b6254425585970e3a1bdc09d80ff01e91296252888e96a7039c38c877a944311cc5c944a5894a22024d0c9a10ca112965c280030622129442f88f903ca2d4c1888473171e2cdc41389d30ca213c427688a111ea2ac44c78a2117312e3e27984f711ea1bfc45044a586222e3c42e8851132e2164252885709b62e0e2c9882d8d42209c4e98b9e894b129459b882713a62e0c1c6839b073e21344168b9184da263c149836700ee0b1a252c4a509ee0e6c4264b8f86222e3c5cb882713a6222c26d8b90974313245cfc9030ca12e7619b8442972f1a842c98997110d2e4e2b4849a971f2e3c5cb888508e62e6c5c94b9783ee209c4e98b9697372ac44c789e5065a2e66070843c972f2e0c4454b9583ca194a5c7cb8f110a13dc5c9c87b0736222a5c8c1e50ca12e3e26481f7104e274c5c6c64f11152e2e1078105124d2e160018311074e190c33484f5170a230c468885f11fa239c20089c8970b0e9c321866909ea13fc2648b8507f60e04139888f171a100446688c9132e16245c588ca971b22fc45d8589132e22f45c5c46709522e263e8882912452e165c2884a970f045451a4b85911e0e9c32186690622272456ec4f5110929de475833d1135118e55386a0806b29dc552400388c6229418880350006230c468885f116623f41aa8add071a0e3c4508b7d16a727244734add95ba2cdc4e4882711ce1e7c320879b0cd20ef442249c9966e089c0eb811513912b7627f84f50a0623d447389931141000e001888e955711d42af849a8007000c42549c994a22da2483c27d1555000e44088a5000621f41c6838f034e2dac413876110f6089c5be81d7039a1e8608a88848007229443e8311000621fa2e6c09900921c9c3984471844e073a184c8250d41000e483845d0f42119c236846f139211c4289835500060dc43cb882b166d000e27a864106aa09cc3d984c30afe064435085cd104e20ac184879f0f760dcc02e800311112726483846711091e861aa8add111215a427f84990f420d844f047a189fe15a424c825b110a272413e84dd06e21e843cb878b10560ab435083310afe17ba56ecb3710561eec55289c990f6221c13685030abe1262483c355034e2b543d38273104a1a842bf87b3120e2724553c88513e7162444449c98ad213fc2388add093609f413684751135241e522859308e2238a3d9c47309ea190425e44718ad213fc24d8473110900d62318487114a0c4423888c311a2217c47c88b311fa0d540d381e50722194c40188010eaa1e8c3d38821006911c6238884a894b132455385830b26216c279885688e311c4447400380061e0c552828488e3229418884711162079459b882713a6194c3288909099213b426d826d115e1ecc4554471914a2d4c22e81f7104e274c23888cf03ca194432988070992241c4f988cc88e3209c4e9888b03ca0e44329422b84d209620fbc311166d00d60f286a5045208ac350861107222724400880b14221eec1b883730492129418b81f70e3a03fc01a84709707240c3294b53834e0c445a987a706aa22dc460839103ca194c5c0c80110422cda5a9c1f3100620945a981e50ca619444038391120e132426d88cd04da23243d9c56908e61262231c463110500d637b851b0069118e23187b310f92dde24589190a7e1bd23d9c84b114a0c445c187b310fd2d6e1158229126d1ece0d383550e7620043d98b5b11f51ece0d3835516ed1e660d383550f4e2094352873f0f321e5c39d87530f662e0456a4b5b83ca2d6a5c1c881114a0c44447887f0c22042444581e507222d6c401880110161d543d18a1110421eec1b8837303ee1a925c0c1f706e5118e452887d08c621fa3c8c4f90cd5118e231838d06aa2e04429838f109a2df442b845f10c20c443c88b6a97030e341aa8881071e223c0d3831116d6209c39e845f110a21ec5bec64116f9118e440846310951e4641381ad0e79118e0d38355062204241e9846311fa27ac41380950e79118e0d383551702042423083f7012a1a9447882d78aca1a6204ac46108ca118c22f8355104e20943e2879f0f460dc41e783cd012a1e4416b4b818f4e2094352888e96ff1c9c38841f7819608a435083170e261cdc1e78445012207da1e9c227111d07de0fb80eb03c62b4201ac03507a52dae0f98b6a96fb))) (q (q (ReplayFast.packedGroup 6 0x672497c11516d1248612782f704e109d613a884a8ff709f415647f3824a0ab213ac003111d097613a825c878705e40984003800622020bec3c30fe504fe48c8583027d01ce4f881b88007000c109867f034e1fe4200840d044e05f40eb80731426206440987570ed206e453081fc82fb19fc0d381e3176610040be47f98cfe089c5da4799904a1cde4dc8a12888f09b41b3425d86ae0dc2124ca1314de110a092ca110f09044627e89e481cb0f0c3fc409984920a1204ac3af1241000e0938003111900be32087fa800700bc001809501321b844138757111220ac3dd8829153e1d8433f81a710fe20c420083bd044e075c0e781cd1392083c02a810d021e22143208111002621ec19e84ef01ca0424092885104ba1762072c055034e06ec021808501ca111a12ec57f0b0612fc23d88868223100441287a3104e19fc4c7887d06aa1cf40488110813319fc0f9887f08022d0a04ac003005e1b840d3807103c627cc41387570ec221fc4448011012a163c2c885830b12221c442822703da11ec32081cf0ff6015c43d825d1231025643f84011112025443d839d0e6d025641281e3034e0ee404a84c909fa140c4978884812b22244148a9f104e1f3c3e2882503c6069c51080990a6a02544428799125f220c084845f01e91e661368499058e11744ef40998baa0cc4165825b04da24ba04ac87f080219fc04c88830212280c443847b173621f41c980950f31288644484d709c62214441826d08e60b2c24c82c706020c741a849f3844e19fc09586a484bb13bc006839d0b1222142bf840103c6084410786f516b22e743db8abb17260ac412e827313e612f2497c72f11051c4e009808c805f000c01786870dcd14ee4dd8a12805f00bc41389d30a76234446781e50ca2132427384db09da231c4648a21119914ee29d888a82230d5441587bb104a1e8c41387610cfe089c0e681cf0222017402f83cd0e26092c497473790561eec52a453b805e209c4e981e5172a19441c8839b09b621f444281e50ec2069c11381cf00aa263c43d402f805e220219cc3390a761752048c091079d1c4e5ac8b8081d703ac3898736805f19fc0178b36977f02dc01e8052977b19fc59b402f9116101c1fd867f177a22cc5df88e7156200bc4504bbf8cfe2efa017c4f1005d2efe26d802e977b1004159c3e310fd005600682b1002a0aca09fc749027d2eee07f81ba9457157c24f4211834e0844515415f842a1a3c0af81fa9773154c0834471835a11c2001c00310952ede17a834c8007000c4474b6b872222d2001c00311010266239857080070264001887f0802284c409882116d52ed65098a170d49026604c888e8e63117c268848e81332204001822703e62cc40eb809900e7069c109807281330f1c0d382131426206440987570ed220840dc81fd0d4a00c420680990e621c9c0be804880e72c7440c88130eae1da40394bb3963a27c4585417d881610340d382131426206440987570ed220840dc81fd03f61a8c022817c96ff2dfc0244bb184da12825d7c0c30889272e20c89ca975b0c5c1b849dd881627725d5c641098d0f9e34c857507cd2ea627d89e4974f11d424d4ba581ee054a4d8c75f104a073c352805513612e8e3a0812c87631cec3e0848a83030ec4149838682f705ec0c0812c93bb27742214b8b875e2df24f9c88310a213fc4f94b73910e2b462c18888932f1184456420f841e0414568472596e61112382c4ff0cd510f624181490a59000e001812787c62232017c8f9087a101c205840d07f607945c588030eaa265c400892b10121e2c3b581a70e0a1a7c017821100e706e405881fc805f15fc459875511f2079409381bb039e0734587802f021a045448c88e70e4a1bd423986491562131c02488a104e60e7c0398ba2824f15fc47c81e5039e07345878055021a0454093891911ce1bd423986491562131c1c288a104e60e345d1c33705612dde00681308e0b23e40f28b97171510f620388b30816103447c81e51716200c3aa89970f86237408484e70e0a08445cb8b77087a23bc49d88e6971f11cc2ab8b8e973311d42b1849e972700341594b9188e62e3a5c5c6510ca6132427384db09e20e341c8839f11ba239c45088b3172221125c2c5490676175221ec10908be26242cf843c96ef11842cd8b76970303ac2234add83ca222a382c10909ce1c14568472f821212320bec17d0e5d298601885cc932f07940d38b8a928f1624491485195ba220a39ac33d073a110a001c8810006212a29fc35d0ded000e0018287111910f6247891905e61bd2143c88703ef251c34c412b880221fa00ac241050d000e44780150006069c09581f707f6100445c88c108c204241d3864306220e0433684c904e6075407a87cd0fd628f445d8ab113c2224c45f8537067a160c2ea41f7825607dc264888b06230e9c321866883ef0c4441281f686bf067409943118256220c18881d5136a222a188c10908c2069c07a83a7111504ae0d383690622079409584011172118408484e70ca2200c3e187550f4e122c2478927037600cc29f8541048a08441af870c82570c4409583a50e6a132427384db11aa2ac44c78b9b01c211f423f843d00162d8403280108e6b0e940f281a70ca2200c4418461021203d2095c12b094b139c2788896825707945c0865081eb1f0c3aa848f14c2) (ReplayFast.packedGroup 6 0x30c20bdc5b902f5090e121846498ff18fc447422b88ee08aa5d2c1891749317e1918c7e892b125462f4bcf807e2f3a651c04b008132860d68c20993f089c5b44c9d984e312a64dc4071489315e00280528c5718ac205858f18ad24d637a893499331b1c5634c0d8cf2084c6064c978c4a084c3474c958c8a186a649c36f0f35324612d849c991f30243ea4c8d89ea19043374c8b872230b2644c1510a59321e0d281d0944703dc08f496d89be187c230853714451d6e32285af0eb50bce315859f12da05fc641421f85e6087a642c00700a5320e22f84aa8edb187c3b64c818c86186a63fc253053d252e31b84070726252c5258b5698fb0d54208893084cb09a41324af584fa2bd263dc6a518f3032c1b94bad89ea19aa2c8c591045a25b218cc3191759272e5088821139531de2cf896c8de3151c26f86f098eb0c3418c85d498e7039c222425584aa0a7a638c255054931be30f864f12b2123a636c0a9041531ae29e848a978318ac5e04515879a145435047cb8a8e1f2a483c395120d31a63e784a898cf1f4441487ac98cb26e45414c6384a209c2118c63b046131860eb87bc98bf09441824b7586aa2dd46174bbb8c4206a45dd460d8c1a1a82262c61909893176046808b009601ba62dc2c917ae0b2a133c56104ce14ac1958258986f191461b4c598a6e147262bc6c90d410dbe31e861506dd315643c8b8710e12ade3198ab68c5f054429842858c5e101c36586a106e20c5c1424c538466053c2e086bf0c3214b259bc98314222cda628c1eb002114fe1ad853e989f1924149898f17522c9c0328a86989b188c36988169773188c5dc4c4b973a110c2228333016624da624c88d0fbf1b0c4474555802e1f7c2aa490f921e25645164051809a01440564c0b834a18f43138c0a8df717fc37d492f925e18f40e681cf022a016c41e492f9156219c31d892e841302e4104423183ae08c2182c30504e1311e33e84110d4131165c2870c85ef0bdc1744c438a8e2602620c7a71006195261fc0b90159255e0ed8631034a255c3284935861a24d20bdc47b0c8a131a062c051038901d6089817b0955016602c8373018a01d261ec103035206ea61dc505077e19a261cc3bf16f92fde23d85bd17ed30de2dc86b8986700346194419883227f261ac331032e17ca619c277055d30c61db86dd0cd930be33e84110d4930b61aa83fd06e530ae196852a985316fc21986be984f030c06286a48bc31afc2f086ba984b19e434748158c422052515c4751455308e2ab8a88984319d45da4c1f8dca278260ec33d0bb1306e119820498330c542544c17832608f260ac14f0466083213cc41904f20dc2609c583156d3046069806e981f07b43364ac182122b02606c62500e61a3a3b9c5990e31033631b822f039e033435246f98aa21a322a7c2190a9d087e10f86f90ee5302e22f8ad485ab090c16a4c098ece0742603c63f0d712ebe2048bae980b017c1b94c039002300649581d0843b1be43b9821c8e73138c39c47438c7604540ef874317012ffe2c084670df92ff61fe8aa497f7108435d4815842620525fcc22d161e25aa5fbc14f0a592fd62d38ba897e703a42254a438c42139c0848a430ca12fc607180dd04112a160cb833115092fbe013829e97db1e5c5744beb84fa247e233891e97d318f44a549df93be2a925f3c73b1025035e06b80f0926318e4498491f8b02247a546c10b15192f962b18561003d2f8e08a846903a2017437b4be18c720dd455484ac97bf1414165412584fa0e5c0068ae9024a0ac25eec27f0502246a30bc7670c2d2f6e2ab849a97b30d2c1644bd7849a0a925eac393080a2d5a5e8c16d041508c60d284cb08be262408a87c1130624ac25581d1039a032c1184a8f8baa267432849f1840e082c0c58b168fc71f0c3f547398c4e118439c8a8e8f071f143ab848b0df7184c0db446585da097a19fc6230432154c34742f188ca06a43d341798c4618cc3f186c50ce6151c3118bd50ce61b142c4863313e21a8418a8bd10d4605e406784cb08be151c31185d50e321bec3c987830f960c5412082f10506101c19f49f18b12132c3628623104e20a43e287cf153e27c25e8cbd10d8a19cc2a3862317ab1fac5e9c9b90d1925e637a897897a31624265845f0d8a19cc2a386230baa0aa43e5c4890f8e206c34641798b12132c362854702fe05e453c87cb0bad2f3e06c806a979b11f4543c47f001525e618a8935819e24623fcc1cf02fe07423ccc46712691db6273865084df10544fe422989e21dda107c387065227fa09fc26f150d03fe01d805281932f343fc8889044e075c109867f034e1db4509881910261d5c3b4882112f2083c0fd81fd04521a8c07f80c9027d1db633f879913a1145e33f876d104e07ec28b86a2903f204c3bc83cc8edf1dbc40f4bcd84ea2f2e1f6888c97930ad45e3c24d04e12f162718a8e8f1b19043c64bc384a60c8c14e4a8f82122a3a5e0ca2d13ee291239cc7c70e7108a633f82291383164435145738ae62702384c709001d2ed623387a6976714dc2444b9584da2e4e27b8a1e970313b43284b59871e09f459bc4a90c220dc2537c64109f219ba00ac39d002929864f98a5594421c342a6868c9443085c3484a038f6e2bb45ce870c93e708542a7c54f0d1d27c653c854714b626024efca6f0d192726098812f02c2)) (q (ReplayFast.packedGroup 6 0x2a8a6b6c8a11afe23d23f1c8df0c46234c45188f111d22cfc3f18ae4941b2b6447b88e311d623644578d7d12f6164c3118a0c80eb2374473885f034a01d2118cd83046223f4459840711a108c61188d8502f235b44544d859192101c455423191be23a411888609b0723dc45784071199360623f896e9aff23f445988ef11a2239c3068bea9afb238c13e889c9af7048c07d497b8c6625ea517ca2f11ae119c46a4d799af223dc36388cc9af31b1436988d29aef19cc33a88f09aeb18e44bd4cdb99ca23dc45788cd080e336a6b9c8b1080e233a6b8c8f711d6236445788f310b618d42308a429adf23fc46d4b6b91a62dac47d4cdb91ee23ac46c8cdb115e23cc31a84610c3e1a944fb848898271f043e3882110122d244768c1311f535b620388c69ad711846374bc191ea23f447c88ef178223726b4c8c71196243c4674d67916222a44578a2d1159359636988809ac718f431d88aa9ac332542874d5f834a18b2672cce511ea23e436a88d09abb1d7c4018b4910862a344584d5b8c6218f445849e78c8a279a6acc675110d355e32483869aab08f41034d53860e14aa06cc0d9007e01ba6a8c631099a320c4cf86509a9f14042b84d4d8446089448c4d4b8c62079c26c86549a9311cc1c38385065209526a3c1130b2e12aa6a2c61f122d324e3ce875f1925350e2fa818519791f7e3ef888a9a8312a44cf86549a7f16e435f4d3d809e33f269dc18f023d34e65b28ab0989f13ec6274d3780ca010269ac4ed11991dbe1098c3d0ede07f2699c72d012d33361d28ccc9a63040c377405386ce2b240294d058b863412697c299001534b636788f69a57061c2fa4d298b7a16ec01545b38b6216cc015416f8bee17bc0b781a09a4f1bb435d49f983d200344fc86569a4b0a3c1c147738b361dca483c59308ce241a691c1a30aee05c2690c5eb0bce05c268fc643074e0e02434c6830d0221a268ec3b90a0a2b9a68dc5c9134a1ffa551c593154628d207bc56109ea1ecc25f82e301ee14ca68cc5c50d71345e36c856e83e306fc0f881c49a2b18c43284d13828e0812688c6230c4a2152687c32d005534360ea81c31205342e2d585ad0055342627384db11a908760b4821c987f082c10280db187d18b631684db022a24b649686509a0f0814103814b0142007a493c4cd0c42042c4c08169124d341614884c09a07117c26684889a030f941f0801e99ff0d541fe893099fb0ea41b34c6b88c231aa67dc6df162933e623e800a99ef11dc23c800a99eb18ec4c1892b19aa184c0e84cf3822a2322678c61913ad0e263128b36869f116c17f834e856f109458a8a91032608dc65880d507120adc22d4cef884a2c54548823512ea2a5a676c6e513b127ee4fd85d499d70c9c674c3dd1336339e05c8caa924b18b44924ce599ca1b3c36888cc99cb233c36988f299c71b3c4444b1b870a2c4e01d806a8fe7038c58d477196262d4c224433384f60ccc158407583ae045431d84d108be189c084848f0f821f244c1892b0e8a269c64184ad039a074403a812d036e06ec18b80cb02c602d438c877086eb1fcc1ba49af875a26ba670c3eb07de007a66fc38f126133765278c82918b337447e867711893376339867d1185336e47a867311ed054e29581530a5d336630c86b10a55054e241818b02a5312662488f88c1b1f4441487d30f2e162431a838f0d9a101c306893099af101c4c94cd5822a13742564aa984fa0e5c31c8beb15520dda171c32304a60ba20aac00905c60552669c5c50d7d32ae06c8caa99a313cc25f4ccf8142082a666c28f0701332e0138029047933262c98858998f16d435b4cc580d2002a661c31b176d33063398ac70c6e29c265fc17910b532f60b581a099770eb41c043138cea29c456542cf90421de435286a1079a060c18982ce9677118459d4cb9835a212265bc2f905d52f9e5f3868c996b21cc436823110dd32ce084886c9963037c11b4caf87ba02e40554cad90e6151c4364cab807e02aa5ffc6bb17fe1ada654c45f19512b1622f8ac4995313442544ca7829a081217ac31b05ea0d42652c0670709326e0a78204992f10dc62cc5bf0d6d310e0c985ca97ff037c4ba4bd5832200aa118c54704612f1626b8bfe94c319e453046f18c461bc259bc69b166d000e0d9800284cf12041334b3d8a262cf2566c6cd17a92a360ec8acc9443132c5104a3d8a822a322e4c627178913163198a3c8983131426045c78b8e00a42e440f58c4e03d237cc6250df12ffe31d8bfe94c31b4c53040c98d3603223e5c6230f951bc636786f0902b19e440a474389b61d0a5acc63916b12cde0d980c882bf19e40af40038d36000a483c4d9120d0b6631c8b3684cf0b6413349cb8c6a272a3c1c6270f05290e0f28a4284cb09441324b3d8c462cf240bc627102d1816310860497ab18d464d4bc18d922f025bcc46118b12b3631e8acc84f318d413c454f8c4a153a4abc62112ad28863118c428ad719e4510413f8ad604fa5b8c63d17a927ce33c89f2951b189c54642f18c4e0bc2048c6850121041e2688106848f091c5b8424b84962de2130c68104c12d5e31e8b56947b119c51e4c3d8cf2325a5dcc4d1177127a632389e89597188c5654beb89aa2faa55bc593156d30be31a8c2e9863189c61e426f8cfa09ba0c0c6490301039632080e48c5f120c31744658c7e) (ReplayFast.packedGroup 6 0x3ec6fd820a857f0f7c0a983e5046a03c468083e306ca0d84181825b179209c415f8e17046a08cc11081c51c5636547164b1f886616fc58f4e2d8c321424259894115a536560f984c909f601d40f78e27011a261c6ca814b0b5214bc172802a9c5708847158c950a1138ae0f984c909f601d40f7808d130e389c6ca814b1c5316a42964e279116389636888809b2b369c6ad8e0d1116364c40187c31b2a23546af88549c2f10bc54b4e039b5e052c296853105ca173a6f9c20107b9370606f802a847337cc45a415382a608e24a1c64b0c35054e0a984931c020f7c4a14d5d90ea284c42e49439286380c0a9826d06ca0d841f18d010f5e24f46de894302a6124c6d783030442132428780130b5214ac29682e502d637046ae81ef19620222701c15309262a526d2c00705ce380a366c88f11021b344444bc581c6192421689e30056064c263494392860f7c5e280e31b4a34045e280e3085a385a4a1c153178a124c4a14df19c3e37c43464e1f9426216c541885881931b240644e018c7e186a6d1ca8310e1338e47788a11166239c5f588f499b3064c35b47fb912a1fec4644bc59a02382470a823694bf22342f5cce3111508fe0d68bc482a7297c11f83d502a6038c11b423f847e08e2291c2751b4621da11fca5f1c02098c1b282bf057a08fc2f58cd90c7e387c0c985229c3f18fc68083e507be10f435b86631c4a037c70f4e2581e208dc0468153001601b41ec804099b334041f183df0dda33640c986b10a4708dc06d83dd0a46186a705ca69001535764468863130e356c33c8e230d22382c4dc8d5d10b9388e109884a99b310f435b861919b236bc1ec8cb11c31388622f87ca8bd7297c70082bb0b5219641b28d01087a17ac11b8cb11c3f036c70cc041001517ae2d4818b030e17ac2fa4e018606248413883e507ba001c700423f86062f2411f8647085e0e0415e8e18847f297c70f80e307aa054c11f4e1f94be0c0c5e48e19057a0e041c1861901be36bc11f4e1992420f941b08e189b4b369421f4e1d9c1a2b645e0868d1032204c3e28821167e1a9430386311c0d34ae0c98d2a9c372234363888094bf297c11c4e19870632ac1ee4a5f9a02297c07184331c2f00ac70ac18b030e05c252fca5f000e093c7014a5f9c120c0c1388a5f046d384e6728ad91c1a381c5d988030c9e23fc24487c710361a34708c8d11c1f0e444594bb395b22eca706cd9111b6188c47c4e0b8c9e200c4dc86911119380e70183dc9c13009c06d8ad707b9297e15d83e307ca0f7c01480250326061c56b83dd0156382435b8a5f09fa13ec3764e098d52191431f85f50a11381e46d88f90f9623ca702ca2f0d1a206440987c510422cfc2448d8b0d452ece3e189b90d1a2eca701c0b91c03036c0554dff8a0a13f42e74dfd8c42187c42a4dc991b623ec47c8dc911c9054e0c98b6702a537ee054800a9b6f21d447688f911e636dc42e4df991de2e1c473476f834e1dba62acc5510dd36b6318863711f534b643a8dad11f51b2669688fd11f21b2447a47b191fa239c47c88f510be21140f387b09bef21d447688f310ba069c29c876e819321dc47e88f910be18c40644df5919a23246e988ca9be7219c1c4884e9be321c429c88729bdf221c43e887b110a2fac4444ded91fa18cc4734deb910e2adc4424de9849e002a3f1c8fd0fc623da6f3c2751bbf34446ef4de599662122664ccc910ad378e0ed88609bc3237c43c884703c61ffa6efc8dd0c4e217a6eec04d0015376e443859311093766126829c971b20245c64dd784a2186a6b2cd651111375615d82fd069917ae2f581709ba704543cc4da79206222a6c7cd771b4e2cfc352882713a619446c7465b8cb6186a6e8cdd10cfe19ec4384dd190f21a0c4784dcd8c62373447d4dcf8c62239431988fa9a5b34b447d86c511e502de01e80b69b9b18d44584dcb969621dc34188ee9af335e447e88f50d9a23425d9c8dd11de2ecc47a4dc982f223ca59fcb3f11f9053623c814c9b8f22346dc888e9b8b18dc31d88e89b87198c0df4aa9914223bc47388b311ea2aa44224d2d8d8634b26e0c6c1069a17d46724aa980b62aa26decdbd0c3a189442e4dbf86f60a726dec8f90c42217a6dbc53918792b6656c8db711b931ae3118c6a829b063c0a680fa9b7708d40154db98d8a22226dbc8ef0a6e23d26dac1df0ca136ce46a88d7156e36a65278b869aef35dc6d44db1966219fc43b4daf8326062c2964dad819221726d5c8fb10c20794474862d11f536a66c688fc9b4f1f043e3882110121a9432888fa9b4b00a411f4da39a2209d443c886d10de05e443940b7816e02aa6cec909113e22c41c788ce9b0f361c47d8d9d11f936860148027046d28b646e8a2d11e9281e0d38a06945b28b44774d9f88ce12aa6cdc6311b3622c26cec6d111a5366e318863911c9366645188f111fa237c45a88e9108e09f459e811500b6077467a87c09b2f1f143e78d751b2b28bc688848e9aeb235c45488d5112e09f4262448f891e2cf4084885892f735d44bd88b49b27193c6c8c61d0c3e23726c7c8ed11b62cec47c4d8d8ce619ec4774d879b1a361c47c4d8d8d861b2c4684c498fbe31225b5c8fb11fa2dac46986310da218743278959167d362e46b859311a936264818656920f2284459890711dd361e36388ce9b071b9c2fa4d7f822a)))) (q (q (ReplayFast.packedGroup 6 0x9b47028d9d06ca13247098d9b0bfe187447388b31142336c6c54e13911a36746cd864f100626e40e28e099c0e19e44314e079a521a42702c6471c2e2be4195829e9bff239c45988f511a22a6c4504ce39b96338c6f9c68d1bd7221c29c88889713254425643ff9bf2293c1ff49179b9e23ec47888e9114622d46ac846703be0e5413e8916923721d447688e50b262e245c347318e6221c248bc91b122d35060f2827d1a81267e2c9899f14153796194829e9b1f00fc0054d739ae623ea6c5c1df0cad359e399871c9ab323ec30e88fc9a7f09d44314731835a077c3984c2b85ca30aa696c8ab0f3620f22ecc8ad0f3620fa0b2c5d902ca1752694ce2310c5343e30e888a9a1b124c30d4cdb84fa246e40487d119a9020e0f7808283ff09f466a41fd83fa07fc11182250276246a15ac3e307be0ad261ec52b031a14c2608cbbd10dd2c862e08b66837321540ed81b88d2b1a54348867919591aae4398a1310b5160e2e081450a5912362a38c3c856b30442c1812304b6144428482bd056a336c1b2848d0d56201a246c4c9038a1232403c6451a7d12366e68ce51c1a123406446ab88f62c8461b84350d5605ec29681890055123613a8d2d10da3794424886710e632b424681e512b2201a66dc47b164219246ca8431005634a429684c7028a2e9265cc9151879304e0bc88889823372c706858304b6132460986c906ca36ac31883df038a3044064886d10e221cc23087ca95af0c9c56b49a18c622682609c5830a220ad415e85091b96096c2648e170c8a0f7c6728dab0c62384c22e861a8b070f8c2c14c119b0e09d25f7c387167f00ec0054731844e18b22c1c58304b61324181836507be09c427d87308293120c0a485308e63373c6248e0d038a09d4446873110e9027604e80a5167d28ee447887d110236c451d4b3f967e007a599c9210a1a169c526458387be38342f6888d0b060c0c5e4812316660d8470b8d9b06ca096c26481c511161cc64818b9f10061f0c3aa8bef10da3794398886e97df220c3ff884a967f10f40054b3b834a32e2599c4fb08f630dc4908b328b070f8c2c149f79c1a21d446d88ed11f214f45de89f7167107060ef8e0d1b1e194444688030f8607024cbc1d5121507061138b3a811b361c70688a311f62cfc46986310f8e0e6c4cb4089811a0704608808896d7237c47888fd167e245456543ff90ee239c1ff88ee967721b459d887094032d2444545838b0623fc27d8e0d189222346e2825b09920d941bf881910261f143e789d310422cfc62a8a011b16248a47fc30304e11ace084885e8b070f8c35982bd07be0ad470b8583111a096c26483650bda38346cd837f10321f144e98a0111b623fc5a44a01967a23b4686876c932f20246c946b38a1a160e27d83e104e10dfe441814d9596221a091c14d04d2048a0a9c1530b12160c470415391c6164c475412382a605346878bf704a20934091826306fe380411e8193031e2eac285437f82a6048c0a6825107be343c5fb824d049e0dfc11e865b0d650dfe119837f127e2594190802a829b048c0a983030a0e05344cb849309ea34047008e02932f053418181230a0e054c5e482711a020aec27e814b132e380c2418a0107b2082a500c52f032637fc1968a010015265e119823503472c7c015414d8246068c2498bf71c0208f40a981230606068c2498e0106ca0f7c0a6899683470c0c091850702a6096c264827107be0d941f18d0109fa07140d18b6a978b35643464b6b9af22b640f982211bbe35dc6e28e0500e9068e119863f0346186c242814702e1141e27f850504e1048e09182690a0d17a640088211bd5141e0a981231a1e2fdc128824d049e0c0c110825b099217a41ef836107c6098c6728e0d15b20d4c2838df3178a35dc5f78dcd1b3a2dac66d8dab1826193c6b38803080e26e456388d09a1f094412785311b5e196410083dd01c6343a5e2cbc51b2937ce119802b0866170c1974dab91b623b42308e069b2b19241c0493f846624fa2f4c12304a2093c0a98d0119920f8c0a98123049e09341ef826317ee17a437386b3047917a6119837f005617a418f89e70a1933260a5853086ff08cc11a802b086616d4197414d8926054c1818029029a002c054804115020dfc30d46b192062e7c6b48803080e1f0c6b3464b885a00aa091c64b024634041ef815306061ac4249826d0a1e1f64664814b0a5a12dc5044cc9932e08f45fbc0e31c11265e0148025029a10fc540800a8d630c0c0a983651a02048c1b083df07c6192c0e28d870442096c2648bc904e214243588997029611ec29684b70c35265e6d68d871aee2dac56c8bef1c26336c6d38d69080e265c45446b184422ac435883fb17ee2fbe6bb8e1c93a3240c5cf8803101220044dc87d1104237e44b586a513a21a343488cc90436358455b8bef081a23226b0cd5f11c12fbe2a1859b126d250e43081a51b55192e1f1864b09e609b424983df02460d8437386b312861ac45f7823c8d6700a46ea8d2a8c970c0c13884fb05762f2409183e306ca0f7c1b081530dce34ac358864b047a037c05380e31c12186c2418e188d6308f406f80e307050afe2178e1712ea2a42091c2bf04da124c0918d608bdb389c4464123857e0f7c6808153046613cc09184930c361ac43598dd50bda0c6c6f981708d63186c35486b11a86) (q (ReplayFast.packedGroup 6 0xf7405c8cab000e02ac197825b09920f7c1318d87171909460918ab303460234181814717920d846ca83df1a020d940e2825b07ba02a4242850704a22a1a283cdcd1b0e38342648cc91aee2dac56c8dab1ae2240c5cf86b11ad2200c5e089b91931121604681a30606051c5e483611b2a0f7c1b281c504b6132471a84fb1b3a37346c38e0d11162d2440187c3110635ac443432f8c9226b2069c0d3069d020e0098082857722ac45681151b3d0ad6318863b11c908c63218cba83471a9c118863f056a1a9c0468303065e2f2411881230c7e35d468087e30576098c10381a30cb6344c24241a3814e314c0d1432f8462384c35342318d4e0234181832f1792347c1ef85070d9a0f8c1f2825b099208c40648007049e094413183dd0156009c15e8a2f1aee35b450687cb0c1908c6353808d06060cbc5e48d1f07be141c36683e306ca048c12d84c903e607146ef8523145e35dc5b58bb3104a08c459c45239a0236b40a58932865f1a9c1ef85071a02023418181230926140c13483530192320410383d9014e27dc197814304090cbe2e382a1065e00aa283c6a7011a0c0c27f8bc91a3e141449083df07c60d941f2836104b613241ee85071aee148c00981f3014e036472780f1010a07146cc888310fa01d46cb8d8d1032101c56588ca8a0f1a9c27f8505124202341818bc91a3e318c28383df07c634041b28659199215fc0e28a169b67117c5054a179c9e25ec6ef8ded1662381c50b8a3a9b5b34046408483096d32065598cc89667226c1cd88ca8d4f051c7218d010246032410380a91b65051e0918269019208141348d01028e12de6fd8206811b0f7c1f1808d096e1b0409186a71c422fea353c3df07c6393c25bc3d7024612dc13186a6896f023425b864306062ccc3f14b3591ea188c46c4b33811a27de3218d0c8fc7318c30d44b7896e0234091863f07ae081c15acdd7056912de1f1808d1ca609444b783df1a02394c13189f7096e0fec12d84c912f62cd45998a2f1ada1f8c71e81530626183630688d496670f5432c852f029603224fbc3d7024609a4353c207019112de0468303024613fc2828c630d4e320425b46a78db6388225bc08d09fe0f7c1f184f907ae048c12d84c9096e081c72844b7811a0c0c28283df07c6340428384f907f6132432c89330afe052c4bd8a3b104e1e7c3e7887d10f622045ac888483831b54444408d9ca609a4131851116660f7c1f183611ca6098c13484b7049a0fec12d86a71c2e361c264808d13ee36b40e046a7896e0f8c72983df1a0209447268433128237542db819f0bea1a9c30d4e4d84c609a42648d871c992cce1eb8123040d12de72983d504a230f4615802b086a196459982bd096e2cba72ac7bb15492cce729826304d22cca729c123019238e61eb8206967325ec71c472f8e5e2ce442c4e218c7e3882728cdcb0a4537b643b8ded04e9393e70d888e9b1b18dc6c680751b2e209c7254171833e05c24fcc89b13f220fa726c25b171b38346e68d9d110622345c688869a33191468c4b8d8a7a2e343e38b389c97376c35046cb9116223c36588809c93098c2884e47910e29144444e45872a21f2721c2630a19390641384671c7f1f3c5054d758c7e1aea306c8a9112e236446f8d750c1a231a71ec8e111e2226c45688cb11d6054c3068a0a9c7718fc36d8ae08a531b242108ce487b70f6c2944e339c660af22f2c5e502e138e60a986a09c6f051c6bd4e3589f62cca719c3db040d35ae6b58b390a7a1aca715c329065a131a53fc14701f51fbe33a853914fe1fba713c151041937d66c0800a9b67344c0054cd7910614f4443499f9b3623e447e88e7116623bc450864f08ce267a420c7d1170d0af62958c3d0b9d03261f188410192389c15e4b3d8c46220a15ec0c9057a0c0c2834523911e386c4bd8b3d1476221c5a185931b090af6420850b01920af415a83df1af221043748cd71bbe148c44786291bda18cc336886f11c62354715885699af0ad41ef80c910820d9432e888d04b613246bc888f1b62186c22e88830f96222259ec3ff104e1f143e78c55110e2cf453945239af2148a539c2271b6521061f180c9056a0d940e28840871329cc54142399af23714719888d1b8a08e41c4886510d621bc439827d0c1a04542c484ae871308e41c48cd7109a0e3c429484189fe0f7c6bc84f51b8a212c719886307122232301cdcb1b8a35e46b6888f02a628ec413882510521d843e789b9153e21f46fa8c551be6221c11386031081197632e81c29c6738c447e4cd784ea18042fe82390712213442d885719ae214a718c87910c2189413a4e2f8712212a420cbe9108138b632e81be856b03241f182b509ea389e27e88fe9c3b32d442442b58192048c70e8e27056938ae0ea88169c4f18fc36d85e11c431ae421a84330b6e00aa15ac2b517f6223412d84c910c6221444486791c42220a70ec0c91c2718fc6864cdb8b8200aa5fdcd6511190ad631f86dd17f503261f1888b1c260ad466d863109e60f7c67284c903e236f40644e13856a336c2498c9499b7336c70983df1b0d384e66d84c906ca222c70981c51b79384e1ef8dcf038a09d45cf8877100626e46c54e0596621a42064c9030ca2200c4dc80c91b172cc47034cdb87be17b466d4d41912a229c46488cb10a6119c6a04cdb9116048c1b082b507be) (ReplayFast.packedGroup 6 0xf7c15385d3111a22045dc87030816103448c87190dea1e4c58e834110961a441e180b310620e7c22547318096002a394c56b16b51c5e24087f68227044c2cf8c828e0726e42a88ac68893005c37a879512320d0461384488de71c0c37988868e0701841f18d908de7221437981df0b2604546a846f380c2220a317c10918d518b64dc8aca8bd323ac4658a770ba9145e491887287ff0884103406187c6223c030888a87870eec4864217908a0e7c29140c9871a24344c3406180c21b240648dcf0992085c2ff861d11ce21dc47a85891246209c3e78a56842f032403086c90346373c264821704ef173c544421782a6085c6da8153172d085e437887310e2119c3a141d387160ae41c241cb872a09f40e58af482bf076c426406180c2155c0d18a8881fb084c0d381fa81f7044c1e140619892032428085d3099203ec43c88e911e2119c4518d5911fa23ec6e7891706d206b40ef81150c5a19441128223100620244008c210e021f444958d9f19aa07442ca827700723534011871d0de61d44394813b0e2e03f4030819d16ed03ee06484c907fe03242648dcf123603ec0ef877681f718746e588031012274c4dc87d118aa17a447081ad044e03ec28b8b0281f7200441081ad03be24ac30e88030ed626e4113815f042e03ec0e945e98c3a2e1c39841a3892e068a07dc8e10a8606b406689230ee61c32064c0fb0192173e1f28be48af7118c242c673111903260f8848501f6132406483070af503262e780c91251173e6de86c91b9e23ec47e8de30e061942242c0fb03ff15b468041d3900620244dc87d10d1a37e20c8c47908ee186422e850109921214110895d08660ad46de800b024602a436086df07ba317c0e98d9d1116240c32a81911012215c42787d103fe18b20e9c2b51336385c02a838d1b4e222c32a81911002215c495811503a507fe0d281ff109906466af8884824710cc66340fb87c617a423a812301f630ac0c88daf04a3038c0154191985638ca07dc1230bd211d4046819104a211d407d800a84a302a419783dd1c0636bc16f82e5003e0944015419185ce0964295832b057903ee317815101f60b9429681910b9d17a62f4888e8e0723c447b8c65100517a62f483330d6311e423b86a79222002a32cc28b04b118364778a6d11e917a609184c901920ccc242c32f19ed107e23b800a8833029c10340c99b7a1b246e780c911150a26144800a8667023424f40c984420322128c0df017a0102091c123011a2a22122cc5f0715048e62482510a02228c4788123011a132448b88e908ce356447e88fb07f6373c24383c706d2107c216843111a600ac1cd81730c9e200c404880110161c043c587d112561eec5ce81df022a33546cf831704ee15fc1228d3d108e00343b881310662065c6c1425182460fec6bb85011b9e132420c825111ca227c47688b10b2629ac3e8882918921a82128cc4907f635dc6e784850666239c44c861d0c9e200c400880b137220843dd83df04a22322199c3330c021874483448587be2422199c64f101220043e8882114221a8435289fd0b26226c456825d04fa1efc19989308833048c1fd8d770a02373c04684c9083e361c20c8d3d165a121469e841f07f6148c4018801101626e441087bb0d4218342c988e7113217a4464460d883e0fec477889b119617a630e82508a47193c32b861d03d2211220cc419090b23946bf88ec883336f420c88e71132215c46481e50736262c4018801101626e441087bb04a110666de841917062cca20cc64f1006200440589b910421eec350859311de226c12888ca84f7086434842518d4a1a840c18d010d2211140ad8c9c8247140404684c907be361c09188fb11a6228c47e8d590736245c6e788e911e2119c47d864f10121f446a388011256200c45183c706d2335413d827704a20916474811511f6077c6e78861128606946438c21019600e46b3412387be1404046824504a236746c38dcf099236f44cf812311ca227c47688b1119e164c72087ac824713246c38d9d1b7a267c6bb8dcf02462212199c0cb0c220d645c441238c9e202c3dd88011042200c4dc89d31a021a340ad8333113622b446589eb080e048c5d784191406167c38c43338c9e200441088090fa2200c4dc8593098a28d455b854302461a840bf884f163a25e2122c08d048a09464888522848b14041b483df1b0e35dc6e784c9078e36f412888e5113e23b442e88cf08ce075c0d28115170e2a8c3e687d30faa102c20687a70e061d9c64381cd007208b438e87290e660184122839d186509466de850107be361c6bb85d31b9e02342648251113223241cd8b9f100220844648b0d10121f446fc88031372215c58e88e110161eec680868d13ba056c2a1848513a109465cf88090fa209445c38b3284a3193c400882104a22adc2918221065f02a410342518c9e20243e8832f1206200449588210f161c0442c8d61034a0454586822d03a2015419983a904a20e12199c89b107e27e40068105066604c42e3c7190e9a0672291ccf7093d141e67b861a89670b840154485845a24da197cb871195094630c849e82471eb46a040c98bd22e7a046c3030346023427a84fd18c625ba046c1230346023406486450d7e12cc30d41478056029c1ee40c987c6068c046814704a203241978e351c910cbe1818bc9049e))) (q (q (ReplayFast.packedGroup 6 0x180a43cc1a313a1145e31f887882f3085c044850b02f218fc28b8dc310f335d435b8da11885145e31f8a690a2e098c35345178c7e29a41dc8367009a145a0bcc089099221e41ef8d79111e220c0a9888d02f20c4a43cc0890a16085c43c82631222002c7168a6890f3022410b850b077238b41b38847809a1be65348517965e002a189c8eb1b52145a0e9c3770cc235d41228a9103a6325c4b3413393f61a32044c2170a0a13fc0098313142a04cc43788d511d2239c31183df147623246c2897b0d8e1be40448c11044e06b441e882703ba1d8449746f991d22324363827482670c4c10b8a150a0a004c27f84c90df2228c43c88fd11be117c1ef8a3b11a625ec45a827d071e252c4308e31034e04243608133077a28c40eb898a8267237c08488790426069c13e88471bc200340f187590f7a1c043c587d10a6a04cc1588a851b65252e45a897b011228c40d68115108e1f540ee805b18111be61898217142a141427f83df1476220c7278db109fe141422f894b10ce2194435827d080e18cc37c8b429297393c31980131bce022443e887b04fa089c41881ad03ba252c4404089809e07ac1de80889477190c1d38376931703d43e6473f8f2e1cfa37cca4f19a90dde559838486272214446898b111e132410b850509fe262c1ef8a730c4618cc57e83130df221c445688cb071e101c36383768df3132410b850507be13fc4c58a73145e2bf418986330b26393c51d88271c7e21f2189c633112a1be4363831295fb347c13988870c4614f426287cd137232644404a7391be21b446386c714e52be640c8b0295eb001c0354ab38702317c5354a89916a164c456498b842e13fc28284c90db618fc6ba898b02461adc2bf85b70056036c6b183dd059a221455988b315120aea559cab311192a1e3e78a86956728bc5438a898f9a1c6c443896911052a1e505887a842f0f8c10b41c183822202122c6471522091435d4217842e29de1ef85ec848b09146214a6b99ce0f7210bc21711150b7e16f880e8aeb15d424f4a41864e0baa10bc3e3042d28fe23b861a85c3009c00382e101560f7251ac58116f12426034802a8e87215422f88568b9726e46f8450f804e00942e5421787be085a122c32b19d500fe01f85e51481085e48481a30c620564264824511ea239c4688a3511de119c2c0850f1ba61d0c3e88dbd10120f0c10b450f82b2143a51ac909142f068c13b42458c3a056448481a304ee372c6f9881913a60912506c467168127e670f8da30d5527de17287f093a32f94544490982b214223b7c6470d76064c0e9897519d600aa327c0d501be022a2edc8830d1a151c44444b78cf21a3216fc2df1aa50f9e2e586be87b7191c66641918cf21dba0acc88b07b606440ac4333846a12da0c8c00f03221b641f3419183fe0ccc007847708f21a9c0c84159801e345c007815907b614040d184c9111a308c6e58421085e10cc15185db120e0f542bc849f045611e435345db8c62242430e864f100626e430e8e0682b30f6c0d1800f02b2178430c89d10d7a176c24f49d187b6068c00781590bc218642f3849e8bcb0be41ee415993a20f94680800f07b6068c2bc8a89093e385430c84790d6e05642f240fd8cf203f24e8cd010bce38541ed81a30bce2a242f38d01093e348423c8158932f31a440c482d85ca20b22acc559147d25560d6821318c124a63238af887b70f6c4454811900224ac40487d1100618c40ef8115035a204248dc631035a1e9c1ab835912aa254420487be8a8307943ff41078a82041a41ac6af1c710f6e494856f07b5194601380290b6a08dc35e43db87be2234007892913160f6c70686310992267c6c986511236265c41a499f900626e41bf498b885e191c47d81230bc216dc01581d3885e037c06d81d307b924a61ed800f0db224a44a1c803124726e449149298db23834122c631099236d20e9c64703a60912491c37f1119246e3188ba087b71ccc1ed491784662d74005491590c624367118c2487b70f6c0f88dfd0c6213241f18b9f100626e4486888c87b70f6c680490d9bfa38221edc00f0b52052c296852f05ca257430c83db0bc1241e00c8d0091f710bc548484f80ca002a108c7d1153e163464181770bad0186108870c801f01840078508905b1fc46804659815219623fbc8c9072222aa3f1c54d193100ce01980488f5b17d45db852e801f003c4474795814e082a3c9c1850be91dce0c58206801f003c360856f1892003a3b8c55b0b5a2d9a394c67b15f91c2e0a5820a8df3224420388948627226c2c9831286ef09f4680815b177a209c412882b0f3e1f3c4dc87bb16b20ddc70284450b3e030462546f3947a245419f4659809634da286c86b1426214a242c48105ce1fc2224c35f05be14c21afcccf003d003e007888a868312041738658801f018444183e30de61ccc44286f307be02341a080610a1a0f842e98dcf0992121430f82a70e522e7c481882d10062024400880b0b3a167c4dc870110421eec440884b111a042458e86f9067e112438a8711073e1d44385800f06bd1ca6242861f07861ca43278881073e20c2394c61f100620043e189b9104227f43528221111a341c3818bb90e52218a1a0c8850de60d04399c55d1a010d06242861f1b9e13246da84c91b9e20243e881130c3e200c3e1880b0f7626e404680610a1a) (ReplayFast.packedGroup 6 0x8da039c3df0c7e01cc2b78d1d15c216dc34181870bee13fc4468a49077a286c1f0834d1a5614d44428863110625544254a4987be01cc68e863f15c216dc47d8683030e29242fb4c11910a20c443e8cff10f5292627f8a2f10f621f4442883110c606b467f40738c7e335435b86b911f608cc1f18dcb17f629241de866d1436340c0ea8b3b1096010c4468d2900e5292631f861b07f629241f18cf70aee38546804aa9911230444434a4987c618fc30d8a49132a2aa266ac63f03261aec2178d3707c60ef4681804b0cda01fc334861b18e233dc2bb8cd50a15340e33483e306ce34846814d378c7e186c0c98d4107c618fc35d842f18e2004467b85771a6e0ee41648cd5811a33541614d418c7e186c31f8a49132a0f8c35d842f1a6f0fec5544d218cd2068c1b34aa997f62aa4689c889110e14e4608c8851102304443e4d118866279a4cac503132901ce31280729a0715dc04649c58866271267fc27d0c7204540ee805b191e293a67ac29d17a90256320809499d71b8c33445bd85ce32ba170c5bd0a6502e61ee80b905c103960f580e499d308cc68c4ce7846625ea66ac2ff06a10a5e2e182970979334e19e8132999f0ca419684bc88a7151c441445188a2114c3344ccd90aa331e4548a8d10751cbe4418b5f0e5d32fe0a5855d0a59179605485e495030b942dd89728bcb17945404cbb97aa278c4ba84be923b0a5c48e4bd589862f5425e4cb7864e0c8c25e4c9d897e0cac261497d83d625f264bc3dd0152141a640c31d08b531be19182c098d3035422d4c6588ce147a1f4c3e9112e137446a4c5f88ea052c5f2853094ab2954442415382a61a8a5c0c025004e2e025c1c027129a08d45c1850e90c3215c430885f197e215262aca511685305656588828ee71dcc105428f87020e1460a828f18a912661c0838518be304a17ec57909310b2616482c705fa0d42630c1eb11d122d645a88e309de226262acbcf18a732dc1ee4aa3910a2a8c44341d383a6216a619c885184b1ca44434c1d910a221c08a8aa2982b0e041c2825318272f3c1ee4a5394a61a8a039c0730d2130463f4887a981b00644bb4beb84fa293a1afc56106bd2f8e24f808d09352f0626a8c1c977318fc5dc4bbb922e30a45c1802a977338ec36d8123176f00ac5d9c435175708d435d4ba181d211123f4c581067a2fac26a87e8973f00ac5cbc23517052e364ae8b830056245e48b80a918292e0e0538e27004a10d41998b8185ce051a48bc5c1029e245c24082e70a652d9e265845f0c72282c2548b8504fe097a571c6790cfe23f252acc13110526063e68a4e8e1f31fc33445f78bee2b8c2f846838db616dc35c430186020d422a5c35704fe2b52085c54b021626022cdc59b0e1d07f634181fc88d711ac5b342b78c8e0ada4f9c9f314a9072e26c81ca81ef190407b4b5b8cfa2d6a381c6c30e052a8e33d8aa2822718cc0894a8789ae2a1a539c62114e526ce31889b296ef191c64b4b758b7223ec23d8c3713d2191c35b84390056062c2998daf05f6278c17184c696d716e431f86dd0d6e108423d84290d72038c4f18bab0056062c2998daf05f60b8a167c67d059d1c3e363870e83fb06b40fe428587220a125b3c63d17c526c631b89b0856f0eac15b4a558cf22952408c4db1021072e31e81ca96972d2c6fb40f788fe03da4c9c63513252ce634d8b388577358c15d41b99bfa06e25adc63516e92a3e3188a8e8423132c10847038c3e1c0a291c6310a451c4e3188b9e82fb05f43894aa38c662a8a5a8c11519e90bce26682f2968318c463748158c622052092c4dd0249268e68889a28de719d43794afd8db21942559c63b14ad044e2688112950f18ec6e94a858c62364a53ac61f1aa1282e31c8a0a94e70e846a549b38cfa26ca527c63b19a9290e2178ce89483069c606496d8c6225b2487c631121d1bc631886f0946318c45214a078c622e0237fc6310dfd27ee3188a748ee300643b847298c661ca24e8c679140d24fe071893e939b18646a449af899a35124c5c38f19fd25ee3228cd292cf190c4d7494b8c3e340a238c63708e107960f28bba8edb18c43b6490d89062d4232ac6311399194e31886548aeb18c432942f788f215d2176c3291b7d0556014815485ab0bb416a413f88e604fa127c24f05ed045e37a870d12321bbc2c68117095523de2cb811b1b3d23a632183b30cdd0c4e47b88e302a60c4a46fc953095d234e431890d10321d8431d81ce916b137426b889c90b30f040f586708fb70b241658bd7065617e66d086be847317e42fb855d0ba1085e2688c6a81130f8c04441d390aa14dc42c4179800e29041ee4089910a22340bc82170fb60f7c0448503047222d46e58bfb03a522d610b87db0472172e31f8a0883a7212c0e985ca90f31f3c6f745cb8c4a172c3e68dee8473085c3ed85031476085c3ed850302f2022426483df04711f6e4468883011205e41ef8ddf1112151c70e8bfb1096243440c87c51311074e10b863f03a5180e0eb88168afb0c1c2be41bd8a8e25520bcc60302f2068c10b80891a022e640de86630a2d06f668081790346085c5cc8dcb0a06180c51d863f12b6241c04484c9037a0134005847705c2127c151853504560b3444488871ac6119c50685810fb61f3c54382ba8c07085c0bc83df120e140c04484c9147621e40df81d503d6)) (q (ReplayFast.packedGroup 6 0x24f417680310c7e11942fc8465024600c41dc8b950c7e13f433486d71a3a2b6417686dd0d8200bc039826318a6340433380a5005625ec2bb8e148ccf0ee427e8d810ccd1196091803107722e5431f84fd0cd21b5c68e8ad905da1b74360802f086601cc1318df5077213f40178b950cd21b0456c807306ca0f5c1dc825b172a2b6427e86690d8201045a380e51bbe22344fc88190f8a1cba039c1d507720d9c1f0804306a20b2c628807311190bb631f8123077200c427e86690dba34746c082ed08ca339c41a811f1a0920d62f286678cce098c005466787c2002c1a8828d05811196018863f02460ee427e88350cd1048e0188123085e273c68f829b0532119449e801b94d60bac629801b19551196018842f1a3e0a6414d8d8105da1794005412382460bb649e8030824700c431f8ab9024506f6219843519e9048e09180310c7e255447f4123806218fc09181bd0db613e42d782ed15cd06f6018863f037a0d9c232804b0ccd11960de8367024600c431f84650bf223a40298bbf000e314a474c04d0ccf186c283cd8119f111961f183df07f622245fd89c4837b048c1ef81bd006218fc332866707c62b645fd888905da15fc23242ed9a221adc35c8435046e063c1768cba88cb11944464123806218fc28386db024616bc5d986588a0f0f7c1f188e912fe223444488810a0e220a474c96311d20d9c0de803103da25bc0268bcc91d300c467381bd0c7e1994474496387ae258a3c4c6590b8a250232ccadf005506f6018863f157206f2232c37f10362a7c440888310f6138451c436d8d7e036c62983dd04a62c9a0dec031142e19640de84650c7e28943c4866d07c61b0456c8889110221f443d838f06d91e260de8031142e0e34512865908ca0f8c56c8bfb11120db64e28dcb10c6220443e888d110621ec44388310c7a0dfc0d684610c460cf40068be710320db43c445f98b8617e250bc63f0db61e424e2c88d06fe2074440887d1caa21ea4aac47d0c3524fe3b9802a85db130423e82ec837b19640de80311b020ccc67c8e0091d334445db4333800e02a419988d380da1ab61b18040837b1194018863f14de19bc0df83e30062128c64a8889111a1174440885110f6221c0de884a8cb3119401884a30c7e0ef44bf8a6f0cde0f8c446888911022144283c87b110e212c23081bd8cea2b02092c5c9110502c61b387fd00961204005403180621b5c44680b100621b6c31f81bd085e0e9c68f8b83024a141c14783db05161964335c02b001608cc6534507816206f421780310dae1b6c5c18125074e1b74360863f093225fc32c85071a3e273c3358cfd00f21ab426488e8824b18fc48b8a6902491ab66ef8ad9110a2224440887b110e0cf433a8581026519ae12688fe837b02c401886db0dba1ab40de83b90a0609b44eb866b086633dc05483dd05ea31ba3edcbdd00b62dc44a88c868d5b02c401886db0d8218fc44486ad14d22eec124895c8d5b220c4428887150e18b43e645f78f8a28820dec0b100621b6c36e86c10c7e344c5348bbb0d5e1ab40de895c849310cc2df81bd85ca20b41ee84811bf50496092802b090216fc4164125922e0ccc005802b01522712058c0310db61b5c31f8249011202c41de897f0cde212c44681bd139e28ec03c8cfd04da04920dec0b10c7e00c436e86db0dae25fc425888d0d8204942fb8a091a25049670e8889110a06f444140b18492022401886db0dae1b74360863f01620e9c4e78a3b14d60a3c3b7812511191dbe23a89d6824b0bd431f83a70cde0754442888910c6220c33c845f0a8e132c3e5825b06ce0b2c0218c5100e502c605881248bef0ee4124808900621b6c36e863f04da19ac4eb83e106ce009c6d0847519ee02dc0bc86be81630ee4124808900621b6c36e863f002202c43ed83e106a23684614412580621b6c36e888910c6220443d81ad067a21ec43e8831110a30443088124849300c436d86d70dba1b041fd842f086617dc4bf888d1112218c440887d109609240eb88170ede220a124c86310f60cf41c782488edf140c335473380960d9a2fbc63f00621b0436e86d70db60fec21785f71412221444488631062220443e888d1106151c33c8623072604540ee868d103226e43cf8c9316ad19ae1dc826d13ae0f846388351058117de01886db085e02c22e6c887018f160444240b19ac6221444488631062221c43e81ad00b607745438115191d01ce4318a41109500c631f807300622eec058893f0d6d02c62df895c806318fc01883b708420224334403180e618fc524863f0e6617dc1f1884b111a189459d8bfb00e60f1c110866b077226543368cb5111207540f6888500e2220c2a381911482234c0588031018e1732335c66b077a1dbc334466b83da19ac3b7ca170a151cce3b780730c7e29244aa873318a22dec008476f862210bc3b78a9094931aec35c8c29086a336a4aac0730c7e17dc6d08733077219a404486b507c21ff41a88c710f5e0b0a399c0730c7e28242fb863f0a1628a433445179242145c29745f7977201cc50a84211a3a18fc2d486b9024617dc0c581870e661eb228bc921092a14ca039c63f00e600a421981231aea1adc19383dd1a02145c64b820107c6348a28bc073086618fc091851680e701cc31f802b086a35d406d83dd18a61a0e12b861a8bef18fc4b286b9086a) (ReplayFast.packedGroup 6 0x186411a882d00550a5e43784b711cd0916018815f0b8208dc48b8073052e0f8c6ce81730dda221443d86b70d7a07fc30c8daf0a6a049c12288891692202454f8803137231d4431888110fa29842048718848b36740ff8b491002284440487d1100626e4122888110fa22245ac87bf14c2162c4a7429782be1704018829711f50c6e234854a848b21ac37f8872846f1084018823704890c3e30e888c85b301cc442424582be10cc21082450b5201cc018815907ca34041f083d50ab60d3415fc52f02d617ca122c031111600c421784211b3a0fec03983e310f6179c30e88810dfe222201cc4d91692200450888090fa21e2c13e87bf04ba24c415682d90072017c308830f1711057e1ef803102be08de1f185ec82bf0f7c0af41ff89a6136444e415f82be067e018888a82bf057c0398647033e07fc1bb838d01120afc1f18031046e0dfc44642378dda09120ffc15f057e2a541f0864707c634040cf8073006208dc0ac81ff18c634f45148498857f00c41f18dbd02be191c0cf8073057e0ddc6e5838d111a381c40c89d312990afe01883e31b7a057c32383e11a02067c039823702b2049c48181ff057e2ccc60a881913a634544ac8899073623220ffc1ff12b605e4005847704d2127215fc903133e15d211bc64700621bb45698b830d76310c4ba82bf064e0e2c1d48c1282bf057c039819f046e02240188d9d07c61fa418d837f86fe20644e9861d031d0dfe680852906fd0c6e01880731a020f8c11b819f0112057c3f48dcb1b3a239c45088ef06363644294c6b118190c6e23384d9116609f443b88d10c622d2440188090fa2282c25685951235057e1f1823700e600c46ce8dbd1b962234703881913a62d242ba888509b2057a11bc5f906ca07142fc80311b3a0f8c1f08d01033e01cc6de852902b208dc0ff826912be002c0bcc0a90bca05e41ee831b0be605ac63645f980620f8c039852902b225b46ce8e0d031e28bc401880913721f444bd8c15145e17e24bdc8e711662fac450496d83fe12824a1c9430ae914a61f1852892bf11e424d4959899a136444b452980e61fa20cfc031084214a468b85ed0062222c294807300620564210843307c20d3468083e51a2e10bc6ce89410b6e067c2f9857912863424542494d920615d248ac959129520d6442894b11051a262bc84a08bf323844568beb113514a6018842f0842367403983fb07c614a42fc89630bce17e430e8d9d0d11179e47388b3114209f42f346898d1222d45a447e99a262232344c803101226e43e88ce28bf323b447988f90a7217e20e0c1c1111517e644f88b111da233c47987e911c901ce49e8072837b223448a8e07109619e43448cb30c09048e3228ab880e7191455c8073085e048c0de85af11f61b0468b8645006217e454a847d179a006c1c28911071a24722fcc42f0c8a17e2091c1bd00e616bc47d86c10062345c706842f0c8a339c4a6802b05360e2c1c083a9156a2c4c0358005106a0714264812312ab250c389466791ba28c442f41bd80e610bc32281bd0b8617141f0802b12aa199a052c0a518a5255606d80df02f2314c4d680091a5d199e1f1803100e60f7c21786451a4d06f603983df085e06f2039c93d00e514462dc81bd8c8a1adc018829680e7191455c83df00e5063e0ef857480e700c41f180731b3a06f4322818f0afe170c2e285af0a2200aa32cc9bb13f114460188ce515b219647068dcb0dda1aec06d83dd059a199c47f837f1036221c3ee896911b213ac44b418f8a2206f4039836d0c8a1afc2fc818f08fa32ea48ece0d111608de4918903100615d20c7c6450d7e08dc2fc818f053a13021b6c645004e0db247fc8f509be2372288c64515721442333cce50cce2d2444f88cf11e6334c47c4667900620244dc871b153e17a428e85ff11fd125e24b808c8a2306f401885111a2e19142d786b70dbe132433348ff8d1a23d44688a391141178647a88ef12da23720dec5e111fe13cc0de48ff8bc2345c01884210cce23fc44f84e911b523fe27388828ccf38346ce85ed128628022f0c03108420fec0398667037a0f8c2948dcb144a17820dec64508e6287c13481bc8c07236c47c88750c062172333c031084219141fd807309920f8c2948dcb157217822f3c63111ea234445988a114ce1bfc3db8601157d17866ce8ad91c1a178444f88b1119e23cc4ef88f88bc32a1440189b90d1a23d446886ff114101ce039847b0b72245c4a0882d1b76201a039c645006201cc26486670b5e13cc4b18ce70bc22ab435b82350d821b7c2f3808d11fe325423f800b1222048c6ce8e0d12862d2247fc47d123a00aa474c2331c711e2600580a90ee5199e3228ab900e614460188510852f0f8c37640738c8a01cc67387890b5e1afc11a802b052e00ac41a847f0c35048e706889f11da236c47c866708c22b2c2748123103120d600580a907ba0c8c08f84c0852f191423e82968f130f7c1f1807308c9196656c8ce51c1a227c47688cf11e6236c47c867509c2334a232c0310c8a2b4c2e18ce70dda2eda039c645086610d403985af0cb200ac35784648e5f0d342f9466791da236c29e88f888cb34041eb895e80e700c41f1807285db23cc46c88eb10b6118451841238f8a274c245871302122172039c645086610d421086ed0f1100c6018812300e610bc55840738062))))) (q (q (q (ReplayFast.packedGroup 6 0xe341dd8a850cb2011212cc039011a2ac401883e302be0b62120ce0d15b20964162422b8a1e036c35f41ff806207c20afc03103e202340af8123007209b468081ff06ce090411580a900960f7417a832300220b0a120cd0100b225741028143005507fe0af81231a02090411581fe848300e41d283bb000a0cca115c029007209b467b8e37051107fe01c808d02be09b401883e3024617940ff8619093a016415c895d040e0f64115866a83ff2b4c6218d2682bf023401c82a700620f1c19b88ed11e6233c46d885d0a6e189c1f188f903fe240447285810c5a1fac2ea83350cea118454187cb10361f740af896883ff00c447c88f30c8a339c569857f0b8600ac05383dd059a2a0c3eb896880b308d420c404595b237f431888ef11ea234446e885f108a239c2c081db073e195453a8a8f121e2024400880b02360cd419d87d114221cac306824104be1dec3bf81ff0e320a0c1ac804500b10cde046833706ea00c401c808d07c60d344808ad91bfa0dfc1ed83771ade240c202cd15100626e40a6437f811a25841ee820718a608d425943779bfa2d2440189b917890dd668083538286306a1a6ca2f15b2199a19bc3e308c90236018888b00720234136842f07f600c41f1834d01920f0c4b186b11b96127424f84c909ee14d42918803100226e450883370d1a0c9e19388ee869b258c01883e31b7a10bc1a98987069a063a1a9c96300620f8c6de8039011a09b421783bb06ce012c67b835313ae13243898803137222044fc8e0e86a709b41dd8367009633dc4eb84c91b120d3640189b913f2223219bc6010c3a22cc5928844864f22cc473887708ce2042176c53914810b5631081ba833f36dc40c87c50b9102360cf843508660234015415f84861e3c16a408d806202341f18e0d0d6a10bc2e28901066e0bb412d8e391b96057c4018d15150a0754485898685db0cdc018808d0b8a24040b9803907c6383456c86b50afe18c421783fb01920f0c5a488031012202c4dc8a9f0fa21eec71c8dcb052e1a340af82ed11ea234445988dd108a2d9c222828116a506360c686b50409023621a843300560d3401883e31c1a0f5c217803911d2372c046804d00822d1c1e1890b04b607540af8803038715d468a8d35072221f20afcad906a502361f188e91b960d340188e0d15b215dc01c815f04b6098c1b2808d00160c9c0e1890103aa345440183538f8626e43468a2c82bf0f8c4748dcb069a00c47068ad90c6210bc064815f12022d24401880913722a7c3e8868d052e23bc2f088f50b02296c3cc434d886a10cc015833787c610bc01888e905b10c9e3228bcd144d0b666e58e0d05b2096612c8d6e85db200c40489b90fa21a34306425995b2240c17689fb04b10b666e58ad9058b240c2ba880313721a3412cc66711de118446e407380e6239a11bc28d04b107fe2f088dd1a62217a0c8c50900220b120afcbcd192900e60188039111502e62a38190807300c401c83e314ed00e61ef803880e7238c42b886f091a235201cc15f00e600c401c85a902b20b6405c802707ca34041f0855b087a0d342f9816b12661a9a05cc2d9007207fc0af85a9046e0f94680855b06a610f417280b90d4d0b6601c81ff00e600c40ac815f0b5208dc16c89291b4a0cdc14f832701be266a19bc5a905ca0f946808a430ab60c7415f432782be16a4494833700550b660af803900e600c40ac830d05b200c46ce815f007215646de81ff064e25645a48803137238221a9c03900e600c40ac815f07ca34042ad802b02be16a411b83370d7e18642c14337830e0f941f0855b0e5d0c9e16c80311b3a057c01c85591b7a07fc039889910ae21bc46a84e50a762d2216cc15f05b200e2186c47517b50b662ac888c83ff057c11b81c98b5234041248cbf0c32257435f4039846e057c039803905b20724323837707c634041b08b991b21072603982370072187416c80890c0217fc0af80311b3a0f8c6c884751922228447a88d1067a239c459827d03fe18c46ff83750f0a1e2c4c18809095a072432b42d982be0a8648b824584922e7a01cc23702be01cc0188327011200e43238377071a0f8c16c812706c208542bf838b048a227443288970cf21bc2122c1ff1692202454f83530cf222243788882842b1bb4548403980e622d4018815f046e0c9c0398089048a0a841bf802b017e1a6c16c803910f50786318805b03c21fe438c828116e100e66ce8513078e101423a8c91090e2d24404878b100626e401c88af119a21cc6be856b0cf20ab419b86910d1a08542aa4039969220243c5842100720cf4156827d10f900e65a48803137220243c58631114e1fec01c830d083a1c8c4f9442190d62a6c43344059b3a2d2440487d10c6210144578d7d08422362202cd9d1692202c3dd88090fa22a7c40189b90c62126425b833d14c2101445485470baa08442c58718880b18c413e8aa5080a1c642c6811b095d12de33c86f1118d12666ce8b4910121f44318886710da09f4210c11509210e2e23a849c86ff00c40af807307c6367447388a1116623d40ff827d124a20243c587d11bfe096c13b88dd08be293a124c5bf05ca25cc124435390d621cc19e85d50a6a2e9c65642a1846e057c03982e501720f841508353163d0c9e1f1824500621bb40af83270b7e2e7a193c15f046e0f8c0188ad30d7a) (q (ReplayFast.packedGroup 6 0x18c6514041806200b412d803904da0f8c0ad80b9008a0a840368e0d120217045698619167601044c38b49100620044dc892b142201cc058819f0a6a018409c419f8b063402020c039005a09b402285c104d60f8c018815b15a6186440780b900ee0a84706804b07b2010402a888304b601b4480819f0fee070c3898cf310060e443e188af1166151c4a5419f84b62d2440189b900e6117c0cf41c39ab60a0c48181c31676300a108c9e319762f24263419f80c22d0435981090a8e216a0adc02d04b600e41368045086610d4015891707c600c4217819f130e24f4480815b00d904e646c88c710aa20ec46e88a9198e04e453040b190e621dc058886c82b722240ad81e7910607862a3888c833f00c401c802d04da0f8c022843300ee10d401585c1122e10bc12d83d70ffa186423d8ca31202366c03680551676383437689050d723454110815f900224ac0e74077808a01dc0af82490511057e0228039005a098c0af800b07c62e5c03b80b90062067a036c8f311b623e42a3806c833f0ad41368e0d120209ac12d83e5003e0a0c389880310121f0c4dc87d100e6067c2bf81d985b2117c52b419f887a14d44a5885510da284c46e415f87c601dc022803102be191c0c8c02b0b822b4a0afc039005a09ac1f2801f006209b41f18e0d00ee02e4480826304b601145c6800b090600ac14185830e26240c29a88030f8626e4039894b10aa21b446e8d6f1029056e6fe8b4910061f0c41a40b98a22011203bc039005a01141318077001502c62a3806080ef10d42198483005617043fe406d9c1a23cc42e887511b623e44728cb9158901866fe8915169100b60168911008a00e403086470682382a030c039005a0f0c02280b10a220f8c1f0803101920184044828907160d44036802b017e01dc2bf815b1c1a24046cd8273017223cc43a88db11f2239433c854708be265c34640b99692200c404880113721f444958a110171056e1c58190817302e40ad84a90c161a34309845f195a23640cf88c682b723544718547052d02e646e89ed11cd01de6808485054a28a4160406d804a16f410a4061808a245c12f402d816209640228511007201dc1228089071600b432383db074a24241c2402d80720114058851100ee001c0dc8259048a0224030802d00d901861b18bbf07ba0b9417a815e805b00c402280b10a2224046cd803900ee06e44c383e304b209140168dbd1a02056c2bf85bf064600ac05f806110ba23e447288b11086357413f82811032076402d8951057101b60188045016214444808d9b007201dc0dc898707c60964122802d1b7a340459d806d017e023447988cf10ba21d446d88f911ca22c44218d5d0cf2084c22f85471032206c40981d90e7608443b0879f0f060d5c08187da811b24044c38dbd03c20884046406d808a09140188dbd005601b44fb80410c32023c35f822103c223cc42e887511b602e447c41e196762d244018801137224ac0f086ab134621244338a8d105d0786459884510be079c5f441b987761cca03bc045016214440dc808907160f8402280b100ee014c1c68039074a06e41448351006214446cd83e3058a15fc1918273032101865a48803101220044dc8755153e24ac50880731676018428686ab0d2a268c4248867105e21b40f0821b1889018659d88f511a2237443b88b3108a217c0f08b8503ce0182191c90106462a1446d88f911ca357422f89968647200c40489b90fa201cc254845f05b3236443689a311b90b1601880b103720114144851107c20d446808039090a085215cc761190d06e602280b104b2091203bc0b104b2011428883e307c2340401c803107760d9c12f80890ede0a241a881b900ee191c6524289804e0b9465741b99b36240404480431b7a0d441608273054a31c417387f10afe0a0c38981b910121fdc6b787d119510a0e30188f283732cec5a48803101226e43aa87d100e612a4654874310da237410981b884bf09140224259808a14441f183e11a0200e40188029004a245c2e08351011209dc03b8259000e2b4c30c86470fe201b415283d90d5a0b0212cc0450052009448b8077007200c42de8053074a085203bc08900720eec1b382c10596012c03b85bd14fa0a9210ac2a50321067e41d88a903c229820afc2a5058102c60228277016200c421983e106a210bc0228039128217043fe847b18e20642058c04500720eec4a085c10ffa120c0584139844a0782022c031008a0f8c52f404587be0112046c6ed0d7901160ff8031111600e4022826d04b600c46d388831112243c443404582be023401c8031008a0f8c6de8dcb1726022424e845d08f211dc005802d033e239447688f3119e217447c88751b6e160429c82131032206c40e87ef0f9e1f743dd81390276147416683dd011e00f45a58367071a0e944588baf17ba135c48f419f811a00e4022815f1726022424e847908ee002c1f18031033e0f741208c5305ea0b0401383db0776234a0cfcb931b7a00f41b3838d074a372c4818575100626e44fc8326808b00c402288db10ba23b447983e302be067a022c03107c638340af808d007209644808089042a0bd41ec8241008a0b02120c32304a6314a10ac25907c6057c046803900620f7410a803d120238340228366842b057c046803104b20f8c6e58caf0a1e08541204045854e) (ReplayFast.packedGroup 6 0x190c30d801100620cbc413882b0f9e1eec199873510f50cce43e82c9110a2a9c55942c9874e0a4c27e8ab116c20b22197c889148a1a84443847b154d0c9e36986230a8e2c02191c8970a6e226a18ac4e70c5d0b562a282191605087e305860f0c0a122c5a082d5016a05a410f41cb93fa167418a84ae81f71a045da40cb900224ac318811503be20243e884db0956184c0e881cd019611a4257877514221c040e5805b00ba2f74377870901f506460c8869881d72774075844485eb1b5450242eb821203d2172c6e10add0b660d2873e857f0efc15f42d186aa1ce2162c14d0fe90afe2828bd885730e041c38431085a2f3c49f42b586060d9a152c64906fa03845ea42a18c86297214ecc5b004e2d8414bc45b051f02ec077428985a2165428e4283937a3452140c6730b121b4c26a838f0502101c30889928503319c505425f8c4a1e0c57c401980320fe2026c04d1be90966488850712dd09262308886848b11ec4b7424189f2190437283b70cd102a60548886846f082c10280db182d08561e98862827f11cc27c8c0d027e031400f420f87a62da20ffc6e5075a19a20ecc427075a0e120e7c7ab0ce60d541e7808f0c6e2d0c1ff86a4839318dc723406b870e0e04070806a83871dcc6aa41bd874e190c10789ce8373009c07089ff1a3d01ae035800707ea09c201dc64306ce014c01d8007033f273c6f283868333016c31e8393185906462b383f082f30edc6754171884634920afc46f0f4d056e21d801b087d003e00d800e82b30c84196845a829b140c678414788e61f620a2c01b111d030e06180c1039d04e65b9888e81b315744ea85f081af191456140c98a86151438840b983321c6205bcc7506161752058c6450b8a1ada055c61917c502a62308882813b18f4457408d84a60a7203bc87d110e18f45f484610c2d01ce0538c5280df11cc27984bc80db163408d8c8280d31e9c4018b4880c711cc66840619942221a025c4091809011644c803989ca2352018cb5f110500b646588c70b92214a00dc3df005a006c68b80310bd9006e680802d003616a41f2855b087a12143538d01005a006c2d483e50ab610f4242807300c600c401c808d07c2345c03b80a900160274055888b008a191c1d28069070901166de863100c21afc11080d51962240c0228987031e01b4418805b10f901161dd804b008901866de86190ae2240c0378803137201844c381bc815711ec08f875a8153006c0188039005a023403985a91a020f942ad802b068a0b9415f4077839200b2039c02d00360f94680855b028a05c2037c57501723452036cb3b02bd018e4a0801b005a34041ea877080b32904431401b805a345c01885ed003501066848d14807f0044165401b806207c401c803f04da00b468b803100da00e401f826d00e600fc1f2805906ca00e413180410062018c35f8bf71b42006c0554063807e00e41368031005a345c322806280b300fc020802d00b22b5c2db85b5028d016601c803f04d600c40168041011a0f94680836500b201bc05580b1130e00c401c826d005a345c48e406f805a00e403b823300560f6c06c806f17a205e203bc32f125201ba01fc031007200b404683e50d1200fc039c02d1a2e00c46de8041016201da01fc3e5006200e4016808d007e15e44af849d0372107a01fc031005a345c01f806d8b5e018a01fc03900e600fc0208031005a023468b806d06da018a043c24107b901b601c83bb005a00ac03681b9195d01ce0398031005a00e4046896c80e700c4016804100e602c468b8987123901ce0208031007200b404683bb010e016403940878bca02a403683dc80e7010401680390062023401f83bb07ca345c6de807300560d141ed82c1104635bc1488add11163844684840480e70eec078802b068a0b04139829100e60f6c0f7804300de021a039ca2f1b7a222c4818575100626e44418d09029a217c47386b3130901b61a28c6e807f00c40168d171b7a010401c808d005200941f2837500da001c01f8c53016e02ac05889870d1201ca058c0390c8e0e9414740ab81e20eec022406d86ea0f840128029008200c401c802d011a32bc1758257093a00c401c802d011a16dc01483e1004a01041ba8caf05d60f94055824100da345c031406d8c8a2c9a020c041122200b468b806d007209b42178031016102e66b784cd0fed02c64458e0d1206250c6b7892310061db2046c4fb02b101b601c806d005a14044b640639c1a018c445406d805a01042178d17007200c40dc806c808302343d7804080db261c036408d920e00b401c808d19ee15e46a7408d808210bc01880c9005a345c036ce0d00e5010601c804104da00c40168d17085e0f941b28dbd01ae01b403bc98700e7248c401818f111501b61dd8b29008901064a0802d007201042808cf713ad010601c802d07aa00c468b888b008236f4031cd0912a901160f7808680832f3411b875b023a002a016c3df006207040ff815b00ee011401c803107c600b432383db074a0e140348190805b00c4016815b0172366c12d803904da0f8c02282a100da383448080410afe1c4c401880913721f440ec8072808301041f1802d02b601dc0318031005a096c01c826d02b602e402282a1011a01b2031c03904d600c41f2801f00c618645694063807209ac136804513ee203c01583d900c3))) (q (q (ReplayFast.packedGroup 6 0x2bc459b437386aa107c28d8be686831d243a741f99b7635d20b4c62317a503061818c62816718cc0d281090396044a01bc3fd0c3a200c400880b137228443dd869102d21e8c318839106aa0dcc05983410f4e0f3c06080370e1a07e469946f98c620d541ca8c408de3271c3b144f189a2069408481b70eb21d4c3e8892b15661a7432b443b877a278218fc1ed0875094636d864101620c7c12843a18dbe2b8421586b6856318d458440ed89e20e840068131186a0ac2045c0ed011516ce2d986e193c6130201cc9590071192e218864a82bf06bc0af441b883631ea35dc42b0d791ad64fe859d18311ace0ed81a501991ab63188bf8836b117c3e189b90f4e28840da868e87830f0450d46ab84e612ba34ac4ff13190c06136830109411a260a689948cf70e9c57d467588ee3772335cbff1a3d199e0de83668cb30ff453d898a865b196419642f38e060bcc49b4665881a309c222465d881a31ca32cc01b1ba1095625a82548c731b5c603421f8c4e087a0e7c407039d166e312859a8763189c1d8437f8cf60dfa247c623091d11ae309846a8b830da42e045e58c4a1792237c2e508dd0a0e31b8a528457187414140dd81ba08aa18dc6390635131e0d684c6886b18ec21a428988ce0a2232bc63b12910b5631282d485eb0e6c17a404b8c7a012a265c0a3040d042e265810a86af187c1ab46558c6a311a036c4cb00d902b631d88f6813f16e4526400b813e002a051c0a3001500f601e800a800f001c05645cb834a045460044498b96223c2af85350aae173c224888d10961894444888510fe1624210888107de2f9224ccdc71b8a23144478aa7110a212c0d281d70931185e446887d0cee0ff420f4611947221ea2e0cd631a5a0dcc498805b1065158e0ee8830867718fc36e8561046a08cc19d45618dba18fc6ba86b90b8210aa290c41110f911260628be487572b8c598887686bf2f94050856306be14841ee8be501421dcc3f983ab00550d7e23a835f08910eae23a801b185615846658d0682e30eac0b8460d948e194a304c1df0c62202440080cb0fa224ac5088b51149e017c308861308d60c64302cb0f0e3902ce05983408c07015464345f984fa0d54182c63b08ce03ec4c0426592420994182852a8397069422f81d709a20baa089c4d1022a1d043af87cd104a04b406681130396171a286c9d7087d0ec60d2810907610ffe320847b0b7230dc5b580d70a1a12dc11983ff02b60c944b945e7877a1e320c0c6411759019627e8181012a01945e645e593ea06da2f0cbcd096a01946ab45bd81c6081a048c77b0efa1d1c38c86ef002e0574201835d0121110e1dc84428b1b1ca426283fb014b09cc68f4053814a0f746f48052812b02544f240a5800e009c052458385322c9a2b8c5710036221c33d888e8aef0ee45be40b19aea279c0588dba8a3b2d1428e88ee8ae3221c340887e866f1b8c19b456b89fe2b9a2a5c42515210a3e52a888c817702ec14781588a7702ec0f1c0d5069d03be41881e3109502ee1a780bb01dd14a621b85b51521147634088c2826719dc0994519918e232c29b88cc8a2b100439445118dae10ba286cc3701ae038c197815a80d70e9c1c0838700d6038458983668a1318543088355112620dc67f88ba8a0f0d5443f44c7844e2fa225cc027004a174225bc6b901c61ada259c02b02b616dc4b2440581c61ae2196c86910e21a1445e4095875e13f41498095065a101205dc0bb069d126608a8a5288e3016c0ee879b149611c2246c3ad08d104ae0958880890b12ac442442b885210aa237c6d71aea1ae4287832d02b511a631f86dd0cd111965258198885710ac01544578d0e1ba2221c66f0cda1414374443f993a130c6ec849c887b12e424d443b8c821e4221ac1d7034a26243ae894887af06b430b8b6885af20644e98d14848b16ec591423d85ae091411e42d785ae071217dc52d0a660bec17442d78ee6190c01e86f8847b06fc321843b02a2071430d848100162cfc01e8207047a00ac07182d707ad08f63218027086a08f221dc643040a082c21980db179e00ac21ac43716ee19941c242518d6e1ae45708250806b00d44c5406d8c7601b2219c20b040a036c11e442f93d225744f48d751a322d8a216c7b9088510863638401198101a63188068883f207c580419b88d2066a08ec47f023a2d5425f441d88fa0a64204cd95084610166ab82a51b290ffe015811f1c550fce6678bd487e3225420088a287af038c56d43d585222d321bfc8011042200c3d1851486fb10045868345189502d616983cc80ef21f41aa80768003040c3138001186206dc05a8b7e86ef19fc3428375911e0db600d887e86af13941a8c39b16910d3628c83cc868b1a840c186a486830e442224133867a1b4c099433b805610a462c43378d320fcc2b9433590b2013c32e42c58a060b14136814d132a314422b82ca86670eb4675432f9b421ae419686ba85af0e141d78254800b001434b81bf0f5e198c250832e800b00141f18332800b1a6400280c505ae27c401e81c486671a6461f816d12890cbe4bf83e310fe1b8c44086d7111e20c4200867d06660cbc41287a3079e0cd4047887d0ee6081c11d823c865f1b5c44786370dc21b04350832f12de2a9a19ac8270f3e0662199c6d7111e19f4371888108021b8444488310d821844304835510fa) (ReplayFast.packedGroup 6 0x20643e2867709fa1904311806510fa0d541fe8617079e0b3404781e7097e12f414880e511062d7c446884b0c5e221c3f88533174a257410341e788ba122c0728109109503b63608881073a01c444681e711161bb4373861d03d2148c279801b0c8a16bc401880910fe018c03789b90e021e2c33b810d04e61a3429a80ec83cf11cc446888109ea080c64881e68407048c37441e789ea11cc1ce800d027e1b6c425888f0c4a079c13982af0f0e26e424d85351931079e32084f508e601bc26185dd0879078e30e8e25137a2d220f0c1ad022a0a0a0ecc4790ce905f60be81c4831b09a424f417d928a0fdc2b98365093e0bdc33a41438c8e2a4435c823316c904762158bab005502ee4a98656809b013c1d6804d0176113c1f583ef139e347c07f8bc706cd034e6428c5717dd02ee32183ad0cda013402781ec809b013c321804d06220fac2858085096a186a042c3ad0c8608c41c3842700fb2c4c57a827106cd0136026844f046101363718075009a01e6147888e809b01e41d6841d07d609c4026836680f30eb4027807d089e0d9c1d686431636009c03c407d87d62f2203cc2550cb5013e1d6864300f2286c0f58c611a7a013c22c844f07d605f45e48d1e80f301e4003850b075a17843ec407b80ea223a03cc6430666223403a83ad000e190c199866f1112220c0ea888f144a21ec42586370ce6079c6e381a5051e24ec0848b73110e097c63586f304361f043e188210fd626c472385d5067208b449a400791120eb432180070cd201e42398409083a0a6c227838500ce213c08e802a80f3190c1998075111a371c4258625141222144438389150d001e32183ad0026001c371866300f2015403a888f00ea132427a884b1b8a121c5538851022a075c0d281d101761d8c1fd87d10d5608c203cc4550709001e27a8643075a004c336807b13b60e140ec8387084627fc14f802b000e01f467e400789ea01d404280bd000e0fb4670807902861264110820280f301e4431407b8c860eb4336807b01a60fec1a7845b063a08c2069c84b00ea190c1d684f500aa19b419b81d5034a223c05dcdc71b8a15ec41387610f42074203ccdc51b8e223c717888c80eb18fc36e83b700ea1a54234866d0a0601e4069896700f602ea069c0d310fa01d436e80790c7e0f041db84690a06121c00d833710a221ec43f888d109618940d285f881a7221c03a86dd0c7e0edc23485030f1a1a5419d8561089211d41978daf031902ee2128a9719020d3a03cc075076e11a428186dd0f1a18fc34a80790676158422484751b4236bc215853a80f301d41db84690a061b743c6863f0d2a01e421280d303c2143c05d40d3876e1b7467740798dba0edc03a878d110a01d41db84690a061b743c6863f0d2a006c43d887f10fa37bc418827d06aa2fb43e9407580ea01e41db86dd01a616bc2e285c30e460636215802b004e078a069c079076e1b7423480d31aea064c0c685b50bc631a4015418d876e11a403a850a81a70edc234807500f210ac2db850a80eb063436e863f076e19b40ea807900ea10ac2e285b701a6220c11f8bca831b01e403a818d085501d61f683b708d2132436e8b7d0c7e19b415b80790afe220c12481f30676257411a8a2f06860564195829701020f04161825b00ea123c3e0898315662212124c6dd0c7e0edc33681d516fa30ec069824911050ade36e8d74849308fc446417183263702069c079076e1b7431f84250cda034c15b8027068605c41248158856f034c212848d0dba35d44ae82b6849301ec14b40d38dba0edc03c848d0492109418285c50b86259c069802a860b1b741db8079091a142c124c4250b6e16d42f1802b08b6035458a40798dba18fc03c84250d6d01e612480790dba18fc1db897d0e52218c441801b060a22145b5824103c20fec43d887f106221f4443839706aa1184402862317950c1643181ad0946117c60842498dba18fc1db866d03aa11a43948883187613f4124823f060a18e444643058dba18fc39483b700f211a43368c3b09fa092444181d5047e0c141f688e6860b18fc36e8729076e11a433681d5187613f4124823f060a0fb447a43058c7e1b743948863035a0edc23484c90cda30ec27e897d0492358c0ea823f060a10ac0c58da10442314400d83d7022a24bc3b187d1092209cc22682c31656093c29981c5090637721ebc863035a24bc3b187d1150e0fb44774305959e2232124c63f0dba1ca415b423f803627bc31188630492088444288890ac221fc43e888706aa08fa124cd6313de188c43f888510fa04541aa845f07ad01e6124888500f2212a0f0c6bd1b4214ea03cc8830c4e078436e863f076e19b40ea84690e560924394801b0a1607b443f80790e5e109454b8a1504e621ec182888680f3006c31f86dd0e5221fc1db866d06aa21f42128967152e194403c89ff06cd1cbe22f850b05ca22344f78d630c4e218c39d87530ffd07861f683b708d2141436e863f0cda0754395824911062224425863f0dba1ca443181e1111a084c3de88848e5718fc36e8b3b0e531ae435b823308550926124887d0dba152a124c2490e13075c425424990960fb431e870910c62dac2b88883076e006c2348c1f09922b64394835504920ec2394c8c3117e346c45e47238dba34642158d748e131b740588ce908551c0e34d884b0a37)) (q (ReplayFast.packedGroup 6 0xe9c5ba81cb110903f607e86b686030adc44740fd8d72088407180fd02b604d4192852e85af26e450982b705ae223c31f81b3077a1b0411982ff83da1c1216bc2b7137219e4109862505ae1c3c360869085af26e433c82130c4a13fc16b42ed8c76195c08a88de856f0adc4dc86790426189416bc2330d210ade15b82d70586220a16bc75503ae1ffa161c3b709fe1a5430c82bf87de25da15cc1b301dd0ade44086250d8e18dc001428b85ae1a32131c3a51a7a0d9c56480111bba007c1458262855f13ac1a8425588ea0952156c73106cd0a76350826b8a4221fa0f0c885154e07820d8c5030dc606c212fc25f064d025627e809484c70bfc161425f8bee206212ac5cf17c5092672782e50d99091e08a81d70212072c5d1407d874e190c68f838701c201f211cc1cb0f9906c604083bf187219a463f868902b30fb4147408183620efc28286e50ce20d2c040836700fe2f7a040c6e5187618642828311048206c41df8671069601d4131826b048e0afc04083df19c2116c0ac8029004a11020acc16f02b20ba411c85d10bbe05ac298424797ae00a4195816e83630d2c3728505077e00441208311053906be528865682db09b416281458a06047e02c89d681a71ba4344408f8a0609b433d807f19f901ee5b9807b011d01ae5b9808f00ea0924320806b02f223f2047c01510fa047c6f5888116e60514444811f01a609242b8887f110e1b4c34382a7094615fc1aa8577172a115c04788831062188c1c981ae827300a4012815b19cd047e035824901a61904446813907720842069c01510fa047c2bf806b1112092400a813901a62fec00d816c835f0ff431e8b0106e6107c40c81b1035e1e7c123837082db221c43f888110f6223411a838f17fa18f43db87b50f3e26e41b88acb04e61ecc441411f802a04e4088c01b01db141c43e40d38c822b3c31c80e302b600a41948ccf098211fc08f40158492190403589b704be034c03a8bfb04aa0754124864100d615fc2c18311002a11cc23f80ed09820a4c0608043007a2cfc6ee89cf0d5e081c431816d111903061d380c106cd03b623f8473074e01d432084bb17de0d9c1818011059209c200ac0d3049201ac2bf81110622097c03a8bfb0036095444488870b0a161c0f68831111a220443d80ed09de0052076c87b09de03b2069c25f04aa09240358b7311fa371c1568311055e013415b81c501a50ade1b28a1e855f113c55842ad8dd20c4212fc24916e601ac2bf888f0c82084436b8acf0c7212dc4f4837b0dc10956124864100d62dcc1d982550422223a12acb73111e092403281eb110e22242b880751102051c12f42118dae19a20a1c1ed136d031e00882c880d72dcc0354077872e11c2035c249018e223c03b86d709fa13d431f8143054201ac25a896e8287031c2bf888f0c722b3c03b86d7028610dc27a863f096e2cec44483a707ea19b40ea81ed0bc208441b380431096220c12a87590f8e0a5e2e4888684ab189c557407789fa13d4063857f111e18fc36b84b7159e01d41f184c90ae2056c12a829100ee2222148c89d1126226c44b8891064621341aa829080ef01dc4bf888f06da13d444184c910fa15c444384610a6e18f41aa83b110950a46230863d076101de063888f0afe18fc36b84b7159e0fec27a807502b621f41f1825500ee00b445b88390f820d541cb870680ef15fc31c822107c601dc45c883b08ca333203bc57f0c7208842b880ef06da212c3138831034a01da12ac63f0dae001419740c7818e051456880c700362dcc47840c7818e01d409c40c7910e092427a80c70ae2222412a888104bf220c446887b109611845604255849213d406384c90b0a161c4408bfb111a0056251888310fe21ec193833d103220744bf8abb0f7620c45fe8735002a100c4c842498b9a2222063c889110e13f4063423f8466297a0b6c88711120bb442540d3874e034c4258625110e22241c48487150e2142069c6431579016642581a501a6222c23c847708e6186422e83671592010c3988b3f007a03bc60786c100b2128428189cd1821016629a83070ae6007c446816d04160162069c473110a136c3588473110a11e423b861908ba08fc06986b11206212c23988850c7611e423b826d10f6273402a884f106229cc2e58800847f21f411e8475110e11cc442845d1096240c0d2823f04b609b424a849310f60e5413e865310121e2c3e882ad1bde282c26283310afe223c2f7801b0db221fc28e86f8847f11cc442847908ee186422e80d386ce2b243988b3f007a045411e884b034a20c4077863b01a621f41cc805b1806194a069c23d1096069441880ef0c76034c13984ad0faa1f443b38809039a194c110839f040e22044d58214847b187430f8621111a220c0be884a846b0ff4203837484671a1c6e380751ac901a61aa8068846309b428183b905960b1c18e8300841f19f42c78415134103961dc88850036223c31980e5104e1d843e7823110fa190c4bf8563022a083c43182b904e61ea411e888681cb0f8c442801b111e18cc446867301ca0f7c70d42318036223c44287610f3e1ebc1ef8881080e08c41e1883107262d5c3cd8563022a0dba118c88510f607a4101c97f106107a613e839716ad079e13e887a81cb30cc5a186a504420f84683408f91062d7c4468889003621fc19388130ef2) (ReplayFast.packedGroup 6 0x49e277887a818b2234312884b0d62031419841058c4a1324425826d06ce07644eb40f38a022ec206fc26d145503562418530810f04a42eb4079820a08644ab4073907a0e6445540538036029c1ef805300e6053403c820701c6037c1ee808707c6095c7278d77038a186c1b18049037e0e0c70681d501e501e61f180a70b7a029c06a807900e61a0c1ee40d5803605346bb83df1c9e014c6ef80730012029c01286e7024e192c68080871b4e03541038649044212e400780df04160e0c58b816b0be20e341d4890115b2372414587b081ab0094325801b1aee377c1c0838d1116063c40189b901a905360398b811a02052c5f84127803635dc1ef8e4f00a6377c6d380f391162234041881913a60c0206ac88d0107335c3464073803601cc680814b034101ce01387f300e5014e04180530831020e03c80a7010628245fb82068107029c103801b111e0f7c11080e3047603cc1248af109ea140c27f82770ae2054c43c882680a7038c029814d01e6003c029814d06ce07c406f80d507be051c5c98083024d053605380df092e2fdc134835f12be3862093c36117260f12029c0e303e20d8c1b280f3001e13dc029801303de193a029c0a706ca0d8c1f28c5704ee014a079c027093a0e2c23b807281db15142a1870c81d7233c4588d7307fa006c460405b8c26200449581df019611ac302404984062234093888100f2080c320888510fe016c0388255024e18fc72788c50c8622944478629077a03ac42581a50c4a0124076887b0ba60534441810903ae134412381cb0226058c2f240eb92fe016e101888d10620954093863f0406393c03c888f0c52016c43f8881072630b43cf8827039d012e0e5875e80931b1c312838f00921e743cf89b90f6e209c348827b06f901260d28625071e0aec363835504ba09e4616804b0092209441589b90f762c7413d8b9d0e49012602e86c70c4a06944f5834501d6071c38e87570e4e1bdc07986fb0376086c02440eb8d8e1edc07542bb8d8e0d545ad87a70e7a08bc3ce87b5104a06640754203840606b443180050547069442542038c7e01e444782030cfa21fa101c2e50c5218fc3218079024e229444786410492118c1518881104e1e7c03c864310fa21fc0cc82028547049c44082bb04aa0b94314863f0c8601e409388a5111e19041248463104e1e7c43f88851096262c31382a285770b94321887d01db18a431f864300f2049c452888f0c820924231882701da1cf43cf88851102117c66f82a39106053443d416182c2171a11bc4dd046d079e46c82e511b9049e0f381270c320fbc19841e78c82079c442423784fa045402d839703ba2ba45f087a50c2630220f3c8830c82049c04086e503ce0cd403c8255046e21ea12ac64310f908de22f850904fa293c3e9879715d220c20f3c127076e190c3208081110621f443d8885109609f422f81cb130105665328206824f18fc447864102b20cdc321887d029a190445a863f1b8e01e4462888f0c8618a444288890b120a7441387cf022a079c257407980f218fc1ef824880f30f7c320864300f2049c072c0ab01c9049e3208079029a18fc44783e3051e3404093862900f2053431f83e31bce218c0a58619046e32fa093c0790c82190c0a681270ae218fc4478cd7029220944dc8b3d0d19052661980ab910208d443e40798c86190431f807902920f8c68080ab0ada35b432186411a2502ae05580788293095403cc6430c8218fc314861907c601e415d833b0b560a8c680855d066633240a488631bce07141b287171bb90cce03c82bb0676342c293879505760cec293892105ce01e42d683e30c7e18a4431834306ce379c320861906650d0e31f86290cbe06fc6f3433b857601e468086190aba1fc42968cc302d617d432d85f285770aec19d888085770f8c32186410c7e22ac45688a91166224454484cf0c5a1f3415d433b8c820fa431f8641111e101c60e407987c6190431f8078866735ec6ee433189fe25da193c39504fa077c3048652842f22144418217110d0c0632685750eda35ba075c34515da03aa16ec4eb14710b5e03281ec855f1b541574213991e12b20fdca690c36120435340a388f211dc156409b82a2052c051809b05ba007a0d0c025086506162298ac6823b191408e417189a61604547411d8dbe0e8457085b5023904d6005801e81b311cc54c40b98a5a17c406c8185034102de2eb80b7017104462b68ce081fb044407e87df0e6d044631289b90cf2084c088868701fa297c3484111937219e41098625022214d434941118602006c07e8625034e04d40fd85af02220b5c2da89ab02e233ea088c1fb0b6a16bc09a8301003618940d38631022205c44428c21135603b2088c301064e33ec08843278c6207ec2d781350c4a069c6108884860b0d5443e42d79b36230418288b083f704d418086df01fa19e431281a703e6152c6ad801b10fe21f41aa8c210f4e22142308645137e220c35b832f01c6278c0314135860203f41098625034e221c44586df0b52152c33c876b05ae0b3400d87a30c6221fc43e83550f4e1174296813503f6088435e83fb07990c8e23a8e28860b23941aa8c20860303f434385ed0e6d0b5e297852b026a186453181fa81fb0b5c4418737046619e44dc830105ae084c312869319ae14d439b86c10c7e01d43b585a901fa)))) (q (q (ReplayFast.packedGroup 6 0x2a3a0d9c3190b0e246201bc8030f4626e43408b01069a00da031c64500c5068e02487f5077207b430d81d9088d0246506828905a602420a2c3bb04f1047e12e81c08227191c2948ae100562d945d540ef849e127a01fc50104da0ed41a5803e819b202c3dd88011042199202cc1b3019a0ee400a8505110a03bc4418d1d09a20162077c26d023d034e2a18c98819b044c197888f0ce61a1c727887b110a034c1d3887d04fa358c05583bd10620e3431281e9106222140d987a50f3e1d9c41389fd0d4203bc0d280cd160a0c6c253895106b22b52089c0d3074e0cbc05583bd10f6005444081b30092006c36d887f0cee044c17f888281a721ec00a8885065e220402480d300361b6c2b5887f0cda220c0ea8109028a085c3e087c91422269c4c587ff10fa07e4431414580921b6c33681d50ad6220c44285a90d7208840254113910a006c43f887d06aa09f41c78c0a81a7221443d84dd00b102ce3e688250b19016619786871c9e22144478673002a174c05980d31106044c10c805881a7012450440b3910a04540eb888f0c660cbc3438e4f0092221c60e8b8707f602ac3ea83850ece180a02cc1d701650056197888101a6223c00d887f002a220c084825e802b0cbc4428687047e2224069888f003621fc00a888107720e9c43d80ab006a21f200ac687065e2204069888f003621fc444823f110a06cc00a80ab10fa00d443d826d02890056069888f065e22043128059003621fc444888504da21ec26a8231110e0054164405980361a1c0d98059048e0c1c24f40d391121a1c442832f110218940d9869b051e1ba4069887b050221f41d38311034a068c02c820283471a1c147804903460a52197c075111e22141db867303ae0cbc2e982c30102220c1f48113043202cc34584350d3a08e2197c1a500ea223c1db862500921a1c14783df052b21fc5048887154e22246dc8885065e104414a887c865f14e4660429588ce18cc33983fb082e105414a83810f9e1cf413984b106b60d744a8408d996e023218ec52d197a17d2189c8630a36223a180c6db00920cbc20284b285ef18ec0d6874101f6221a0fcc6db00922b842948b6503f104a643d81290592221a12fc8891106097c44242c98a7204ca041c07b14e2020a163c215057b221c4448885035a02ea15dc6e917150ae622f86fc84cb01241648ab114b213f4228423988be08e4559404b834a012c32b418985d214ba063c1891445019e36d8075018d00c636d84f90b5e278401889650a5210e41bd85b280631b6c4df401d803a030424084830e61007600e8265006224e200ec0750036091c00e82f90afa14ac61e85bf16ca00ac03389ce854b012455c40f788ea012427a85b9100e2a8469d80f715390a5629c867710321a32058c0b111490a4e14a8af6850f2ac4324829308620fca13cc26d0146353a13bc87d0722220212ec6c10ade17b2121c1d106d61242048c6810b0228346328b850bae0244121425799361aea095c221025506de31b888e822718cc22f81090c4606940eb81b70f7a13c43aa85530225095610e8690848f0e9c56483f8847b3374351423b845a2702118c4751529080e024861a839f077432b41b98f461e720d8cba91562263c27d85b1054904de0d885c1071e20ca078c5ff0bf61f4424240c584da0b1c165831d18e2275a018c1b90379009e013813f0092223431186251106212c358861a804f04fc018802712fe056a018c13f00620314078800503ee218c36b83d2818b04fc01880f1018a04da0ddc199106106c61c985c0826f07dc36b888f0d82001443182e50bfa158c0f0412b8afe162431c888e817702ec5434031818a04fc095803100fe012401383ed08de056c0028da08063009c0ad812b027e1b5c0dd80c505ca0fec1f1807b0062001434c88630a6a18042ff85fd10fe0a1c4428ab30f9a1e8c38d813718c904ae09f82e507da03c4366800507c6031401883130d9a223c03d85fb0bfa06c43e8882902561a820e3c401110106c6442817d950e221a078c02702b500ee3088888804f17f409f81c7111e270c36082e50076031416683e3066e22940138b39104e1f3c062813f00f600c42ff85fb14ae2212013c9c30d820cdc447817d05ca17f423a855f01be0af42988aab07ee2514013814b0cc2198c07888630026089c4258c5d0572078201dc13f018a05f401d83a7009206c41b3894505ee28fc39841b1827e03140be803b011e012413481bd12b6213a01dc08f074e012401d81439a1a050a047c2e5036208c4047801083970cbc03f41c7827e1b5c4e1407f809201d423786d705ca01fc62184b68377012433589ce834310dc1ed4019803a00620a9c15310a1063e6e3807517f505e659e888c82d7212c312888c829b11cc28640258052009467a41278c4a212a062c14d02b60314093861a82c70cf42168a3882b7220c0a9c6271095053623980c50c35049e23f847d0d4d0316024813e806308f4018888a80ff01240ad802b19b235d2018c0c5099201240bc82e5006201fc0088231025101fe06284c9009205e417280311112283c09383bd05ca09b4118807f06cd023e047823080630314018813f847a222a082c4e309a2238a018c2e5006103164468b3d018a343c44640c5818a0ee444681290772189443d884b09ba04fc44240c5911a041406281299112) (q (ReplayFast.packedGroup 6 0x946b1800b0092222443e8887110a212c61d8467078221ec4188c110c2a08da002c007004a358c002803d10fa22144258249003634744bf850910f608dc418403d804a02ac003800b10fa2214425803d00360394447897f10f6309441888270f3e07a201ec8811096001c442800b110e009443e800505ca2234055857103e621fc1aa803d10f6262c1c786590f3a26e43d18281079e0f342a180af004e095201ec2e5111a220400388850016221c0128d630ae2012468e85050772223c2218593041231440628cd6800b0094003800b0ae2014444480ab110e22144258005111a14e455480e5150e00f443f4051909600140c7403d85021f32012c025110601440058025007a0b944468cd703f2223c2b880530166221a029c0071109014602986c1004a0c4426480511105014e01e81f9111e001c0058dda80a300f4172888d0c4607e444786c10016009466b85d3000e28bc2b881f3136a27640ea8887110a016443d884b170e045415087cd0faa20c43e1871b0e8a003424581070a3e04c40808175033a0d040ae403d804a001c005807b074e00f40c78233000a22140f3884b0472220a01ec3a7001601ec0128007007a22340f3800500a2221411c884a80a30094441403d804a220c0058007004a28bc0828cd70c46014c00d887f0d0e01441d3807b00922c0440c87c50912096c1b3801900b2019c0d0895d1096006c54a826301f200f2033ccd70265014e012800706650146003802500ea0ccc5e5403d841a03740284025804a11dc10140258092256c012402d874e01240cf4025804a2cfc0e28025167e0e9c1b3884f0092050a014c32f1095009601283a7000e01244e783871c320ca439881a3053d00961d38007004a00f46c7825f0ccd0096024895a800f001c29a80d9000e14d412c800b0ae2335c4468bcb05ca0f8c34c807b03a621fc36086d71102223c20086370d42209c3e281251111001e1528007004a05bc124802502de223c31b802d10fe0094014847d12dd00a6029804902de36040148789005500a6014861b08fa37ec6aa403b88760c7a016c02d001615c412c802505ca377c446868d103213e400382591bbe002c2b8804903da212c44189b7034a22040cc887c805b002c2b88259004a0b946ef888d0d1a20643e284f9000e0ef4573888f0c6e221c441888110961004210862f034a15fc1b984e910fa313c43d4025800e0964005857100f60094016803b07c621fc03386d70aee02c4440887d144a0a441c781630139019e005803b07c600b4012807b000e09642b8888f15e2229412686a0807700b4012800704b2002c2b8888d1bbe02ac01d801b111e2bc4041403b90fe00b444682591bbe0094005857110fa2c0431e83551032212c0d280a90e7900b6012800b00f6001c016887f00360f8c15d8a251102019c3e187eb0075019e016887f0036001c00583e3057609646ef888d111e009403d80950fd626e40c28888805b0094005807b000e09640168511085e22346ef8b011032206c3e28a9f012a01960328066812b220451286110bd2216c31788d8805b096404a888f0c6e0094005807b000e09642b88a2511021004350802d1111009600386c104d2009421786cc84d3006c1f18d78804b1b042bb8a25001609642b88024813b027442d402590fe212c012809d91d622bc04e8270804b0694443888310fa18f41684007800e11cc12c802504a30904026809585ae00ba012c00708e60942003c075048201241db8259012a2e5427a8c8d03da001c21f80c7093a09a40128432812b0254128427191b20d5423083b084a30f7c03a888f0c6e002c120807b07da2f2c2b8818f053a221c441862d1049093644488270f8a212c092c125110d08262008281061104ce441887b1102222431184e1026501f61d382b506ce09c4126807c83331e7c1aa81990e7a118441f40b187f602c20c0c5e703da06020b7c4f90b5e1b6c71d825102dd062627a847b00922a8457980c705c614ca06dc535059a107a005c00b01b60124292400b81b6081c0c4804901b62d7430d847b08ba2824597820110fe052c005803d003e071415a8d63128a3384181888d1bbe02ac1b38677071a0ee41de887d10960d5416c85c08403052c680418983120c1c17c852e8313036c10480db1632007a06dc04905fe080406d8b2f063637ec005829505b60c2c2b283f51996062216dc2ff04020c6c0248b2f01b60a540058dfb0662332c03a83f905b60c1c297433185fe08040248b2f063637ec00580db052a0cc4446861b08f628244ae833394aa223a198c55b0a5e0cc417c82e88663332c192896486370124534430b8dae07da17fc2ff0e16251217fc0490c3611ec14d82d3911a0b2602c884a856b0e9c15a429b809207ea14ac939182d079e44682e5020a079c26b88d4850326e43d18280816713440594281960205a63008027079902ce0b480b2812b090404a804c805b20a454f88270f8a1844016427d8c4215d213cc55708ea14b46a7852b1986350a0d5c4831911053e5ee81ab029d097e1d28446831b11dc0c64205840a052c4a242458c9211ec31885bb0536091425e810d099224b212ec22d18ed055665f8ce0829f0d643d34135834a1ab204dc14f0296026c01582db02aa04d211fc05d17b9076602b8718838320045088809153e18c418c8c750616) (ReplayFast.packedGroup 6 0xb43e4804313510076004884b03ae001c442800510c60ddc1d38b3b001600f400c8049111e092410a8637166e26c4300802702b61e8c3c68031003a21fa003c01510f6002c444800906d200640028863094618ec26a8007111e09245538947105209d408a80f08063002c00c801b07c61ba2016c0150092030430d4015805a00540328576802b002442581d7001622241d78885002a135c446808f1106012c0958238805b002400c800510c6223c124863704ea00b4281815a805b001443180190012223c31b824904ea002c18886e9011e056a014c87d000a218c44780190492002431a815b04e9002e00580290db6002401d402985ca223400288630012006412481b7024e09d200ec4010799002e172888d059200264bf8259110a006401e8259053600a4005888d003a002400288631ac600b400d887f015615c40038509009a04dc3d5879d079a009c030402d8016223412c8029003a0024016401d80160a6c12c8019000a218c00e86e9006226d40ea82c68063002c00e8259005a223200ec259110a002c12c8029007a006c43f818f000e08d443d80351111002e014829b04b200c40058369003900c600288630ac60a6c12c82e5058d00a60d18259110a00a4018887e80530a6c2b88019000a218c024801b07c6223c124844303aa08540d6802880630f1c12c803100ae0b9468e805280af009c12c829b145e01ec02b80671566135c59a4057853615c43e6871b110e222451a88828063045431d800510c606b414d857104b200c410a8883110e3474082807b1112320c02c85370f9a0d6c1ae876b0e362de44b88289079607d40fe40318ac6001443181ad078e0a6c12c86570ec61f44033805700a600c415e4067945e1a1c172806b03ce2aca02cc63b0572220a02bc019000a218c4468679015600b400d887f1a3a063c43e8355009a1eac40c83cd004e176a026c04d007900b600c80ab000a218c33c82490059014e002821507560064124888f10c606b42b1803d10fe100444281af168500b64478005042a158c62a802c80a3220c29b8886809f222401e807b025101363cf81ba807b006444040319a3a00c4004402f8dae07dc0054029822a221c2c98282801322141b48019000e002200ec007110900660028863009201d45e5868700321b040c78241058602041db832f110a220c43d866d1096117c0ea81eb042a06b432b8c110ec61f441f58a4f04e6021200cc00510c601d44478049076e007412086e50cd219b40ea802903d608546e28019005a1d844138bbd07f60224135402d800a218c0d6892e805300745e5824100510076016801d000a218c5e5867900ea223c43d83df10fe00bc312884b12fe20c401e887d042a158c0a381e0807b18040028863082201da017c01d10f600b40028863179619e403a888f009200bc43e804f042a158c55c81e0805f0014431836908220d54381897f00ee20c2016c01d00ea223c5e5800510c6013443e887b1106188c381897f10620e5c012841106aa11c2012c3df10fd00765e5868700ea223c00e802503aa00bc1474025804a06fc012801d000a218c5e5867900ea223c0f5802d10fa20c444184c70c461d7c4dc85da805b0094628801d17961a1c03a888f04ca0a3a012c01d17961a1c03a80051bbe00944258251062500965e5868700ea0cbc430401d876e05b200cc04903fe13241618ced048200144318bcb0cf201d444783ad035a089c4d889b907d600644bf808504e622140028863035a220c418845f022a1bc40e740198d0e377c6c5400985ca18ec00288630092092400481d50ac626dc4bf84ff1bcd002612483a705ca22340028863111e089c33f81ad009226c415b80091062174c0028863044e19fc0d6888110f60e7426e8115039e003414187630eca167c2ce87010f7604bc098865d02c1002e00280490dae072a003c019000e0fec08a80750c7621f41d3800b139e347c446805504e6007403d88b5095e1f3c3f68889110221ec5728886803b045431d800510c606b402486db0ad6286451783e9042500660038075003202aa003c00710fa006611883a7003201242858211136e007403e884703d9006603a80050092285436d85a906022ddc13c86b9074e2d940c581870a2e1eb4564855a800f01d40028049000e2234005846f1b4201fa005c2e500f6221c17286d70622142c02483a7143222d408a863b000a218c0d68d9f0faa1d9c0e88055139a186a003c075110221f4005800709ba21ea005c059106200264bf884a800f045400d887f0c76001443181dd000e21ec006888700160e9c08a801b10fe0014431800900f616042ca856b0e321c743a688831392188c3a082f70f8614fc0808216801301d4343801b0032045443f863b000a218c0d68d9f0faa1d143b3813103a2195c0cb80550442273c01681bd16ca0024123812102ae0c1c0ca818d0b6e019a005c00510c606b40b9859704462d9405282ec800f06b40738057044a024c0e8876101a1001601e8005034a0094003800b009221f4443888500b2220444681d705ca222454380bb0fa20884414846f159a223a01ec005000e0cbc5e54005909625fc4188005076e212c0038885004a21f401e8075111e358c005811500a221fc1aa8411046e2a8c43d84d1058a220a028c3df000900f60028075111e2f2c36286c1000e))) (q (q (ReplayFast.packedGroup 6 0x35e46588c7121e233206ac00711060144244409596ca2c844a2408d812602344868094811b0234240852a81a308b42cf811b04790196157899d00c901f61aa867d072218c432a834500fa0a1418c8990801b00340ee8130818f08b438c40c588c204ec08181190e3d030623f847d0e6102ee23f87d8816714fc388405180a22222058c0c702f502be2398a94815318c464540a78342257410240a587360cf422540a188ce16544cc403f807e0fbc2bc8144813b06cc05b405b80be016a01bc6d106aa200c01b854300cd00060d48000810700d4041406b824e2c02034c62500d500ee01d806881370f1c1fc4097878e0ba204acdfb10fd024e050887e811f029c43f408d85ce21fa044c625010f1a1c0058b10810b1a1c00589fa80b7181c02d4083836e15ea040c1db026901fe31986b480fb18d420d407b865a392a00cc15b003101de02f823e80eb0a1c5cd40738c3a0a2a035c67704f501a60938d8a804f009c69640678cee0a02032c6d505b9018e240829280c3189c08540598bfa05a202bc5af00c5009e039802680730a9c01c405389b20d42002c005023d013e0028aee809b001452f404b800a1b2a024c0050bd5010e00285ec807b00146ce403b800a1f7a01ac005189100c60028b2c805f0014375402d800a07ba014c0050dcd009e00288e4803700144804019800a369c020400f800a15644458005001e006428985d300163834441888d0bda00a40138885000a133422f8631003621fc34d8add034a08ac1458d15043608642a888031012200438687110f4e1f4449587e10a7e046457f8491062e2c3c2d14027800a00a400785ed004e0064706802d07f602ac4038add044225740d28244805b001423d8029003600bc00785ed111a0064441802703e63834005863110fe00b430a835506ba21f45fa887b073613941ab81e31006200440589d3043608643d1828112561eec5018535088a2b74396809f0186025c16683d0805b00142d4802708f6006c017800f0bda223400c88831c1a002c43f8031005a21ec1ab88030f460a041e68535059a027a016c64503620f545a6813912ba00ac14684ca80530014017800f0032220c0138e0d005a00a2018c97301b606aa016c005003621fc00581f3111a17b4016864703f6212a016c4cd04ee02ac0f18a371006274c1408aed005900be0078880805b154410e40278032003c0138029927a2212013c005001617b444184cd111a077c11580091a51007613b806910f9003e00280190b52006c43f86df0a96356c013800b1c1a007400789bf110a222c431888310fa06b422f84cd06aa1e9c3af87cd1006077c4d781150485009e36f8190803b0074013811d1109009e00e86df0b523684442801b08f6035c071842b13c6062c0bd82e104a60bea00ec005111600744ae88630b521b7c2a5887d0b52006436f82210322152c00d887f06aa0014706800b1ab606b4441845f0f4e1d7c0ef8656803f0014445401d8b521b7c21486510d6e18640aa401980321b7c23a85a90aae14ac00e801b1a860d1c1278c228033282400e85a90aae00640d584750a56026c13c86a9040d006623a85a90aae14ac00d801d093e093c1868501198613cc2648019004e007c118827710fe350c57e86c10a462004508887b110222144c5887c8033006423a8557093613242d484750aae14ac1188cc3003e0b3400e8d430d821b64055830f001609dc00d887f1692200c3d183050799009e23a85a90aae14ac00d832501dd007e11884750b52155c295801f1a9e330a00fc4750b52155c29580291a9e001444f88cf059a006c43f88b101d60d5400f88e519be06e40134029803a155c2d486d91a85009e002801b10fe22c41aa80eb00160f3200fc64500de13cc046401d8aae0c8a00cc5570289005666b8b008017002c28e801b1aed003e36f82568017002c43f86771119002e00d888f0ce6002c00d83ab0402082a005c01b075602841ec800f1bf612040058015169e0b7a00ac01b0756003c6fd848107b2029c00a802b032630f41838d06802b001400d83ab001e37ec00588f9014e342c47f88f50d9215fc46e848107b2028447e860b0bfa18c42dd832b11ce1c5c12d8303003e332429a84890f821f1c3e1898310121fac255808715d5003e00283d900360eac05380a111fa182c2fe88f902a2120c4b980d50afe342c29a83070b9e1b2447a801f1a0e237447f8a7f12ea04344f18a810642239c0078a790f9a1f443e787c310121fb42448b490baa096c1c682ab05822282005c0a701420b9c240835f18be30f400f82670055002600281f0800f04fc002c007002a00a40028863002a223c33f800715e2085400c82490016002401e8049109621f450e81d7104e07843b084f5193e04340a64015800e002c004803d00320014431801b10fe22243428015003a2e5427a81810d821b5c44680ab153a14d414087b510f62ff443e401d802a0014431801b10fe1a140058009000e222459d803d109621f4441863d06aa075c6268739111a221c36b83fe802b221400484a305a6128c0178007800e221400588890012212c00a800510c601240eb801d003621fc013888d031e189440b804f1106214423d80f70b7210e40c483f2804f0074004884b03ae001c442800b11120e9c0028b3b00921b5c108878d16ea054c42881250212) (ReplayFast.packedGroup 6 0x220c447802b005e139c01cc00b00e500ae000884b02f200bc27384a300163454400892b10420204015402f80022232015c00b0aa6345440189b91622154438a8751033a1c4437a853d100224ac41088090e0218c4084812d0d66043c48c853f082a0b3a00ec00b0039009e005821b0455008e049855b0119007622f807f05e5002e000800a8037232407d88ca8033216c47181a516dd000e420880880030fb4002801f0002006406f8009120600040018019152622244258621172a221448988090fa205f200cc3ed11020024001884b06da240c000887b073609f44008a11003222144c5887d0c8e006c50488868037006444280090006212c1f68903110221ec1cd827d10121f4426c863101420db44008a11131621f440587bb153e188468b8889067a16043cc8a6d17820ce40b2827302ee1bfc22583fb08062a5c48c83a90dea03a441840198006048c000400788ea16e4296809f178602c2001c00907da18c4003884b111e0064001886280330fb400089c3005e15a400c80f310f500661f68001138600bc00c88851102223c00380531002208415989b30a2a08841028886803311b4000c01f1106008c00483ed120618c400d801910960db40ad8b3b10c622044428377099a117c68a801d10062024400880b0c8e1f0c3aa819b0f4e1f4449587bb124e00ac0078b2f1112009c036887b014a00e406c80c3007a1c74000853e8057008c442800907da240c00c884b00362cec0ad84cd1a2a200c3e18755124e20243e88a9f10c60ddc1b6871b0f4620344408887018a02b468b8887110a117c266888900ca014406a82a70121009e1b683f5074a06840138097128a159c04a8b2114fa331401540278c8e29a2011c023127a0062011c009004e008c44140279a2e0062011c84b1206056c44484df0045006e00f80190036009c05386471a2e036c4a2402780120fb4481801b0032345c0ad8a251a2a20243e8802711060174018804700ca011202ec0191a2e2894004815b07da240c68a88030f86009c40587bb10121f44318801b10960db443d888111122214032833d08be03640308047007220c40368bf30dea246420180e705e9011e1d4864703ee29a434b894507ea052c58c80eb12ba018c15640458a32035a01ec35d08be1c7408b853f008e30c2013c883003200240ad89031a2e2894425893d0047222468a88030f860a5a00dc01f10fa0fb4004815b0032240c01e82770aea2004508892b06da0174307868100fa006c46a88d70c620d541b8827f081e023c545401b8032345c03e801b00120fb413b815b120615d4401875500ba183c30580450c622004508836d06aa00f41b8884b0046220405488090fa21f0c0f98687004e087c081806d00ed009e1aa8075004d01f600c836d00ba1a04307860b008a0fb413b800902b6240c2ba8801142200f44258023100624f446b84df11ae0db41aa85d900eb0eec175405d910600641f682770012056c48185751006008c01e888106da200450880a90c620d541b8836d06aa1e8c15382a30f4e017412583cc80b306943d340458032345c44440238046007a01ec3ed015500e62a48a32804700240ad83ed1206006468b8a251a2a202c3dd887d10f622040558aa51111006600f80190012056c1f686311a7d0066447801f007200240ad83ed1206008c01e882713a63454264804500120062022c075131e2ac423e847f01c2213c5e781c2807b0acc01e84010072008c33e863113661a84110857f040a30cc0e4898f189e2f3c103402385660fb444083ed0012056c48182770aea200441080e30c6219f407281830d3e284440187a300720a9c425888310fa0d5415880cf05e2272c01187e500b2144c0fb802f0ba601142d04059984a221c33e8355016a01f2022c45f029d00f61f688808073223c00f82b3007200241f6815b1206071c33e80cd168500e6447801f01820fb4159867d007a00240ad890300b200e405d89591276011205dc6311a2a200441080ee80730ea4318867d02b60fec20083f1082a105c05d88c710a600e44648d15034a117c0688803100203d439d871d020614fa02cc00907da240c31880c1056619f40ad80310aea2004410805901df023c35240c1803e00240ad89030182033641389d3094a3452060c631056619f402c86a1068a0fb4004815b007a240c077888100e2221c619884b110621ec2cc846109ca0e6c1ab880310161f0c3aa87bb147a2e7400080c119fa096c06684890e3a14fc1bf40bb8c9236541c282990176213a077c05900120fb41598881120600c40ad8575101618c433e880110421a8435283450f76200c3e188871096220c43d859909ca2e7451e8831174208bc49b405987da071c159403d911e01641f680090566007c0ad803d120615d440088210cfa14845a1408f8442081202cc88f003e0acc1f68009007a240c02c80e304422bc433e80e50d3e056c2ba88030f4621f41aa8158811b02340478d0a81bb191c1d1842501b903ae4908c630a61030606087d880b3209c41289d30f4601642ba40e58caa1a8420088a680b3187c02c8401118d0196003887b110e222402888850b02019206bc0d7144a18c44658895118e2334464861f14da0aa40b840e3936630bc45340dd94fa2ffc54b40db83420d4c4ae8b651a720f9a06cc45f0b162662067c0cf18f1)) (q (ReplayFast.packedGroup 6 0x26e403188011422202454f81a5004e0054318800509462e5443d800b008a1c4400b870d0dea1e043f3800d111e003c43e803d06aa01f40018007110e14e404e4007802a00145ca806d0002013468a8801142224ac4048a9f0c62128c28980070a6a02dc0e08b0f0b49003e05780048017240c0368001009a345440188891372200449588210c620db4447800b00fe00440128880800b007c0178885000222242698709009a01b448988030e36003c42580fd10121f444dc8063004e011438687470026221c00a82310009004e2c0853900ea02b457f813c800b003c4258001009a2224384806d110a244c0d2836d10fa0d54002400f803e223c384802f1096003c000804d00da221444484d3001a0092007c01f005e00044478903109601340368889140e200c40089b91042018c0398881011210342c8800e801b18c468a8027100620044dc88211256018c005807f001900460318089001f019448c87e30de900361078045126d001608a863110062004065805d1256162c02d81d080070d5431880210826017c5b68379072a0262000c709000218c400f4001803e0004025800100a600fc001806d110a21f443d84db064d000e00080030dbe0372000c0031096014c00085af0c8a015c037810d04e60034036800504ee15d44008a1112560db40d281cd04421afc1fd8b0710f900360008053015e000a000c0050006212c00780530ba601b400082770aea00341b6801d008200ac1aa8467008d0036036800504ee15d440189b906da121c009808700320694008835d003603ec00688aa8023069413086ef060a0202000c02f00520014001884b001e0db4029806d0022000444380310aea200c40488010fa224ac44289b9034a0014035806d010e03b42a1854509b6008c056803902322bfc0e8859503b1000628083a504be09b405e82cb06920002014c02f00e2000c425800f06da221c4428023800a01b426d8713100626e43aa806b010e06940648c210e4e14fc01981e4802709dc46588ad0da20ff41aa85751006274c4dc87a300ce0164034804305de1552006c3fd006d000e0db8053000601240114003803e00a40368003009e223c442887d00a221ea001c88f1096221401180030746013c01a80290ba6136c017802d0eee2004410826f09b61ddc400892b104220243808013017e21ec03c811504ba171c643800d00aa022c4184003911e2214027803b0046014c017800300c23382001c87b110e1364001822880c311d46858cbe8077007c017884b111e1b0c02780290046014c0368d29007601dc40984c901060afc0d387691042117423a806100f60f2410a89d0810721bc26c886480a313641ca860d18f9013e011803f00a5012e029804982222e42014c025004706dc00f8881111e00bc0298023171e012c036804f04ee15d44018801137220844258887009200a2027c053028e008a00cc0ed0031008e011801e8053022406980828047223c036804b04ea014c431804f04ee15d440088811042012c0a480290096008a027c881009601b413a886300a6013c68a8575011a13241cf826d010a20c2027c029009620044108023009e00bc4008821100626e4025806d1866221c43d8051011e215a028c06d100626e40698801104220243e884670b262adc26c84a91096367c04482d502fe25e2027c26d0a020e9412f808519e22b2407f838507f630ca011c2790afe013c02884010442008c103408f8112238416a80d300921c32046cd150aea0e6c26d8898810b0ea40518ac905f9020e16a870c80a7005400f404980a6166c02780490816031a005c00b04750006000809a8103002c0af407f80161aca03ec00b0df101de005822a80eb002c632404d80020132039c001010501b6000816a80cb002c3154035800200d2031c00b0a9d0186005873a80bb002c3d3405980162bb2029c00b16190146005896a809f002c350404980161a8a021c00b0799010600088ee80530004014402b8002239a00ec00111650066005868c802b220c01588850002223400084cd005605e4024804317f63454401801d06da0054005851310960db42668d15100626e4588845f0f86010407e8801125620243e88631009e1c4438a874b0032185429f810302322bfc0e6872103060502021c0010092010c000801d001e13341b681791a2a200c4468015800226e40bc8014809f002c2a8807280930124017808511110066005863100321b3c2a381b4809300ac00e884b110a117c26686df005e002c0078cd706da18c444383150f92269c2a08863022621f41aa83b08083002c2a9868f02ce122a01cc75518422c2c059401d800200d4447802f109600040bc802b0082200c68488011256208440487d1110a002c4dc833f004e1acc00e402b9106000401c802b006a0004007804c807300040158043005600bc01c884b0092047444388630ffe269418a4039800200d4015c883007200aa023c00b008d00ae2738001005e00ac0bc8d15100626e4444800106da05e40078014808f01644014039810a00ba015c02f0056220c027854700710116005854d00e500ae015888e807b391443d402b91062224000802b109605e40128029005e011401e8047094a00e2023c1b108ba28c2022c53519ae11ec2d3852d0a5602e427d8cc30f260c7201ec2770aea200c4dc8ac68057) (ReplayFast.packedGroup 0 0x9003e212c0178001111213b4481806d0002013468a88031112))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398605 : (runProg 6 (evenMask 217) (s2398605,get4 s2398605 0) p2398605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  intro h32 h82 h84 h89 h91 h94 h96 h105 h106 h110 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u20 := (R (R (R Z4035 u32 32) u84 84) u96 96)
  have u27 := (R (R (R Z4064 u32 32) u91 91) u96 96)
  have good : Claims4 f s2398605 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3858,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1468,Z2385,(R u57 Z2917 57)⟩,⟨⟨Z570,(R (R Z4094 u32 32) u96 96),Z570,Z570⟩,Z1763,(R u121 Z2531 121),(R u57 Z3122 57)⟩,⟨(R u20 Z849 20),(R u70 Z1947 70),Z2685,Z3335⟩,⟨(R u7 Z1129 7),(R Z2217 u105 105),Z2807,Z3645⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3880,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1534,Z2411,(R u57 Z2950 57)⟩,⟨⟨Z616,Z4111,Z616,Z616⟩,(R Z1796 u67 67),(R (R Z2593 u82 82) u122 122),Z3232⟩,⟨(R (R (R Z948 u67 67) u84 84) u91 91),(R u71 Z1994 71),Z2736,Z3388⟩,⟨(R (R (R Z1210 u72 72) u84 84) u96 96),Z2243,Z2829,Z3721⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4028,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u1 Z1644 1),Z2434,(R u121 Z3027 121)⟩,⟨⟨(R u7 Z691 7),Z4137,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1846,Z2643,Z3264⟩,⟨(R Z1028 u5 5),(R Z2034 u8 8),Z2760,Z3509⟩,⟨(R (R (R Z1318 u89 89) u94 94) u122 122),Z2268,Z2847,Z3775⟩⟩,⟨⟨⟨(R Z496 u3 3),Z4062,(R Z496 u3 3),(R Z496 u3 3)⟩,(R (R Z1718 u2 2) u42 42),(R u57 Z2493 57),Z3095⟩,⟨⟨(R u71 Z730 71),Z4153,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1889,Z2659,Z3301⟩,⟨(R u6 Z1069 6),(R u110 (R u106 Z2154 106) 110),Z2785,Z3575⟩,⟨(R u27 Z1385 27),(R u110 (R u106 Z2360 106) 110),Z2890,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3862,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1478 u94 94) u125 125),Z2389,(R u57 Z2921 57)⟩,⟨⟨Z577,(R (R Z4098 u32 32) u96 96),Z577,Z577⟩,Z1773,Z2562,Z3167⟩,⟨(R u20 Z860 20),Z1958,(R Z2695 u84 84),Z3351⟩,⟨(R u71 Z1148 71),Z2221,Z2811,Z3654⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3884,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1549,Z2416,Z2999⟩,⟨⟨Z625,Z4125,Z625,Z625⟩,Z1800,Z2615,Z3244⟩,⟨(R u20 Z956 20),(R u71 Z2002 71),Z2745,Z3425⟩,⟨(R u57 Z1225 57),(R u106 Z2253 106),Z2834,Z3735⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u42 42),Z4049,(R (R Z443 u2 2) u42 42),(R (R Z443 u2 2) u42 42)⟩,(R u1 Z1656 1),Z2460,(R u121 Z3039 121)⟩,⟨⟨(R u7 Z701 7),Z4141,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1850,Z2647,Z3269⟩,⟨Z1037,Z2049,Z2765,Z3519⟩,⟨(R u27 Z1330 27),Z2289,Z2854,Z3783⟩⟩,⟨⟨⟨Z513,Z4081,Z513,Z513⟩,(R u106 Z1727 106),(R u57 Z2502 57),(R Z3099 u122 122)⟩,⟨⟨Z752,Z4157,Z752,Z752⟩,(R Z1900 u69 69),(R u20 Z2663 20),(R Z3314 u96 96)⟩,⟨(R u6 Z1077 6),Z2170,Z2790,Z3589⟩,⟨(R u20 Z1395 20),(R u110 Z2365 110),Z2902,Z3826⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z3868,(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,Z1487,Z2394,(R u57 Z2926 57)⟩,⟨⟨Z590,Z4103,Z590,Z590⟩,Z1778,Z2567,(R Z3181 u46 46)⟩,⟨(R u27 (R u20 Z903 20) 27),(R u7 Z1971 7),(R Z2699 u84 84),Z3375⟩,⟨(R u71 Z1155 71),Z2229,Z2815,Z3665⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R Z4019 u32 32) u96 96),(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1558 u32 32),Z2421,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u6 Z638 6),Z4129,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1824,Z2620,Z3255⟩,⟨(R u20 Z976 20),Z2011,(R Z2751 u125 125),Z3445⟩,⟨(R u57 (R u27 Z1232 27) 57),Z2258,Z2838,Z3756⟩⟩,⟨⟨⟨(R u106 Z466 106),Z4054,(R u106 Z466 106),(R u106 Z466 106)⟩,(R u65 Z1676 65),Z2466,Z3074⟩,⟨⟨Z709,Z4145,Z709,Z709⟩,Z1866,(R u20 Z2651 20),Z3276⟩,⟨Z1048,(R Z2061 u72 72),Z2770,Z3550⟩,⟨(R u27 Z1346 27),(R Z2300 u46 46),Z2858,Z3789⟩⟩,⟨⟨⟨Z527,Z4085,Z527,Z527⟩,(R Z1742 u66 66),Z2511,(R Z3104 u122 122)⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z4161,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,(R u6 Z1918 6),(R u20 Z2667 20),Z3318⟩,⟨(R (R Z1105 u82 82) u94 94),Z2191,Z2794,Z3598⟩,⟨(R (R (R Z1426 u84 84) u91 91) u96 96),(R u110 Z2369 110),Z2907,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3876,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1499,Z2399,(R u121 Z2936 121)⟩,⟨⟨(R Z602 u5 5),Z4107,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1786,(R Z2588 u122 122),(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨(R u27 Z913 27),(R u7 Z1978 7),Z2706,Z3382⟩,⟨(R u20 Z1170 20),Z2233,Z2820,Z3701⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4024,(R u1 Z383 1),(R u1 Z383 1)⟩,(R (R Z1582 u91 91) u96 96),Z2427,(R u57 Z3013 57)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z4133,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1833,Z2627,(R Z3259 u125 125)⟩,⟨Z1019,Z2023,Z2755,Z3477⟩,⟨Z1292,(R u106 Z2263 106),Z2843,Z3761⟩⟩,⟨⟨⟨Z481,Z4058,Z481,Z481⟩,(R Z1687 u105 105),(R u110 Z2477 110),Z3078⟩,⟨⟨(R u71 Z723 71),Z4149,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1879,Z2655,Z3292⟩,⟨(R Z1056 u69 69),(R u57 Z2080 57),Z2781,Z3568⟩,⟨(R u27 Z1378 27),(R u110 Z2311 110),Z2884,Z3803⟩⟩,⟨⟨⟨Z556,Z4089,Z556,Z556⟩,Z1751,(R u121 Z2523 121),(R u57 Z3112 57)⟩,⟨⟨(R u65 Z837 65),Z4165,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u110 (R u70 Z1940 70) 110),Z2678,Z3327⟩,⟨(R u7 Z1118 7),Z2196,Z2801,Z3620⟩,⟨Z1434,(R u110 Z2379 110),Z2911,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3859,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R (R Z1475 u89 89) u94 94),Z2386,(R u57 Z2918 57)⟩,⟨⟨Z574,(R (R Z4095 u32 32) u96 96),Z574,Z574⟩,(R Z1768 u3 3),(R u121 Z2532 121),(R u57 Z3123 57)⟩,⟨Z854,(R u110 (R u70 Z1949 70) 110),Z2687,Z3337⟩,⟨(R u7 Z1130 7),(R Z2218 u105 105),Z2808,Z3651⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3881,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u27 Z1545 27),Z2413,(R u57 Z2951 57)⟩,⟨⟨Z618,Z4112,Z618,Z618⟩,(R Z1797 u67 67),Z2594,Z3233⟩,⟨(R (R (R Z949 u67 67) u84 84) u91 91),(R u71 Z1997 71),Z2738,Z3390⟩,⟨(R (R (R Z1214 u72 72) u84 84) u96 96),(R u106 Z2250 106),Z2830,Z3722⟩⟩,⟨⟨⟨Z421,Z4029,Z421,Z421⟩,(R u1 Z1647 1),(R Z2456 u46 46),(R u121 Z3028 121)⟩,⟨⟨(R u7 Z694 7),Z4138,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1847,Z2644,Z3265⟩,⟨Z1032,Z2042,Z2761,Z3512⟩,⟨(R (R (R Z1319 u82 82) u89 89) u122 122),Z2269,Z2849,Z3776⟩⟩,⟨⟨⟨Z501,(R (R Z4077 u32 32) u96 96),Z501,Z501⟩,(R u106 Z1721 106),(R u57 Z2496 57),Z3096⟩,⟨⟨(R u71 Z732 71),Z4154,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1890,(R u20 Z2660 20),Z3302⟩,⟨(R u6 Z1071 6),(R u110 (R u106 Z2156 106) 110),Z2786,Z3577⟩,⟨(R u20 Z1389 20),(R u110 (R u106 Z2361 106) 110),Z2891,Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3863,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R (R (R Z1479 u89 89) u94 94) u125 125),Z2390,(R u57 Z2923 57)⟩,⟨⟨Z578,(R (R Z4099 u32 32) u96 96),Z578,Z578⟩,Z1774,Z2563,Z3173⟩,⟨Z863,(R u7 Z1965 7),(R Z2696 u84 84),Z3353⟩,⟨(R u71 Z1150 71),(R Z2222 u105 105),Z2812,Z3656⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3885,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1550,Z2418,(R u57 Z3000 57)⟩,⟨⟨(R Z627 u69 69),Z4126,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1810,Z2616,Z3245⟩,⟨(R u20 Z963 20),(R u71 Z2003 71),(R Z2747 u125 125),Z3437⟩,⟨(R u57 Z1226 57),Z2254,Z2835,Z3737⟩⟩,⟨⟨⟨(R u106 Z451 106),(R (R Z4050 u32 32) u96 96),(R u106 Z451 106),(R u106 Z451 106)⟩,(R u1 Z1659 1),(R Z2461 u46 46),(R Z3050 u91 91)⟩,⟨⟨(R u7 Z703 7),Z4142,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1851,Z2648,Z3270⟩,⟨Z1039,Z2054,Z2766,Z3524⟩,⟨(R u27 Z1339 27),Z2294,Z2855,Z3784⟩⟩,⟨⟨⟨(R (R Z521 u67 67) u91 91),Z4082,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R u106 Z1730 106),(R u57 Z2503 57),(R Z3100 u122 122)⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z4158,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,(R Z1901 u69 69),Z2664,(R Z3315 u96 96)⟩,⟨(R u70 Z1086 70),Z2179,Z2791,Z3591⟩,⟨Z1417,(R u110 (R u106 Z2366 106) 110),Z2903,Z3827⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),Z3873,(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,Z1488,Z2395,(R u57 Z2927 57)⟩,⟨⟨Z596,Z4104,Z596,Z596⟩,Z1780,Z2570,(R Z3183 u46 46)⟩,⟨(R u20 Z905 20),(R u7 Z1974 7),Z2700,Z3376⟩,⟨(R u71 Z1156 71),Z2230,Z2817,Z3689⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4020,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1575,Z2422,(R u57 Z3010 57)⟩,⟨⟨(R u6 Z647 6),Z4130,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1825,Z2621,Z3256⟩,⟨(R u20 Z977 20),Z2016,(R Z2752 u125 125),Z3463⟩,⟨Z1269,Z2259,Z2839,Z3758⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4055,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u65 Z1679 65),Z2469,Z3075⟩,⟨⟨(R u71 Z717 71),Z4146,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1869,Z2652,Z3278⟩,⟨(R Z1051 u69 69),(R Z2063 u72 72),Z2771,Z3563⟩,⟨(R u27 Z1347 27),Z2302,Z2859,Z3791⟩⟩,⟨⟨⟨Z529,Z4086,Z529,Z529⟩,Z1746,(R u121 Z2516 121),(R u57 Z3106 57)⟩,⟨⟨(R u1 Z802 1),Z4162,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u6 Z1924 6),Z2674,Z3319⟩,⟨Z1110,Z2193,Z2796,Z3602⟩,⟨Z1428,(R u110 Z2371 110),Z2908,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3877,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1500,Z2401,(R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u125 125)⟩,⟨⟨Z609,Z4108,Z609,Z609⟩,Z1789,(R (R Z2589 u82 82) u122 122),Z3211⟩,⟨(R u27 Z916 27),(R u71 Z1988 71),Z2712,Z3384⟩,⟨(R u20 Z1176 20),Z2240,Z2821,Z3716⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4025,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1583 u91 91) u96 96),Z2430,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z4134,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1837,Z2636,(R Z3260 u125 125)⟩,⟨Z1022,Z2025,Z2756,Z3479⟩,⟨Z1293,(R u106 Z2264 106),Z2844,Z3762⟩⟩,⟨⟨⟨(R u27 Z484 27),Z4059,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1693,Z2486,Z3083⟩,⟨⟨(R u71 Z726 71),Z4150,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1881,(R u20 Z2656 20),Z3295⟩,⟨Z1057,(R u57 Z2081 57),Z2782,Z3570⟩,⟨(R u27 Z1379 27),Z2317,Z2886,Z3805⟩⟩,⟨⟨⟨Z559,(R (R Z4090 u32 32) u96 96),Z559,Z559⟩,Z1752,(R u121 Z2525 121),(R u57 Z3116 57)⟩,⟨⟨(R (R Z840 u82 82) u89 89),Z4166,(R (R Z840 u82 82) u89 89),(R (R Z840 u82 82) u89 89)⟩,(R u70 Z1941 70),Z2679,Z3328⟩,⟨(R u7 Z1120 7),Z2201,Z2803,Z3632⟩,⟨Z1450,Z2382,(R u57 Z2914 57),Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3860,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1476 u89 89) u94 94) u125 125),Z2387,(R u57 Z2919 57)⟩,⟨⟨Z575,(R (R Z4096 u32 32) u96 96),Z575,Z575⟩,(R Z1769 u3 3),Z2537,(R u57 Z3124 57)⟩,⟨(R u20 Z856 20),(R u70 Z1950 70),Z2690,Z3339⟩,⟨(R u71 Z1139 71),(R Z2219 u105 105),Z2809,Z3652⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3882,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u27 Z1546 27),Z2414,(R u57 Z2953 57)⟩,⟨⟨Z619,Z4123,Z619,Z619⟩,(R Z1798 u67 67),Z2606,Z3234⟩,⟨(R u20 Z952 20),(R u71 Z1999 71),Z2739,Z3413⟩,⟨(R u57 (R u27 Z1220 27) 57),(R u106 Z2251 106),Z2832,Z3724⟩⟩,⟨⟨⟨Z424,Z4030,Z424,Z424⟩,(R u1 Z1649 1),(R Z2458 u46 46),(R u121 Z3036 121)⟩,⟨⟨(R u7 Z695 7),Z4139,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1848,Z2645,Z3266⟩,⟨Z1034,Z2043,Z2762,Z3515⟩,⟨(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122),Z2274,Z2850,Z3778⟩⟩,⟨⟨⟨Z504,Z4078,Z504,Z504⟩,(R u106 Z1724 106),(R u57 Z2497 57),Z3097⟩,⟨⟨Z739,Z4155,Z739,Z739⟩,Z1892,Z2661,Z3307⟩,⟨(R u6 Z1073 6),(R u110 (R u106 Z2161 106) 110),Z2787,Z3578⟩,⟨(R u20 Z1390 20),(R u110 (R u106 Z2362 106) 110),Z2892,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u20 Z161 20),Z3864,(R u20 Z161 20),(R u20 Z161 20)⟩,(R (R Z1480 u89 89) u125 125),Z2392,(R u57 Z2924 57)⟩,⟨⟨Z579,(R (R Z4100 u32 32) u96 96),Z579,Z579⟩,Z1775,Z2564,(R Z3179 u46 46)⟩,⟨Z898,(R u7 Z1967 7),(R Z2697 u84 84),Z3372⟩,⟨(R u71 Z1152 71),Z2223,Z2813,Z3658⟩⟩,⟨⟨⟨Z368,Z4016,Z368,Z368⟩,(R u27 Z1552 27),Z2419,(R u57 Z3001 57)⟩,⟨⟨(R Z628 u69 69),Z4127,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1820,Z2618,Z3246⟩,⟨(R u20 Z973 20),(R u71 Z2004 71),(R Z2748 u125 125),Z3441⟩,⟨(R u57 (R u27 Z1229 27) 57),Z2255,Z2836,Z3739⟩⟩,⟨⟨⟨(R u106 Z457 106),Z4051,(R u106 Z457 106),(R u106 Z457 106)⟩,(R u65 Z1670 65),(R u110 Z2463 110),Z3052⟩,⟨⟨(R u7 Z704 7),Z4143,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1852,Z2649,Z3272⟩,⟨Z1041,(R Z2059 u72 72),Z2767,Z3545⟩,⟨(R u27 Z1344 27),(R Z2297 u46 46),Z2856,Z3786⟩⟩,⟨⟨⟨(R (R Z525 u67 67) u91 91),Z4083,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,(R u106 Z1733 106),(R u57 Z2505 57),(R Z3101 u122 122)⟩,⟨⟨Z772,Z4159,Z772,Z772⟩,(R u6 Z1912 6),(R u20 Z2665 20),(R Z3316 u96 96)⟩,⟨(R u70 Z1093 70),Z2181,Z2792,Z3593⟩,⟨(R (R (R Z1422 u84 84) u91 91) u96 96),(R u110 (R u106 Z2367 106) 110),Z2904,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3874,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1490,Z2396,(R u57 Z2928 57)⟩,⟨⟨Z599,Z4105,Z599,Z599⟩,Z1783,Z2573,(R Z3184 u46 46)⟩,⟨(R u27 (R u20 Z907 20) 27),(R u7 Z1976 7),Z2703,Z3378⟩,⟨Z1158,Z2231,Z2818,Z3696⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4022,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1576,Z2424,(R u57 Z3011 57)⟩,⟨⟨(R u6 Z650 6),Z4131,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1828,Z2623,Z3257⟩,⟨Z1004,Z2019,Z2753,Z3469⟩,⟨Z1274,(R u106 Z2260 106),Z2840,Z3759⟩⟩,⟨⟨⟨Z474,Z4056,Z474,Z474⟩,(R u65 Z1682 65),Z2471,Z3076⟩,⟨⟨(R u71 Z720 71),Z4147,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1874 u5 5),Z2653,Z3281⟩,⟨(R Z1053 u69 69),(R u57 Z2076 57),Z2776,Z3564⟩,⟨Z1375,(R u110 Z2304 110),Z2880,Z3792⟩⟩,⟨⟨⟨Z550,Z4087,Z550,Z550⟩,Z1748,(R u121 Z2519 121),(R u57 Z3110 57)⟩,⟨⟨Z814,Z4163,Z814,Z814⟩,(R u70 Z1935 70),Z2675,Z3320⟩,⟨(R u7 Z1113 7),Z2194,Z2797,Z3610⟩,⟨Z1430,(R u110 (R u106 Z2372 106) 110),Z2909,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3878,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1502 u32 32),Z2406,(R u57 Z2947 57)⟩,⟨⟨Z610,Z4109,Z610,Z610⟩,(R Z1794 u67 67),(R (R Z2591 u82 82) u122 122),Z3220⟩,⟨Z937,(R u71 Z1991 71),Z2721,Z3385⟩,⟨(R (R Z1187 u8 8) u32 32),Z2241,Z2823,Z3718⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4026,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1585 u91 91) u96 96),Z2432,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z4135,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1839,Z2641,(R Z3261 u125 125)⟩,⟨(R Z1025 u5 5),Z2028,Z2758,Z3483⟩,⟨(R (R (R Z1316 u82 82) u89 89) u94 94),(R u106 Z2265 106),Z2845,Z3763⟩⟩,⟨⟨⟨(R u27 Z490 27),Z4060,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1705,Z2488,Z3087⟩,⟨⟨(R u71 Z727 71),Z4151,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1884,(R u20 Z2657 20),Z3296⟩,⟨(R u6 Z1060 6),(R u57 Z2083 57),Z2783,Z3572⟩,⟨(R u27 (R u20 Z1383 20) 27),(R (R Z2328 u105 105) u125 125),Z2887,Z3806⟩⟩,⟨⟨⟨Z565,(R (R Z4092 u32 32) u96 96),Z565,Z565⟩,Z1754,(R u121 Z2528 121),(R u57 Z3117 57)⟩,⟨⟨(R u20 Z846 20),Z4167,(R u20 Z846 20),(R u20 Z846 20)⟩,(R u70 Z1944 70),Z2681,Z3331⟩,⟨(R u7 Z1126 7),Z2214,Z2805,Z3641⟩,⟨Z1451,Z2383,(R u57 Z2915 57),Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1477 u89 89) u94 94) u125 125),Z2388,(R u57 Z2920 57)⟩,⟨⟨Z576,(R (R Z4097 u32 32) u96 96),Z576,Z576⟩,(R Z1772 u3 3),Z2541,Z3158⟩,⟨(R u20 Z858 20),(R u110 (R u70 Z1951 70) 110),Z2694,Z3341⟩,⟨(R u71 Z1144 71),(R Z2220 u105 105),Z2810,Z3653⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3883,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u27 Z1547 27),Z2415,(R u57 Z2955 57)⟩,⟨⟨Z622,Z4124,Z622,Z622⟩,Z1799,Z2607,Z3243⟩,⟨(R u20 Z954 20),(R u71 Z2000 71),Z2742,Z3415⟩,⟨(R u57 Z1223 57),(R u106 Z2252 106),Z2833,Z3733⟩⟩,⟨⟨⟨Z433,Z4031,Z433,Z433⟩,(R u1 Z1653 1),(R Z2459 u46 46),(R u121 Z3037 121)⟩,⟨⟨(R u7 Z697 7),Z4140,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1849,Z2646,Z3267⟩,⟨Z1035,Z2045,Z2764,Z3517⟩,⟨(R u27 Z1328 27),Z2276,Z2853,Z3780⟩⟩,⟨⟨⟨Z507,Z4080,Z507,Z507⟩,Z1725,(R u57 Z2499 57),Z3098⟩,⟨⟨Z746,Z4156,Z746,Z746⟩,Z1895,(R u20 Z2662 20),(R Z3313 u96 96)⟩,⟨(R u6 Z1074 6),(R (R u106 (R Z2167 u105 105) 106) u122 122),Z2788,Z3579⟩,⟨Z1391,(R u110 Z2363 110),Z2896,Z3825⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3866,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1486,Z2393,(R u57 Z2925 57)⟩,⟨⟨Z580,(R (R Z4101 u32 32) u96 96),Z580,Z580⟩,Z1777,Z2565,Z3180⟩,⟨(R u27 (R u20 Z900 20) 27),(R u7 Z1968 7),(R Z2698 u84 84),Z3373⟩,⟨(R u71 Z1153 71),Z2228,Z2814,Z3661⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4018,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u27 Z1553 27),Z2420,(R u57 Z3002 57)⟩,⟨⟨(R u6 Z635 6),Z4128,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1823,Z2619,Z3247⟩,⟨(R u20 Z975 20),Z2005,(R Z2750 u125 125),Z3443⟩,⟨(R u57 (R u27 Z1231 27) 57),Z2257,Z2837,Z3750⟩⟩,⟨⟨⟨(R u106 Z463 106),Z4053,(R u106 Z463 106),(R u106 Z463 106)⟩,(R u65 Z1673 65),(R u110 Z2464 110),Z3073⟩,⟨⟨(R u7 Z706 7),Z4144,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1860,Z2650,Z3275⟩,⟨Z1045,(R Z2060 u72 72),Z2768,Z3546⟩,⟨(R u27 Z1345 27),(R Z2299 u46 46),Z2857,Z3787⟩⟩,⟨⟨⟨(R (R Z526 u67 67) u91 91),Z4084,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,(R u106 Z1736 106),(R u57 Z2506 57),(R Z3102 u122 122)⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z4160,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,(R u6 Z1915 6),(R u20 Z2666 20),Z3317⟩,⟨(R u70 Z1099 70),Z2185,Z2793,Z3596⟩,⟨(R (R (R Z1423 u84 84) u91 91) u96 96),(R u110 (R u106 Z2368 106) 110),Z2906,Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3875,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1491,Z2398,(R u57 Z2929 57)⟩,⟨⟨(R Z601 u5 5),Z4106,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1784,Z2579,(R u110 Z3198 110)⟩,⟨Z911,(R u7 Z1977 7),Z2704,Z3380⟩,⟨Z1163,Z2232,Z2819,Z3697⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4023,(R u1 Z382 1),(R u1 Z382 1)⟩,(R (R Z1581 u91 91) u96 96),Z2425,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u70 Z664 70),Z4132,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1831,Z2625,(R Z3258 u125 125)⟩,⟨Z1013,Z2022,Z2754,Z3472⟩,⟨Z1291,(R u106 Z2261 106),Z2841,Z3760⟩⟩,⟨⟨⟨(R u27 Z480 27),Z4057,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u65 Z1685 65),(R u110 Z2475 110),Z3077⟩,⟨⟨(R u71 Z721 71),Z4148,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1875 u5 5),(R u20 Z2654 20),Z3291⟩,⟨(R Z1055 u69 69),(R u57 Z2078 57),Z2780,Z3566⟩,⟨(R u27 (R u20 Z1377 20) 27),(R u110 Z2306 110),Z2881,Z3801⟩⟩,⟨⟨⟨Z555,Z4088,Z555,Z555⟩,Z1749,(R u121 Z2522 121),(R u57 Z3111 57)⟩,⟨⟨(R u65 Z830 65),Z4164,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u70 Z1938 70),Z2676,Z3321⟩,⟨(R u7 Z1116 7),Z2195,Z2800,Z3613⟩,⟨Z1431,(R u110 (R u106 Z2374 106) 110),Z2910,Z3837⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3879,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R Z1505 u32 32),Z2409,(R u57 Z2948 57)⟩,⟨⟨Z612,Z4110,Z612,Z612⟩,(R Z1795 u67 67),(R (R Z2592 u82 82) u122 122),Z3231⟩,⟨(R (R (R Z945 u67 67) u84 84) u91 91),(R u71 Z1993 71),Z2722,Z3386⟩,⟨Z1193,Z2242,Z2824,Z3719⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4027,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1586 u91 91),Z2433,(R u121 Z3026 121)⟩,⟨⟨Z686,Z4136,Z686,Z686⟩,Z1841,Z2642,(R Z3263 u125 125)⟩,⟨(R Z1027 u5 5),(R Z2033 u8 8),Z2759,Z3486⟩,⟨(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122),Z2266,Z2846,Z3769⟩⟩,⟨⟨⟨(R u27 Z493 27),Z4061,(R u27 Z493 27),(R u27 Z493 27)⟩,(R (R Z1715 u2 2) u42 42),(R u57 Z2490 57),Z3088⟩,⟨⟨(R u71 Z729 71),Z4152,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1886,Z2658,Z3298⟩,⟨(R u6 Z1067 6),(R Z2086 u42 42),Z2784,Z3574⟩,⟨(R u27 (R u20 Z1384 20) 27),(R u110 (R u106 Z2356 106) 110),Z2889,Z3817⟩⟩,⟨⟨⟨Z567,(R (R Z4093 u32 32) u96 96),Z567,Z567⟩,Z1760,(R u121 Z2529 121),(R u57 Z3118 57)⟩,⟨(R u20 Z847 20),(R u110 (R u70 Z1946 70) 110),Z2684,Z3333⟩,⟨(R u7 Z1127 7),Z2215,Z2806,Z3642⟩,⟨Z1453,Z2384,(R u57 Z2916 57),Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398605 ok2398605)
