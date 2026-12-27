import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2478987 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 16912449576) (lf 286739) (lf 286739)) (lf 62125695688745) (lf 16040714443) (lf 62129856946257)) (node (node (lf 1187977) (lf 15301640276) (lf 1187977) (lf 1187977)) (lf 66524816023593) (lf 1794139) (lf 136904768684216)) (node (lf 7969714099905612644488) (lf 140200686117051) (lf 4280131071041755430980) (lf 3211649)) (node (lf 55528357437477) (lf 98531217785703672605851654) (lf 1117024664621465800) (lf 2080903))) (node (node (node (lf 1122437) (lf 102266795671606) (lf 1122437) (lf 1122437)) (lf 31339638464533) (lf 8855378520966094717072) (lf 1085498367919390896)) (node (node (lf 46731190542357) (lf 126458467762266) (lf 46731190542357) (lf 46731190542357)) (lf 1116998273120780440) (lf 16980353181) (lf 70926889361469)) (node (lf 981886983952629915) (lf 1581121) (lf 4353927054535982596166) (lf 1089620)) (node (lf 56628540203047) (lf 3837319128084159971396) (lf 68726792429645) (lf 1187924))) (node (node (node (lf 900799099506311300) (lf 117660227125306) (lf 900799099506311300) (lf 900799099506311300)) (lf 4353710855362368127014) (lf 4353854988144777773078) (lf 8121131093)) (node (node (lf 84022336846697872777953286) (lf 17047535718) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 68723839311925) (lf 140202699579599) (lf 70926621089857)) (node (lf 3468267126628559306774) (lf 869299194305118384) (lf 66527500755045) (lf 1187975)) (node (lf 3837138962656239321096) (lf 8560262138234951729288) (lf 9298240007368016167084) (lf 16912621692))) (node (node (node (lf 647185) (lf 131954281152576) (lf 647185) (lf 647185)) (lf 31339772813353) (lf 66526426882073) (lf 70926621139033)) (node (lf 1253401) (lf 9298023808194401697964) (lf 122060556337312) (lf 3260687)) (node (lf 10805829789) (lf 55531042054213) (lf 66528037642281) (lf 1106004)) (node (lf 8707709976289488486564) (lf 15906480331) (lf 132507192058031) (lf 136349643374616)))) (node (node (node (node (lf 1597573) (lf 105565196386356) (lf 1597573) (lf 1597573)) (lf 132504104607917) (lf 8781650092566125297862) (lf 4722875450107657584688)) (node (node (lf 1204243) (lf 16643981396) (lf 1204243) (lf 1204243)) (lf 101717107974297) (lf 14832853195) (lf 2072763)) (node (lf 7969822190145161560200) (lf 140200686117039) (lf 4280131071041755185188) (lf 1089553)) (node (lf 99517413499043) (lf 127007486189767) (lf 1071986469458493610) (lf 1187880))) (node (node (node (lf 73735) (lf 117659958689846) (lf 73735) (lf 73735)) (lf 4279896855820162596884) (lf 5839151171) (lf 958563)) (node (node (lf 99516339626131) (lf 138553095848026) (lf 99516339626131) (lf 99516339626131)) (lf 279256166205636650) (lf 52232909938719) (lf 563013732344234044)) (node (lf 10537361557) (lf 4722659250934311747616) (lf 131407277777095) (lf 15301910628)) (node (lf 127005875298467) (lf 119310502125765) (lf 132507057873069) (lf 14630920282))) (node (node (node (lf 9887797121271134814212) (lf 128655343566906) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4353710854812276670486) (lf 122609976533143) (lf 8389566517)) (node (node (lf 100615985504407) (lf 17047568490) (lf 100615985504407) (lf 100615985504407)) (lf 103916399665325) (lf 14967087313) (lf 3195139)) (node (lf 14966595743) (lf 869298094524989600) (lf 62129454243913) (lf 1105960)) (node (lf 837765199746654370) (lf 58829979607107) (lf 62129856929895) (lf 98966247473176))) (node (node (node (lf 1695889) (lf 13422461000) (lf 1695889) (lf 1695889)) (lf 35737953558553) (lf 66526426767385) (lf 70926620893241)) (node (lf 3246879176145877778440) (lf 9298023808193998979228) (lf 7181475939) (lf 3227941)) (node (lf 10805813401) (lf 125907840344261) (lf 136904835916005) (lf 15301640199)) (node (lf 11879702699) (lf 14832738501) (lf 131407411994831) (lf 12214255656)))) (node (node (node (node (lf 1335443) (lf 119858847760436) (lf 1335443) (lf 1335443)) (lf 3959857203) (lf 14027448525) (lf 132507192074417)) (node (node (lf 10403111059) (lf 125358687682646) (lf 10403111059) (lf 10403111059)) (lf 136901614297241) (lf 68725718605909) (lf 1925339)) (node (lf 50031738707987) (lf 140200551866551) (lf 130307497435301) (lf 12080685108)) (node (lf 1026915284114751620) (lf 127008023044291) (lf 68726792478821) (lf 12215001142))) (node (node (node (lf 1122439) (lf 128655075131446) (lf 1122439) (lf 1122439)) (lf 101716973625493) (lf 3394597273064513765396) (lf 974931)) (node (node (lf 810733704834072708) (lf 131956697071716) (lf 810733704834072708) (lf 810733704834072708)) (lf 1548349) (lf 14967070879) (lf 17114718431)) (node (lf 12684894365) (lf 106115691421857) (lf 130857454854342) (lf 15704563818)) (node (lf 31338833174565) (lf 119311039013061) (lf 139104396091621) (lf 15436226662))) (node (node (node (lf 1417349) (lf 17047175226) (lf 1417349) (lf 1417349)) (lf 105015642742935) (lf 999917878962077846) (lf 8121147495)) (node (node (lf 118208171532435) (lf 138555109113976) (lf 118208171532435) (lf 118208171532435)) (lf 139100906021021) (lf 14966988961) (lf 3326211)) (node (lf 12819095703) (lf 13624729795) (lf 57731273269289) (lf 12214919222)) (node (lf 1053944579064422562) (lf 981897982156300482) (lf 61030076833871) (lf 109961363914776))) (node (node (node (lf 1433759) (lf 126457259802696) (lf 1433759) (lf 1433759)) (lf 66524279136281) (lf 136903762043081) (lf 4464643554372395663416)) (node (lf 101715631349911) (lf 35738356244511) (lf 6913024067) (lf 3342661)) (node (lf 11208532131) (lf 1026932878649892996) (lf 136904835915977) (lf 15704342535)) (node (lf 11745452199) (lf 6375989319) (lf 140203773452495) (lf 688168)))) (node (node (node (node (lf 1089541) (lf 131953475846196) (lf 1089541) (lf 1089541)) (lf 3691405347) (lf 14027432137) (lf 132506789224625)) (node (node (lf 46730922074131) (lf 136353804124246) (lf 46730922074131) (lf 46730922074131)) (lf 136902151184537) (lf 14832853197) (lf 2072701)) (node (lf 102814874558611) (lf 9371810785588751548590) (lf 129757741613220) (lf 12885426181)) (node (lf 30239724216359) (lf 8486466154191170060422) (lf 62129722662989) (lf 12886089792))) (node (node (node (lf 1122313) (lf 17047142454) (lf 1122313) (lf 1122313)) (lf 101167217803412) (lf 4280059004650550493204) (lf 679987)) (node (node (lf 47830836387863) (lf 128658296356966) (lf 47830836387863) (lf 47830836387863)) (lf 68723570860077) (lf 17114587343) (lf 140203706269886)) (node (lf 14832607389) (lf 106115557171377) (lf 1071984270166769830) (lf 16912523388)) (node (lf 57727112241161) (lf 128107668971721) (lf 139104396091565) (lf 16107315312))) (node (node (node (lf 1679533) (lf 119859653066816) (lf 1679533) (lf 1679533)) (lf 855785096552431766) (lf 66526426882133) (lf 7986798647)) (node (lf 7895918115861830975622) (lf 139101174472877) (lf 14564335777) (lf 3195149)) (node (lf 1318945) (lf 55530236715075) (lf 66527500738633) (lf 12886007872)) (node (lf 15906250925) (lf 5436448837) (lf 132507192090831) (lf 125354526933016))) (node (node (node (lf 139273) (lf 138551887888456) (lf 139273) (lf 139273)) (lf 31339638497305) (lf 14564270233) (lf 16712007896)) (node (lf 119307280490633) (lf 34638576148511) (lf 1876069) (lf 3285391)) (node (lf 1351717) (lf 56630151028807) (lf 136905372803273) (lf 16643981319)) (node (lf 16040452263) (lf 14966989007) (lf 8855513644349823500462) (lf 15435874344))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 2080808) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 62126769446953) (lf 14966972615) (lf 70926084202545)) (node (node (lf 1319057) (lf 15435874388) (lf 1319057) (lf 1319057)) (lf 66524816023577) (lf 423388948615282714) (lf 2089213)) (node (lf 7969822190145161576596) (lf 106115691372719) (lf 4280131071041755430948) (lf 1105925)) (node (lf 55528894308389) (lf 118210990497987) (lf 1117024664621449416) (lf 10200743953))) (node (node (node (lf 1220741) (lf 105565330604086) (lf 1220741) (lf 1220741)) (lf 2213861519564692815892) (lf 5839167571) (lf 1085498367650955440)) (node (node (lf 46732801155093) (lf 128657491050586) (lf 46732801155093) (lf 46732801155093)) (lf 1116998273120764056) (lf 1135028616763637916) (lf 576529479565672540)) (node (lf 981886983818403986) (lf 70922862469153) (lf 4353927054535982596134) (lf 14362386518)) (node (lf 88858040197222780681601030) (lf 3837319124235667931144) (lf 68726792429613) (lf 14362001425))) (node (node (node (lf 237585) (lf 119859250413626) (lf 237585) (lf 237585)) (lf 4353710855362368126998) (lf 4353827965996922093590) (lf 8121131061)) (node (node (lf 87421443301523) (lf 131957099724906) (lf 87421443301523) (lf 87421443301523)) (lf 106115557187765) (lf 140202699579551) (lf 1729453183732678720)) (node (lf 10805829787) (lf 869299194305118368) (lf 57731273498697) (lf 10200743943)) (node (lf 3837174995301750325256) (lf 8560262142083443769480) (lf 9298240007368015970476) (lf 2080785))) (node (node (node (lf 9961593105864873607174) (lf 136352327729216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 31339772813337) (lf 66526426865737) (lf 70926621139001)) (node (lf 48930482233367) (lf 9298023808194401697948) (lf 122060287901856) (lf 3326223)) (node (lf 10805829785) (lf 97926681079912863791333380) (lf 62129453998121) (lf 14362001415)) (node (lf 4228243499) (lf 14027432133) (lf 140203907735759) (lf 138548666662936)))) (node (node (node (node (lf 1204359) (lf 109963242962996) (lf 1204359) (lf 1204359)) (lf 864788446912544912) (lf 1712209) (lf 132507192107217)) (node (node (lf 1812127763) (lf 16912449620) (lf 1812127763) (lf 1812127763)) (lf 136901614297269) (lf 999920078253801626) (lf 2089195)) (node (lf 1269787) (lf 140200686117023) (lf 130307766132933) (lf 1187973)) (node (lf 125906229436579) (lf 127008023060679) (lf 1941613) (lf 12080021521))) (node (node (node (lf 188423) (lf 119858981978166) (lf 188423) (lf 188423)) (lf 4279914871868140847124) (lf 5839151123) (lf 958547)) (node (node (lf 99516339658901) (lf 17047437402) (lf 99516339658901) (lf 99516339658901)) (lf 279256166205636634) (lf 14967070935) (lf 16980484285)) (node (lf 12684861595) (lf 4722659249834531618848) (lf 131407277777063) (lf 15435874309)) (node (lf 127005875364007) (lf 128106595147973) (lf 139104127639781) (lf 15301640209))) (node (node (node (lf 1286289) (lf 131953878499386) (lf 1286289) (lf 1286289)) (lf 105015777091751) (lf 122060287959238) (lf 7852564565)) (node (node (lf 118208171548823) (lf 136355548954736) (lf 118208171548823) (lf 118208171548823)) (lf 103916399665309) (lf 14967087265) (lf 3219847)) (node (lf 10671579287) (lf 4765294659) (lf 62129454243881) (lf 12080021511)) (node (lf 1053937981860438178) (lf 113813212455107) (lf 62129856929871) (lf 100065759117336))) (node (node (node (lf 1302663) (lf 117661166649416) (lf 1302663) (lf 1302663)) (lf 66524816023607) (lf 14564384969) (lf 4722911483303528562776)) (node (lf 3246879176145877762056) (lf 1564735) (lf 6778806339) (lf 3227943)) (node (lf 12953329821) (lf 918844288368394372) (lf 128108608659657) (lf 15301927012)) (node (lf 11879702695) (lf 15906480325) (lf 131407411994799) (lf 12482723880)))) (node (node (node (node (lf 1597587) (lf 125356405981236) (lf 1597587) (lf 1597587)) (lf 3557187619) (lf 14027448521) (lf 132507191877809)) (node (node (lf 84672462880915) (lf 126458199326806) (lf 84672462880915) (lf 84672462880915)) (lf 106115288703129) (lf 68725718605853) (lf 1925307)) (node (lf 87421711769747) (lf 140200551833775) (lf 129757943210180) (lf 12214255621)) (node (lf 1368103) (lf 127008023109831) (lf 68726792478797) (lf 12482723857))) (node (node (node (lf 1237127) (lf 131953610063926) (lf 1237127) (lf 1237127)) (lf 103915996881045) (lf 4280059004650550607892) (lf 974899)) (node (node (lf 810733705035423876) (lf 136354743648356) (lf 810733705035423876) (lf 810733705035423876)) (lf 35738222026805) (lf 14967038159) (lf 17114718399)) (node (lf 14832378013) (lf 106115691389105) (lf 130857454854310) (lf 16107217008)) (node (lf 31339370061863) (lf 128107132035269) (lf 132507057823949) (lf 15704342545))) (node (node (node (lf 1679493) (lf 109964048269376) (lf 1679493) (lf 1679493)) (lf 104465954168998) (lf 122060220711062) (lf 8121147479)) (node (node (lf 118209782145171) (lf 17047683192) (lf 118209782145171) (lf 118209782145171)) (lf 106115557138605) (lf 14832836817) (lf 3350935)) (node (lf 14966579351) (lf 111063963566275) (lf 66528037642341) (lf 12482723847)) (node (lf 11611234469) (lf 1053955576194228418) (lf 61030076833839) (lf 10201235480))) (node (node (node (lf 1695903) (lf 128656283091016) (lf 1695903) (lf 1695903)) (lf 35737953542185) (lf 119311441666201) (lf 4722911483302723125304)) (node (lf 119307817394327) (lf 35738356211759) (lf 6913024035) (lf 3342663)) (node (lf 11476967587) (lf 1630279) (lf 136905372803301) (lf 15704580202)) (node (lf 12819226795) (lf 7449862223) (lf 140203773452463) (lf 14362001448)))) (node (node (node (node (lf 73733) (lf 136351522422836) (lf 73733) (lf 73733)) (lf 3959840803) (lf 132505178579145) (lf 1085498367919587536)) (node (node (lf 46731190509587) (lf 138552827412566) (lf 46731190509587) (lf 46731190509587)) (lf 864792845495992472) (lf 16980353243) (lf 70926889558125)) (node (lf 120407060603027) (lf 9371810785588751548574) (lf 1062977070777794724) (lf 12885991488)) (node (lf 56628003282983) (lf 8486466157489772093574) (lf 62129722662957) (lf 13422362641))) (node (node (node (lf 40134926082057) (lf 105565599039546) (lf 40134926082057) (lf 40134926082057)) (lf 103366241058964) (lf 1761367) (lf 531488534281470002)) (node (node (lf 47832447000599) (lf 131956831289446) (lf 47832447000599) (lf 47832447000599)) (lf 68723570860061) (lf 17114587295) (lf 70926889590897)) (node (lf 8117414157133615939732) (lf 106115557171361) (lf 130857387475110) (lf 2080773)) (node (lf 57727112224777) (lf 8560262142083443769540) (lf 139104127590605) (lf 16643981329))) (node (node (node (lf 918828892453732484) (lf 125357211287616) (lf 918828892453732484) (lf 918828892453732484)) (lf 104465886920854) (lf 48934106603545) (lf 7986667575)) (node (lf 7896026202252887867526) (lf 139101174472861) (lf 122060556402896) (lf 3244301)) (node (lf 35736342749209) (lf 55531042021443) (lf 66527500738601) (lf 13422362631)) (node (lf 12684992677) (lf 7315497029) (lf 132507192090799) (lf 126454038577176))) (node (node (node (lf 270353) (lf 17047289928) (lf 270353) (lf 270353)) (lf 66524279119913) (lf 16711884953) (lf 16712007864)) (node (lf 119309428007061) (lf 106115691405495) (lf 59930430971973) (lf 3252619)) (node (lf 29139809902627) (lf 56630687899719) (lf 1117024664621465828) (lf 16644104312)) (node (lf 16040583343) (lf 16040730831) (lf 9372026984762365821102) (lf 15704342568))))) (node (node (node (node (node (lf 1204357) (lf 100067638165556) (lf 1204357) (lf 1204357)) (lf 106114751783085) (lf 16040714439) (lf 4722875450107926216752)) (node (node (lf 1450129) (lf 15704342612) (lf 1450129) (lf 1450129)) (lf 66524279021593) (lf 414381199000682522) (lf 2072811)) (node (lf 7969822186296669536392) (lf 106115691372703) (lf 3984965149814424109092) (lf 1089543)) (node (lf 55528894341157) (lf 127007083520195) (lf 1925227) (lf 10201735192))) (node (node (node (lf 1351813) (lf 109963377180726) (lf 1351813) (lf 1351813)) (lf 4279914871868140961828) (lf 6107603027) (lf 1085497268139327664)) (node (node (lf 46732801187861) (lf 131956025983066) (lf 46732801187861) (lf 46732801187861)) (lf 1531963) (lf 1826911) (lf 576529479565672508)) (node (lf 6241361941) (lf 2398355985748246003744) (lf 4353900032388126785574) (lf 14630821978)) (node (lf 100617059360931) (lf 3837319128084159971336) (lf 132507057873125) (lf 14362484822))) (node (node (node (lf 368657) (lf 125356808634426) (lf 368657) (lf 368657)) (lf 4353683833214512447510) (lf 122610110881991) (lf 8389566565)) (node (node (lf 100615582834835) (lf 136355146301546) (lf 100615582834835) (lf 100615582834835)) (lf 106115557187757) (lf 9371950412022486253726) (lf 3162371)) (node (lf 10805829783) (lf 869299194305052832) (lf 57731273498665) (lf 10201653272)) (node (lf 3837174995301750308872) (lf 8560262142083443753096) (lf 9298226494919463764140) (lf 2080913))) (node (node (node (lf 1302673) (lf 138551351017536) (lf 1302673) (lf 1302673)) (lf 66524279136309) (lf 48933972287513) (lf 70926621122617)) (node (lf 3246879176145877778452) (lf 9298023808194401632412) (lf 120960776274080) (lf 3277079)) (node (lf 12953329823) (lf 125907571876035) (lf 66527500509225) (lf 14362402902)) (node (lf 4228243495) (lf 14832771277) (lf 140203907735727) (lf 17046896664)))) (node (node (node (node (lf 1335431) (lf 12080283700) (lf 1335431) (lf 1335431)) (lf 1080961229026328720) (lf 62127843434569) (lf 132507192107185)) (node (node (lf 10134659219) (lf 2080852) (lf 10134659219) (lf 10134659219)) (lf 106115288719513) (lf 1810525) (lf 2089179)) (node (lf 50031738724379) (lf 105015911309487) (lf 130307766132901) (lf 10201636888)) (node (lf 125906229502117) (lf 118211393151171) (lf 62129722712165) (lf 12080783412))) (node (node (node (lf 319495) (lf 125356540198966) (lf 319495) (lf 319495)) (lf 103916265447589) (lf 48933972254741) (lf 958515)) (node (node (lf 702645114753925252) (lf 126459138850916) (lf 702645114753925252) (lf 702645114753925252)) (lf 270248416591036442) (lf 14967070927) (lf 16980353213)) (node (lf 14832345243) (lf 106115691421881) (lf 128108608413863) (lf 15436128358)) (node (lf 819750800901554310) (lf 110514274869385) (lf 130307900350669) (lf 15302008932))) (node (node (node (lf 1679505) (lf 136351925076026) (lf 1679505) (lf 1679505)) (lf 105015777091735) (lf 122060287959190) (lf 7852564533)) (node (node (lf 118209782161559) (lf 138554572243056) (lf 118209782161559) (lf 118209782161559)) (lf 139100906021045) (lf 14967054545) (lf 3227907)) (node (lf 12819095707) (lf 13356277955) (lf 66527500755017) (lf 12080701492)) (node (lf 1053944579064430763) (lf 120410416455883) (lf 62129856897103) (lf 102264782405656))) (node (node (node (lf 1433735) (lf 119860189937736) (lf 1433735) (lf 1433735)) (lf 31339772715033) (lf 16711885015) (lf 4722911483303528562744)) (node (lf 88520954929301) (lf 35738356244535) (lf 6778806307) (lf 3309867)) (node (lf 12953329817) (lf 1026930679425286276) (lf 136905372803303) (lf 15435874311)) (node (lf 12819243183) (lf 15906611405) (lf 140203773485263) (lf 12885426216)))) (node (node (node (node (lf 1597603) (lf 126455917625396) (lf 1597603) (lf 1597603)) (lf 3557187603) (lf 132505178595529) (lf 132507057856689)) (node (node (lf 1220629) (lf 128657222615126) (lf 1220629) (lf 1220629)) (lf 136902151184565) (lf 68725718556749) (lf 1794235)) (node (lf 102815008792731) (lf 140200551833759) (lf 129757943210148) (lf 12214902838)) (node (lf 30239321546787) (lf 7896134315035445444742) (lf 68726792478765) (lf 12483436602))) (node (node (node (lf 1368199) (lf 136351656640566) (lf 1368199) (lf 1368199)) (lf 103366442524836) (lf 4280040988602572242964) (lf 811091)) (node (node (lf 1237015) (lf 138553766936676) (lf 1237015) (lf 1237015)) (lf 68723839311931) (lf 17114587351) (lf 17114587327)) (node (lf 12684861589) (lf 106115691389089) (lf 1071984270166769830) (lf 16643981317)) (node (lf 57727649128487) (lf 128107668906181) (lf 132507057823917) (lf 15704662122))) (node (node (node (lf 1417373) (lf 12885590080) (lf 1417373) (lf 1417373)) (lf 104465954168982) (lf 1777753) (lf 8121147447)) (node (node (lf 118209782210711) (lf 17047715964) (lf 118209782210711) (lf 118209782210711)) (lf 106115557138589) (lf 14832836769) (lf 3227913)) (node (lf 14966841503) (lf 1613893) (lf 62129454227529) (lf 12483354682)) (node (lf 11879686309) (lf 1053962173398221003) (lf 132507192090855) (lf 117657945423896))) (node (node (node (lf 1695919) (lf 131954818023496) (lf 1695919) (lf 1695919)) (lf 35737953542169) (lf 136903762043033) (lf 4722911482203211497528)) (node (lf 119309428007063) (lf 35738356211743) (lf 7181459523) (lf 3342673)) (node (lf 11476983971) (lf 47833655337027) (lf 132506789388489) (lf 16107044871)) (node (lf 16040452267) (lf 14027448523) (lf 9372026984762366017742) (lf 14630469672)))) (node (node (node (node (lf 303109) (lf 138550545711156) (lf 303109) (lf 303109)) (lf 3959840787) (lf 16174948557) (lf 1085498367919587504)) (node (node (lf 46732801122323) (lf 17047404630) (lf 46732801122323) (lf 46732801122323)) (lf 1116998273120780468) (lf 14832853149) (lf 70926889492573)) (node (lf 837756402579759250) (lf 9371810785588751483038) (lf 1892455) (lf 13422362629)) (node (lf 56628540153895) (lf 8486466157489704943750) (lf 68727060930637) (lf 13422960712))) (node (node (node (lf 79790579942186610048679940) (lf 109963645616186) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 846777897163456660) (lf 48934106488855) (lf 8389599349)) (node (node (lf 47832446984211) (lf 136354877866086) (lf 47832446984211) (lf 47832446984211)) (lf 35738221977645) (lf 122610245099727) (lf 70926889590849)) (node (lf 6375596055) (lf 106115557105825) (lf 1908841) (lf 2080901)) (node (lf 2066251531580122365960) (lf 7969930299079227113608) (lf 139104127590573) (lf 16644186232))) (node (node (node (lf 253969) (lf 126456722931776) (lf 253969) (lf 253969)) (lf 1515577) (lf 66526426882121) (lf 2039929)) (node (lf 7896026205551489900678) (lf 139100905971885) (lf 999920078052524192) (lf 3211535)) (node (lf 35736342732825) (lf 46734412161093) (lf 57731139051561) (lf 13422878792)) (node (lf 15906218149) (lf 13758980293) (lf 140203907735783) (lf 128653061865496))) (node (node (node (lf 401425) (lf 14362001492) (lf 401425) (lf 401425)) (lf 66524279119897) (lf 136903761928345) (lf 16711876792)) (node (lf 119309428072601) (lf 106115691405487) (lf 57731139018789) (lf 3187075)) (node (lf 55528088969251) (lf 56630687883331) (lf 1080992019110461640) (lf 16912539772)) (node (lf 8781505959783715651750) (lf 13893198023) (lf 9372022478413690945710) (lf 16107044904))))) (node (node (node (node (node (lf 1335429) (lf 102266661453876) (lf 1335429) (lf 1335429)) (lf 132504104607919) (lf 16040845519) (lf 4169459615997977296944)) (node (node (lf 1712273) (lf 16107044948) (lf 1712273) (lf 1712273)) (lf 106115288719541) (lf 14967087323) (lf 2072795)) (node (lf 7969822190145161576584) (lf 140200686117047) (lf 4280113054993776934948) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 118211393167559) (lf 61030211084331) (lf 327697))) (node (node (node (lf 1613957) (lf 12214501430) (lf 1613957) (lf 1613957)) (lf 4279914871868140961812) (lf 6107619411) (lf 974965)) (node (node (lf 99516071190675) (lf 136354072559706) (lf 99516071190675) (lf 99516071190675)) (lf 33539064487963) (lf 52232909938767) (lf 576529479565541436)) (node (lf 10805813403) (lf 4722659250934311747632) (lf 4353927054535982366758) (lf 15301640197)) (node (lf 127005338427555) (lf 114912455614661) (lf 132507057873101) (lf 14630469649))) (node (node (node (lf 630801) (lf 126456320278586) (lf 630801) (lf 630801)) (lf 4353710855362368028694) (lf 122610110881943) (lf 8389566549)) (node (node (lf 118207768879251) (lf 138554169589866) (lf 118207768879251) (lf 118207768879251)) (lf 106115557187741) (lf 14967087321) (lf 3187075)) (node (lf 12819112095) (lf 869299194036617376) (lf 66528037642343) (lf 327687)) (node (lf 10994736874783114616866) (lf 58829979623499) (lf 1957999) (lf 10200875032))) (node (node (node (lf 1433745) (lf 17047224384) (lf 1433745) (lf 1433745)) (lf 35737953558569) (lf 66526426865689) (lf 70926621024313)) (node (lf 3246879172297385738248) (lf 9298010295745849426076) (lf 6913040483) (lf 3277089)) (node (lf 106113677893785) (lf 125907840311491) (lf 132506789404901) (lf 14630838362)) (node (lf 7449468967) (lf 15906513101) (lf 140203773485287) (lf 12080021544)))) (node (node (node (node (lf 1597575) (lf 117659824472116) (lf 1597575) (lf 1597575)) (lf 3691421747) (lf 12396716465226540220432) (lf 132507192074449)) (node (node (lf 10403094675) (lf 119861129461846) (lf 10403094675) (lf 10403094675)) (lf 136902151184567) (lf 51133398294605) (lf 2089147)) (node (lf 50031738740763) (lf 105015911309471) (lf 128108474179749) (lf 1089576)) (node (lf 810742502000967812) (lf 127007486173379) (lf 68727060930667) (lf 12214255633))) (node (node (node (lf 581639) (lf 126456051843126) (lf 581639) (lf 581639)) (lf 103916265447573) (lf 4280059004650550607940) (lf 974947)) (node (node (lf 810731505810817156) (lf 128658162139236) (lf 810731505810817156) (lf 810731505810817156)) (lf 855787295844155546) (lf 17114587355) (lf 139104060407996)) (node (lf 10805813397) (lf 106115691421873) (lf 131407143297191) (lf 15704342533)) (node (lf 1035923583015338118) (lf 128107132035271) (lf 130307900350637) (lf 15435874321))) (node (node (node (lf 1286277) (lf 138550948364346) (lf 1286277) (lf 1286277)) (lf 101717107859607) (lf 118761685827734) (lf 7852433461)) (node (node (lf 100615985488019) (lf 17047617648) (lf 100615985488019) (lf 100615985488019)) (lf 139100906021037) (lf 14967054497) (lf 3293443)) (node (lf 14966579355) (lf 13624713411) (lf 66527500754985) (lf 12214255623)) (node (lf 1053944578930204834) (lf 120410416439491) (lf 62129856897071) (lf 105563317338136))) (node (node (node (lf 1695879) (lf 125357748158536) (lf 1695879) (lf 1695879)) (lf 66524279136297) (lf 14564384921) (lf 4722911483303528431672)) (node (lf 119307280507029) (lf 35738356244527) (lf 7181492323) (lf 3350935)) (node (lf 7084274890716363292816) (lf 1026932878448541828) (lf 132506789404873) (lf 15436144742)) (node (lf 16040468655) (lf 8707854109071898132676) (lf 140203773485231) (lf 13422362664)))) (node (node (node (node (lf 873787397950718084) (lf 128654940913716) (lf 873787397950718084) (lf 873787397950718084)) (lf 3959873587) (lf 16174948559) (lf 132507057660081)) (node (node (lf 29138736029715) (lf 131955757547606) (lf 29138736029715) (lf 29138736029715)) (lf 136901614280857) (lf 68725718556701) (lf 1144052859522465978)) (node (lf 120407194837147) (lf 7084410014100092207262) (lf 127558718357668) (lf 12483338298)) (node (lf 56627600613411) (lf 8486430125394151096454) (lf 68727060930661) (lf 12885426193))) (node (node (node (lf 1630343) (lf 138550679928886) (lf 1630343) (lf 1630343)) (lf 103366442524820) (lf 4280059003001081724948) (lf 811059)) (node (node (lf 47830433718291) (lf 17047519332) (lf 47830433718291) (lf 47830433718291)) (lf 68723570860085) (lf 14967038111) (lf 140203773386943)) (node (lf 14832345237) (lf 106115691323553) (lf 127558852591782) (lf 16644087928)) (node (lf 57728185999399) (lf 128106595131529) (lf 139104396091597) (lf 16107044881))) (node (node (node (lf 1679517) (lf 117660629778496) (lf 1679517) (lf 1679517)) (lf 101167352037526) (lf 48934106603593) (lf 7986798679)) (node (lf 6715326495144419672198) (lf 139101174472885) (lf 14832771233) (lf 3178765)) (node (lf 8191210140627843104918) (lf 46734143692867) (lf 62129454227497) (lf 12885426183)) (node (lf 12685025453) (lf 1679437) (lf 140203907735787) (lf 119856968712216))) (node (node (node (lf 927837191354318982) (lf 136352864600136) (lf 927837191354318982) (lf 927837191354318982)) (lf 66524816023605) (lf 16711885001) (lf 136904835801273)) (node (lf 119307817394325) (lf 34638576148527) (lf 7181459491) (lf 3318163)) (node (lf 93469629776035) (lf 47834058006599) (lf 136904835899593) (lf 16107233392)) (node (lf 12819226791) (lf 14027448519) (lf 9372026984762366017710) (lf 15301640232)))) (node (node (node (node (lf 565253) (lf 17047126068) (lf 565253) (lf 565253)) (lf 1482805) (lf 16174948553) (lf 8892402629997261095088)) (node (node (lf 29139004497941) (lf 125358956118106) (lf 29139004497941) (lf 29139004497941)) (lf 1116994424628740248) (lf 16980353229) (lf 70926889492541)) (node (lf 981871590655615122) (lf 9371806279240076607646) (lf 61029808365607) (lf 13422862408)) (node (lf 56628540137507) (lf 1646665) (lf 68727060930605) (lf 688145))) (node (node (node (lf 684626317392527492) (lf 12482936890) (lf 684626317392527492) (lf 684626317392527492)) (lf 1499191) (lf 4353854988144777773126) (lf 8121131109)) (node (node (lf 47832447049751) (lf 138553901154406) (lf 47832447049751) (lf 47832447049751)) (lf 35738221977629) (lf 122610245099679) (lf 70926889525313)) (node (lf 6375858207) (lf 7121298999747529801888) (lf 62129454243941) (lf 1105937)) (node (lf 3837174995301750325284) (lf 8560226109437932765320) (lf 9298240007368016167116) (lf 16912449553))) (node (node (node (lf 385041) (lf 128655746220096) (lf 385041) (lf 385041)) (lf 35737953558581) (lf 48934106505241) (lf 70926621139049)) (node (lf 7896026205551422750854) (lf 139100905971869) (lf 122060556402848) (lf 3244303)) (node (lf 10625612834976808796176) (lf 55530505183301) (lf 66528037642313) (lf 688135)) (node (lf 15906349229) (lf 14832738507) (lf 132507192058063) (lf 131951596797976))) (node (node (node (lf 663569) (lf 14630469716) (lf 663569) (lf 663569)) (lf 35737953443865) (lf 1117012018962432152) (lf 136904768684216)) (node (lf 6789122479188201341064) (lf 106115691405471) (lf 59930162274341) (lf 3219847)) (node (lf 29140078370853) (lf 56630687948871) (lf 1117020816129425608) (lf 2080775)) (node (lf 1450033) (lf 14966972619) (lf 1974385) (lf 16643981352))))))
set_option maxRecDepth 524288 in
private def p2478987 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37606e84b50f8928fe0c18506947b11d44c94a3b814608a251cc20f0c7528de232842e946b192c519c183044928c61018326945f0d842824a2d8a9e1e22515c0cd14530a340834a258c82287623386709437025421b46c78c82119c36349d78cae275a50bc42314211ade1aa842e898f195c21189d681bb1e843d284c701ba287435b87bd0f32190422c8a1b12ba1af43e28a170f81286e041808104ba0a0c0838784942f194c04380850ce2257429e86c10f72188c31285dd0b621ec42a087ac8d6f1e843d28a1d0f7a1164329864101ba1234026804b142e1e143e284af13aa128c3388a250a7a021c042808305ae0d1435b87890c46286a4eac0850106097413889d4942f116432080830102285a50eca1d0cf928964ec878c944724343c84a1d81ba1e943d084a5091a020c040825d143a1e34511878502020a4404a87910f12083c33c87a10c9e1e9451287ad144f060c1144a258aee1e7422b8a049447287450a878c9443060c111490d8cb6243250ec42312e2287414b87910f0a02ec22d8440943306743a0c2030385037605a87a10f4a108c2528a190f42123425280dd0f1a193c3d287410f0a116c4ec47418f1a020c040804b0e161d040628291016204223a0c0b50f4a020c04080650e821e4406f865b041e0234084825d05321e6412182ed0f8a1a3c3ca40dd8106020403287411442288c3de897101ba0a5c0844a23816a287c3d24a21816a1e940328741011a037c4b887bd143f116421186530881285e50b8100943b194c32d87bd05161e4250dc5610f71285622d8a1494331ef432984590881285e04a8a04942b193c4ec4a1384061812508c361085d283e2c88502941b108c2174a0b89d228262c68502940f0d5421a4a05884610ca501c5530ce52806211863a93ff06a429d49fd835214da4fdc48d0865241631f890493f3108c1b0843493ef085c12149f5851608d24f9c63f0ca2150433549f18d061f124f7c287069127b6142867286bf0d7c28049eb8d0e13124f4c5910d49279e0ce852493cb15b433d49398ada24e237fc0bb01d11b2637f86c88db31b6403149e386e6110a4f0c20f04852566051895893bf194433849dd84ee084415989029273021c04289388daf1b5c02449db856e1a9a4ecc423014610ca363c2830cdd1b1636386c493af0dec21f49d58f22274e183834693a30b0435e86a6939f028c11349cd8b1e1a8a4e5c3610a011b7606686dc939318cc31380a3030609e4114497f8b221402171c34f07ba0dba170c2e300aa0b8216dc41d12fd0b6616d82d8938f0f9c1f18512938b17840d3853293430e4c4d049c387da016c25085c493830fa41b549bf872226f429884530bc2177c06a8076937b00541c885310a6e17840d649bb88da22424dcc3e906dd26c64d889b90fde155c43749b98ac615543fb49b78bc2188a4dac87b0aba22da4d8c9b1116126ce28b8728936321d42ae87fc935f26bc438855d0ff126be2a185450fdd26b618485e50d7126ae23c84e293530b5c11b49a7871214c24d2c56f0a65268e259838708a126862ef8530933f1154339499d8ca619b24cdc5650ce5266639785910e4d265e2ad866c932b15843364993852e19f24c8c2970cf5263e23a867e931b0564075498b84fa2582371c2c304691b4e03186d30dc524b6324892c9313097433e4987869a0e5a4c2c5b300b5260e2a7866c93030a3c33e497f8b6618924b5c5b712d525f6183894c92f70dec284c4e70a49141628286290a1125e617d825492ef080c0e24975871614c24b9c1f700ed25c6145867c92df0a5433e496d895611324b5c5b900b525a62bc867892cf0e2c2284965842e090221cc6550d7a258a218c4310c5610e24b1c63d0cdd2586321866e92bf0b5c143834292bb194c337495b8bc6105c3104959884610d24abc28b04a9255615a86a692a716f402d495182e6072a4a7c39108a525361438254929712d422642d985b2016a4a4c63f0ce1251e31f850686f30de429046eb8df61baa4a2c28f0cf508ae32782288447088c316822a87e715a433c437f86fe10fc1f9852092870a5433d494188da19e249fc6410ce124f632b8427094e0dfc21f493b8ad614da49cc5dd0c4524de23584b509c524d61458256926711b4498c56d0cf124be3218670925b084415b82249257083c13082289253192c1b08506924f139c281492588f619f2491c4250c75248628b851507d616d402d491f8a2e14541f5836a9237101448d491d8c8219aa48dc1fb00ed24660ce8522922f163428041a1833e068447cc8f900052456135866c9227025421949118176090a487c19d0481243605d84409217063c28c46dd88e6113a36cc6dd0d97012436586d89213172429146c58d8a000a483c09d014a1bf600180490d8a1bf436b49058aa6140a481c643044924062a3866a91ff165c16086a491fb0e2c22548fb8cae148247cc0630d921bfc36e48f78dba018a085c10b012a024a33ac2170c7519ce33a86270ce523d6066844e91e7151c478c6510cd923be31f85530cd923b6320866e91d7190442a48e9902a151c40c48e784ee208a472c8df1046238e14087e891c3220c2a3888691bf09bc13587ec91bb236c41182771009236e132826b1011236646c88b3117a14fc46548d991b222b42a388b091b315042a988ba91af19ac31f86411101) (ReplayFast.packedGroup 6 0xf400186f096970a6433e4b49852219ea5a3c19303852d1644a85e711252d0e5a1828104ee1f9a5a1c7ed04f620225a0cb4104de09ec4024b418fce09943f44b3f84f619ba3bec2b30ef92cf626084c3001d2cee1fc840307852ce617682b5064d2cde59b87e9050a1f2a59bc27104de1f1a59ac8310b2220b2599c8b70ab6200a598c1f503f205da597c1a70a752cb62b78530965700dc019844e9653117c4864b2788060e72591cb23164b23242c888b69647232458f88b692ff2a644bf4b218e161bdc58fc4e90a012c5658a88c30b2222c24f3c8b71006230441c84e70cb2279a58ec025004608e258dc15301b12c660a980de8103155c2b088b2807f020401f4b17962e1fa413487c6962f09fc13387ca962b163c2cb88ae96271f5c05d882a959f034c12a4ab780ae047253fc037006a14ea4cec5611339295e3e48291100924b60c1892c946720b414887d891ff08e411b81db03211e062b8867e8efb08441398a328ef70bb413383268eef15dc33f47738cb21dbe10b82ed04ce243a3b5c181124d1d9e3258ace8ecb1aec52b47618c962ada3aec64714fd1d6622b84c68eab1afc47f40178e66005a3a8c7230ec91d3639087608e931c6c3ac47458e2a1d4239cc7390eb91cfe39b87548e4b1cf43a6470b8e621d22383c71f0e891c0e388873e8df71c3438146f98e5a1bea37bc7290df11bbe38786f68dd31c5c37746e18e4a1ba203bc70b00ed1b6e38486e080630084018404180321b6a01fc021008100a6010803e803701e4014801a80ef1c1c03b400f801e01da006c00d00ed002e0058076802f1ddc00b47658eca005a3b0c761002d1d663ac80168ea31d4400b475d8efa005a3aac77b002d1d363c080168e931dcc00b47458eba005a39fc74d002d1c0e3a280168df71dbc00b46f98ed6005a37bc749002d1bbe3aa80168dd31d9c00b46e18e7e005a036c06d002d01ae0358016806f00dc00b4035806a005a018c031002d1b6e381801680df01bc00b40338066005a001c6ef00051b3e37b86ce80c71be403146cd8df61b3236ac6fb0dd11b4637d86d480c71b8403140498db60122001c6d100051b3e36780028d9b1b340014acf89d2248a55bc543156d26fe00789be937b003c4de437f8cae0dfa0d0c02d03412b3601b8acc94ff152453f48ef8d7623ba512c27d144923fe32288fe9597196c56749d18c9227424f4c64513d12b0601b8aca94830a3456049db8c92276a1c0c5451481057e03d815e830f00740c341a3805a068a1b1c02f070100f600f83628037006c01e440f80fe103a4c3c037130d270601389c09373009c4dc439d806e0e721cac03707290e6601b8398873700dc1cd4397806e0e5a1b6c02706d9010601880408843021c21040af804602ba056c023015902c601180b0841b0214106420b810a082a0b7c08302dd00fe018803e923700dc48d40d78066035a06cc03301b1036e01980da835b00d40d640df8066037a1b5c02706d502ce01180b2835f00d40d7436f804e0dba1b8c02706e106460128190831f00940c743d387ba0f4a171c02705c514e61238243032618e44f185389623118448642e980b20ba2587c42715792c362a9866a96170e4c29d4b0989c2136c0b6847e960f05ac1a44b058c3a0fec3124b03869a14da580c12706852bfe1b4851a95fb109c43e4afb883a138257cc5a70b52016a57bc4b90d71291e1bd8a4695eb109c21f4af38b1e1a92578c61d07ce188a574c20f0cb602ec5744aef88da19f2576c4750cf92bae0b583448d931b240014ae984c60912573c47d0cfd2b9629b819304892b8e1f383bc95c3163c4424adf8966112a56ec42710fd2b6e20f8622930b0da428945c18b6a26122dfc5bf00b2170256cc55714252b5e41c865b11392b56410865b10812b4e329865510512b460d4825a863718ac3138ace86330c6c0388318959f02ec22f8442959b0e541fb84050c3d2b2e187891a95930abc34981f503952b1e24f84a100b52b160aa831c958708e411a813501592b0618280c904a92afe346869510a12af632c8abb89de18ea55cc849056a217a48fc91f004e145a55bc4e713952ad627785229567085c558c2ed04812abe325842e955b085c555c659121d2aa61b0803b07452a9e2128a6e92e700d44b94aa58cb218ea551c47112d12a862b9851a953f08441078820953b193c32688809537109c31d4a9989ce13a445c4a978cb619d254ac1830a050f4e1a783d2952700ec04a80e68dcb116448e40c180c6030437086f90dc92a461088224951f02d42214a8d8622096a545c57312852a2635f8954949b191c5264a878c96272a542c6470d452a0e2c886a2947f139c2a28a3e80971f14346804a95030acc51a4a7f89ce29f62cb89ca94f715a42994a7988d219ca53bc091089929d6043808309c529ce2af8a7188c62472537c64b142129b6108822694d715d43124a6989d2140a36fc6df00c5299e1bd84428097012c3e24a658a7a19c2531c5670a2501364ea879880971a0c025804d0945298622a867094bf177452ec3070d71296e4eb87b094b3109c2204a578c7a273252ac1790a05294e0428083060e0a3c1a3443984d610e2528c2b70d51293e2ee85d70f6213bc3da4a4d8b2e1a8a525c2c10c921a9a524c5c9148f13bc2904a45841e0892521c19d037d29063268183124d)) (q (ReplayFast.packedGroup 6 0x303203bc0db0d6a01da196c239065a08ea03bc7150012001c00280db17ea1cfc2528023004a1a3437080770e2208e414986fb096a1c8c2138b1080ef1a3c028804f0d06087c1738005000e002439c87150d1a1b84345873101b62fd439f84a5097212d425d80770e461c842488c3d0e1a05b41a282070ec92fd600280070012129425a8c790e461bec61e874c81b7036c38a8009000e00145fa8c7b8d061ce25fac007000a00245fa870318fe31ec39084910d1a1b8263fc26504c61cdc63c870c98f71a6435c8309061601dc1808717000e00140048bf50e06083c02780530d161a343988c7f0e7e31ec386816d09460024003800509c2105c3b2c765002d31ee1078c7a922324443914c7f800a002400383010e2e31e463d86fa98fb0cd426f4c7b81ea1c8263cc299124902fe05f844097eb008c012823904760cb435c49198a7a009c0128553136517b622c874c8247155c5fa40f58146304a06dc68d009e001434781230d621a0c2f6830b00e6014c0b281571232036c25184e109be11e407a84210c260d1a48cc0050012001c346868b0e621a0c39c86b1009e009c02980250e42128c27084df08da11ac39f871f0842177430586f90a3213bc2a687290b222a1a2f6c715123217b263bc64f0e9931b635d8c6b8c7a19b2631c65904de265248cc009000a001c2f986f90bde1cc42f28051004e014c01286830b8614643948c6b18d917b638a80770bc610141fd85f10bda00240038005002e1be463189190e61318e01380210012001c002853d0a92318a48cc009000a001c37c84ef0b8e2462638c659033a31c41204c7585ae08ea639c4630e4124660048005000e1be432c891898e309741308c6f963a1c4248cc9190ddd31b632c84ef0012001c00286830d1e1ce438b86450ce931ae0048007000a1a3437084250e9931a63208a0498cf119c3a64c658e42190433640e382b202d4011802108aa038c080870c98c70efc3834a698ab629a2630c5d5176129a6321818314d1317e2ad870e98bb09ec3874c5b8c86265a62cc1590651315e24686a698ab17942f1807698a711b44b74c518a62313e29b85e10359313632c82409897080c35f8b38989313ac27686c48457060c1154c47833a19642914c4588da2602215c023004210aa620cc410df5310e38f836117c930e62b98c390e511dee101877a988309e43874c3f8146193c1134c3386f613bc6194c3d8846116c4864c3b8a86139c47dc37b11f530e60048007000a28d43774c3784d230d632d89109867172447d46cd8b5e16b402d40bd833a13c412280bd0d9930c632b84429857195c6154c2f8af20f12616c37b15950b7e16e82df00b530ae1bd8c298aa214925f2c42308b62f92613c41f078530961a6839c9847107c2724c218582089260fc183100530762ab8b1e97eb19345fa4c1b8a06306631b8224982f05240b74c158516094a609c64f056e089a214c2930dc50dd60a580d6827f0fc409f88f683cb090c0f2824486b310a41ba8442812f025c10a8226813f0b0413a86450446089404f80970c6e084c28185070b42168c1ac86fc921313bc4844c118a1a143c1f74c0f801a003c0194c0d82da0422605c46910d130262ea8532980f100c4c34c0588d2117c44c49f98e4627e438f4c03883a1392600c20906892ffe104862097fb154c3fb498b88ce262a5fdc0a301cd2fe613a89ce97ef108c3f8443f88be10fa5fac183141527e605189f8971f11dc5c74bf3896e12cc5c44bf18106021c02584e092a716ec4a94bef972a060c3d54bed82da0a341a14a758b560094013851881bb29d4041808701ba1392515c16d08de28aa5f5c02f0056110a48bc4e9122d2fa613d827310c52f9e22c888697cb028c21a48fd88d623f221fc37b0a4218d421f4be3833a25925f0c37b07412f7e212842e97bb11f43bb4bdb86aa0e8a5ecc5150a3215dc1b54bd784f2273a5eac429087d1e0623e878096b30acc5ac4bd38b4a144a5e8c5670b6214525e7c8c509d222ca5e6c0b504852f2e0d5853a9793069412949758ad625d25e3c78d0016003c0068702978b139c2a28506978700343774bc1801a1cfa5dfc0b501d12ef62cb8926977715cc4a2442b819a0412045c42b011611025dcc47516e92ede2748816976b02840754bb386c20e8a5d8c56f12e92ebe27684eb0d912eb61aa8516975705d40e44ba986d614625d3c47d171d2e96211889c9747219c176883897430acc1134a27944e22da5cfc475169d2e760668b9897372e5c0d48453097a2e225ccc4730716113a5cbc1a907262e225cac07900fa07125c9c4710f512e462748894971f15dc33c4aed85322bb25c6c47d0f512e2e21184409713003c0058034970f00ec0e14b858ace14525c1c5d50a612e062b4851696ff15744944b7d90b615a442e4b7b968219b25bcc7af0eda1b625bbc56510dd2dd6066844c832f066c0cb88f896e705e44ee4b718a2e144c0ee818e96df0a345b6c0cd04a92dae41c877310cd2da6429828f10492d9e11382b10d5d2d961aa81790a2d2d8e0d68b61802a2d7e0b8891e96bb108c21f4b5b921a1f925acc20304e60c9a5abc2990d01243e130890e96ab10141ca4b538ad214c25a8c67d051e0a443e74b4f852219f2088c1110df92d3613c8a908f5315c433c46f189d218ea01ec7a9001e002c00686e08007) (ReplayFast.packedGroup 6 0x2572012c0270012001c002802500a61cc439f8ca30e721aec399829d0012001c00287310e7e014c65187390d7a1d2437782cd18fe1c5431e89df0df11cc66518009000e00143988017170201dc02987390d7e1d2439e828f13022494183846d04a609540d7807101b11cc6013802518e1014e013802513661cdc02987310e6616c4550473193661cdc5c3867b004a009c5c3851b0b16014c53a87310012001400389b30e6e2e0437c85c900ee0a3c3778bfb0e352e1e4d987371702014c53a87310012001400386f90b9201dc01380250a7a1bbc5c3828f0e36080c302858b0a312e1e00389b30e6e2e045c38c65000a01dc12b81510cfa11b423d80d898cb07dc0d74b81804e00945c04b8798e61c6c0298a750e62009c0128b870a36162c0048005000e1be42e486ef17f7080c2a58604970f002400280070df231cc4d987370aee1bbc38d8007000a0024632870304e61c7c29e8077170e094c12d8291016a1bec01d872108ca2fea5c3c007000a0024632870304e6080c03b819319120a445c34c8980ee095405a867d08aa3224391837b1862108c3904c89800e00140048c650e0609cc03b8b9f170f2e1c37d4c7380ee26cc39b8007000a0a3c12982550cfa19ec2b481af00e207ac1a380f308da0362029c73d13661cdc013802500a61ccc638c5730a2d014e2ff8027004a014c28c4c6783f206ba632c07700460094590c28b0471014e02880530d16170a4d9c9b30e5a009401385170ad61c7c0048007000a1bbc63f82cd18e619ca4d9c009000e001437782cd18fe19446324911835e096a38ac009000e001438a85ed0e451c5622a80770e42119c386828d085514e603b8023004a0a1c11c42cd84ba09ec6374247860e1cf2071cc670df501de3878009000a001c4888729048e1cfc0718455191231fc03b8672853b159c28b40778012001c00282470e7e0a7438889110e5214e43998c9900ee1c6c38a80250d7a1ce416685b10e2e2e1410b8c7092231c540048007000a091c39f865501c61154644863f12221c3423c89b30ce1244638a8005000e0024123873f164218fc32a80e308aa3224488871f0ab219c2488c247053a1c4403b8715000a001c004873f0e361af439c82cd0e2e085c64c865501c632242358910964300240038005048e1cfc31f87150caa038c22a8c890cdd24661ab86fc8a7300240038005048e1cfc03b871b0d82038c22a8c89123219ca123cc990012001c00280e30a7200240038005053a1c44011802504720a5c37d8c890e2a196c05d824300ee1c6c0048007000a0a743888023004a1bbc1238017040608ec1588c890e2a085c37482cd0e721afc19342478e7a01dc38d87150012001c0028c9f0012001400380e3048e14e62368750848f002400280070a721be438a8659053a1c44011802504721bbc0ce8c89052e1bec05d82468a731c5464480e308aa008c012829d0e2208e433b85dd16421c8c0048005000e0a5c37d80bb1942196c29c4b2188da038e07186270e2a195439b86590e5a1cf43908009000e001433c89310f520fcc345853d002e1c7c394873106c2163459040e38e2a0024003800501c6085c64b42cd80460094166823a81c7002400380051926038a64cc0050012001c649c71500ee326438d40e3991201dc38d87150012001c00280e319261cdc3778ca30e721afc399893118e331c437c4c939912038c03b8c9299130a74388825d16390ca632381b589221a9a071c7150482038c644873681c71c541218241053a1c4403b871b0046009411d82b106520c9c07181b50ce5325621284910865322614e871100ee1c6c38a80230012001c002802504760ac43778327033a080c39689310e652f3605a8c94853b32243868715041e01dc38d825f0012001c002829d0ea211bc651873905822f3435e86bf0e6e1ccc64e8720979b013c651873d000a0024003829d0ea212d4644870d194211bc38a8053194a2f3432a87370d1a249425180f109bd3296644870d000a0024003829d0ea21cf462cc4b508de11325e6c715041e01dc38d825f000a001c0048ca30e723224386829d0ea22f34160846f0046008462c4ca38d061cf214ec73d0d061cf40048007000a1ce414e8ca180ee1c6c38a8009000e001464fc2ed16331a3c374429d80ee1c6c160829d19121c3423d87210e2a083c12f8b190d7e1ccc64ecc390cf12c6603b871b05820a740028c890e1a10ec23d871504be008c010832902b2040458c8a4b091a137a62ccc590201326e2488a4a853b1c8438a865b19121c3403b871b04be002400380050e7e116414e8479125e26ce38f8027004a14f42ac89b2836b06d43874c9582b2040214ec21f00ee3224386843b053a325264cc2ed192f1ba4347873c992b008c0108005020a04240a280de99271c6c0048007000a324635e8c8f98f61cf2646c6bd1315322e1608649139d322638a820f00ee1c6c12f8b110c9e028c11380770e360024003800505820acc39c86890dd1310e2bc8c42990f1a2439c4c85814608aa574c19d15d1303623d8c0c990715e43404c81835a14ea63fc027004a14f428b4c43804e008420f846b078913f63218435045213f44974c3d842e30d2606c2990ec92fd60048007000a11b423d84770e46310c37d4b118012001c002874c80ef01dc39e47658046008460640db88f6))) (q (q (ReplayFast.packedGroup 6 0x8d2563c287046d2b0e15a88209563095c6328254954304dc4e08a7f802602b24fcc239046a04d44fc4a75846a0b2616482cb00b5297e11c82350a2a145c09a83eb13f3077c02d49c3852e00a24d9c1fb063e01cc2fd496b8d7e18124a9c45f13ad249e2c689ca92430fb409c805a9223122c34a8143024e0472485c463125d0d7e32285a106bd23c610483408ed71e44006800b001e1d123b2c8d50e7f1af4433473d90ca213c55888368e6f007c00e85048e67054406b46fb8f0a0034007800b0df50906107825f04811cc63148c188e5b172440b47298e46196c1208243033a02ec3ed472391262ab4420434b876a270216fc34b17a9001600282de8e4300145f9471f800a303a38dc00512a51b3600286cc8e2f00145cb4711800a2e22387c005173501b6002806c80d700140354033800a00ca037c00500dd00d600280348e1b00145954037800a00da384c00514fd170600285c08e0b00145634703800a2be237ec005158514e600289c2885700144b542d9800a0b621f8c0051241091e002890a80b7001402d41818a9230ca0bec12b0239038e0e881e081c31a0c3924077825e08da028c1910475013e20f856f077d009622183f108810086493876b0041008e0c0802182fa1bf2002c0050e7900662bc82bc800b1a0c002400984ba19c2003c47b169d00160118009000e001439c804f0e361af439b801908ee1c84070871e803300943948007000a00240118739009e1c6c35e873700ee014414587030dde060c14886fb0e121c1400c80210e3e157404f40e18012001c002807700461ce4027871b0d7a1cdc02886ef05161c0c14886fb04ba00943948027814608aa010c023000a001c0048739009e1c6c35e87370d7e1ccc0138021057d014600280070012013c38d8b1d0e061cc400380050012008c39c804f0e361af439b8b1d0e061cf4347871704220b0439086bf0e660094394864518722fd4340404f8e7a01dc1838005000e002407080e3004a1ca429c8703048e1cfc329804f04ba1bbc2ad892e809f01dc18380e108760144027800504aa1a3c173834317da051406c424781c210ec03b828f181a25141298aa104a903860048007000a1d440038005001201dc123801708561cdc236898101c21c6a215c0230012001c00286bb191d0f6e06a8254848f1cf40038009000a091c3a48077096a0c1c1ed891118aa1ae21edc00700120014123874900ee12d452f424780ee008c01287290012001c0028ca30e721af439b873d08da1c844b8870305821bbc1398a350427084458c40e3804601dc0048007000a1154071870d04261cfc123875108560a34648871a848f00240038005042617b439f421381c61c3422a8b4f00ed038e22a80770012001c002872108b6119423387510e0e1cdc62180e113021d22070c009000e001400b80230d7e323a011c0770012001c00280e100461c44109828b0512038c39f421398de008e070845500460974109870d0eca26ca109c2130e460024003800508b61d32109cc5d0e6e09740048007000a29d4620402381c2115403b8027004600840048007000a2c44109873f08c6119c22c87070e1a1d440668101048e1cb41c5845109a20ef2123c0250e520024003800504261cfc377855b0c9a23c2109c70f01c2115433e80250e52060c588864d01c201dc0048007000a0a4414786fb0e36119422d80a30e0e1d445c586f90a8a084c5e240e1804a1ca403b8009000e001412389f901c21c3414883da81c301dc4fc8247004a1ca40048007000a0384388828b07b503860028009000e03843a646398c161382070c0250e5227e412380770012001c00280e10e920a3c1edc73f0dde156c33940e1848e028c38783db004a1ca432680e1086908ae2ae822a87b7009439481830c9a18e411440e1804a1ca419089f9043e038415183db0e5a0024003800506c21c1c63fc57105792e2e2b8802700420e2c23883c0857b11dc33c4213804a1ca415e89270446084c11442bd857a06141114aa9817212a45c549f38a8a0dec55442bf883e30ba109c2bf04251df6326877c87b7002400380050dde0f6c38b8c7f0e3627cc01287290c9a321a4f9c9f30e21321e012877d0e510f6e0028009000e27cc1ed870293e70014004800713f200943948077051627ca1edc009000e00143778c7f0e3627e412380250e5201dc0c18c8905221bec39080a304460b046434213804a1ca4384801907b60d6c10986d6991300943948009000e00144f94c7f804a1ca44fc80770012001c002828f13e727cc39f491180ee001c03880d5122131ce06a825a98e311dc6414c5f83d60d1a550c07700a2001c00280d904a201c40a281af068e15b4106422b830608ac31b8928842b05141a342138e0a006410a82130d8927e60038005001227e4550873e970f105c30d4b818a7a19ca4fcc0250e521c843258009000e001458e87030cfa11ec23b846d13f21bea550c247004a1ca462f8672848f00240038005048e1d3253ac07708ea10aa123c007000a002412e8b1d0e06091c4d9c71b0e6309cc3874247848e1cdc606825d000e00140048b1d18821c0a123c70f0e6201dc0048007000a0a0412387488e6301dc012872904ba0024003800504aa1bbc2ad8285123a1c3432980cd0ea11c562118442859b0adc352429d819a11bc4b6405388b2) (ReplayFast.packedGroup 6 0x58c18a80c902ad2d562998b550a6d338601483bc99bf06a42c042c5858e0b1402d4cdd8ad6269a168c2d1059e016a66dc2c115e533663f9828110ad335e32286491025335612e82391681334e20f846b089e0f0c063802899a333443fb854f115933462a0855b0ff1248645a855b1001012e02589209387012c4e149f9809627e253ac04b14e9297e0258a5e800b012c002472180961c8238fc04b0e3d1c6e025871a8d9b012c366471780961c5a387c04b0e1d0036025800c8017012c005400f8096003a59ec04b1679170602585c09583012c560470580961c12381c04b0e0526fe02589be8a73012c29c442b809610aa16cc04b05b10fc602583f09237012c48d405b8096016a4c1c6511305333e2b785df071214d2666c04b0e22002c007800d006e14d2665c5dd0f1a14c41c48972999311745334cc78d82190c13b88f2998b1a0c34388aa941f13a45074bc18096003c5e04cc38806101c4ff4cc189be138c1f28420997f196452442c980960b2265ec1db197704e41724cb981560a4c11b4a03940619cc3fb855f12ea1fba65bc3290fe92f0e025800f1785304e02582570a6e304c2994cb588aa11ac23788710fb6157c14186729967163c5c449018ca22402658c6bb0d7a2182657c1f90359252e236894a995b1d944684c29833a30a21e8c3fd06a20f42655c0d304b532a60388075072a329e00980d898ab052c62a4ca5825e05ba651c5670a6532862b58532993f09c440249158caa245264ec16d09c532661858309178d325e1048348992b012c30e861b0412107438282d90d5d1e263c48029809600a2061c0c300d5324e21084da992311b42254c8f835614ca645c45713ad32262488a0c990f012c2bc841f08ee320c26d8299005230bc1e1834d137131be4e6881698d3201c10b880498bb21140c187ea98b7212c2cb884498ab024408e4c438a8614fc43a4c418096002c38f4c39830627c2612c4e718491cb640c872d1029309629085450a7e1ff260ec0cb0899306e2738a009833012c006800f00161ce21e0c3c107860f8c1b74c1382a2246a607c1f90e21303606a844c8e23012c3884bf593921f7a5f9c59707011e76322879c977b09e4642497f8b1a30722c2c58512fd17de29f8bbc8beb17d403a85f692d7165c4b54b0d8c8a2c423cec6bb1619008e2aa879c803b00740114bf18422304a0cbc02d032d27ce22d89f297db084407a4be58c9a306a21fc657087d2f763278be497af09ec62d4b798e562de23bdc6bf0ef52f1613a8c8a9553116c5544bbd8c8a2ef25d5c64f17ad2a0e3228a82924f13a44934b8b88b231a259fc6471929014e3208052827f00bc09f45e78bce14ea53ec1f117550dd604883748df3012c006800b001e1be252dc59714a71afc5c44a4f80960034005800f0e91269e4d38a458096002c007800d0e1128ee0a9825a92e7012c4b94711801a1c42516c29117b9288e16082751789285e143830704a5282e008818b0df927de32482c113e3097c52249d996060daa4eac19d09de30aa0e2c03b04fe07124d2c1710a6d265e3218b3e92bb033414482569273193c51d47c58dfa019c0088ab08f83028c13182268ef70ad43bd42cd8c920b323dec63d0d451ee62b4867e8f6b05cc0c847b1802202c23d6c2ed13ed1e9605d87a1841e09123cec64514f91e6613f803b0e811e561418a788f23154c31f8a0a8f1b17744d24789985e30941e1478589ce148a2cdc171032103761408084810f166c36b40858c7e265a025c04b0f41020e31e866a80cb163c509404b80961f12026c647092a0d74217404b809627c43e080dd0f4a11ec23c87bd0f3a194c02687b90d7629ca026c0650f4a012c06e84790f3a11544f887c10c8e013404187b10ace285c3d64083809a012c06e84790f3a11ec3de87a508aa27c43e08087010a1e14310858b0ec21e243d684ef0b4a1ed2032c9f10f82021c041848d00ca13823c4c37b0a7a194c21186470f12275c29289df094a067414086b90f220c1c3cc47858096037423c879d0f4a0dec026853d08f61ef432985c7149e1482026c7a50096037423d87bd0ca611e43ce8087010a188c2e385dd149e1ec41bd854d0a41012e4f887c1010a2e2c21d804d01ba012c3de847f0d761ee43e287850f6215bc2ee8ada8f0b1e1402689f10f82012c3de87c50d7a1e644ea8b8b08b6191c51689de8097013406e8b8b0f0a27c43e080870106012c23b84e10f3a1f14252842308b6288c211845b14a61e6435f87b91272296a026cb8b0f0a27c43e08647010e020c06e87c5009a194c32b865b0f7a1ec43c8804b08ee13843ce80650846116c3c6404d8f8a1e145c5845b13e21f0432387950f7a1b1c026895c8f2b1f145c584230f0a116c4f887c10c8e021c041804b09c21294032890d08821e4405a87948f1b10bc4ec83610f1a1eb41458bd58ad219ea3caca530f32292c4aa878d0f2a0c444ab4bc58146088a5cdc18b04752e5e2b18977807609fc4bb4b8b8f4a1f125c4c2b50d4901a63608a7880cf08e404686fc80cb019c0328069092212bc01e4b2b88ba275a542c58f15092c7624886a29623165c280497f8c8a25fa493c64b0aaa249a57cc20312d51e963d284b517e125462a6867081bf0424083808d01bd0cfe1e18c25078907a617d828700aa2b1c094812f055e0cfc34981e912a2)) (q (ReplayFast.packedGroup 6 0x1134229886707220e2c296852f0e4a21ec0da87650d82233c38f84d309b210740ab8005022610ac357471f8c46186c0ec820a836b159422a89ec80cb194438f831500ca0354261897d04b606d442e8d310d7106d638f831500ca035412a825d04b600e468b86830369349e2b08a0388ce19ca0dacd331a5e06d406a84c3089a1154229868d0d1e34cc6978d310716280c3e687d71a4e1f4a501ca030ffa2d1443a4a0399fa280a699c4c31a5e035446688010ac2267e4cf844c9a63130c06a852f08a534be36086bd1a3f1a0c4664d178e3e019426183150ca21a0c68b86bd0d72177445f4d178e3e0c5403284c30d06194435c85dd1a2d2d162b28a7880cb194c683871f062a194c328889300ca215c4a6828702a60514129834305a62d1467bc5dd0d712d16678834680cb194c38f87f300ca12ec67b40658d7a194c32888930b8e17745a288970ac2019267bc71f062a1ae265acaf3112d1c7e01c86510ca61c7c4be8d1f05d60c441898cb50faa224c42b88410ea20a0c3f98d090d06226c15a83270be20a0c0ff8203112e105c311853d0ade33da65acd1f06260c4438f897d007212d465a8b0b1a56114a696c58f15f134ae1c88393001600da585c1a9001a17c45854cb5896a19443ed885d108e1be4441828308ce32d42294d29826205ba693c2b5065132d6175891b07ee194425a8683117e1af42268651056a0c9c3398cb503fe14f431188ba8ea3003c005800d0ea1349622983931489347e38f897d0ca2096c68f8d2110ba1a0c691c6bd117d347e38f825b12fa347c690c1ab0e222bde2f88af69a3f194442e86831a2f22fc0dac6511106189c347868d108e228415a81b49a2706ac38b84529a23344435c4cfd8ac219ca3cac5610ff11c7e3ca80d3007212d467e8d110d1e1ae41898307049a1c7c20b80670d06344c11b81db05ca04c409c84e09a27329468784e09a2317942f1871e99fb00e43288cfd0fb61e5445d8d1308aa11ac438855f1a21344e3ca84b51a26345c68ec3870895346e01483c29a3312444e64d178ca233f445d8795096a31041898683117e345c42e86bb0ca2189c34788470d160ad457988b89a2f0a1c1298d15981e1ae2689c65119fa21c432888bb0ff200e432887db0abe11a43288683117e1aec4f64d118d0622fc35d89ed0ff133f63ca8cf519fa14ec1c9844918820c4c35c4d0b9a16343e09b80ac9a1702b402b812f1a1534361728057026204e4685c42109b933f667a879501a609440d5871f09821ae267cc8ff0dfa02b402a819099cb14cc0d589a68f2b194c67288570f2a1a0c44d8cf90d7a194c313868f12aa210267cc4af111e124443e4ce58f2a194c3288893050e340425c8c409967075410647958072036404680110ca619444498cf519661e5452e8856996733d429e8cb310d6323c6728389188132ce2b287f28f2b00e406c80130f2a33e41fe8cb3072933e632986511126342401c87d505060364046801119ca33de53c886a99cb33d45e5853b19ba093c47f47958ca619444498cf50f2a21ac6728cb308122f2c6204cb38ca619444498d090d1e21043138389188206ac341868b0f1a226c44a8cb3112d3396329879510d619444498cf519ca0e241d78c8f18813396329879510d619444498cf51796104c62047958ca6342401c87950fa92b361fb8394879f082c56640398ca60a2467b8cf919fa00e406480cd19ea340438f83cf00de06a429982530a7614f4183838910ae21ac6728d0910fa118c3394d098d7a341e341889a9a07062c11c43cf8072032467c828919ee33f4680871f071e0f3a680c1ab0626094a1e7ccfd19ee00e406483cf19eb17c42f98c40879f33f401c80c919f233dc29d825103562bdc38f403999fa33e467b8cf50512194c4be825704aa064c0d581a9062a00d44b9838f0be22cf41e787f310ae00e401f868301fe05a411c823703b60b9201cc2810a6214f45968479112e04141018039038533fe01f8106879f33dc144825704aa0c544b984b919ee33f41448257035633e40d4803504aa0c544b9838f167a02ac04a8cff01ee1154329887d1a020fd41e783cb0d06128c2704d018c62189c6834cff99ee33f41448257032606ac12a831519f206a401a8973071e2cf4329897d10ae33fc43e80ab012a17c431886271a0221ac2318d031a0f281c1a94d0387ea0f3c1e58d029a0b06344fc85189a071a0c25184da9a033374209840905c60ef267fc6530fe60a042f8838f0a6214f401c803f165a1d0444b4b3d967a114a67ec6510ca6224c67b828916da0c5418986f9098233ee2378b7499f30a2400880c5156233dc67a8289018a095c12a831512e6029c0498cf919f60e2401f4cfb814e0314049828904ae095418a89730be2004467c803f0a6215ac47f4cf981fe049c346812099ef33d414486510ca622744608b6d12ba03340d581a919e600d40538b9d012600fc0a680ff0e1e0c740b3812099e719444608653113a03341c88cf299eb0a2432886530d1e22744608b6d12ba0c3c0d58717019a33ce237844e99e307ac106493f8aca24fa03bc95f050e01da677c0ab046d33b623c895d019a2db452089a312e51216248848499d70b54169805a99d30a440144ce78ca219544174c1789ca305c26d4ce584ba094c12b830701b2215c67289251131339614087f299c7) (q (ReplayFast.packedGroup 6 0x197c330814f1412178429d414f8ca2230426c8653113a053c14687e504ba177c66783230a69198629d85df0bc2003232fc0d5060a096a26cc039103e19444608653113a0e2c43d880304f6159432f814f051a136232fc6511182194c44e838b10f6159401c881f04f606ac38b8a4109b329e43f2432390f614f453c41b584f619ca057c3910a7501de46780650ca22304329889d0072223440f83230fca200c13e8d2680cb19444608653113a00e403281b5119e1b0443380af00220c8c0598055025e04d426c820d068a0c1403b44d983560c0c65540af815e02c40668b9d08de05b402b8137089a13942598420836b019433186511182194c44e8039036a1d9426c8323015d136604a801100260c8c059805509b20e2c2b78cd289b321ec446881f1006063c11588b70ace247a191cb9d049f00fc51541b5911a019404a86610c62189c4fd8065012a198c01c881f0c66189c4018b670c66189c2d88a26829f095c12980d5060606d41c98c4081cb108427240659006198c330865f0072207c32888c10ca6227403280b5019a1f9426c819304a2093c0d480e5116e22340518323029d160e35d88ce864718c43138a06829f00e440f865111822dc42b5814f10f503960c181bf03fe223405180e502b20c8c1a3886689b3194c44e8065019a1f9405a8039103e223426c89c9116d136601c881f0ca22304329889d029e21ec1c5893a829f028c3318661024300ec07340658ca22304329889d007219740328121029e0a8c12b81ab03521c844a78724829f19444608653113a053c0d48ad1060a0c0c00683931406114a0a7c0650ca22304329889d0e4a0e442298d3b0ca6227418283030966003a090c6511182194c44e8b9d007e0484146825719e61362090c8670eca1b04467846f089a113c08084b3096e0e440b484d10e4a10ac568800d176a01a60f6862080cb19444608653113a00440498065173a00fc237829d089a113c080814f1a5605a40d58121061a32aa032c0110ca22304329889d007201940348cab029a0c0c03bc00b1a5612cc69b40698072194c44e865111821f940098663103e18cc0348453071614b443d888d014624e41158179123e22da034c1ab00221c82032c65d0546095412b814d03561c8468940398ca2194c01c80650fca227446080770b0601a41c9844508920e441c5870d10f6200c23485651526055469a89731a56219c12b830d09562b643608765119e2d140498121111a04b40958bb30d5e16c445b4b458ca22304329889d071621ec2b28469046202a4446842b17662e1445b4ad9850a2d12549c4491a7501a60328653113a160c03b8651118234cc03487251a7232aa034c0650ca2194c44e8d3300ee00e43f28d3d02a62a4c43d806909663102034c8c11006159414281ab04a614ec1438d1710ce01a44674a9380ee34f40a9865100ca2304329889d1a66200c259800f0356094c29d8537050e171c68b8a930ad6219c46788c9116e1b042c68ad89a7b194403288c10ca622742c18d3300ee34ee12d8d3983561c82699c0650ca6227403b81551a6612cc4b94d3380ca01dc2c18bdb0ca214ec4604bdb82aa101c0fd8a098016003c3924a03976a14ea2c1c65100ca23040d480770ca6227432e88031406282443d85830726112412d8155001a07cc0bb8179031622dc31789291119160e0d489fd0a76101c5da8ad102a6310468b8b310316160a504c0650ca6227432888c1140606a403b862f0c4e0e2c4fe853b0ad615bc20388b7119e2ed4568815318822a4c59888c902f228225dac40702aa07ec0064a038a7a15944fe838b10f501de01c80650fca01dc329889d0ca2230450183931a6a219c141838b10f611a45ed899b100505760ae8bb494072f6c03b865100ca2304329889d00721f9450188670506114c225825108aa33f65c0853694070194329889d0ca2230403b830519fa233c699856100721f941428bdb1406223269bc0d308a534ce032880297b7019440180650ca6227432888c100ee34cc330865f00721f9469b8d3906e60e4c1c5887b007634d443386c1119e159c2d88bdb0a2534e669984530d120544069824d04a2304c29d81fb18820c7420082d7046a282c28783530e4934de0328653113a194446080770cba34dc229844b02a2093412881b5182611ac2c14d3780ca22dc330865f00721f945d9888c9a6b0c1469a4bb38ca22304329889d071621ec01d8373176534d64b982870606310412b4d3391aa1d9435d83050606233c67e8d2f872600346954cfd836a114a26cc1a90e4906d61288d170a7501de01c80650fca19444608803050a194c44e81b509b201dc67e838b168a21ea67ec7e510060a14229844b1a2e115467e88ce952717ac2f48c4080ef1f940da8a9308a6034c68b88cf0d821aec43388d5050e01da68bc5df0bc23102549c3930a5e096c1298c41050e17844f6c8670d82233a26cc06500721f94329889d0ca2230440184d904a614ec299828706e60e2c29e886710f611a401d89ed0d82233c2b388b7176622324f6c4690a7a27b226cc7e5036a200c0d587170a62112c29e845513da1f940da8d1303561c5c0d480d3049e200c14284d9119e1b0435d886711aa01de16b89a900ee02b226cc44b08aa14c405a88030fca2ec42b3887b152623fa0dac80300e203544a6825b15a2) (ReplayFast.packedGroup 6 0x111622283949aa32344321881c9a9f19342834cf3962a33cc45a42e38d2a0b8a679c8c70b1a2332591cb2311a90f3640180dd10cd0b8e1e682e30a1e33cc34883d286df200c469881f04f60dba6a6c63d0c8e22221b7c8031182260c46942e3879a35341d5801506aa0dbc1718d4b00ae33cc3488d4f1aa12bce40188d5116e23044648867119e080c5794d51801a07ec343800d165e05e429e8a99170235424a8c9511119354628388b69a9f004408e84af09152e065c088b50c96222a6a6c01506da0dac28783dd19e733cc6a5c155029a122a679c00d12e607cc0bb412982520472661c0390cd52cf603a807300221a440d481771986073402a811d09160ff420089fe87ff20541fac80f102e060440543cd802a33cc1e683f507fe2cf41b54d498b9234b26a3c2030b9218162c786049a8b0414083812f016133f601c8cfd1131350e4438423112d34ce44284ef110533d646888cd1116200441b88bf0c82318a679c69519ea01cc03a868d063e33cc2568d329a8333ac69fc287046934f64208423107d34ce6998073002a0044348848b0bea047402b836b07560ecc2044d3b802a0044245811d00ae0dac69cc3b50756112a699c50f00ea0054348856b03520dac0bb8059039933ce34a8cf5002a15d41b58073002233ca698c11d00ae049c693c36b1a130ed41d984dc99fb00e432b88bc99eb1a5403982e3002200541b78cf380ae0474256848a97af2f5c44e4ce78cd6334e31e863f116932d61998620941f19145074cad93f632b25f8c87917e22332655cbf3103d2fc644d88c7030222fa263c4c711812f6e45d837b10e92a6654c88af09de22b25ebc65711812ed601c8bd697670f8c26d4b818c8a191c4404b6796ce196c32c889296cf20a432b882e96bf0dec5244b4587662cf61da84da961700e441a865b11312bce2e4896a87630ec456fc3e306d52b6645f849111412b4e02b805905cd254622c84ab11391d9612e8641007219b4338876508ce0a4c3f242f985ee0be447b45d3807209f44a841b58336174c291410982da11bc14981b50692081c1048a9309be138c392841d007e016c09b8108952712dc2598a08836b0a4c237816d19d60b4c20e8c0309c6012c25b84b31412081c1a381b50c4128260068a0894f30f8c1f484e4944f0c0c1a346558c961402032c63f13bd00e601c865500c9281e2ec85db1881280e1588ceb0d4e27ee39f88d2935728342178425111d267e02d8ceb19dd266e1f184208e4b107c4d54065904e019441988390c4e1c9441b86bb0d161a344188d191055253e57c87e88e4b1a0c41c472189222a12088c4b50d71043608681108ca71b041408a3080cb195401c8ad31072339c03288230bba194c67b89ad06161dac69283930a76112c0d6801108de035a329c65500722b4c25a88388ca307dc0d640d189861942032c655007220e40328683106e1a344158491104d019601c86551072019441680d10d061a2c41b8a8310611946260871080cb195401c883901a2238c03240d18d7a1a0c41b406580722b4c32a8839096a00e46738ad30ace268432a88390bba14cc03289730d71019601c8ad319ce195441c85dd0ace14c41c8853312ea01945af874480cb00e4569806501a2267a032c03915a6339c32a88390bba25d441285650fd100e6390865100ca194c341889b129e1ad435880390d761af444b8857097212ec3a88d211a0214ec12d878d051a32a201cc65300721c8440780650d1e2104341889b056e1a2c44a86510e4a01944a786b10ca214cc29881ab080612ec522494f8e42194c032868b112a1a3c4208683113600e44078651129e177444b858f0d760b324a7c94f0d7201924a7c65300721c8440780650d1e2104341889b056e1a2c44a86510c4e0c4c18383150d66215c3a88d09129e14c41fb871f1969253e15b87258c4e27a457988910ace225a390c65100ca198e057832306260c543598d251616094439043238d720c8c12d8d311a2502be26184c10d6a1ac452281ab04b602bc2248b2e8ca31c9401c8651102a1fe413d86531126019467d87db0d0622fc331888292771a0c45f47258ca2194c44984b500c91c8608580af06261acc695853a8cc71a3c5f688468cc32fb43ed465f801e0e3459e46338892096a26cc0a310762fc4432435d872200da191c0d519e902be085825b195633d40578032829f119c23187d082170c54639407786ba2462032c6511182194c44e814f0216035403281ab0e2e2b7c3884065821619444608653113a03343f2806510f60e2c26c84671119019608586511182194c44e80cd0fca00e440f807710ce019432e846906460a8c12944d98ca2230401c881f00ca01dc433827719f90c8e13b824d1702304a085c653113a053c22686511182113c1c8832304b605541c98039103e01dc433827709b2042c39244d9801a0c340f9885116e605da085c2eb0c66189c005830d10a20acc113810b05550c8e32888c10ca622740a7844d035606a4390414f8072207c03b886700ca200c22a8277029e194c235889c836b2ed45ed414f933621ea03bc0650ca22304329889d00ee13640a781ab035206d44d0871101aa1c8422941b58ca22304401806500ee1364329889d0a7a15bc43d81b508aa11a422780cd0fc906d601c81b5103d053e032807709b219444608653113a))))) (q (q (q (ReplayFast.packedGroup 6 0x22320e8ca77053a0474071c8890fc2206c05184308167005422580b3195a0824181830503a2003c0f084170662138a059ca771ad6234c0598ca50d4e0ac46bb82090606038a059c83f107a02cc22b88408913122414e8453049a3632244cd41195a35ac4698d93091202b41448235140632964458879113628a622b891c89133504656823904ba35ac33643b7826e04e411d436f80e6359a1a5c9cd10910c7642080bb0f9902c66ab850f01220fa44e0834b17b20edc1d583b30ad615d4346849b016102ce48e883e81630fa42c180b1063233d46a680b306de07ce675823481670cd427140b187d2122409b805b03e6350405880b3011a05b451441f389c6051c652831d03ee07cc0f681e105c2029c0bb806c891317d41f4849d00b635cc1818305091136a623384590fa912262448409141135ce271814702de0c746bc81f303da35ca6d3c64114191b063608cb19962232c35f88628d83219446886c11199367e10b8abc9af30a2411c4d578d22355a6bbc2b7056a20226b4c84512aa216a034c1fb00d1359e03a831e9ac7213c6b0c83710ca22fc3b9880099a7334c459864511a1355e048849b1ac1349e27183350cf902463488090996b0b2411d40918d2a02424c3c6591add024634380908bdb21ec401881f113a09ec22e896085c7231c41b889b117e20044ea8878823b21ec40f88c10ba61f92048c68d0122358c28785ed05c615cc2b48577023a261c53b84ab16f5261e252896f08aa12ac1bac4c71a4d047608e831f00ea261c1e9848b02520cb41ba8be194ee2dee42888c9111a207c460889d107208446b44a77888a222c327881c888b1924323880c86eb114c225847506e9102e42888d5103e362c16642e38d1a17b408e831f03da07ec0488d6305c60d5453b84451aa2102c2c18d6b0a7a2dea205c53d0aea159c2558621081636645f0444585c6358c048868d0bda29dc08e831f00ea07dc0fd850f088a32d42c083b507660da46758d67046932d6346811d0bda0c7c0488d630a1e14f42ba8d57046a12ac65a88c510ee22f43ff883513aa226265ac765111911162b5853b069a11141ca844912d929de08e831f00ea0f4c0fb81fb0a1e122c094832d14ee36ac1e9848b06aa14f42ba8987196a2c2420583e306d6004c48884df08aa2f8643d88c117c2227269bcd6b16f72dec4694cb588a6112c237837494ef14f42b38da70a76160c6bb835d08aa29da2f6c09106061a3408e8d6305c617b42bb8da5196a12b45044cb58ad206bc1478577091632d44c0847b1af2095a65acd9f08da0e322f6c09106061a3408e82e30a7a34dc2558d6b1b52354465a858311a619ac256800f001617b43a84dad8bf6291265acd6301221a3469b82e3060615d42b381af023a0c0c256800f15be32d26d4c4ad1a69361e01c80829a6f0244181868d023a358c2878d871a6e369c6d48dab968a16026d4c57516120f8c20b800f06d5369e29e85670ad6160c6cc8d769b47117422c88689b33366444645838b0623526bbcd511b3934de6b1850f023a02441718d8706061a3469b8da31a7214f46cf838d08aa35da6d2c3dd069e0daa6bbcd5111aa160c6bb438d889a0e342254da39ac6047404882e3060615d46cf841709c20cdc0b583350c422ac42008da198aa122a6cfcc41130e114a6c3cd41050e0f7411c8129091534de08e8d2b1a6e114c6c38c4104a2244429d83fb09c1367646a8d779aee19ac4694d77807235dc462858f11951c8e41487230fe53656675823a81231a1c04884a50d1a358c6ca85690aee12ac6b24d9b919e1afc4334d9990f6115c44e44c790f6131c44e4d97807219b26cac68d195a02446c8c53d1ad6234c6c88d938c8218f44454d9192a219aa635c25d11aa35ac63588d29b1b019c12b4091823a1a1c0484d8b9192163c4674d4b985a1f32693c88510fa21a44418181110d2ece42b885310ba0604430411d80e60f4c6a540918d1a0c646b1850f05c60c7403a81f707a6122c094811d0026024408d82571b16349c5ec86771765349e2878d8d04760a24172816f1a4d362e2878453089a0eac33b836b05ca08ec14e82a2823b0c7403a83d3091604a4287806d122204741a6836506ce04ac11d8d8b1b1a15cc6c74d8d995a36326c7c42109c136364468867113a207c469827700a5362e18c844b08a603342368c8d995a35ac646888b11a21f8c4c5881c991b35ac4468867103e1f9464688d29b1301d418b4c2b833a30aa6c3c3d3069e01ba6bfccd71afd317662e88069b0b20e4132881e9b0730d444d4d8184f224b26bfc8b50c9a20726bec03912c50e36069838d006d35ee1a683949af3024406c4d7780722134166881a9aeb206435f88089ae70b840f04d7185022f0a6b7c19d1211239e35e86e491b7236c41a825f10c5236e46d88e6996b31042fe8cb504ad008e45b888d119221ec46a88cf09d2008a6b6c64b0c8222ca6b5c03911a5160e2c188d28253023c0944d6988462af26b3c33509c93596446887b11821d6444e4d638d0e35865c083550a7a35726afcb150d493576343868d1645356e439846311092ade1b6837100262ada6acc3b307c60dc26abc1ed03f633ac1f1862085cb015c02c82e49aab216c16088129aa720e432c88c09a8f208c4188d470fd12ba645d87fd10661f7c57488969aa3354431e86491035) (ReplayFast.packedGroup 6 0x83c55e4c6f98de20026e8c85b0b22217a0e7c695039d03de07b80fd1a0503ee11d80fb046936964138647106d284e4d988d51182233c40188671192362c2e48a12839f1a1c0e74da19b9a03626aec53d162132ae0d5825296231a4445b88d50c8a35721b6ccab1005073e0e7837506da15c42bc868d0a7a0d545c088b711aa230458888ce86eb1a1c1ba4c17913a200c43d881f10721f9401d82610176117c0734bd98fce20243b9880496d7214446084c796d6200a1bac1cf0aee143c346809117b227046d2805700b20f8c348837515a6131c6d08c170ad22f826e3c2b7175536862b9828f04a633c41a044c794ee15a42638daf182f11b46d044c78aee15a460b84550cee095462a848b094a111c263888c982f305c6d0c4ab1b41305e2b48577182e095462a848b1b7f12946b24c178522305a1bac3e30aee36944e085690ae6143c6df8295047225bc6298455028604a424584a506e936866d0844c9b7f015c1728319047608d40538677182d36be5eb8b3c9b5b22b43fc885d0efa20526d5c84518ba211c2fb884a9a771dbc41b4d398ffa21843b788329a6f1fdc42d877310592ba6574881896f72174176882e92d7080c4b54319847608d414b80ac839f073c24d81cf16f61a3418c85830aea2702384c76f10690c6634688d30d1a073c4e0853d0e120c62698c4ab089534ae3538d7710a10c666b5831899eb2154372885686330c644464c6b9aee371c4034c63819231025a2c6a70d462ae42c7884b12aa21824efc7f30dca1fc20e7c687039d0dbe46988c1100621ec41c889d1b9209bc22e89de839f0dbc5bd81cf0ace15d45a2868d0a1e14f46318d4d1b4a0dac02b8c6a99ab200c0e8883898d712ac245812918aa25b422a88d3118233544ef4c638d222dec0e785670d1a35ac1b78d4d167b214446488c110722e946df436f96f6073c2b38575168a02441b784ab167930165b687c4967b0dac02b8da51a76122c62a845304b60e5c03a81ae92c718641a3470f99ea3014230886a86df2dec0e7857506d60f8c346850f06aa0dbc296cd6b11a62234401887b1b32207c13d893e86df35341b78095111a366425ecba508690dbe6bc847f1b55073e5a286910d1a2dec048836f039d07f62268403072d073e38784bd0a1e0dac4b1858106d6016402b8da51a9a160c29e84ab091604a462a8d3108a6004429685291a56073c0fe8d37166308e419c823a92c70f8c02b8da50956122c26d846f1b5d1c3e46984bd1ad6160c46a88031b3220e413789628e1312ac69c44bd8b0615ac6a683ab919e234c460880318c620e21b7cb450d221a345bd809106de0eac2c0850f012212f40698033167a0f4c6d68b310e12112469d44bd9ba21c3c12d43ab8b0614f41da83ab1a7231ac25e4dd18356096a1b7c68d0a7a35ac2c1836e97472e8c4284b458d222d126e6c1531b99373e42888d510ce362c5c44dcd8296122a5a2c07307a62d141b583e302852e965d2888c828712c40a1848a9b9713441a24dc991a618f446a41438286138213bc81f04ee219a5edc893121a1f6a156c895121a1f72155c8750fbe20cc5ed8aca83c7078c44c888908b61f820f1cda910fa11843e941c7855a0aac0f181c69b8f0b0441d4dc58bae1ae2335c66b11a12c060958b0092c300e44b04dc3908220a442b82ed0e45370641289d7105d36fe27786749a9b35346c988d09b7321841768832965f36e44134a45842e20d2384ca45165e1c226dec08d006536ee31f88809b730bb442a4db784ca09f43e54b1189ce2c426dac25d068d36ce42589db103136c64598b1f118936be270814302dd36ae11c823b05ca0cec2724da7916e18fc4694b7b8d222dea6b9c44f011a1c325a2c4b11689359e094823a9aaf226c45f89d710f131a654f8c68834b09541298033034a31025bdc68716f632961aa853d1949350e620825499eb1f5422e87d08cdb17845c844bf99a619b225ec4bd097e113c5678c4117921c32652ccd3164531be0c1881c96f70db41da83b316f52e46103862096f712bc4dc84da950735a43538a831571024634a8090950b22ec43a88971066350c61687de94532e4444845f582a23102204c5c915f10246348809086df223446983198dca22720e8c26f130502ce401881f17561f92058c49d00b502460588487012102c66ab850f01220fa424680b100260d3c1a683650d1a1a1c059836f0ad217d40e88a7719220c644d9840916f526ce6cd88d488130c0c1828981001e134c204431991aa22344648a85119d07461db81d106320a2c00387c489131224399c88d0c8e2352244cbd70d4e231c43c889b117e2d7c466436f8d0e1a3428783e90a7a12241b785808dfb276c637881886df14f42f6845302a21bf44d9836f12e614ea37ec48d0bda29dc2c186fc8bdb160c6b585ed11a51bf61aa844b053a115466180e2891312341db848903a20c62244c4890e660a74229824d0df91cce2c18d6b0e66222c43c889b14522342399cd4d1405122611d8235051202b2059c0b10122004c343868d1aae0d941a6850f07d212341aa853d0ace15cc24e80b306320744244844b08a611bc399448994ee0cb61968889113221dc22b8cf4865b366465241d1865a33ac0568293046902ce24e805b002a3194009848d091229dc059845503a2329467ac889141a2262652c89d1b4e)) (q (ReplayFast.packedGroup 6 0xdd269ccd3911751dbe3b788b89adf224c2e488969adb01cc6c44d698a7a365a46bc03911ad1bf641f8053108117e603980710bf10d2e37e834b1b6533d601c8cf49aa335a435186a718b6165c15a8860956f067455b4709917a35743844ca5907e32944b28826810700e429e80829803237c4114a659116116444d4a558f5e30043cd49e1801a003c37b495180e601d42f183170d71240e0b584e08ecb031c019452d89ce29521dcc26513c1050e0978131046d00260a180090af5050e34381430012369c4698d6b1006354429e84ad0962282410383b912a219c21dcc28504de1f9441c816d060636d20a1c6870772299442888d5001222dc4698143103e0adc10889031005050e6b680b104121264675888d0012369c4698d6b0a7a15fc401841f0a5a1d940b681428ecb22343b2834894cb29941dcc88d1ada00246d388d31ad614f42bf88030772107c0b6852d02852cf64608381100529966b684990162223410482c51ada00246d388d31ad615fc401841f0a5a299412e8285167a0d22296c45508ce14b26b6c6871aa1298653084da9aa332b400488b711a635ac1e64d2b891a1aa2481c18304f6240a670c4cf02da3382682c1791251331e00880ac98172104108880e980301fc03c87a306f60e921afc35f0c6a01325e1c3610b092f062318854977f05b41a4430d861e0c341ba4a7180162f0a4b6c1d704151ed61438387070634d456781a4875712641f7436f805e00b429241b383a61ed208ec16d0e49042620f846b09b5002634888c9118200244678d6b0d0e372446986950b06102c46a8d8b0a7a200c1d585810b922be4433896d0365002634380090a7a15d45388cad023a0dbc1438c01178202c443d88d3118235ac084889d174a2c242568cc91a6a02d44a6411d8d0e15d408e4a718a7a35ac469857510f629c44464109911a118c1438803021212ac3f28a0b09c20a1401d8ab102b22efa4b6c28708d633b4255896d0896282c0698383006d053e0a78c0b0fa53006143841d0c32105c6758d3506812f8669a8254978301646824ab5907a118c41f428385020a0c3e3499d9182331c40f476f8ff620c43b7885e836722742e48ab50c0a06cc4ce4b11818a00ca37ac50d0b5a27e20e8c7fd03a222ea296cc9d0fc9142e136824487b31b4c37a83d885530adc10882a8881f09ec14287c887b30e8c1d283d9081d0dbe43d88031b92234c6b5836f1072042413787e508d219c2004c50b001104766a88b1111a621ec446852d08c60a7408e4b119ad6234c401887b1b0a0d3c446474984de1d22501c87906f6226a4c1c39b06a524fe2f186208e931af44c1466b9ae21d22287c38306a50ee627083b909bd1226149899e86eb002c5e0434f88c624fa196c423199102c624c80b0863311bc64e42e185fa37920a1c7e5050a19c2094c281130503ee54c8506801304a424d853d06aa00243468b108123218c160881a801304a424d868d001204a41f4834f0d2a0dd41b2834d002a004c287814301223244348849d01f60b845f08ceb06310b86147898104a6135462f81ae81f714f424689b300b603ec18c82b1091103ee1708a771b5e03ec12d82530cee0a4406c807303c3051466040fb83c206ba004c12909361a541ba836500121602071ca411a8500263468d4d0d2a0dd41b2850f028604a4246809106aa14f41968d6b1a9a0d3400983e9091a0d54225845501f6127426a846f0cd6016c0eb8ceb068e0024071466b893a1354600805a81f711546b58d4d195a19ac2468d2b14060edc11d80fb0159359e3f98893112a20a40ce8ab49abb00e445e8659106935665d28dd69a13135c1a24ca58fe206744134c8d8bc61ae255bc4ef0a492a766a988c11223200c4648d6f1071121e440812310190ece32b8a4686e32a74406864b10250d3e2b9857906e107860f881e0839f21c4231888282fb35b46dd88888287121c094c091039e004c00a834f069a04a43488687191a050c3468695091624442708c9107660f8c2108d5900e601d4287856902fa06bc53b8daf04b6094c1488da082870d3c34a848b0ae615e40a18ab6991b1a340e781291aba12ac25283650ad235925d9cbb310bd2cf60b687e49337115c22d87d08bdb21bc44084650fb10ed62c883808253073c59e812900260d3c4888d09069e122c343868d0d221a54009891106aa0ed455b80730bda11544cd84dc8bdb14f42c18deb19e6334c6738db0876b0d3c34886950916004c488834d06ce0ed40398d8e876b1a1c6a6850f0d1a160c29e817d076a112c22a8d9c876b1a1c34685ec82fb05f46b34129839e004c1a78b3d1222137c1da8b3d039e0d3c0948c8d028735640a14c8d89161a5455b41298122073c0098015069e0d3459e86950a1e0d942b3868d0d0e122c4888ca508a6112c6e6846f02fa04a411d8c8d068a18642704ca5891632940388dcd035e096c29e836e994b05f40948de6967b1a1c34a81cf1b22376c3468691095632946b58cad0a1e0d941b385671a9a14b46a08b3c9bd733cc669862f007214044594de984de209a6aec3551ab936463468d90897f00e425f4de7847614b26f2c2070689378e4f688d29bc30b0451a41e183d607826efc183141d37761fc84070c41376e2578582972317945c84dd99066048c3f44dd79182375643d889d107230b43f24dd39072) (q (ReplayFast.packedGroup 6 0x1ec03e832a9bef173447b4ded86aa28326f3c18110f5373e4608a9d0a96200a5edcbdb105d36d661b883881eb1a1c07a436d9082380c40340f586da250407a4d3b8cb2090a3e0c7c10aa215243fe47c190ea152c3f740f586da03d44a187c099d3062c52f4b5787d2144a3e0c0f506da251453b80f51bda0db41da8c690f820db41da8b670d1a2d5c423880710421f3413180bb0fd62d960ce87a096af207c1b6888d18d20adc1da88391b9a1f923e0c87d108220a440787d5056e1f02548c893112e1fcc2a58a4681eb0db407a888b1136108c548889b117e0af46e38991157721e45ab8836952303d4432884f103a0acc108888b06da2a445a4880117561f8a548c0f512b3226c45f86571a7503d607a868d06da0af44c88dc71ab1088e051845b12b22d9411147899366373a07aca7701ea0db434682bd1b6a2d2433d867904ba11543488a910f12211c441885d102a33a43ed4a9190fa210442b880f19d21f523c4c86717ae214453b8d771522108c6bb8abb0f12207a55dc7c904222aea548c869101a1f4c3f8837b0aa200ec1d18b65152136d61b68db49bc311ec33c4dcd84c630fa6dac67b0cf236ce23d829a95772aec3ee4c1b83aa18925abcc2d0fc52afe0bc89f0950b062c48f42bf833a070a07ac2bf01ea222c4278b8106da226c45a88bf150a085c10888371b8e2072542c657183503d607a82bf88da383a07ac0f50d1a22da07ac0f5057d0ed623d8b56857f1a3446040f5857e0db44a282bf01ea2e041b683b5188636cc3408299150a1a346e643b5857e0db423b8681052a1a346fd42bf857e0ed44568abf08ee379a55fc84510b60ad4456836d0d0237dc11f8dc71bc10ed655f80f5170236d41da8de781ea1a346f34dc7851619ea6dac8bb14b62172674c2b50f1308445fc43b588ee383a15fc0f5170220fc440888714b6215207acb8106da381c12e83b5057e0a3c6438295053225046348789108a204c07a87d88f1331a43c48ce9100e1fac3e68027107933a6674880f1b8e1fca674cb6718351e267068814857f0db44a08e07076a0db43c4828b05220afc42288070fd61f3401382bd10790afe703878919d20a4414583b51b6a22b444988150ff21f6c0138bdd10e20d5423b82be9b6b381c3c4828b1aee08fc1da8db51bc328cc40987f71bab08445d54db586da19e47038789051635dc1da8db51c0e1e2423b828b05222e041da825d0cae38143e4880b13e61f9a3c4ce07076a09746ea88451a7a20ec4108789052e201c6348de10fd51e26420884706da1f34616883d08ee1e226eace0704ba375442e882f11260bb410b8c350fb60a5c6d64dd59baa383e1b686788f13107c27184db026605bc03987889bab11dc6d9c47b0d1a37521dac8831b660a5434883b49b6720fc1b68679110211b423d8b2f051636ca706c7db10e21fe4013c279004d37565d28dd49c1730b441c4e059aee3812704c36117b938161088e049c0f0db433d4c3785da30da702c9cf18361f52597c8550fa62cbc413887d186f085c61b4c5b908e20fc62d88449b0709a417682171b05316e41e8c5b0ec1380e50a87cc9c030fb41f286249b8f0adc51a4daf8aa21fda69ccd391095359e091889486db1a1c1b64d4b9006048c464436d8d1a0db44604d4584da30d25dccb8910b92b863f78bb90fe50db6346836c948f2d9c6b3491184c209e43e543f595c2371a1c6cc41001635121b6cdaf0a7a0db46a986911222233a1b6c36d001236bc29e846d0d222604509436d97ae00241b685771b5e14f41c688cd10f2226c1bd8a490d22231a1c6c38d00120db42bb803f1b5e0fd46a58a4716d5352e634881f1a9638144464d4b9a9620f2523c47b02da0a64660807301bd0fd66d7838d00120db42bb8bd7000e1a447008db11c020fd429e888d113a380c702883d148e2122700ce011031381615b80b29c0708444284e019096221c3fe8dbb0fbd0b36166881e86db1a341b64dff901e0e043f94dfd87021fc26fdcdfb10a1373645b84e71b99379e4678de7116d37ee45b88031072207c130892c86db36bc1c688cf06da2352495c0a312550db61b688b69bf3223444e8a150fc937de69b88449b6317244644d0d835e3052685c773106d0e36346838c977306043fd4af388462b2a1c6c6911b5e14f41c68a9d119d0e360048df715e615dc6d7828b177236c4505818d1562034c5dc828b18a611b41c68d0d1a1608da6fbc69100122bcc2bb8daf119e227443d8181119137d65478ab09a97210469e8d4a984b0dcc6124db1851636c26f9cdbd11fd37c61b0887a9bdf07540eb823a9bdb1a3446a4af38d1a36bc34880090a7a15f4579847712dd37ae23b89709bcf22343aec75d10f537362cb888d139621ea6e3c7f115f221524f0c00b13c136b66d688468e4709b43914daf8d2236ba6ddc2111b8d36d63f98857101e09cc1088a349b671fc4406877d10a9258e2bc803f053205b423d810709c6037c0a889629a0b341411a4bf797ee1fca0d2cd35034936c65dc87c49b5f00242b9868d0af214f446a887b116e22345e1cbc311910ed644288810fe20ed44064da7872e05446d0c01301ad34ee42788011a7621926a5cd4b1041002634680089b3b07540ed83449b23212c35d884e9b1f230c35d88c69b1722ec35d88be9b13098440d450b8176142a6b8c3090616) (ReplayFast.packedGroup 6 0x3aae74f86709d53153c6234ea78ce23a962a787ec91bf215441188df00a501262c9859500911c2e007800b001a1c2a751c7ed050a1f3a750c25d1af910e622c84389d3f153c3fe4e939d26221a74ec54f0ce13a6e2778a969d3314f43384e859d0a225a1fac3f511153a5e61a88569d2b2cbc41f4e938fbe262c40c4e6b8ace14c20bac175035938862898e231c412d661bd8a8e83a7074c0e542ef85de2d6238ac0c91cd500be017802b0e2a1d8a740ce8110912ff62af85610fdd237604088cb11ba22c2040c08117fa1ffa733c8b10ab221d2732ce671cca21da748c87706c222ca733c5531ccd238e13588e29d1f15a471740c180560302746cb89107d3a2e1fe88711d1315644564e878efa1ff2742c65b10653a06740883c9d07196c31d4e81924e211273fc28b1a0139a673488710abe22ea619c87d110e21a461988829cfb33446cb4e7b83561e3273cc5dd0ade14d26dbcd37115923762ad87fc8f4b226c3f1881d106e09f43d248db91b6237440d4c9f9b6e327c3e44e77831614621a8c351164d39d646384e9116939ce1c283529ce320642a988129cdf00a41df4e6d88aa35f24bdc879113625ec45a4e6b85120952691cd2310b939a62a3854d10e90ff62a0854d10dd0f861fe83d30a2634d41f04e678abe21ba732c5551165398e4668553116939863fb826f1059397e46288b30b22234272ec5590ab61fba3c8c1830f21396e1c283ba9cb309cc3e34e5785821a9a65cc64919712f3604a8bcc9cab13bc6144bfb8b922fea685c8651a1620da729c85d10ae214c3f68c2b10453946615837b0c6a2b2a666c56d1999393e1ca8e2e9c9b247c5b8818f00b20daa725c83d1096158c3f54e4986c22c7a723c58b0a2633ca666c5dd1999391614b87809c8717c41c78530938b27140064e418806101c2984e3f919e22dc2aa887a9c7b0d345b84e3b83de07ac2994e39899a19e271bc8b71c6b249c43d41f583e207d42994e33872632424cdc99b141938c6269867885d3015c174491b9c5e25cc48d85328bf707ec2fd4b23911a21ec40188b706c226d45914545911a21ec2a2881e9c5f14dc607853087fb10041fe85309b7f14cc202853681eb1a3407a4d83852e2492503c3f709c5151645b8803004e1f92257c457155d03d625784ab0d2a03d2263ca070e061622257c65d1b7e1a542a284c71b060a5429f84af10a136be37d87510e0e2f1c3b58a710176116c0518263024126be4d7886f1b5e22b2716c85d10ae214c61d885a9c1f1bec53889e10e0e383c0138bc69c5702ec5334e29802a2dc26dfc6951b7e03d206fc29902da037a097c12f0691389e0b6847b09bd0f86711851307c2016a6e9c8c91ba6207a712cd3311f621a26e6c20f1b99388e28b81dd0a252aee44d8abb117d1026679840911611b6639787710f661b62393c7270ed21eac36c4e2187da170a6b2c0cd052235945b64a019402213a70cc8bf116a139c70c4e1f8c4a186c0f7820a977b083c5de4e1d91161f8c40e88b51002009c43c4e1b8b22205a70cc54312512f161078bc4931f0a5c4c740b3856602ca70bc93512e6255a3e0c7c111761fe42b188709a97352c45b4e1582461fe2709c25f04ce1f9a6a5c81f1a96233a6eccdd9106135964b98256806b00cc01a8256921f207c41c8803041e243a204c8ad10b61fdc45a88af0a961022618cc311181350e2d989849a6b015c02a85c298bf01540c683f09863233c46488390ba6200a53ac2c914ea08dc0c680ab00b52a363888c41151a1daa16fc4a505bd2f0e2b98bd28eef00bc0158c30895f03d425884ad099e12bc3bb88c094270d240f683428eef1a1c5c08bd7174a1dda267c295130234d412984cf18be350a3bbc8b71072139c33a40df88f6037a263c0f5095e21446c184c701ea12bc2528b6b0516359429fc4770eed131e26380f5095e2302263cd830d0e131c07a84af116e233c29f86911425131e70980f5095e131c6e3853d0af21a4446a88b7178621ea709c0f5095e22326c1c0f5095e207a285c19d0a15342e6c187e29403219468588008a8b151450084af118212bc2778691119128062a284af10a21a1c2a2821f095e223453b8211113a2f5c5004e118efa200a641c29908fa320a707c00b001e383a383c00b001e00343834e0f801a1d325fcc2b317f1336e23c816309bd151607a88bd0a8a13bc34888c48a8b03d4426821111322224211864f19fa18ea010c545004102f627980bc99731afc66d473785aa32e22e9c54b130d0d3e01c834e890b190c2e942cb884a12120f4c2cb03d1008639b8020817b196c05e42238c9e088a27ec03909f9242e01c890a9c1b09e449c4c6d807231b2670c4d119c1069614381a492c7258c1da49df8072277a1e6c039079923b601c88ec94e700e45394bf98c9e2fe2196c6570659239e01c88e699cf00e467341b589de06d22e9c4690ba533b61448cec985319646144ccb8ade332a664c03919911e7601c879c932b00e44ca48ef807223ba512c03914490ee601c83b89c0f16e45ff4ce38976338a4c5c039131501962a080649c0b12d467d46e580721b92042c0390109037601c80dc8e2f06ac38b49978072265a363c0390d8d380e01c892e8ce300e4338466f807219ba48ec0391239236e10f88da9bf70a1c4d4470f8cba1c3a549c4b51525012e0ef804a8657)))) (q (q (ReplayFast.packedGroup 6 0x1a5402886e9178e31a45404bbb801a003c0058bbb17871ce43418a0897770034007800b0e9a109411086f70c960d841c68491085d0886006800f00160e7c01a876b006e08842b986f914e22eec5e1870b09de30ac6134bbb801a003c005874d006e088407a803d04262eec60c84910c8e10941c686b6977715cc2d8851307c70dac1f180591c3d084e5dd8213184f25043a84213801a003c00580370062309c1098706984f28245dd80350ed6333437c8a711ca20ed437d4bbb9412003c006800b0ae61bdc2bc87070d1a00f41c6868318321d345c0842509222842521c00d001e002c01b8031042500d6620800f001a1c440058935178e00d45dd86f7128a14f42bc856d14e21c1c37c818309ce24a43a64035801a003c005874d006a2822109c477184d00d66208711126a2f1c52780350df6003c006800b0d1e084c5fc86e8806b0a44007800d001600d2335c1230e150e364cb8455001a003c00580310e9a3b5c3a8845b0df619ac6c1838c8cd70034005800f006200dc22a89970e9a3b5c3a884570e0e309c00b845b0df619ac12e829905220a5c527876b178e29c41018ed90aee15c437b86f90306290a114c42d04513b664cb800d001e002c3a68ed70ea200c401b845508ae1c1c5c783c0984f15e46134ed7801e1154386c00b001a1c324cbc37508aa0034007800b0e9a116438687508cd719ac37c800d001e002c4cb80170a961bba4cbc9970e0e1154006800f001600dc29e8031184d265e33586f9001e003400585510ddd19ae0058711001a003c01b853d0a6d0696007800d001635f4335800f001a002c377800f001a002c4cb826f178e06943a2496788d6259a76ac81d0d762062765c139094538e61f183e909c11cf639e884f042e20da063c0cb018e27140194def8892054c7174d85852a30544a681a90b71345e5a98caf995e14da628cb991762032c68b4b3b867e01cc59d8c4f89b6138c624c13302dd30e620283c295e70254219888c9453156c33849a58d2a22aa380c1710b7323fc0468cf886370d3462840ad842e1d9a028c5990ada250c4c889411b8e19e433d845508ee2694009801518a20dcc5798c390e021a2434280ad1d2a162c2dc86ab00a202544de887b1be220e43f2831b097926f644887f310d628a44de47018ada25046e389a5002a30e462883730cf211dc4c88c490d221cc443d88390e022272624c56d1b8e269400a8c390cf211dc2cc89b4987315b42ee8533035a07dc1af8e390d712e965d28c1f8d1a1cc2579c9a50ada005433d867908ee16641168231032237bc0ee861d0c4a17742ea84d30d5e26d24d5c36113552b0e4118ac3106d26962b6867908ee25044a1893315e626942b68dc71286250433c847718a224ce1ca8acd00ea24ca579c56d1b8e2bcc6284baf964608be5ad822e8e631cc4765887c95e715b45c185310a6e17742ef8c0f15e62eba59acb35106d2ebe2cc856d0cf2250c4c8867b002202b423b89b4964b2c9446a4b5b913e22a42c888a296272c4c4474b23967e10d443c8361116908be44f887f0fea228c56e886c815b02b411d82dd000a107470f40ad845e02b409b86ae95e717742b6867908ee11546e389411322166430589b5085612840b084e1094a20e444e8ba516b52b7627489bd86c2157432a49b789221aa24dacb81164516662b68599002a062c33c8477123d24ce2ef871e8d8720dc361889a8e633b2c56e429d870a0a722ccc5990ada371c14e838506e626f44c889330a66177439849338b3215b46e3829d070a26444de8373035a14bc0fb835f1c721ae4398490790ca124442a473190f620e444e8ba50e032b2c3f246c390f21f8c579888a8b3315b44998dc70cf20a7423b8acd072a0d7c0d68dbe86bf38ec4db429d989e39aa110ce6b0bbe3a3a0c2c4b509b5027654d88aa810f22dc326821f073e1f0c3bf873b111a37c40c288d30ab2118c3388d8504fa1f9414e843506be0884052809d128e28bc6248599010d0a764468ba5084a0a74455435f88c619342ac8671136a0c84661877f0e7610d42178221013a251c5178baf0d3a1c043614185830a0e7c45b821f0e62307c43388c10ada0ed42a2418598720e7c6f8888d116e19343e1877f0e76233c71f8ed511aa0d7c2cb85010a0a18d427684eb030a241c21a4ed5911a22dc4938685119130e644684650fca0e7c6cc88b718722bb476a8866987319340038aed1072219c61c8802936b087c2ac846304ee380a398ced5073e223445b880304e6060c4da87311251307e44684e70a86307c4944ed585820acc46a868910a13b4e0c6805a9da30054767c17116a92fce2b8857711822fcc45b4ecd816a0912132c2650ab2242a4c2c3a906d512f625e888c877f0e141b283be8e37016c38d89849213232c45e890911893b2e2128423111d3b262b585129c8b22dc4468df10ca928b623d8297119e232451687b910f606044604a2d9c8a28b46e74ec787f6101c2714ec59c76187a761c63518553b0621288aa9d7f12445264ebd8922285275dc37315953ae6346868711a93ade42b845910a937c64468df1116d3a4674888889d6b196c10b86f09d67213c42586bf10753a5e41187cf042e3a5a1fac3f5110d3ac6445853d0ad215c45c08cf31cea22d44e5887883bf07640ef83449d5f063428a435b86b62c7a756c26f0ff9) (ReplayFast.packedGroup 6 0x2f2c29e856f0bd617ec655825d050e234c4f68d968783053c014845511d6078c225844f02a6004c5388a4301a6004452783c11166222445384c915021abc6f982d705412a0646585831d7e23421e0c14f0052115447581e30896113c0a9801314e2290c52783c10b0627b416b86af099326e426483bc8783053c1e081e308aa23ac22780d3166e14f42258153149e05f46cb43c188aa23ac0f1814f0896113c0a98013149e0f02538ca4f0ade0f0601483c09487078c22a88eb089e053c22581531486293e2b589e09487290c0f1845511d6113c0698011054216e2521c01103c61154475844f0896054c0a7802913c215ac5048a4307d62b8a521c08d1b2928260ee819093c3390471748eb83c60e2c0a7c14f0fc2222423288768e67235439986a291bf0bfc0054785911a29cc43d406f8ce21f94138883880db01bc46b406b80d601b2037ce651ccd01b6037806d00151dae44e875180a622323a6c86710721a1434988d5167221423a2c7e517da223239cc89d0e231164338470d88c619c2385c47b12611c1e4448491114d1bee2f085df00151be627084df083e11fa37bc38916591bbe274868b0fb91ba6423885d105e1b8661b87da8db71f543f9886b10fa009c44846819082085c41445e785122db2178c8eb0bce21841788c01132a1fb2335c63d1b2d179e2f3860990ca1a0c43346038aca365a2f3c63d0c06214c42a85e710ae0bc46008d970cde119c3e78c511d4a2172301cbc1180218f4178866e8bef17745d845e785e2237a28fc41f0a3d0bc61788866871b050c0b743759892136a178c65d071a0bc43e786830d82107c1ba846b0a3f12d428f818509c601c46244375883e0dd434188650c7a300442b852988c219c228fc41f0d1e11ac25a8951087f11342718145001510360b881ac871b219c178865d0d061b0420f87ed06ea11e4411868f1076085c34188650c7a300401c86711d6e314425a885d089a067476643758fda14f42a7885d0bba0d7c38f42f18fda3004429834f10a9088605a844c84271564338402b805600b43d0874e837f12d410f846d1c66324433c867d198214a414d83350d7106960518b3e82b715cc2d88c5f0a2a19ec382822d0d5d050614a8680806f0c5400540358c1e38c2018c3610fa1003e1458838801b1f6454387d280170034007800b1786005e007800b001a00dc00b803106ea0e3401a403794120034007800b006e00f437c8711017e29c40188375071a39e42ee87071cd6159437b863f0ce103862ad8dde807b00f450440bf94e200c41ba8c41001e0034388800b05020384527403d94e200c41ba854f071a003c006800b007a24743a64041895202fa01eca7100620dd42a7838d1882003c006871100160104527803d0ce2038612e826f0dc21d12020c03106ea003c006800b0d7a31ea01ec03106ea003c006800b0c7a038439c40358d760692018ca0900820034005800f006a005c620871102b62f1c01887450e1a0bc2018c23f006208843a881410df2087c33c867b14e236cc14c86fb1ca211dc383403184421d440a086f90cae0104006800b001e00d400b8c410e2214f40ad8bc7081a1c343b580310e0e15dc53886f7033a09840c181bf0c061e12018c71118821034386876b04421d44346803d084e050437c800d0016003c018837b01be084a206c00f001a002c020803505e2005a0adc041001a002c0078035002e056c178ca4f0d7e31ea0adcc411c2e1dac11087510d1a00f421381410df2195c1c6896f18f211dc37d8e2b0e0d0506540815b04ba282401a82210ea2050432d868d007a109c1c685710cee29c4383866b178e360c66686fa82b7249433e8477184d0506504800f001a002c62087110e8a1c345278a430ddd010650482210ea2003c006800b0d1a00f4020847b0e9a1bec0a08ebd18f5050602084770e0e11ec37d800d001e002c3a682210ea200d400b803718821c445e38e170ed629c472886f90bce3a3c38589270ded0106007800d00161bbc11087510d1a00f421385f7149e0034005800f006a005c36d804118821c4467c86f90cae2c643a28a8d126a1ba45e3821104e61df44f08b8f000e1c1c37d803b1b5e103463b863a821f043c0ad82f1095202e40a0440d84e60acc2a582030c5213c428f840d012e065c254843e881b10343044daf8a961d0258cc00d0016003c67c86f90bee293c3b98b188a4f195c2934cf98bee293c01a82210ea21a3401e8427071a290c32d82670cd62f1c6c187a90df61c1c666c0bb00762eee074844102b212946604a43801e003400580371d1e1bdc3888c410e8a2a3449a86e90efa2f1a2fbcbbb141225bc5e38a430cf208843a886f90bee15dc4c08c790e0e29c43b58e510df517de37c896f178e0034005800f006a005c37b8a71030617dc09187390d0a1c2a5ddca09177619dc1108751001a003c005874d084611dc383847b0df6310438886e10ed6309c61686f8984f0034007800b006e3a3c67c8e0e97770034007800b0e9a11dc23d8c410e2228243868221128636ba540c00d0016003c01b87110a6d290e538866b801e003400580371d1e1bdc01a80170e22179c335422188da0882386c28f0dc30c1c12c4221801e1c3201ac03514861c1a109cacb0df500d6007800d0016088437b874d0426293c01a876b14e2099c5dd86e101ea)) (q (ReplayFast.packedGroup 6 0x350c40f889d0fca22346f88bdc8db71b6c4074d43803219ec341828b00a2356268bc07300e217f2688c80b107a1fbc3be885299ff1f1c3f887f31c121f9a049c09300d533c6326863a999b3a5c41d4bb7976e204a1d8c30b0689033e4288211103d00ce067803282b73b0444640358ae619e401a85730b6214540ea85130e0a1abc0ad867b0672063c70f8015076100d62d885730c4a187401a80710bca07ec0fc85130a2a05e4344815b0cf619e412e894108f6134c29f83b10d5e004c15880d904b631a4112881e806b16c42b98b050c3a1a1434180350bf932de0fc81eb0c39324e3fe87f10fea200439087fa9793330402b81331925244e2ba8d4283bb0fb40ee87030b821712309c8030c260a0c3f68b370162097465b8669860e094c3348c1719ee06bc0b887c48cd30c1c4be8207135a289c5e4834109a204c45c885c11412019a309c6130fda1af4332c9131005184e40180b10cce19a4332825d0c2632de3fe86bb12271a0c400461382da32bc60b86130616002c20b85e309c2244c310804b0691244e0b68caf182e0c2c0058417193a11bc5fb87f109c212341978913046d184e0b68caf182e1c943f783471b8a1ae467b87fb0b8e184c3fc84ef193a23ec23787f2995f081c1848346818b1fec2c887f681631f9c13e8b431682097406287c702da02c46578347068632bc0ebc1d7189333c412940b18f8e05b46248a2d0fe21f1c0b68c49091a1f9c40080b106860bec4ed87ea81631f1c62480b1195f0c1c40140b1856220043e3816d068e075c0588cb6992f05b46118cfe989305b45138a410016105c27084b9100503163f3827d0f8e2d0c5a0825d018a200a600c6af065e3772513c207144d28b63568c970e0903160b68307068e1a0c40086bb0ffa081c52082550016031425c8d1083df07bc005498f82da0a4c16b83490e6e082421587050c55193e0b6847909c900c601887d28c9732bc298462b85ae1aba29fcc010c8214fc7078d4c864f080c13f83268a7f14fc600864b116e36cc29fc53f14ee1a0c600864f0a7e207a0cac1950d9114fe5c7853e8c4f02ec4f1453f9802191c516898f10f214fc44d8627150a18ac6e389911b4a345c75d87e2931f30043238a2d0a7e226c31388790c5222fc6e38da51856200229fc627145a3004323887918a6219462488010a7e300432388bf0a92263c6664c49980228b432388011802191c5168c5310ca189c4c787e310f214fc2b18a851ae60a2c68b83911892247a6b9c46d0cfd189e5168c010c8e21e46c1862718a630043238a2d100215a445f853d10ca333660086470fc609fc01d853f12ee1d040bc8193033a36346d24627980228b432388791b061f8c23288010ad222fc31586290c4e226c615837b1b4a0a2c54eca0b1be928b65168a9d12812a1600a8a84953b15a4666828b0d0a14f429f8683153933365778a2c952335bc5484a2d8d1214fc2ff8c010d061a14401889d11922f0c51687e5199a23046e78deb1bcd3336433827f0c5a15a46e38839174630d229fcc010c8e14fc613c8cd0d06233a29fc53f167504be16b842b0c2a04bc11b4b3b98022a8e3258b8113871a0c45b453f9802191c3208c2711a229dc2cc8573199a2a8c29f841f08ee264414a89c316753336600864710f229dc32088d10b3222fc2b98629199a36944008c2b1282226a613ce171ae6300201acc27006935ce3278d0f8d06207a0fec1d5041502366878013011a07f46b94e17980219040ad8e0f8d06234a6f7cc5f1a19364e105861e986702ac6194d0d8e0a387c357841d000930ce14482369803300467c8d92815302a403545bd8b7a3aba56fc3a715bd309e2b685b10a2a25144a18c95128231fc2f0840d0bb500d62b685b10a2a144c3858c7f128201444f2829b0bb606a4726818f069a076c0ea8e6b0d5e00d43124c178972309a5c6cb710cf60a6c5c68d171c9a0e3c6bd4c019802305c4464c01911230046c186791b8e11b46198e950d1e2232600cc01111215a46864d8d851636323dcc29708f61ee2619c88d1b66300461988889b671a0c5c04c338ad2250c60bc68314ed30064448db311061fc460b88870a9630044428c331302174c4134db3911221544468c17110e37bc35f8db29bdf220c3f88c17110e30044428bfb182e221c60088850b1e36ce341888a986711dc2368c329b5f15cc33c4c17982e19e42b98d0d970233e6341888c982f11b423b88690fe2220c314887d06f6305c4468683199b29dc5c085731b8d31ee769823498ef158c624c17912ed31061a1834903da0832613c4bb0015305e614882698031a2c4464bc78ad2250a5d0c40302a6002a5aac2111741176e6df853716aa35ec71445d98bb2176c00545078c96141a5e1c43b0d0a2e3c464887b178214f42b98569119e2f5c5af88c0978310ec5d8c943128a0ed440f87e50146305a0a2c147028a096a58cc2b5136d2b8e46788b7119216347224a8d8d0621ea043c08710f5130e261800a95031d844dd4a7185162ac403881511a192466323842508ca2cfc217804d0142026448c4a4390ce1a2c42f403d86160c2401e49ed866234a2475c3910e1f112c25985fb889e37bc22545eb8e1e22643f0845f10ed13260a284dc87831f7c233888682fb053c0f188eb08aa113c2258153149e05f425584b3096a0f0400580d713c2) (q (ReplayFast.packedGroup 6 0x119470680e7157a05e405a8849089e11340728c070a3125a622f837b084e195c221893d01720f6214bc851052e1a0c4278aa708ee25bc4b48daa954f03d4421883f0d06213c24882970a7e00647598d50852f0a5c62d8683109d0a5e41e883f108a3704553845508ca1f3401a884f0cfa097414b82910fd6201c6358c6914692a9e07a8843107e00d44278491154e20f26e0c0f5108620fc01a884f0922211441e8361084a14fc63c8a370f99366e34188509aa705b4146834691db119c4764d398abe365a68ac54d1215344e22c884099bf156c6614c49896e032c4b34c2186ca39ca5fac38b08d61c3a5edc18d06d212225d8cca904b52e3601980d7012528a629f84330d52222a326c64d152902f631b80bc92ef1f044bb47a588762e3225ec64904490a7600a829c863700e43d2406d8cba01b208fc53f0979046631e8a288227005418d406b823201aa06bc11300d5034e069806a814f029c035408f811e01aa044c08900d5004e009811e8023004406b40d9802203624bbc7f90fb621c445d897710b92e7e25a8b9f1762095406a8d1497630c544b94b9f80ea03445058b9f04a20c8c0d74ba98fea12443f84ba7920e21625cfc0d100e6282c6898ab096ab0b9432fcecb09c103462f380cd12ba0c1c18a83130622197c4b980d1089a11446898475035e062c6818ce919be1a0c11a80ab0b820b945d44451870e11cc2284b518a7e19ba487c0a316a91bd64798e9f1b2d1b3629f86708b57129422043f984be1f7a072c0e50b561a4434586f50d9a16bc2d685a50b16235440f88ab0c92223424886a31006207c46a8d9b000e0a3c0b587e5188209e41628b5081cb03943458d530dea243c46041678146119459f40e58d162e7c0728941171e2ec444640e582ce2e3c5cf868b0dea1a442d786cd0b5a16ac2d2869305d62234072816b188209745a888d481cb3b2c0988ba7068e19dc07284e507f2137a5d3c20d00ea01c421084e509c211b42624167971e00fc1758b9f0d9a059c14c8343026a036a5cfc5a50d1616ac4d986f50d22235429f881f1156219c44684911cad2e4e3b98858971b2d9c5ed8dc10882275c05d87d08deb1a2c37a4b17962e1f3c3f6826d10452d861018b3882ef062c0bb4b4f856a1aa2573c7df15f21f1a37ac69315ce1bd433d4ae7852a0a2c5b54ad995b2220a224c34908920d0a08dc11b00d52b3e4ca87f893e333a40548236859b0b3442849a3889a114c235839692930d9472d45e9801617a44d3447d88d6268a0f5c1eb05a631220f5c253068207ac659823488e300e42ad8948889307b4659425f88f6112444b825f1176195c4678c7908e22d3c4194471847e1a3c69c4449919e2e7c419825f089221d445d84b508961ff41b98e550d16230a224c449053211f433e444988921a3c4674449800e11c412f8d3886bb060c32689f084bf001c12f8833159e21841ae88b1124a097414b87fd1032083c2244acf85322f5444388b10f0221d423d896f10321ff401f826101b60254115435d8ad22e9c4c88b8d16c2176a12fc475132611d45a5835d0ffa11d440c8833041e218412f83f3116211260c1864d184223343448ae686bb0a4423a8b7511ea1124567835c889311d447a839316ea05546b2435d86ba112456849c982aa246a238c9c91176195c238889695cf1df442549c98072232c23b80390f52232a238c039119611c433c85770ffa22c4443803911962e4c44b8e850cae22ec2b88dc7103227243ef829115cd2e4e01c88cb08e22e4c45d86590cfa20cc145829117ea20625f9c8cf103e2fcc40145358df614d26b9c4771261245e467853f1c7e22dc6f889169a8722344648e37119d325e1c8853098572af440b476f8c7613bc3b78848810f021c40f4be581e233025e4c83f0f9a20f43f5802710892d463f2881f17da2142569c7df10322fb442540e595a60cec76580e487f7060c5f2437592c63b1c1fd83749637258c0a38cc092d720643f3896b10252c1e58387cf1cb21f22583cb0704f209d43f64b07901209fc3f34aad903a200401388b492c733045e4816e89b321543e784d910111bc610886f08d57195c31d4615902a195c407412f8fb21f1c5a8877d0f9103ee615889c806b00d467c40df9856203a01acd430af200d4341812f0a8a185407d8d430af200fc576816d0532037c23d8963145a054c64b412f9a8603ec29f8dc5052a0b5c09786af046e12344b7809508aa10ca30ac0fb051e350c556842b0d5618545834aad81f626041478aad08da001c3418d731a8615b435782d9083a37d451384e116360c1460084c4963709541298de7163537d619e833102ca188412a825301b207e46f3c011035d2ab626a8a2c8a0f127c16c425981e6096207dc6831a8615e443d85071bce0d8429f8d430ada14f401a8df5155a0a2c3e281790d0a03ea556ce0f0d12350c2b68ba308da20e433e825d1006230455688509c1f37d46f38d430ada227440188c113e61f926facd830a0d379e01a88b68a0f350c2bc856d0a7a00d440f88b7100623046f8818309ce141a6e2cd730d06056a6d9c89f084a22026d2c7f5084a1fc26c6c635084e21b43fa882b18562282688cd1110dd35ce6a1856d01e935666ac882a9a8719e423d867908da350a6acc89f0fea20443eb8bbd10fd353640884251019350e00c8683006a) (ReplayFast.packedGroup 6 0x94429d44158bbe105248ccb15089f177459240d38ade0e2c4fe844f01aa034a227c38b08d6113a1fec3fd1d11212e30e8b050bf917b64568591117110de028870b154e25ec4258840847b2c5421b856d047910de58a8699124a210429f897b01ea2d6c6d9849112322a9c0518b3f086e11542f68355083e00a4617491981ea36cc34c8925108222b458a8c53052a2c34638892906f62b2c59a8699124a2c944bd8841162a24643478aa71096039248cc2870cd1086631d82191231249632e86991cbe24944568b1505320a4469b88b70d1e0c72492c699124a397a2d1c6fb170e168a11ec23d076a21044bd8b1500a22a9c586869910960c7434a8ebd16b5212e6dd80c4847b2c542c5823d0726168c4258699162a2c94478c30b19ed08f62c58b15109608f422940d38df6325c069484b896612dc2d1423d962a162c11e81530966168a11ecb150b1608f42ef8b86847b2c542c5823d0b471bec00b82070c3908f658a869902a233dc59241b188c625ea063c3910726031a076c0ed115e168c36c40ed8b2a164439340bf909606c40628b031cbe09bc59a88f115de09745208cf3164a0c1c4be8253047a0b4c2cd80ed144e25fc05f40ed92fa03b46bc423d86860d04076820904792c8623c8c22961b22542c8889096072bbc6c1884a95df06c442588f1018a2a9c13d8c791cbd12be2c88361095e22524bdc8850b222202494c8730b2221ba0d8c8f1109633cc73a88b5100206c440e8c6f04f6397c64188790aba24a444541b1900223c44258cf312f62cd41378e5f190601444d7888b147a2d9c0d84ad582da289a533c303060a002a4bdcb2519e6097442588f10b160c1c520825312f6288e03a897f8bc6201a4bdcc0f18321ae465784d1172108f62cd823c836322fc43c897b03623862478c84b11e22004432828104e6397c6c1881c91e3212c062897f11e2216a4f2c8fb112125fe062884b0b22217c478c28104e6397c6c18aa6909723c4062884104fe37444bf8b3511e221040628279154e0a1472f825d19e627945338a2310952a9e70d881294cf0bec18389e514cd23c64bf8b3519e620043f1827904fe0a1440e88651cbe0144478830705f6299e07a86969447014402c8d41031216e455848f18fc6200413f886519e609e440e825d14460b4c4784a2392fe2cd440087e3050a397c13c881d19e60974028884a92ff25fc400826d0fc525fe062826d1081212e60a859b0f8921063ee85910fb120866758343068205ac104805a900f305c35c47b984de11c220ac56f082a186a3a9c5dd0ace2e146518cb708190ec60b283b0886b32745c88c16849b304c12941df827a0302092c20903be1892090c4b515de0c8c126894a81cb0c7442580e502421fac41f8571107a15a442283610a7e25fc42481250d0a213a092c1250ea60c7421a4753824a0c746cd8eb2824b04840728571107a20fc3a9812508ca115c3e68aed10811d4e41f80e50ae220f42b4884506c214f418e884b0c6a10945868806824b20fc07281210ae220f42b4884506c214fc092842e82431d4c4a18121107d1d4e18e8d9b1d66213c21ac53f024a21443458b44863b0c7449880e4863b11ec41f812501ca1f34028846d0639036614581a901b10496092883e81b3094c49a815101b109a60b8818e824b039463f826901ca014441e8125052a2f547258845086a213c34282d71092123e2748d04886b04940728269052a2f54028884b0922210c3488e80824b0394092846d086a0fcc422443581ca09a43f5883d00a2212c29f8361086a213c248848f108510d607287eb00a2212c3428434891f1a4421ac97f1091049641e883b01ca09a4028884b0fd6392c10181250ad21ee43e6803b04fe2e5c0e181790326247c5818516824b20ec42280e504d2014442587eb040621046c187cd007609fc09280b5017620845a38934824b09a424788411a7a115c1b080e51b061f341b68051109610d404a8125172e21043c9875302f200741ac8b2115a9123e24a848f100f213c3438842886b14fc21a436d8a7e026421a426981ca201c090856d0ad215c442588450fd62f2463c883b0eaa213c0918685109104861348a230cf211ec1b6883b128a201c3e680a3107a115c41080bb100e098c41e81210fd50db633c847b13ea0db43e64a2398fe03921b6c80717ba288c1aa81790a2e317214bc38b1a6109a64a0884081cb0a5c5c780f5108620fc14b80e504d20db442880070d061f344278eb3092215cc4a08dc7063b0c744204a19836a25a21b6c0f5108620fc1b6849113e90db607a8843107e0db4158832913eb366c427436d84d228641b6884b01ca20ec41e89f502f21fac5cb8d830f992866072883b100e366c525884e86db09a407a8843107e0a5c01a8573109e12444a08b491b8e0db218eca15100d09a6410883f01ea210c212853f108e09a46348abd10a21a2c42442699b06211c41080e5107620f414b87cd04d20c742368daf109615243f5803b14310c7641087cd107a20fc23288470cb203d4421842510820c7453340e5954e31e44108847107a0394420837b107e03d4421842515961f32553c847107a0394420837b107e115c32b80f510861094147844310a202d4183825481cb211c41e883f01ea210c212853f052e314c2368aed100e26043f587cd04f2028c4108c690076)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x275c25286b90b8e1f0447d444f81ca0ff4345847708f600d4266844f118e22e443988850fba11d42b9867b04ba2fb440b8dc70ff612be728883088eb164c457444f88ea133423d83fd01ca1a3445084af102a00d456c88bf0d1614fc290885d056a113c2b98dc70dd1113e22786a88a43220c23b8871006a22fc4a18a8b0a7a2a64456844f150d12be01a84ae899b177440386b90ada13341af44af917e220c75e87da88eb03941fe846d174a11dc23d868d0a3a12bc2908549051611d4108853f09de1aaa23ac6570e961e2c40887c908ea202a2a4c51d07fa11b423d84770d1612bc2908035174a1154346867b0a7a15cc2a485a1182a255c38087c48b433874406880b1026164e06287608a931ddc32b851d043e38746ef8a55113e1f640cd886e8a4300d41fe847b0d1a142401a88010fe21f1c5d48a150fce19ec3e28c1512ae15cc380450985161f9c40087f50fe23af43e344af974a12bc3f487c7185a1fba257c4ef0cae03945d2853f0d1a19d432b88250f961e3c3a7882b08eb15440cd43fd8d1611b423b847b10d621f43ea8475112612bc01683fd112e15cc33d825d0d1e03945f6880f1516371c3f9885716ce20a427fc19d15650ff62368ba50d1611dc435887d095e11d4449802d112a11ec3ea853f08aa172427f880f07fa1a3c18e8c150516282c0d744ff8d1a069444744af88da341a23ac46d1a0e10de236887d0d1a223c23b886b0a7e11542488437135626ea21bc68f01ca11ec23687d510fa2f5412e8bed101e014414a828b112e1fcc42b877b10510ff6345846d10fa11dc43583fd112e00d4028889b11261fcc2a8802d0ae6371c523402d805a2a021fec68b08da225443e847710d60ff434187f31136158c2c78af910ae0a545ea843687fb11b444983fd1a0d10de49389ba87fb1a3c236847710d62e9434588950b1e1fcc2a4853f00e201d457c8857063a305426781f90d710c763408abd10510a4635c85f3102a20143478c690d161a3411ecd4d185508661f98cd70fce1a2c5db867d04ba1a3c0728c7f0d1a204425a8c17101e17cc21381b103ce31a4741880483cf0a440d58bb1179506c640c8309062620246ba8b611009066e01d8a1882cf30e42fe40c58d32052472f8b15018a0064494414981de374421b86990c7a1af428440b9884e12a405c844081db12dc60640c58d3200b472f81b10d320e7c21b802d1cbe0ff40778dd10d7a339a04fc52503ce1482016c699013e2d6c4bd8491089e03b459a8659133214fc212802d10821a6c3d5843715321da44578595043100b60168b0d08ea03144c98aa6818b10dc492869901da2cd40778dd1018a13fc4fb40c5889e10dc49285431532353c0c180c481db03b4016846d161903b60168b0d073e03b45ba8291019a23d401f8107080605246b240ed92e22a9c34c809f16b621040b3897a813f10dc07a402d805a2a9c11e844f06f6195c1cf80ef1ba210dc54c85930d32360c42080c5017e26bc01d897b01ea2d6c0ae809f094e12a4076819b0a49027e3ac844e805b113c1cf8437162a17fc34c80c5135e0c74016819b095e210401d809f0f562c94346896916b5027e0778dd1133216440c187b3013d12be21b843b124a10dc34c897b01ea1cc4257849116b50c7621b839f135e113c1bd86571532149211ec45712f503be34c85a11cbe03bc14a897b047a113c58a8c5318e22c343ac892881df25ec34c85a11cbe10dc07a8b5b092203bc58a8aa7164a1a3c4ed831c847b1a645928b150d32168472f84a50bda21043468b5b12f61244212823d190e24a434dc46514dd17b634c868d16b6168472f8b15086e320c492853f12f624a4248869e8987130426145a18c7a03bc21b86990a1302fc73e444f886e17b2077c4370d32113c72f80ef154e02fc66885a10d32113c72f8b25162a14241038c17086e33440778aa7023a2462284c699089e397c21b8cd101de2a9c5928b150b16256c2848c17002e059434d86250afe1c9448cc841144a25ea34dc699089e397c58a843719a202fc0778aa7083e1686494890b12f514265c885e5083e15fc30e40ef818a1a645928b150b16142459a8307050e25f4410866904a6016420e8d530b3610d40778b308a131a642278e5f164a1a6c28485a1086e22b40ce8cd10d3202fc01c8a9912322c341228525087a19c248cc19d189a0bac62385c70221142634c844f1cbe2c9434d8919086e164445c819d19a21a6405f8039153209145558c470a1219c417585c7087a044458649198d322c942d0c2170b411a7622c8064889f1a7434d8437162a1a644bd80f516b6113c641892512521a7e1b08c830532109401f8a1b01b5113e4bd8437162a210434f8579125203142278aa7047a314c2c88b0d13e622e234fc97b0d3210dc07a8b5b084a08f42c888b9089e2a9c6e3814118a62cd423b8b0d185a24a2227c23d12f61a6434f8b151b9a2cd41478c711252009c0624437962a1a6422786991232397c21b80e5162a15b42c5861b00a2107c4bd8695154e24a45ad8a0502ce2102502c6991232397c3858b14886f2c5434c8919086e397a2d0c68f0b41246634c891915de1a6458a858b0c36031405f841f140923c625d88f095df1a6458a856f018a02fc502c929069e25ea424c45d0ce1168642485911089164e2d08593115d25fe2488a0484a3) (ReplayFast.packedGroup 6 0x6e236801b0d1e00b423d87d501720bac41487230fe500b6236801b112611ec3ea887d08ee21ac34780e501720c1c3458857112a04fc6e386830a7a226c01685730fe6225c6b78d2c827f203c6058bf8827b1f4450a880a80371a0c00d40b79c4a220a00dc0b900360c4c18a800b182e1a2c183868f01ca0bac236847708f61154346813f0bfe105c2f1871f0a7a15cc33b8a99034202dc0d38883110a21a43cf875f10fe04f43f841a7816e069c062853f10da2c6442941a7818a2a6429f89cb115a227c3d58769115e04f43fb41a1911621e43f188b5155a34141c68b54827f03945d2868d17e21f0452a8bb3056a065c35f813f0fb60c9c3fc413f8d7e195c09f8dc7051615f45058ab1016a110c1bd87ef10e6163c5fd41978f8222ec45287df0eea21d446187fd027b195c0cd40b78a7e1f5c3e887d30fb20b4c3f1401b8d1e02e4175846d174a11dc23d845516ce006c05b8ba5027a1fbc3e38c2d0ff104f6072821716ce2e94394825d162e09b4243867b0d162a2c3ed83f90fa214f422040b78f4a1a34413882510561f2c3c78713105e0dec25484a7088602dc3f4855100760e8c1ab81970a4a13bc345883081331244544401b88da2e9423b847b003621bc456882d185a1f6200dc46d0d1e039405c82eb08ee11ec22a8099034200d42ff8ba50d1a1a2c2c9801b0fa2209410b8c3504da1fba00dcb6717d61e94273853f06f6150c221809f14aa0dfc589813d0dbe0f64368801b104e0b4c41b401b86f63954565801a834300d45d2853f0d1a21c44418ad9142102662368b670d1e039405c82eb08f602643ed882f0176085c121826d0ff1026634780e50d1a1154236847b08ee2e945b3853f034e310c0f382170f4a139c05c82eb14aa0dfc106871d10d221b43e884a90176110c124837d151a068404c8b22841b0604345859283cf139c413882506c20dec1d08c3b0c022a1a0d3c2ab112d02e634783fd0d1611b45d2847708f6115434680e5089e079c05c81a70c4e04fc40a87db04f21fe209fc3ff0cae083434c82b7027e21cc43487d10b1e12440518a28827f195c2d5837b149204fa106c86d0b560832313c3590b56133c32b837b0c4e2924442462787fe29245f687dc8b5717fc3e0450986b21104267c8150cc2220a220cb5f0b2508364508b5f1145069e05c81e7089e0394345853f08ee11ec23684550d1a08340d38bd5027e110424387ef0fee2ea44d587f0890f24443e4826d100911062208474834f039422a825d0cee069c23ac7e70fe22fb43e341a78d1a04fc22085db06b601d403881a71c9e38f4747444186b214fc6ac848706c712444d5881317da1f621adcb630bb5083605c81e70d32113c07283fd0d1611dc23d868d041a097433b828f09b2142415685c706b2158c696813e86b3202c4348bed0fa10ab66478806841b19ec1298d0106c504fe44287dd102e36ec3fd40b987fa1a2c23d846d08ea02e432d813f11720ab4418413f87fa02e432d81e7089e039429f847708f611b422a868d0b1e04fc10682ad162e2cbc412882b0f961fa441184910ac600ec57c89ab0e82171c416819314f50ab66e3828b12ae03642b485b8841b14fc14a8bd51b0a20b4413882505a620aa09fc0b908ea113c2ff847708f611b45b38c150516255c033817902e229c40d7807503f21ae426789768173115423d846d174a0ff41ad847503ce113c072853f0d1a02e409f87cb0fb61f5c3e984910f8e1dec4d587cf178e1f6209fc45508f611b45d283fd06b611d422785ff01ca1a2c09f88b910620ab461b84a510be1ae414a85f30be20654005413f8172115423d846d174a0ff41ad847503ce1a6422785ff01ca14fc23b868d0b1e04fc1068943165e0d642f68373159620ac56189b686b326c4724882d186e216a106c45508f611b45d283fd06b6079c29f868d0ad2083435c84a5088224345898827105a0b4e24889aa841b19dc29e844f03ce163c23a86990bfe0394345853f0d1a171c2f985f1001606541fa8a5310462df40568858832b05941a1834705a6083209fcbeb01ca1cac3d78883105e1e9410b80bb15960d643fc803b04da039c61a824503ca02640ca813e86b730541458957016a019c2208171094a16e435c8bd518cd02e623a81e7089e03941fe868b08da2e9429f847708f61154346887310d221b443887d10b1e02e41ad88251cfe30546e383638a56201a1adc8710fde1e6c5f58217017630dc1368443004a214c0f2829512861b4c5ea853d0de621bc1ad836288eb113c1fe868b08da2e9423b847b08ea164c0c088250ba61fba2c9c8730fba30b4418447587fa195c28e846d174a11ec22a8c150516255c05a806702e206bc0fc85ab0d71079e22785ff0d1611b423b81e70d062fc20f3c44f0bfe03941fe868b08da2e9423d84550d061f8c0f386b908ea20dc10b80bb1d6219ec12e85928bdb2a1432545938cb6110c1b98ae488eb11d433d852b04a511d63f1888b01ca14fc12e828b051e207448784d883cf11ec34187e307fa11b45d2847708aa129460b86b1121a20dc0f38caa889f0ff42368ba508ee11ec22a868d089e11d445d8d1f0a43221c29f85210a9322942488875135622c2290c7df110e2f542b4825d15a6371c54288331d0a189c32544cd894a1d6223ac68b118613bc1fe847708da2e9422a88750a3a)) (q (ReplayFast.packedGroup 6 0x2e441987fd09fe22ea05cc64514b500c6018868f01ca00b405c8815037e00c405c812f105e20540168c790fb61fe45de88828173069c0068679025e0684018802d0d1a139c106857d006a02e46bf868b0222037c5b3823d0fe6226c0778380847b139c6c6863a81bf201440580df0fcd0836097868f01ca08345ec422f8d7235b458d420d805a069c006867d04ba19e409781a100621a3c2be8035045e0834088894b0d160bac05a8a01018a0e0469d87e8845f1a3434780e5045e003433e825d0c6210942138dc302220bac652422f90562e4c3fa420d89ce2d9c67841b18a7e2e9431d41a78d061a2c6bf800d0cf215e429e812f034200c4016868d153233cc0a381a7152a205411e8804834f1fe43f487fd0ff61fcc25a844b06e632fa0a3cd7f001a19e42bc802d0d1a069c0a3843b16ce2a646bf8a9a834f20544088805084e30aa090ccf3153235fc090412f80621a3c072802d001a1a343458683153235fc33c867d1302001c29e81a706261ae425284b5025e15e467981218362048440e4147828e1fd20d8c1b1041a385445c420d8a060e0463787550fd906c67438860825f03944c082190a7a08fc2be85ff036204bc10642199126225444d85911bfd04be213812e841b21643be87f4825f2604072812f037f21743be87f8825f2604072812f12a634420d8c815102e1d2c3c588110c2a295c3f3880f0336202a0d3cc17100e0c540058c4f082e104c2be41a18d1e31a43418031001a1a2c34780e50422205440e86791302001c29e812100321682090c8090e5a25aa018c00d0d161a3c07280310c5a084463489810d0624c44048cf3036100c6345802d001a24c40d389810d0600c440b88c70342230a018c031001a069c4c08931005a04843458d7f19e606fc404812310c106fe34780e50efa06c634780e51032294c40e41a7801a00c4498802d02421a2c4028831024620ca090cc7f0fde1fa400381a702421fca0d3c43b19fd00c601680310fce1a2c3fd868d0fea08fc0d887f30cb61d9c3f8413f8cb61d9a018c23f005a003409f80311312069c345800d1262079c0d8cc7f001a24c433e894b096a38cc5f281be834f1a3c072800d101e24c44a584b502a21a0c719881d0362002a018c23f0062384c243826118f22022018c65b0d1600b43468031102e20443b3880c80631a0c34780e50d1600b40068679126214f4018413f801a1ae434186790cfa24c429e825d034e04fa0f3cd67112d069e016868b0d1e00c407241a18eaa217a0a3c8a50246228a09fc00d04322072018ccf30c9a24b473a402d801a1a3444f802d102600c409f81470d72129425a88910cfa31e44c0842704ba1f6441687f70176196c0d08c7f165221ba0d0cb651159051e018800d0fee260441686790a7a171c0a3868b0d6206844988c7f0be633040b2800a834322b454c8c46828f04fc34588af00621a3444f802d1026003403a84b9100e1a3c20285f10d06039464888ad130235fc1088891161e20b209fc03101720c2460b868b060203940168813001a1a0c6bf88b519e60adc33e8d2b18f902e6184830b0016305c00684171a4d00c60168813001a216c018868b115e02e41898315182e002c34188b5000e32e44588417189d02e634580b900ea201c2f185f10d06102205cc0b90d7212d4448802d102600c4346889f0d0622d411f800d0cfa28cc75e88808173171c018868b10b600343418679116a14f406287f715f222c42f285dd0032002c4568a9910de03b44f240318d1e039405c800d006102e605c8683116902e6016885b1aaa22c435f802d19ae1a2c6af402d8d0622d40068971105a25bc34780e5005a22c4018c9311b6d00b63fb877b10b5006e61b80e4801b1a0c34780e501720bac23d8031027e0c1c00687d3104e1fc410b8d44801b006c05c813f0612305c185800b0be2003414a8307005a1a2c0288cf308ee11b429f847b028e025411b8239056227b4675840d082214ec2708373091a1aa4361414788ee00b4345846d174a14fc22a868d175d04fe00d800d00a211dc016868b08da2e9429f847b08aa1a3409f828b01b216e447f8935012a064c0a3885310aa216c5d389aa828f08bc4d8853f164621a43e988870f321fc209fc68d08aa11b423d847701720bac347801b0d160034028802d03420dcc09f81471ada0c5c4b985f30a75068658b853f199a039474a86c3056a152435f8a311925051e05c80710cee006c006847b028e1acc29d840d046a08e409a8cc6828f1acc640413f85d62c5c666868d027e1acc298413f99e6039429f83731d2a1b0c5298548805b006c00680510d161a3c05c847708da2f542b4868305160a542f68d6d123627240168d7b028e3884270400d80361a3c07280b908ee11ec2368455001a0c1c1898315001617c43418b0709b204fc5ea824b14f504fe3468e1d08ea0d6409f81a111022fb440941a18a7e1df44068363102104fe29f87d706c61f4a018c01b08da10dc44d400d827e1a3c05c82eb08da11dc23d800d006220a44138825100a3824416403198d20682006c46d174a14fc23b847b08aa1a343eb87d30fb200c4006842f0fbe124401a87e28343068413682630fcd068661a86da801b1a2c23b847b0fa21f6437787dd0aaa1634006413f803602e4236847708f62f5414d856906120d6a016c9c70841) (q (ReplayFast.packedGroup 6 0x22da00cc9410ad20034576800716d61a4c618400d801a00646d786790cfa15dc0168031129603c40874031803200b4003800d1b5e097c6c1867d053219e42bb803f04ba0fcc5b380310d1e03946348077012e1fe44178b7b102a080c29f82b3044e1eb45e68324812f31a42778b67036101de34780e50d1600640168007001a19f414c867909f21a345be853f025d00c600c802d000e00341f9868b0cfa0a643fd88b90d1e20c442f877301c900b600680190cf215dc1f98daf005a25bc4c0868b012e043c57480b70d1a003400c8daf07e619f433c853d0aee00b4190896f0d062604345868f012e043c03b8bf115d212e4634825d01be00c203bc00d003236bc33c8577012e043c016898112de1a3c634868b0d060c8433e853d07e61a346608ec70d720bac09080ef00f6043403b88c301be22e203bcc6904ba01dc3fc8729105d01de5b38077114a0fe43ba87fd033621d2086ca91112903be08680ef1ade2252090c00d003236bc33c8577012e043c01689810d060fcc60f8aba821f12d42258a071981025e347802d0d16003400c89810d0625bc19086790aee14f433e83f31b5e1a340ac833502ca025c35c85c7021a112c2268405034d04361718a4701df03bc1fc87fd10ea22ec728883281df31a412e80df10e21f6c3fc882f0076117c37f4097801a006433e802d130225bc34780e50d161a0c12e86790aee14f41f98daf096a025c5f840df80ee21cc3fd84af0fb901de27785c901be192403b40b7912a224c3f985d31051025e5b38ae90a7e2e942848895063a224a03bc4ef1b1a23ec55e8b6880632d9c44988710fb61fe44178d8d0076117c05d8bba805b1a2c00c800d0cf215dc1f98daf005a12d43478031045e17e41ba4031896a006400686790aee36bc0768c9112c60fdc627402d801a00641f9802d112600c434786e880630064006867907e61fe442e8daf0fb615dc438867d04ba0a2c347881501ca25dc0bf817b0566117c01d87af0e561db429f8883012e2f740ae8076805b006400686790aee0fcc6d78bb30032003433c85771b5e00b457087fc805b006400686790a7a0fcc6d7802d112a225c6b7820301de341a016c02d0032003433c85770a7a36bc01880b710ea3524341887881df1afc30240b7805a00c4346800d003236bc1f986790a7a15dc1bd865714921edc0cb40318cae006400686790aee19f434688a310e61f742138e5110620a2c347881701ca084434188c70c9218ea016c019001a19e42bb867d07e618dc01684ef00621fec42f87dd05161a3c40b80e5016e34ca016c02d001a00641f9893a816f0acc5d5402d801a006433e86790a7a0fcc6d7868d005a1a3c072403189de20c443987fb112a39443ee402d8c6e18a412e802d051635dc01884ef09e213cc3b887b30e5e228c46187fb112a217c3ee8817012e043c36486cf0dda02dc57c859d0b3e04340e340b78b9e37da018cd770c52224c3b6872b0f5e228445c88bb102a1f6c42e87f9012e13d427b858f0d7e043c57c86c905de172c47b402d854a18dc31a862f0c521dbc3748dc280330034346802d0062171c0a88019016e25bc6c189710cf219f429e825d01de1a2c34780510d0604f467983f502422e9432280e5042e051c5218859027e215a0a3c0e514a62b9c106845b0a4104f605b8d83001a25bc341868f01ca25c40a88d0a8243208c4a7883281df02dc006867912e225bc00c81510062171c016857d006a17942eb860f182e136c246868f01ca25640628645169e38b205bc01902a200c42e3802d001a1a3c34586830d6219e429e812101de17942f1860f0016136c271816302ca123410c8dad016e30ec09e40ef81de0486006867d0cf200c435880190bba17cc2f8852b1982002c0a2816302ca0a6a077c00d0cf215f400cc151005a0034077896f0d1e1a2c00c87a9130231a43418147101e079c3f940ef82a200b4006868b0d1e1a0c33c867d00321ea4072853d04ba04844b880ef1ac106860fd85f482a3003425a81a11a3a12d4006844d034225042b8800d0062054433e84b5005a06fc00581fb0bde1a0c3478cf3192203941d784db09c612340788c4f18a626046bf82911bb2294463788010fc624ac44541bf8d1617e20d0c00d006225040a884b5034217cc2f8894b03c2002a0d0c00d006225042be8151896a17942f1860f087d00c6006868f006225bc6c1897102a2068425a86b9192208bc4a8844d00a2369a0d3cda1072d06860a88031001a25c46c1802d03421a0c41b88270c8a20a4412868d10560d84248899a834300c4006896f0d1e0394016868d0d16068442c885710be109c274853f152d06860df8d070062360c0df8c1f0d1e00344b8815112de00b433e825d0342069c028822f094a1a0c43c8b290fc506fe006868f006225c40a8896f1b0600b433e825d0342069c02880e5037e08363f98c4b112d06fe0df87c70ef60fe20dfc2ed1879069e07288930dc221720d0c0e5042e14742738e5305da06fc176851d034d0546347800d006225bc4b886790a7a19f400c85711b060544016825d01de06820dfc7c7186a1fca0d3c2170e5106863418d6282a3003425a86b9192211341d78151189d03be346864501ca03bc5bd8db90d1604bc17686bf1a8d04be42c882310ae217c2138d9e81df2d9c07787ed10ba2f8c41140ef96ce) (ReplayFast.packedGroup 6 0x1c401827b11a502f600388d28173097411b4077907209bc40140318a26388c2e140098ad60022011ccab18c6095200ec1db026a016a00cca671b09003e20c83690789001e00388cf003224c4007881f000e233c46080190a7e037c4018daf116e37c451f400f911a001c467803511aa03d4455849102b6006429f80df10f6003c51e8daf0fca37c451b400f800e233c00c897101be21ec40188c10aa22274007837b0fca26442b989e68033223400388cf006a235406f887b10061154236847b113a2e943f28019118203d400788ab0922007440f8dc70ae622dc6f88aae803b233c01a8ebd11a9006606f847b0fca11b44468007119e15b4028854501722272007c839113a3b0c00c40078bfe003c00e88b70d0a2354446802308da0fcc07a88ab0922001c4c0897110ce26cc03b4007804611b433e825d0bfe003c44680070fca1a1446a803118a6207c5f6869301c900c6401867d04ba17fc00788671366080c3a6402381be21ec44680070fca11942ff800f003a22dc342889d174a008c43389b3006220e456b8dd7017615a45ea829b13c617b2018c89d111a1f9401885691b8e02e62ed881f032e069a018c7e5100621ec44688d501ea22ac2488a4b103e0a2c63b87c480472e9444e80df10f6223400387e508ca17fc007801d116e1a1446a8023128a0a3c2b488c117ae03d41bd88ab1d7a2a7440f4023974a227406f887b111a001c3f2801d116e0064460856917810066705889c800f17fc00e88b701be11ec00c800707e62d2c43d889d11820dec41c88030ac61f0c39d877f10ce30a431b8267033a02f455582f505e61b7c2e68526803b17fc007801d0d0a235200ec8030bfe007405c802318a6207c0c1859701be21ec2b18a2f1119008e2ff801d017213e406f803f00460a646f88d9901b6025408f40238bfe003c34987e5100603940118d81103d008e27c85ff01be21ec4018023118215f42738dc701f620e2011c5ff003a02e414a889d01be21ec3f2845f1006165c32284f9001e008c4468ba50062036447f8691012a2cfc4554031913a117c2b187c30e761dfc41c8ad7042e09b405d850106da090c27584ed0d920be41bb8442803b037c43d88030ac6165c32284f90f861dfc09f888d1be204f45d28d99149a125c24a80310fca14041b684eb003a1412018c5ff09f21a6409f80e518f200c209ec0e50d3217fc09e82cc827f223434a8ebf1155037e06f881f057a15e4007847712e231fc349896f16d5037e10f82bd0af2003c3428bf311a902ce02c83ed1c3d008e4b784771be1003e44688cf00463ae446a815b01be219c007853d02821a242b48577100630c443d8203000e1f9409f80b301c9050646488b7122e233c0a0881f119216342b88b3c82832324493887b0ae237ac6e7413f85161f140bc81c48167207c06780b2801f056c34480e501be250444e88670cf637843f2800f1b6a371c059881e801f039410b800f019d037e46488cf01be0ed44a0889d178622dc2c681410361037e29e80df119222dc27488cf0b1a200c6a1864d08ee25bc40f40df8a7e2f0c2b4889d02b22302011c53f1192233c00d858f027e02e401186a901be051c29e85690aee2304401815110f505666298c451ba5054627783b3188e22746228838828f25041da8df91286207a06fc0b91192233c2c788b701be38d40a0c4e908ee200c0a0855702fd037e05c80df02b614fc46488cf028e23040a8828f052a374a0a8c0b90562037c0ad815108ee233c464814711821a6429f815d005205640df834112de207c6e982b705f603920dfc477119e232405c8147118214f445b801b037e071c6298bf2838f2f5c2c28355184a0ef20dfc16b02ca1064209805b040a002a0acc349068631040f6805900aa128c26f815909c905760b68349068631040f6805900aa128c713864f02b32a4c0aa84130989054646788c9028e23043ae88b6828f22dc2b88e3481bf03d434a80e5056e037c40f40238172124435088ab01ea1a54011856917aa25141da894304ba31a43f28c3f103d008e24888ab01ea31fc011413f9192233c2c786990a7e1a8c24888ab01ea1a543c4840b01bf04fc4a1401b82ba0034464801b0d32163c0a380df0a7e22340df8732828f056400681c7047e23240a381510b8e250c0eb8b8f1a95075e48b8b530a66069c1ad80751af5071e006815110722514006801b0d3223240ae80df0a7e22344e681bf8f1212444d2401b82b2003444e814702a2171c46a8de118fe06c400d88391b8e15145a985db034e06a41a68e4c836322344a18bc30a89006e00688d502a237843f28159113a219c344801a834f145c0b88b70832f0d545ee4159928205460ac800d028e15a40a8891682ff193440f417b9b6223020a3c15d028e00346d8415182a2057600688ce82a305440acc00d119105462b885c9028f0034460413f8ad215c429e88c9116e13a457140238d1a008a09ecc530061008e3438022825f15946614121860e0a340b68d5303ae0d0a086c2d701e3112411a40ef8aca0a1433840df8d8202e634c800d136502de02c85bb048d025e5cc84730196293c225408788ce19c2016c02d10362024687881d0d7a021a016c02d103d021e3e488090d8e203203bca4b103d00c601888ce803328f400c40318062235200cc019001a021a018c8670172)))) (q (q (ReplayFast.packedGroup 6 0x156c0418179038e283c36c4019808a011c02e805f00c2010c01a8727010605e400c8b950aae15743db8d730f3500660228061008e017c021805d038e1b6401a872700fa01fc00c853d0ada1edc00d858d0c0d0066022804700ba017c0308043006a1c9c00c8557036e1edc0de80510f150066041817900fa01e40e0819304ba19fc22a803500f201fc29b8dbf06e60e943cd87810f0609e4136827f0f161e3c00c8796806b020c0bc80850f3603ac3dd80350f6e158c0e28b94806b03ac3dd8569006a16643df878b038a01ec38589410f2e1e0c3cf87a30582088a0e2c25d17a903ae0f981c501d61eda0f9c0850f3615940f9853f1b2d07ce3e1808304ba09ec1378281050a1e2c3c787970f0606340c5897d1a0229042448b1100160f2c1b3838f06a503ae042879b0aca020c0bc8b950ace020c13d826f05020a143c5878f0f2e1e0c0c68a4109121bec4e385b30c350216042808301d62cb42ee87c283c3257c0c7cd9d031d03ae0bc80eb171e1eea075c7b70ad6158403e80790a6e064c0e04085871202143db8b8f0f761584041817901d5071635d822681d701f403c8b9503820974137828103261e3c3cb8a6704a502160428d730f7502161c28083122615ac3cf80850f7e16c42898adf075203ac60d805a81d7015470f816b0e0a308a042c38b0f46020c48983850ad607143c5818d0316016c054808501d6014a042c25d050208dc16a879681070114030804700be010c02e81c70db2020c3c5813d0f7608643df80e1010a1eaa0e2c04500c2011c02f804300ba071c36c80e10f5609ec32181e10f6e07141a7879a810b04f43dd80830f1609ec32182190f7e07843db80850aca1e6c3cf81c58ace03ac4c580530f061e8c0cbcc490df625d2075c41f0d7a1f0c3cb85dd11e20d7c4d34085827a1eec041878b04f6190c10c87bf03c21edc2b3807d00f21f0c2ee8b470a6501ee2b6807900f60ed46b987830f361e7c051846501d5020e041813d0f75020e0228061008e017c021805d038e1b640428203012a08143df80830e4e03142ad84e9032e083435d87970f861edc1178783052607cc0e2879f150e1e6a117c07900f60a140754197808a011c02e805f00c2010c0418727040a1efc31e808519bd020e10287bf010a065c0418ea114bd065e10686bb0f2e1f0c3db85dd0ace0fc447885310a2e0edc0cb834d15be0d7c60b420584060254042807900f60814117820d0f2e0b5c11a829301d61e0a117c205010a2d42102c25d050208d416b8796840708143c18285045e080c11782050f060a140428d7c845f08343cb822f18ea1efa117c20d0f2e08143c18285010a0114030804700be010c02e86bb0f861edc47886fb1b2a2cc4578856708e21c9a102c2050f2e0a04106823b05620caa106c6bd044d08161498238838b05b423c84190c9e138c09c8c16810b02141378281050a1e3c3cb8783037f07140df87a319da1e6a042c65d008a0184023805f00860174102820d037e1e6c11787bf047a0214393423d82fa15ac05585bd0e3508be0df879b041a07143d18455038e18f4117879f052e31243d3849103ce25d437d89950f6d079e31e81e6845f19740be420d838a1e8c22a82190f7e1aec35e87c30f6e1e5c47884b5135a34bc2254205840a0834113c7bf04331a0c3e1420d8cba1af43cb8239052605f2102c65d00fa081429e85610ab615943db87ab0f3605f452f851512260a4c14485b1196a1e5c3c787bf16721e4a102c66b04071efc11d82b105ae0cac3cb41e7818a1a8a0dec18300fa01e40de81c104e609ec13c855d0f2e1eec3c18c830f35077e2d281df17a5078635d899483bf1754348858907ba0f445c141d78f1609ec5f741c9801a001a0e3c68b0f85071622c879e837f118c3cf41b585262efa0d8c6c70fc903be23480ee81ff03fc0818479007d069e6578c16802f26b42f1863902ca005a0cbc6b91206105c48d417f80e223c4403831505e105762378c1c8283179460b85e3001614540a0851882b71de439a88f882b3229c35e885882a3231435e885e828f23c42d1414182ca38e434686110c1e197c1d840e3851a0c1c4d686b90bc6038a09fce41139104f600687c28273081c0b68bbf068e012c034413580b20154251409d813a001c6e488d51182234c401854f1ad6223409a8ecb0cd61cfc2c1816d0586214410b813909ce22dc48980da8273200c0ce800711a6153c12285250ce202d421e8455113a04e40814135911a02740038dc9118204d444e8237027304dc053805b07d20f7c09c850f10f504e600388d3069e200a09ac00711a602e6401854f0e21027612e8803000e234c13d881f04de20e414287e5023e22741408867017233ac1ef8139091a0274446411f92ba31945b6409d800e234c41c87e5023e05b445584250586214467583d705622304401854f1ad604d411c8191013a23245208ab10dca160c51381c9098d027627c80071b92235446988030d4e160c27788ab084a1f942a787c3013a10bc49e81b5043a086c09e8cc903be1d6209ec73b0efe21ec00182df023904d60038dc915e502e6401800711a609bc41c827b103e0a143f2828110ce3724246888d02b602e4579811f88c6116443d8ced113902e6401800711a609ec05c881e81f7119c6be40f58a9e200a06fc0531139036e1a7887a81b3) (ReplayFast.packedGroup 6 0xac00c86de80c700ac00c8062845f0064365422780321b5a111c55111f5086672e8b770fed08362f28110840b1884034820a83af15bc5fa41c188f239ba0a4c839116e04e63dc880281e32914426409d8dfa2132040cb370101025e53f8dbc806b12d42254009812e027423980090a7e197414b80351ad22fd204bc293013a03e40b68473012e12ac0a480f0812f0274149809701f305b423980f91845025e32e809d006a14fc00480971b2e33ac0b68473052614f46688ce902720d947118c40812f197404e803502da14fc00482930832365c668836908e614f46688ce907760e0c09c4035806a05b42398293012e04d407c8583188224dc20c8cea837f153c45d41bd99de016a09cc0a70eca040a04ec0350012027409c8293037e071a09cc293001202740eb868d0e6214fc01c816d037e0704338853d027206f46c581f38a8e3a7a0decce9037a192c0538373151e03fa0ebc53f037e02040e0ca650d7606ce5f388968103197433880810ffa11c445841398fe6158444b409d806a002432e81d7006a07cc20c864f07be0fb4246847902da29e4271805902720704149820d0d2e244c04e82190b1206cc1028238813b0a4c01a84790c360eec2ea8b27002a027210cc5d90c2205541a3420d852600d40f984190c9e12341618237040b0254101c89d171622320f9c479027205b400481f3184604d424441f38cba075e2c181c68273197409c811d0d0e160c09c811d0012071a09cceb9052612b4258800b0272002432e86991bb6071e29f81c70fe6265444b41c78a7e014c6cb87f10ac2221a09cc47902da107c09c8c22838300241498035106e18f40e08d970fd214f42ad81c68383070441b403588f200d20e3c561105a00bc41941498832126426e4009801209bc0a4883881e333ac0784149801209bc23c8035106e05b4149868d037e071c64e814909bd071e14981c10c7a05b460b830906860ac4675841918ae193a0dfc16d037d07060b686bb107220cc0dfc1a70239064620c864e83130d240ec8c4080131fc4004845508b21fcc0b681890322200a04bc16d0526137c04b864f096610640058ceb1425064625a84de8313002422a87f1006a05b422c87f3052603e4401868d126e052609a841919d6310207cc41f193a04e4549403582da0a4c01a810c8013184c3f8800901f206440a48801123a0a4c11a81890e6e016c4d480950fee154c3fe85b70d0e07020a4c0f90c26235c3fb85530ffa071c29f86a30fee1fc429f814909f606fc5fb842e832303e43098009052608d40c881d5036907066d287f50fe214fc59f84331002123431540f98c2600241498235046e062c0c680a70912244c3fe87f10a7e2474480853d0ff2271c1df80f9129106f62b583850c9500260de8ceb05ae2004158865d06d214fc35286a70b1612345d48ec9001205b420c8479075613741dd84ab06a106f616b880119d60ac43f881bd0ff6070448e41c7891a07160b68b2083831fdc29e855319a21ff42ea841b0b4e186a0dfc7f70aa6334463087fc837b27a43fb402b80561dfa09ec2090e09021652080838df63392017c91318be1222015c75f010a1de43a3802b0e9e09bc0de802f0ec604f40e0876c805700bc3b1813d0eda00ac0e0875a805700bc3b1874700561d2c04181bf0ebd020e042877901060a041838756838312d447e41bf810a0d3c3bc402b8e8e00bc3b1875f010a1de401c813d0eda09ec01580af11fa06f61a7875a805f1d7c0428779007200ba0dbc07b024104f604287790efe1a2c3b884ef0e8e00e42a7836e81d713046464097896e336a041c28504de020a042c00d0efd020e3a185e70e9d00be21d8459005d01fe44b8711110d01f62b7835e80f3209c22c882880c3368c435846310f9017e28b834d123d017623380a309f9014629f88f2808f0e2c04b4045816a0ee200cc0190f0d010e2dd862a806b28b4611401b85ae34fa00cc22700ba017c02280610086011c00c8b79027a1eec2a7863d00f21e2c13d867100a21e0c09e87bb00f21e2c03f86bd0f2e017402f804500c2010c023801916f2153c01a828d003500d622a813d0f7601fc35e879702da00d43db87c3195e305c08e8c9d0f3600fc20b845d020e265c06587a280f304f43dd807f0d7a1e5c01a87b70f86017402f804500c2010c023801916f2153c03e807900f61e3c13782be80a301443dd407b850e01ec334407f827a1eec31e80350f6e1f0c02e805f008a0184021804700322de42a78d9704ba09bc14082850f1e1e5c3c1807b81c62b5460b403584321efc3e180350f2e17fc09e87bb00f609bc142878f02421e0a03dc13d0f761aec31e805d00be01140308043008e00644798b78806b04f43dd82190f7e1aec31e805d00be01140308043008e00645bc828111e5006e3c7805d00be01140308043008e00645bc807d00f2098415f4019808a0184023805f008601740e386d9010605e401a872709d200643dd801b0f6e1634482401b808a011c02e805f00c2010c01a872700321eec2ad801b03ad0146233879e8037006c3df8045008e017402f8061008600d439380190f76156c041817900a22e541068797050a263c3c14051808a011c02e805f00c2010c393855b0c7e365c1378281050a1e3c3cb8783037e330a00dc045008e017402f8061008600d439380190f76)) (q (ReplayFast.packedGroup 6 0x21fc13d834e805f07b41a488a5005e1fd418088a902b2204400388a7065605fc450854f06da21b4198c41f0aea186a0bfc349114a00bc18088a90642001c45385670b4605fc455432b83da0d24452832b005e17040b5834501c222aa017c89f0fea0cac18088a9005e0d2445281ed000e229c23888ab0222201c447820708c20d641a2432b860222a41a488a503da0564408832b083e21b4198836d805e001c4538e0308ba22ac088888e86630d24452832b083e21b40038331114d0cae1588301115200bc1a488a503da001c45381591022190c195858b00960db444f85c102d6139422a8671115614f4070862286db1fd418088a9005e001c45381591022156c1fd435982da1f5a195c349114a07b43108207100e22aa180c349114a07b41b6832b113e16c464a85750ace21b418082d9083a18841038a93111e22842528007114e1cc459543018b620d64180432b83da0d24452836d06560dec1ac84d10c2e0d121bdc32b069222940f68007114e0b8c357842b02d60d0c272825d08aa11c43fa432b8692229400388a702b2204416c849f083a16dc30d86210a7a0cf43fa84e504f60caa1b6c36d05b2127c20e85b709c20cf4310436d86a20d64215861715d50d6620e8c9504fe1864684435185c61abc481842a86930d2414842fd800e0bf44534349800e229c0ac88110c8600bc2ff834883db001c453815910220d640f688aa8657115470142fd82b20caa11cc2fd11bd07b60f6830b0612305c0058683000e229c0ac88110c8622a411c834912b6188c29e867108aa138c26d816b07da128a1a4c007114e229435d83488473001c45384170826229443686bb1a7107b600388a702b2204432181ed047222ac185800b082e104c452886d0abe1a0c454832f8d76365a11cc2910472229419b81ed000e229c35d88ab182e39b4271432b86a2204211cc1ed0472305c455430185c616c435742398fea0cdc0ac881109c6115445582eb000e229c52e830110562a7c1bd8aab08e2064c4508ca3113d056600388a7052200bc19588a5115601ec1c088a10bba23c41ba836d06121ad411c8333065e0cdc3fa823509c6103422a8ca302b108e61c088a111560cac45285dd04710db619588a5000e229c14888ab0702228447883750bba00bc31e88070222081c03e837f06da17ac33843818656229400388a7115601ec41583810b8e175c45184ef1d521fd21c0c32b114a0a44455807b105600bc1c0838306f508e600388a7052222ac19588a500f600bc31e836d047219c21c1c32b114a22ac03d882b033a1fd21c0c32b114a001c4538291115600bc31e88070222081c447836d06fe14a43eb437f852605b4657437b800e229c01c82eb060225944214375882e10740058ceb135a0c241038dca86df0c14410436d8a7a0cac4528007114e2b6c43683318aca1fd2195c291000e229c35d802f0c7a0d2211cc32b10fd010e02d87050085056608c889e805f0564017887e82b30d8c00388a70d76056445288ab00f620ac13787f4805f001c453836f0fae0d8c198837506da227c3fa802f04710dd600388a708b2118c233888f10da0d5c3eb436f850a1fd21b6c007114e18f466f87f48663001c453833110b100be3fa8007005e229a1b1c811000e229c1acc27b0fe900be29e85610aca2294017886c832f001c453888f0fea0a040cb435799da00221a8c643069326543fa419780a621fa06ec3490fea001c4538d9701ba26542a7889f114a065c4504349800e229c198c2810fe90cae00388a708c6119c43680090fad07d60fa82ae864f1bec66e41f583ea072a192c15309910c762e08bfe862f16c45e88567031a343217cc53f0d4a1aa44fd868d0e0d0bd66808e4300150a0e1418ea283bb05b414482c305f60d0a09ac8710aca1fe2070c2070c1a201a006c00d117a00e4184830b060e04d460b800b105e05b40b583370bc6105c3ed893f0c4609c42e0842b0a7a334c530813502d60c24185800b082e0cdc49f842b117e00342e088ad0e0622f419a833103ba14e411a881501c21fe209ac3090616002c20b8c1709c204d4184830b00160cbc025893e826b1fe434683090616002c20b8c1709c2178c1718135117e138c183882f0602211c00688bd04de0be417a83ed102a128c1db81370d1608dc2e283330a1a188a17cc00d117a0c1c417826f0a7e0c24185800b082e305c27184550bc63a6430d42f59106087c267847905e70d3c43840e18b52038445c42ef850e107420b8a6710410b8e703870485bf04dc27242d38016105c2598318859b31ac19442bf802a0e5a0f8c40304ae05544b9417583e205d20b8c171035d0af61c78932855723940e3429b8b662d5a14cc05b19d604dc11b41278202049c04942978aa6365a14ac159052322a434188aa851f15bc2ee807d0e3d08e643f853f000e229c48e8d970dca118c137886d111e33b44154007801a197400388a6834708e437581a285173b3c28a41df8ace077a13fc2d90d5d09ce2e3822284c701d42f18d9284c301d40388e4e84bf3b4c6a04037862600da123c9a10df6323c005424387d614446a0423f96821ffc6c48834844f1d94226419b831610a20adc23f044d006600c815a805700ac00c819a8093006402440c180320302001c02b0005008600c802b004108fe01586c4847b00ac00c88f68473) (q (ReplayFast.packedGroup 6 0x1a0c0ac8313042a005c1d342158e2a05f42f9858b0a5614546598415050e08544be441586260e9e14183f90ce50c4e5fe87fd0aca21d215ec413025e0af45e58806857b0af40058c8f035632ac2b5825b051232a215ec071100d09460c6825084c7177424a8e6b0ace323c0d4851318be002c1a68d7b00660e9c4be8d9282b3162c1da8409089e177424a8e6b0ace323c0d4851318be0d340ac83950016244c128c05b01522e320acc40319ed04be341868b060e00dc18986b3062a04bc1da8409089e3374131412f806e0c543598313060e0bac34786830d16104c1288cdd04c604bc0ac88950b1e226a0acc1590b1e2ae442f86530ff505661fc8bfd10ca200443c828102b104be341812e84c739ac2b382bc825f162c20a84870992133c0978263112d133e1318874825f1af431e845d025d13261318860890f098c3fe4415919a098e20b826284a3162c67980c5116a105444d8879100202fc22e8470815f00dc2f880af07260942131c56718be098a128c25108a5113e1e2858f076d104e3478683082620321bcc4ef0ba20de2209c121103a31ac1d288090d7a0ca40e942678a9a2122090c53f074a104c13388190d06122c09087e70ac2103c6cb426788260c1c133848700e212ec478844f01aa31cc4d184c5802a06ba227c413090e1f9c1d28a41081e1f24227853f0a52203a243c44f08260c1c13387e70a7e0e94075800b101e081c6a987c9081e14a2227c413060e1f9c1d285650a9e202c40a878d11e23482209c7e7074a104c227823f098a15942a7880b102a107c03e8c1719ed113e40c81d30d161a0c40b881d09161c844064413874a0c241858c990826327c26284c91032113c243855f0be2337440544c98a7a0c2460b8c9906160e9434585e3082e188c30d8337041213843f385390aca153c40583271029104e1848c1719320e94209880b047e1f9c2b284c4898f1b944064413882611e464e44c58fce14fc1d286710a7e0e946cb8455100a131440c84c9098e203a264c68b102e0e9401c84b508960dcc55b881519ee0e4c64c44c58bfe1312263c45910191316341848a84cf0c1c511424d8bc629720f8c8e30772099c1e841a3819a23d40f88b74818306a4126409f82d2127426e40018a4a027c0d18001018100ae32b802a83d70a1c0f544c388d6147a222c4250889120624084c48947120434b43d58902128a009c4810025046e24083d4800f046c0034117822e001a258c4b1000d12b62568006895712ac003449d893a001a24dc49b000d126624c800689831a540034391802a0e44325402b8aa200aa0a0c683028106560388194888b2a8c591439992660e621f2c3f11aa102162b78084853b15bc14e43bb869a261218dc31b07690d2e222834a8647130c69241c1815e0c8a08fc289023d02ce0e083ba8133191c04c401f87ca02ca001c01f00050f361e680bc897f0a1c5f044af8ad6252224bc5df0ded0efe2b583be892b1774651407980f20ee20aec4b702b90f061e083b689173b541d244879ce20e92241ceb7078d11fe691838c88f729941da44779b22039223acd8b071911ce6c783c488db2ad407244659ab60f1213bc2770179117e49083b488b72ccc05e445191c20ea2227c8e9074911061a68ade887f184c1e842f185e20f1a058c0b107a110f6245800685f3151c29141c983920be221dc1c911b508fe0e4823e886f072446e40f1839203c200cc1c9003102760e4809c82a307240a844338392378a215c1c9179d10a60e486f8884307242f5414f8392053a0bec1c902f9106e0e489088817072474844098392397a186c1c906190ffe0e4870887fb07246b843fb83923572048c1c901210fe60e486c087ef072458443f58392160a1f9c1c91ad5078e0e481e287e3072465843ed83922c2a1f5c1c919f90f760e48cac87b307245f442a183920a82151c1c905450f460e487fe8793072439a43c78392218a1e2c1c911890a7e0e4829e8773072441a43b78392232a1dac1c911a10ece0e48876875f072444c43ab839211fa1d4c1c911110e960e4881a874707243f043a1839216021c6c1c911790e0e0e488b2870307242bd437f839215fa1bdc1c911b1022e213808b09050db635e891486c71af4335435980c219c21a4c54f14490cae73181c9097d03ae08880eb0bca002a180c0a314d9074e346800682e705cc0e9428b8cb228e2130c28b0bb609840d642fd82ea194415740e581ca21320adc3c9078e056a14ac289000a30cc63d42918bce00dc06684c108a1065e1c3800a81bb14fc6614017850e094a003c007002e216414a8197002e216406e882b1156001c14a88a710fe381436387d6851f107c2358c4e81bb001c453887f0c82005c42c826b051e19bc1478007114e21fc320801710b211642338463111e1f5c06e886c851f005c42c8007114e1af4148417f883e0a3a0acc45d0ce500be20f85750c45005e0ac83631156005c00388a7114a00bc35d8683115100be00b82fd1149005e017817f03f6005c45441fb8c1618342db842b05b212840b5834509c207ec0aa84070015005e017817f0c1a22ac2f285e3182e002c00b804b076105fe0178007114e1fd40bf854f11421774455417f800e229c0ac881102fe21b43fa827b083e380c4558455086a21fc23387d683db2bec13f417f82b2204400388a70fea) (ReplayFast.packedGroup 6 0xd4c12d8253006603240bb40a582c2063c0c380bd000e1a3c00981d3039632ec01b86b90bba179400583a9075e108c29f848d0b16016c08d812d026e338c1d181e3142a0e945cd8b8d141a02941aa85751305072e02c805507a9063e0c3840882c3004c003858b02c21024341818f039603b468b84d308d60dfc30d41cb99f60ea424d84250706123414783b3029e29ba0c7c3a90936109429f848d01a6102c67d814f085d05860c3800702c2002c0a080bc82ef05dc15141618b16001c0c7833f00e203540e5816107aa0fa405e803705ce14620b0c161025a055c18a80bc8397001c06a8013076a14fc24683c7039605840968157061a02bc07283dd12a9072e2b3818f067e0a6c1ea418f80b201541ea81d30179059e2b38246828300dc106408d8b8e02f401b86b88057298c6bd8e6a80270ea401580070b16078400986af076a023427082ef082e0e94533834304ba0a341d1826d17da0392046c1e10b16004c3578409076a00ac003816b02ca05b41d1826d01ca072c04683070606299c19b83351096105c3108401057e0e9411a8c1104bd02360b5808d074a0bbc12f824d12260fda046c16d07461abc15f4013830e004a01dc625160a135c19d4013891a078401580070b1610241da801305b2159c2d18a6702ca0d0c146828707460e9412081650ace034c06a89bf15a227040c7851a802710240f0802b000e162c0b383b304e6050401f8a2b0746053c01d8209067e02341d28013094502360d283b480770f441d9803f14560e8c01d814f011a028c13c82bf01ca0bec4c68344857f0ed415b82da811b0e9414389ef046a062c56384d5011909ce1e2838d09de0ebc1e88273057d0cfe24c849d00b50afe52e80bc82cf0ed420481e10056001c2c5841f0aea0cc408e8625074600a41038167075e078c19f84d5080a299c2fe83430d1e01ec12e82bf01c9101620f848d0a7e10141ffcded01650cfe1e18405067d059e2ba841f0c4a081c08e802906620504235816687c706941d2435d87b6002a0a0c3070d7203ac4d6814105cf05c463942db9baa0f42126c3a5050e0bbc602801705b605c20f0c02b03c2001c12680bc85b3105c2c585df05c6186c2b3840883c30ea400380bd0d1e01ec07281e107490a9627083f7067a29aa0f0c21f0562001c533802b054a084416c81e1074605b41468d53144e082400582e701922c040ab42d985620b6420e849f09c205b41d181e197560f42015c0070b1600ac0f084088677299c1a241e186ba2a4c181820703c209fc357841d0c4a19b416d837f04a611ac19d8c2286bb1a0c1ae83a30d120394662838307c6299c24083d102ca054c4af8255074a0974108818312720ea21f1c3a30d12039420b840705c60f4431586af0a7e0e94158818316990d766628683094a05b41468a41145a289c13f8a930016300c1d783f31802115412a813f816a2962015c4a5000e162c0158683198a04f41d9808f075e04fc2138a410752120422b835d0829023e3418a930606081c0f0827f0d5e107404782db088e094c19d8c0283c3132c3568344827b107c2ba89130c4a04f413f413f998a0ebc2138683094a10841ae8c95082a144c28a8a67090235ec0b28d1713fa0782015c5ff000e0f1409f85670aea0e341e883b307c601c418182071aa60e8c05e81d301d600ac1d743e38766129454983e3075d04fe003858b082a0ed409f83ff0016081c30e85e50179105620b84070c350ffe1c684a5097612dc68b83af06620ecc1f1c759075104fe2d1813f02ca054c4a68ad1031e14521aec5670aea0e344eb83b2811f107412a825b06720cec16d808f09c10b6e10381f90c4109b634780bc8397159c2d1408f883a0b6c3108ddd0ace17f2009c2fb050e0b0c0f486e306860d0411b818d0316059410381cb055e1304009808e838700ec13681c285db105c25684e0800f001c05e4241942a0eba0cfc41f14d502a61d989d507a1001e3478006814b0ea429f8c5f0a26387c1aa841f085e115c1d9400787720f142c580f1000e0e9c0c38409076a02f40a3838d09de0ea40e984250a7e2a92003c007074d012634183f2800f001c21d83a501ca0f1c1d4853f078a162c0548409076a02f4024875307f501262ca84f905660ee417683c90482064c24a838d07fe067c53680a5009227da054c0e5078e001c1d282b3077214fc1e880a90ee60e3455f8bd081530f4407283c705660ee41ae8382800f03c41d4853f000e10242158683198a0fcc491400781ca162c00383a7170a02a41e84007800e0e9e227837d876a061e34180bc800f0f44072800701530ffc1e34007878e07c40c5818d077203941d4853f062e0ed415a818706fa0ecc0bf891307e60f7402d80a90f5a02d404986a70922001a1bec1870b16298c2b3839f07c5061e2c581128093061c36a8048828f159c0a343659226317c4cf42bf97da0e92085c9ad049a002c08580d5035e0afc22942bd851233a408f41138ace044c28940b786ce02da0c0c181075d098e34780e4804f009c1e8425184f20e8a10ac3a507b20f420acc37d16b904be331812f15ee104c3458683025e056410a8cf3018a2e0422f80bf11360944424887884a3177473d8806842b162c20982bd0be6002c10a856b1d920d941b485150316094210ac413025e0af42f9800b0e2a05f42c582630d16))))) (q (q (q (ReplayFast.packedGroup 6 0x1f94231887b1006116444e811f06ae207c45b88cf0f2223220edc88708c621d2086c40f016103661148946815b036c401406f8abe242a021c06f119e14fc05688030086158406c40ad9072233c29f88030ac209bc3384043823e0b5c00d8287031a11240b5804280df1a14037408180b219c2037c081119e22dc464806f118209642c6811f003605e40ed406f916e233c464858d09d2154c446808100de14fc05680d9903e036433840ad916e047c16b82871a0a195443d8355071623f4670810c810322dc4648839111a00e46628689015a2142037c68501020dec44e88b711820054464806f04b3207c12ac0d900c901be467858d187621ec29f811f00de14b400d406f801201ba040c081119e22dc2a9881f01b2380a0a4c42515f9020608f82d7029202046fd801b050e11240b5816d198e29fc0148a090b7218ac25f84d509ae26e41c483bc8103052408f80090a7e02020a4c11f0d0a0b5c4d8814900360a1c0bc8255111a232445b887b0b1a28ba12ac9b1110e22c4461848f10e9094e21b88b1118618fc58f424d843219c211ac4710fe107be1b980b2831f249c1d9411f8d06047a0bbc5d51945047e05e8685031e047c446824d0b6205dc22c846308ce091c44e887b03de1f920bbc53f046a09dc0bb88c11d3a200a0bbc11f049a1a24428886702ee08d608f824d0a7e08d40aa8e98849b2234433818f116e093422a845908ce22743f2868910a2068c708881e849b22dc12688c102aa0192126c88d031e047c29f845b02aa19c4123c45908c62274069887a83df107c2ba8331019a189468b847d03dd0906423854f0fd508d62d88dee8347179c14481a2844f053c337418f831e02f20fec85510b60814429418f8d122dac3448ba3031e0fcc08f853f10ce223441c8851044e22dc5e8831702f207f2113c26b0f5a259405a8193040a21ec2b7838b12ce12dc29a420588c6084a0c7c6850d122dac08f818f0d122f440bc82f110a20c5c0fec9dd103d078644e869d1181063e29f8689116e2e9444e883911923ad4428411f817a063c0f081fd0446047c467899d10cd047e0fe8227031e0784219853f0446047c1418204823f0a5408f85bb06d239da113c685044d05360a68d96844f07f40f0818f1862088e235856b07161c3a0e8c1d1106508364798ace83fb07f40aa80bc83fb07f405e4205918223cc46741fd88661daa0f0c1e1017907c667a828113bd0786219853f02aa233c45b82970179076e274890483ab12c400541cd85021ff20c7c433031e1e1405e418f90ea0edc44384630626063c1db41ab85021fc20c7c43301b905ee03080dc82ef207c5b98bd082e70fb431d416f86ee129c57a415590ce0a04401414d83e223941e3414b8d0623220a0c519154208ea098c80308e222da08dc005078a0ecc1c18add0751045e02d8489046e0eac16f40fd8286170207bc491075103ce2378a93014a089a05bca5101c9029623788ea811b152c2a383d080b3087c13d80b0802b05ec4674013802a18ac05b827e800f32ac1ae4005874e001c2c58013014a001402c817719f602f4046846b01ee00dc07580d501e6114a07bc07300ea105c2f184e10c4205bc02a820a81e700dc1cb8141098a096a046c0ed030a03ac20b803680b302f402c8005075e046c1c64059800e162c00980a5000a063c0c383b5078a09b407280bd075e0f1c15a838d09de0f4402c83a514ee08441ec822502f2145429e8575076623ec2e385870d720bac1544059875e0f141c684ef07a200ac1d98059082e0234111405989c2136c1d5828901ee03cc558402b883e15d462f8e1e803b0ca41d440058026001420480fd0262159c0ea80590b16001c095807102e60074052811700e6159c53183bb069a03b41ca841f02fe00ac30f4117800a102408b8e6a8263162c0038013000a102407e8131022f177405e402b80e60f4c2978117061e00ac1574117894612c421e811718aa053412d41458882298a098c567025601c4105861c82571bec647800b082e07f430f40fd800a10242c58b848057052c12d401d800a10242c58b85000a102400380a50026162c2b38a63003a26840b380d5096e03b422981450775007653181db0ace03f403983d3003a30841b3834d0056016c29b85dd025609a416484a3096210f200ec1db14c603f42b38155083e244c00e805b02622e340c589fd01820eec1d682a3064a04020aac0731da20dac019814585ca0ba4186822d04a903f62b386fb1cd6323c4d38d7b071e0f3a002c3a9014a162c3578013000a0b3c0ed82dd01ca2f441d2838307a21df41e340058b16029400986af056203f420f841d05a2001407283a504220f441ec8a350706159c5e88a6304d2276207ec58b014a001c07e86210c4a1bec295814509c2055451d40fd8b16004c05286af039a001c3418e1f041618440388069035603f44f58633179503f627084db1a5203f412c41cd80ea105c2ef896d0c41029605280bc82c30a2453a40a5814a105c03a80130b16074c34185e3100e072c10240a5814a05840bbc4b501790586052800702c202f43418c170bba10240d58ca282c302941c683af017a046e1d48423094a162c3418c17081217941988c8b0765029600980070b1605840c78187017a074c34780370d7217742f2800b0396073405283e907be244c28c839b02e2) (ReplayFast.packedGroup 6 0x1642098039052900060098e8b1532074c212803910f222fc463846304ca121441b87e31c0a355c1bc80651136280c254827b0002332200dc02719a2004c019868b003603140e98491083e104c5c08a25008a115404084b50d1e042427181cb0a720464702811d02c62544034c0eb00d2002a08cca510f99020600984550d16031420f81d303c61ef435e84830c9e10d40e58538808b0204209401b802600cc34584131702231c022868f109e084400d8800808b01642094033916e207c0138033118221ec23182548067009c66880131702009c40f8033008a016446084e71b2e0f7408e82a9095620e4212828a808b207c02c802703c100ce40f802711821f942a08a24804f004c5c08027076a0e941d480330087074c345868f008500ce05e80278026009c5c081190826177402c811f006621a44408559109221f470284b508de044402288268067009c08c811f08261774019845508c6018470284b502222094022c44d05d60112019c413023e0164019411f8bba1a2c2b78479083e01f4311861b182e076429c84da82332234013811908c6047c628887a823f116444e4119903e0164098411389561132019c01317020932013c0131702009c0e984130d161a3c01983b501b30ea4021c00501ca12445284033804e00ec0198881008608d201dc1e303ae053a019c1d30d1e1a2c209842500660314086803b0fb21f7453487c680772fb451288450ab61faa019c013116a1f8c427827d0146084427e402780760ea41d283a3004e0ee41c18bbd07a1009e01d83a3075200cc06983b3074a009c1c1403b8076223202ecbb50fe100ee45b801300660174630881f007608fc5c080d9040a1f4206cc803177a20e202ec8b7103e00ec0198013047e1f9441c820f00ba109425588fd1369012625588fc807700cc069814f0026034c5c0810d049900ce019823f00760e0c1d283a907460ee402483d0811f0b1c1394049841e321201dc033103e223411f88b7174a1f9441c820f00b900ce009803300760f1c1da8383074a0ea41d182c104ea028c51083d08077004c0f18b4317020f7433740338026078c5c0803b076a0e0c1d283a907460ebc05183d1009209e411585d50766125c596856f083e299c1c28c09191e186c0d485e90e0600cc06b816502ae25fc2584049802610ac1d483af0746028c1c183b503c62e041e8827904560ecc2b7841f0092188c30d82090a72060c072897f098101260f186fb060a05940d284b10852049419f403b83c604340984017916e046440140158446093a009c049002600540c34013823e004c16b80170b6204f43158705041206340da814080271a0c00980150179004e34180bd002e047c2d8813d0a7e1a2401d823f002611b406c81130322048c0474013823e005c01d823f0b6204f434180130246207c0f687f10fde34543fc41ed802e047c2d8813d0d0607b4446846310f507b600b811f0b6204f40f68123822627045314013823e048c0b68017007608fc2d8813d0a7e3314342801304fe300c22a846f0292064413581ed0ff61fcc74d87f883db1a0c29f8e9d05e622320c8c56704c1048e08f80170d1200ec11f85b1027a14fc6628683029e0a7c0f686af04fe048c04780d9002e16c401d829f03da1abc158823f0a7e06443f387f106021f1a0f6c0170b62047c34486830a0e1c14516820902ca135c1a08069063d064608f8017007608fc2d8813d198a1a0c357827f0246023c40f814f0a7e223474e87db10e21594512408f823e005c2d8827f083a1abc2b3866d0c4a2a4c19e81ec8077005c08f85b1027a00fc01d816d051a28ac5208a27145a018400581ed082a14f416780591c0500ee00b811f0b6204f40a7810d0a7e023c283870504123a6401d408f802e047c2d8813d029e043429f8cc50d0a1a0c357827f083a048c04781ed067a3a643124123883a0eac1528c0302ca0cf46ee8480802f061c34188b70c7e047c0918015131e0a5c0c88017166e0b6c3f88a1d0f8d005e08f82d9002e07ec31542db8246005408f898f0d0611c4168c88d08ce1f9200bc11f05ae005c177830315260d4214bc123002a047c4c7829705b60a1416842db8246047c00a898f03c611c216cc4a1023e263c00b8dfb050e0bbc5338cc714fe37cc17185df1561064629e8cd117ea0862091c6850245052e1d483af03c6115c0c883b28247052c00a8383074a048c1e8414b8d0a052c0c34183830608445bf8939076607141d1414b9386052c14bc6831005052e1678371052e052c1078059003633e214bc2cf00b233e40a5855b059e380c23382d10d120a5a168c6830fc90b3e209881e857f08e4005816506850a5e08f816d08e2115414b82bf104e0a345138a2d038a137c5498060857f006c231845918d2084441e8c0b05530a3407c4297823e05b4402880d051a118c51681c51015048e09183b681b31fac74e88468037060c2ad84e901b2380a00bc11f050e006c16b8017068208242cd412382460f1214ace8b125d09de0b28305068d09ce11c8344802b1a0c00a426d862619c2135c7e91d3a20ba12dc9950fe109661898d96800f299c003422994ce008a021c7d304fa203200ac0390086233c114868511922234233845908c61f9444e887b008e230400a854709de29241b986dd05f220e40ce880284531a14021888d08ce)) (q (ReplayFast.packedGroup 6 0x199416e8186823b055c024800f000204742ee8567092a051c47885c10b6a05ac134805f053e32bc66e835a80bf177473588f10ace017c6658196823b055c024800f0826074c0ec811d03c6069c4498883105e1f6c3fc820f014602ec51289390376039a0d3c1e3034e3a7407587f1014612445c541a79d3a1fca08ec11d001a220c3fc82f3032f05b420f8479038a10d402580e10689047601e8061032d00f60b6841f08f2071408e8435009612e460b803d1bc9065e160867082af003c209868b03a61a3c0ab837d000a03941d482b70922038a0abc157001e000447882cc82af003c0008145025a076433882c110e2220c1a787f8828b074c20f81cb122624dc0b5828a825b12d44d680d908aa053c2258211032d042e206891e81c70764354837c81b305741694049801e104c34581d303b21a3c02480d906f901260078307000201242ee8567055901260078049082607640718101828208d416340e38d1e036c0f180e301d62fb44418e9d0fe103ae3ed8e9d0f8d038e423883f0f9a0d243f540db81c60a340b681a68093003c18381c1096a03ac108810a801f0fcc024800f03ae04f440f815710cd00b60eb82d6801f0124016813d103e22342488df9009200b444680bd113a0004007856703b2200c08084a5023a036a080c803027a02f422c849115ea0d3c1b9887b083e0ffa052c5670df633946478e6b0756002c1c78403159a136c271861b02661702016c001001e02940968101028a0a8c173802d044e0ee4172837c85cf0c3c1ed42e5878e0e8c5e283a8844f000400780a503ae04b40808567026e089a0a2c001001e02940eb812d0202159c09b814f03b219bc0674137883e11ac1c58d1a820312dc038856718a211bc0b180cb01e600fc08087b1026e137a096c2cd0001048e2b381450c3d0296000800f00920b3410880a502460ea41d1814f07c60df2091c0010092003c16680a50422207c446887b0fca28942b28802814b048c2d984b7042201c42b389a1014a11bc64e812d06d6182c5338517081a14ca091c4b7042205942b389a108de04b426f8a6702450b362b389a1001638bc4e2835f08822dc2162c3c719360ea2007c00f01790aa616682c5059a326c15442cd890619ba162c1131105003e007813d103e219c0eb804902af326c44641138922274205cc1830d8e061a007c1d9118202e446080010092044c007887b03b20b32096c4b702ca11bc065831909be055c20e812d0515003e10885750396003c01480f905ca0b1419c8e00801f072c2358575083e0f0c00783870516002c103804485cb04740b682e1152508460b2841f04210b8e0e7854d065221a2108c4b708d6138a089c0bd05c6044c0ec88c10173227405c888c82270004108848d0092076409e881f10a2223415b811303ae0ca2089c13d056e223453680a30fca1aa408e858b02262a4a108c21105c70764460887b059b0b3c4464211859a075c108876a859b071440f813d0e8a2142108c0010396075c024813d059a22320e5c46b083e308c26d816b15261704089c207033d033e1d1837d074a039415b821103b2273c1d44049817a1304024889d019e075c3a840cf827a207c42882b7019e044c3f28c3f1119044e00081cb05c602b6056888c809300040e5856703b20124089887b0fca03bc401422783b2089a089c46f02250b8e20f811d038a12c424e833f0df60c7216fc04908aa053c089c70f018e044a16ec20f0a150b6e167887a858f3a7433241cb8002076446080bd058e075c0e542c7911a02f4167887b058e02e444e42d983ae19ba16bc18300a60492163c4ab02120b1c24e85c0859f153438642c7895604240cf8209067d0b062a7854d0fdd0aa642a81290fe10a960ec866e852f23040e5c8670252200a009c01303950a5600984a28517004c1ea4031802600c205fc013017d09fe0098cbc84f7004c24542798026241a13ac013088909ce009831a84d7004c23f426580262802130c01307c109560098e46849b004c69a4235802611ea115c01308ed088e009847483f7004c23941ed80260fe20f0c01307e907660098a7683af004c1ee41a980261cf20d2c013106d0646009881c830f004c3f141838026222a0a0c013117d04f600988d48263004c43c41258026226a08fc0131169046600985be816f004c108868f109d023e03e88f11996201a040c2190cd501762ea8042808b05ac0474043883e15bc30d40018026010c1c183b500020edc2cb83a9074a2e0402e83f503a61244022405d8026010c1c183b500020edc2cb83a91702017458e81d280bb02f4021c0130002010c40688811116221c35d805c8087004c0008b810086074c04088b511621aec3458cf316390206021841300b2004c00080430d161a3c0e98425082600e45c0808108ee1bc4239408180861a3c34581d300020204248834a8103004c1954043903e016445b8001008623bc467404380260fd41954027886e365a000c01300020ea41d283b51702010c01340458d1e02da019c21104c5009e00080bc8037004c5c086708003004c0008881004e220c445880d111a1a2c0628dfc8003004c01c8027170200cc0e9868b084a2a64000863b0826084434788448003004c01380330d162a642098b8100363a2c00080c5008a053c0308e050d1e08fc2368501056e10b453640458826) (q (ReplayFast.packedGroup 6 0x423c841f0aea0a24015891318be03f44fc81bd04fe1392006c00100d218f402481d300720c84006824100b200f403d841f028a05240f180eb01221fe441788831126085c05d81e5048a2aa4012806303721b9c07380e90142057a048c1490a7a18f401c854f0fd21fc43f98491085e02ec1aa81ef088500f6000809100110036034863d009200f43fc800d0fb604340778870821b003431e8883028a36a4338400d80020a4c0b6800d195e0d1c4108c17100e038471c86110a2501a631e80490d1603140868069021e15041358bb9108d043e34580c50c7a211442d86bd171101a6024810d0c7a01a4089810f0986045e0a78670822718f40f18670821f18f425a811d0ce103b6147846b01d901a6024810d0c7a365c33886bd10b6215424182051c0a01a442941099076239c41f4069896a254425a868b03a6107c0848725002614e40b18068821b334400080490d162a6431e81d3007200f44238883084a01ec33a882e807b18f40248671025a078c01e806081b30004149816d195e036205bc07b000102c615d86a8809314fc05b80b10c1205040eb8048816f02dc05881d710a2219c15a83291119037e23e8972816f18f405881d71182335444681d701be219c0eb80b70361041e21c889280a3014461340b1816204f2080c00109222b1c04a8b3f1716119c44e80e30fc902c6460863d1006153c44687391006223416d800106ae0b4474e40a9800205b4149846f020d015e000805700aa05ac16a811681230004143857506c9017e0df87fc80b30b0409a401d80020a1c02a82d502863102007c21f0003003c000837d00b202440f680bd003a074a000c05916860004007881900be15843f34001801e000461380a900df1584332400180b22d0c00781ed038e02c408080010152157c43d88690226074a000c101016201bc02c8b430002003c0f681d9132a1fc402386c70f8d040602c8b43000201bc00781ed03b20404749405f801e016402f40b180b2003c43080a90ac21fb2054c059001e2d0c02f406f801e01640f680a903a6104c03782c506f902a605e806f80b22d0c007805903da02a202fc1ed03b2365a02cc05f0d1e017c0e98059001e0e941be81d901ca0adc058844f00dd02c6345805e80df26dc1d4405f817a0166058812100b2003c0ec805f184e01bc11a80db8cca1584338406f80de017e05881210d1e003c06d822b0d16074c0ec86bb056e017c44b888703661244338853d001e076450686a906aa095202fc0b100be003c06d86bb096a23f443a8887069e1ff2037c05f0162048400784b511fa060c098806f184d036e00781c70162017c090800f096a23f406d80f982da11bc08740db829e2582058c0f901b6003c0f0810d1032203c0588561098d043602c80f981b6003c0f081c681b7036c02c881e81b7043407c80da821b003c0f0800f00be000402381d904b1036e00781e101b6003c0f0805f00020764080c66f008e076a07cc00f03c2076407c88ed04b503e64ca87c681b71f7c476888680ff2654332405f801e076403f81910282309c2a3805f00b208d4338405f801e017c0f0807f184e050434581fb01b606942e9866481b701fc0a0805f001e07840c88c270a8e38140c38a25030501fe02f807f01b503de1e0867081b7003c13d86bb0fbe078406d868f0455036e13e8bed110d01fe007805f0d76088c13d80db00b21ff4007854f0d76076403f40db801e017c111827b0d76078401c846f1c0a12d411f88330ffa067411087a080bf02a402f80591029017e06d805f01ee203c2a384c681ef02a411f810d01c728ac066803f08fa299c5b740db80b202a2067c061198502de2558cfa8153017c0ec820c80bf003c0ec88bb1032016437a403b9cd2365a007c00f007608540078b43007700ec209800f047e036c058805904a100ee05e881f00b2003a019c0f9049d003e000800f0066017c2ee8567092a39ac01d83ed055a0c1c18a824b02fe0bd41cc403b801e00cc01c803b0002017c00785dd1cd6159c0638c5880bf00cc01c800f0d1e033c1fd8e0507d500ee34780ce8067003c01d837d00660244345800503a603dc071403b801e00cc01d805f01521a3c00084950326028c0d440a9801e00040bf80a300c20bc435e82a4814717747358567055a05fc01bc3991c8600da02fc03b03b2040400781d3082600cc01d81d900be0764154405f8d7a09ac2418ea68077003c01980010d1e00ec02f85dd092a04440c980af0351017e0078413006600ec304868f13ea0acc05b84b503a600040ec8141030629b416780a3026208940c3857502121c940bc801302d2017a01dc00f0d1e00cc2098001015217742b38495134204444b9815d0076051a054c00f0d1e00cc20980a902ae051c261814e82af003c34784b5082604740a3c2a50d7a215441d8bed0f9d047622a814f01da0a3a054c00f0d1e00cc63584b50826074c00081d91c0a31a405486bd05e102a60548d9705c619ba054c57502121c940098169097a05e402fc5c115fe016a024c1290cc900ce0078413000201240ab811d06fa0ebc1dc8033015212540a381930b6a09a402f824501760e8a054c38d01520e8c16e83d081530e3434583c5007a02a208ec1570092003c209800103b2047409281a5032e050424a81930ea616d4134805f04e5065e1338131007a) (ReplayFast.packedGroup 6 0x12b40ea401b801a01dc00680e3002f200c14287e4801b005c0158065005e049400681ed003604c422e8c270abe1b3200dcc2700c6061c230853f01b500360328017005e049400680390bba010c098845d003600ec24a85671cd6064c0d485dd055a0e6418a824b05e9006e09886650aca00dc00d404382fe15bc2ee88f100862b6c66580e0805f0034032802b002e00bc0f68c27096a23f4098855f0a7e0294338402f80ca003400b85dd0bee04c4017811100a612542b381f7192e042a01dc45d0075019600b813c80a703a401dcb3b0426047a01bc0010ace2a1401d402b8a7e005c015807f184d00ae00b802b0262199429f86028057005c006856f0306014c0928c51026d005e0068017005601c403281d707e21af42b385dd1cd60bc401780370559019600b863d04b2003403281d300e200ac31e8051015b003c2c5812f0ea5019600b863d04b200ac0068065052a02b2028c0510d4502b60158017001a159c6be82df00c101c600b8071015a0784052863d04d902b603880170c7a0962052c14f01f20182050c1db0b1e1192047c08f0001027e401856510f501c6000800d0056005c2b38a85015a00ee0008567092a00ec038409d82a612fa038c1ad00e20dd41af40658ace01740ef8a7d02ed00ae01580170c7a086433586bd03f900be2ee80af022100ae03280c5002e00bc01586bb10ea22c4443836104a500be01780170c7a0864338812d00c1023e1438307142e06546904081892602c203ac001050e095c4a68453060a1c5a033c88d1be2322444e40658d1600be00b80ac8057020400bc017005e0fc40e38001001a019400b802f07e2011c0154065802e10dc00b802f07e219aa017c001002e18f40068039005e074c032856b00ea0024345817d00ce1aec44387df10662fd42488897011e1aa400080bb084a0ac459f80951736278c325408f8922109435b825480cf0004032800d002e00bc2b5806700eb00041438307142e340452f8cb304ee3482032c017005e10dc0318064805f000403a801703c200340178067000204642b5824d0486097c4e381c707162e74737402f800201d400b81e1001a00bc2d785ad091200aa03ac001002e07840068075005501e60f08d7c80eb0034017804f800215ac7648bdb0a2900be00b81e1086e19aa00bc00d002e05fc0008017001a075c0158017001a00bc628858b03ae35f40eb863d09062e2404e402f8002003400b81d70056003400b856f18a200bc027805d98be0002027c09f0906116c1b1402f800211e40068c51002e017401781d7083e15bc0278913170a12bc02d818b00f201d4246808f013f075c6be408f8c7a120c4aa809c80eb00040b480a709ba01d4105861f0df6030c06b8103045a04ea03ac07500e2120203cc09f096212b437d8ec50015013e0eb863d00f2013c541407983ae0cfc6be800d090601e404784dd02c61bec30f81ff16720276689883e811f12c437d861f03fe2ce404e405184f21244746402f8002005c0eb800d005e00aa027c491111900be000800d002e075c20f856f08f20a2404180c100e2058c38a80c9158a040c26e80a7091a0e142578b8303cd005e20f800d002e177404740178002003431e8039002e00240be8051113a2e943f2888d107204e445b8029005e124405d842f06aa278c027402f800215bc62f891300b612740174067801200aa017c0010ade317c489805b02d6014403382ed0df6002c103802e80cf0594258842880a315bc09b4017801a034c04281e3002e01260008085050e034c052891306dd00ee00085dd050e25f452e8d0102a62e844f0402b82fa35f2006c02b0076061c0068c270282151c29f8087030500ee024800d0056050401d81ed00a100ee03180f90262049429f82668057003431e806707e200ac01d409180020e8415e401f83b6007a015c0a1001a019c1f8863d01220834033800d1176153c01540a1801a019c1f881c7001a019c1f8863d009201a410681d080cf019c35d800d014231b42a3845101f61f6a033c00d014218f445d83c11d5500760008287060e285c4be801d03d62e7c033825f13a609dc0b88369194e01d40fc839d19c21ae2050c0490c7a00340318e69065e012400680630c7a22ec44382cf10e9019631e866b0d7603da031c001036e0022015c36310c1007e48e8886801b012400681410056199400f818700c604c429f80ee80c7199403180a0803f0034332802b028201940738131003e03a6231818281cf18244fa80250ee60692032c00d028200ac0248265023e381411a806480d30a44000402b801a0504024802b030e199403480e7026211a400f40e780560514050c1e3003d01a6332854f0056061c59d8529024a04b400f402b81b2199411a801f8a7e3a72006c02b00b2007c015800d0092018c0f180910a9e01a2048c7c70fe21fb435e86c680d309ac6be401f805601640248069001a00ac048853d003e028442e882f020e220a050c54f0fe21fb43f986bd00a502460128058805700ac0898049001a00ac031863d022d018e25a80ed098500ae031802b001a02441358883039e2472048c63d0ce20244231836310a5024631e88550fe21d244134063809200ac31e8e0506b100ae0068069009215d4012801f0c7a19c431e848306da01e200fc479083e074c25a81850e4a007c099828a804b)))) (q (q (ReplayFast.packedGroup 6 0x1c21b807f0a260da41894015803e003400a401f800e1a3c0008009003e219c473889c803f18f4004800d03da01c46cb4001801a009c00f8001008e0c4a000c46f000218f4004800d007d007e0068015000e0034013801f0c7a002401fc1ed0299005600a805e803f007c04840278c7a002400681ed004e003c23780070036007c5b680cd007e0c440828095111a21ec2318274804f23940134059861e0162006c0070d1e0032000c1a3000101fe0b0800080f7297c000407786ea000203acac7000101ce5cd800080db285c000406994ea0002032c9f10001018e0db800080c305f400040598e2a000202bc7b500010156505800080a70b24000405183d20002024cce90001010e4be8000807b0a1c000403b8476000201cc2c3000100ce1188000805b063400040218316000200dc2890001004e1498000801b000400480070036008401780330ace00340168c51007e2a1400940338a7e008433280090c12075c0948140804300240eb863d0042027c0aa8d96802700042b389a108de0e4407980130bf6029c2f08e3b024e1704091400d8002159c144816114be16cc006812a804318f400d800903ae001c23c841f052e0004010857500ba12bc48982c900b602ac5cd806b05fa333c0128ca10342024a012c00105922b2465040218002244c0b0401f80020a244ae8b6d019a0b9c06f401b8012075c1e688b6801b0c3c38a4009800e1a3c09e8001000e00340f081dd00120c4c06e8001000e00340ee8009001e078434980a1111a12443de400d80020034149800714ea0b0c11b819b014e0d9c04a85b302da10741708343057e0bfc1e582d307de1234101400f8982001a006c001000e14fc00684370d1e078400781dd0036365a007c001001a10dc00381e103ba002400f800f0066118c03288ef10dd003e440805511dd003600080070d1e00340ee8076801b14fc006803f043219c40008007058601840b680a905c2032c169400d8002001c0ee8008800f00340108283001e008400381d3001a2394017863d004a07b40368039007a015a01cc00d004200940f6825d000e00e4472804903e10096007800d0042001c472802f0c7a074c012803b0cce016401ec12f00a100ee0008025000e0034010825d00722394024803b19b2074c0178071123a1af442980a300862cfc04a8d03007a2ac2012c00d0072008401288e48093034400040398042001c0e9800d167600bc01c807109220f9201cc00d004200bc4728b3b000e074c01c868b017e01c47028cd90076012410c810911ae1af40a8871910b613a40294049801a008447280071c0a33640e980710d1602fc0178b3b007205fc0248cd115321af40a881090e32014e248842501021aa431d82b9043a086c153815b05950126006802100e2001c472825d00d23364372853d19a2020c24b8315004500860008007001a09740248021166e0c1c50b806300f6023c02986bb003a0c4c1d08ce9035e07e435c84b502f5018e0008007001a012459b802100c6086403d807300a5018e0008007001a012459b8307004200a412e807b011e06540f5843700a60e041a086bb19d6361c20c845503c61ed41e140498002001c00680750002003403f800900aa019403180490d7629ca031c00102da003403f805500120194231800703a61094031825d0072036401b8085087e09bc414882f167e02545ac80fe810b00dc02c891c80ff00040db800680c70004003800d00c601d60db801a80c70004003800d036e018c02a806508c601d4024879d1cc101d6000800d000e06dc02a806300ca086459d868b01b202fc4de86e5087e09bc4168e49106101ce35d80a501b9001e006800702a901c60d5885480db07344304007801a001c00b40158a8e1e52003c001000e078400680150012012402a8a7300cb1fbc137882480ab37a43f840499d5a20ca00ac04900aa14fc00381e1001a09740328229002a019c18980ce80cf10442b5838906d202ca032c00703c2038c460889d111a07cc37240558002097c02a848880af07cc3ca4049801a012400b40538fbe0a143fe4049800e0034024889d01c601da024c88d086e0784372403383c201b2003c00700ee0032015c1a504e2061a009c0cb018e1bec2984007801a05540008013001a097417780070056159c02e804900ae016c2e0829b0c360fdc2ef809d0df500ae29f8013001a0974003813d002e2234042802b048e019a003c0010066001c03985df072612cc0b389ff0b7201d2009c01302aa0032021c7f90502217201dccd908b206ac241402f8c120a043324021830e0a14332401b834a09bc3324013827a003403b800d002e0004177802f0036003412e816d0026008402b85c104be230444e887b111a00ec1f48519020208cc07f803d816a0cb201dc4cd09c10086030863d00cd004e017801b02da18f4006825d00721c9401e81c5094a123446088511006227445b888d08b20564009803b07ae010c15d808b0041010e31e86a8807700040b6828b015604fc07f40138002003412e804308b20714009816d0e4a129423c803d05de00e42c580bf007629e41ef8a1f16ba02d41b980b30c22162453e8256808707140b68725144e09dc5df800b0096377201dc00100260a62017c00d00ee003412e801700570004177816d144e00ac2708499067e33ac10481b48057) (ReplayFast.packedGroup 5 0xff4185830907260c8c0088c80804b007c003800f0002008c29f8d190751008e0e9800c803f005400083c4803b005400380050002113a00bc001001a098c003800f0002005c1e3800d03a602641d4401780020e3400a8017001e00041dc83c50b9213bc1e8808d188d005e002800f0002005c00a83c5001a0e3401e830700da00741d983a1009206bc0fc86b9096a060200ec005001a005c031801c802f0004002838d002a0f141bd801707a2003c00089870771005e0028001001a005c1f5837b002a01b40c9841a802f005c002800f00020f441bd838d002a0f142e484ef003e311c1dc401f801a010c06a805708d600d200bc00500020dec1c18015078a102c00b40158d160032007c00500020eda002c0070002003c002801f078e00340568014803f003c0028567001a00dc478841f06be0c9a002c0070002007c1e380050019007e000800f017a177434588f107a201dc08d807d0ade269a00dc3af07da2a6a00bc585000d003e0008007001a003c1e380058d16001400ac68f01ca0ad40e4400f8002003405b868b078a074c347853f07521094000838d077203c455e400d800202f2004c0010791001e1be8001801a0024000806f184d0006003868f0012003c0eb8609000202e2007c009002e003429e80070072006c02e86650aca04c4489802300b605ac170800f092e0c9c11c8045022a0abc30681751941003e00d800d0a7a005c02e8009000e19942b281311226016c01c80010052008c20f83bf00ca05ac1708b85033e0084206833300d60092004c017000218f40308009001e0a0c0f6866e801f001c34780010036005c0118b370012018403c400980120034003868f013d0026003800f0d1e0022007c00d0a7a006c00b805d1226016c0038053003e0004150829d00c90026006853d0036005c02e891300b6001c029800100c200a4007841f02d60efc1708065111a1244004801500e50026004800d0a7a006c00b805d1226016c0038053003e01ac0d681f5199e08e200fc01b002e0004030863d000e008c141868f05b1006e003868f08b6003200bc017001a03d44604015801a14f404a8033175a10c2006c0070d1e000400681870306119c29f801b001a00040c38183002a008c00f400d800218f40064023800e00e4000803d00a201d402a809712f1007e30481d70d8d006e0158670802b005400bc68f000d005659d8001001b22343f28017010d00263498006800300340008c2700de0004004800d0a7e07b40178d968003002400681ed00020aac00f853d002a0034003801b086e009c03d806900b20f9c2888313016633940338ac10045009e00f853d001a)) (q (ReplayFast.packedGroup 3 0xcc27c839f0ad6098428b8031184200841eb80890005004600b8015000a0004012800b075e0ea4019806108ae004c0b683b30ad6013c03d824d031200b402d804b0295003600080270056008c00d800b8002005c011801d000e00340128005006600442f885f3001612d447e80f900c20ea42488b3f012a1aa415883b1196600ea008c027002e00340128001000a25d425a8010806700540138001004600ac21583a9084a05cc0068001001e007c00b83a9070612d447e818e805700ac013800101e100be015800101c900ae347800c8053009c00083b8804f009400b8005011e0032012c025000a07b2008c0f90d72) (q (ReplayFast.packedGroup 2 0xe8c05a825d02da03fa002c01f004e008c0008009005e001c00e800500160ebc00883ed00060ecc0b783a9084a013459f800d09ee13d42488019047a026c11782b90d5100160008027004600a4008800b07da0ebc1d484250081000e00f80070046000400a8005002e0ea4248801117be0d5400684f709ea) (ReplayFast.packedGroup 1 0x29f80270046001c007802b005e00a4000802507a20ea400583ed00222cfc04a80030766158c00282f7040206640e1824912ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478987 : (runProg 6 (evenMask 217) (s2478987,get4 s2478987 0) p2478987).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h63 h84 h106 h112 h122 h125 h128 h181
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3462 u208 208)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have u184 := (R Z3826 u206 206)
  have good : Claims4 f s2478987 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4046 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1170,(R u71 Z2000 71),Z2862⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4116 u106 106),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1393,Z2276,(R (R Z3104 u122 122) u128 128)⟩,⟨Z575,Z1564,(R Z2562 u178 178),Z3888⟩,⟨Z858,Z1769,(R Z2698 u84 84),(R Z3978 u63 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4063,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1283,Z2060,(R Z2909 u128 128)⟩,⟨⟨Z434,Z4134,Z434,Z434⟩,(R Z1426 u84 84),(R u112 Z2371 112),Z3174⟩,⟨(R Z630 u69 69),Z1587,(R Z2615 u179 179),(R Z3918 u106 106)⟩,⟨Z916,(R Z1820 u164 164),Z2770,(R Z3994 u106 106)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4080,(R Z190 u84 84),(R Z190 u84 84)⟩,(R Z1344 u155 155),(R Z2193 u171 171),(R u57 Z2949 57)⟩,⟨⟨Z495,(R Z4157 u63 63),Z495,Z495⟩,Z1494,Z2425,Z3282⟩,⟨(R Z709 u143 143),(R Z1635 u128 128),Z2649,Z3942⟩,⟨(R Z974 u148 148),Z1849,Z2801,Z4012⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4098,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1377,Z2233,Z3058⟩,⟨Z527,Z1529,(R (R u112 Z2485 112) u128 128),Z3386⟩,⟨(R u112 Z769 112),Z1707,Z2665,(R Z3958 u106 106)⟩,⟨Z1105,(R u70 Z1941 70),Z2839,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4050,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1204,Z2005,(R Z2884 u184 184)⟩,⟨⟨Z368,(R Z4120 u106 106),Z368,Z368⟩,Z1404,(R u125 Z2310 125),(R u125 (R u121 Z3138 121) 125)⟩,⟨Z579,Z1569,(R Z2567 u178 178),Z3901⟩,⟨Z876,Z1778,(R Z2749 u113 113),(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4067,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1293 u154 154),(R u57 Z2078 57),(R u57 Z2916 57)⟩,⟨⟨Z453,Z4138,Z453,Z453⟩,(R (R Z1450 u61 61) u157 157),Z2395,(R (R Z3183 u61 61) u190 190)⟩,⟨(R u70 Z664 70),(R Z1610 u160 160),Z2626,Z3926⟩,⟨Z939,Z1827,Z2783,Z3998⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4085,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1348 u155 155),Z2214,(R u57 Z2953 57)⟩,⟨⟨Z506,(R Z4161 u63 63),Z506,Z506⟩,Z1512,(R u112 Z2463 112),Z3319⟩,⟨(R u71 Z721 71),(R Z1639 u128 128),Z2653,(R Z3946 u84 84)⟩,⟨(R Z1051 u69 69),Z1869,Z2807,Z4016⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4102 u106 106),(R u71 Z303 71),(R u71 Z303 71)⟩,Z1381,Z2243,Z3071⟩,⟨(R Z552 u140 140),Z1533,(R u57 Z2493 57),Z3491⟩,⟨(R u112 Z778 112),Z1731,Z2675,Z3965⟩,⟨(R u71 Z1139 71),(R u70 Z1949 70),Z2844,(R Z4033 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4054,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 Z1223 57),(R u112 Z2039 112),Z2892⟩,⟨⟨(R u65 Z405 65),Z4125,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1411,Z2335,(R u125 (R u121 Z3148 121) 125)⟩,⟨Z599,Z1573,Z2586,Z3908⟩,⟨(R Z894 u84 84),Z1786,Z2758,Z3986⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4072,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1309,(R Z2139 u170 170),(R u57 Z2921 57)⟩,⟨⟨(R Z472 u106 106),Z4149,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1481,(R u112 Z2412 112),(R u125 Z3251 125)⟩,⟨(R u70 Z673 70),Z1616,(R (R Z2641 u113 113) u123 123),Z3930⟩,⟨Z953,Z1836,Z2790,Z4004⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z4089 u63 63),(R u70 Z275 70),(R u70 Z275 70)⟩,Z1365,(R Z2221 u123 123),(R u57 Z3001 57)⟩,⟨⟨Z513,Z4165,Z513,Z513⟩,Z1517,(R u112 Z2470 112),Z3327⟩,⟨(R u71 Z729 71),(R u65 Z1679 65),Z2657,Z3950⟩,⟨(R Z1056 u69 69),(R Z1900 u69 69),Z2818,Z4020⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4107,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1385,Z2257,(R Z3076 u188 188)⟩,⟨Z559,Z1537,(R u57 Z2502 57),Z3641⟩,⟨(R u65 Z821 65),(R Z1745 u106 106),Z2681,Z3969⟩,⟨(R u71 Z1148 71),(R u7 Z1976 7),Z2849,(R (R Z4037 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4059,Z35,Z35⟩,(R u57 Z1231 57),(R u112 Z2048 112),Z2904⟩,⟨⟨Z425,Z4129,Z425,Z425⟩,Z1420,(R u112 Z2357 112),Z3158⟩,⟨Z612,Z1582,(R (R Z2592 u113 113) u122 122),Z3913⟩,⟨Z903,Z1796,Z2765,Z3990⟩⟩,⟨⟨⟨Z141,(R Z4076 u63 63),Z141,Z141⟩,(R (R Z1319 u89 89) u122 122),(R Z2143 u170 170),(R u57 Z2928 57)⟩,⟨⟨Z481,Z4153,Z481,Z481⟩,Z1490,(R u112 Z2416 112),(R (R Z3262 u123 123) u128 128)⟩,⟨(R u70 Z679 70),Z1624,(R Z2645 u123 123),Z3936⟩,⟨Z961,Z1842,Z2794,Z4008⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4093,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1373 u123 123),Z2226,(R u57 Z3014 57)⟩,⟨Z522,Z1522,(R u112 Z2479 112),Z3373⟩,⟨Z739,Z1696,Z2661,Z3954⟩,⟨(R u70 Z1099 70),(R u6 Z1918 6),Z2835,Z4025⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4111,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1389,(R u112 Z2267 112),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨Z568,Z1546,Z2541,Z3823⟩,⟨Z845,Z1752,Z2690,Z3973⟩,⟨(R u71 Z1155 71),(R u71 Z1993 71),Z2855,(R Z4042 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z4047 u63 63) u84 84),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1181,(R u71 Z2002 71),Z2868⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4117 u106 106),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1394,(R (R Z2299 u61 61) u173 173),(R u125 (R u121 Z3132 121) 125)⟩,⟨Z576,Z1565,(R Z2563 u178 178),Z3896⟩,⟨Z860,Z1774,(R Z2699 u84 84),Z3979⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4064,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1290 u154 154),(R u57 Z2067 57),(R Z2910 u128 128)⟩,⟨⟨Z437,Z4135,Z437,Z437⟩,(R Z1427 u84 84),(R Z2380 u106 106),(R (R Z3179 u61 61) u190 190)⟩,⟨(R Z631 u69 69),Z1607,(R Z2616 u179 179),Z3920⟩,⟨Z919,(R Z1823 u164 164),Z2771,Z3995⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4081,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1345 u155 155),(R Z2194 u171 171),(R u57 Z2950 57)⟩,⟨⟨Z501,Z4158,Z501,Z501⟩,Z1508,Z2427,(R (R Z3288 u48 48) u63 63)⟩,⟨(R u71 Z714 71),(R Z1636 u128 128),Z2650,Z3943⟩,⟨(R Z976 u148 148),Z1850,Z2803,(R Z4013 u63 63)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4099,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1378,Z2237,Z3059⟩,⟨Z534,Z1530,(R (R u112 Z2486 112) u128 128),Z3390⟩,⟨(R u112 Z772 112),Z1716,Z2666,Z3959⟩,⟨(R u7 Z1124 7),(R u70 Z1944 70),Z2840,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4051,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1210 u84 84),Z2011,Z2888⟩,⟨⟨(R u1 Z379 1),(R Z4121 u106 106),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1405,(R Z2324 u105 105),(R u125 (R u121 Z3142 121) 125)⟩,⟨Z580,Z1570,Z2579,Z3902⟩,⟨Z880,Z1780,Z2753,Z3983⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4068,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1295 u154 154),(R u57 Z2080 57),(R u57 Z2917 57)⟩,⟨⟨Z459,(R Z4139 u63 63),Z459,Z459⟩,(R (R Z1451 u61 61) u157 157),(R u112 Z2409 112),(R u125 Z3193 125)⟩,⟨(R u70 Z667 70),(R Z1613 u160 160),Z2627,Z3927⟩,⟨Z942,Z1828,Z2784,Z4001⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4086,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1353,(R (R Z2217 u105 105) u123 123),(R u57 Z2954 57)⟩,⟨⟨Z507,Z4162,Z507,Z507⟩,Z1513,(R u112 Z2465 112),Z3320⟩,⟨(R u71 Z723 71),(R u1 Z1644 1),Z2654,Z3947⟩,⟨(R Z1053 u69 69),Z1879,Z2809,Z4017⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4103,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1382,(R u112 Z2254 112),(R Z3073 u188 188)⟩,⟨(R Z553 u140 140),Z1534,(R u57 Z2496 57),Z3501⟩,⟨(R u112 Z781 112),(R Z1741 u106 106),Z2676,Z3966⟩,⟨(R u71 Z1142 71),(R u70 Z1950 70),Z2845,(R Z4034 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4056,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1225 57),(R u112 Z2042 112),Z2895⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4126,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1413,Z2339,(R u125 (R u121 Z3149 121) 125)⟩,⟨Z607,Z1578,(R (R Z2588 u113 113) u122 122),Z3909⟩,⟨Z898,Z1789,Z2761,Z3987⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4073,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1312,(R Z2140 u170 170),(R u57 Z2922 57)⟩,⟨⟨(R Z473 u106 106),Z4150,(R Z473 u106 106),(R Z473 u106 106)⟩,Z1482,(R u112 Z2413 112),(R u125 Z3252 125)⟩,⟨(R u70 Z674 70),Z1618,(R (R Z2642 u113 113) u123 123),Z3932⟩,⟨Z956,Z1837,Z2791,Z4005⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4090,(R u70 Z276 70),(R u70 Z276 70)⟩,(R (R Z1370 u89 89) u123 123),(R (R Z2222 u105 105) u123 123),(R u57 Z3002 57)⟩,⟨⟨Z516,(R Z4166 u63 63),Z516,Z516⟩,Z1518,(R u112 Z2472 112),Z3328⟩,⟨(R u71 Z730 71),(R (R Z1687 u105 105) u113 113),Z2658,Z3951⟩,⟨(R u70 Z1089 70),(R Z1901 u69 69),Z2819,(R Z4021 u106 106)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4108,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1386,Z2258,(R Z3077 u188 188)⟩,⟨Z560,Z1539,(R u57 Z2503 57),Z3651⟩,⟨(R u65 Z824 65),Z1746,Z2684,Z3970⟩,⟨(R u71 Z1150 71),(R u7 Z1978 7),Z2850,(R Z4038 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4060,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u57 Z1234 57),Z2049,(R Z2906 u128 128)⟩,⟨⟨Z428,Z4130,Z428,Z428⟩,(R Z1422 u84 84),(R u112 Z2358 112),Z3169⟩,⟨Z613,Z1583,(R Z2593 u122 122),Z3914⟩,⟨Z905,Z1797,Z2766,Z3991⟩⟩,⟨⟨⟨Z161,Z4077,Z161,Z161⟩,(R (R Z1320 u89 89) u122 122),Z2170,(R (R (R u57 Z2929 57) u61 61) u185 185)⟩,⟨⟨Z484,Z4154,Z484,Z484⟩,Z1491,(R u112 Z2418 112),Z3275⟩,⟨Z682,Z1625,(R (R Z2646 u113 113) u123 123),(R Z3937 u63 63)⟩,⟨Z967,Z1846,Z2796,Z4009⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4095,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R Z1374 u89 89) u123 123),Z2227,(R u57 Z3015 57)⟩,⟨Z524,Z1523,(R (R u112 Z2482 112) u128 128),Z3375⟩,⟨Z745,Z1701,Z2662,Z3955⟩,⟨(R u70 Z1100 70),(R u6 Z1924 6),Z2836,Z4026⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4112 u63 63),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1390,(R u112 Z2268 112),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨Z569,Z1561,Z2553,Z3854⟩,⟨Z847,Z1754,(R Z2695 u84 84),Z3974⟩,⟨(R u71 Z1156 71),(R u71 Z1994 71),Z2856,(R Z4043 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4048,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1191,(R u71 Z2003 71),(R Z2881 u184 184)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4118 u106 106),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1395,(R (R Z2301 u61 61) u173 173),(R u125 (R u121 Z3136 121) 125)⟩,⟨Z577,Z1566,(R Z2564 u178 178),Z3897⟩,⟨Z863,Z1775,Z2700,Z3980⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4065,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1291 u154 154),(R u57 Z2070 57),(R Z2911 u128 128)⟩,⟨⟨Z440,Z4136,Z440,Z440⟩,Z1428,Z2382,(R (R Z3180 u61 61) u190 190)⟩,⟨(R u6 Z651 6),(R Z1608 u160 160),(R Z2618 u179 179),Z3922⟩,⟨Z935,(R Z1824 u164 164),Z2780,Z3996⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4083,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1346 u155 155),Z2201,(R u57 Z2951 57)⟩,⟨⟨Z503,Z4159,Z503,Z503⟩,Z1509,Z2434,Z3317⟩,⟨(R u71 Z717 71),(R Z1637 u128 128),Z2651,Z3944⟩,⟨(R Z977 u148 148),Z1851,Z2804,(R Z4014 u63 63)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4100,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1379,Z2238,Z3065⟩,⟨(R Z550 u140 140),Z1531,(R (R u112 Z2487 112) u128 128),Z3427⟩,⟨(R u112 Z775 112),Z1722,Z2667,Z3960⟩,⟨(R u7 Z1127 7),(R u70 Z1946 70),Z2841,(R Z4031 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4052 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1212 u84 84),Z2017,Z2889⟩,⟨⟨(R u65 Z396 65),(R (R Z4122 u63 63) u106 106),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1407,Z2329,(R u125 (R u121 Z3143 121) 125)⟩,⟨Z590,Z1571,Z2580,Z3904⟩,⟨Z889,Z1783,Z2754,Z3984⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4070,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1306,Z2132,(R u57 Z2918 57)⟩,⟨⟨(R Z469 u106 106),Z4147,(R Z469 u106 106),(R Z469 u106 106)⟩,(R (R Z1453 u61 61) u157 157),(R u112 Z2410 112),(R u125 Z3194 125)⟩,⟨(R u70 Z668 70),Z1614,Z2630,Z3928⟩,⟨(R Z945 u84 84),Z1829,Z2785,Z4002⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4087,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1354,(R (R Z2219 u105 105) u123 123),(R u57 Z2955 57)⟩,⟨⟨Z510,Z4163,Z510,Z510⟩,Z1514,(R u112 Z2466 112),Z3321⟩,⟨(R u71 Z726 71),(R u65 Z1670 65),Z2655,Z3948⟩,⟨(R Z1054 u69 69),Z1880,Z2812,Z4018⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4104,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1383,(R u112 Z2255 112),(R Z3074 u188 188)⟩,⟨Z554,Z1535,(R u57 Z2497 57),Z3524⟩,⟨(R u112 Z784 112),(R Z1743 u106 106),Z2678,Z3967⟩,⟨(R u71 Z1144 71),(R u70 Z1951 70),Z2846,(R Z4035 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4057,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 Z1226 57),Z2043,Z2898⟩,⟨⟨Z421,Z4127,Z421,Z421⟩,Z1414,Z2346,(R u125 (R u121 Z3150 121) 125)⟩,⟨Z609,Z1579,(R (R Z2589 u113 113) u122 122),Z3910⟩,⟨Z900,Z1794,Z2762,Z3988⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4074,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1317 u89 89) u122 122),(R Z2141 u170 170),(R u57 Z2926 57)⟩,⟨⟨Z474,Z4151,Z474,Z474⟩,Z1485,(R u112 Z2414 112),(R u125 Z3253 125)⟩,⟨(R u70 Z676 70),Z1619,(R Z2643 u113 113),Z3933⟩,⟨Z958,Z1839,Z2792,Z4006⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4091 u106 106),(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1371 u89 89) u123 123),Z2223,(R u57 Z3003 57)⟩,⟨⟨Z519,(R Z4167 u63 63),Z519,Z519⟩,Z1519,(R u112 Z2474 112),Z3353⟩,⟨(R u71 Z732 71),Z1693,Z2659,Z3952⟩,⟨(R u70 Z1095 70),(R Z1902 u69 69),Z2833,Z4022⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4109,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1387,Z2259,(R Z3078 u188 188)⟩,⟨Z563,Z1540,(R u57 Z2505 57),Z3696⟩,⟨(R u65 Z830 65),Z1748,Z2685,Z3971⟩,⟨(R u71 Z1152 71),(R u71 Z1988 71),Z2853,(R Z4039 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4061,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u57 Z1235 57),(R u112 Z2051 112),(R Z2907 u128 128)⟩,⟨⟨Z431,(R Z4131 u63 63),Z431,Z431⟩,(R Z1423 u84 84),(R u112 Z2359 112),Z3172⟩,⟨(R Z627 u69 69),Z1584,Z2594,Z3915⟩,⟨Z907,Z1798,Z2767,Z3992⟩⟩,⟨⟨⟨Z162,Z4078,Z162,Z162⟩,(R Z1321 u122 122),Z2179,(R u57 Z2947 57)⟩,⟨⟨Z490,Z4155,Z490,Z490⟩,Z1492,Z2419,Z3277⟩,⟨(R u7 Z704 7),Z1627,Z2647,(R Z3938 u63 63)⟩,⟨(R Z972 u148 148),Z1847,Z2797,Z4010⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4096,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1375,Z2231,Z3052⟩,⟨Z525,Z1525,(R u112 Z2483 112),Z3384⟩,⟨Z751,Z1704,Z2663,Z3956⟩,⟨(R u70 Z1102 70),(R u70 Z1938 70),Z2837,Z4027⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4113 u106 106),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1391,Z2269,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨Z572,Z1562,Z2557,Z3866⟩,⟨Z849,Z1760,(R Z2696 u84 84),Z3976⟩,⟨Z1158,(R u71 Z1997 71),Z2858,(R Z4044 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4049,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1198,(R u71 Z2004 71),(R Z2882 u184 184)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4119 u106 106),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1402,(R u125 Z2305 125),(R u125 (R u121 Z3137 121) 125)⟩,⟨Z578,Z1567,(R Z2565 u178 178),Z3898⟩,⟨Z868,Z1777,Z2704,(R Z3981 u84 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4066 u106 106),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1292 u154 154),(R u57 Z2076 57),(R u57 Z2914 57)⟩,⟨⟨Z450,Z4137,Z450,Z450⟩,Z1434,Z2393,(R (R Z3181 u61 61) u190 190)⟩,⟨(R u70 Z661 70),(R Z1609 u160 160),(R Z2619 u179 179),Z3925⟩,⟨Z937,Z1826,Z2782,Z3997⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4084,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1347 u155 155),Z2203,(R u57 Z2952 57)⟩,⟨⟨Z504,Z4160,Z504,Z504⟩,Z1510,(R u112 Z2462 112),Z3318⟩,⟨(R u71 Z720 71),(R Z1638 u128 128),Z2652,(R Z3945 u84 84)⟩,⟨(R Z1027 u5 5),Z1860,Z2806,(R Z4015 u84 84)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4101 u63 63),(R u71 Z302 71),(R u71 Z302 71)⟩,Z1380,Z2239,Z3070⟩,⟨(R Z551 u140 140),Z1532,(R u57 Z2490 57),Z3472⟩,⟨Z777,Z1725,Z2674,Z3962⟩,⟨(R u7 Z1129 7),(R u70 Z1947 70),Z2843,(R Z4032 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4053,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u57 Z1220 57),(R Z2035 u48 48),Z2891⟩,⟨⟨(R u65 Z399 65),Z4123,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1408,Z2334,(R u125 (R u121 Z3144 121) 125)⟩,⟨Z596,Z1572,Z2583,(R Z3906 u84 84)⟩,⟨(R Z892 u84 84),Z1784,Z2755,Z3985⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4071,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1307,(R Z2138 u170 170),(R u57 Z2920 57)⟩,⟨⟨(R Z471 u106 106),Z4148,(R Z471 u106 106),(R Z471 u106 106)⟩,(R Z1475 u89 89),(R u112 Z2411 112),(R (R Z3210 u122 122) u128 128)⟩,⟨(R u70 Z670 70),Z1615,Z2639,Z3929⟩,⟨(R Z947 u84 84),Z1831,Z2786,Z4003⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4088,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1356,(R (R Z2220 u105 105) u123 123),(R u57 Z2956 57)⟩,⟨⟨Z512,(R Z4164 u63 63),Z512,Z512⟩,Z1516,(R u112 Z2468 112),Z3325⟩,⟨(R u71 Z727 71),(R u65 Z1673 65),Z2656,Z3949⟩,⟨(R Z1055 u69 69),Z1889,Z2813,Z4019⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4106,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1384,(R u112 Z2256 112),(R Z3075 u188 188)⟩,⟨Z557,Z1536,(R u57 Z2499 57),Z3613⟩,⟨Z786,(R Z1744 u106 106),Z2679,Z3968⟩,⟨(R u71 Z1146 71),Z1952,Z2847,(R Z4036 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4058,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u57 Z1229 57),(R u112 Z2045 112),Z2901⟩,⟨⟨Z424,Z4128,Z424,Z424⟩,Z1417,Z2348,(R u125 Z3155 125)⟩,⟨Z610,Z1581,(R (R Z2591 u113 113) u122 122),Z3912⟩,⟨Z902,Z1795,Z2764,Z3989⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4075,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1318 u89 89) u122 122),(R Z2142 u170 170),(R u57 Z2927 57)⟩,⟨⟨Z478,(R Z4152 u63 63),Z478,Z478⟩,Z1488,(R u112 Z2415 112),Z3257⟩,⟨(R u70 Z677 70),Z1621,(R (R Z2644 u113 113) u123 123),Z3934⟩,⟨Z960,Z1841,Z2793,Z4007⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4092,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1372 u89 89) u123 123),Z2225,(R u57 Z3013 57)⟩,⟨Z521,Z1520,(R u112 Z2476 112),Z3372⟩,⟨Z735,Z1695,Z2660,Z3953⟩,⟨(R u70 Z1097 70),Z1905,Z2834,Z4023⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4110,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1388,(R u112 Z2266 112),Z3098⟩,⟨Z566,Z1545,(R u57 Z2506 57),Z3756⟩,⟨(R (R Z840 u89 89) u113 113),Z1751,Z2687,Z3972⟩,⟨(R u71 Z1153 71),(R u71 Z1991 71),Z2854,(R Z4041 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4062 u63 63),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1269,(R u112 Z2054 112),Z2908⟩,⟨⟨Z433,Z4133,Z433,Z433⟩,(R Z1425 u84 84),(R u112 Z2369 112),Z3173⟩,⟨(R Z628 u69 69),Z1586,Z2607,Z3916⟩,⟨Z913,Z1799,Z2768,(R Z3993 u106 106)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4079 u106 106),(R Z188 u84 84),(R Z188 u84 84)⟩,Z1322,(R Z2191 u171 171),(R u57 Z2948 57)⟩,⟨⟨Z493,Z4156,Z493,Z493⟩,Z1493,Z2421,Z3279⟩,⟨(R u7 Z706 7),Z1634,Z2648,Z3941⟩,⟨(R Z973 u148 148),Z1848,Z2800,Z4011⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4097,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1376,Z2232,Z3057⟩,⟨Z526,Z1526,(R (R u112 Z2484 112) u128 128),Z3385⟩,⟨(R Z763 u48 48),Z1705,Z2664,(R Z3957 u106 106)⟩,⟨(R u70 Z1103 70),(R u70 Z1940 70),Z2838,Z4028⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4114 u106 106),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1392,(R Z2273 u106 106),(R (R Z3102 u122 122) u123 123)⟩,⟨Z574,Z1563,Z2560,Z3868⟩,⟨Z856,Z1763,(R Z2697 u84 84),(R Z3977 u63 63)⟩,⟨Z1163,(R u71 Z1999 71),Z2859,(R Z4045 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478987 ok2478987)
