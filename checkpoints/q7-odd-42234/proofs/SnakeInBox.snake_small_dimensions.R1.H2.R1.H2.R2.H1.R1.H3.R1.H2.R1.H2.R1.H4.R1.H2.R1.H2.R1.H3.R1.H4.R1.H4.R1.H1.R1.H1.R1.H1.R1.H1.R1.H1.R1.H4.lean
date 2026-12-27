import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2446676 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3539321) (lf 286739) (lf 286739)) (lf 15906250925) (lf 58829979623499) (lf 7584129097)) (node (node (lf 118208171532435) (lf 109964048269376) (lf 118208171532435) (lf 118208171532435)) (lf 104465954168998) (lf 5839167571) (lf 132507192058063)) (node (node (lf 4228112411) (lf 2031736) (lf 4228112411) (lf 4228112411)) (lf 68723570860085) (lf 123709622493337) (lf 1153060608667254972)) (node (lf 30239724199971) (lf 9445602263833815416992) (lf 122610245099727) (lf 3408183))) (node (node (node (lf 1679533) (lf 117657945423896) (lf 1679533) (lf 1679533)) (lf 11745452199) (lf 6241787981) (lf 109412288176133265261412394)) (node (node (lf 101715094462601) (lf 131954818023496) (lf 101715094462601) (lf 101715094462601)) (lf 35737953542169) (lf 12544182333624451366932) (lf 132507191877809)) (node (lf 1318945) (lf 103916399665309) (lf 104576584816600607743361050) (lf 3350935)) (node (lf 1384489) (lf 55531042054213) (lf 123709890961617) (lf 3178821))) (node (node (node (lf 84672462880915) (lf 1376296) (lf 84672462880915) (lf 84672462880915)) (lf 132503030833321) (lf 5436465227) (lf 68726792478797)) (node (node (lf 102815008792731) (lf 125358687682646) (lf 102815008792731) (lf 102815008792731)) (lf 136901614297257) (lf 999917878962077846) (lf 1666398938913718322)) (node (lf 1335331) (lf 11732417495893935505438) (lf 68725987057749) (lf 3260687)) (node (lf 1400875) (lf 47834057990211) (lf 7181492323) (lf 3424599))) (node (node (node (lf 117110136348821) (lf 126456051843126) (lf 117110136348821) (lf 117110136348821)) (lf 33538661834773) (lf 8781650092566125297862) (lf 139104127639725)) (node (node (lf 10805813403) (lf 131956697071716) (lf 10805813403) (lf 10805813403)) (lf 94905178124558541550665770) (lf 66526426865737) (lf 16711884985)) (node (lf 55528894341157) (lf 11806208975238779568160) (lf 123709890928797) (lf 3277089)) (node (lf 837765199746654370) (lf 1035945575865442498) (lf 15973802182) (lf 3342701)))) (node (node (node (node (lf 1335443) (lf 3391869) (lf 1335443) (lf 1335443)) (lf 8707709976289488486564) (lf 113813212455107) (lf 6778593321)) (node (node (lf 963857191877664914) (lf 125357211287616) (lf 963857191877664914) (lf 963857191877664914)) (lf 104465886920854) (lf 6107619411) (lf 1080995317913796814)) (node (lf 6375858207) (lf 35738221977629) (lf 136904298930329) (lf 141303956250849)) (node (lf 100616656707747) (lf 5033746499) (lf 1004422578034032798) (lf 3391803))) (node (node (node (lf 148439304618014) (lf 128653061865496) (lf 148439304618014) (lf 148439304618014)) (lf 16040452263) (lf 14027432139) (lf 131407546245291)) (node (node (lf 6789122479188201341064) (lf 117661971955796) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279119897) (lf 121510330671253) (lf 141303419117745)) (node (lf 10625612834976808796184) (lf 106115557138589) (lf 122610245001371) (lf 3547567)) (node (lf 101716705222823) (lf 117111478853827) (lf 123709622460577) (lf 3342663))) (node (node (node (lf 46732801155093) (lf 109963242962996) (lf 46732801155093) (lf 46732801155093)) (lf 1080969475564880044) (lf 6375989319) (lf 68727060930605)) (node (node (lf 120409073885339) (lf 1753174) (lf 120409073885339) (lf 120409073885339)) (lf 101716973658265) (lf 48934106603593) (lf 2039989)) (node (lf 6644129827) (lf 106115691405471) (lf 68725718556749) (lf 3227925)) (node (lf 58827831861283) (lf 113812943986883) (lf 7181459491) (lf 3277149))) (node (node (node (lf 47832447000599) (lf 105565599039546) (lf 47832447000599) (lf 47832447000599)) (lf 11363464596172608782356) (lf 12396716465226540220488) (lf 139104396091597)) (node (node (lf 10805813397) (lf 128658296356966) (lf 10805813397) (lf 10805813397)) (lf 105015911211163) (lf 66526963769369) (lf 8389615675)) (node (lf 99517145063587) (lf 141300197744829) (lf 9298167940976408625308) (lf 3227941)) (node (lf 3020251173) (lf 4899528713) (lf 130857387475110) (lf 3359091)))) (node (node (node (node (lf 145140367032329) (lf 3506557) (lf 145140367032329) (lf 145140367032329)) (lf 4228243499) (lf 129207314784459) (lf 8120770601)) (node (node (lf 84628054252200188107210772) (lf 136352327729216) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 31339772813337) (lf 6107586579) (lf 1076488969238724782)) (node (lf 14966595743) (lf 68723570810925) (lf 9150562459341049888920) (lf 1157563659344150720)) (node (lf 127005875314855) (lf 13624713411) (lf 12986944728738600517664) (lf 3162431))) (node (node (node (lf 13825851550) (lf 1245208) (lf 13825851550) (lf 13825851550)) (lf 62126769446953) (lf 14027432133) (lf 130857723322538)) (node (node (lf 7969822190145161576584) (lf 126458065109076) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288719541) (lf 12617996333166656897094) (lf 9445818464107209818288)) (node (lf 123708011454623) (lf 9298023808194401697948) (lf 120960977551514) (lf 3178765)) (node (lf 101716168319113) (lf 125907840344261) (lf 9445746397716005191840) (lf 3211601))) (node (node (node (lf 86321931657363) (lf 128654940913716) (lf 86321931657363) (lf 86321931657363)) (lf 3557187603) (lf 14966989007) (lf 132507057873125)) (node (node (lf 120409073868947) (lf 125359358771296) (lf 120409073868947) (lf 120409073868947)) (lf 136902151184553) (lf 66526963769431) (lf 1876181)) (node (lf 11476983971) (lf 105015911309471) (lf 123709890977997) (lf 3227927)) (node (lf 129204361732267) (lf 127007486189767) (lf 59930162520101) (lf 3440993))) (node (node (node (lf 10256777031044749778962) (lf 119859250413626) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 103915996881045) (lf 132506252353743) (lf 9298226494919463764140)) (node (node (lf 14832345237) (lf 1884262) (lf 14832345237) (lf 14832345237)) (lf 855787295844155546) (lf 136903762043093) (lf 2072701)) (node (lf 125905692598437) (lf 106115557171377) (lf 53332690001999) (lf 3211569)) (node (lf 7315234853) (lf 114912455614601) (lf 6913040425) (lf 3539315)))) (node (node (node (node (lf 13423149193) (lf 102264782405656) (lf 13423149193) (lf 13423149193)) (lf 11879702699) (lf 981897982156300482) (lf 59930565173291)) (node (node (lf 88520954929301) (lf 117661166649416) (lf 88520954929301) (lf 88520954929301)) (lf 66524816023607) (lf 51133264076821) (lf 132507192107217)) (node (lf 12819095703) (lf 106115557187757) (lf 52232909905947) (lf 3195139)) (node (lf 127005875364007) (lf 46734143692867) (lf 123710025179297) (lf 3375425))) (node (node (node (lf 5570256915) (lf 125355600674856) (lf 5570256915) (lf 5570256915)) (lf 106114751783081) (lf 15906480325) (lf 1941613)) (node (node (lf 50031738707987) (lf 138552693194836) (lf 50031738707987) (lf 50031738707987)) (lf 106115288719529) (lf 122609976533143) (lf 1007699)) (node (lf 123708011454617) (lf 1564735) (lf 68725987057755) (lf 3293453)) (node (lf 792726454291169416) (lf 1026937276964839618) (lf 6913040483) (lf 3490133))) (node (node (node (lf 117108525670547) (lf 105565330604086) (lf 117108525670547) (lf 117108525670547)) (lf 1482805) (lf 16040714443) (lf 139104127639781)) (node (node (lf 6241361947) (lf 138553498501216) (lf 6241361947) (lf 6241361947)) (lf 9150449853405433594024) (lf 66526426882073) (lf 2039929)) (node (lf 29140078338083) (lf 860289795624386718) (lf 121510733455517) (lf 3162395)) (node (lf 102816082649251) (lf 127008023044291) (lf 129757741613220) (lf 3342697))) (node (node (node (lf 100615985504407) (lf 128655343566906) (lf 100615985504407) (lf 100615985504407)) (lf 11437260579666835947542) (lf 132506252353737) (lf 13503521126143398363182)) (node (node (lf 2214846491) (lf 136355548954736) (lf 2214846491) (lf 2214846491)) (lf 35738222026805) (lf 136903762043081) (lf 14020088513050138345532)) (node (lf 1026919682631049378) (lf 9445602264933595545776) (lf 123710025195727) (lf 3473717)) (node (lf 12684992683) (lf 972888033719779464) (lf 8121016393) (lf 3424633))))) (node (node (node (node (node (lf 548883) (lf 3187075) (lf 548883) (lf 548883)) (lf 12684992677) (lf 58829979607107) (lf 7584129065)) (node (node (lf 118209782145171) (lf 116561118134336) (lf 118209782145171) (lf 118209782145171)) (lf 104465954168982) (lf 6107603027) (lf 132507192058031)) (node (node (lf 6375596059) (lf 2064508) (lf 6375596059) (lf 6375596059)) (lf 68723570860077) (lf 119311307448473) (lf 141304224686305)) (node (lf 56628540137507) (lf 4765294659) (lf 122610245099679) (lf 3424567))) (node (node (node (lf 13691617436) (lf 123155503644696) (lf 13691617436) (lf 13691617436)) (lf 12819226795) (lf 7315529805) (lf 109412288167125515646877738)) (node (node (lf 101715094446217) (lf 136352864600136) (lf 101715094446217) (lf 101715094446217)) (lf 66524816023605) (lf 12544200349672429617172) (lf 141303419347153)) (node (lf 53330676293663) (lf 139100906021037) (lf 122610379350219) (lf 3416479)) (node (lf 97318121824421) (lf 55531042086981) (lf 141302345474257) (lf 3227973))) (node (node (node (lf 1220629) (lf 100067638165556) (lf 1220629) (lf 1220629)) (lf 132504104607917) (lf 5436465223) (lf 68726792478765)) (node (node (lf 120407194837147) (lf 126458199326806) (lf 120407194837147) (lf 120407194837147)) (lf 136901614297241) (lf 122060220711062) (lf 2072825)) (node (lf 2885984291) (lf 11732417495893667069982) (lf 53332555767837) (lf 3293455)) (node (lf 58827831877675) (lf 56630687883331) (lf 6913024067) (lf 3490135))) (node (node (node (lf 954862087519248530) (lf 136351656640566) (lf 954862087519248530) (lf 954862087519248530)) (lf 33538930286613) (lf 1712209) (lf 139104396091621)) (node (node (lf 10537361557) (lf 136354743648356) (lf 10537361557) (lf 10537361557)) (lf 94905178124558541550665754) (lf 48933972287513) (lf 140754200232120)) (node (lf 10773132750418941878306) (lf 11806208975238511067168) (lf 139103322218701) (lf 3293473)) (node (lf 1053937981860438178) (lf 1646665) (lf 15973802150) (lf 3162479)))) (node (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (lf 3288719399) (lf 129206509478091) (lf 8121098313)) (node (node (lf 963870386419859607) (lf 126456722931776) (lf 963870386419859607) (lf 963870386419859607)) (lf 1515577) (lf 5839151171) (lf 1080995317913796782)) (node (lf 10805829787) (lf 68723839311925) (lf 136903761928345) (lf 141303956250817)) (node (lf 127004935774371) (lf 6644359235) (lf 1843297) (lf 3440955))) (node (node (node (lf 1433759) (lf 131951596797976) (lf 1433759) (lf 1433759)) (lf 16040583343) (lf 13758980293) (lf 130307900137643)) (node (node (lf 7969714099905612644488) (lf 119860995244116) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524816023593) (lf 14832803989) (lf 1153054011731837136)) (node (lf 123705863954589) (lf 139101174472877) (lf 122060556427466) (lf 3383707)) (node (lf 97318121824393) (lf 125907571876035) (lf 141302345441441) (lf 3162443))) (node (node (node (lf 46732801187861) (lf 123157382692916) (lf 46732801187861) (lf 46732801187861)) (lf 3691421747) (lf 100949364644900102929465414) (lf 68726792429645)) (node (node (lf 102815008776339) (lf 123159932829786) (lf 102815008776339) (lf 102815008776339)) (lf 136901614280873) (lf 66526426882133) (lf 2072805)) (node (lf 87650737709102135901454371) (lf 106115691372719) (lf 68725718556701) (lf 3277077)) (node (lf 10994520702001000833058) (lf 118210990497987) (lf 1876069) (lf 3318163))) (node (node (node (lf 47832446984211) (lf 109963645616186) (lf 47832446984211) (lf 47832446984211)) (lf 11363446580124630417428) (lf 114912858317001) (lf 139104396091565)) (node (node (lf 12684894365) (lf 131956831289446) (lf 12684894365) (lf 12684894365)) (lf 855787295844155546) (lf 66526426767385) (lf 8255266907)) (node (lf 125905424130211) (lf 106115691389105) (lf 1826911) (lf 3309861)) (node (lf 4094009387) (lf 114912455614661) (lf 7584145509) (lf 3391859)))) (node (node (node (node (lf 110512261243017) (lf 3539325) (lf 110512261243017) (lf 110512261243017)) (lf 4228243495) (lf 120410416439491) (lf 13282160192310947151912)) (node (node (lf 84628054252196339615170568) (lf 138551351017536) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 66524279136309) (lf 1744981) (lf 1974385)) (node (lf 10671579287) (lf 68723570810909) (lf 9150593986187708924056) (lf 1157563658807279808)) (node (lf 100617059360931) (lf 13624729795) (lf 12986944728738332016672) (lf 3277119))) (node (node (node (lf 1812111379) (lf 102265856147496) (lf 1812111379) (lf 1812111379)) (lf 11216124826914795126824) (lf 14832771277) (lf 1071986469458493610)) (node (node (lf 7969822190145161560200) (lf 128657088397396) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101717107974313) (lf 12617996333166656897046) (lf 1153054011731607728)) (node (lf 106113677893785) (lf 9298023808194401632412) (lf 122060489179290) (lf 3195149)) (node (lf 101716705222793) (lf 125908377215173) (lf 9445746397716005126304) (lf 3375445))) (node (node (node (lf 99516071190675) (lf 138550545711156) (lf 99516071190675) (lf 99516071190675)) (lf 3959873587) (lf 16040730831) (lf 139104396091627)) (node (node (lf 837756402579759250) (lf 128657893703776) (lf 837756402579759250) (lf 837756402579759250)) (lf 136902151184537) (lf 53332287348761) (lf 1876149)) (node (lf 93469629776035) (lf 864796144299327662) (lf 139103322218715) (lf 3424537)) (node (lf 102815948431523) (lf 127008023060679) (lf 6778560549) (lf 3490145))) (node (node (node (lf 87421443301523) (lf 123157785346106) (lf 87421443301523) (lf 87421443301523)) (lf 12148056213) (lf 123709085556937) (lf 9298240007367613317292)) (node (node (lf 14832607389) (lf 131957099724906) (lf 14832607389) (lf 14832607389)) (lf 103366643761306) (lf 123709622509769) (lf 1711436586065690716)) (node (lf 125906229469349) (lf 141300197728441) (lf 53332690001951) (lf 3375413)) (node (lf 7315365933) (lf 119310502125705) (lf 8121098343) (lf 3252619)))) (node (node (node (node (lf 147339658756124) (lf 105563317338136) (lf 147339658756124) (lf 147339658756124)) (lf 11879702695) (lf 1053955576194228418) (lf 109412288176133265261609034)) (node (node (lf 101715094462613) (lf 123158724870216) (lf 101715094462613) (lf 101715094462613)) (lf 66524279136297) (lf 48933972254741) (lf 132507192107185)) (node (lf 14966579351) (lf 106115557187741) (lf 50033349713947) (lf 3219847)) (node (lf 819750800968704162) (lf 46734412128323) (lf 141302345490641) (lf 3408193))) (node (node (node (lf 10134659219) (lf 126455112319016) (lf 10134659219) (lf 10134659219)) (lf 132503030849705) (lf 15906611405) (lf 62129722712165)) (node (node (lf 10404224882845128286226) (lf 1736788) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115288719513) (lf 122060287959238) (lf 1007667)) (node (lf 864779649745649816) (lf 35738356244535) (lf 68725718605909) (lf 3326221)) (node (lf 828755251310133384) (lf 1026937276964864197) (lf 7181475939) (lf 3539285))) (node (node (node (lf 99516339658901) (lf 109963377180726) (lf 99516339658901) (lf 99516339658901)) (lf 33538930286643) (lf 14966972615) (lf 130307900350669)) (node (node (lf 4093878293) (lf 1835104) (lf 4093878293) (lf 4093878293)) (lf 9150449853405433594008) (lf 53332287332425) (lf 206716306915384)) (node (lf 55528894275619) (lf 1581121) (lf 139103053766861) (lf 3244315)) (node (lf 129204361715875) (lf 127008023109831) (lf 1892455) (lf 3391851))) (node (node (node (lf 118208171548823) (lf 131953878499386) (lf 118208171548823) (lf 118208171548823)) (lf 11437233557518980268054) (lf 1008921229322191048) (lf 132507192090855)) (node (node (lf 2214846487) (lf 138554572243056) (lf 2214846487) (lf 2214846487)) (lf 68723839311931) (lf 119311441666201) (lf 1711436585126035516)) (node (lf 1026919682631073957) (lf 9445602264933595545760) (lf 123710025195679) (lf 3506485)) (node (lf 15906218155) (lf 972891882211819656) (lf 8121016361) (lf 3449251))))) (node (node (node (node (node (lf 548899) (lf 3219847) (lf 548899) (lf 548899)) (lf 15906218149) (lf 12175256455500821782594) (lf 8121000009)) (node (node (lf 118209782210711) (lf 117660629778496) (lf 118209782210711) (lf 118209782210711)) (lf 101167352037526) (lf 5704933443) (lf 131407411994831)) (node (lf 4228112407) (lf 68723570860061) (lf 136904298930377) (lf 141304224686273)) (node (lf 56628540203047) (lf 5033730115) (lf 1008928926708908190) (lf 3522871))) (node (node (node (lf 385055) (lf 125354526933016) (lf 385055) (lf 385055)) (lf 16040452267) (lf 7315497029) (lf 109412288176132714901618730)) (node (node (lf 101715631349897) (lf 138551887888456) (lf 101715631349897) (lf 101715631349897)) (lf 31339638497305) (lf 14832836821) (lf 141303419347121)) (node (lf 53330676293661) (lf 139100906021021) (lf 122610379350171) (lf 3449251)) (node (lf 101716168335525) (lf 11953940561512800755778) (lf 123709890896033) (lf 3342661))) (node (node (node (lf 29138736029715) (lf 102266661453876) (lf 29138736029715) (lf 29138736029715)) (lf 132504104607913) (lf 6376005711) (lf 68727060930661)) (node (node (lf 102814874558611) (lf 136353804124246) (lf 102814874558611) (lf 102814874558611)) (lf 106115288703145) (lf 1777753) (lf 2040037)) (node (lf 6644080675) (lf 106115691405495) (lf 68725987057741) (lf 3326223)) (node (lf 58827026554915) (lf 56630687948871) (lf 6913024035) (lf 3359067))) (node (node (node (lf 954862087519273109) (lf 138550679928886) (lf 954862087519273109) (lf 954862087519273109)) (lf 33538661720085) (lf 62128917192781) (lf 132507057823949)) (node (node (lf 12684861595) (lf 138553766936676) (lf 12684861595) (lf 12684861595)) (lf 94905178115550791936065562) (lf 66526426865689) (lf 8389615723)) (node (lf 10773348923201055662114) (lf 11806208974138999439392) (lf 139103322218653) (lf 3391779)) (node (lf 1053944579064430763) (lf 44535120453701) (lf 130857387475110) (lf 3285391)))) (node (node (node (node (lf 1597603) (lf 3441021) (lf 1597603) (lf 1597603)) (lf 4228259887) (lf 120410282221763) (lf 8121098281)) (node (node (lf 963870386419851410) (lf 128655746220096) (lf 963870386419851410) (lf 963870386419851410)) (lf 35737953558581) (lf 5839151123) (lf 1080995317913600174)) (node (lf 10805829783) (lf 68723839311917) (lf 8265118743802991411352) (lf 141303956119745)) (node (lf 100617059377319) (lf 6644392003) (lf 53332690051105) (lf 3522875))) (node (node (node (lf 1695903) (lf 136349643374616) (lf 1695903) (lf 1695903)) (lf 8781505959783715651750) (lf 14832738507) (lf 131407411765419)) (node (node (lf 7969822190145161576596) (lf 123159530176596) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524816023577) (lf 990910679573102740) (lf 1153054011731837104)) (node (lf 106113677910169) (lf 139101174472861) (lf 999920078253801626) (lf 3211529)) (node (lf 101716168335497) (lf 125907840311491) (lf 9445746397716005191888) (lf 3260747))) (node (node (node (lf 10182836931263069331474) (lf 125356405981236) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 3959857203) (lf 14027448523) (lf 68726792429613)) (node (node (lf 120407194820755) (lf 138553095848026) (lf 120407194820755) (lf 120407194820755)) (lf 136901614280857) (lf 48934106603545) (lf 2072789)) (node (lf 11208532131) (lf 106115691372703) (lf 105180088500219139439820828) (lf 3162391)) (node (lf 10994736874783114616866) (lf 127007083520195) (lf 6778806309) (lf 3342687))) (node (node (node (lf 47832447049751) (lf 116560715481146) (lf 47832447049751) (lf 47832447049751)) (lf 11363464594523139899412) (lf 123709085573321) (lf 9298240007368016167116)) (node (node (lf 14832378013) (lf 136354877866086) (lf 14832378013) (lf 14832378013)) (lf 104466222637226) (lf 123709622509781) (lf 8255266875)) (node (lf 99517413499043) (lf 106115691323553) (lf 53332690034775) (lf 3162411)) (node (lf 7315234859) (lf 110514274869385) (lf 8121016421) (lf 3424627)))) (node (node (node (node (lf 11275534473) (lf 3383707) (lf 11275534473) (lf 11275534473)) (lf 7449468967) (lf 129207314800843) (lf 1925227)) (node (node (lf 84628054252200188107210760) (lf 1572928) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 35737953558569) (lf 48933972369429) (lf 7584194641)) (node (lf 12819095707) (lf 95507501207548606221221916) (lf 1794139) (lf 3162371)) (node (lf 127005338427555) (lf 111063963566275) (lf 12986944727638820388896) (lf 3309887))) (node (node (node (lf 3422724115) (lf 109962437656616) (lf 3422724115) (lf 3422724115)) (lf 106114751783085) (lf 15906513101) (lf 129758144315562)) (node (node (lf 50031738724379) (lf 131955623329876) (lf 50031738724379) (lf 50031738724379)) (lf 101717107974297) (lf 12617969311018801217558) (lf 1153054011597390000)) (node (lf 123705863938201) (lf 9298010295745849426076) (lf 1810525) (lf 3244301)) (node (lf 6789194545579406164104) (lf 954875284611965122) (lf 9445746397715736690848) (lf 3391829))) (node (node (node (lf 117108257235091) (lf 1474612) (lf 117108257235091) (lf 117108257235091)) (lf 3691405347) (lf 13893198023) (lf 132507057873101)) (node (node (lf 981871590655615122) (lf 131956428636256) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614182553) (lf 66526426882121) (lf 1745077)) (node (lf 1351717) (lf 864796144299327646) (lf 123709890977949) (lf 3490073)) (node (lf 129204227498147) (lf 118211393151171) (lf 59930162274341) (lf 3514795))) (node (node (node (lf 100615582834835) (lf 125356808634426) (lf 100615582834835) (lf 100615582834835)) (lf 846777897163456660) (lf 132505178579145) (lf 1957999)) (node (node (lf 8117414157133615939732) (lf 138554169589866) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 104466155389082) (lf 136904298930391) (lf 1711436586065690684)) (node (lf 810742502202319010) (lf 141300197728433) (lf 12913153249393756454942) (lf 3391797)) (node (lf 11879686315) (lf 972891882211819716) (lf 7584145481) (lf 3375481)))) (node (node (node (node (lf 1417373) (lf 109961363914776) (lf 1417373) (lf 1417373)) (lf 12819243183) (lf 7315497035) (lf 109412288176133265261609002)) (node (node (lf 119307280507029) (lf 125357748158536) (lf 119307280507029) (lf 119307280507029)) (lf 66524279136281) (lf 12544200349672429731908) (lf 141303419363537)) (node (lf 14966841503) (lf 139101174472891) (lf 104576584825608357357961290) (lf 3227907)) (node (lf 1035927981531660455) (lf 55531042021443) (lf 123710025113761) (lf 3522881))) (node (node (node (lf 10403094675) (lf 131952670539816) (lf 10403094675) (lf 10403094675)) (lf 132504104607919) (lf 8707854109071898132676) (lf 68727060930667)) (node (node (lf 10404368998033204142098) (lf 119861129461846) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136902151184567) (lf 122060287959190) (lf 811091)) (node (lf 1008894837821505688) (lf 35738356211759) (lf 68725718605853) (lf 3162383)) (node (lf 828759099802173576) (lf 1630279) (lf 6778806339) (lf 3359063))) (node (node (node (lf 117108525703317) (lf 123157516910646) (lf 117108525703317) (lf 117108525703317)) (lf 31339638579221) (lf 16040714439) (lf 130307900350637)) (node (node (lf 6241361941) (lf 126459138850916) (lf 6241361941) (lf 6241361941)) (lf 9150418326558640242840) (lf 66526963769429) (lf 17249018073)) (node (lf 29140078370853) (lf 35738356260897) (lf 139103053766813) (lf 3277083)) (node (lf 129205167055019) (lf 963883583378350274) (lf 6913024071) (lf 3441003))) (node (node (node (lf 118209782161559) (lf 138550948364346) (lf 118209782161559) (lf 118209782161559)) (lf 105015777091751) (lf 1080987069898670284) (lf 132507192090831)) (node (node (lf 4228128799) (lf 1966192) (lf 4228128799) (lf 4228128799)) (lf 33539064504365) (lf 136903762043033) (lf 17249050813)) (node (lf 1368103) (lf 9445602264933595480224) (lf 123710025162959) (lf 3522869)) (node (lf 11879686309) (lf 972891882211803272) (lf 6912811049) (lf 3473785))))) (node (node (node (node (node (lf 141841429446674) (lf 3375485) (lf 141841429446674) (lf 141841429446674)) (lf 15906349229) (lf 12175328513094859710530) (lf 8120999977)) (node (node (lf 819742003801809042) (lf 123158187999296) (lf 819742003801809042) (lf 819742003801809042)) (lf 855785096552431766) (lf 5704933395) (lf 131407411994799)) (node (lf 6375596055) (lf 35738221977645) (lf 123709622395033) (lf 141304224555201)) (node (lf 96218610196643) (lf 6644342851) (lf 1008928926440472734) (lf 3359035))) (node (node (node (lf 647215) (lf 126454038577176) (lf 647215) (lf 647215)) (lf 12819226791) (lf 7315628109) (lf 131407546245323)) (node (node (lf 119307817394313) (lf 1638472) (lf 119307817394313) (lf 119307817394313)) (lf 66524279119913) (lf 14832804037) (lf 132507057660081)) (node (lf 53330676293657) (lf 106115557138605) (lf 121510733373595) (lf 3514795)) (node (lf 92919941079177) (lf 112713432342723) (lf 141302345474209) (lf 3162439))) (node (node (node (lf 46732801122323) (lf 105565196386356) (lf 46732801122323) (lf 46732801122323)) (lf 864788446912544936) (lf 5302214727) (lf 68727060930637)) (node (node (lf 120407060603027) (lf 138552827412566) (lf 120407060603027) (lf 120407060603027)) (lf 136902151184565) (lf 53332287348821) (lf 2040021)) (node (lf 2886000675) (lf 106115691405487) (lf 68725987057693) (lf 3178773)) (node (lf 58827831894059) (lf 12027736546106405347394) (lf 7181459523) (lf 3391835))) (node (node (node (lf 1237015) (lf 1490998) (lf 1237015) (lf 1237015)) (lf 11363464596172608782372) (lf 62128917192777) (lf 132507057823917)) (node (node (lf 14832345243) (lf 1867876) (lf 14832345243) (lf 14832345243)) (lf 105016045559979) (lf 66526963769417) (lf 8389615707)) (node (lf 95119098552483) (lf 106115691421873) (lf 9298154428528259072156) (lf 3457315)) (node (lf 1417261) (lf 40136939708425) (lf 15503769766) (lf 3482023)))) (node (node (node (node (lf 13020446866) (lf 3473789) (lf 13020446866) (lf 13020446866)) (lf 3154468903) (lf 129206375243971) (lf 7583899689)) (node (node (lf 1253401) (lf 131954281152576) (lf 1253401) (lf 1253401)) (lf 31339772813353) (lf 6107586627) (lf 1080995317645164718)) (node (lf 12819112095) (lf 68723839311901) (lf 9150593986187843240088) (lf 141303419248833)) (node (lf 127005338443943) (lf 13356277955) (lf 12986944728738600517712) (lf 3277117))) (node (node (node (lf 1695919) (lf 138548666662936) (lf 1695919) (lf 1695919)) (lf 1450033) (lf 15906480331) (lf 130857723322570)) (node (node (lf 7969822186296669536392) (lf 125358553464916) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279021593) (lf 1761367) (lf 1085498367919390896)) (node (lf 123705863954585) (lf 9298023808194401697964) (lf 122060556427418) (lf 3227913)) (node (lf 101716705222821) (lf 117111747322053) (lf 8302034753247350751392) (lf 3408207))) (node (node (node (lf 10182981046451145187346) (lf 126455917625396) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 3557187619) (lf 14027448519) (lf 110016382146554406048989228)) (node (node (lf 120409073901723) (lf 1785946) (lf 120409073901723) (lf 120409073901723)) (lf 106115288604825) (lf 53332287348809) (lf 2072757)) (node (lf 11476967587) (lf 105015911309487) (lf 123709890978005) (lf 3211543)) (node (lf 102816082665643) (lf 118211393167559) (lf 59930162520133) (lf 3408225))) (node (node (node (lf 10256632915856673923090) (lf 117660227125306) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 11363464596172608667668) (lf 132505178595529) (lf 9298240007368016167084)) (node (node (lf 12684861589) (lf 138553901154406) (lf 12684861589) (lf 12684861589)) (lf 104466222637210) (lf 119311441764553) (lf 8255135803)) (node (lf 99517413531813) (lf 141300197744801) (lf 53332690034767) (lf 3309867)) (node (lf 7315267629) (lf 119311039013063) (lf 6913040457) (lf 3506547)))) (node (node (node (node (lf 13423018121) (lf 100065759117336) (lf 13423018121) (lf 13423018121)) (lf 7449600047) (lf 129207314768067) (lf 59930565173323)) (node (node (lf 84628054252200188107194376) (lf 116561655005256) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 35737953558553) (lf 51132995624981) (lf 141303419363565)) (node (lf 14966579355) (lf 106115557187765) (lf 51133398278171) (lf 3187075)) (node (lf 127005875298467) (lf 1613893) (lf 141302345490649) (lf 3350935))) (node (node (node (lf 5570207763) (lf 117659019165736) (lf 5570207763) (lf 5570207763)) (lf 132503030849709) (lf 14832738501) (lf 130857655943338)) (node (node (lf 50031738740763) (lf 136353669906516) (lf 50031738740763) (lf 50031738740763)) (lf 136901614297269) (lf 122610110881991) (lf 1007715)) (node (lf 123708011454621) (lf 9298023808193998979228) (lf 53332555817045) (lf 3260685)) (node (lf 828759099802173604) (lf 1026937276696404162) (lf 9445746396616225063072) (lf 3424597))) (node (node (node (lf 99516339626131) (lf 102266795671606) (lf 99516339626131) (lf 99516339626131)) (lf 3691405331) (lf 14966972619) (lf 132507057873069)) (node (node (lf 1286173) (lf 136354475212896) (lf 1286173) (lf 1286173)) (lf 7084382990303170461848) (lf 48934106505241) (lf 1135043460841767092)) (node (lf 29139809902627) (lf 864796144030826654) (lf 121510733455565) (lf 3522841)) (node (lf 129205167038635) (lf 127007486173379) (lf 13134568224772871192612) (lf 3391845))) (node (node (node (lf 118207768879251) (lf 126456320278586) (lf 118207768879251) (lf 118207768879251)) (lf 11437260579666835947558) (lf 132506252353741) (lf 61030076833839)) (node (node (lf 1302559) (lf 1917034) (lf 1302559) (lf 1302559)) (lf 1548349) (lf 123709622509721) (lf 1711436586065559612)) (node (lf 1026919682362613922) (lf 7121298999747529801888) (lf 123710025195735) (lf 3424565)) (node (lf 11611234469) (lf 936859236700815496) (lf 7584145449) (lf 3408249)))) (node (node (node (node (lf 1679517) (lf 116558433779736) (lf 1679517) (lf 1679517)) (lf 16040468655) (lf 5436448837) (lf 109411845445267746617638954)) (node (node (lf 119307817394327) (lf 126457259802696) (lf 119307817394327) (lf 119307817394327)) (lf 35737953542185) (lf 12544200349672429731860) (lf 141303419363505)) (node (lf 8191210140627843104918) (lf 103916399665325) (lf 104576584825608357357961242) (lf 3326211)) (node (lf 1035927981531652258) (lf 46734412161093) (lf 141302345490593) (lf 3547567))) (node (node (node (lf 10403111059) (lf 138549740404776) (lf 10403111059) (lf 10403111059)) (lf 106114751766697) (lf 1695823) (lf 68726792478821)) (node (node (lf 87421711769747) (lf 123159664394326) (lf 87421711769747) (lf 87421711769747)) (lf 101717107875993) (lf 118761685827734) (lf 679987)) (node (lf 1008911880453079196) (lf 35738356211743) (lf 53332555767885) (lf 3211535)) (node (lf 828759099802157192) (lf 56630687899719) (lf 6778806307) (lf 3408215))) (node (node (node (lf 117110136316053) (lf 125356540198966) (lf 117110136316053) (lf 117110136316053)) (lf 33538661834789) (lf 16040845519) (lf 139104127639757)) (node (node (lf 6241624093) (lf 128658162139236) (lf 6241624093) (lf 6241624093)) (lf 1531963) (lf 53332287332377) (lf 17249018041)) (node (lf 55528894308389) (lf 11806208975238779568176) (lf 123709890928845) (lf 3178785)) (node (lf 129205167022243) (lf 1035941177416278210) (lf 131407143297191) (lf 3457387))) (node (node (node (lf 100615985488019) (lf 1523770) (lf 100615985488019) (lf 100615985488019)) (lf 105015642742935) (lf 1080987069898670280) (lf 132507192090799)) (node (node (lf 6375612447) (lf 138555109113976) (lf 6375612447) (lf 6375612447)) (lf 33539064504349) (lf 123709622493385) (lf 141304224522429)) (node (lf 56628540153895) (lf 9445602264933327044768) (lf 123710025162911) (lf 3359031)) (node (lf 12685025453) (lf 1663051) (lf 8121098341) (lf 3506553))))))
set_option maxRecDepth 524288 in
private def p2446676 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x202640487f694cf042c1774a65822e0bba531c48911511cf632a86570045085e39e8028842b085c10a827694c303741344a5f8062297652c82ee8e73006c3e5873894b712242584a598196003a52bc6e50c7a1bd2455c539115516a62d486b494ab1ab421a86b28f4704441bf477192d61efa30ec61d000d1c6e00d871b0ee108363f987a284170834105827694a707741764a518a161b8a527c03d01c6018a526c14f02f1292e00980a8949305441764a478026142c0584a458dce14e437948099016202437a4a43837a05340bc820303ee0bb2520c4f90dc528fe0ef82ec947b0f2c25f4a3b8216038409e4a398262033c08f4a37823600c251ac489115528ce38784790d6519be17a82ed01ca24aa332c6670cc919b633680210cdd1e9e40187a69463064414044f1832e0a221aac119023a13c21a9c35500560d4a517c06909ae12d2516c3dd089e1174357459386a225122b2c6bb12bd158e2b1856500450dce2b88593088612c21b4c37306d20a02515c4c713d928a61a680790505289e43c82fb1119289621a847a94470a54510c253143f0cec13b4a1d8fd61b0250dc24d0496215a474c5b90b7623a239ec8030e7928661c8841a93e71b044f984b08fc7200c3f14a17849a099a50ac80d0df1284e372863f0de5284632283a10de6262424e47b78ff61eda3a9c7fb0ea5283612589d5051a2832507c4ef122d2836406878304f11e163cf87848f3b002c01f879c9417002c1ec8087098527e61d084a29337133c4fc4957933612723dcc7b912ae09a2504c39709391f4e3ea87d2940f1b9431e86f2940b002c068879c94071ba418086f692e71ba44b94a0182a2078a4ffc6f702be204c3be826693fb092c13349fb809209aa4fcc4670b1d1e0e3fd878293ef139402487238e46127a4fac07d057602c24f9c7bf10161faa4f8c481077e0e8425889210939259e4b389e693df1f343fa47bd80d212ca395c0690e561ef425949eb93d609a24f6c481093927ae3e6877293d30b0414249e78902127a3cec41b0a651ca6394879c93cb106c29849e38902150424f89890df127862458714900b01a438cc33b04f11896372863f0de90f9e25a83e7012518764028718883b092c13c44058c4a187420e840492eb01244ba49df85f20d824eec2a3049a0be413347318e62006a3fcc30b05461fe437b49db89022766024849e8e2f0aa436d47158e2e1c524ebc3bf09611fe640687258e4a1fe436d49d586161bda201c04904d11006201840112451eae40187aa86630e4421583b8865f0cc400e832e93a70bdc1c0498b88ee262a4e8c2b9139f06440de432b865a0caa4e6c1950bcd272e34189c9832a178a4e3c2b9050126761ed899c938b10ec01185650ce1270e21b83b4937f0f644df85e109861a0c34089c1810a00c24dfc00d07b226f62f085e70d06066a4ddc9bb113613d444c49bb89f2141445f49b5886e0ee2307c9b50c1e20d4301889c8c1f183c300883893731a0c35949b7914e182447349b591c22284304883c936726c444f8609107526c62f785f1106926be086811906f90c962ae8324935b116422686b293570b3c09c80b09353141c2da49a787a2178249fc683127d26960de821f0bc5268e35a821f0d5526860b4899f830e06ea4cec6810bc1266e4aa87f693331cac3de84b08f831fec3e04967924212c23e6c8150f791d1616289668e431f3401487210e89265e18082e2932b034429947b58f6a202c3e749938d7e12824c8c0d105e919963328022931f243c37b498d8cd21ad24c5c6650d691e663348798921f243c3bb4989921e1eda4c3c345050526160c885e293070f4c2f04981844e00c2393c7b90dee1c9c408497f8f361dd6405877492fb15dc25e47d790161f5a3ccc66b00451d563ea87548eff1dfc40a879892f71c943fc475990061d624bcc11d06ad25de122837e92eb1204250497385f61bda4b8c6c10ee620543f4496f8b021054299496d8fee25ae405880892d3160c261495192a21dfa4b3c2450701257e4af826692cb105c299477d8e521df24b1c2d112c309140de47238e461ed24afc7750e471c8c3fb86da86570cac011495d8e4e1ee24adc26b12b31ee44abc7d50ef5255640587b492a714e437b49518e561fd436d47878e561e1a4a5c3d31295253e1e985e6929b1704360494b89de12fa49bc9370ee92526126830104cd251e1948327004513c627884bc928b117449d494383be18da4a0c18b0bcd24fe3408030927b16ec31f861a927708ac0184939885e14c249bc80b0fed06160c181850e7f1cfc003493585de0474297493381a214ba498c34905dd24be0348278924324843de492d8e461dd413449218e561eca2adc00702c22482192c55b00450c8e1928323004524ae3188637040e10bc0114929844e054a399c01b0e371c6c39947158e2a001a493c4170c692496023804b1247001c490c01b0e2a200c398491f84ee1fd4330c8150efd197e330865f0045247618b82ee9237191448cc30b0de9245e1e984ba922b0f24489c41307291cfe0148719100a1cfa488c73f0051243e392880c921b0e44317490b857e02c2484c07d097d241e0c885e691f30a6436d48ed91d6238c47685eb11f123ae47588dd0be62382475c5ed0bfe23aa482c905120e22a426888ac920f137426588be920b22dc46284c711ad) (q (ReplayFast.packedGroup 6 0x2bc60a181e9039905160a2816495df132c24084b315db27bc36d40938092024a551c2bb15452bae4ae876488070a84201407180e209e2574c39308aa0f72573c5c90e392b962bf857d00612b8e2798916805300a442a45478a8e0c1437b430386062b8632486f4954f0d34564479589f62a7a014c02910822a9c3ca890115c60a7c44a870b11fa2b8430188e695c721043ca890111b62b8447387e50efa204c501854115ad2b86420879515bf1b14480479591b60a9c23287948e5f1cbc39a4add8906127256dc5c70e3905262dc88f081f3052407c4ad992d61e02487c90f14052b56152840295a7243c1344acb891612c21b0c2a106c129fe24084b094c313e448b47ad94c214aa232c54112fe25b450140fb8b22163c07d812908ca1eb2530c1170a6111060c9828085ff093417f8a6086c309341b0438d838218c2014c02910a902e618186f503da0b8205bc42908f500a616f8aa710160c0412680291082233c53f8a03100e1e1c22082e3016a02e405b838d11762b2c420830114fe280c403878705be202c1268441119e0b8c05a80b9016e0e3440687770fca1ea4473438d94fe280c40887d3100e1e7c40687b7119e236c12682df10162b4c241828b051e0a9c14f82a50e86219c480883115aa14741c684c50dc511064208339088222ec56588410672110445d8a7f140620343bb87e50ec51ea636888ba8a3f1344464444194fe280c40887d3100e1e7c40687b7119e236c12682df10162b4c241828b051e0a9c14f82a50e86219c480883115aa147428f80b5017202dc1c684c705fa23221c6c38d0b22163c09484410ebe1ea42e487148f5312742c8858f083e1ea256ac56b159e2a22455c54111552b2e1538aca805300a456a4ad78d8e22ea56ac8bb10821e54565c6c71201025608280fd01291e5645d86070ec71b4447347618a9a1c7c3e4438789d21c5a1a1c761025103e630c81cc805314541268aa706020b7c40588db10821504501880d100e20443db87c10f0e1f4c569828f054e0a7c1528867120222544188acb1192131c2408a2b13ce2aac3a18387009600a417182e102921c743ad80bd0ae603e42c84029898e00a408480fd0b2100a626389e7009628ac1c38aab09020934014821105ca02f43ad87590ea21c743af806f0b7e04a425a838b0b2900a61a187950ec600a4094837295a71504501880d12f61ddc4bf87e512022b4636288e6959f13f454f4aab890e011c24f4aa79556240a30ecaa713b21214243861c959b05440f04acb85a613f4514807d097a0a0c2c08ac9869600c21b0c2f906c12b1e24088c89557210455586c312012b1644a833b10cd2b0e3dc89e69557181c5554ac180fa2afe27d83d3097d2af61ed80309577121c0238722873712141cd849c92ff137436d436180920d844bf8268957307543184ab7890212ca55ac24d05fe2ace0258268956304441be4aaf8d86240a556c67b0bc12aae36588e695530e3c2614aa78a8614fc399415d854e09340ae495b8092256c4ec4aa5890a121c38a4aa380fa02b24ecc4df13b11246248871c9543184444e4a9f80fa12f254ec5c71537123c3e14a9982aa176217ec07d0505057617e815d04cd1cfe248848f016e1cfa54bc6cb12052a5615386da933326643fa4a93952622b4264889a9527131c2678896952311741ee47a18d9a240a1f2c0b91245001e1d280070f490e2e1c58443093e127402383e5083e1e82377c6ef119d1e861d287a10f4e1c542e283c6951f04a43d6c71f0ec11ea609484070f5a1d82223c447078e001c3d44a8d8a7e0e8c24e4a8b891212ca3eac2f90fa92a2646d88c90ada233a543c25304ed2a16228845b07f52a0e19d82fb06bd2a060ef866e94ff236c29cc539119d29f64738a1d8c0e21024f8c2250452054a4f1c1df0e7a18c2479c73d0c5d21e637486e510f1022e08d808a91c323dc31f88e69007200c479863f11c12056015858690171ba443f47ef823602223f6c7ef0fd9200e31e864511bd1fbe3f788bf09b2208a3fdc08305051fce37386e910e11fc60fa86308fdf134427488208fdb235c46284d310591fa618086e90c8a1f9448786f48fcf18bc3e586728f8f053c3e347e582be25223eac24d053e057c13347cb8c5e07ec31b47c783ee05d23e2c4c713c51e5e26489f080371e5c00d40078f2e001a014c7cb00511d8e3e587628e6f1f9439b471f8fca1c7a3d6c7e50f591c763f9871c8ed31fcc3b447518fe61d423a4c7f30e911cbe3f9872e8f23200c3c8476d90061db23a6c8030e991d0e3fd87428f87202c50e473b90161cea3d7c80b0f8d1e2640587888e8320543a0479f902a1f123c6c79f0f191d5e3cf87568ecf1f543e1414b8fce052a360c7f10d811d963f786c08e871fb436047418fd21b02225c7af0895052e3b3814a8e771d940a540298e8600a239bc7410051006e39d801a8e6b1cd400d471f8e6e006a003c71f000d1c7638e800694a30b545284a4785aa291a514c2bb145124f6372893c949b07dc5264a19885628621b0c12705420d8253dc0f30ad229e60108336929b004c05845e987b617a23f5c80b0fd6253253bc133070129d622f84510d6529ce35684530d6929c620a86850c5d29be00983fa94db0a4449747df8fce1f7a404c8090db529ae00980b28eef1fec3bb47db90161f6a534c0e106f5) (ReplayFast.packedGroup 6 0x5232fc65f0c611a6634b8698977b0a142f38bbd0bc530760738bd094cb047453245618452066a2afc55f0ac2008a60dc9030dce233a60cc2d1169d305e22a83930831305620880230aaa030c2974c1381060a22608c16b13e12f460898bd0981f047408a852e981b03241794c0b845604740184103827216d205dc5210a3a040c05d4c098102003a603c1190081301658b81b30029300e16a8a6a9803113405b4bff890213245084bfd80e6003a5fdc11b023a0a0a5fcc1f5048d2fde27c871a97eb062c0dd4bf3810203340204bf189ea12ea5f7c1990bc52fb622d89809677053459d817a97d7080c1764929882e104406480d1004624a40074be98af200c25f3c19502a52f9623c8505169e16b416982d1002a0ff41fd838f13692f8e28283f497c31b2442a4843908a094c4214bdf885a106a5eec4c70ada163a38cc28d0e312f6e2408bd9964e1bca5ebc87502be20ca5eac5330a56039c0694bd3803a15a25e8c03f01a5232e2f785eb114122ae45588ad0a76232a1f6c3ed07e210f25e7cbcb0a6614ac0738bcd886615a25e5c44d085211f25e4c3310a6614ac07384370ad12cbe26f8127165e27625e3c18d0501024602482a101212f160ee866e978703bc19b492f879e12ea107c20f125d2f061f08bbf87f20fec21883b8977b04644a24b8d802606fa5c4c013037927ae11480308e5b151c410426584ca1cb21c5c6bd07151a2e12589ea8d131a24017868a96731ba459c40b98dd202e2204c40917192c1e1268b06926f0ab449b49eb852227aa4edc5bb1711151e15089da888f1ba42a343038dd20c0a1c4c389088d2a763758a9c97531ba45d44bbb8d062df2143c2b9050d03e60f680f8959b0884566471b88aa1c6a259c14f09652c1601f8b0497730fe422783fc976f269c0184b75807e2dd25dac8650d86218a5d9c05500812ec62a0895a975f150451549fd86160a344fe4bad85460c2c2b289d48e4b13743924b4d8dd20c045a64bab80920a441344ba986021bd25d3c1df0c612e960c48280974700240314ba18592140c02f8a6a84f7092c13d4a6d849629b25cfc1bf037a05340bc471b87260f7a119c71b04652e76185824b04d10c3e1878b9b8a961bda1cfc549073e12725ccc04904dd1c8615c8a308aeb1c842ba4b978dd20bec37a4b95882e14aa5c9c2a5163507be0f7835e972303441794b8f81a214c258bc3fb162e0ff25c6c65b075a18bc22e8394971709143564b898c76186a396c6e512d6255435c8541093a2aac025872d0df52e1e0ef8634863f0c7c19080229253189c10289290cdd0c1637986f70c8e0c143984b85802a0fda5c1c22b06b200b43464b81887603cc0114491891e124206ac0e101a92dfe1e984f30bc212ec3418ae496fb063c2f14b7788f21c3c2db4acb879a003a396c1f1073a109430ec01b0fc2193a1c1c24b051a09da092c1250a861642183c16116ed09ae1c18aca812f0124093826b060e025c30e872d00212dee28180aa8ab710ac20c44b383ee0782074c0e906f90e8e18586fa873b0e8c1ce855a889312d422484b296f30ae41a28a3084d7056c127826a921f243c4a44b358d0e2cd25bbcb0b062215925bac11301111a6634c85b2860f0c1c0b0826e96e7160c25e4b7188f20ff25b7c4710d550246093809096db12242b684b296d7170c2e2c5c50e392da62958b6788be18ba5b2c2bb16c701f44c34b6180fa13dc4be4b5f92d61e6a5aec6e90de92d6e37286f688d3095c24387c2888b165422284688fd71b943f54b598a761b9c37b4b57890614ec24f4b5583ba0bd25a9c79b12d62752559c1dd0c6d277e115835686130c24559433b851a0cec4ef4b51873a1c7249bc30b126d276e18580490a82137c134877b0eee2574406849f0d7227521f3c481099a012458d82690ee61dec3e6875507cd1ee602484cd0f72276a4fcc4e313f12d3e38586e2969b2b4c37a4ae18336178a05dc033017527be1888ae08ba71b6c4f784b489431d94360895d0efa12842e9826a9697132c36d4b4990021b6a50ac74314292d1e1498464960f120c583406d80da12ca3c7c66104f50c5638f878f06292d1606785330c5a0bd2583c049160d2d0e3a087f496830c5c1764b3f855224da210c4cb13cd107e20f842113d92cf627d84bc967708e41164b3986022022143c18d06960a1a59bc161060e099a59ac1dd0c6116fe4b585bf0de5173e33d89828b7f25543e185cf093916f62de85bf0e292cce3b28767145d27ae24084cd009227ac3de4b31816602bc086813e965f1ed42c84b2d88b214ca595c99b0fa21f3c3e0896b09621ae43794b298096248e1d1839d12452c9e3a088069243131c24087bd12422762592c64d061a1bea591c65d0cb6008a590c01f003a19c258fc4830a6e276258ec051001d2c6e24084cd00921ee42504b1988f20fea58bc38f07c12c5623c85b6962712243a14b1180d220c2496c4cd13b5083e496878083970bbc0fc82f4828f083c0a381ca961f044409d4b0d8a5e14cc079842d0045156e0ad855a96170c4432686f4961316fc12787c2960f0c0429d895984d2256424f4b058226021a13cc279042609ea581c191058206ea580c01307f12bfe33d85e295fb20345014afb89d61b6a57cc4eb09ae231257bc37113152bd623b85b6926f13940248717126e09a2579c4cb156d))) (q (ReplayFast.packedGroup 6 0x2a9c141446788ce229a6aac57b0a5d354e2a585490e61354603a800e9a9f0c0412682e09a9b30ac6274d4b868e00c26a4c31903f60bb26a3c54111b534ae0648336845b0bd41168d2a8d1f2e1c0ef8153082a18c4114868e9a8b1b4c42a4d4387960e526a0c52f0a56032420680229a7f034449981cb05de14cc2ab8ccb01e610b42b44d3b839634ea69ec915001d344e18c8a491a2534ee58682ee94a732245294ccb8aa2332a5f5cc891a7105d65f581749a7319fc5e24d37882a19f43174af3868e2bca68fc41300612f4e0108bd289cf139c26e8d1e9a6b0bbc179822303c534ce1ca800e87ab080c19b41d38a6603440e981cf001e0f546974d3193aa2252697c031019e14ca696cac70e8134ae06780309a53105c0074d278b4a0df2692cc2b05e105fe4358835113e216c0bf88809a4714940e5855698df16046374d2188be1a32579c23d06f9234e12282b906ed139e44b84e7115922ce11e80308e57219c395883090a3019c579482990a222cc44688d3012220a267ec319039e33f268fc4e11135347624089d699df1eb45b48cee9a3727c40184d198062345e06782f49a2b23d40ca80309a27074c0a948d591aa22d2688c1df05e9343e46d85411165343659a80309a1700c40c988f591ea00c240ac02f102906660cc8280952717c4420497382be243a45fc17f15b225ca44cca93113222fc45448d591f6150446a4d0990161bda683ca0310a9288e405886882ff05fc51148698dee331442289d510d129a66628a691089337603c803081370a0404d828895f3337457c84d91131341601f800e9a072b1443f487d90fa21cc2a0886c958f2b1c45d4d018d0e00c267fc1d100612da620a8b6883a3074467ec235041130b6616815296cf10545b34cfb90aa0a8c44a4cf9882a15e42954cf785c233d608080bc99e7332446288b7099a20b20e6c2e505c608440e64cdf8dd2337a534c30b10d103960728a6893e7094c4f940e981de03a2678c0c7001d33be675803099db0de41be82cf1475058e624816299d718bc112863499d3215440bc2930552205a673c16702a533960968a6a99c703340074c9d806206341408289057e32725f4c57b17d133860988b7699bf0c041724ab9985a18c2253c4a71369286e06180cd00462ae4007405980b2003a421ca1b1085337641084d51039336e0cc828899b300c4220800e91af235c41684df116d33062a789b4944f330437b8a13144d11862bc8460932b26540074cd783ae18d265fc11d197d335664481d70c6218d420a868e99a72e1c0074cd1869200c2667c1df001d33363698c8095ab210442a8ad510612cbe46d88bb10aa22545978830999715540114359805a0d62664c8bb09ca132c4104cc7823204546614cc586020bec4234cc38082003a660c87512e62222358c22b0d610d660178358997f00b408a8a190a6532f61298b4299772e54499800e997310540184cb790be0a744124cb5920232ce4538cb18bf223c2657c4c3097613f45824cad90fe240c42a8ca7175132a665488ba995710ac1c883b49953229c26488c8994f23dc31e88fc994b0be459f4ca3917621fc44a885510622404126893697af2f5c4224ca190ce0a4c42a403b8076003a64fc3d5001d327601f8088917f136c45f4c9b8a623266068800e992f1b246404c9591ce229c401c60111f9034e43f86ed11ed00f601e80d28deb200c37a4c9391ce229c2f788f09923239c4208c8f8be223c20b6c16d0411323625b83dc8c77200c31d88e491eb07640a9463b91ea18ec47d4c8b8dca240a644c22b044618c2643c80b1205321663388ba99072e5c44a40e3823a045429640d381c6034a640c02910fd265e126899698ff21bc240886c98f331e44574c7d91fa239c474c5eb11e1237e47488df0b82237263dc8db1176131c4644baf975e2322372c6e511ed2ebe46d8baf1175147e46d851f120131e62a088d098ef31dc63c881f09a622b263cc4c7099a208a63bc8bf1152137c4104c7592321bcc4418541110d31ce21883b498e3032407782f298df160c0184c6d887618ba479c023082223ca635c6310caa1cf418f8c0c98d3046408982f4844f089c1ab41038e1e040a633c4dd0996236c2bb88c895eb1c3c57a4c6586960dfa631c6cf10a931861d383f708520e5262fc16917e926a623c89a887cb05bc13a40b5816a0f9262ec3d30bc9316e19883f698b3045c17a8a6503f2078a0dac2390369315e1ec800e98ab1394270881c98a70d3c628c3510061313e1a282ee8e43064415c8bbd0e411ac610e86b09817117c6054c4d8d0e1a140184c4b8d661aac100824698931da439a4c47856628c2622c0eb027509260de81bb03fa0922621c5e303322eda620c44f07b930fe42a8c3d8da6239a60ac57b182930ee11d86ae98730b441bc837b047e03b40114c3783220a1261ac4e50e2d148629d8520986714bc29580c90822008a618c2c305820052617cc2f10360a6440b4c2f855a0a7442c4b0f8b6e2c3c2d647d58faa16e44b84a918bc62a442f34c2d83b600c2615c31b0632008a0f7c1f303dd254e33e867f00611fce28a87f312a530a661488e50d86238a614c6cb0d8a23fa5a1c48116862d2a613c2ed05de075c0648022984b1a041e885e48aaf15642ab80229847080c0bc4b5f96be2e5a610c5411425307e1fb83f50a16) (q (ReplayFast.packedGroup 6 0x1f0c3c088d50bde05fa46ac70908f226a42d680a507fa0fec1c78cc0917f16e437488d510d31c2423c85b50b5a03b4665813b005a00ac60286b50d66195c34848378b721ba407285050a1223522eac87f01ca1c2437184f5117e142428280170b161b245f0824d060216a42ea883b1162237441388c3113e0e845c945d591ce2f8426285b9117621a42ea89bb0c1220da2eac0490602093437484810e821ecc403877312ea2ea42ea826c8b5309140de81bf029a308c0bc8381040a16a245fc8bf01c9235656388a7119220c443383bf166522fe38486e30a1213d428286c917c2239c47888bb0dba21a415085ef110121a62f7881c8dbb33142dc824d0dd220c402482691a5a1dca072c0e511e2240c5d288db10fe21a46e882c105aa210c36e4869856e0b2c45f88ba81cb23c448186c901ca236c56487130dc62bac27c84fd11ce2f842fa88d510d12bae07288db0d922baa5d2c2c705a23202564c8f1120603943648c8110fe2bac5d28831117623f44738855009219146ea824d169a2b241488866974b13f44d88dc2959313e425e84bb174a02141e78ac895d721fc40588bb11fa239c46488550c8a16e41268bda9363142c0098bc9179e0ff245fc541112a219c45f884081cb039446d46df8f061c6236ec8bb069722546f6885481cb240c1a586c901ca202c43f88bb112a215412685410a8e20c456784fd10ce340c25e806714190d2e47889030d920394405887f117622544738ac710aa09342a089d50b722c9a072c6dd0d92039414582d1057a0b4c6ec88db06961b7c25e895b960a14ba36fc4f913610d2e6ef89030a82256a072c8db0dba039436f88f081cb1c2c37184f90a5e14ac3f4871b098602145e8801f003a03941a58031082a116422686710d551b7e36f872d9206150445d46df8e161b8c36f88bb12062f84405887f11ce23245638831049a16e4575892c8dbf2f84262850b1176240c405887f11ce2b1c453824d1bc91b7647888db0e5a1c2c64b86c90dba1b7c5f08dc3097a3074216856901e203b443f8029049a29ac45d89031bda225264bc72d0e162f4c29a88bb0dba1b2436f8be1179221fc64b8029049a374c44c8de69ba7004c1fe83f908de1aa41f081bf001a05e264bc903112a20c442a884b849a151a396cde917c21b2442588f10dc614d439684bd00ce21fc01482c1120622544338d0310162832396c8db19020b5463b872c909723c42628be10d9214d464b84af09f213f4473886911b222b44dd884b10460e846e9486990fe22ec481824d101621a440687b71bd637b62a388309bd7220440d804913f1325e2628be10d9214d464b88db0e5b21fc12688bb1bce294447385b91206202c434880d0e86120439688849bcf379c45d4de98d9237a41688dd9005221d42f888329bd337841228c9686c322ec44a8d0310620d8442a4de79206239c56388a7101637962dc83a11bad37865eb8de10ad12f5e21d8bd69bc726cc4734de181e603b41c04bd788661ad24d8c029136221d24adc8431bbe00a463f884517ae256c40c4ddf805221b26eeca4f0151376e45386091081376601488769baf2bac24e4dd58c02229a6e9c049101a1edc251428f851e21fa3f4c52f0a561c6c657428f91ce21044338855051e1fa26e8ca9311cd36ee6dd882e9b9f10ec33949738a6a25cc42a4dcd917623243dc883092e7240c43f88e712e621026e5c24d10a937261d088a68beb17d44534b3384a62cca6e3c14d001d370e6e184bc9b8b13d44be8dc389761c6c60ec52b183a14ca1cec04b07392f6e2a08bda9a67116420d47cb88ba1164699479d9646189c2aa80c30a5900fe01f879d0a6610b42974333882a1f2a0fcc92b03f20cca6e0c10f023202c2636c41118d936fe11f83769b7b10ec2954dbb9172231c49688529b7310b42994d4f8dd2353a6dbc5250395363639e8d369a1f14d4298438d85f61ba44b58789172e0b8431c838c8ddb1bb46c64c21854e1f92443c89d11ba22bc68e88c08c7f321c513887d18f2343c31f8b97110630844434db5826e16ca6d9c2cf06fd2d766628b5c99df105c6774db180ee003a6d7c0fb156d36b60eb8b91124e003a1cec04707390c2635f83089b5713a427288ac9723075c5c84da98236161a6d3c5070592016c09a8a6a9b4b03446b3896f1b470d246a54d439a86003a6d0cb61099623225d2c4bb07962e920dac1870369367e149841c9b3b154423985ac99db0c741a38ced05dd366e540800e9b3322ec59f88309b2f0aa44184d958caa35ca6b7cd6f001d364e128871c932b2e1c4ca4d9183ae0bca558c11d1561303660680c91b1f088c1774d8d849a1d026c5c1cf05d93626615834706f92e9615c8ba50ff6003a6c3c10b006136161a28d839856309a6c0c6f3175221f26bfcb0b0e6135f669b80310cfe2ae26bdc70f0e89212e4398a03109535e61678139070135de20b87ca9aeb332c6194d7388222e1a6b8c0f10045301e69f8c07006135be20b8d3717d634ba6b6c023063e03c413a4d6b819214ca6b4c0c90a5d359e0688d3f12de0bd42c181dd006135965c38a3f03ab1044615416d83aa05b26a1c4171a85358e18f8c2680ab01540074d61864a30ca5cdc3131735357e3878139135135760858d5b81c204ea6acc47909e616b262ac083112f0f2c00744eb98aa207c27588969aaf) (ReplayFast.packedGroup 6 0x24b23b3c8bb0db21d9c5498bdb17ba28043628be311a217bc44d4a01868a0af4141828105a62dd469d82f5039620545004be38db21d9c5498345057a0a0c5ed86c317ba322c3628be1155e239c47085ef114e0b4c4188b750092313c17b87c497bb1b643b38a9317b61b144788dd10d861c2c12282d10f4637845a68c330a5e195c0678beb00612f6e3628c7c96a310542984257893a095c12a8b50978723844814ba591762e9446d493983be24e4635867d0062033c1798d95063d259e63d848112cd24e633f81dd18d519ce3398dcf12712eb611081b695271b2454945f791e223f42fb8840974b15044814b938396078a2a3c90310620c2c2a085470d761bda5c6c28f114d2e0606482f495271b145494b7184961d0a5aec96b07452cee20b8d2e95272a4c63e4b2f97a6373a56aca6503962f0c020439d917631ec46d854111922b0c3db8777175e0e741334a938d862b542b588f11176232446d8ac711ce240c2a08797165e229c0888a9295ab2b543618be10db21d9c5e48b4d11922cec44a4b4d882a35ac6c64b3b92060c2c45d88db11ce23c464588e119261f142378049106217c428588411667004c1fe4b2b991622ec46d8ac71206219c470854115f3092c5ec4ad58d861b643b38af90b0e205453281170236047453d82f5039614c419b801f01de010456a4af98d861b643b38af915d623c401888e7069e34ec64e8a9295f31b643b386c315d62be258acbeb0cae1cf46198a7b18192be63618be10db21d9c45d88c911b600c463d88951206219c2a0830b04960a345618dcd0086324409f828f192504fe09f80eb18192bae01580cf0a5e14cc2168a7b17a615a417980f112ea2b56567841b001a078a567c417199d2b2637489028ecf1d9c4804a6f837e06ec10d819e8e571cac3d949a980a6003a3b3cbe112020b363b382cc92e30b44371476794de23c2166c8f110fe1b0c16645998a0a2c52166c9a9059a240c2bd85790ad61d9c45d870d07ce25c416886e30b32141400b803104720dfc4c081bc92e31ba4180824d04b22b1c4b88ad4877f0efc5d44a2f802a2c5a2d4c2d10b5230623b3c8bb0ece2322427c895080620c23b3c481049a096448186e90eca1d043b38807109e2d740188639114e268c47e864515a1268e38484791345221e11d86ac859b26a451788f10d8621fc46485b904b200a445d856b059a04443628886859b1b1416648879132239463c888706021dc468447a38e160b441228a750b0e04743d142cd91ca31e4166882494df16e45684a258d66289435642d385a6142c5a7492d925a20c23dec8310f7a219a088c50b00262a142c3811b0222291a517caaf10fe22ec4648481106e236a513c23f02e220ca4f0c3b1004526ee283847914dd263623a898c9367012c2a1849e9353020c480430586060c12494c92902f1083e125820e91ab047446a45218906148204bc2a1012d265e2638dae860b1ba418244cf899e2caa2d4c70f0b5125d60688c0692e708e4676487990f2289a494ca4d167523560158c58917f18ac49448778e162f923cec57b0f3921d61a689c690df15746b445218dce1482048c4df012121a629b8bdc90af09345a6471984961c62427c4c91a3921361268cde90971ba44cb483d88f22f8a2adc6d915f1042e22d8c8c81ab042c06a43918722156a41dc207170120de12685410dd22c9c5014833859e2e32413c96b04cb27541328bac900b194469b47e5806607323bec4bd17ee130a36fc4f9097a315425d46dd9bb6239a041c6c301051b0635a8a7308f518266e688548bfb09a4376877281071b1404144cd9176225442a890310fe236c4258830896727ac0de43f1891a2782166ca03131224b2107c0490522083a147c50b1805064e28481928447142416686e283270b54371417f99d612cc31a413b8e1211e409d86e28107020c48140e58e12141437188d510d1020e072828f09ea12f4041870d07ce1b24371828b057a0b4458289730a5d020e43f88e7051e03946e288f1051e03945f883cb079e13d425e806702fe17f456784cd01060214007803119b2064c10e82231ba206f467383f1199616bc6ad852e8bfb23f43228867112a2e5c3648253101a1b7c42a428f91ce21fc14788f087cf1c3428482d30dc50b1e129830105222c6a147c0e507ce1c340bf828f057a1b8c28288ca851f05fc46585b90dd203941f3870d02fe1414371828b058e0b444218ac710aa1b04147877d0fca20f21f3c8e710fe0f9c47845d584a60a5c40243e782fe16e456383e6899b0b046e843e78dd21b245f0824d0e8620345ae83bf8c8a23f215bc3bd08c60fd20bfc0e50e12175414588bb02fe0af45f282c705a20b4c6e28843136621d442f88c1109a209444e806906020f9a0bfc5d501ca1c240bf84f5097a371423c813b91aa16d42d680ed021a04ea0bfc0e50baa05fc16082c3056e21d4419860909990ade2ea817f18620b0c16082b701ca22ec66283bf11ba230c427883b104e09343048b93113e0e5c2828b70877f239c2ea817f056e0b0c45d828b0dba21520bfc0e50baa22ec0bf887518fe215c1df850905aa2354419860910d50efe437887710320efc266c86b0a0a21a21dfc4cd07420efc2fe8a2f10661efc165895512ea21120bfc8f111ce03942ea8837119216e437488bb090222fc16682d51086)))) (q (q (ReplayFast.packedGroup 6 0x2f6c36286c90d8602cc5a68b151aea075c32b8cd7124e2fac19883e1107a3034676c6dd19cf1c240c94c0d969a00c43b38bc78672336258ac0b3162a06740184a4d85822f1a43ec8bf18051a3e5178d3b1a7e0324613887d17c60f54347800e945f00842a88c32845b08b417682f503fe34aa2cec70d0a0a25c41f38a2e846b11cc2ce8c2b046a30340114461949a008c6898cfd001e11840184cdf836600c435986b5044a2f965908be49677277c59d835699a706cc018867f0d652e3e5c78cef19a533664818c799176232444a886710aa20c4185820e88c311b41e48d1f08c131d62bd876698d31f1c5c0cb8107a916a638485a90326005a521ca430a1216b262ac24703ea07fc1764bc5840a05e25d6cccb1a812eae5f18d8a969f00ac017822513d60bd417681b901920f5259dc21d0d651a2e45d88c910ce21543458830961b19445f54a438b6635742974a3d926607640e78d41001d08d611a8d889273075c59186349197092c5d5487d882e2e54665883b19ad219647888cb11cd1fa6125828d11351d9e23380cf1a7e34440074467805600b459d419d819e0d440e58ccb1aa902ce3b380b3033a1b2423384f917b6306464045eb8bd6239a259c8331061119e3648767033a020c2c185810166119c640870b05a2306412284fd144a005c25944678d8a2f84361819d010615ac45d88db08ce136c4508dd51139119e46d88bb120615042338a0310fd119e40887d30b1e119c47e4441809209b21efc2290c6d067605987670882290c56984f9033a16042c186c90d8a31f438582d3002a0f7c51e803103b20d1c11e82ed18560c6449c8a5487bf160c2c0800b01a200c45df8c03097221920cec76715a613e40ce844101662f7c1698bda833b1b0c22080b30ece067427c83df05a61fa425e892f18f22c1443e8d3b00120d2404343df8ece06743618a4301662c342c0858307be1b243628031068e07745e28d8313d60084208817b0c6a23d421c8d42961b13e425d84bd079e0f2c43e81df18d21b243628031068e31545e28d49127305ec4f8487d801e00ec6b3834712e906763618a43088202cc3b386c5156606743f4c5810b0600c41a38d3887bf160c2c08d4b1acd06763b387e917a6369443e800d03be24e45a6817b07be054c657819d161a300a43ec87d0caa35ba559c6c5192921f63b3887d0fd1290e364876701660b4422086c518ea16042c18ab319b213e45a7868900620d1c11c8a43175a07640c3822c975b28f406881cb05ea05e45d64a438026290c4194cd985a2325460c824509fa005c0de81bf130200c4110818718460bb2559c7670d8a02cc1688ab309f22d3c63e4ab38ece31d42c185810d8a02cc36182d1192a30641228ab309fa005c0de81bf1302359c6e34c758d8a1d9c05986c305a2110466c8c750fd13366362876701661b0c168844109f224bc5a784bd13622c146d18d3a90cb010418d806490a7214c432824b10a62194417829113f533166ea88e698eb325438582451bc1288e016802b019e34bc0f1842d1a4921f62b484df819234a4299444181660d143b382bd130e02143fd828105fa1b142208581097200c466c821b04420bb417a8c2b0a5228ec1ca837f074e1c2c64a444181660d1436282bd0ece261c0428c9309f21b7c4978441006102ce05986c919021d9c05980830d921b0c66284cd0d8a2f842c1858109be0b5443e8a230c7e240a511c80d0f06288a43ec903099a21f43c08a238062340c44a8867192608ec1c1817d171121f6405896b0f1231d4511863910fa2b146a781c112a618c2662c6c30d921d9c05980830b06160426688d180fa0b0c46882fc998308ec64ec18d037902ce36280b31921300e6c782f29567105c637867f15652c561a78d38827f1ad4355821f048d02ce26f876715a61b2445d88db027e1b0c3be890310ce300c1a585810b0602ca09fc8db11761d9c26f8ad30d921b0c3be8b15198a240a059c4f90d920b540098031047604fc5c48a470166088403b8c7100c5300e36184f90d92300c49784bb097a0b5457583cb00ee00c4007823b030e2e2258ac6c309f21b2416a8c9d162a24bc6604c9d8b02160c0188d39047626045c4477d89f20b0464e877d178e333e49789c0947b003c0438a3c998b0d2c4334c9f995e14ca3becc9d058227a4261877d0506062429983511302034464f4cc195d600c264ec2c1178e31ba1a5c34b10a9128e24284a300361e941d24bdf897612f463c83cf17bd316625d84bd0e36316223ec3fb07f210c423e45f591e217d447e436191b60d8443f4c978d8a3742646c6c50db9137e26f85f697bf2c14528c53317be14ba26fc6c30d8a325445d88db09be1c4c52886c917c2240c433834b84960d2a601c4bd125e00fc60144df8d861c4c3b386c5192a137c520c8e7191a23f226fc2c11481025e26f8096978f0d3c5e34c8d8c06210220ec28d083931fe0b885d898f312ec25e839318b32c142994c558d1e294c603c20302f5301625d871b0a55300e25e892f15d6021a5fbc21f03792f961768be3840e0cda5eec2070ce52b4e3628c92952710e41dd4a018406294a37fc6ff064610445c748d193020a123b3c7671191226e56986f68ecf1b244788bdd15262f6c36186c50ece22ec46d84811916237c481854111ce2154433824b0bde1d0445387b305a6) (q (ReplayFast.packedGroup 6 0x15446658d2f005617bc1b586c50cda0db43868cfd185630e40bb436d845a1b0c66581cf0aaa0bb404185e30d920f54307821f169e06dc16a801686d7063c362860e86630dac0ef822d0d86020c6ba86c5066217bc06782f30406054c0c58a4086631d9c19882051a290dae11686c3010628bc6ba86c9003a0db4015846718ea003c4ba8119069201941b584fd12f90db62f78d3f0662003c32e841700621a1c3f3436b810608b43618a2f0d9235d400e836b0056119c63a800f181e25d419c8119021e2e4429a804300ca0bdc362836d0bce0f745238a4086db1b145f086d902fa066c523836d11fa225443388e70c8a0e0c56c83a286db231c45c8bb511262294125828d09922b0a1b5c36b0bde0cc45f18c2686d70d4463a436781a21df4499422d81061c6c1168689001200344e585f7005a1a044ce80b3176e17840c5819702a2310400c8357011a1b2438586b306da0dac1b386e305e6377428648538bbe1aba410c01f14f11f7642a88f711ce16ec595471b8d861a242fb86c517922f3c04180b303161c6a344c5f7010603942fb80830d8614ac2998bd301920344011800f0d120eb41eb83948f9729c420a8b2f0a551df66dc8a048bef08b436180830bde0d243648aea8bdf074c4c089450bc5137e0788c0312e91186115868c845b020c11684df133a118226fc22d0d8634fc04184df005a00bc34080b301ca2edc2f083d7089e003c0c5815114920bd406485ef0e1630ac6de86aa8bdf315451686650db9137e041846188c217bc38586c31a7e020c26f800f02762f4c51181d300620f3411e86831449118604184610bdf272c01880cf1a7511863618d3f0106137c007813b08c20e4c69785330d0603242f18569043610ec21986ae827714ac29780cf0276074a26fcd3f0662137c39e44618d862f4c04185e70bc21a0c4f581e3019e1b2453d82f0845b020c11686c31a7e11842f7802d07b612ec26184fd010e0af414086c5032e2f243e585e08bdf020c23086c50bde34ec0678031032a253c64a45ef81061b0c2308d3f0d8a17dc69f808306622cbc2958b950c4e366a230c083045a1b0c69f85ef08c21b1434480b3001a26d4524818b185610cc38dcc950deb0f4460f46898106003c5e483d7122511862f7822d0d121bd400680830d862f4c362863b191614d416b822707ba177c346821f13e208940aa82ed05ee0c5c0bd8be11176118463b89030de620343db87770e36127c02488308e371afc240844110411bd634480830d8634fc362800f05ae1b7e1e68c948d1f0b440c78239036d1a262f78083045a1b0c3448b2f06611a2636183310cb6360a2f7c0830bde08b43618933010614ac29783ff019e1a246458031147a1a3c007841b0d920bb468a819500421b1417b815502f624a445d89c7033a19d44d888fd0dbe23dc4ed88e68dbf1f743ef8777101e1bd4429468f947a350418c82ec8d1308b44998b9518660c6451f800e8bef315c16b45f587aa3452116c22d005e00b4362808315660f445db84530bea1b0c69f85f7001a25044da8c1e8bef2f2469e45f5845a020c2f7c0e50a551676017802d1a3e14aa116c6c501061b0c3648d3f15d62acc1168b2f14f60cc4176803105ae0764565422d81062acc69d80c90d861b245758d3f045a00c416b8a3d079a003c17683d517cd0cc63b38d0c85af179c2f082290d190b360c785e6845b34fc0418767172a003c6808a80844f178c0ca81511a31074e2f389eb0bc106761ee8941001d04ee1c9800e81cb116422a85e08167178c22e85e6810702cc36c8be101ca0b342bb808281cb1b1436486c3016603942bb84f517e212f411a813b0e1a067449788771b3a00c41a382d6833b15dc25e8235180a1c6c2a88ccb1856074c1768345068e31640188139089e16d209dc0b301ca15dc27a84bd0d8a2b4c09d80e5016613d42bb8ad3125e12f411a8031033a2fc41e586c50d921b0c116822713be08741988bdf0bee118616a8b88866328bc6ba8cd50fce00745f1887c845b15dc25e8235006234fc347800f0d12076411681870bed08d606781191a75067636486c30dbe1df40428c531a161f1c63482ec81cb02cc072870d033a15e42bd8331006208d42ce43318d8a1b242fa85a91bc5067607280b30d8a067443b8c7c85af30ac69d8d3f05ae0bb406780c90d1219b4230419d8d8a06746f142d7945e360a0cec0b301ca1b1436485a910c9039636286c90d8602cc5ed870901ca15e42bd819d0662141423c86e3162e2cec2f782d7014a16646db8cca8bdf2cec6698cde86631b14648819d016603942bd857917b61c2436286c90d86339c00b803104760cc42f78b3b044e277c23b81b9110e081433845ef84761b1436486c3169e23bc590888686632f1c69c419d816603942bc8bdb0e12067428284790dc630c458b419d816603942bc857b033a1b146f1419d949a00c2072c6c51922067405986c517b6039436183310d921b6467380170bde249c19c8c78924f339c38486c50d921b0c69d80cf01923574477803108e2290c2da8ccb0dc209040df820514e523be11d8b4f0d5a29545d586708bdf30a445285ef11dd067605986c517b603946f180b3033a2f6c38486c5149a339c072803108e2249c0688d5d16ea16cc4f48551199606241dd82410f961aca493c52f0a66332c12089ac8663) (ReplayFast.packedGroup 6 0x27a645d8dc911cd0a5e14b882c8fe3195c3f886ac93cf1fdc5a549e58c82190c39a49df85f620224edc4c512f9272e0968db2936b293c05649b184a616ec5ec499b87260f724c8c6670d5d208e6d5881f09ba208a4b3c07b16790c1656685e286070c0c6a98304929b20cc0a6819e925b0c4437d49298e6a171c57349278526249a477c7350e621c74477806b04f1209e2a088268a7f14fc39848dd83ee078a1e2c3c511b9249e1258b4291df085c38a806b089123762b88a7e91ab062c05945738dd2094c2df406d8ae601b2463cbcb18b5227e5cb886c866b0de41bf8c2b128e081c07583348deb1bd444f860511b922760398bb291331a9410c8630910f004c5bd47e78fce14ca43ec18f10ef004c0dc4865857e004c66048358542215a40ac013162d0b6e16d81b68fdf05c40db47e788aa0e4c5284621859e253230fc61f0c411f2e1e683948f6b2e54295852f0822030c39e8a1a8efb33d41724771848205bc0df46f58bda17e444e46b7848206fc10286ae8d170334528461f8d6e187a341cc2f0db5082611f8377034a0822336c6050c0e20d22fbc3cd07e914a660e841b14a2007c5e84525831e1792267c3930bc112c618587e888ff00c44f58bf6887b020c10087ca87db0804072853287771a1c5be43b787ba074a198c1910582089e5de8a3083b303941c981d283371a1c31b413b9322003a088c13b044e15ec041811103b2160c3d1811d019e00ac1f6819b0cf63444570419b810607640888227005604ec2bd8583019e04743d183ed03361b24100856b045a299417a82f702a2179c1ee82d30d1508b6015871a833700340cd85e30cf61c6a113c08302760444100822d032b272c01841118d8a04ec0ca85830d8615ec016856b0222089c1de83dd07261eb429a83ba844f04ec0ca857b0b06044444c811d019e089c6888083023615ac2f088bb0662003c4c880410c5a010c3d685351192236c47e88a713ce1ed44cd4331882e0e541db87ac822304ec0ca858303b2047406782271a2224742bd811b0ad60cc4007804114ca360c02180ef082201943d681110a6a26d42198c1f077a22ec4b388c887db0af45fd43bb9192236c47e8903114e239c32284ce876f10dc1dd4331844e105c09d81950106076408e87ad079a0e5421b8d82844f04ec0ca811d019e00ac041871b005600b41134195832a1b0c09d808304021b1440a8030832b1b0c041813b040217bc0188333132211b40e981d90d9208b40068d15032a0bd417686c50a4a14a4615866d180e0b440de83ed033a0edc2bb847f087908b6041813b040217bc01883331322074c3be8c5705da020c1998991027607641f387ef0d9215ac17b8cdb0d15076609d808303b21b0c100822d001a272c018857b019e04745328d110d9229ec41089e4845b020c09d81d904021b0c2b586c9045a19ec556836d077a23cc06483310af6160c3f3800f082e0f343d6862f113214d431c88c9158e225442a890309621dc41d143318bde1bd4018422d810604ec0ec822d0056033c08e871a845b1b2410086c30bde08b4007803106662642116c2010bde002c018877d0d060ccc23687090d8a2f9435641d98d8608b409d80830d9217dc36281d90056033c08e8d11044f1a3411341d98bde00c468a81d9102a2e041984815966a1a1c0ee86370a522f74601477d8b0e315c0e945f78bee08b409d80830efa20542c381d30bde359c62b48158efa17dc364813b019e04743f3800f082e1eb453d82ee8fcf046c08e8ad48efb17dc116813b01060b5c3be802b102a0ccc2f7899118ad1df6116813b11aa00c238dcb9305e917de36285f68deb1a1c0ee8637132234a22fbc083045a04ec2bd85ef03a600c419989910dbe003a236c21f0436178a199c221044a178a116c0830276080622f845b0bc104ee116808302760ccc384868108e2039435986ab040205da233c8c910aa219c53688308667020c116813b0d12119c362800d06661b0c05980e5031614ac29a84a708da17da344c3db17e117de64585f688db11b437a4467845a04ec233808301ca14ac299855101a2003c1eb83950bc2114c30786c50775183e1f3870d0a0a0fec4b880148bef22ec47388c911fa240c5ff88a688cf08b4361808302760ccc072852b0a661544068800f06d60f5c1ca85e108a6119c2fac6c51481119e29a8be10d8a0eec28283fb08ce240c264c30b1129119e645801312061bdc40687b707e722ec49688c886671054342833302ef332c295413b845a020c0bb83f3027600344e5803106cf033c528413b810608b40bb83f30e120d9c007813b175a15442338c2b048617d40188349135e28e2233c22d010605dc1f98367001e2eb426485f51a5e0e4c23345f58056073c2f782ec88cf13240418177045a0fcc1b3836b0d861b242f081d30bce1a0c067846705dd13260418177045a0fcc1b3813b001e2eb41b586c30d921c240ff883b0d5a1a0c0188d2f019e0e4c69d85e708cf0ce41a8819b19ce33621f9c67b1aea0db60eb86570c610cc60a6814f0bc61184176417782ee08b41988083001a29440678031032a076468a86c50d921b0c16b85ef044e087c176836d04061c341f3817b05a206f437183f3002d0db60068821083614ac2998555019e17d21b5cc5717e105de198822d0d86020c16b86c906ce003c09d8393079a))) (q (ReplayFast.packedGroup 6 0x2aba1f2c49d0a822aba1efc3e507c609641ef88950b521b721f2c3e319290f861f18c951176138c41884db11b60f7c1f3889487bf0f7c1858aae87bf0f8c4f488bb06b633b43bb87b71062213c02484e313250f260c8894e84df1ddc3db82a1011e22ec46584030092219c126826f10fe04444678b1f11b60f24420815f15a10f262828111119e22ec52686c3120614ec1f98ae5199e12f21d3c8ab119a236429b88b886c32a7c14282830afe15f44c042098b7a171c32742039612093c32781f78b921f0a0dac0e50835035656683de813b289c4f04099930a241c1a6894480e71fdc4808ca10db5017e1e683ab07ed014600982cf1236014c122896113a220cc018812d00a208140fb820302e208241c08dc10e0a1c3c28184fb00be177c1f786b680bf2ab43ee40518026014c12282cf12c220cc0c5805f025a008c0bc80511b8e0f341d583f700e6272c1c0811901de02a2039c69d0bc10146167805106c1017e00f802108ea05e41d8866510a60fda029c2cf002601cc06a83a71236317c0da802300be09144b08833013200c409680a900a602741e68dc6813311d43f4868108721aba02fc3a700be014c21e405f81aa06d401183a7059e004c62f809915960e9c167801318be003c02f8013074e140c28386d3118e1f2a1d3c05f0a161b4c13942eb918617b4460427384422402138c8af0bda22c2110c8e7033f17b447840d580e60b3c02d81331495027e1678013129a06f204ec2cf00261dc4011801308ea0fdc04cc3a7001d017e03982cf002602bc4d580990c42014c096809d033e027c139805f01aa067c0398621025a004c167891b0061035658b83f908fa10c43b8802280bf01cc3108013059e02bc02989ab0132017c367809d033e04b404f8273001e0f341c983c901aa00c41438239077a2c5c53781bd0da605bc138898113d6088401182eb086a18cc46f8c871512232446d88671176120426389f310fd0f262958bcd162d09ce44b84c0833f067c04c801307a20fec2358023036b05bc11f8832833f09645f0807300260b3c05780530f8a0b3c009824508de06f441983fb029a0f24007409d80262a140398621025a004c16780af00a626ac2c3809f112e004c0398621025a26ac04e409f82d206d4018409d897e161a04cc2cf00b602360998a6a80eb120c24088bc80e701cc04e801300ea00b403d812d0da62e84046800d1781023604e82cf00ea04b4535807300f2004c1398a6e80eb01cc04e82cf002602341f286d30d92026401883cf07921dec0048075033e06f412288ec813302741f28073059e004c11c8833037a05a40c683e100ee225a046c073013a0b3c009805f00a6016c04c827f0076027c1fc83c9079600c40468239193909fe00681690da6267c018877b079e2efa04fc03b074e251c011823f04fd01ce04e82cf0026246c039803107a20f941fd805308a626144c1808c80e70b3c0098c5f013a01cc08c812d001e29ac1e6805b07f60fe421889471b7e008a04ec09d087a027a48dc18f047206f23f4c3d108d60fda04fc6d30a1623b404f82cf002609145c48833029a09fc4a3816902e6142c48d800f074e23b400984750fd20fda48dc1730a160b3c009807511da11d43f4816902e60fdc21c88ed048a1abc0de8229033d09fe48d81bd06ee09fc0cf491b805e00ac11c81bd13020dda1f2c2cf002629ac1fd83f9026610c44a383e500451fa616780130fd201dc1e783cb00f6003c48bc9a100611fa616780130fd206f4419814d07c228a403a818d00620f243bd43e1833e00bc01583e08fd31b2412287c58da623b23bdc00f011a1c4e0b4818903750f861f0800b011910f6167801318be1c4c1e883cd001e0d8421e80308e271b4c473825917c22404167801318be179c2f081910e26003c1b081d30d021c662ff88fc8e270b3c009800b18c2251c13a816f0346008c09980a914d60ddc27d8119011910f60c789a4873b00c43408bb686c301cc0968a4a8697114c22f85b48677120c46742cb859612f2146c20f0dc622ec04181110d8a21fc3618be111ce0cc44818ac910ce0d2c3868709112a23f4146891b0c8a215c409804300921ca4418833b024218045c6434b841e020c5f0811110fe1b0c48183010662219c56486c511ce1b2437188bb11b61504501880d0f6e1ddc46588310696306447e864506c223243ee8baf0f8a0eec21e89e9008633940184361841e1b8c041811110fe1b0c5f086c511ce0cc4433834b183223f448183011176236c2a08a03101a1ddc465883106c20e7403d81d307a632521cecabf1ba90d860418581122e32521a5c903060222ec46d8541140620343bb88cb1062204c3948ac9049a2254389828d0fd20cec5dd839d008604844ce80ad059701ec018420f85820b441a581111a062254165885510ce22ec16a883110fe0be4107836111910d2e165885511760b04433824b05aa20c416888950516233c24186c31206306c185853b080618243b9834b0e810d8642a88670496225441888bb022221fc17c84030ee6198438c806712fa0d821a5c6c910aa0b04433824b11760b54418804905a2225436288e70d8616e42dd890311e223dc1a5830b0a760eec46d840315ca1dec571895d13f2229a118c30b04622d4c1af44b78b0212dc16b406d958e01b44644a1b94ca00c2502c5ff11cd) (q (ReplayFast.packedGroup 6 0x94c541838d0f35032e33d80b70d5a090401180bf1206214c43389011716225414c823b045e1aac03088db0d2618c4317844d180200c44c180c10a3e23e43fb88010eea1ca402d82ef05ee0c8407780f306ca21541f28127104e20c445d8503113a12b4567839080b70ce408c810f06be0d8c185812710aa20c4164805b149502fe33d80b70d5a08ec12086ab0c6218bc214844d004600c457f85e1159a305c1918a6510dd02de03088db10a6219c33d890102561c1432988950c6218bc5dd8aff0bc203940be818b0726003c01880b700422b3406586fd0d9e215412582990d9a22ec177897f0672247a05bc12b0ca619ec318862f15fe17840c58bbb01ca00c405f817d10a6219c4808705112a0a6403080230482161c357887f016e094c50f89830f0a147c5a440bf8726003c00f801d017e305c566855d0dfe24d20d4c29d1942014c418412b80c21c44095865111ce24040d488a8835727a45d741a98cf617841de8aff02fa018442988671202269c0d4412b848a04ac030885310ce19ec48086af15fe05f42f083bd089e11ec0d4c051130620c43f688c9053a01a436e85d30fea1afc3c7412b8cf619543578081885218ba030c67b120206a404080610caa11dc3574061920206a4381808110a6219c38788950532240c33d8bbb035618e4328865711ce01842af88c1117620344bd8b4b0c0a2324075c983114d018642988670e1e2254381890305322bfc0be80811776062c0d5863903c221fc32b873d0d4619ec2f0812b00622edc1ab8abd19f20f5c45388c9001e135406280eb00c104ae435812a83c3100c56c8b968257030c095802d031618dc0f080c100c213142d78ae50236232426a84cb09b2229c50d88bb106203bc44340c3818614c20d5c67b0d5e168c2cd847100621ed429b40618db61fdc4b58903119e306c40489190de60bdc42a853b01ea018445d40eb9206169c09a80eb01c233e441882ef183613644ef887e8103214c433870f112a0a6438186a90d4a090411d80810b3e16ac0d58023025604d40188831133a29c446488cf0912136403485d3077a2ab20d5c23b0cf62bfc2f081ab0c5e10ac20780e507fa00c41ee810d0979020611d82410cf60e6401180810062102c31740818cf6178c01682410cf60e6447988cf004608ec117885310ce225414c890302fa062c0d5877f0c5e21fc216842b081e003c06585e1010213142d783fd15ca0f72040c00f005a1b6c3fb8955117a2b9404084bd008213b402188b0917b0ef446483dd09120ff42838b110ba522c65ab88ba8733090433d801f073222c431748af8a7622ea1ccc23b006229c400f85368353214c433867b120222bc1178245048208ec44a82990ac6008c0d4803106ae267423888c90d5618e43298903073221fc45e88c3040216ca461c135188a357417748bd920603b4460896d117906a633d81a90bc5230629a8ccb18361bca45ec6db1696131445d855f0b6d158e32a84770d5506a642988af048a08ec120867b0352068c0d588bd0ca6158c318862f0d561c045668429064522f6480822f10ce225414c817d117a240c3bf887f11f21fdc3fa896b0eea198446086390caa1cf4353812b118e215446183a3119214d457285b2918f04ac1908d6d14ca16ca461c86710aa0f9413d804300ce01a40548830918319ec46048bd8cf622f4460c62f0d5610a445848bd898a1cf4353812b0b6a16dc572811b0abe03c40548cc88eff2a0c3bf8402915f22bc48048b190d62ab2457c67b0d5a1acc23c86511157239c454c605114d225e615834906f921ae60a8c1690a7064457f484989261bc446d872d175e1edc57e48478c720b4c36288e10cf62ab431786ab07263102395cac711921cac1f947e1917614ec46745b18b6616c423c851085b721dc16d47d589062f6203bc3cb00ed1f2e40d86d30552211a3e2c11d12cd1e964c2804d0322241c4a2811905091dee16789768dcf13442c846dd89b21b6a35bc64514891a761228a328cbf09343ea464f8a0a2c62319c05d026a02aa2c3c01d03ae197a245c48b0b8e1f0a2b0cc030061130627983d3098109fe079856680ef13ec00982c900f601dc13f800e8a870a644bf453f80f601dc0ca800e8a4312e408d81d2874313e41e984bb0402074c08d84be87332d7c541427d8ac2179a104cabf130601ec49f420384fa1e243ba833913ba0be4126815505c209a40e080db8086054c663404d920e0f640c880b3130a304c00784f11822270201ac70d0a0a25c2001c96b12aa1b9c2418b590de612740f980db084a1cc438f801b0e961e943f0839900060134130820304121f0a001c003006a16fc1d2439992aa120c24e84250dce1ebc1d083990c9e080c026803500661f0c30b85208407255424e84251556080c38a4537955a19ec60b862e88eb0f5c2f04453871e26f221ec8bb0a6e233a21ac33905da340a03ac43500ea22a221ac075146910c6449853b1105100e5628a8687f311b44dc43ef9092215c43543e5912a21544338b9d12050f864678c1b16250586473816107bf1814480416187c627a445d88e70f6e0f841ef88db07de057c0ad816110820f9445d8ac709062a94467828d09fa20c402489f90a8614fa1f7c7b711760f8c4f483e107be236c3bb89b710820f9435f8ac70906233c088828d10fe13f441884410602) (ReplayFast.packedGroup 6 0x24364808302220b4406680eb03b2067409e81bf0d1e005c018858314c104f616880090d92020c6118179003a01945f985ef027a0dda075c2d10e1a00d400b833101d606fa0ecc6c901061b0c19887dc833b020c2c08a611929033611c80cd0e1a022436480830d860cc43ee817782ee00c455e8201033905de2c18176819b08e4168808901060444361847b0dc60cc4066848f096e05dc0188abd033b039464f4177801600b434540cd85a21b8c005803509ea0334100810b05ad033611f8ccb006a002c0bb852f01ca03341db40eb984603aa044c0830112067436f85e082ef08fc0bb419d81060224201819d03b21b7c16641d9810607640888be90d1a00b45ea4403801a315c23f82cd0bce0644201419d8d86022404186c90dbe179c0c887dc8113020c361811108f6003c46a818b1282178c346821f08c200ac0ce8c9507a60224278848e833b020c007818b033a13d44a7897d002e021c16081bc833b020c00788d5033a12b6282828c83b310340ec448f8c7623dc46d887f11ce2b1c43389030e5a26c20ecc1d9099e06d223fc3d90bc1076622c868d1a6600ac0ec447b8d86322a225c8fd1206229c47384db1421103e41888950a8e26244ec440b8316253a201cd210d1a00b450543eb90e221b440c8b1f10890f7e126876487232154473887f112a210447886ef0cbd0e06016802b0d210dd607382ee86ab372c43f407f80fe003a19dc33b1175086e114821b0d590d4e27c83d314c2117c129432f82721c3c1c043298d5e0dd435542f9887620ec1c8427d847a3192101c27d0bc1015e02b800e83930fac63941c788b628da06dc8530322089c14582c1057e20c406d828900ce24042f385e3077a24fc04281130236232426c85d309120d520e1c901065e240a06dc3290566089c15c88950582240415f828b11ce215442988f70b76064419c85e70bc602cc2f786750b26302c08a887f01a6093417c820301b6070c4ee8269109e055402188bb198e054c0e082e10f1a204c31287a083870ef447b85bb0ef21dcc3ef878705c60b840e481c3038e0d4c1aac7e7119d0d4e39f848f0a32146c22580b50846186a06dc2f9049a0ce43a187410f161dcc17089dd04d207040aa80da84070a2c10142278322089a159c19105650cbe5e1880885670acc5de8c46865306442f383cd114e239c19883de85f700345484273982a1eb2086c10f021a0a22071c67b0ca61cf432886270cfe19f401880e305f6043c08a869b0d2e18a4194832f06a623c447385f110820b44139432f8ca6194433f86290cf619f401881150e7a189c07182f286530e04179835285f70ca447882fb11cd0ca61a8887e85f70d4431c8115023a0d34481880b05f61b2419742fb912a0bec2dc8855049a0ca4197c5ed12010ca636385331176233c241853b1429038e087811d0c7220ec071869906520d341a8832f0d9209ca194c2f704e6240c194835487c320343c1846686ab306c1aa83a707c10ca6190832906a50f86473885511e2219c46788bb0b72092c3ea435586aa236c48185390df62324473885511e2219c40685b904960f821eec6850bd10e8e1858b9887330d3c5aa439385e60bb408a835687230bbc6a480e700450e360ef82f286f720143288b0d06da18bc31888f3159e24cc6b080f112e90d963878db486b3170c54d4249849200ac23f4323879a0ea41fa430787b20bc625d857d04a712fc29084ba8467156c462882d09ae228a117c9011062139445d41e19046235a0d4c20103a504ee275882d116e138c451412786920bb2075c0eb024e0de411c81a30257178c059868c824f043c1ac85ee81d70e041bd81a31706178a065c831053a219a05fc4c3097a0f4c28940b79062219c46488bb053a01a45774081848a06da030c6f31205016e480867b10a6018446d80b7010218e432886530caa1cf4473890300b621fc40580bf01961fdc4b58ba90de6215436a872c817f219c14e8ca1053220c444a8133128e1d1202dc0810ca2239c05b806110a6219c33d890100b602fc30280cb0352229a05fc67b048a1acc23186551856194c48186570e7a18e446d88530fee1fd43ff896b0cc21f4c52288cf019202fc4d6862b1802014463582f113060ce423340bf920629144678d0f1206291446785310a66155c2b58c850b1d016e040865312061944473873d0caa18e405b806111b6214c433867b1202068444a829901961fdc4b58a45119e032402d822f0d6602fc31b81dd01d60c2c42a8d63024e0d5a05fc653120618e446d86510cf6239c480829901961fdc4b58a45119e1fd4330873d01ae1a4c3158c0118d6260c42a851f04960e8c183820b0a8a08ca02dc0810e7a194c31c80610ca219ec473885310ce240444a829901961fdc4b588010e52195405b812b017e240c46d8a45119e032444a863703ba03ac18588551ac60d5c02d802d144904ae040873d0ca6240c31c806111b6194433d88e710a6219c48088950532032c3fb896b148a233c0648655016e1a9c05f80eb061621546b18b3b024f047429940eb9a1e1bea05fc67b0ca2239c32980cb10021ca448186550c5602fc20b8c6b10aa0c2c1af8339150204ea065c9010db61814075851e817f305c5564081816e214c433867b12022e2c35586ad112a08bc14c80bf1206049c04080ca824f2254433887f1a06))))) (q (q (q (ReplayFast.packedGroup 6 0x115c01841a9819e24d20c3c02f030e23d208ac04f00021f92039c33317f21aba004c3d30bce080c0a8845300e62b8c2618b050012046401482f510fd01ce22985e7040605444e6898306a608040d48c6f022a094c2bf8117098a13bc014807312aa0bd41f5887288a72afc27d8452816314f439a40038a76000a03bc3cb079e004c2628077015e02c44d4812f122d133e009871308f2141c4dd83fd071e26a46a880ae803f007c23b8437161d133602a80ae899313ec009886513ea04b454f8a85006112e63878245096f11e435a44ad82621c3c3508477112d123e237803088ab116c22a852a88fb1ab4539869084ab1c3c49f8b6f127e00c411e86ac83ef09540fb446182d20202229c4bb00f606a21edc3d907b614fa221c93f0d5d108612286ae8807090c01143ff899623e21f7c4ed07b612ea1f6cbbd05010f9e33d8aff0fe22b321e2c24517161abc3878c00876f04e4387877a87470c2c5ac42d587a60b521cec421093a2aac594438d89b220221bcc4790e1e0fe41ce436b87a615dc25d436182720aec1bf430585720de217ec24508f21a7435a86530cc619ac3cc89c506ca04dc22f8ab112760df217dc6c7058604f427e807d05fa020c25f8a9f08b604742c2400392aa000c5ab42d780ce2db216ac4f305e10b3627b8a9e85431bc431f4231853e08c211ac00d08a508b615083a2843f131c1e240c5843e2262043ca590459018e08d8234801f0314007400b8016018a004c009010d0a5641f8611114909ce009890a8183030468842678da61b44063419b8a822762063cadf10aa1964481804110fe18e432c8041190e031c6c0880d12f61b640cd802904ce09cc0f08b390e2e205c151860b03221f2c40e83bb10ea06ba139c19b0db2031c014865104e6131427389050026260c1e9868508f909ce0cd80c70052099c31c865116720a2c14982a30c160a541398866852b21644408249930a064400980b3049109ce04c8a3084cf194447e419b8ca2066c36880831201076e6658272818f1b1406386511202066e47e85f311e1031e063819b082a189c0ed89c90061076e0cd865d1829066e063865d0082066c0ed83050c6d076e342879d0061066e0ed819a818f1b4432e8ccb018e003c5ca8be9082e0ccc0cd40c78d8a19746658b23018e14bc67c85310ad615dc2bd862700621b4c0e98bef077a232445d89011942035e24084cb13322d2a020c6c504ce15ac3698b230192197432880d70aee332c2bd85790062077429884170c4e19bc1cc8c71130223f448088c919420a54007804100ce2bbc3d4429591ea05ac094c60d1081035e48086d1052a196432886d304ce2c8c32d86391176035c16388fd190a20344bd85f30c1a1b6c478884119422de467d40d781ae32840648d4d19f5035e06480d702523534264885482530bdc166811d02522d442b04129823a0bdc2b58535180600c44b78128859b0bdc1774129920a1b6c3fb87f50ffe25543e687d311fa215446d8867119201b4305830b0be6248409442c7974a1bea160cd111816250a14ac6591205099e59180c904ce0e34079852e84cf2c8c06489650cba196465d8267001e20ec26f426799761054068c53301ce03440118409001d0796265848112ae2d2a0ecc3ab0bed06be0188685176d067635f84dd093d04a62688a7f14561b9c2c7826b0252110c3af87a7078d064e03e836082ef0a54185824b13fd054e4c78266827b0b0c27e8a9f1212054c3fd813c82a713f448483db153e0474468413d98ae12e42784115823a17ba089c6c7010500fe363803e81d724fc2f240cd978a05e401086c0807f00fc066850b0519033604180cd16fa26140888083007e03ac0188113192a1b24361899d0fb9044e16a8509032615e407283ed0a56307401e85a7015903ae01f82d5010600b4075850919ce04bc2bd86c905ae1f9c08989b481d700fc07586c30d921f72066c03f01061b0c64a8ce70d9224fc06687dd01d713f403d8b72819b0b5403c8c368113020c1f382d50e1609146f087a30a5614bc5dd89ad1b0e00c408a877a807f020c36186c9011200fc168870b048a2eec06680eb006a1e8c6f0852f0a5628ec4d6837f022a00c2075cc190b521432066c08317760cc4122870b05a2306427a84f9133a378400b8031144a258c2c185df195e14ba01fc089010603ac0ce803f14c231742c1893e807f020c36480eb0662022401f823b02ee00fc00b813d035e022411d8111048207940ce8152807f005c0ce86c9010603ac04481bd007e003446a81950b0604443708529097900fe04180cd09ea15dc4be836b0d1200fa0cec0830d9203ac19880890316063c0bb413d81061b240758331011208ec09e81bb031605de04181110d8605dc4ce8c57006225a412985e118de019c60e84c509ea19d41ff88e7120618fc406880f0ea61f7c49e8828827b022408880830d9203ac36181a30bc61a7c37184f5099903ae364808302221b0c0758017027a0b040c88b03139e0bec0fe8178827b22ec42a887f1062240c4f488c9058e219a075c6c30d92044414685050999022636480830d8603ac0448331095a1f72044c0890d8618ec3648111027a215447388bb10620674024888f106a21ea0cec0490c02220415083ee827b239447d8601114903ae04486c9019a13d414640cd8d86044426640898112) (q (ReplayFast.packedGroup 6 0x4442c580d101fe2154481872d12d61bcc3698bc281ff240c08889011176137439686930ff222540a087f7068603fa0a0c25909ba25fc54a838719422104418834516f2091417688f10bda17e447388a710ca20cc513816b03c503fe481811112021cb445d84dd0ff2225412c88f712aa25ac55586f30dee190c0e780ff02822b1c1458ca105522d8c41841cf84c206720a0c111120222ec481897f0fea198447b872d12d61bcc32186410e621f8c3d5876d09ba1fe444a88e112aa2aac3ed858b01fe1af45638485154a05041068c03068e032464c82ed039e008c1d6840d072a0f2c1ec8cb2841b050409088f705be14546378031087e083419c834510ce09dc0c08147030619e4202420d85de0bb464c81e317a61672090c0cf126103fe4aa849d0f86109449440fd900a2c34018834901f729943b340d1920223f42ff88e70da20b5c48182bd194e23f414f88db120222ec26e8ba507c6240c324864711ce1b4c42a80ff01a203ec4aa87cf01f903ee48186490c8e236c48088e711761b4c42a8ba509ba03ec15b87d101fb1a542c740fb91ce0f8c07f883106f21cd410684dd06b60e941b584850fea1ffc24f86610f9a1f4c02189970b2203ec4648121151e13ec55180fd1b3e219a07fc4dd070e012415487f70e4625541a184a281a315ac369885511b622ec26e8ba51206192431e86470c720d6c41883790e621d643d580ff072225544b587af0446280c1d88385076600c420a8b6919ae2e1c06843b3868e33ac2088d82870b22ec48188cf18360cec5ab856f017612741c28406876315ac1a489670ece2a221c8c4dd0f9e1a542ca437989ba0d0c3fb836a868725544b58b9b0d7226ca16bc2d711f903fe38f80ff06850b5e1698900857b239c14f890111fa236c16b82bd0ec622ec169890312020dac3fb895512d6291437986fb119e1ae440586e505ee1b4c133885514a62764418837900622d9c20a891513290de6031812d019e0d24532811e86d725fc2f9860d11e22104369872119410af615e88e685af0af41cb8903053e240447e88db06d6203452286f3119e1ae440586e505ae22ec26e849d0c16255445387f707621b6c6c286d319410b5e47e82d712010dae1cb82b705af0ecc169c60b114d0ade4bd87b711b622ec5d7860b12fe17cc453860d11e2210436983c919410a7e47e8895053e0b4c16b82a511ce240c480836b0fee25ac61e82b686d71b6c1518c3e86a717fc48042d79202236c26e88bb0da22812169c29f1206240447e88db0c8a239c16984dd0f510b4e481864511ce18e448088db05a622ec5d288950da6215467d830b0ff225fc35c85650fee05544aa8a090bb10b4e48182c78c8a1d8a161c60b11f90af63688ba4856f215418586d1058d0a9638c8900853f240447e86cb14090a1e38f87350eba1c741c280ba818703cc07780c3082e330a13fc19919ba0a0a11ac54f019e3552111cd0710fd05de15c8287050631bc55384550985057e60d8111190d04f623983b107f9035651584c7072e163c15b8a7e803f1b1400f40a18732314200fc84111ce323c42088e70d9221540af8c8d07c6007c46d85db0142225414f86c312060c2c36388bb174a03540bb815313aa320443386bf04a2093c40688070222103c3e0879f119e04f44648c7b15120d4a050cc8d0742323442088e704460b4c05042239192210447386c910aa057c00f88db10620a9426986c30d8e240c45d8ac71762066c1aa824b0f66044443387cd119e0af40bdc2d7130d04fe56388bb11b61b0c4818ba501aa1b1422540d588ae202a052c87f190e0c0444d40a386d6219a00fcc8d003e325c478401f8d8a2104473801f0143180c47e401f8a0a007c23c82d30d8a183c00a8379079a0ff42538ce080eb314c176401f8e1211e4051801f004210e409f401f81461b1c00f85050e121b8c23c80750b3216b4052812f026a2a143278031071e268c33283b880eb028c36385050e121b8c00f82c3044611e436186c5094e08d41c780830c9e09fc05080a5097e16d403a802f0696312a051c6c7003e141438486e308f21b0c41e83fd014a16dc2da845b0d8a11ec05183f9189600c433d857b0ace0074590813e81471c2423c85050dc6007c1fe80a50b6e11ec362883d0b6a116c05080a30d8e0b0c11186c30106305c13f8567003a039c09f817b164201d41e5857f198600c459d8d1101aa30b203ac0750b1229941c8447b804210ec09f401f88f21c2428280150c9e0ff41c7801f0d8a1b1c1dc44578222306a1b5c24b0e810d4e53f83890a39064e36185f50d8e115c40686c910aa064c56388f711fa11ec36288e70b76136419888e883271b1c26b88f712061b2442a8457101a11ec45d836b119e0cec29d8353114e136c56884f5120623f431e85bb0c062104107819315f2219a26dc8fd1206215441886c511ce180c4208035112a0c2c137435386a621521b5c4f510aa020c1b583ea89af2acc36384d71082236c36488551206115c40887d3101a1edc47b847b11761b14473803f0b76233c19d8b1f1062142c17d88c9175e21a41cb846316650bee17d84d996e2219a26bc8fd0c062b4222bcad7155e23dc47e863d0de2124c23d86f30a76233c08886c919590fae45383538d8a0582129c057198508062e586d914fa17b402d88f0835306a4601852f0a62) (ReplayFast.packedGroup 6 0x23245b0883109ca1b6c3fb896b0da60192063c0b30d962404003800b0a6a236c06880c70da2240c45d84dd12fe1fdc4b580f701f71b4c11140f792d6255445d890301ee1bdc17b80fa81ef240c35c86e5093a2c344028397006217641a8876700c62fec0d2828881671b2c4808903000e002c29a80b311b6034407b87f712aa048435c880b0dca2c34402803106a2033c3b38d110ad6148c6918c6f190a36a445d88c9175e1c8c06b839700860ef41ca8cc28243002c3658903120202cc46d80f70fee25ac06880070a6a1bdc17b86d1199a03ee0a08b0d100a00c41a880fa81ef25fc3d440c78d96034446d89011206002c29a866501ce15644068725117502ce42089010aaa02cc33280fe8167153c42089010d96240c00385350166321c36980f70d96240c06380fe81ef215445d8901112a328c6d087f88167351448080b3016f17ec47840a18aaa332c49c81d70a4e105405082f48167153c45d8ccb12021b2c48180070a6a02dc64580b306720d141a78351112a00c411887f911fa132c4ce88c8816724040e580cf016600c45f7893f01fd02ce059819719320f5c48985e107561a0416188a6816f15546658a71166a24e4018852306a21d9a003c007152d019629a8855018e34c201ec9010be623f2003c00911e2001c47e86c50be62402003cd450d8a24043d4825900ca031c46d835b10ce092c378800911e2002c2e58535092613745a3897f157621fc3fb87fd0fea1ffc4aa896b06861f343e980e7007a2c34402803101ee0d243b3856b0a4631bc2c78591016e18d44648ac7175e107c04781c1043e275c06b826b000e2a3c0c2838b02b2052a01ec6f109261b6401e40c7801614d4665854f0aa21c3c121866711761ab435a8a7308f2169445384e10db61fdc4b58223095a3624018406590ce092c12c86930de20024478800b0a6a225418586d11176020c4808937018e20c446d8ccb0cce01940aa85d9072e0794464857709ee12ec4be838f1b6201ec4e18d7d125e00c4294818701fb17ec42040658cce092c487815310fe1b942b285f917d620141b68c670996229c0188b450f8a2322004c00b0a6a019436289010012236c14f86930d961b4c3d480c790aa240c44a897f0fee1dd41f2896b09ba0992004c0650d8a14d400588951202154c481854f11761b4c42a80fd10821844453830b018e002446484cb03ca1fe41cb8a990ac903f62a788bb00ca22542a9890310ce1b1448086d310aa092c49b88310aa2332c005853502e2031c2ec839703ca232416a84f7060e0ed2063c6d310aa153c45d806510ce1b142a989031996240444a853504ce20ec0fd8c8b086a1fe450684e118ce132c03388a709822322032c6d300ca20c443388550496002c29a86cb0da21b1448188bb1202139402480c711fa03446658c35167e1c8c3fb82f706021ae44b5877510fe281c37989fb024223dc31c815514e233fa063c6c512021b44365890310622154125800b0a6a031c665870f041a090c33386b510821ab425b82550b4205c425685d910fe270c18083070c11031e36289010da222ec36589030496236c01e8b47167e21fc17b80fc80cb219c42a800b0a6a019400f884112021b2c36881a3041a320401e80c70cf60dec291862e841b332c38782430cce1ad423c81a78c22229a0d1c90101ff183447e40e78c72099c64586f280cb1b4442a86c512021b2c03288fd01a2332c51382d280cb1b14167800b0a6a016c122803d19961c3c09c81710cce0dfc2ec8cbf05ad00f664588f71206240445d88db168e25fc43f87f701fe25ac17b8b5a80171b4c0058ca115bd002e3698855057a002c3908cfb15bd002e01e86d301ce03c414580651746020c527800b1202302c67d8b2d154d00f607380f10da6215415e828b130a01945d180830016240467d8aa70da6215415e898500ca020c4808cfb0516039c0788ba30016069c01e40658da6215415e80e701e2155c254854f02e2068c33285d8801701940058d510505069e3698855057a039c078857908a2068c332842083471b2c36280d0807b039c0168345007a1b4c42a82bd130a03c4299842d082a1134011823f02e226440c98901055212cc65940e78da6215415e828b0d961b44362890119f6328415488311452069c15b824505ae068c35784330ad203cc07680e706ee2a9c22684510a65068e36586d30d8a240467d8855057a0adc122828b0da2328415488311452069c16b8de111b6254c64581a306d2271c14280ff154e302c22c8c1c83471b4c42a82bd0d8a069c36888bb0516240415488310d9633ec6508a29056e0b5c10685d902d627ac22f845908ba14cc4898cf11a0a068c14142d7848a332c38787ef171629cc4f542b7834e1b4c42a86c512020aa44188ca119f60af436888bb0d960a2c0688ccb056e31fa0d3c6d310aa1b1448082a9106233ec15e8ca10e421b44365828b04ce20ec21d88f7034e332c5138cb4834f22ec48186d911b603442b4824501da0ddc1a2809910fe23c42fc85c1114e20dc2648ac683471b4c42a82bd051605c40d181a7064a332c01180a901a20dbc5eb42bd803e210415389008537219c14d8840856f1b641068ccb02e2289c11f81b7114e0644658420d892610dc1cb890301a215a412280f301da0ddc553834510fe212403e84c90b022aa44e141419916))) (q (ReplayFast.packedGroup 6 0xe840a4403390221f4c40687b7004a007c363828d119e22ec361890311b623245d78869072e118c59986c50355009636388db1176009427c850b0d862b1c5d280330073103c5f04033804a1b0c5d2815f1206142c41884f9158e22ec26288db0d8a239c364885503361ecc4ae803310aa007c19888670e5600f454440338f9a007c1688ac7119223c404185b907be233c051817b10fd0096362803909fa232400f802505a2229c45d88e7027e1b0c38582450112240c0af8ba5151206ac3cb87b711e2203442380330df2029c4e94039802e009436288a7003e239c401803385a21c2c12289630d9206fc0a680cc804b2f8444a83eb101a1b0c481815f174a2752005c901119213543fb82590db61c5c30585f919f6328441888fd11e2026405940018eea002c480800110820af461088e7004a2ad43d440258016096448080010052162c3ba8301049a0af413480331082055c0ae8c21018e25ac3748ba90dee109c38f861d0f9202d42a6804701710006005890104b2068405e8001008a33ec0584001817a0684019878912d61ba4180824d05be236c3f98ba90dee07c4213871f014a1d743e18039004a00040a1877c808b031c47e82450016240412c870f01ba0a2c1548ca1106202cc0228aa681bb1dd4180824d04d203dc47380dd106201243d440dd818e23f407b83010dd225ac0198155001624043ba824d04d2037445380430e1e091405e81a10f12255409c82cf076e01140db83391302353c08c814303d202b40b284c50a0213dc3b588bb158e0e7c39c40f786021ba44b5803302aa002c48080c711fa1dd412682691152037612284b90d3a18e441986f9106214d402488bb0da213fc4738ce1127e067a06cc4ff16ed02f606388fd001624043c4877512d61ba4180824d04b21bdc22380d905fe236c17182a919f6328419c80b3106100e64b586e906021bdc01987891a9e212c0a18517004b00cc4b58ba903e21ba418086f7084e1ce43b787350ed21c7c3ae8789049a059431281cd007202f40128101022502c6374824d006625ac18086f71752109c05287c303e2162c3ba8269092e1d84019896b175207c437483010dee109c07b80b08173152424b80fb0e69013e05480ad0a0e0062022c139065e00de2388a730d6629d441d869880671dd4126830104da285c063878912d61ba45d486f7084e037402285cb006e013c38f861d0eba1d2c07c82a90f86186417082e5020200cc08a80bc809f002c4808775049a0c044b586e90dee1e2405c804f0882150419c8111142e0a9c4ee8841021620c419c8d4701662252085c2a710820a4c090404f8eea0934180826d0dd21e244b58ba903da0b9401980b902020ce402286f701ba044450b86f105be03e415389dd05260aa4420804f0e8e1d6405e85150fe6042c090c85d10b20edc40b410b8da2207c44183a7016709143878360806f01143ba824d060209b44b586e90dee03745d48a1700161e2424b8037021607b405c82e50202145c05e875b0e9202ca085c037092e0374213871f0e9602ce02782a90da222da022c775049a0c04136896b0dd21bdc06e8a170016011424b80370166042c02740b392d61ba418086f71752109c3a5871f1616239a022c775049a0c04136896b0dd21bdc06e8ba9084e285c00587c301660aa402288e30b7a35fa059c24d12d62ea447086150eea0c0413680b311cd04565ac804e816725ac37483010dee03745d484270f1209345858b090e3e1ce43ae874b0ede04540e6853b0165044606388fc82170aa448040c792d62ea416380c681f3002c48040c78016240406388bb01f225ac5d486450dd20c0437b842713de295c3c48775049a2e6c18187390eb21db43b58111016609a415381650002050c67b40b392d61ba45cd83010dee2ea43c4824d092e011c3e180bd020202ca07cc96b0dd20c0437b8ba9084e27bc52b87890eea093412c8a1704da0a2c15382a901ba210438f87390e6a1d743a5876f022a125c02387c301660ce46508a3116d623c2059cd4f109602cc07c40c792d60c0406340f792d61ba418086f70a7a2ea42138789049a03dc085411395e2353a088c6e906020934171884d04222bc2085c0a50f8502d64b586e906022ea437b853d016a279207dcadb0f8502d621387890dd20c0412680b501ee1f0a05ac6e90b92190c3c48a9d0c3202d207bc5170922050c42640b5816a0b92052c1f118920292005c6c7001625ac18088cf018f2d6445d403f841e1b8a005c6c50eea25ac180801f02261b1c14688bb00160efc473400b803e00fc1dd800b01b619ec556886708aa232c01888310f5a1ed42858417021502ce01280bc814b17440a240a1847a1c3c09c832f06fe20ec3584065800e239c152800b8016219c00f80070a6a1b0c48186c711761b24088828d10aa21fc01e85090a1613f44f48848807b2154361890302220d5445d883100920a44052400b8d8e007c1988082800f1b1436580070166031c665800b0142322c032803d11e2261448381910b260a04144804d0396039e15f8b748017031c2a788bb0166332c0b886cb1202240c003800b0b9614d443f80f7072e176431c80e7101a25ec61f86db0936215a07bc1e511922d8441884e50db61fdc4b580fa80cb02cc0638ccb02e2199c2ec83970a9e22ec48086cb1206001c005853503ca) (q (ReplayFast.packedGroup 6 0x240441884e519d2012445d801f1202240c3f0872281530b3c58e80a8827f24fc2f1412182d62fd208cc67b0d5d045600981b910fa062c018805501ed01ce012867b00e5044e125827882230b3c53b410f848a35e2085c0e51335040e0248002811b15f44974057848a015c2f0405d80ba0b3c04640e18156038466141019192134446d40fb87a211bc1fd409b80260afc07d8031031a06f411c821d01362cc207fc07904e503ee00982bf01f6008c5dc83a901fe06246a884cc81ff06ec0fe81bc81f70ebc23583fc81f31f1c0ba40f7825e2ff405540f59306283c4a586810a41039e08e8bec8103267449f8bef0061018e040800d019e00ac03180f5069234ec073871a81eb1b3436380630daa020400686d1019e030c19c811d021e0d4429789650fce14d425584a5191603d425d85e701ee033448140f787c202b405582d9036606c416d8cb481eb033c040800d0daa1b3403180c3023a14bc25289650fce0d4425d80f48187033c01581cb05de1c6c061833681eb020436386cd00c61b5436880cf06720474087852f12ca14d425584a5191603d448188e107c21bca040c6d101021b1c04c890081eb02b405581ad05b1039e69180e70f59020600f802d06ce047469187ad019e0bd4043814f02a229942c186d1046a147c36682f701020a2c64581c281031b54016841b0d9a2084214842f005602041c0832901a102062f1868d1202020453e40e7819e0bbc0e584111a22030c01140e3902e257a06ec6430c821cc206ac66d154220e2066c8e10de5031e2838b84814304e427d80a116ed02f636980b9940a23f2058c0530161028623c810301422b9205ac2b90f4902ce51480a7927e310a03ac92b03be07e202cc02b005a01d41c94057944a113c35940118e5e0042023c3d308a500d61228034807312e417e8669065500d61678b8880530a040738288804b194433d8630801700a40238065006a21fc00f89010de2009442a83550602002c04c801f120205ac2ec86d111762da40598b3f0f5a20c46558833144e09140ed80d0801700d443f802510aa00043fb801f1202002c4188c35117600ce36880988017007c4808099008e0194677800b119236c401a887f004a215400087f70052007c48086d1117605dc4338ca1168e1b6c4ed88da801700cc01a887f004a215400087bf06020d54014804700ca007c48084af00ae00e447386d10bb222ec1cb809d1092002c453405799de007c4808cf100b214bc2b58057013300e44734057803e240436888bb10a2330a019c065008e2da401a887f004a215400087f706020d540148cef0de2007c480817f082200cc47e80d1014e00c464482390132008c678805700b214bc2bb88c9016a20c4167837f0016165c53588a6816b0aa436e4099803e24040b88a048067011c01a817f08220094014801f120202640b880328133007c01a887f10aa00043fb830106aa011c0328cef120205e40118cf100b202d441886d101321b6c6508d51198502d600f8901186a1ea202cc01f1202016458e8d9880af007c48081370266236c1c38830804b00a4023806519de00d400f89010de202d405c817302de05fc4738411128e008c02b8cf101ea04dc01240b980ca011c05a8b6900520b1467786f1003e02e406880a7006233ac208894704ea074402b80228173007c48080b9005102d6014804700ca1bc400f8901016a02e602d80b78da6088205ac169003e034405a8cf9016502d605a832703b502d60ed823f02d902ce68d8ab88053007c4808841005203fa053cce31aa900a6023803510fe029c33d8631016600a438783e68167007c48080b18da629f2053c841003e02dc4804065800e239c00f890104020192051c4450b21026645d801f1202321426e84e109ca236c4538d5f1061022646d84dd1175011e13388e7003e24041008267007f239c00f82a4807b007c48080398bfe080447e4035806a099c00f8901007207741a3866f0cfe1a1c4754039806a1bc400f8039007a0be46c18cbb0caa2fa4068403d807200d413388e70de2007c48083490062105401e863705ce0ba4100803e807b105401a801f0de2038c60580d10a6635d40238c98807300d40ef8039128600f44a988fd006a099c041c8e7003e0d4a01ec3491a2d00e6313841519a22a0201ac0351aca2e1c1d98349197100d63788039003e240401a80d0807300f401c8ccb19322e3c0ea81a8808f105c6bb8d4918160194295404581fa23c201fc2671b2219ca01ec3191b5900e620b8cef19ae332a01ac033000e20145868b8f006210441a48d828067080447340258402034200fc0390d8e0094282803311fa1b1447388e9004a00e428286c7003e00d444a86c312062f84185803311760a344678b59101a09bc418853b0326057c1dd8331035e219c09784b100860a3a01cc6c5003e324c36389e9117600943618903198a23f467386c90066036c41888550b5213d4433824b05222254464830b163500ce012801f0e1200fa012c6c7004a23c401988fd0d8a17aa012c01f004a0a3419d88db087a233c45d803311fa1b1436188e71206057c35b844b101a20441d087b70f821f4c4648a8901a900ce01288db003e1b0c60c86c711760a345d2833b00722f843638025003e0a3419d86c3174a057c60c88951206275440680330d8a239c0b088a705f6) (ReplayFast.packedGroup 6 0xe72048c01f053e15ac3ff87550d9a22ec0e488db11ce225400f82930d9e215430288a707a60824261809110610a4e36688bb11ce23dc2dd88670526232200fc1c9003d0a8e18489b28393054c36588e7033e072401f829f81b6064a0a0c86502810a5e26582ea8393054c36588e7033e00fc36588e7039218145bf88a683931b2c01986cb115600fc36688951176239c464886711ee16ec14c82970392067a14bc0d3197a21fa0e4c4790e061b3c42a81a907f2249c01886eb039208ca01fc6cb007d0a560e884bc8527249c631429187a614945728ae2851f1d3410b833d00dd0a360ed8030850b00c40ee834f0cdd08ae4c2804d045604aa141c24f1b2509b613680cf12a5092615f824885032254433883110fe1754464427f8b1e07962b688c8813f079404f415f82be225213cc8950556210213ac8950532219a139cbc31232240a089c33d022509be0db863484db03240f089e303d109ae1e2862e83c306e431741d783ae335c6d181e11a49061e27b818684d333ac01881db03f1099e0de820d04cd014659a8ba70c5e06f40dc81b71b4600c46158a5c807704e4283803a805f0144016802e840b18bc1b681b70045061e57282ca822309143cc8705022104860098b9f040a06fa01dc01314d61884090803b079a061a088c32d0221099e11f81bd013f07540fc402f848a00bc2378443013d07ee06481fa813b004c1d580a9013909961538840849b368c17741998332270414141fd83d207c2010c02f005a1a045db85e1130a1abc1eb824703fa176436889c2803b008400e8206847f070c0e68022847304c449f41458e1e051211ac1c3039a100c3878a730d6a368c6934233819e076c0f8423188e207542d942038b8e080a0fac1f5046e0e4a117caf30061089638782450262262c44b42038b9224920dac20303a602140d5417782f207c421681b4829f00c40ca8333029d04ce2b581df0376163c49f846302ed003600689bf03be0202054c133015104ae0c8812a844711f4356822b044a0bb20a7c1e905e90166015814f00b1024603380908377077c0dd8030843f120c5938b58827f260409f4167849a17f208ac19707d901564dd83d1002611e41918241022a08140b386af00aa03dc49f4135826a07342d7421d83360f92107c57d07dd083600e8938840f14542b342018a2a10620fdc531119d07e629588ce83e314bc46741ed99c6233a0f4cc99119d079620988ce83c3149c46740c98192233a067c0cf119d077e2c188ce83b715ec46741d58af2233a0e8c577119d07362aa88ce8393154c46741c38aa2233a0e0c54f119d06f620a88ce8377160446741b9882e233a0dbc411119d06ce37880070ded06c6378800713a9003600683d9040501de164807680e7194403941438522050a093c295018503ce079837480c3001c0304059824e0162063c0c707e906be15a84ce835b28740a94149954e05220d5c2b11aad00e6383803883531a044d341a58a0218ca03ec2bf00f90236279808c834732840a9419b99f6054a0c9ca7d02a506361c781c8830f0eac5804185927e261203ec07d186d05ee29688ce82f314cc46741778d5e1aac11e80f8803f007c14f40d1803e034205fc01f017d05d600f85b080b7007c02d4173803e08ca0b7c01f045d04ee00f813a82db007c0f0416b803e0b6a0b4c01f19e5058600f8ca282bb007c28f4159803e143a08ec01f05b1042e00f82dc81f3007c38840ef803e1b5a061c01f11fd026600f85108107007c45b4075803e20b2032c10b0bc1018e47c885f0bda2182021c01f185e218c14b88908083010c055400b8bb21b4c07c40079916306c643800b019e018c64c81df000e18dc3378ba7117e10546d18c5306ad001e643800b019e254c47e80631932020c06780c9000e01046b98b69004600c450089f080c7321c0058159006700f4473400b8016054c20b81690a61002e643800b00ca06a2005c063190e240c0058075190e018c0a98033174e099c04c4033990e018c481800b104205740328cbb16a200cc1cc8031023a046c061403396a232ec42a889502a6219c0b0802301de330c033811b0062077417a8339083a1e1440086db006632120b0c1d7040e18c20aec90302a605740058cfa82bb018c643831700eb0c7c190841100ea31b464d4063990e057420884150c5a189c17a82f31912302c18f803100c605842974169800e02620b0c01f000e1b5a0aec533003e321c0ae86b908be0b0464d85351996155c60582f505de07746378901020236a466180431206002c45d8a7b112a1c8c4d4815f855a20c20aec1d705e6081c31a4159819e032420b8041127233ac01184090061055e46d81530bda0544478414f829e23720a9c01f1201054636d8605020213a44538047106105361518b3682971ab42cd86ae82930aec13f4145848a262a096c4790d5503fe3258732813728ec469405d8a06017404d812d01fd050657282cc82270cfc48841098996152415181e50db610945ae87f680131b4445d814100122b1c08440098012260c1e985e7045231bc4ad84c28213145400f89011062139467486cb1206050c4a8886710622324034801f120233a442a8467022604220a1c4e515d90426433824b1062007c480893700d213943de844902121cdc2ba879308ca0d020a0c6cb0da222ec42a833b003e)))) (q (q (ReplayFast.packedGroup 6 0x1f343e988bb050a215402d8a030366036c1a18311039e23dc43f86390c822de45dd886700da037458f819880db2b1c464806d03ee09cc47740dd8266026e4ce8da30062033c0bc81f101e610b407f409198f6139c023816c804f009c0a9404584ba2252013c045004e054a001cb1f0005009e10f801d0b9623c445d814d11b60a1442a808908ca25fc55d825d10fe1fdc3fa87ff112a25544b587db068619843e98061036607cc17b81cf03ba23dc2e080dd13ca1fac3c887ab154a02442428ac70136219c0c1827704f604141a080270cee071410c41dd8d26185430e8423084a163c24e856b090609320dec0c91a2218c4317820503c207740de831b14bd026e1a28b65013509360648179037a093210fc6d1003b02140a94005800a0072099c0050265049e0028126800f001c10f4207800a081a0fbc00703ed033600380cc851b00145d24061800a0182143c00508610876002821c850b00143964273800e122a136c0050669097e003892684bb001c3fc425b800e226a12bc0071bad091e0028dba847700141ea4219800e101210bc007061d085600384688427001c4044211800e16fa0ddc005164106960038742831f001c3a04185800e1f0a0aec0070c45056e003851c81f3001407c40c3800a030a0a8c0051125047e002882e821b001445c40ff800a15a207ac0050ce1036e00386f281b3193407f4085810a239a04ac0c905de300c6d181bb037a05e2042c5ed002223c202ac70f12a61aac3568471116500465028010805f064404283dd189a0a12008c8e711520014003805511b6239c47e890310aa00fc1f181930342016c06d80f502a2238447b8867119205743fb87f50ffe2ce440485bb049625ac330875506160c44189848b0f86284c44a848d0a8a00bc00887311062119c3c8871502b602541a0821304221cea02ac8e711520014003803f034a070447e89030222232453e805b00aa036408688e1106229a41c6410d807e0704119893f00aa13fc23c810d03aa00c40c7823b0d5e06140b589c9178904360e085af1aba07c2042c0cf010a077c1a8810d023d06160e082330309083631c88e10cf618c43f886ad0432091a105c67b035b18c423c812d0d5e03145fc415b800e056c2e6825f07e21f0a0d2c8e7000a001c0c98855007e240c47e805b01b6238447b88670b76092c10581ad112a09cc406874309120692105c0051206236c0a8896d148906b642a80db10ce092c02d88f70b7600fc0d681a59192069445441ad800a001c481805b11c200fc0d6848901b214d45ec41a589fe11e4191840b04160a4202ac4ff08f2004c02a89bb07fa0ebc0118135034a2eec0e3420b9296302449f40d981b208e434e4121826e03ba048c00709060242068c00501a1026e04d8c4e805f1c84090802e833b001c2a0825d04b61c9c0ce4201800e126424a8b270361048612282cf0241012e00383130a96012c44d419f8a6a14ec0e88795033d0726189854b00962562064c0c90e7a09b20cfc1d109e611e46ac85af03e21c3c6ae41998db6060600187f6829b0014481411183a22b8a077c31b0299034e387867b08f228cc2b187f1047a008c11f813706ca08c414640bf8e1e091415c81990309015e0678233039608fa01fc00501dd001e0028006807b099442a403982da02c427340058d96064c365803f000a00f401c81ac807b067c002803f048a1c1405f86cf11ce054c0ae86cd0346215445d8ac7007a034c4b981810bda015c47840d391ee16ec433824b02a600fc00280d3094201242f68605106223c44538111005d067e0a988e70392067a0ebc60510b5015e34081a900ad0606002831d0302368c533803083931c8400240bf8d9602fc1108152833304c41a6837e817f1b340cc803f000a091438281ad008e0f4c4c6832b017e24fc3598525091d02fe4d78ab1017d06b645581528333239c01f8005007222a40a94181800a0c740a6cda306f9024e1548092828f2a9c0cc412583ae06f41064113916a1384450403b859e00ea075c48314c502ee2158200812f120c4aa849f093a2aac3d786eb012e0e6c14340978dd6120c4aa87af1556127c38e84010eb602ea048c3590b8a1f0a019c5ed1115001636580330009007e35f8256800b1b2c0a9801f03921b3444a88bb11b6239c00281ad0a8617b443380db11e10016473819f0d9e21540e486cd1176225446d87ff0eaa1fdc3ba895511ce007c00286050c0e044a002c5db0d9e21540e48cfb0d9a22ec44a88db09ba1ffc3e98091024a1d543fa87cd0cc21fdc3ba895511ce23dc2dd801f158e232454686ed15de035c43f83bd03021aec0a687310f4e064c302860701b6229c04b886700da03ac002815b078e15941b9835d070605f42f340eb80d61fdc3ba814d0e621db439983bd0fea16ec37685db19f6200439487cd0cc21f6c4aa801f11de0e741c483c10a6a2444147820b042a0e0c1af817d028e0bdc07585e50c3e016431c816b0d3e1c020c0c8e70b76249c14f88668123239c0cf801f053e1b3445d81c911b6239c44a801f01221b3c42a86070ffe1d543fb877512aa1814089c8a7012e08244184091912a219c14c86cd1176072446d84dd11ce1fdc4aa80910d722a3435d88010e521fd43e686610eea232403685710d9e2154151814d0e621ccc10b811304160e0c1b181810b1a) (q (ReplayFast.packedGroup 6 0x24fc018808103a617bc0ca898308fe2eec236833300320474036806500de199400782f480df1abc0c6800a80cb215409d884300de18e443f8065167205440868ca5023d01be421885502760074357818d0bb221fc0aa8065024e29a4071406d88fe13dc1ed80af097a2c74332814a80ab054c00e8003001a00143688055005601bc0a688551176229c2708831160e21fc3088225108100ae015899d030d0156387899d127e00c404081d30bde06544c1847f0bc60fe411e8bbb043611dc00c866504da03a408584f707b60382002c00502a5001e457825c800b0014003800d003a2154368814d112a008646488bb0996009a002c00d0006007401088f110aa01540a684790da222ec29d848313ee17ec41880051081009e29d825c800b13cc2bf812f00f6004c2d78005027a35c40554021800e23c402a814d10aa22540068003003a1b4445d853b09060e8c4fb825d101a20c42fd8777108201b40a088f710ce08742e0824b0401001e003800d0006007447888550042009c11280fc804f23c44648489029a1c3c3688027117623dc29d85c100ea0fcc3d985fb031e21041258145048a219c6158345060901d602880fc804323c4003800d000600740108054808325540818b56804301bc38780210082020c00a80a100ea30ac1b88bd68107008427986d108f21c3c1fd813d079e081c018823d024101d63878d5f02722bcc5724041804213cc368870f028a091434e8207026e0d2c090400782a6001c0068003003a01d4478814d10aa21fc1aa8a6900021fdc36d85fb0bf2131442088a70da222ec0b080570a7604bc03d80130082096a03ac007001a000c00e88f1029a215443f8355060201540a688f1005a11e4368806f1176232429d87b9106217ec2838815108101be098870f08f215fc27985b4800f001c0a940658106030c03a813b160d001e659885500ca000c00e86d1001a23c40a6885510fe0d5445d8301000e170447b806d88f219444a9812d0d5e0234062803080cb00743688057829a21fc45d88c90002279a024c87f10622c1c45d404582c20532010c4f308f21c3c5bb85ad026e2b94332823d096d00360a9801d008a000c024800d012200840ed80cf00ae05cc36d823302f21fdc29a81c1039a2ba4655895512d6091c0d986650bb20bdc06b4057819e076c016801d00ae11e411981c3039a08fc332817900ca0054105805f083501961208171023228642ec4021812224fc0368065039a08fc3328021018200c2032c06d127e019400681d5013501b649f805708f201b411f8991046e090462a81a9027d01b623c806f002a017c036406f80de30940ea809f031607f2048c057001a1b4404881db019e02ec1198179039a2ba465586650bb208ec06bcaad00b102ee09780cf03b600b423c850703b204d42d78665038608fc0e583510176046420d8178812324fc0488021006201940e6823f0cca030611b86ad0b461aba032c93f0062003404d80c100ca07ea060c66508da052a010c057001a11c40ea809b039a08fc3328991004202ee0ff81f4813701940fc409188f2141c0ec806d835201b2037cbbb0061015e037834900ad01be387893f00de04dc048406f8e1e24fc03780918cca1aac3568477080501be38781cd063608c411740518e1e0514615810e801b07444ce8051001a01b4067823302ee073433d8651040901b609f814e80a31b444ce81d102222eec01880cf046605e40e6823f1956199463f4049803a053442a887f00021fdc02488c916961ea2024c14d10aa21fc00087f7008a000c0888049114e2bec418404989ee0bc41ed8294808b054c024821f000600742e588f11176053442a8045112a0c2c02888c9158e04242658b4b04ba084c3fb88010a6a152c3ba872900da23dc2e0864313ca1fac12f87510ed2093c12882830786035c2e9810700de08b42fd816480db18e42e586930c2a099c1348beb0c3a06dc0dc803103ce07bc0ed8023067203040fe405190aa000c00e81d100a21fdc2fc86db186a17ec45384c51062210423c8795026a26ec0098665079e04f4011824102e21abc0b58229030d01460e8814d10aa22544b581b10a6a07c406488f700a2067c02ac5f9114d01463ba8855029a219c10e824b092e1faa022c8f100a2011407e40518ca2099c6d181bd12a608cc0e18125047d01160a280451856073433282348093087c001801d11e222ec0a6815310aa21fc1aa80010f021fdc2fc88a708f201240b08895169617ec28388c9108207443ca8013026a219c09e8023144205c4120817d10ed012645d8153029a17e4453830100a2015456388f70b82063c0b385fb0ee601244208949106209140aa883280ab1c3c23c8651004e12dc09881db048608fc2d940518e1e07446ac8051039a1992028c70f03a2356425b8243047d011612281450e1e30ac1118665026e08c407740278ca20152001c15311b6000c013821f00a20534142804510a9000e46d814d0d26087c03680890db61fdc4aa88bb00062152036c01d004e01b40488025043e014436d87f712d6026c45d828510aa23dc56387230366036c320826103e6080c0c2409b933a00346d1814f0056077c04d405198f6139c104816c804b19ec012865100a218bc3e380e50bb2243405d4091990201b60138693043e024436d87f70fea1ffc4aa896b0cc2) (ReplayFast.packedGroup 6 0xa602988aa804f24fc2f040238002062c230401d8012002c00e828b044e09e200ec00900161c8401180b30039009600080771375008e41882af1081002e005814c803b069c420400b800e002c455400f8cf609aa005c001001602f2006c0b10001002e00580070325002e002800f0016007431c8019004205bc36d87f712d6003406d4021800211e428386d30592004c3b883fd087203d200ec001000a003c00580090da60064470801502de1b6c3fb896b10f2003600682870a76227a006c00f001200140b786db0fea1984006800b02220a0200ac00108f2141c16480131376317c07d83cd002a26a407b401980b6002200ac93f187600c2006c0010da6003c004800b000a00540b786db0fee25ac0068005002219ec00c88af01b618e40d6401995fe065c0538aad079a01fc00881db03da082c0f88cc301e21cf200ac0010012004400584790a0e0ad40538115025e01e405689a903b2064a008c2b30001003e00380010012002c058800502de1b6c3fb896b001e2dfc47080cd042614d417b8011002a00744578018803b24fc12a8a33037608f41218023006210e43f440198e1e04c40ed81748023000434e82391af5003e38780050cf6034c0968639115e036a005c0010016001400886d302021b6c3fb896b0012003c1504011800a002c00485cf000e0a84406897b01121b6a007c05b02021b6c43f87f712d603e40048895041a2e5a006c8e1190621fa005c001001200140058039001a21fc36986db0fee236c473886711760a145638572801b000400280090072173c36986db0fee25ac14680cc801702cc0b786db0fee25ac0038001001a02cc0058159019a238429a801d0e42005407d81ab16ea36a40f8400d80020ac408a8aad0352029c1e6807f0355002e00082b1022a0f4c1e48001133a06d2004c0b70001001e3698000800b1b54000400384b200060a98855029a000467d800300220014003800911fa183418588bb1192219c2658b4b0212097c12582130fee012c3ba80a513f9002600582d3000a000467d8085001e011c0044005802200140068007004100360008cfb010a003c006860d004a00644204025801a001c30680268033261448385930099003600380050022000467d800f000622d429d800d04ba20ac5608112800b000c0028019000e00940078011000626140c88907005a164c14481690052097417a8535066604ac0e3862d02f500660038025000233ec00c4025800233ec04280070016183401380251081009e420800f000201f40224025801e000c017822a8023000444a400f801e054a003c00103360092000c153029a003c00380010006001609488fc80032154002800f0022009c00188fd1062232436e87f7000221fc5bc800905a500160078011000a00ec0154027804e0a2c0d1803d001e001405a803f041e051a013c855006e00d40134037801e0014088802a806b003c023802b85a6002a013c0251062003445d4025801e1b44008401d948a036c29d88ac801f23c42f9800a801b120c024400b800623f2002c0d10007000c0cd815300060014003c1a30e4200f2002c15310aa001400182a904ca33ec418870f048a000c0d183b7021e04e401b8aa6800b054c42a8003055220c465980030346001467d80070da20404005814d11e2236c45d828d158e23dc0ce85c1034a063c40687b30366098c24f400b84ca00d40c482451066004c51386d102021a4c328814d11e2236c45d828d11922b1c005800d008207943df87cf156e29fc13f8067077a118c04e83f6801723240a68189159a21fc0058001106e07943df85dd14fd00361a28651037a28a44a9400b84de05fc01181b91aa202a2003c00304ca0aa467d81a3007e1bd402e8830800b054c42a80031b2e215400181a319f609942648cb280070034007821f000e000c0a6815310aa225446488bb10ce0e8c4b683fe8007001c006800f043e03ac002801d029a054c42a88c91176219c265853b0006002441883f3114e01a40a187bb096a1d5c1f4809280072154006800f043e03ac00388671176054c464802b05be007400285db00060144012884111ee002c2b58d5f034d002e420814d0496054c26581c90a76002c3df8a8b14b6184403583bd114e11e4063839713da095c3d985c90f3e0e240ad400b8a76092c3d78185001614ec4b581f7125a025a005c61702b5001e10f800f001a002c0138169029a054c42a80071129012629d89f6804f00ac0058005043e003c00e800d000601240a6815310aa225445d8ca9004d012601684790a0e01cc0ec80a700f20d442788086805b261448382bf0b2628c2015c00f043e00660a9805710a9002e10f800f003a001400680030e1e02fc00c802b02620d340248099005a013c079820705f211dc21b85b50016046c278404f82621c3c57a8175022e3532024c01d00060014007821f0e1e0064015834d017e005423c805f005a009404384f1022a2dd46278af71a9900b6001801d000a0064007821f02d200340a6804910a900ae49f8c4317de178404c803107ae116c62085ad0b6a1aac0768664803302fc3878139057609f400c802d0291006649f80310bc61784238819707ae1aac6a88665163a013a007c153003a000c002800d00aa1b44007802b0afe2154571813b0d261b6c3fb814d008222ea007c01d133a))) (q (ReplayFast.packedGroup 4 0x93400f82f30e7a2a4c315808b01ce0e540164031801600245bc8005117600340b780310a760064065802a8063002c00481a91776368c01880cf003d00be00688250c0a2072014cc0305de25e40f8400d800e281400688fc80032d0400040038006058a012c771000100860018314803f24740004015862e0002009c2c5000100360038193029a22ac010801f000211e4283801307fa0e5c00a81af0daa003413880250a762b744aa87f700510086000801f001a1a4c04786d50042239c45d808904ea06040ab401f829a22ac00f80150441009600080150daa09c40128296803f007c455402b8db625b4066401f8002002c0068693011e0f8c36a802111ce0a3443388bb112a022446d827502ae1fdc3fa87ff12aa25ac33087d300c2085c59281b3019a192c06c873505ee03243a787b1003e0bbc05182110672048c240848700e100a60318033111100860088220801b0004369800d00520002006c00d01a9007600083170129002e005802b04f200ac005815f0056002c13a802b003a00841248001003a1b4c64a402b800e00ac00e8a408057002c017802b019500be3908020805700043698053003a3252010c0010da631f400ec00b003a00ac13a40158002369c00a873d004100b6129800080570074005829b001600740658001000e) (q (ReplayFast.packedGroup 3 0x644708001001a0024002816f0d2606842ed83e30022010c341802b04261fdc29a82f701be1f5c00788bb0a92002c186801b0fb2184c47b8867158e16ec0fb82150006248c2eb400b801a010c01585490d061fdc3ed88e10426037c00485db00160b7c444881b10b22214446802100d212042dd81eb03ee174c10a838902b9003e004801100160f4c01480cf004d00060068009000a05bc00588bb16f200c4000853b003200ac017800d196e0a740eb4001848a004c0068017037e0094004891b0046002c00a800f1a6a078c02c81e9000224fc23a85ee801f0034009800b0012005c4b0802316f2005400e80c9001e) (ReplayFast.packedGroup 1 0x54c0a680070326001c05c800700120014000800300320044006816f008622bc01540039156))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446676 : (runProg 6 (evenMask 217) (s2446676,get4 s2446676 0) p2446676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h52 h58 h59 h63 h64 h122 h127
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have good : Claims4 f s2446676 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3864,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1099 70),Z1860,(R u52 Z2659 52)⟩,⟨⟨Z513,Z4090,Z513,Z513⟩,(R (R Z1370 u89 89) u123 123),(R u57 Z2067 57),Z2838⟩,⟨⟨(R u7 Z700 7),(R (R Z4166 u63 63) u127 127),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1488,Z2262,(R Z3208 u125 125)⟩,⟨Z909,Z1639,Z2419,Z3574⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4022,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1148 71),(R u6 Z1920 6),Z2724⟩,⟨⟨Z561,Z4109,Z561,Z561⟩,Z1387,(R Z2141 u58 58),Z2895⟩,⟨Z739,Z1513,Z2301,Z3328⟩,⟨Z951,Z1707,Z2472,Z3632⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),(R (R Z4047 u63 63) u127 127),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1202,(R u7 Z1962 7),Z2761⟩,⟨⟨Z609,Z4125,Z609,Z609⟩,Z1410,(R Z2221 u123 123),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z792,(R Z1558 u63 63),Z2341,Z3386⟩,⟨Z1004,Z1757,(R u57 Z2499 57),Z3719⟩⟩,⟨⟨⟨Z466,Z4071,Z466,Z466⟩,Z1275,Z2005,Z2788⟩,⟨⟨(R u70 Z661 70),Z4149,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1450,Z2237,(R u122 Z3094 122)⟩,⟨Z863,(R Z1610 u64 64),Z2368,Z3472⟩,⟨(R Z1051 u69 69),(R Z1798 u67 67),(R (R (R Z2641 u113 113) u116 116) u123 123),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3874,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1105,Z1879,(R u52 Z2663 52)⟩,⟨⟨(R Z522 u67 67),Z4095,(R Z522 u67 67),(R Z522 u67 67)⟩,(R (R Z1374 u89 89) u123 123),(R u57 Z2076 57),(R Z2853 u127 127)⟩,⟨(R u7 Z706 7),Z1493,Z2268,Z3307⟩,⟨Z926,(R u1 Z1653 1),(R Z2434 u127 127),Z3591⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4027,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1155 71),(R u70 Z1935 70),Z2730⟩,⟨⟨Z574,Z4113,Z574,Z574⟩,Z1391,Z2161,Z2905⟩,⟨(R Z760 u8 8),Z1519,Z2317,Z3339⟩,⟨Z982,Z1721,Z2479,Z3651⟩⟩,⟨⟨⟨Z437,Z4051,Z437,Z437⟩,(R Z1213 u72 72),(R u7 Z1976 7),Z2768⟩,⟨⟨Z616,(R (R Z4131 u63 63) u127 127),Z616,Z616⟩,Z1415,Z2225,(R u122 (R u121 Z2976 121) 122)⟩,⟨(R u1 Z811 1),Z1563,Z2346,Z3415⟩,⟨Z1022,Z1773,(R u57 Z2506 57),Z3746⟩⟩,⟨⟨⟨Z484,Z4077,Z484,Z484⟩,(R Z1292 u58 58),(R Z2034 u8 8),Z2793⟩,⟨⟨(R u70 Z670 70),Z4153,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1468,Z2242,(R u57 Z3112 57)⟩,⟨Z873,Z1617,Z2381,Z3491⟩,⟨(R u6 Z1063 6),(R u52 Z1809 52),(R (R Z2646 u113 113) u123 123),Z3833⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3878,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u7 Z1124 7),Z1886,(R u52 Z2667 52)⟩,⟨⟨Z550,Z4099,Z550,Z550⟩,Z1378,(R u57 Z2083 57),(R Z2858 u127 127)⟩,⟨(R u71 Z721 71),Z1499,Z2273,(R Z3313 u127 127)⟩,⟨Z933,(R u65 Z1673 65),(R Z2458 u64 64),Z3606⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z4031 u63 63) u127 127),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1181,(R u70 Z1944 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z578,Z4117,Z578,Z578⟩,Z1402,(R Z2191 u59 59),Z2909⟩,⟨Z775,Z1530,(R (R Z2327 u105 105) u125 125),Z3372⟩,⟨Z991,Z1731,Z2484,Z3690⟩⟩,⟨⟨⟨Z448,Z4058,Z448,Z448⟩,(R u57 Z1226 57),(R u71 Z1993 71),Z2780⟩,⟨⟨Z625,Z4140,Z625,Z625⟩,Z1419,Z2229,(R u122 (R u121 Z2980 121) 122)⟩,⟨(R u65 Z830 65),Z1572,Z2357,Z3425⟩,⟨Z1034,Z1778,Z2548,Z3760⟩⟩,⟨⟨⟨(R Z496 u3 3),Z4081,(R Z496 u3 3),(R Z496 u3 3)⟩,Z1312,Z2045,Z2804⟩,⟨⟨(R u70 Z677 70),(R (R Z4157 u63 63) u127 127),(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1478 u125 125),Z2252,Z3158⟩,⟨Z884,Z1624,Z2387,Z3546⟩,⟨(R u6 Z1076 6),Z1832,(R u52 Z2651 52),Z3841⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4018,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u71 Z1139 71),(R Z1900 u69 69),Z2707⟩,⟨⟨Z554,Z4103,Z554,Z554⟩,Z1382,Z2130,Z2888⟩,⟨(R u71 Z729 71),Z1509,Z2289,Z3319⟩,⟨Z942,Z1695,Z2468,Z3614⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4041,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1194,(R u70 Z1950 70),Z2753⟩,⟨⟨Z599,Z4121,Z599,Z599⟩,Z1406,Z2214,(R u57 Z2924 57)⟩,⟨Z784,Z1534,Z2332,Z3378⟩,⟨(R Z1000 u116 116),(R Z1744 u66 66),(R u57 Z2490 57),Z3713⟩⟩,⟨⟨⟨Z454,Z4064,Z454,Z454⟩,Z1269,(R u71 Z2000 71),Z2784⟩,⟨⟨(R u6 Z642 6),Z4145,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1423,Z2233,Z3052⟩,⟨Z850,(R Z1586 u127 127),Z2362,Z3441⟩,⟨Z1041,Z1786,(R (R Z2590 u113 113) u116 116),Z3800⟩⟩,⟨⟨⟨Z506,Z4085,Z506,Z506⟩,(R Z1345 u59 59),Z2054,(R Z2831 u63 63)⟩,⟨⟨(R u7 Z688 7),Z4162,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1482,Z2257,(R Z3183 u58 58)⟩,⟨(R Z896 u66 66),Z1635,Z2410,Z3568⟩,⟨(R u70 Z1091 70),(R Z1849 u116 116),(R u52 Z2655 52),Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3866,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1100 70),Z1869,(R u52 Z2660 52)⟩,⟨⟨Z516,Z4091,Z516,Z516⟩,(R (R Z1371 u89 89) u123 123),(R u57 Z2070 57),Z2839⟩,⟨⟨(R u7 Z701 7),(R (R Z4167 u63 63) u127 127),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1490,Z2264,Z3304⟩,⟨Z913,(R u1 Z1644 1),Z2421,Z3575⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4024,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1150 71),(R u6 Z1921 6),Z2725⟩,⟨⟨Z567,Z4110,Z567,Z567⟩,Z1388,(R Z2143 u58 58),Z2899⟩,⟨Z749,Z1516,Z2304,Z3331⟩,⟨Z978,Z1710,Z2475,Z3635⟩⟩,⟨⟨⟨Z421,Z4048,Z421,Z421⟩,Z1204,(R u7 Z1965 7),Z2762⟩,⟨⟨Z610,Z4126,Z610,Z610⟩,Z1411,(R (R Z2222 u105 105) u123 123),(R u122 (R u121 Z2973 121) 122)⟩,⟨(R u1 Z798 1),(R Z1559 u63 63),Z2342,Z3388⟩,⟨Z1013,Z1760,(R u57 Z2502 57),Z3722⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4074,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1281,Z2011,Z2790⟩,⟨⟨(R u70 Z664 70),Z4150,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1451,Z2238,(R (R Z3103 u116 116) u123 123)⟩,⟨(R Z866 u2 2),(R Z1612 u64 64),Z2369,Z3473⟩,⟨(R Z1053 u69 69),Z1799,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3875,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1116 7),Z1881,(R u52 Z2664 52)⟩,⟨⟨(R Z525 u67 67),Z4096,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1375,(R u57 Z2078 57),(R Z2854 u127 127)⟩,⟨(R u71 Z714 71),Z1494,Z2269,Z3308⟩,⟨Z928,(R u1 Z1656 1),Z2435,Z3593⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4028,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1156 71),(R u70 Z1938 70),Z2736⟩,⟨⟨Z575,Z4114,Z575,Z575⟩,Z1393,(R u122 Z2162 122),(R Z2906 u116 116)⟩,⟨Z769,Z1522,(R (R Z2323 u105 105) u125 125),Z3341⟩,⟨Z983,Z1722,Z2480,Z3661⟩⟩,⟨⟨⟨Z440,Z4055,Z440,Z440⟩,(R u57 Z1220 57),Z1979,Z2770⟩,⟨⟨Z618,Z4132,Z618,Z618⟩,Z1416,Z2226,(R u122 (R u121 Z2977 121) 122)⟩,⟨Z814,Z1565,Z2348,Z3417⟩,⟨(R Z1025 u5 5),Z1774,Z2541,Z3756⟩⟩,⟨⟨⟨Z490,Z4078,Z490,Z490⟩,(R Z1293 u58 58),Z2038,Z2794⟩,⟨⟨(R u70 Z673 70),Z4154,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1475 u89 89),Z2243,(R u57 Z3122 57)⟩,⟨Z875,Z1618,Z2382,Z3495⟩,⟨(R u6 Z1065 6),Z1826,(R u52 Z2648 52),Z3835⟩⟩⟩,⟨⟨⟨⟨Z187,Z3879,Z187,Z187⟩,(R u7 Z1127 7),Z1889,(R u52 Z2670 52)⟩,⟨⟨Z551,Z4100,Z551,Z551⟩,Z1379,Z2117,Z2859⟩,⟨(R u71 Z723 71),Z1500,Z2275,(R Z3314 u127 127)⟩,⟨Z935,(R u65 Z1679 65),(R Z2460 u64 64),Z3610⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4034,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1186 u8 8),(R u70 Z1946 70),(R Z2750 u125 125)⟩,⟨⟨Z579,Z4118,Z579,Z579⟩,Z1403,(R Z2193 u59 59),(R Z2910 u116 116)⟩,⟨Z777,Z1531,(R (R Z2328 u105 105) u125 125),Z3373⟩,⟨Z994,Z1733,Z2485,Z3707⟩⟩,⟨⟨⟨Z450,Z4061,Z450,Z450⟩,(R u57 Z1229 57),(R u71 Z1994 71),Z2781⟩,⟨⟨(R Z627 u69 69),Z4142,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1420,Z2230,(R u122 (R u121 Z2981 121) 122)⟩,⟨(R (R Z840 u89 89) u113 113),(R Z1582 u127 127),Z2358,Z3434⟩,⟨Z1035,Z1780,(R u52 Z2557 52),Z3762⟩⟩,⟨⟨⟨Z501,Z4082,Z501,Z501⟩,(R u122 Z1315 122),Z2048,Z2805⟩,⟨⟨(R u70 Z679 70),Z4158,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1479 u89 89) u125 125),Z2254,(R (R Z3179 u58 58) u64 64)⟩,⟨Z886,Z1626,Z2389,Z3563⟩,⟨(R u6 Z1077 6),Z1834,(R u52 Z2652 52),Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4019,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1142 71),(R Z1901 u69 69),Z2721⟩,⟨⟨Z556,Z4105,Z556,Z556⟩,Z1384,Z2132,Z2889⟩,⟨(R u71 Z730 71),Z1510,Z2294,Z3320⟩,⟨(R Z945 u67 67),Z1698,Z2469,Z3615⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4042,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1196,(R u70 Z1951 70),Z2754⟩,⟨⟨(R Z601 u5 5),(R (R Z4122 u63 63) u127 127),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1407,(R (R Z2217 u105 105) u123 123),(R u57 Z2925 57)⟩,⟨(R Z786 u72 72),Z1535,Z2335,Z3380⟩,⟨(R Z1001 u116 116),(R Z1745 u66 66),(R u57 Z2493 57),Z3715⟩⟩,⟨⟨⟨Z459,Z4065,Z459,Z459⟩,Z1270,(R u71 Z2002 71),Z2785⟩,⟨⟨(R u6 Z650 6),(R (R Z4146 u63 63) u127 127),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1424,Z2234,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨Z854,Z1587,Z2363,Z3445⟩,⟨Z1043,Z1789,Z2594,Z3803⟩⟩,⟨⟨⟨Z507,Z4086,Z507,Z507⟩,(R Z1346 u59 59),(R Z2059 u72 72),Z2833⟩,⟨⟨(R u7 Z691 7),Z4163,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1485,Z2258,(R (R Z3184 u58 58) u64 64)⟩,⟨(R Z897 u66 66),Z1636,Z2412,Z3569⟩,⟨(R u70 Z1093 70),(R Z1850 u116 116),(R u52 Z2656 52),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3868,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1102 70),(R Z1874 u5 5),(R u52 Z2661 52)⟩,⟨⟨Z519,Z4092,Z519,Z519⟩,(R (R Z1372 u89 89) u123 123),(R u57 Z2072 57),Z2844⟩,⟨(R u7 Z703 7),Z1491,Z2266,Z3305⟩,⟨Z916,(R u1 Z1647 1),(R Z2432 u127 127),Z3579⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4025,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1152 71),(R u6 Z1924 6),Z2726⟩,⟨⟨Z570,Z4111,Z570,Z570⟩,Z1389,(R u122 Z2155 122),Z2900⟩,⟨Z755,Z1517,Z2306,Z3333⟩,⟨Z979,(R Z1716 u2 2),Z2476,Z3641⟩⟩,⟨⟨⟨Z424,Z4049,Z424,Z424⟩,Z1207,(R u7 Z1967 7),Z2764⟩,⟨⟨Z612,Z4129,Z612,Z612⟩,Z1412,Z2223,(R u122 (R u121 Z2974 121) 122)⟩,⟨(R u1 Z802 1),Z1561,Z2343,Z3390⟩,⟨Z1017,Z1763,(R u57 Z2503 57),Z3733⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4075,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1286,Z2025,Z2791⟩,⟨⟨(R u70 Z667 70),Z4151,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1453,Z2239,(R u57 Z3110 57)⟩,⟨(R Z868 u2 2),(R Z1613 u64 64),Z2371,Z3479⟩,⟨(R Z1054 u69 69),Z1800,(R (R Z2643 u113 113) u116 116),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3876,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1118 7),Z1883,(R u52 Z2665 52)⟩,⟨⟨(R Z526 u67 67),Z4097,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1376,(R u57 Z2080 57),(R Z2856 u127 127)⟩,⟨(R u71 Z717 71),Z1496,Z2271,Z3309⟩,⟨Z929,(R u1 Z1659 1),Z2439,Z3596⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4029,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1158,(R u70 Z1940 70),Z2742⟩,⟨⟨Z576,Z4115,Z576,Z576⟩,Z1394,(R Z2165 u105 105),(R Z2907 u116 116)⟩,⟨Z771,Z1523,(R Z2324 u105 105),Z3352⟩,⟨Z985,Z1725,Z2482,Z3666⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4056,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u57 Z1223 57),(R u71 Z1988 71),Z2771⟩,⟨⟨Z619,Z4138,Z619,Z619⟩,Z1417,Z2227,(R u122 (R u121 Z2978 121) 122)⟩,⟨(R u65 Z821 65),Z1566,Z2351,Z3422⟩,⟨(R Z1027 u5 5),Z1775,(R u52 Z2545 52),Z3757⟩⟩,⟨⟨⟨Z493,Z4079,Z493,Z493⟩,(R Z1294 u58 58),Z2042,Z2800⟩,⟨⟨(R u70 Z674 70),Z4155,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1476 u89 89) u125 125),Z2250,(R u57 Z3123 57)⟩,⟨Z876,Z1621,Z2383,Z3517⟩,⟨(R u6 Z1067 6),Z1829,(R u52 Z2649 52),Z3837⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3881,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1129 7),Z1892,Z2700⟩,⟨⟨Z552,(R (R Z4101 u63 63) u127 127),Z552,Z552⟩,Z1380,Z2121,(R u52 Z2871 52)⟩,⟨(R u71 Z726 71),Z1502,Z2276,Z3317⟩,⟨Z937,(R (R Z1687 u105 105) u113 113),(R Z2461 u64 64),Z3611⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4036,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1191,(R u70 Z1947 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z590,Z4119,Z590,Z590⟩,Z1404,(R Z2194 u59 59),(R Z2911 u116 116)⟩,⟨Z778,Z1532,Z2329,Z3375⟩,⟨Z998,(R Z1741 u66 66),Z2486,Z3708⟩⟩,⟨⟨⟨Z451,(R (R Z4062 u63 63) u127 127),Z451,Z451⟩,(R u57 Z1231 57),(R u71 Z1997 71),Z2782⟩,⟨⟨(R Z628 u69 69),Z4143,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1421,Z2231,(R u122 (R u121 Z2982 121) 122)⟩,⟨Z845,(R Z1583 u127 127),Z2359,Z3437⟩,⟨Z1037,Z1783,Z2560,Z3763⟩⟩,⟨⟨⟨Z503,Z4083,Z503,Z503⟩,(R Z1316 u89 89),Z2049,Z2806⟩,⟨⟨Z682,Z4160,Z682,Z682⟩,(R (R Z1480 u89 89) u125 125),Z2255,(R (R Z3180 u58 58) u64 64)⟩,⟨(R Z892 u66 66),Z1628,(R Z2406 u63 63),Z3564⟩,⟨(R u70 Z1086 70),(R Z1846 u116 116),(R u52 Z2653 52),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4020,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1144 71),(R u6 Z1915 6),Z2722⟩,⟨⟨Z557,Z4106,Z557,Z557⟩,Z1385,(R Z2138 u58 58),Z2893⟩,⟨(R u71 Z732 71),Z1511,Z2297,Z3321⟩,⟨(R Z949 u67 67),Z1701,Z2470,Z3619⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4044,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1198,Z1952,Z2755⟩,⟨⟨(R Z602 u5 5),Z4123,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1408,(R (R Z2219 u105 105) u123 123),(R u57 Z2926 57)⟩,⟨(R Z787 u72 72),Z1539,Z2339,Z3382⟩,⟨(R Z1002 u116 116),Z1746,(R u57 Z2496 57),Z3716⟩⟩,⟨⟨⟨Z460,Z4069,Z460,Z460⟩,Z1272,(R u71 Z2003 71),Z2786⟩,⟨⟨(R u6 Z651 6),Z4147,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1425,Z2235,(R u122 Z3090 122)⟩,⟨Z856,Z1590,Z2365,Z3446⟩,⟨Z1045,(R Z1794 u67 67),(R u52 Z2597 52),Z3805⟩⟩,⟨⟨⟨Z510,Z4088,Z510,Z510⟩,Z1353,(R Z2061 u72 72),Z2835⟩,⟨⟨(R u7 Z694 7),(R (R Z4164 u63 63) u127 127),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1486,Z2259,(R u122 Z3197 122)⟩,⟨Z898,Z1637,Z2413,Z3570⟩,⟨(R u70 Z1095 70),(R Z1851 u116 116),(R u52 Z2657 52),Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3873,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1103 70),(R Z1875 u5 5),(R u52 Z2662 52)⟩,⟨⟨(R Z521 u67 67),Z4094,(R Z521 u67 67),(R Z521 u67 67)⟩,(R Z1373 u123 123),(R u57 Z2074 57),Z2845⟩,⟨(R u7 Z704 7),Z1492,Z2267,Z3306⟩,⟨Z925,(R u1 Z1650 1),(R Z2433 u127 127),Z3589⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4026,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1153 71),(R u6 Z1925 6),Z2729⟩,⟨⟨Z571,(R (R Z4112 u63 63) u127 127),Z571,Z571⟩,Z1390,(R u122 Z2160 122),Z2901⟩,⟨Z758,Z1518,Z2311,Z3337⟩,⟨Z980,Z1720,Z2477,Z3642⟩⟩,⟨⟨⟨Z431,Z4050,Z431,Z431⟩,(R Z1210 u72 72),(R u7 Z1971 7),Z2767⟩,⟨⟨Z613,Z4130,Z613,Z613⟩,Z1414,Z2224,(R u122 (R u121 Z2975 121) 122)⟩,⟨(R u1 Z804 1),Z1562,Z2345,Z3412⟩,⟨Z1019,(R Z1769 u3 3),(R u57 Z2505 57),Z3735⟩⟩,⟨⟨⟨Z474,(R (R Z4076 u63 63) u127 127),Z474,Z474⟩,(R Z1291 u58 58),Z2028,Z2792⟩,⟨⟨(R u70 Z668 70),(R (R Z4152 u63 63) u127 127),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1456,Z2240,(R u57 Z3111 57)⟩,⟨Z872,Z1615,Z2380,Z3483⟩,⟨Z1057,Z1803,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3877,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1122 7),Z1884,(R u52 Z2666 52)⟩,⟨⟨Z527,Z4098,Z527,Z527⟩,Z1377,(R u57 Z2081 57),(R Z2857 u127 127)⟩,⟨(R u71 Z720 71),Z1497,Z2272,Z3310⟩,⟨Z931,(R u65 Z1670 65),(R Z2456 u64 64),Z3602⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4030,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1163,(R u70 Z1941 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z577,Z4116,Z577,Z577⟩,Z1395,Z2170,(R Z2908 u116 116)⟩,⟨Z772,Z1529,(R (R Z2325 u105 105) u125 125),Z3353⟩,⟨Z988,Z1730,Z2483,Z3682⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4057,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u57 Z1225 57),(R u71 Z1991 71),Z2776⟩,⟨⟨Z622,(R (R Z4139 u63 63) u127 127),Z622,Z622⟩,Z1418,Z2228,(R u122 (R u121 Z2979 121) 122)⟩,⟨(R u65 Z824 65),Z1571,Z2356,Z3424⟩,⟨Z1032,Z1777,Z2547,Z3759⟩⟩,⟨⟨⟨(R Z495 u3 3),Z4080,(R Z495 u3 3),(R Z495 u3 3)⟩,(R Z1295 u58 58),Z2043,Z2801⟩,⟨⟨(R u70 Z676 70),Z4156,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1477 u89 89) u125 125),Z2251,(R u57 Z3124 57)⟩,⟨Z882,Z1623,Z2384,Z3524⟩,⟨(R u6 Z1073 6),Z1830,(R u52 Z2650 52),Z3840⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4017,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u7 Z1130 7),Z1895,Z2706⟩,⟨⟨Z553,Z4102,Z553,Z553⟩,Z1381,Z2124,Z2887⟩,⟨(R u71 Z727 71),Z1508,Z2283,Z3318⟩,⟨Z939,Z1693,Z2467,Z3613⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4038,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1193,(R u70 Z1949 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z596,Z4120,Z596,Z596⟩,Z1405,Z2201,(R u57 Z2923 57)⟩,⟨Z781,Z1533,Z2330,Z3376⟩,⟨(R Z999 u116 116),(R Z1743 u66 66),Z2487,Z3710⟩⟩,⟨⟨⟨Z453,Z4063,Z453,Z453⟩,(R u57 Z1232 57),(R u71 Z1999 71),Z2783⟩,⟨⟨Z633,Z4144,Z633,Z633⟩,Z1422,Z2232,(R u122 Z2998 122)⟩,⟨Z847,(R Z1585 u127 127),Z2360,Z3439⟩,⟨Z1039,Z1784,(R Z2566 u58 58),Z3776⟩⟩,⟨⟨⟨Z504,Z4084,Z504,Z504⟩,(R Z1344 u59 59),Z2051,Z2819⟩,⟨⟨Z686,(R (R Z4161 u63 63) u127 127),Z686,Z686⟩,Z1481,Z2256,(R (R Z3181 u58 58) u64 64)⟩,⟨(R Z895 u66 66),Z1634,Z2409,Z3566⟩,⟨(R u70 Z1089 70),(R Z1848 u116 116),(R u52 Z2654 52),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4021,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1146 71),(R u6 Z1918 6),Z2723⟩,⟨⟨Z560,Z4107,Z560,Z560⟩,Z1386,(R Z2140 u58 58),Z2894⟩,⟨Z735,Z1512,Z2299,Z3327⟩,⟨(R Z950 u67 67),Z1704,Z2471,Z3620⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4046,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1200,Z1958,Z2758⟩,⟨⟨Z607,Z4124,Z607,Z607⟩,Z1409,(R (R Z2220 u105 105) u123 123),(R u57 Z2928 57)⟩,⟨(R Z789 u72 72),Z1540,Z2340,Z3384⟩,⟨(R Z1003 u116 116),Z1754,(R u57 Z2497 57),Z3718⟩⟩,⟨⟨⟨Z463,Z4070,Z463,Z463⟩,Z1274,(R u71 Z2004 71),Z2787⟩,⟨⟨(R u6 Z653 6),Z4148,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1428,Z2236,(R u122 Z3091 122)⟩,⟨Z860,(R Z1609 u64 64),Z2366,Z3469⟩,⟨Z1048,(R Z1795 u67 67),Z2639,Z3806⟩⟩,⟨⟨⟨Z512,(R (R Z4089 u63 63) u127 127),Z512,Z512⟩,Z1365,(R Z2062 u72 72),Z2836⟩,⟨⟨(R u7 Z695 7),Z4165,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1487,Z2260,Z3200⟩,⟨Z907,Z1638,Z2415,Z3572⟩,⟨(R u70 Z1097 70),Z1852,(R u52 Z2658 52),Z3863⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446676 ok2446676)
