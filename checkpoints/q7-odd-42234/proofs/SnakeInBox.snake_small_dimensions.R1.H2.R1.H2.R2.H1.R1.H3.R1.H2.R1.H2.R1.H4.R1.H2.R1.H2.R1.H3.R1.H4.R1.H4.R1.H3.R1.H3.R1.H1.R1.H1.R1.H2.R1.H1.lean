import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2189536 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3350935) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8560081976655523119240) (lf 16912449632) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8486466154191170060422) (lf 1062977070778040516)) (node (node (lf 1712273) (lf 12080021511) (lf 1712273) (lf 1712273)) (lf 12282388627) (lf 53331750395977) (lf 9150666052579048063144)) (node (node (lf 101715094462601) (lf 100065759117336) (lf 101715094462601) (lf 101715094462601)) (lf 66524816023577) (lf 972895731106496662) (lf 140203907735759)) (node (node (lf 1351717) (lf 119859250413626) (lf 1351717) (lf 1351717)) (lf 105015911309487) (lf 139103053766861) (lf 8523800631))) (node (node (node (lf 1220741) (lf 3350935) (lf 1220741) (lf 1220741)) (node (lf 3288703013) (lf 139653681234026) (lf 3288703013) (lf 3288703013)) (lf 128106595131529) (lf 128108608413863)) (node (node (lf 46731190509587) (lf 786439) (lf 46731190509587) (lf 46731190509587)) (lf 103916265447589) (lf 14430150867) (lf 1071986469458690250)) (node (node (lf 102815008776339) (lf 100066832859176) (lf 102815008776339) (lf 102815008776339)) (lf 1116994424494424216) (lf 53332287332377) (lf 7584211053)) (node (node (lf 6641602578041397330052) (lf 15704342592) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 13356277955) (lf 69825364451415) (lf 8389615675))) (node (node (node (lf 6198790635083801870468) (lf 10201636888) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12819243183) (lf 129207314800843) (lf 66527500754985)) (node (node (lf 7822122132367603810436) (lf 10200743953) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 101717107957927) (lf 4280059004650550493204) (lf 130307900350669)) (node (node (lf 12684861589) (lf 102266661453876) (lf 12684861589) (lf 12684861589)) (lf 846779546229620890) (lf 136903762026649) (lf 958515)) (node (node (lf 127005875314855) (lf 117661971955796) (lf 127005875314855) (lf 127005875314855)) (lf 97926681079912863791333380) (lf 1859683) (lf 4686022498755334094910))) (node (node (node (lf 1433745) (lf 15301910628) (lf 1433745) (lf 1433745)) (lf 1080961229026328720) (lf 15906611405) (lf 132506789404873)) (node (node (lf 118209782161559) (lf 14630920282) (lf 118209782161559) (lf 118209782161559)) (lf 31339772813353) (lf 4353854988144777773126) (lf 9298240007367613317292)) (node (node (lf 8191210140627843104918) (lf 109963377180726) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100905971885) (lf 122610245001371) (lf 8389599349)) (node (node (lf 3837174991453258285064) (lf 136353804124246) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 1630279) (lf 1876069) (lf 8523620417)))) (node (node (node (node (lf 1204359) (lf 3178765) (lf 1204359) (lf 1204359)) (node (lf 102816082665643) (lf 131956697071716) (lf 102816082665643) (lf 102816082665643)) (lf 3837319128084159971396) (lf 1062977070777794724)) (node (node (lf 10403094675) (lf 12482723847) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 132505178595529) (lf 1925227)) (node (node (lf 119309428007061) (lf 116558433779736) (lf 119309428007061) (lf 119309428007061)) (lf 136901614297269) (lf 53332287348821) (lf 131407411994799)) (node (node (lf 29140078370853) (lf 128655343566906) (lf 29140078370853) (lf 29140078370853)) (lf 140200551866527) (lf 1135028616763703500) (lf 2039929))) (node (node (node (lf 188423) (lf 3342673) (lf 188423) (lf 188423)) (node (lf 15906218155) (lf 138555109113976) (lf 15906218155) (lf 15906218155)) (lf 8560226109437932765320) (lf 1071984270166999206)) (node (node (lf 46732801187861) (lf 15435874311) (lf 46732801187861) (lf 46732801187861)) (lf 846777897163571364) (lf 14698602707) (lf 1071985919098699946)) (node (node (lf 837756402579759250) (lf 116559507521576) (lf 837756402579759250) (lf 837756402579759250)) (lf 105016045559979) (lf 66526963769417) (lf 132507192107185)) (node (node (lf 8412526040113757855876) (lf 17046683712) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 13624729795) (lf 140202699612375) (lf 8255266907))) (node (node (node (lf 1286289) (lf 12214902838) (lf 1286289) (lf 1286289)) (lf 16040452267) (lf 1053962173398221003) (lf 62129454227497)) (node (node (lf 1237015) (lf 12080783412) (lf 1237015) (lf 1237015)) (lf 101717107859607) (lf 121510330785941) (lf 139104396091621)) (node (node (lf 1302559) (lf 117659824472116) (lf 1302559) (lf 1302559)) (lf 68723839311931) (lf 1117012018962530456) (lf 974899)) (node (node (lf 127005875364007) (lf 126458065109076) (lf 127005875364007) (lf 127005875364007)) (lf 117111747289283) (lf 6913024067) (lf 17114579134))) (node (node (node (lf 1695879) (lf 16107217008) (lf 1695879) (lf 1695879)) (lf 3959857203) (lf 14027448523) (lf 128108608430249)) (node (node (lf 118209782210711) (lf 15435874321) (lf 118209782210711) (lf 118209782210711)) (lf 35737953558553) (lf 4353854988144777674774) (lf 69826572574823)) (node (node (lf 88521290481808) (lf 12214599734) (lf 88521290481808) (lf 88521290481808)) (lf 1135011022429913244) (lf 990912328639266970) (lf 8389566565)) (node (node (lf 101716168335525) (lf 125358956118106) (lf 101716168335525) (lf 101716168335525)) (lf 113812943986883) (lf 3984965149814424109092) (lf 8389533793)))) (node (node (node (node (lf 1597587) (lf 3211535) (lf 1597587) (lf 1597587)) (node (lf 129205167038635) (lf 128658296356966) (lf 129205167038635) (lf 129205167038635)) (lf 119310502125765) (lf 4058752127208773959718)) (node (node (lf 12013723795) (lf 13422362631) (lf 12013723795) (lf 12013723795)) (lf 4279896855820162596884) (lf 1080978823225868432) (lf 131407546245291)) (node (node (lf 7969822186296669536392) (lf 125354526933016) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101716973658265) (lf 53332287348809) (lf 140203773452463)) (node (node (lf 95119098552483) (lf 139650460008506) (lf 95119098552483) (lf 95119098552483)) (lf 1144019321196298414) (lf 1135028616360984732) (lf 16712007864))) (node (node (node (lf 1237127) (lf 3285391) (lf 1237127) (lf 1237127)) (lf 12684992677) (lf 1663051) (lf 1908841)) (node (node (lf 99516339626131) (lf 16107044871) (lf 99516339626131) (lf 99516339626131)) (lf 846777897163456660) (lf 14698569875) (lf 68726792478821)) (node (node (lf 4093878293) (lf 125355600674856) (lf 4093878293) (lf 4093878293)) (lf 103916399583387) (lf 119311441764553) (lf 8892402629997261095088)) (node (node (lf 56628003282983) (lf 13422559304) (lf 56628003282983) (lf 56628003282983)) (lf 15235375299) (lf 140202699579599) (lf 4612235521360850026556))) (node (node (node (lf 1417349) (lf 13422362629) (lf 1417349) (lf 1417349)) (lf 8781505959783715651750) (lf 13758980293) (lf 62129453998121)) (node (node (lf 47832447000599) (lf 524305) (lf 47832447000599) (lf 47832447000599)) (lf 105015642742935) (lf 121510330671253) (lf 139104396091565)) (node (node (lf 12819112095) (lf 126455917625396) (lf 12819112095) (lf 12819112095)) (lf 35738221977629) (lf 52233044189267) (lf 811091)) (node (node (lf 8486322024707295297670) (lf 138552693194836) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 125907840344261) (lf 15369789635) (lf 8523849841))) (node (node (node (lf 927837191354318982) (lf 16912523388) (lf 927837191354318982) (lf 927837191354318982)) (lf 3959840803) (lf 13893198023) (lf 136904835899593)) (node (node (lf 7896026205551489900678) (lf 16107315312) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 35737953542185) (lf 119311441748119) (lf 61030076833839)) (node (node (lf 12013838499) (lf 131953610063926) (lf 12013838499) (lf 12013838499)) (lf 35738356244535) (lf 68725987057755) (lf 7852564533)) (node (node (lf 128104984289447) (lf 136354072559706) (lf 128104984289447) (lf 128104984289447)) (lf 127007486189767) (lf 130307766132963) (lf 8121098305)))) (node (node (node (node (lf 172037) (lf 3211543) (lf 172037) (lf 172037)) (node (lf 129205167022243) (lf 139653412798566) (lf 129205167022243) (lf 129205167022243)) (lf 119311039013061) (lf 131407277777123)) (node (node (lf 7748434236364146507923) (lf 14362001415) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101716973740197) (lf 5704933443) (lf 131407411962059)) (node (node (lf 32437539397651) (lf 136349643374616) (lf 32437539397651) (lf 32437539397651)) (lf 833265998702641304) (lf 48934106505241) (lf 9372026984762365821102)) (node (node (lf 125905692565667) (lf 14630469696) (lf 125905692565667) (lf 125905692565667)) (lf 9371806279240076607646) (lf 53332690001999) (lf 136904768684216))) (node (node (node (lf 40134926082057) (lf 1106053) (lf 40134926082057) (lf 40134926082057)) (lf 1433647) (lf 129206375243971) (lf 57731273498665)) (node (node (lf 117108525703317) (lf 16912449543) (lf 117108525703317) (lf 117108525703317)) (lf 4353710855362368126998) (lf 4280059004650550607940) (lf 139104396091627)) (node (node (lf 14832345243) (lf 136350717116456) (lf 14832345243) (lf 14832345243)) (lf 102816351084699) (lf 119311441666201) (lf 974965)) (node (node (lf 100616656707747) (lf 131954818023496) (lf 100616656707747) (lf 100616656707747)) (lf 55531042021443) (lf 1144036915530088606) (lf 16980345020))) (node (node (node (lf 1679533) (lf 14362386518) (lf 1679533) (lf 1679533)) (lf 132503030849709) (lf 14832771277) (lf 136904835916005)) (node (node (lf 100615582834835) (lf 14227767313) (lf 100615582834835) (lf 100615582834835)) (lf 855785096552431766) (lf 990909030104334484) (lf 9298240007368016167084)) (node (node (lf 14966579355) (lf 138550545711156) (lf 14966579355) (lf 14966579355)) (lf 103916399665309) (lf 121510733439179) (lf 1859795)) (node (node (lf 57727112241189) (lf 125358687682646) (lf 57727112241189) (lf 57727112241189)) (lf 8412634141899923931268) (lf 15504007331) (lf 8523817057))) (node (node (node (lf 663569) (lf 10200743943) (lf 663569) (lf 663569)) (lf 12148170915) (lf 16040714439) (lf 136905372803241)) (node (node (lf 3246879172297385738248) (lf 16912621692) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 66524279119913) (lf 122609976631447) (lf 132507192090799)) (node (node (lf 15235080355) (lf 12482773050) (lf 15235080355) (lf 15235080355)) (lf 69823350956087) (lf 53332555767837) (lf 8121147479)) (node (node (lf 128105521160357) (lf 15435874400) (lf 128105521160357) (lf 128105521160357)) (lf 127008023044291) (lf 130307497681061) (lf 3187075))))) (node (node (node (node (node (lf 1204357) (lf 3211529) (lf 1204357) (lf 1204357)) (node (lf 8560118005452542083208) (lf 17046683744) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8486466157489704943750) (lf 1062977070778040484)) (node (node (lf 1204243) (lf 12080701492) (lf 1204243) (lf 1204243)) (lf 12550824099) (lf 62128917192777) (lf 8855486620552901755048)) (node (node (lf 119309428007063) (lf 102264782405656) (lf 119309428007063) (lf 119309428007063)) (lf 66524279021593) (lf 999917878962077846) (lf 140203907735727)) (node (node (lf 29139809902627) (lf 12483035194) (lf 29139809902627) (lf 29139809902627)) (lf 105015911309471) (lf 139103053766813) (lf 7986798679))) (node (node (node (lf 1351813) (lf 3178821) (lf 1351813) (lf 1351813)) (node (lf 11879686315) (lf 136355548954736) (lf 11879686315) (lf 11879686315)) (lf 119311039013001) (lf 131407143526599)) (node (node (lf 46732801122323) (lf 1106016) (lf 46732801122323) (lf 46732801122323)) (lf 103916265447573) (lf 14698586323) (lf 1071986469458690218)) (node (node (lf 120407194820755) (lf 102265856147496) (lf 120407194820755) (lf 120407194820755)) (lf 1531963) (lf 66526426865737) (lf 7584210993)) (node (node (lf 8412490009117514285188) (lf 16107044928) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 13624713411) (lf 69825364418591) (lf 8523833451))) (node (node (node (lf 7379382255801213173892) (lf 11274616837) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040468655) (lf 129207314768067) (lf 57731273269289)) (node (node (lf 7822230218758660702340) (lf 10201735192) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 101717107957911) (lf 119311307530437) (lf 130307900350637)) (node (node (lf 14832345237) (lf 12080119860) (lf 14832345237) (lf 14832345237)) (lf 855786745484361882) (lf 136903761928345) (lf 1007735)) (node (node (lf 100617059360931) (lf 119860995244116) (lf 100617059360931) (lf 100617059360931)) (lf 112713432342723) (lf 6913040483) (lf 140203773386943))) (node (node (node (lf 1695889) (lf 15436128358) (lf 1695889) (lf 1695889)) (lf 1080961229026295952) (lf 8707854109071898132676) (lf 132506789404841)) (node (node (lf 100615985488019) (lf 786449) (lf 100615985488019) (lf 100615985488019)) (lf 31339772813337) (lf 3468384250458863616022) (lf 1957999)) (node (node (lf 53330676293657) (lf 116560447045686) (lf 53330676293657) (lf 53330676293657)) (lf 139100905971869) (lf 999920078253867210) (lf 8121131109)) (node (node (lf 3837174995301750325256) (lf 138552827412566) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 56630687899719) (lf 57731139018789) (lf 8389599345)))) (node (node (node (node (lf 1335431) (lf 3195149) (lf 1335431) (lf 1335431)) (node (lf 129204361732267) (lf 136354743648356) (lf 129204361732267) (lf 129204361732267)) (lf 3837319124235667931144) (lf 1892455)) (node (node (lf 12013707411) (lf 12483354682) (lf 12013707411) (lf 12013707411)) (lf 2213861519564692815892) (lf 132505178579145) (lf 4501501009324950700106)) (node (node (lf 6789122479188201341064) (lf 117657945423896) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107875993) (lf 48934106603593) (lf 140203773485263)) (node (node (lf 55528357437477) (lf 131953878499386) (lf 55528357437477) (lf 55528357437477)) (lf 140200551833775) (lf 995415378645057692) (lf 4464643554372395663416))) (node (node (node (lf 319495) (lf 3162463) (lf 319495) (lf 319495)) (node (lf 11879686309) (lf 139654620758136) (lf 11879686309) (lf 11879686309)) (lf 8560262138234951729288) (lf 1044962122311188646)) (node (node (lf 83418980732527781374738436) (lf 15436144742) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 846777897163571348) (lf 14430134467) (lf 1941613)) (node (node (lf 981871590655615122) (lf 117659019165736) (lf 981871590655615122) (lf 981871590655615122)) (lf 105016045559963) (lf 53332287234073) (lf 132507057856721)) (node (node (lf 1368103) (lf 116561655005256) (lf 1368103) (lf 1368103)) (lf 14161600707) (lf 122610245099679) (lf 8255266875))) (node (node (node (lf 1417361) (lf 12483338298) (lf 1417361) (lf 1417361)) (lf 12819226791) (lf 5436448837) (lf 66527500738633)) (node (node (lf 47830433718291) (lf 12214255633) (lf 47830433718291) (lf 47830433718291)) (lf 105015642841255) (lf 121510599237829) (lf 132507057823949)) (node (node (lf 6375612447) (lf 119858847760436) (lf 6375612447) (lf 6375612447)) (lf 68723570860085) (lf 1117012018962432152) (lf 1007715)) (node (node (lf 6715398561535624495238) (lf 128657088397396) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 125907840311491) (lf 6913024035) (lf 140203706269886))) (node (node (node (lf 1433759) (lf 16643981317) (lf 1433759) (lf 1433759)) (lf 3557187619) (lf 14027448519) (lf 136905372803301)) (node (node (lf 6715326495144419672198) (lf 15436226662) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 66524816023607) (lf 4353854987594686316566) (lf 62129856897071)) (node (node (lf 88521156264080) (lf 125356540198966) (lf 88521156264080) (lf 88521156264080)) (lf 1135011022429847708) (lf 999919527894007962) (lf 8389566549)) (node (node (lf 92919941079177) (lf 126458467762266) (lf 92919941079177) (lf 92919941079177)) (lf 118210990497987) (lf 4280113054993776934948) (lf 8389533761)))) (node (node (node (node (lf 1597603) (lf 3244303) (lf 1597603) (lf 1597603)) (node (lf 102816082649251) (lf 131956831289446) (lf 102816082649251) (lf 102816082649251)) (lf 128106595147973) (lf 4353900032388126785574)) (node (node (lf 14161207443) (lf 13422878792) (lf 14161207443) (lf 14161207443)) (lf 4279914870218672078868) (lf 1728595) (lf 130307900334283)) (node (node (lf 7969822190145161576584) (lf 126454038577176) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614280873) (lf 66526963769431) (lf 9372026984762366017742)) (node (node (lf 99517145063587) (lf 13422362688) (lf 99517145063587) (lf 99517145063587)) (lf 1144019321196298398) (lf 1826911) (lf 16711876792))) (node (node (node (lf 1368199) (lf 3252619) (lf 1368199) (lf 1368199)) (lf 15906218149) (lf 120410416455883) (lf 62129454243941)) (node (node (lf 117108525670547) (lf 16107233392) (lf 117108525670547) (lf 117108525670547)) (lf 1499191) (lf 8043744303020015894674) (lf 68727060930661)) (node (node (lf 10805813403) (lf 126455112319016) (lf 10805813403) (lf 10805813403)) (lf 105015911276715) (lf 136903762043093) (lf 1085498367919390896)) (node (node (lf 56628540153895) (lf 125357748158536) (lf 56628540153895) (lf 56628540153895)) (lf 8338874188302428700867) (lf 140202699579551) (lf 139104127525053))) (node (node (node (lf 1679493) (lf 13422862408) (lf 1679493) (lf 1679493)) (lf 1450033) (lf 14832738507) (lf 66527500509225)) (node (node (lf 47832446984211) (lf 1187904) (lf 47832446984211) (lf 47832446984211)) (lf 855785096552530086) (lf 990910679573217476) (lf 139104127590605)) (node (node (lf 14966595743) (lf 128654940913716) (lf 14966595743) (lf 14966595743)) (lf 68723839311925) (lf 122610379350227) (lf 811059)) (node (node (lf 1384489) (lf 139652204838996) (lf 1384489) (lf 1384489)) (lf 125908377215173) (lf 15369789603) (lf 8523849825))) (node (node (node (lf 1187857) (lf 17046741118) (lf 1187857) (lf 1187857)) (lf 3959840787) (lf 14966972619) (lf 136904835899561)) (node (node (lf 7896026205551422750854) (lf 16643981329) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 35737953542169) (lf 122610110881991) (lf 132507192090855)) (node (node (lf 15235063971) (lf 136351656640566) (lf 15235063971) (lf 15235063971)) (lf 69823350956091) (lf 68725718605909) (lf 7852433461)) (node (node (lf 101716168335497) (lf 138553095848026) (lf 101716168335497) (lf 101716168335497)) (lf 127008023060679) (lf 128108474425541) (lf 8120967233)))) (node (node (node (node (lf 303109) (lf 3227927) (lf 303109) (lf 303109)) (node (lf 837765199746654370) (lf 131957099724906) (lf 837765199746654370) (lf 837765199746654370)) (lf 128107132035269) (lf 128108608643271)) (node (node (lf 1220629) (lf 14362402902) (lf 1220629) (lf 1220629)) (lf 101716973740181) (lf 5704933395) (lf 131407411962027)) (node (node (lf 87421711769747) (lf 138548666662936) (lf 87421711769747) (lf 87421711769747)) (lf 1116994424628740264) (lf 66526426882073) (lf 9372026984762097385646)) (node (node (lf 125906229436579) (lf 786496) (lf 125906229436579) (lf 125906229436579)) (lf 2398355985748246003744) (lf 69825498701911) (lf 8523849851))) (node (node (node (lf 79791760533807327459983364) (lf 1187845) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3288719399) (lf 129207314784459) (lf 62129454243913)) (node (node (lf 117110136316053) (lf 16912539772) (lf 117110136316053) (lf 117110136316053)) (lf 4353683833214512447510) (lf 3394597273064513765396) (lf 132507057873101)) (node (node (lf 10805813397) (lf 138549740404776) (lf 10805813397) (lf 10805813397)) (lf 855787295844221098) (lf 136903762043033) (lf 1007733)) (node (node (lf 127004935774371) (lf 136352864600136) (lf 127004935774371) (lf 127004935774371)) (lf 55531042054213) (lf 1144036915530023070) (lf 139104060407996))) (node (node (node (lf 918828892453732484) (lf 14630821978) (lf 918828892453732484) (lf 918828892453732484)) (lf 132503030849705) (lf 15906513101) (lf 128108608659657)) (node (node (lf 118207768879251) (lf 14228267092) (lf 118207768879251) (lf 118207768879251)) (lf 855784546461073558) (lf 990910679573102740) (lf 8855504637150434525356)) (node (node (lf 12819095703) (lf 139650057355316) (lf 12819095703) (lf 12819095703)) (lf 139100906021045) (lf 121510733373595) (lf 1859763)) (node (node (lf 26940786647049) (lf 126458199326806) (lf 26940786647049) (lf 26940786647049)) (lf 8412670170696942895236) (lf 15772442819) (lf 8523817025))) (node (node (node (lf 1187977) (lf 10201653272) (lf 1187977) (lf 1187977)) (lf 12148170899) (lf 16040845519) (lf 132506789159081)) (node (node (lf 3246879176145877778440) (lf 17046839422) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 66524279119897) (lf 122609976533143) (lf 140203907735783)) (node (node (lf 12013887651) (lf 109963645616186) (lf 12013887651) (lf 12013887651)) (lf 34638576148527) (lf 121510733455565) (lf 8121147447)) (node (node (lf 101716705222793) (lf 15704342624) (lf 101716705222793) (lf 101716705222793)) (lf 127008023109831) (lf 130307766132933) (lf 3195139))))) (node (node (node (node (node (lf 1335429) (lf 3227913) (lf 1335429) (lf 1335429)) (node (lf 8560118009301034123400) (lf 126459138850916) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1646665) (lf 1044961022799544484)) (node (node (lf 3025491222364862709779) (lf 12214255623) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12550824083) (lf 101553901350691461298487312) (lf 9150634525732254580904)) (node (node (lf 101715094446217) (lf 10201071640) (lf 101715094446217) (lf 101715094446217)) (lf 101717107974313) (lf 999917328870719638) (lf 140203773485287)) (node (node (lf 55528088969251) (lf 125356808634426) (lf 55528088969251) (lf 55528088969251)) (lf 140200551866551) (lf 139103053717709) (lf 7986798647))) (node (node (node (lf 1613957) (lf 3293509) (lf 1613957) (lf 1613957)) (node (lf 11611234469) (lf 138554572243056) (lf 11611234469) (lf 11611234469)) (lf 8560262142083443769540) (lf 131407143297191)) (node (node (lf 46731190542357) (lf 15301640199) (lf 46731190542357) (lf 46731190542357)) (lf 101716973625493) (lf 14295916739) (lf 1071986469458493610)) (node (node (lf 120409073901723) (lf 11274813480) (lf 120409073901723) (lf 120409073901723)) (lf 4501284810151336230938) (lf 48933972287513) (lf 132507192107241)) (node (node (lf 8412526037914533249156) (lf 16643981376) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 14161584323) (lf 105785658228184424664121374) (lf 8523833435))) (node (node (node (lf 7379454313395251101828) (lf 11275378728) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11745452199) (lf 981897982156300482) (lf 66528037642341)) (node (node (lf 7822230220957683957892) (lf 11274616849) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 105015777091751) (lf 119311307530389) (lf 139104127639757)) (node (node (lf 14832607389) (lf 109963242962996) (lf 14832607389) (lf 14832607389)) (lf 1548349) (lf 1117012018962530504) (lf 974947)) (node (node (lf 127005338427555) (lf 14227865684) (lf 127005338427555) (lf 127005338427555)) (lf 117111478853827) (lf 7181475939) (lf 17114710238))) (node (node (node (lf 1302663) (lf 15704563818) (lf 1302663) (lf 1302663)) (lf 1466419) (lf 1695823) (lf 136904835915977)) (node (node (lf 118208171532435) (lf 1187936) (lf 118208171532435) (lf 118208171532435)) (lf 66524279136309) (lf 4353854988144777773078) (lf 62129856929895)) (node (node (lf 88521357631641) (lf 117659958689846) (lf 88521357631641) (lf 88521357631641)) (lf 851282596235411612) (lf 999920078253867162) (lf 8121131093)) (node (node (lf 3837174995301750308872) (lf 139652339056726) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 56630687883331) (lf 4280131071041755430980) (lf 8389599329)))) (node (node (node (node (lf 1597575) (lf 3244301) (lf 1597575) (lf 1597575)) (node (lf 102815948431523) (lf 138553766936676) (lf 102815948431523) (lf 102815948431523)) (lf 3837319128084159971336) (lf 4353927054535982596166)) (node (node (lf 14161191059) (lf 524295) (lf 14161191059) (lf 14161191059)) (lf 4279914871868140961828) (lf 941365585509941392) (lf 131407546245347)) (node (node (lf 7969714099905612644488) (lf 119856968712216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614297257) (lf 66526426882133) (lf 140203773485231)) (node (node (lf 55528894308389) (lf 136351925076026) (lf 55528894308389) (lf 55528894308389)) (lf 140200551833759) (lf 1135028616763703452) (lf 136904835801273))) (node (node (node (lf 581639) (lf 3318163) (lf 581639) (lf 581639)) (node (lf 12685025453) (lf 139654889193596) (lf 12685025453) (lf 12685025453)) (lf 8560262142083443769480) (lf 1071984270166769830)) (node (node (lf 99516071190675) (lf 15704342535) (lf 99516071190675) (lf 99516071190675)) (lf 828761849185206420) (lf 14430134419) (lf 62129722712165)) (node (node (lf 981886983952629915) (lf 119858042454056) (lf 981886983952629915) (lf 981886983952629915)) (lf 103916399648939) (lf 66526963769369) (lf 1085498367919587536)) (node (node (lf 56627600613411) (lf 117661166649416) (lf 56627600613411) (lf 56627600613411)) (lf 15235342531) (lf 140202699612367) (lf 8255135803))) (node (node (node (lf 1679505) (lf 524293) (lf 1679505) (lf 1679505)) (lf 16040452263) (lf 7315497029) (lf 66527500738601)) (node (node (lf 30238650343447) (lf 12215001142) (lf 30238650343447) (lf 30238650343447)) (lf 105015642841239) (lf 121510599237781) (lf 132507057823917)) (node (node (lf 6375596055) (lf 12080382004) (lf 6375596055) (lf 6375596055)) (lf 68723570860077) (lf 1117012018828214424) (lf 1007699)) (node (node (lf 8486285992611741450374) (lf 131955623329876) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 125908377182403) (lf 15504023779) (lf 140203706269886))) (node (node (node (lf 1695903) (lf 16644087928) (lf 1695903) (lf 1695903)) (lf 3557187603) (lf 14966989007) (lf 132506789388489)) (node (node (lf 7895918115861830975622) (lf 15704662122) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 31339772715033) (lf 122610110882003) (lf 69826438324327)) (node (node (lf 11208532131) (lf 126456051843126) (lf 11208532131) (lf 11208532131)) (lf 1135011022027194524) (lf 1810525) (lf 8389566517)) (node (node (lf 128104447402149) (lf 128657491050586) (lf 128104447402149) (lf 128104447402149)) (lf 127007083520195) (lf 4280131069392286416932) (lf 8389402689)))) (node (node (node (node (lf 873787397950718084) (lf 3326223) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 129204361715875) (lf 136354877866086) (lf 129204361715875) (lf 129204361715875)) (lf 119311039013063) (lf 4353927054535982366758)) (node (node (lf 12013756563) (lf 14227767303) (lf 12013756563) (lf 12013756563)) (lf 4279914871868140847124) (lf 5839167571) (lf 130307900334251)) (node (node (lf 7969822190145161560200) (lf 128653061865496) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614280857) (lf 53332287348761) (lf 9372026984762366017710)) (node (node (lf 125905424130211) (lf 14227767360) (lf 125905424130211) (lf 125905424130211)) (lf 1144019321196232862) (lf 53332690034775) (lf 136904768684216))) (node (node (node (lf 1630343) (lf 3187075) (lf 1630343) (lf 1630343)) (lf 15906349229) (lf 129206509478091) (lf 66527500755045)) (node (node (lf 117110136283283) (lf 16643981319) (lf 117110136283283) (lf 117110136283283)) (lf 2287648496959042666518) (lf 1744981) (lf 62129722662957)) (node (node (lf 10537361557) (lf 128654135607336) (lf 10537361557) (lf 10537361557)) (lf 105015911276699) (lf 119311441764505) (lf 1085498367650955440)) (node (node (lf 56628540137507) (lf 126457259802696) (lf 56628540137507) (lf 56628540137507)) (lf 1613893) (lf 1144036915530088654) (lf 16980476124))) (node (node (node (lf 1417373) (lf 14227767301) (lf 1417373) (lf 1417373)) (lf 62126769446953) (lf 15906480331) (lf 108807751488355205353373736)) (node (node (lf 47832447049751) (lf 13422362641) (lf 47832447049751) (lf 47832447049751)) (lf 855785096552530070) (lf 990910679573217428) (lf 139104127590573)) (node (node (lf 10671579287) (lf 131953475846196) (lf 10671579287) (lf 10671579287)) (lf 68723570810925) (lf 122610379350219) (lf 679987)) (node (node (lf 26940786663461) (lf 119861129461846) (lf 26940786663461) (lf 26940786663461)) (lf 125908377247941) (lf 15772475619) (lf 8523849793))) (node (node (node (lf 139273) (lf 1187847) (lf 139273) (lf 139273)) (lf 12282405043) (lf 16040714443) (lf 128108474212521)) (node (node (lf 1253401) (lf 16644186232) (lf 1253401) (lf 1253401)) (lf 66524816023605) (lf 122610110881943) (lf 140203907735787)) (node (node (lf 11476983971) (lf 138550679928886) (lf 11476983971) (lf 11476983971)) (lf 35738356211759) (lf 53332555767885) (lf 8523817079)) (node (node (lf 128105521160359) (lf 139652607492186) (lf 128105521160359) (lf 128105521160359)) (lf 118211393151171) (lf 128108474425509) (lf 7584096321)))) (node (node (node (node (lf 565253) (lf 3178801) (lf 565253) (lf 565253)) (node (lf 1053937981860438178) (lf 136355146301546) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 128107668906181) (lf 131407277777095)) (node (node (lf 29138736029715) (lf 14630469639) (lf 29138736029715) (lf 29138736029715)) (lf 103915996995749) (lf 6107619411) (lf 131407411765419)) (node (node (lf 102814874558611) (lf 139648178307096) (lf 102814874558611) (lf 102814874558611)) (lf 1116994424628740248) (lf 53332287332425) (lf 9372022478413690945710)) (node (node (lf 125906229469349) (lf 15301640256) (lf 125906229469349) (lf 125906229469349)) (lf 1597507) (lf 53332690001951) (lf 8389615723))) (node (node (node (lf 79791760605864921497911300) (lf 1187973) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11879702699) (lf 120410416439491) (lf 62129454243881)) (node (node (lf 117110136348821) (lf 17046683655) (lf 117110136348821) (lf 117110136348821)) (lf 4353710855362368028694) (lf 4280059004650550607892) (lf 132507057873069)) (node (node (lf 12684894365) (lf 139649252048936) (lf 12684894365) (lf 12684894365)) (lf 855787295844221082) (lf 136903762026697) (lf 958563)) (node (node (lf 100617059377319) (lf 138551887888456) (lf 100617059377319) (lf 100617059377319)) (lf 55531042086981) (lf 1144036915261587614) (lf 139104060407996))) (node (node (node (lf 9961593105864873607174) (lf 786437) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030833321) (lf 14832738501) (lf 128108608659625)) (node (node (lf 100615985504407) (lf 14362001425) (lf 100615985504407) (lf 100615985504407)) (lf 1515577) (lf 1761367) (lf 9298240007368015970476)) (node (node (lf 14966579351) (lf 102266795671606) (lf 14966579351) (lf 14966579351)) (lf 139100906021037) (lf 122610245066955) (lf 1728691)) (node (node (lf 57727112224777) (lf 128657222615126) (lf 57727112224777) (lf 57727112224777)) (lf 8412670172895966150788) (lf 15772442787) (lf 8523751521))) (node (node (node (lf 1319057) (lf 11274616839) (lf 1319057) (lf 1319057)) (lf 12550856883) (lf 8781650092566125297862) (lf 136904835670185)) (node (node (lf 3246879176145877762056) (lf 92369177608216) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 35737953443865) (lf 999917878962176198) (lf 132507192058063)) (node (node (lf 15235113123) (lf 116560715481146) (lf 15235113123) (lf 15235113123)) (lf 69823216705591) (lf 139103053766869) (lf 8523800679)) (node (node (lf 6789194545579406164104) (lf 16107044960) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 7896134315035445444742) (lf 130307766132901) (lf 3219847))))) (node (node (node (node (node (lf 1597573) (lf 3260681) (lf 1597573) (lf 1597573)) (node (lf 8560118009301034107016) (lf 128658162139236) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 57729259987013) (lf 1062975421309026468)) (node (node (lf 10134659219) (lf 12214919222) (lf 10134659219) (lf 10134659219)) (lf 6863008549520194945170) (lf 114912858317001) (lf 9150666052579047833768)) (node (node (lf 119307280490633) (lf 109961363914776) (lf 119307280490633) (lf 119307280490633)) (lf 101717107974297) (lf 1777753) (lf 131407411994831)) (node (node (lf 55528894275619) (lf 126456320278586) (lf 55528894275619) (lf 55528894275619)) (lf 140200551866543) (lf 139103053717661) (lf 7986667575))) (node (node (node (lf 73735) (lf 3342661) (lf 73735) (lf 73735)) (node (lf 12684992683) (lf 139654083887216) (lf 12684992683) (lf 12684992683)) (lf 7969930299079227113608) (lf 1071984270166999238)) (node (node (lf 46732801155093) (lf 15301927012) (lf 46732801155093) (lf 46732801155093)) (lf 103915996881045) (lf 14295916691) (lf 1062978719843958954)) (node (node (lf 120409073868947) (lf 109962437656616) (lf 120409073868947) (lf 120409073868947)) (lf 105016045559987) (lf 66526426865689) (lf 132507192107217)) (node (node (lf 8412526040113556504708) (lf 16912449600) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 15235326147) (lf 122610245099727) (lf 8523833403))) (node (node (node (lf 9887797121271134814212) (lf 12080685108) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12819226795) (lf 1053955576194228418) (lf 62129454227529)) (node (node (lf 7822230220957885309060) (lf 11275477032) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 105015777091735) (lf 121510330785989) (lf 139104127639725)) (node (node (lf 8117414157133615939732) (lf 116560312827956) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738222026805) (lf 977398781112287384) (lf 974931)) (node (node (lf 127005875298467) (lf 125358553464916) (lf 127005875298467) (lf 127005875298467)) (lf 125907571876035) (lf 7181492323) (lf 17114710206))) (node (node (node (lf 1433735) (lf 16107044869) (lf 1433735) (lf 1433735)) (lf 3691421747) (lf 7449862223) (lf 136904835915945)) (node (node (lf 118209782145171) (lf 15302008932) (lf 118209782145171) (lf 118209782145171)) (lf 35737953558569) (lf 4353827965996922093590) (lf 69826572574827)) (node (node (lf 88521290514576) (lf 119858981978166) (lf 88521290514576) (lf 88521290514576)) (lf 1135011022429913260) (lf 999920078253801626) (lf 8121131061)) (node (node (lf 97318121824421) (lf 14630518874) (lf 97318121824421) (lf 97318121824421)) (lf 56630687948871) (lf 4280131071041755430948) (lf 8389599297)))) (node (node (node (node (lf 1335443) (lf 3162383) (lf 1335443) (lf 1335443)) (node (lf 129204227498147) (lf 139653278580836) (lf 129204227498147) (lf 129204227498147)) (lf 3837319128084159954952) (lf 4353927054535982596134)) (node (node (lf 10403111059) (lf 1105984) (lf 10403111059) (lf 10403111059)) (lf 4279914871868140961812) (lf 1080978823360118928) (lf 131407546245323)) (node (node (lf 7969822190145161576596) (lf 10201333784) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614297241) (lf 48934106603545) (lf 140203773452495)) (node (node (lf 55528894341157) (lf 138550948364346) (lf 55528894341157) (lf 55528894341157)) (lf 860289795624386718) (lf 1135028616763637916) (lf 16712007896))) (node (node (node (lf 1122439) (lf 3309929) (lf 1122439) (lf 1122439)) (lf 15906250925) (lf 8560262142083443753096) (lf 1071983720075411622)) (node (node (lf 117108257235091) (lf 15704580202) (lf 117108257235091) (lf 117108257235091)) (lf 846776247694688404) (lf 14698569923) (lf 68727060930667)) (node (node (lf 981886983818403986) (lf 11275075624) (lf 981886983818403986) (lf 981886983818403986)) (lf 103916399648923) (lf 66526426767385) (lf 1085498367919587504)) (node (node (lf 30239724216359) (lf 119860189937736) (lf 30239724216359) (lf 30239724216359)) (lf 14161633475) (lf 140202699612319) (lf 2072701))) (node (node (node (lf 1286277) (lf 1089600) (lf 1286277) (lf 1286277)) (lf 16040583343) (lf 14027432139) (lf 57731139051561)) (node (node (lf 47830836387863) (lf 12483436602) (lf 47830836387863) (lf 47830836387863)) (lf 100617327796375) (lf 119311307415701) (lf 139104396091597)) (node (node (lf 10805829783) (lf 125356405981236) (lf 10805829783) (lf 10805829783)) (lf 35738221977645) (lf 1794139) (lf 1007667)) (node (node (lf 8486322024707362447494) (lf 136353669906516) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 117111747322053) (lf 15772459235) (lf 8523849849))) (node (node (node (lf 1695919) (lf 16912449541) (lf 1695919) (lf 1695919)) (lf 3959873587) (lf 16040730831) (lf 132506789388457)) (node (node (lf 7896026202252887867526) (lf 16107044881) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 66524279136297) (lf 119311441748167) (lf 61030076833871)) (node (node (lf 11476967587) (lf 128655075131446) (lf 11476967587) (lf 11476967587)) (lf 1564735) (lf 53332555817045) (lf 7852564565)) (node (node (lf 101716705222823) (lf 131956025983066) (lf 101716705222823) (lf 101716705222823)) (lf 118211393167559) (lf 4280131071041755185188) (lf 8121098337)))) (node (node (node (node (lf 73733) (lf 3277077) (lf 73733) (lf 73733)) (node (lf 129205167055019) (lf 138553901154406) (lf 129205167055019) (lf 129205167055019)) (lf 128107668906183) (lf 4353927053985891008550)) (node (node (lf 14161240211) (lf 14228185172) (lf 14161240211) (lf 14161240211)) (lf 103916265447603) (lf 6107603027) (lf 130307900137643)) (node (node (lf 1269787) (lf 131951596797976) (lf 1269787) (lf 1269787)) (lf 136901614182553) (lf 66526426882121) (lf 8855513644349823500462)) (node (node (lf 99517413499043) (lf 14362001472) (lf 99517413499043) (lf 99517413499043)) (lf 1144019320927797406) (lf 69825498701915) (lf 136904768684216))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (lf 8707709976289488486564) (lf 120410282221763) (lf 57731273498697)) (node (node (lf 99516339658901) (lf 16644104312) (lf 99516339658901) (lf 99516339658901)) (lf 4353710855362368127014) (lf 51132995510293) (lf 132507057873125)) (node (node (lf 12684861595) (lf 131952670539816) (lf 12684861595) (lf 12684861595)) (lf 105015911211163) (lf 136903762043081) (lf 1085497268139327664)) (node (node (lf 56628540203047) (lf 128656283091016) (lf 56628540203047) (lf 56628540203047)) (lf 46734143692867) (lf 1004422578034032798) (lf 16980476092))) (node (node (node (lf 1679517) (lf 14228168788) (lf 1679517) (lf 1679517)) (lf 91882494649641645491191824) (lf 14027432133) (lf 132506789404901)) (node (node (lf 84022336846697872777953286) (lf 13422960712) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 828762948696850582) (lf 972894631594852500) (lf 9298240007368016167116)) (node (node (lf 12819095707) (lf 136351522422836) (lf 12819095707) (lf 12819095707)) (lf 103916399665325) (lf 122610379350171) (lf 4501537042519412064306)) (node (node (lf 22542605918217) (lf 14362083414) (lf 22542605918217) (lf 22542605918217)) (lf 7822338331541218279556) (lf 15504007363) (lf 8523817073))) (node (node (node (lf 401425) (lf 1187975) (lf 401425) (lf 401425)) (lf 12550840499) (lf 14966972615) (lf 136905372803273)) (node (node (lf 3246879176145877778452) (lf 16912449553) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 31339638497305) (lf 122609976631495) (lf 132507192090831)) (node (node (lf 12013854883) (lf 139650191573046) (lf 12013854883) (lf 12013854883)) (lf 35738356211743) (lf 68725987057749) (lf 8121147495)) (node (node (lf 101716705222821) (lf 15301640288) (lf 101716705222821) (lf 101716705222821)) (lf 127007486173379) (lf 130307497681093) (lf 3162371)))) (node (node (node (node (lf 1122437) (lf 3260721) (lf 1122437) (lf 1122437)) (node (lf 1053944579064430763) (lf 138554169589866) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 119310502109321) (lf 131407277777063)) (node (node (lf 46730922074131) (lf 14630838362) (lf 46730922074131) (lf 46730922074131)) (lf 103915996995733) (lf 5839151171) (lf 129207851638955)) (node (node (lf 120409073885339) (lf 98967321215016) (lf 120409073885339) (lf 120409073885339)) (lf 1116994424628641944) (lf 66526963769429) (lf 1974385)) (node (node (lf 125906229502117) (lf 15435874368) (lf 125906229502117) (lf 125906229502117)) (lf 4765294659) (lf 52232909938767) (lf 8389615707))) (node (node (node (lf 110512261243017) (lf 10200743941) (lf 110512261243017) (lf 110512261243017)) (lf 11879702695) (lf 129206509461699) (lf 66527500755017)) (node (node (lf 6641530511650192507012) (lf 17046757502) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 105015777091763) (lf 4280040988602572242964) (lf 139104127639781)) (node (node (lf 14832378013) (lf 100067638165556) (lf 14832378013) (lf 14832378013)) (lf 855787295844155546) (lf 119311307448473) (lf 958547)) (node (node (lf 127005338443943) (lf 139651399532616) (lf 127005338443943) (lf 127005338443943)) (lf 97926090784102505085681668) (lf 3579091739248066953248) (lf 2089087))) (node (node (node (lf 1302673) (lf 1089632) (lf 1302673) (lf 1302673)) (lf 797232803100295312) (lf 15906480325) (lf 136905372803303)) (node (node (lf 118208171548823) (lf 14362484822) (lf 118208171548823) (lf 118208171548823)) (lf 35737953558581) (lf 52232641470535) (lf 9298226494919463764140)) (node (node (lf 14966841503) (lf 12214337590) (lf 14966841503) (lf 14966841503)) (lf 139100906021021) (lf 122610245066907) (lf 15168323762)) (node (node (lf 3837174995301750325284) (lf 131955757547606) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 8412670172896167501956) (lf 8634112179769926238370) (lf 8523751489))) (node (node (node (lf 1450129) (lf 11275395112) (lf 1450129) (lf 1450129)) (lf 12282388643) (lf 1712209) (lf 9150666052579048063176)) (node (node (lf 101715094462613) (lf 98966247473176) (lf 101715094462613) (lf 101715094462613)) (lf 66524816023593) (lf 999917878962176150) (lf 132507192058031)) (node (node (lf 8338730055520019054755) (lf 117660227125306) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823216672815) (lf 121510733455517) (lf 8523800663)) (node (node (lf 8560118009301034123428) (lf 16643981408) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8486430125394151096454) (lf 128108474179749) (lf 3326211))))))
set_option maxRecDepth 524288 in
private def p2189536 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a7c4974aa181aa034c53e4a9f8e9a1d2c39d85e5077626c433e878f0f22141c2a18313097a2a6648780a712992a4e3a78743056d29f60da81b7102320440004a75813612f221ac4351526280a539c0910ebd1916253875e886b29cc5008645086a085c10c821111ca228c42f87a514ea279c2218441087629c400a807100b6049c142858314f92a4e21a86450d3a085c47288a315260e240388a9588e61f12549c4350c8a1a743e34a738c8a10d410b821904222394451885f0f361e7c50189e70886110421d8a71002a01c402d8a73024e0a141c48145067929f619e815f0ac929ce3228435042e086447288a310be1e6c3cf8a0313ce110c54880151017049c2b24645886a085c10c82110e961cec47288a310be29f440587590eba291453889e70f4a1e7c5018a0114e61a843558a5d0d7e1ae44fb89fd15260cf41c4838500e225a44cd8a9f002a023425389c50c8a26c41dd86470bc919163d28a030d5627144fb89d70f8a164c23b8a950c8a27dc3a5873b10be2a6433e85e7125e068c0c682af12992a7e4eb875d0eb21d2c39d84a5075627143dc87c50286164c3228a95153217942f383bb030226c4157867d129a06344974a9d81a20ae254dc1b3056d2a663c785070e9a1d2c3a1873b0bca0eec4d88543121e2a5e06884e4952b18c4319862713f119163a1873b13fe28c432282eb0f152a4e42f88a3086a08644058a7113ce29cc3d28a03066e1f1a539c85f114610d410c880b14e2279c3cf8a0114fa2a5a405c435042e084447288a310be29cc4058a030f361e9450089e7024a049c08f807114d6297402d86a10b0211ec2b1480b94e610d410b821111ca228c42f8a9314021e7c4f38125024e047c548880b14d6016c2b184610d412a4e21a8a73067229f45498a7311ca217c09c8a5d14fa1eda539ca9514e615ac4f387a50f8a280a54ac43514fa29cc2b589e70f3e2a5c5004a938f761a543af4a7394fa10d410b8219042229cc4f387a50f3e280c5008a9515262a5e34887b6952b1a543db4a938f8e2a0e199875e94e72394451885f0ad22a44501879b140229cc2c1805a94fb10d410b821911ca228c42f833114fa280c5418a010f3e279c538856b152316bc2d68070950729f4501843506520cb41a282190422239442f835f06b62a1402d899b15061d7c547c69b0f8d2a362ea875e95171bd43e34a83929a2394451885f0eb2291435089d710161bd44fe87b50f9215b42c2845d02ba27145458a8315131fc44ff4a83929a217c54389f715122a0c4d84a8b85ba0b7c16a896895131d3439d83bb0a1612e2543c6070c0219cc0d04a838e9e1cec146828f0302029c303890f13ee150c0c68793062e24ba532c001031e299253ec4350662086410888e51146217c3cd87a51402279c1af805b14e716042b48a71896212bc00a443591ca217c5388a730eb21d6c1a0843514fa280c3cd87a51402279c1af835d0ad229fe2c0805a94fb10d45388a730eb60d041a1875911ca228c42f8389070e202c03886a5150a28043cf89e70b5a15aa21aca7114e61d6c1a0834311ca228c42f8a7514060e241c38071086a110453f4a7394e22394451885f14e6280c543880b0d522a0c1a0833f05060a1453e80149507228c4728a7314062a1c40586a90d4629c442f8a85150628043cf89e7088201c41c38a7706852a1e5398a0314e22394451885f07120cfc1a1875d05060a1400a8a830d4e2a14500879f13ce16bc2b54a8586be2972541c8e510be110c21c8a7f93ce1e7c500835f06ba016a539ca7111ca228c42f879b0f4a28044f38a73088629d41a08a7785060a1400a4a758f3628041af8a7694e71a9c52e835f0b060d043ae856894e32394451885f14e604dc5388125024e29ac53c880b14061e6c53b8a0114ba29d253cc6a30d5208d422a805a94e329cc09b88e510be279c53c879f14e129ce472885f14e6049c08e89e70f3e280453dca5d0f6d29ce42f88a314d629ec1418335002a29cc4f38a7f0f4a0564540c7c9140529ce47288a310be049408f8a6d088629743548a010f3629ca53dc85f114629ac472833b02ae29ec35186a908aa29f400a8a7f023e110402d80710466092c0bf4a7f93ce04ac3cf81390f72280253ec8e51146110c21f89e700e21e941c38a0294f7055c47288a310be093c038870b08ea280c53a879b0f4a28044f3811f14b929e64f3879f140229d4472885f026e0d7402d845313ce1e7c3da8a0094ef239442f879b0f4a28044f3835d0876016a53ac8e51146217c35386a50bb6177400a81270242279c3d28a739406202e386870b00e11ff602387fd101529c652e8a0094df1b9430747f78fee0002536c5db08861a9a535c5db0bba0052534c7f11335299e0008a65808e1fdc41a880894c716b4530c56314bf11d43e24a5d8d8e1b1402d4a5b888216b42b14a598ece0a3252bc75b147d29561f984fc94a70eec4d84a518f061832527c2a91299204602e87fb106e2042526c81100b9292e137875694930e9c1d186a0948f0f843094a45895612b400a4a43837618aa520c0e10a0128fe0e0862a947b0bd44af4a3b92be28e617f8920946f28dc4eb8529135928de2898517136128d6172895f05ea24fa172c2e505d6250a518ca311466270428989c49467147c28689d69463273c4f0850913fd28be094800300b5) (q (ReplayFast.packedGroup 6 0x231c46b82070a6e0c3404f88de97b3234c3f988e497af1bb43074bd58d621ec241dc26504ea20ec4664bd386e20ae2039c877107a026c03982ad073a2e9e13c827b002921d632f879090770dc454e40a5810201fc35586ad174d027e3c388cc80e721d441d8073013e02945334bd182f207325e7c77f0f0623ec4758bcd8cbe2eea5e5c7ab149520de29b853311ae0eec46d47fb906e1fea5e4c08100f619a41f98428978f0f842734bc581a20aea5e1c07f00f61d8c3b888f5119219e4189820697830bd44694b07814e2c1a5dfc7770f152ef60d5860e9777020403f8ace9773125c5dbc56f097120264048046976b1714040807f0d561ab447887370df618c430688ea9767141c29b854311be2ec64618baf892a2eb605384bc9757192c5cf47f9876a10a23fbc7f90fed2ea61f184e0974f1cdc4784ba5814e0a3a5d1c6b1173d2e8621488d6973f0eec2f24b9d8ebe0ebc5c585590f692e6e3a48739014e063417b829097331ac42f24369874611441ee436786d201541b34b97894615925cac7b90f6e161c5984b93812203aa5c8c1c104092e3e22d84570c012e3637f81c50c512e2e556844496cb0fec5b24b8988ba0f5a5c3c45d07b92dde5bb8b85124e19244d94b858ca2191c4984b838dfe1cd25c0c031006a141444d4b7f8096013404086df0e6d2dde5bb8a0896fb23c43ee88fa96f718c4011802510a6190c327886310c22de62e6860496ef26e4327893696eb2dd44da864f12652dd631b8639124d2dce254856b0ac614140478583025129fe2c18a7e96e311d4234873496df1c04244873496db0fc43134b6b8eb2135a57cc53515f12da63308628962f04fc2308b1696cf06e416b4b658dfa189a5b1c1c705ad2d8637d862896bf06ac15b4b5d8462016a5adc3150f212d660d582d696af14ec3ca4b5586f20ada5a9c6f50f892d4618a8792969f1b445a6c3610f6d2d1e1b18361168d2d2e1f1860c9693173c3af4b478d9e016a415c8351055205600e80191629200602e880110292b1e3b68ac6968b1d6c3514b4385ba1e4a5a0c3a107fd2cfe1848794967b0d6c3dd4b3b824e0d0a59cc6cb00b52cde35b8730966b0f4c3004b338d921eda598c6cf162d17be2e1860c8bd317a439e85ee965f09f41c2833c965b09540f24b2b88f21cd2594c5b1164f1c3c3e24b2587e6189a591c1c115d52bbe3e38aef0f912c861258070963f197c3c74b1d87c2183258dc773157d2c661848792962f1b4402d4b158aee12ea589c6770f1d2c4613782b6961f19f457444c1895216a42b244bb89761cfc2604b0d86b60cf2585c01d00322c1a584c3d500b52c1e24a84be960b09d418482d496071b5402d4b018df61f1a57fc5330f292bf6299879295f714cc57cc4a10a012bde29b878e95eb099c1484af38ece0a42578c6fb0f892bbe2d9870300e12bb62c987c095d709d418282d695d30c4c3ca4ae787c2102a572c7630f152b8e2d4850495c30a0413f8014852b1dcc148428b85161d0414a4adf87e62b4256ec3d3085d2b6e32c878e95b31afc3db4ad78a7a1e3a233c3e709c2119c3064ad587c21382569c3f30c55167e3c1849d0b3e0f9c2704ad1894214c42804acf8df61cd2566c27506120b5a565c3f30cca14dc31587590a012b263b3878a958f09a41a5828c958b117402d4ac38ede0eec2f54ac18b86179a55fc7a9092e1d5a556c45315592af6250853309fd2aee302860308be1b3402d4ab98c0a180c22f83d6949f11e45274ab78e2211e40384ab584321aa2558c1bb0cce18aa557c6f30d512a062e286b10d15293e12780708e77176400a4435886a27ec3ce8a01149e1ee4540873b149e10d44fd87a314061e7450087a913ce2394451885f06be0d7402d8aaf0ace10cc55487cc955f10d44fd8a810e761e8c501832b0f992a7e1098342950310d44fd87a3140623943d489e70e76228c548874f870e1f1a3a1c6e513f11cee527843513f61e7450087a913ce239442f87b906be0d7402d87b508aa1cec3ae832f0ad11cee21a89fb0f46280c45188e50f52279c5408a910e2227e438189fd0f3a280452787c304921ee41af885f06ba016c3da86d313ee18cc22f86ab06b625344cd83450b5209342d786e30686049c2af8aaf13fe2ac44b482df0e8624bc3a7874b0e760a3c2f2809b09b2271425b8a9e8e8718cc3a58743156706cc3074ab185b60b4c18780ec955f10d44fd87a314062a043d489e711462394548870314d329a44fe4a81949e10d44fd87a314061e7450087a913ce23944518a81155211d42b3832b0f712ab622a87b4950310d44fd87a31501293e21a89fb0f46280c3ce8a010f52279c47288a310be16042c1805b06ba293c55487c91522155c555c209067d2aa61c4838700e1293e52782851146217c14180150eba10d44fd87a913ce1e8c50185ad087a15ac19a87c8949f10d44fd879d14021ea44f3858111ca217c2c1805b06ba293c19d8aa784521eda527c43513f61e7450087a913ce1604472885f0b06016c1ae87a31406228c1c48385070e266c03889691522293a552c5d90ebd2a8e2e9875e95271c043e24a4f86de1e7450087a913ce1604472885f0b06016c2be89c50ada1e8c50187c50e1e1c044fc8a4f13f92a2635685e4949f1edc35586d5046627dc3198a4f15262a22527c2dd05be293a549ca930366) (ReplayFast.packedGroup 6 0x307606488df00be21dc04380f3163223d4286c50d1833125460c4c1b809a01242a9858a98331de42724c15918630540864c178ef21e1c47a8309119930462878c10982b026c5e44c13809220f404680c498231dcc5d74c0f80c6018402587c70f8a1edc3da8c0f0652086c0bd817d173a1a82607c063009a1a94351855507621112606c06100be0d6c58c838e9817020403f86f50d721cca604c3bb09712fd647680a500e62fd2603c3450519301635885e6814b01cc47685c50bce1ab44788677014a235a5fdc49509712bd60b9875e880f01cc47685c5080e2bd4602867717f5301657a807311da2fd62e28bf4980701fc03d8c01861a2e4257ac63117be01cc60088f117761e4447582dd0c72231c1868313119a2bd44644c018a0e101c29e88db11ca1784026804b0e3e1b6c5e4856d0aee2ff63da88f897bf23ec41dc83b11c92f0e2588128880f235c47284070c62191c5ef483b8fc2234a203c8d7080e127447087470926141c41d88db17862ff44784bc391ae075c2f088ed00be01340258049107a2f0c36f857d09b21ee41ec83a3074e00442b4875f065e04a25e1c5c5010201fc39b87330cbe1b8c5e14bff8afa23e25fec8ed00e62ed62e28bb4880f23b403985c5080e02945fdc8f1176b1ab42f340a580e623b42e28bb50bce23b4040807f00c6018435580a50cbe1c743994bb597ee2f3c03988ed010201fc3c8865f11d60f8c56086ab0e661b8c5da4bf98dc61f125fbc07311da17143c68bf5814a179a203c8ed0a0e01cc47285c50c62191c31b88f111d62f3c5dd88fb0b3602942f6840709c12f0618682d683af141c04d81d711862f0446d876f17560e6e29d85430736237a5f9c8f517e31fcc4694bc18a0e150429a80bb0a7e23d446f88c911ae1de43258bc11591075e0eb81d497db0c4c3c84bc9892a12f25e1cb4b11d5075e2f080f503ae2f0c5e4804d0096012441e87b70f721b6c26680c70182003c008808d04f62fb43af4bef892a1d5a5f6c5df177619842a64bc9809a012c024883d0f6e1ee436d84cd018e03040078011011a09ec3af8bcd0bbd2f0e0eb8bc917861ee25f5c1c70c5d2f8e0e3862a9743020403d86310c9e2e825e1c04d00922f0a5e4c8ed0b8a01cc07a81d717c6018c02f804d009220f43dc84cd11b603043b78011011a0224223856b0b7a2f2447a88370bd92fa624b856f09792f263b1878917c603d403988ed0b8a020403d806300be01342f385ed0c62193431a864b076a231c47588d7179210a42a485bd07da133426284470ac52f9e223856a97c7075c35588ed0d621edc47c4bc3899a162a0ebc1d717572f6447a41db8ec62eaa0ebc0f50bc223b4040807f009220f40ea81d70d561ab447887370f6a197c26680c701820a7c0078011011a07662ef875e83af23940ea809b03ae1dc43b788c911b60a9c26688d302c61dbc46d853d11ae141c0ed81d9118d076e2f0804d00962f0c36d87b483af03d403988ed0b8a075c31885e683af012441e81d700e623b42e281db0bcd2f861a2809b05ba0a8c14588c883b7076c5efc63711e223ac5dd8b1b91a61f8447d41db8c62012441e864703af235c29e80c705461e420eac8f9031723943f688d280e723b42e2850703022f6447a807311a6075c0c588c7031a23240ea8277055a0aa404d834506b62c6c47c88df17be230c17e8be3019203440ed88cc97bf1da428385410a86236c1cdc83b11ad07562e281810316231c0c688c911a6141c46781d501362c6c46f839b118615042a188db11ae1dbc41dc495077612fa1cdc8d3118e233c0ea809b1636237c0c0850705fa2f8c41d80c901a20aa4466834503b70b541b78be105fa03f40ed839a9637141c29b853b11ca235c461816303b300e417e80fc83ab060403e807b055a0ac41328275068a2334173837105720adc06481d502160e6c5f088c283af234c0398bd911ea060428388ed05ba1e3458d88c906260c2418a88c7119a230c5ef88cf06e209bc15c82b701a206ac0ec81d503ae06cc46f88eb0a6e20dc47288d70816058c1f0839b01fa18ac1a2809b0eb60aba5efcbd911ea23b403988d31636232418a88c3061223343c682dd0302178403f827717be237c0688be301360abc1ad88f917cb2dfc5ee4be38a0e03dc5f0c16311c92f7e4768bd911ea01cc4698b1b119209dc18a88c30626231c3c682dd03021784283807f0a6e20dc47288d702c6193c01c840f01fa120c04d88f1055e0d6c5bf4b1b8f1a0b740c085c500fe01ec0c688c7061a0c5c10088cd118606ac13382bb056e03441b7837911be23ec29988db0f9216a458d88e097bb12044784bdb84de0ae2240c7e911c9062e03f807b03fa081c0d586310cf2199c4788a6f11d501ce4698073013f027c4784185861209d4154409f8fea2392039c09f17b223d40c08507179e237c29b853b0a6620dc47288d71186236c0b184810cf21e34463818d0316061401c82fd1192103c03980fc89032f6447a8bcf11be14ec46188e502c614cc46d853711ae20dc04f81810a0e2f6c4668bdd118e06340c5818500720bf4464840f01fa0c24039c48100e52f7603f807b061a081a5edc7850f0223ac5dd88fa813f2f6447a818100fe01ec318809f11e22f3c46f853711ae193c31b88c711d6081c5dd830d11f61e04466409f8c6201fc03d86490c8e))) (q (ReplayFast.packedGroup 6 0x2322654c08100fe1aac35887310de623b2263c049009a131c2c74c8d8c6218fc6464ca584ee2d22651c6590c512b763388adc991b2b7446b44c7994623d426388e5191a322256ec08100f62b72646c08100fe3232651c4c701b2326c4728ca18f8a2df264ec51117e70f8c5f8c48308112e7613b875e898f16fc06c80610096012441e887700c601345f98ca117e223d46528ca3173a1c6c32c86010c0632742c583cd098e11143af86a7194f29dc10d4b9d8096012403187b70f9230341b28329064e2e743534ca380c2018c6514ca580c2018c35f8ca395b61c5a650c06100c6173c2e6871697e32fcc5f84c9f84f61d7a64ec063009a004c0b784450d4d326e364808100fe19ac39b4bf397e6239264cc4a109f92fce364808100fe1cdc3358bf2992f17340ce865d0c0932563b78c089927003c00984b299230d143db4bf785722a8415b4813902601725d8c6570c012ea618088d28b7f2384024804d11ca162c2c785bf0a822fca2dfc8e501b215b44618bd911ea14f429988d711be12742ca85bf16fa2ec447d877f0a0e2ea44754bb18b2a1274283808100fe30f432f86f30f221cdc36488e71762197c6018309118e2324327877117ed16fe29988df0a7a235c28387c5192223c4469853d11ae120c28381630b7d324637d8c2711d5323e24e84e4991b1b243994c8b86de0ae2644c7ef11e1321e3c384e4990b12742ca84e499071fcc47a4c818942295263fc011024e2f9a63ec877107a1a6c348875f18f229da63dc6f50f9931e63ae844314da0ce42b54c7780fa01ec18a854118c531d60c085e698e7127454b4c7189461d7a637c8ed0dea1cca636c8f50fca2392635c6fb0dea23ac2e388ec97c31aac3d840d983aa2f8406c806300be15f42db4c5f831a07825f0cbe111f6317c634c8f90fa62392633c03903c1319613b833c98c702ec08a4c61861e044a62fc0d900c6017c2be85ba98bb199c4634c5b8dca31662e3860c98af0dbc15b4c558d563122629c2670519311e62388f097c32f84628c8f1189f311c4724c4d8c1e0dbc37187c6988f1fd44694bf191e21fbc472431f863602ec18f4be1809201342d4858f01b223945f08c4d17e223d42998793094214cc3c787250cee197c3e388eb188e1e144664c4d981616a4250808100fe018402f804b00921edc39b87330f861bec47587850eee233447a85330cd62c641b2827d0ebe30846284be1809201342d4858f181623b406c88e50942234c3f988f50a661e4c3c786310cee19e432f866b118e23ac47385c7189a1c943db8c4f11921dc40c68be098a304ac1a1817d04392f862f58be1076a135a627c04d107a0a5c151875f09ae0e9c1ec4c4d91da1e3c32f88eb0b8e19e446386770c621e4c16e87c706de311c46681b3148e140406482bc989730843af4c498ee206345604a47948e23aa623c06310ee0b1c15f85010ebe0eb41ff40d9809a012406c8bdf0b52162a622c18d0bd5310e29d8b5098831ae4040807f0e6d30fe040807f0e6930f6040807f0cbe1cd261dc6590e3530e6040807b07e6199429b842c986f14dc3ca4c35814e0a42619c525077612ea618c2670ead30be3b78c2d831a0a32612c3bb0bd1306e0c685e8982f170c3ab4bb38d721c7206cc06300be16f402f80630b6e155447280d91836164c60b8bf311b623942b6807d00f6017c43b8049107a308c612800f04f209fc06288c901e61dcc0858bb30a8d30963c8875b11be142424a856d10ee20f461688e70ede0294617870511d6306446b8417083a0ecc6128014985f1d6c030804b0f8e1aa4199821a985b237c32c867111d6235c613c7831751308e3ad88db11be239428484950f1a308c2a18b5b062e235c4648773184e30a44738c2b983e1812614c4951811309e025883d02e20682611c8db11be239428484951186151c61188c904ea2ec2612c27b1192308e3b98bb2982f236c46f88e50a12036460d84950b2621dc41e875f182e1d943b9876f11ea232447385d10ba60054611831506122ec44614c238f2219c42fa8547015a0ab260bcc1b00be018c2db855701b2164c2b68c168213042408180989843003c00885de982f1d7c46f88db00be21dc4698bd911ea305c54685cd0e76239c0eb8407013202943c88103118603c405383091191029631880a4982f236c46f88e50a121254031887711d61e0c60b85d1080630845d488d69843020403d86710852307e1da84b8982f23ac46d88df0a12306446b8c170cee30763fa88f098331e0c24a8ba8982f020403d8c17075a0e9c2144c17810201ec0318877009a20f420183dd0851305631886330c721e4447888c718160c5c18984071186029c464473b90ee20f42eb873a81b32eac06c87929763233454bc787152d2ebe12a81e281b3036446d88df092a164c2b688e50a122ebc4648b19182e0c544668a9711852ebe46d850900fa01ec3b98c150a1b1dcc2848bae81b3237c46d85930ada23942848c1911ea143446480d90ee62ec260cc8df0a12032460c40d9919201f403d8049107a307406c830f018a045260ec0c911be01f403d805f10ee2334079878704ce003c043808f0122045416e8317118e234c030804b05760ae40d9836f06f20dc447588fb119e1f1c1a187050439143603e807b00be21dc60e850d11ea2c64078831502291436064850d11bd) (q (ReplayFast.packedGroup 6 0x27cc2b281570f912f9639e87390f261e3c58c83130c6225d4559893a97bf1c0c38086fb174e22ec4f189d1145201c425085330b6613f4269878f08262d025d3c7b50f722e845d384a117662cc45eec021004a13625d9c4a102820d8c26a853312ad2e9e42c8b4712912e864a38857168d2df64ec8a0d141621843da87b90e4a2cc43c783630a66253c3b989c696e71bec4784b37813e2eaa58dc26905192abe1c282da94db1e0c270409f813e234a263c1b30c2902963198b1a813f027c26381d50afa236c05288eb0d26326c473876f155e302c5368add982a2fd2557c4c703aa15f446d869311ca142405288eb11f62ecc2cd86771832235a536c4c703aa15f446d8c9b11ce1dbc349849511ca14242b6878f0cee29b2538c26715391cee31985e4890309f416d40a5814a036465d80a50e7623942408c4116f929b660488d68e771cec4728481014a1754263869301b2012402688f90b22128c3af8a6d15ae175426e887700c60ff431386f30fd223c2536c5d500960134221856b19960ce463c8aaf0dc11cee24080a50baa131c06c8049009a2cdc538873b11f216443b684a311921d7c5d382770886332c2b5473b8baa131c06c8061009620f443b804d0afa1afc300860307ae1cec00984af14da31f410d4a71966e120405285d5098e012441e8877009a2b7446d85910ee61afc46486010c06066c1e38a71174d2cde052848111ca175426386930ada2cdc47c857d0d7e236c30084950a12307a39dc5d50c521cec6534b37814a12045ee808100fe1bcc59b4add8a7a2b7256ac3390ebd1206472865f11e212043f488f88903199446b865911ce1a4c263856d0afa239446d8511092a3252052c4c711da029431886590cbe199447388f111ae171435684810afa29de46d8a6b8ede2e7a240c48111f10296052878e948f09f43af473b82da29c2052c69309ba131c040807b107a013453585d70b9a239c052873b0afa236c1ee876f0f22291c61f8bf508522e8465785468e77029453585cd11f201fc5f240a594d617344738693098e1cec05288db0ed22ffa535c69314d623e453b865911ce1da40524a7794d629dc026804b14d61b7447888f90d2601242c884cb0a7a180446b88e70ed2191c5fa4a77810201fc39a86fb18d223ea535c69309ba131c41e8877009a15b42be88e511b61cec6288c9b1776239c5e7879111f61dbc5fa859b18461d7c2578a7107ba29ac5d08ab1118d29ae26388e50d26166c2be88db092a141c56a4a478f2223c447685e10ede01cc20386ad148e232405388c30a860c5c46b8b771849291e18988c70c922fd239dc65911ce1dbc0524693898e036402f883d10ee237c2548bd911ea0754523853b14ee1414349875f17260b3c661873b11d618ac32f8cc08e77131c0ea857d11b6237c5ec88f5148e14ec25486930ebe21dc06c8a770a0a017c5c9827511921dcc41e8cc311da171c53588e700e61cea535c877107a017c06c84c711be07545ec88f509521a4c3af8a770a0a291c29d8b93198623b42e38ae104fa2dcc1d18431119e1eac13f82750096326c54388f10d561b94345473b8a6e235c41b86370bd51a4e46f80d917b223d426384a914ee1414523853711ae07542be88db0b821cec475869318d617445ef469381b2131c46f84a903aa2f6447a8a770a0a1cec475875b0b820324523853711ae14ec461857d11b620f443b8a6b0b9e039c047808711ce23342b58637199e1e1434c86931586060465088c904ce0b8c15c4ca181b22f6447a8a4711ca020403f82ad0f1a1cdc6504c6b8952141439d88eb0b8214dc46b853b11b6017c43b8063009a334c0758cd517bf239c3b788370c6e01cc2f5473b80c6013439d85d519a529de46f8bd911ea291c29b88d70a0e0754472887700c60f845ef83ad07fe29dc2e688f111ce120c66c4bdf898e237c25480d90ebe31ac2b58ccb066a33345ef4c6b898e237c25481d517b223d41f08a470a6e235c28388e500c2012c41e887700c601341d4844707fe29dc478848318d6329c35f88e719b320dc323840898d714dc43b806307520ffc02684470e0a2df2523c0d9098e237c5ec88f5148e239258dc3bb0811291e58d878f0c621e4c25484fd09fe1f243e282c70c3a2334475878511a61fd4478867918d6231c0d98a4699af170c31c8c44990314c46404ca78ebe1a84351844302f6329a53bc4c709520364030804b107a21dc031804d07f230fc3af8a77199615ac22386b90de61a8c0bd821a987f186c3118c3e99ab20f443b801515c22a8a669c011011e2f9a646c6350c7e239c46b85311919334634f8342999f333c47d837911a5333e1b78ccd81b21f22665c05f0092332604a812895c320f443b8ae0998f09a4662c347185d330e254850501ce09f413f8b7308860052660c06100c61d7c16782cd0c5e1f2438c4cbf8b9a32e265ec01107f203ac2824cbb8e0a1f1265cc2750ebd32de2e186b3173d2e9e41e8877174e1d7a65ac08100f621dc031842d085e0f142014cb387fe004400983ad195b0a1c3af45bf86b60e3a263cbab195a239426388e70b7e03640258049107623ec3e487930f1e1f1416e8c470cf21c9446387b7068a30341b288c9070a1dc40c68c5311992ece040807f00c2018c61f8bb30e6d32c624e8c16995f0c5c4634cad809201342c74cab98ee) (ReplayFast.packedGroup 6 0x33ac3e48a9319aa33a45ba838d199d30f63818c3d0f8d33ae2d985b118d63354674c071113e21fc457889710f62e6c55f4ce7906a13043db86c90d721aac3dc856d0bda2c7c3c786310cf21c943e287c70b5216c42d98ce519ba30f40388893113e229c4518caf112d30f666e838b19be30f4667cc6b199d33962508b9519b7008401284d6999f31046064caf8a3a125c6044c3d99ba26144ce834704d230f241ac5371625130666987030e021bd42f684dd106a13042d484a90b021f245c0807102ae056c2b5850517730ea422344c1906a1ecc0a284c10bda334c380870319aa0d145dc805900a208c4657800d15f6229c3358b7d0f1e132c5c44caf80e216cc3e4815b157a162a57dc031006a2bec4474bb9906a0514144836496fb19ac3044b4785c230ba41ac5ed19a61c043818cd50f5e1e243da82350d921b3c3928b47106a1e443c782dd0a0e14ec5be8cdb195e2ee44538cce99c30e343e44cdb8b5212a43e4856502ae04dc51744c18bda334c380870319aa0a2433c87910f1e0b7418683170a6614dc3498ce1046a1ecc364836519ba04dc2608cae99ab0994134826719a932be3c487af106a141c37a86fb16fa33945dc8a0513d2336c5034bb98df60eec65789eb177227e2672c7890f5e20d437d896b195e25b2670c7b50e6e051411683648d271c9c3494cd38bda1f143e385b10b66334c3c8878f0a0e14cc29d853719c20c341c7824119c71cbc39a86cf0919338616e828906320e2c038888f1126228c43f889710f600e40b180a701f9334e2f687c70f8a16c42d985a9068a18c432f866b0cee19e43958ce105660e2c669807104d200c401a888f114e2bee43f82f1185e2bec44b4ce1868a0e3c12087330d561ecc35c8ba1106e337461e8cdf84d2099c4ae4cdd8ee61dc44e34c3d987a281450389c712d627a466dc7850b8e2afa61ecc0d187a0bc4170895e981b30344904c3d989230bc4e44c0d98d624cc496893512522f463c28abe906f128429984d48e571cac349c48d08b21ed22f6c4dd00fe02043498c9b18161ed447386ab19b617b43e287c7187a1cd447586310cf2231c41b8c49119120de26e86930f72018402f8877181a0e3c3c684f509da09d416b8bd10ebd17b635588ed0b8a1c943c78533106e01cc46d876f0bd9336e26e86930f721ed43558c9b11ce302c47685c506b623243b88cdb0e4a1e3c41b80730bd9336e64d88e7010201fc61e873519b323ac31886791892231a66accd3198600c40198aaf110d330e0388aa91985334e445895d199f01c4665c38d198716cc3e44caf8f6a1c943c882dd0d561bec37a8c6b0ee62df431b8b9e96fb1dcc1a28ba5120d20d65a387030e021bec5be8835195e1ed43928ba119861e3c29989db0df61c043818835168e2df465787b51742330c392878f0a662164598835f12fe14f44d686f513ba1e443558c6b199618dc624892b061a25945e5c7851795330e45b89e100e2128426a8cc309b1332e41a8b4716fa32bc3da8ba10d561bec37a8c6b0e061c0424984d509b2332c2998cc3199b22dc0384ccb876a278429e89ad0c6e1792661c0650a6216cc5a08cc18f9232ce0ad8504995f1bec37a8c6b05121c0c38089c1139e272c44b8857139201c43da85b30e4a2cc43e4878f06be0e340ad853712fa258c3c28bcb0926329e6598504952300440098cac906b1bec37a8b7d18d62d1c3818701106a272c44b885713921e0c3da86cf16620d7c09b897d04d21eac54889c3194312743ab4a91952230fe2b28567075e111a41ac6fb0dea31ac3808835187e1ed2635c5c30b8a284261fcba10d9e128c26c802517ca2cc45ffc1370ad120d637186fb0dea1c045a387b5187e2e8439286ab106a136c5ff8a1510c628443c8853d16620d7c4c38c7d12da0c345ba8c6a98fb1e1c5e54c6b926631060c685e697ff141c5ff853d1882214c42f8c2310b5310629e87830a0e2cc41af8c4113da26043d58c6898831e0c63c83e314da16544fd8c6b13052ffe3c1886d143a27c459887a906be31a44c648358dc61bec37a8701168e1ed461f86cf0e4a1aac0128b3106be31043c18bff19421e3c50e8c7d13e1203e41a880e99432f7c63c853d143a31f6635898c98f326dc4bd8c6b8f5231a61348756988300941da8289142a1e3c3c8853d09860f640088013074e1d7c143830d16ea179261fcba10d9e124c3a3849d09b200945988be509aa04dc2b48bdf13d62ffe1f186370c192f961d1844697bf27c429e89ae974300840a08b3096fb2d1c38186f50df6282c4538861140a281c4e385c70f6a1c94598878f06be04dc299898513b21eac13487830eae124c24e89e9152215925a3c6fb0e721cfc5ef87b50f721c945a387730ee2282c4308a0516fa271c3c78b310a7a141c09b89b313ee0f8c27085930b2a2e5c4f44b478f721ed439f8bff168e1dbc5d38be517412d1e4308b47129d2ffe4368b4712ad2f963da87250f721bec3c787910a0e14f45f2884712a225144a68b3107c604dc53685930b2a2e5c4a54be585460d8c598802510c6214c42f84d907c6128c536859510b52f7e39f87030e021bec37188bb1452285c50680710ede1dc44e88bdf12b22ffc25189f317ca141c29e89bd1402308e1f18c158b2a29b25ffc77112b22f943b789d10e7e141c29e89bd14020f8c53685930b2a)))) (q (q (ReplayFast.packedGroup 6 0x110423e4d2983d610a2693c1ab07c218aa680cd010c11349636086a108a21802691c139067934860ac833c962f1edc58b87b89a3f1aec35e805a901f084419d405d901e017268ec229043931661f18c589a37168468cc49d09c1345e2b889c29a23099c3c380d11a2120b633987948ff71fec0004825905a20925a2cb450675345633e87909a2719f46854d1185c60aea687c03f0a86044a686c0d11211342e2a187949a13089419d4d078f0a06d42e5860e9a0b086419d4d0387d61402680c18114b133fe1f584fc99fb16a43e64cfb89521d7a625cc4b0c1933e633c879099ef19cc3c84cf58cfa30da3cbc67d0f2d33ce24e89c298971d442734b3987a2180236cc343067604dc53c46cd8d9a2ce236bc6d700b21b6204bc097189533c60e082d299df33bc3c0878713c933be4b2877f12ed339e50c877f13b533960e382da99c7015c02a86da9987128c2be87b9172e31d62b18235026e2ab402d4c578e7e1ce461e439382b6057c55e4391872601ac1c84be38bb22f8a61ec0d10a32139a606c5870b0a016a5e8c05700b20d925d9c30f0f252e9e2848bfa97030ab4154814101812bee3c285c70ead2ae655c8693804a18122f6c45b091913062e18b9e890317b461e848109821a4c018803300ca019c41c8883159a1cac57d85bf0f721edc5ca86b90da22cc40a186c9112e20e400588a703461dbc157826517a12bee61e8693115600c4019848111062b34443872b10fe06cc41a88930c861e143e386e30dea22bc577c5c70c1d2aa61378a4586e20ada395c67917d91a4e67685ed15de33b441a85ed0d261c0c1208ce30cf21a4c12087030bda33b441a8ce30e561ccc35c86ab0c620e2c554836f090230f45228c6b15f6218c4a889b516620d8c5ca8a6b13912bee2f6883519da30f4240836f15521a4c38182410716338c522872b0e661ae463586ab0c622bec39c8785127e21244b08b3106c62e545cf896295f717b441a8ced187a1204260836f15521a4c38182410716338c522872b0e661ae4635863115f624fc424896f12ce2cc41b187b9172a258c3b78abf04ca303257dc5ed106a33b461e848109820dbc55486930e0609041c58ce3148a1cac39986b90c622e04425894112462cc457d836304ca1ee45ca8c0d12f92e062f6883519da30f424084c106de2aa4349870304820e2c6718a450e561ccc3c4826f15f61ae44228b8116622e540a28bb295f72bec16e82e705da1e4c29d890495f706cc62b4a458cd626744b58a05130a24c413782e717951a4e2f68ced15520dbc2408c3d106a01c42d9838d02b61f143498afb09560ffc281853b174e3394522866b133a25ac50289851222330c4984a45987a120467281cf0eba1d6467685ed00e216cc5a988350f220b7418c8c750d921b44430896b140a26cc4888931043e29140d980390c8605fc0c081e099cb1d6433c87910626211c4a78a450d9206543014ba799da17b4038815b0b6620d461e8afb09560ffc281850709262af42608481174e19e43c88313128a252c4a6894719ab0eec2b78cd38ede12e25d3cced0bda01c42d98c3d02b620d457d84ab07fe140c29d8507157a0e34554836f174e25f44ca89c912c624244948cc385fa329e1378bcb8f0a2a6a5d3c4dd0bda20d461e8481098233b403885b30f8a2d4c5d38c6b09261dbc25c83bb136a26dc4bd8bcb12c131d63db873706c2097a606c76f18d61aac3d986cf0b16050c63a82ae974f1e242b687b50f722e9c392879106320d8c598885f0ade216a57dc5b30f8a1b8c0ad8abd16a60e342f68ced1552130461e8835194e13fc28285070a760f845a083ff075a1d7c60687b7053a0a5c5be87910c6219e457d87b50ada31ac6618cd317722482669ccd319ca33545dc896299cb2ee44b04cd5877600e42054cd397722402661c9c913d626d463cc4971929303637186ab0d921c943c8831315f631ac5ba8c0d1772272453589b4981b258c535896097731e143064b8192521dbc6064afb92d628144d98a0712621e142e386430c19130667685ed09ba16a425487c90f8a2d4c5c0870300e2055c0ad85650ad614142c08bb8890330f467688350bda137414484810b5212a43e487c517022aa43818071071a056c6534481851230f441a8afb090231e4005800d1072229c33586c90f221e3c3da87b70a6605145c484c106ba162c5be8459034207dc39b4c7999da17b45778c3d15f6120467688350bda2aa467384c10a0e14cc29d87b90f6e15b436489e919ba271c4888497175930f667685ed0df62bc458f865f0f8e16cc279862d164300cc5904afb99da17b435c86f50f6e1f1c669832915521a940068b8a890333b42f684810a661e3c6728ce70cf20d146678cd515f6330a240cced0bda30f46678cc318f200c401983850901333e381874e98f31dc466a8bd1198530f63b88ced106a17b467384c1187a141c3dc87b70cf215b42308791091a0c346678c7899db16c45494c7999be2f44635828900e216cc3e4815b194e124c6768c0918f133b666f897d138627244b18ceb8f5a33a63c2875698f326d44d78961092e1e1463c4bd198d622ac44f88af112e2f444434ccf84b61c0c39a4c3d99ce14ec299883509821edc36486b90d5617b461e86fb15e2197c3e384f30f22189c31685d90066092c16281ca987b33746358b75187a) (q (ReplayFast.packedGroup 6 0x38427f4dfd836206b44084dfb8c0a180411981a09bf31b243964df7971e12326fac0e105a937be35f8def181a1ed26f9c1b317ad37c64bb8abf135137be36a85cf0f6e08c411386070d461a9c1e68475171537b63db8aad1bcd37ae1da818116f137a62e786bf0f6a1edc300845d1bcf05142c54de5802605b455c4de3892a13826f0cde1138a142c4d84de18a1214444d54ddf8cd6180a6eec6710f1d376e1be82b89bb311e41fe4dd78b9a19643134dd58d9218026e9c4a5079a0eca6e8c5cd0c01373e3c9830f120937362a08bb290331fec40c80d69b97120c2064dc98a7a371e332878e9b8b17143ab4dc393ee27642ca89e891c3238400680090016207a6e0c01d0002209a6dfc9d30efe2702409c30f0f21201640288129b7b2ab41d9845f1b7711743da4db9929616544a44db7938a270c2ca89c09b6b36d417f82f5123d36d649282f9128533961a38ce49b671e9c3d289809b6336c46d989e70b42275a6d9c5970b3627526d8ca0313ca16544fa4daf84161a926d6c5b10b6600326d5c46d08ee10b26d4cd8f075a140236cc2190db1369e3f3888e9b4b03442744da382b204aa6d0c3d50c0d367e124824d02fd36760e2862e9b37347c3504d9980de11cc6cbc6a9196e086a6cac6610c4d364e3d0879d1311364603280690b6d363e01a80310a0136360ae80f09b1711dc2014d898f3e1e744f64bd78b8e1df45eb437386e60df44af4d859b0a28843588a0e9b0f05640944d85944235fc5074d8383ae239a5cccc6b1731360643f88331aff17142f246af8d5e286c3588a088d27008c3494d7d890600e42064d7b804600841564d798bba16e613c875e8b6b16e403685b49aef01a403285bc9aeb12942ed875e9ab70574076474d8e9a139228dc51b1ab535ce0ae80f29ae3175c31347438e8627ea022c07b008935be6b6892105d223f26b6c2fd05ce2402357c6af0d66281a6b5c003000a0a1a6afc90d01a2259a28dcd5f13ae146c4874d69802605ec22286a89acf176c2ee80149acb351c2c784d29a8f135c0a184d28c8b09ec32240d981b215ec6a34d6381ce0b526b0c2230d45357e289852d121535764498513113535461d183c91aa13496007827b1a49356e4ff89e10a2a24626acc94d1292144c4ab4d5780ae04a26aac02300420ac26a9c035006618ba6a8c6a1196e1b826a7c973111605d416948bf82de22fa6a6c18d158d352e31989329a9325ac18789109a8f15542bf8cb700b5349605a8d13855a0aac11881a29a1f19943ca4ce584d20bc46164cbd8ce21e5265bc6a104521aa255fc785117522fe11281a0917709bc1b882e7153522de28a8a9691671dbc55f48af8ede3392455c76b196d229e2558cbc9147142c60c489f813e1ed200ac8690029226e42c889a912f215c44b488f909e223a443c849110d21c643888a69127217c451488b90da227a441c873112521fe432888a90f7214c4414877908e21fa42dc84110f520e64318876906721844194831908a20c2410c84b1041207e42d881e80e320f4038481b907a206a017c01f005d011600f80448083007c0204043803e010a00bc075002d00f603a803c802f009c00b403d804e00f2038c83900e1003600680708017002c0384009801201c200ac8b30029226e44d8014912f225c00a488f911e0052443c8870029229e45d80149147228c00a489f916e0052449c8bf0029222e45780149107224c00a487f9106005243dc87b002921de45580149067229c00a483190fe0052410c88b0029207e44f8014903721dc00a406780ce0052032c065002900d601a8014806700cc00a402f805e0052034c069002900c6018801480032084000480d9062207a403c831100d2016419881a8fff20cc4024047901a011a000c7ff00012ad62ee8ab497ef1e145fb4abf8b8a2afa625c7831895339631b84c088cf1e0c2334aa180522a8253ec02b14f92c5e03e8b16812f025404b4cb78c7632da65ec00d197931fe2588c7e9893173c6924c3d8f0e30f25bfc07f16fd2e3618b8d12961b09fc6724ab7862e343a558c27716190f0631c8c4884af17645c640ab806a2ada03bc07704ad006600c80aa81af00a406b401d803a0f021dfc01d077d00ee2ec8ab0802f005c01d448580f2121201ec01700792a063ce8a80986f19c461b45ed810217b25a0c03516812e260128b889807199c6014b87804a2e1a5c9c0311725100e01a840287fb00d41fe4401806a10021ffc03507fd0f6e01283da808b00bc022449181021242246c0810919123e040848e817f008405f40c38042030a060c0210181031601080c484bf01fc12f426380fe098a0b4c07d02d10106017804082d701f40b54043805e010a527c035149d03ae01880ea81db00c407640f1806203c2077c03101dd073e01981ce839700cc0e540f3806203ca1ebc02507ad031e01080c684c301fc13041a9804606a20b3c07d02cd074601981d0839b00cc0e643dd804a0f721ecc02507b10f7e01283de834f008c0d341a38046068a0d2c0230349068601181a097cb11445f24369804a0da26a2c2bd057206ac3aa8bc70c59350e13e8cf09a83173c36086029a7f05142c88d3d80b20db269dc4410ac534e622086a69a6f0fec3174d3587c6168424e8a6c9a6711ec23687349a631cbc23787369a5f11042ea87070d4134b654b89089a57) (ReplayFast.packedGroup 6 0x181241ecbb910be28bc3ae804f000e00140298003107220f4798c81f0b16127466d853d0a0e309c4294bb98f921f1412786e30eb601440128007000a014c001802304fa0e24193884900e21edc38787010e1620e443286db0b8e1814338863110a60f8c5dc4a2f8eba001c00280030b26166c2ca8873103e1f143e48f31049e20f41c483351e7201c241ec7c50f92093c3ae883d00a2013c0298f33071a01c45178f3988ea15aa799c7c90f8a093c799875d071e0a5c03681570f6e1c5c347856a9e6f18dc79ac5c314a30f8c5284f318eba001c02985930b3621cc3e287c90e0a1c3c3888f309e671d7400380530f8a2d4c3e487030e023cc622380711e5f055c2b54d7d87c635f2796c7ed111d2f760018005000e2f74795c8711e53217c3f6884e9e4f001c00280030cf230bc4184a67877a0ee45334f258fd20052791c5091e43125454b4f1f90e63c6e78d885e97bb217c5ee8f1d90e63c6e3f0884e9e33309c41c4f1788e615a25eec051009e1ee45ee827504fa0d925eec7b9068a216442f875d17ba215c2848495009e001c00280031092213c78b829704ee0c9c43b87c905be35cc7828f19152e216a78cc77304ca1d6c010801f000e0014001810d02161e3418b8693106230b44304297809e001c00280031ad60a5c7818f1110b53c5e3dc875d000e001400185930b2a1f143e4881f064e093c2b28f1582ae0e3a789c75d0a66336a788c84b1092099400380050006213c1b882e91e12226c42f8007000a000c787c4811e1b1fd400a4f0b85d23c263c38a9c9e0f05443e44f038f26008400f80031e0614ec6b9810b1e0b054c0b34c29862a3c041b1856d0afa160404f87b300b6008c0038d7b10ae1d6c74e879310c2141c2a1853b0ede214c61488589e071f143e4824f071e056c0a8810a9e0335543dc809f14fd3bfe3728a509dfb1b0c360805a9df702ec15546df80ae015436f4ef18f063bc277cc3e318793bde1d5846b08053bd61f283e710213bce1b0836300b52b163db87b506c20d8c5624b5d8f6e1ed4301814516b93bc61f18eef8c86184a62bc3e318ad3bb61ae835f181a016c22f87b49dd72ffc2be87b90f6a0d741af845f00b53ba624a850f1d6d3b9e09c83409dcb0cf411383429a3b31941a082471a393b8e0ce86029d8f17043ac8ec70bc93b863248d7e9dbf1dc45da4edd8bce1d4c1464edb870a0cea76cc8e5001600244494a65830e299270ac5d51c293b5e18482d29dab1dcc1a5828e9da705540754ed183820c341014ecf813a09b41474b0989aa135c0a28b089d9b19d401f842a94df171c5374d978eb6365a765c00b001a00c2764c50108ee2d02731c18d0776398a763c3b509a53b160648e229d870f545d840f9814e03e2760c2f317493afe11a83649d7b104c1d083d8976b06345da4ebb813612fa581c0270056317c452423b8da62c0a0f2c02d0052139a03bc1e503c208ec03b4eb98b8a2a22738c5cd1ce13ade05384be9d6b14441f1860d0ea2138273bc27f1ced08860f181e1044201da759c1b3162106b62e581ad0c1d3ac61d18eaf88a20f62756ce7509b12dae29e867107a62dac3024eab87c61022754c49709713a9e250853109a53a9629a84d49d47128c2be84d49d43150c65e4e9f88a215a274ec6030c0e19c41eb4e9b85ee2e9274cc971122e27bc72989de893f127c2704d0f8a86343a630c0e10a76318274bc28104fe223a52ac53714a93a56235848e881f120c2074e938a5600e4241865108193a466c385689cf739ec2b14e8f8d6e1802746c6071d1722fc3534e8989623a1e140875e9d0b28742e28a0a9d07032415c4e8184fe39fe2ee875e9cfb056404c4e7b82b215a273cc1c90c5d39de0e182d29ceb04d404480be9ce700b40138dcb112139c632d8b249cdf1afc3dd4e6d87c21032735c6bf0c0d376e1378dda889f113c2464e6991920024006800b10ed345e2bb8d169ccf128426b4e65827e0452731c5c30c7217aa730c00d0012397e00588309cbb002c4454e5b8d662b0272cc3d30c11395e1e984d29cab0f342694e53895214ec6ff449b8936028c25e4e518b8a254a727c9550dd22542726c7b90f6e1b5453f4e4b8776102a707c5cd0b9e27e437689fa8dcf27f437389fa8933383c5d6849909361fea724c3b50c09391e2e786029c8b17346eb83f915711ffe3ff81ad002e07826eec5431bb9390e24a89e49c8326a41b889769c7f14ec5d94e3d8b36388a71dc1c707f6387271cc751158538de24a851d181138d629b8dc69c671ba44cf4e3194121b9c5034e2f8b8a2772716c9050a76373a715c5431b8d38a629b842e9c4f19ac3c84e258bba083c3514e23892a1392710c0d111f9387e054828e9c3b003400480329c37173c3618606881f00e42074cc38b9a195c3014c758f721ed463a856497ff15f43dc87b5046a128c5ee8cc317fe1afc369805b026e05042b484d91c3311cc5f24bff8afa1ee43da823509462f746618bff0282016c55685690112361a5ffc235094615f45ee84d509b214f422f83d900b60e8c5ff4e178f6e08c40d04e158de6189a709c99b157e25a2708c6590cd627e437489fc9c1f15e42ba87fc9c1b15bc24b8bac9c17267432c899e975b14845d64e09909e234c4d087b70f72161c52e4e078a661e3a329c653136538162958e03807238060b180fa9bff))) (q (q (ReplayFast.packedGroup 6 0x3c0c3c683171062368e0d9886316f230bc430484b90be3c3c420884f000e00140018da31e1e210442580df009e008400f810d1e0a054478d87c910e5399e29a8e669f17198c314484b909e212c7c3c8730fc2217a79ec7ed10e1212e78788410006001c002885f109e212c6d1c53b0d25212e14b8f0f1082013c0b38f871f161d7c2d880710006001c0028849109e0094010801f1e7a043426b80c910ae1dcc6d1877b0f0a21b443183171ea2173441888610e9e33944254da38006001c0028f870b52217c2d88071009e368c4248289109e0a5c0288bd310420e1c19e8f8906d92f4e13382df17a53e3610b83429f17008400f84ed09f204327c4c7f50fe621a4240886c9f0f217c42787f50f8a12ec4344f518e1e3d427c2c2450d453e0e12783969f0309240384f7f842e0e1c1a14e1f843a0d021bbc78704ce0b7c1bb80d505710d463b983511c3d3df6010801f0006044408a8f7b829e03ca7bcc6670f293c3e42f8007000a000c7878f7791161fcc4274f7586a61db45d24f0f909e000c00280071e1e3dce43887ed10bd3c3e42f884f000e00140018f7311363c6c78788729ee7217c4248007000a000c3c3851501a23dcc44b8f63190a207a7b9c84901a21454427816305be029c07b4f718cf20c627b7c7930f1e19cc18c4f6d814e0a527b5c52110bd34460d98d1095ef19c457b4f698b363c8a7b3c6770f313d960e5862e881312dc2044f63804a00842be8f618946136266dc4a119b538363b98e0c9ebf218456d88629ebb1dec3c54f5b8c923b7a7acc0a71da93d5e3c281b3056e0a5c16e82e11af6211a7aac7ad0ead3d4e196821a9ea31c440384f4f842e1a8a7a4c15f02b20cfa14bc007000a000c14b8f1391163c1e4278d558fe6217a5bdcf051e0e059a41ec04f0042007c5dc46938fe6222a25dc7030e0201c214bc83d0976211c13b82751096212414b869306de0df443987c70f921c0c38085b300e11a4e14b86930976211c13a884904ee212c41e8007000a000c3c887930e56197c29d88311072216c573c2ed194d0a5e00380050006223c25d884704ea1a4c6aa8277009e01441b5829710e6001c00280030fbe0052349c007000a000c427885f1e1a20f47a4853710a63c4c42b875b0f1a1a4c43083bb000e001400184bb108e0c4c418831510b600e45bd850704ea212413b884b109e0dc416e8ca710c62b9c3ad8f4d8c4e3d2e31586ff03953d2625d884704ea212413b884b109e0dc4003800500060c4c41882dd0f1e3d14434865f194e20e27a3c78516213d1642f8f438fea213a7a0c49719a53cf60278021003e045408880df02cd3c9e1018207047e098225dc85f000e000c002884f1e1a20f40038003000a12ec438884f10be12043f08872852b063414a4e5b83661e143074c2d800e0014001865f0cf220e466b8830915714ec422c3170f2512ee41e8f1310ae1dcc0038005000612ec318884510f619c433e86650cee21844188839002a063472d4845800e0014001884506a6223a422c83d1e26215c61688610776211425d863104ca001c00280031e4e005435988ab0cce306c41848ab800e00140018015107a3c4c42b8c2d11562182616c85f000e001400184bb0cd63c92422c83d168614dc4228852962b1f4400a484585ba12ec41e8f1310ae001c00280030a76216c17b884519ee19e43338f3c915722ac41c44bb907a3c4c42b875b000e0014001869310c212ec16e87950a0e14dc29d885310b6217c1dd80a7162912ee3ad869310c220f478988570ee609940038005000612ec29b87951e82029c61688409e8320f478988570ee609944278353051d12ee429875b0d26218441e8f1310ae1dcc1328007000a000c25d80a7108214ec3ca8c2d862e213c4188353185912ee3ad869310c220f478988570776217c2bb851d09753cfe3358f2710c13cf643088391156005279dc0a71e731dcc1474f3187c63bfe2e38efe9e531254788c50f152d3c060c686491db92f762d08a9697730454088814f02cd20f641e8f1e945f10ac74a842e90cb09943ab483d90b2217c0018005000e3ca44388a2f17ba013c010801f00a620f4432827d109235cc5dc88570b163c8c2d685af108201c41c38f050f8e043438885431072228c4294bb990b2219413e884917ba000c00280071e5221c442f8a2f0eba15f466d8541103e141c5dc4d6b893a309a5dccc7310b5219642c8bdd000600140038f2910e220f43ae804f00a62ee43e3847b10ca1c4403885af02ba162c66d853d0a820ff442d8f1118521e4430f82d898531d6c160878d0c5521960018005000e3ca4438885917ba20f442f8a2f0eba013c029883910ca16bc798486590b2001c001800510721e0c5ee8f2910e220f45dc87c708f6212c13280710b6e1c342be886510ae1eac2e38495185209d443b87730ead30a6425826500a2001c0028003109235ac14b8c291e02216c16e884f1e670dc47844bb990b22f740018005000e3ca4438883d10be28bc132805106de1f0c0af8bb910723ccc03885b7071621246b5829718523c0442d82dd1e113cce3ae804f000e001402980030b5a3cc25dcc15f0eb62ee40378477071e0b2e165862e97731d6c0038071049618a4317866507f920f63ad8051004a014c01187c50f92093c5dc883d0e0a1c3c37d8071071a0a5c3db86db0cb2) (ReplayFast.packedGroup 6 0x3bb26c8c0031de5363e0018eca8477000c11d4d7b80063bf253dc00314f52d760018b5c9613000c5844c75800631d26bbc0031c9935560018e3a9aa7000c70e4d1f800637ba36cc0030db1019e0018066985b000c6c84c23800635da606c0031b35036600180d880cb000c0324031800600c2034c00300d100ce0018032972b000c6c74035800600d25c0c0031aa52cc60018da8962f000c58b4abb80063032366c0030d992a1e0018d1e950b000c5c04a7f80062e5253cc003166129960018a7e94bb000c55d487380062a1a02dc00300b521b60018a788933000c52e434f80062a12003c0a702c6001c1a780fd0932200c01e4869868a0a4a430c14502720cfa42cc8591125217e22f83d890b3222c3f7801490af127461148538c763cc2010c0210029213e00a88571125211e22884449083089c7a9483d845a098225dc13702510a5e3e18504830f089410d40f7827204aa038c7d71105014e2ea87050c5d014615582af0626068a027c5d50c5d00961de83b914c9008e1e8842880431fc4447401f800600cc018826504ce09a44438aaf1041001e0c3826b0521001606880f68007001c0028003111e3e1c00380050006217c00f88611115007e42f801f108e20f402880230cca213c3fa88690df61f1c038838b04be2dba00fc007000a000c42f8f7710be001c0028003003e00847a180148043211c41e885909ba35ec14b8007000a000c33b86f509761e3c2ef838d0a7a1d7c3e485af0965007e7958021108e20f442c84dd00a2013c012801f000e014c3e287c71b1601c41c2846d0b5a0d9421387b90a7a162a41ecf2b10b220f400380050006214c42088971ec6207c24e885f0b2a3c64427885f0fea21a43f0887300a62bc4436846d091921b64278d5510da217c3f088730fea21a442380510cbe008c37d87c70e6a0e2c12f484190a6001c002800310823c4a430c7f3111d21066bd886107761dbc4238007000a000c01088771e5a2104409885f1e8630b2796c0050006001c01088771af621841dd8859092a1dbc41e8eb69e57001c00280031e55336e053829490b3001c002800310be2164796887090b3000c00380051136217c42787e11f1221ca42bc7f5111d20f6003800500063c4c41e88410a0e2ecc423483d907a3dac42b483d8a0e001c002800319b6357442c886d0a0e211c42f851510820c3c41e4f738e0a1f1a7afc15501d90a563278294869f0d3c0c7828a9eaf0ffc2824f5181920b6a7a2c77119c93cfe07482da9e7b07341268f849e3f127478f4295831a0a543a98ac280e301c44234f1f8b42139278ec16301ed30b661688689e3715dc5d34f0f8aee3dd43aa8bac9e0f0e143e34c15893a3052781c57717f538f63bf8e3c8047211c00f80231da3199c7684e6b8ac611ec3504da78e1616b43e64da39b4e21c26bdc007000a000c6bd8f1280e30e2c1c680709af7001c00280031af63d1400a4d7b804a001c002800300462df442786c91ee5351612581cc96f7149407c4863849a0732010c847052e008401183090559212e2ae84449093173c7354847800e00140018f13109e001c0028003108e00543fa885e908f3c7c14b884f1092014400380050006211c1b7837110421f1c66787c909761bd410e81590685211e0038003000a213c4238d7b1135211e0038003000a2dec41c88490f0a212c42382970042008c1568313106206cc431831510b6034415e4b7b9092218c5bd8507052e0084011884b108e0ab43c686fb1b4621640038003000a0c5442d80d11e061e1c6a24f0386de2c026d1c007000600144278d7b89023dca5bdc84b108e213c4248007000a000c5bd826f10423dcc14b802100460d6c1574b7b9096211c4278849052e008400380050006008c5bd83711042217c157835b1e792dee4258847109e212414b8021000e00140018023055a3c1c4368313106235ec43887eb10d22c7c5bd4d7b800e000c00282970042008c4258847055a3c1c436831510b6213c424885f0fc21fd4439886909023c2c42c4b7b9eae20e2431c84b108e0a5c16e8d7a9097217c78e8003000e001478188211e7e2dec42588591e1e21044248267109e0b7c14b8021003e3c6c086810b0a0e15042a1878d062e215c42988311ebe218c43883531b461f1c3e4833d067611ec0ac8f809b471e1c13380250046368a431c787009e014c7a887b906de0e1c1c4858b056e01c42d681b30f8a1c3c4314f5f8512000c00380051e06208479f8b7b00423c3c420801f1e36042c0868543062e20c4429854110ae1e342838849109e212c42c878704ce0b7c028804f004a008c1a2836d1ea2368e1b78da3056d3d4642b8495000e001400187c70f92164c7af8f511e313d7e14b8051009e0014029806b0b5e05642c583430f6a1a4410e4f1b8006212c78d4b7b809e2dea0c4c34f03120a3279fc85f000e00140018f769e07217c7878841109e001c00280031e06225c79f85410d253cfe4258f0f1082013c010801f00062dec0868f1b81e635cc0ad87c89e07213c42f8007000a000c79e8007000a000c787884110963c0c7be87731e0e21b418b883105120144027832306ca213c1a3884904ce0b7c3db878f0d563cfc00a8abf1e023d7a781cf0f1082212c42c884f10be1fcc436834710920dc4191878704ce0b7c0278025000e001400180231622)) (q (ReplayFast.packedGroup 6 0x10ba40dc04f11b6029c0ed88d7107623ec47288ed080e23d440d88c70cd22eec644440791b61dbc2f0808100f6013461c866511be101c7f1842e9037013c46d876f03b6235c3268bb4809f076c46b8b3700c2017c0318c2d11ea1d8c02788ed159e3fbc0e381c1118e193440d8e69176b06342e2883b11f6020403f8bb50bce23c435586fb0cc21cc240dc5e103162b84322881a95c312941e28bd8959f30b447a88cd107623ec7f581db11ae3fa4472852d0ec6020403f87ef0f1623c43188ace95bf099c15d404f907623ec38281db11ae2cdc07a818b00c2012456f8011002612941e283ed1aea1364313804f017e19a413a81ca95bf20ec47d870503b6235c5b9805f00c62b7c54684a109461d1256fc26515c223347f48feb15be0aea616c1db1b92235a0edc8e503b6311a5ecc4d31b0613620edc83b11f62f3447a87630df62f64472852b0316020403f87350e66198c4638303195218bc0ed8f5d11991d162db87c483b701fc040883b11f61bec39a8663118e1ccc3558bcd11ea1d8c5ec81c70e8a179c2f281db031a0ed446d88c904ea317425084a3094e129461687c48e8b20ec47d8bcd11ea1d8c3a2878a995300e41818bd911ca14ac1f08ca9119a102c355876317b20ed41dd88db15ca1d143bc88df09420fe457085e718bb2cdc62e84d299530c0c3b18bd911ca14ac7ae4c5d951a01ca5ecc83b11f6192c32388f5179a23c25b9c83b11f6062c0d58ff111ae2f64318864716e618a25eccbd9119a3fac4728ff111ae14ac0d5818b19ca18a462e865f11ea1d8c7ae4c5d98ba23c2607c83b11f61aac6548c0f11f131764728ff111ae120c0d5818b19ca18bc1f086290a5610343f7803918ba23d2672c83b11f6178459b804b009a1bec38288f10db6307647287e917f92f66472883b11f6234c5ec86fb18392f667f888d717b223d460188c70072193c472852b0356062c317862907c2197c6e548cf80c2017c031827504fa39a467288ce9fe306ac7f7c18b107623ec5b48c509fdb0f841f984e711bd3fae17488d2978f236c0c58c390cca237c3158495178d3fa63c3877b11be30e447a4b698df62da256fc0c901a22b7c46f4fe789b6135425283d89b97372c4784fe5802202fa7f1c42d07420f727f0c5c30c1d3f7e0d4817e9e1f0bcc7874ed784ea3b5a654c6b311e2197c6544e3d8a1238f27eec16d03453f6e3c085c30c722aca655c76f0ee232ac46d4fd987520ffa7ebc4ad0ebd3f5635c87b49fa7199c0e881fc9fa30d4c133828e9aa30f346a84fcf87c6312a7e6c71b0d453f2e3b58bfa9f930d143d84fc78cb21e427e2c17506853f0e257875e953b0ba41338a9c9f83029c14545a3819e168c272480b8962202a7dfc651165b00e417e8b2c953b0de454e4fbd8886158a51fc65d147d3eee156808715090eb61d683fe9f730eb420141f585b607d416a4ea79d4e100a7dbc12706813ed61dd88d69f67145c6134fb18d5622ba7d7c5430a7a031a7d6c6b30bc92e663b48b989f570e9c1ee4b9f8ede191c5cf4fa7824e15a2637c08100fe1aac3588c6e979f0e9c1ec418b979e062c47c8bd911ea027c3da86b918a12f3e628818b11f22f6447a809f0f6a1d6464d883b11f62f3c392878f1b062b7446d853d1f52136256ecbcd11d6120446f8c9b11ce1dbc56e4bcf831623e45ec88f5107623ec5e688eb1936120446f8bcf013e1ed43ac808100fe1f1439a85930cee235c1f18fa711ca14447d484d31bc6236a7d4c3a710bd3e9e5ec88f5031623e441d88fb0902237c5e688eb00fe020439a867711ae0f8c31887c50b26326c5e788e70a0e2fd439f84e09f4b1fb44724a73812629ca7d1c09301e53e8608a8113010e03ca7cfc0bb09a93e7633c8f9b861a1e427ccc35b04ee0cea345c6ad0d153abe5248eae9a8b0b5c6a282d49f2f00440604f9584321a9a7c4c2ad055205047c44f9384ee0aa47c8c35706b2016a7c7c2790ba60ab415486030c0a050422f8f89846a016a7c3c283050a221a7c2c66715d13e06189831500813df62e2876f0ead3dde28c8c26973f1ab45cf4f6389423d8a7b5c5d30c0d3d8e29984d29ea712c425788869e8711840a2805a9e5b09dc77d4f2b86ba1eda78cc7b90f6a0d7c53c4f1789320d8c3dc4f13837e18a277ec87512d93bde466800b001200344434ef38ba2174c4434eed89463c5c5cb4d5b8126356a775c8c300160034004885a9d97099c3c38771182d393613382df056d38ee3ae82d305ae056c0764e1d885e3bdc21540c3811a030a6f7c141017d2b16372895294ef1a343c382b7057206cc06889129097247c4a8893f12862afc4a0468d93b6329c4bf44b3883a2e2224fc1ed035619cc473866711d619f446b86790f1a18c404f804b009a1b8436d87b9093e027c33c804b009a19cc36d86e10f7207b4473866711d6170c33e88d70f1a18c403080630f8a1f1c25985bf03a2004c0bb85dd02ea1aa4425875e8b7f012c024838506c912ce355806100be012c1ad85bf037209d410d82ad0966176c40d80b514ed12ce354875f075e0234262855d09da12ca24fc5c30dc61a3424f88c90c1e1e143c188cd11be38fc13a85330ebe1846156808d1509127e2e1804b00920a241b286110c1e0f8c3c288df119a0e1413e87c909da1d7a1cfc39f093d000e0018ac49b53000c7754d9b8006) (ReplayFast.packedGroup 6 0x15c2c640258ed23eb200dc01b004930763c18eb4982700b477a4c0f84d23b52605c02b1bf9300e1348f5897fb1dcc7744bf59ce239125edc3a71aa11d363c3874c97b31d6c6b4468b8b8a1a2a2d1c77f0b452d563c08b5494e31e1c5384bcd85e63dd20c4c2f103112f1e3658ec2975b1dcc5d64bb58ee63a6a5d5c47b1b312ea63c38da496631d645984b9f8b8a2e7a5bfc77f1e3d126e3b9849a96e717646ce4b6d8bba3e5259bc27d1db52c862e88dd295c711c47ec45f78bee3ea2420c17b1081061e0b7818695c3023c7694add8092002c004800d10712b3e024800b0012003444748fb96da23c247cc08f1ebd23c60248009001a002c5c048ed861e0c2c4958779127123ae0248b2091cf002c6a948e593a228b471e89e291bf068430348db861e3a8246bc3d309b1234e0b18004919f06ac58848c7801e066c54248c38eda0d4c0eac2df18a501260ea8c5111a6012447388e51936320a41dc379036639323a2c3a509420f5a2dfc2830ebd127e0d985c71de1101e250875e873713bc3c742cf8f1e075e5ad854683170ebc222409f84fa0e1416940818b3613a203fc27501c20c1c16b407d8ee630d203dc275150a3eec0078d4480e7324c3af40638ce6017a030c3110559017e2a0804f862e1e52026c1770395012e335878e809301cc5d5883b11f6018402f8063009201fc734804b179a3364203404b809223c45d5809f0bc2012c02686e11839012641d88fb1756013c461839b1816012463b8b5115ba236a024cbab107623ec1cd848111be2f344758c0b0092062c3af8081009e230c03e807b00be075c16788c70c722fd45d98fa30219075e5d5883b11f60e6c2408c0b013e1ed4024818b0ebe017c03181d718261e3c25187250e890e6e5d5809f0f720d14024818b0ebe01cc040804f1186018402f806311e201fc734839b11da1e4c16e83171e02231a1cdc06300c2017c478807f1cd22eac04f87b9068a01cc04082cf118e0634324839b05ba3b721cdc07f059e012c41d88fb1756027c3da804d0bc21b6c024818b0ebe1ee402788c300fa01ec02f87930f22042c29d854301261a0c07985bf1ee50b3e41d88fb1756027c3da804903161d7c3dc804f118601f403d805f062e1e4c3c8810b0a76127c04980f30b7e0b4a03fc049175601cc02788c3062a31dc5ad8b5111b618c42a188d700fe0ab40c08c2480ff2eac02788c316a2150c46b8c7711b60eec283804903161d7c24980811d7501ce5d5809f0d5601cc5fe404980922eac02788c316a2012403f809b009e230c5d58c7711b60204283839a80ff013c4618bab00920c5413d82cf00fa01ec02f810b022a14ec079404983aa2eac04f883b11f61ee43da86ab00c6018402f8e69059e17840258049009a0d941418327034e01fc46383c111d62f347b986da80ff2eac02788c300fe01ec03083171fa6081a167cbab0102013c46185e100fe01ec025830f04ea09fc14088d3034e23e416781fd119e231a47ccbab009e230c03e807b0092044c0858541018923d62898c8491db131460948cd82de068a464c53f09a9206e10c86a28bd312a457142a386e22f6a040c04f11861d8c65588f480e720ec47d86b318de23c2027c8d3009e3e9447c404f9036313c478804f11d6170c41d88fb0bc22394030805f00c62cdc60587b50f721aac04088d70c6e17a403982a30bca0ed45ec849309422332151c5e1009a1d8c3b888f511923f9c15187928bd3013c4758c4f11e2206c04088d70c6e20ec47d85e1166e1ed43558c0b0b862394030805f00c6179c2f4873f0ec60ed447a8bd90902233625188df11c2227e2ca8f76810320ec47d8b370f6a1aac60588eb010201cc29e88f50ec618d45604081913e2cdc3da86ab11d6170c040807b0f1e10bc65a88f5076a32343b185e4913f178459b883b11f6302c57087b50d5623ac2e1808100f6018c318867711ea1d8c56085e500e60ed475384269037239446d8521189e23c4466804f11d6170c40d88f5175218d43b78bbe903720ec47d8c0b0ede227c56e86ab10361e3a466c8db0ede313c478804f11d6170c41d88fb11f231b46378407103718c433b8fb50bc9101e41d88fb0bc2020403f87350dea2dfa0edc00f1035013e47281db11ae101c47a8acf009d206e0b68a84809f101c47a804f03b6235c41d88fb01ea178447288ed0df63222203c407178e2dcc6018feb1199101e0ed88d7009e20ec47d8bb50e0a101c04d881b119217841328c2d181e18947f74c0f8cca062c040807b00c20134315842907ba004c60781ca985b206c46481db11ae19945f64b7383b6235c61c88df16e62f1c60188cd1fd22f125e3c1db11ae013c41d88fb176a1c14203809b103623242f08bc71fde071c13a8c0f8612344a5e3cbb503b6235c61c88df0cca239402788db0a421784040807b00c201344668fe901a22f1c31281cb0852004c1ee4bb5809e236c0ed88d71872237c24a86651036232447285210316189c5da866517770c243c84bb5919a3fa40688fec9037076c46b8b73176a23d461c88df1036231c60188cd1fd23fac0688ade903720ec47d881b0e0a2ed447a8bcd11e2303c02788db0ede0bdc0c68649186a1d4c2f34bb5907623ec40d8705009e23940ed88d701ea17843c488ed159f198464448ed8316020403d804d0c4e2c941f6854907ba))))) (q (q (q (ReplayFast.packedGroup 6 0x34de0e385d900161c3c69b4d8f8eee422c3bc8d8f209d42ae00680090016226a842c7ed13c5363e6c79085071642ac3e28a4f0e1e1bec84790ad9db20024567800b1e1942ae842838b0b6236b476c90a98fe62b3a842cd8f04ea1ddc16d9085211535560e48d550a09363e3bb8d8f2115429e3f9899ea14b1fb450b50a382860302130c205040608ac13050a184ea0c140de4d8fa09a039c8488d8f213e18bc1fd84fb1b960e2c3e5509f8bb2175c0184d8fa122413407382d10392363c2d887caa13b2a14060909b80aa068a84cc46b07f9425e23b87c4a12b066c156509383920e2c16950918e1e1c446e5504d8ef2265c3bc904ca11f36b42558504a11b1ddc845c99f21131fcc4fc5087808a1514088432586920c92842c1c911ce1c3c3e35083892a1dfc3ab50818d4a1a840be821aa0ff333c3e387011b9541ee3d9907aa0fb02dc155507b855602dc53c5077a0ee159283cc4a3172e41de2b1811f0876016a83ac4af096220e2839cb5b16a2150c3415071893a22da837c30f061a0102836c5331931203e1ae880ea0d719f429e830d0f2941a62ca88b6a0cf1eac3d48980a0c738ec0dc8032a0a729fc8299062a0cb14f458950638f6e1ed4830c5851b21417e4cb87ed13ad4176113821ea0b70e2c7d45059832a181282bc193055141563dc87b520a71b3c6c84dd98c5237643154215842a002a828c4a1209f265c826c7f313ad412e3ae819706c20aba824c7110f8d41160e381b90d0d3686822836106c63682822c75d055e4114264823b0f75411e1a08157025541163ae80bd055d410e32d88faa0831eec81fc35f06ba016a81ec7b90f6a0d7c11d4da18eb2016c11d8da0a0773c6453f903986ba2aea81bc12b00b6055c1ae820d067540d63b4876d129d232605788c89e8727fc2b789f0809301247a14f8180923e027c4c0491f113e4e0248f929e33012478c4f8f80923e3a001c049000536a60248da89b3701246cd4d91809236426c7c0491b1d08ee024823a9af701246bd4a7b809229ea5aec04916b92c260248b0898eb012463a4d77809235da5ffc04917fd35560248d549a3f012468f46d980921b62606c0491819002e024800a80130124004400d809200326d6c0491b592aee0248aba8d9b01243664a8780922a1a5d0c049174129fe0248a7e94f3012453c4a6580922992055c049015529760248a5c8083012402040438092010a527c049149d016e024805a90db01244364499809212621a7c049069d03de1a0833b02ae03da1f8c3f10c5940ce02488e70012003400580350c5940c637d8b690c4e0fc4475502f8d721a92816c0490afe15ec02d502b8eba129425382ad032600c2814c0bb027a04fc77d875d09a930162e28c04a04f04dc0954ecf85e63b3a812c5d10ba6222a811c0491b221edc810c233055d3976024800d1cb9407e3b6809d051d333602485ad0b5e333280dc049203616cc2d88008a03b164c3e4501b809216cc2d8800b1b5a222a80cc7c7188e0b6a80bc04915761b7280ac75908be118426c501380920674771860508be3e22808c969036627e2807c4ad01d53e460248f90a01b05141b5500b846a08cc15850098092199421484250a860102730c0490f8e1f14594815f07163982803c04909321a8a72fc049001a397a628c04905ae18ac6288628a00b11d4254856b0bd2158c74dc1391d35400e80089ff0fd2288a800c7e30fce268a7ffc08701d534860af8d20988b18e42e1877118893ff63ad862b1ae23fee12681ca9ff314446134ff78af615a27fac7f512f13fce35386a10492086a7f8c0490016002400688209fdb1a847f686a49fdf012437a8c0d0d4a1f1c7f6c5dd1fd7091c10d4fe9809216042c18d9114f53c5e0248f170f693f8e02486c916722d72777c04907a6395c30086051a8e1184119805a9cfb1f4c4ac47fb83663bba08cc75b0eb2057473e40a188e20ea422240858ffa1fec050811901092b4e3348ad29fb3039c16d4fd3832a367a7dac01101d93ea638887cc9d37055474d4fa58cae18a27d1c65b0c513e5608f83409eeb0e341c58e689edb09643994f5f9afe254a7aec15b013111fe355847f0e5907ee02481fb00813d66234844e9e3f22bc4a24f1d87c229b2787c3bb0c9e1792780c6ed0bdd3bd63768fda9dd3142c6134ee188860ff276ec3e30bdd3b6e4a0826f127d3b5622984469da726140c689229d870b7c17889209d77056c1c74eb58ad6158c09c81289d4f01542c84e9b811e04a2722c0490f9231443e24dfd8fda250a6e9c6370c6626e26e5c0490012363a6d2c18d03a936762e18d9c958b255456289509b3b183431c8633126d345e68b89c50ae6279a6ccc8af1371360e62d8a1e9ad318cc1f183bb17e1358e1dc8bf6837b06f41694d53814e0bcc78e4d5182ce05a409d803f022133960a0836c99b30c341a18175039932d63d68eca99370e2c64d4cab8b6232a638587c499371c343e34c8d8a123062644c24f0e2d29c616f8a70990724ec4de8b8d123531de1718f0898df3d1449d4c6d8092002c006800910e13176215842d08ae0f72629c7eb132931460ad8a4e989f15bc5d64c47849a239e02488e698732e6c48b4c358d660f02616c2f71ed930963568ee097eb1dcc7874b998cb22fd2344c68917311c561718a708e270a046b1458d8e2601bc38a45898b12) (q (ReplayFast.packedGroup 6 0xda487a90fb225b4474780912ca1eb16b438090f4a25b28a43ec8a00a23b280c51587e514593c063e787d313fd2bd612f873294c327e43ec8a148b1b0a0c2c684a315460a0c886858d09462a94776832b0f76047c19b8a61223a169c2398b6d1e0219f41e78af500b53c063188f012231415e1899056a23326f48968a249e0344645138a13143628244ef912519ce3c0288ec283221a16342518eed0656047c19b80130ac610cc1ec805b0cfa2bd657a911ca25f283450b893b188a2562895ca2d13c6166c5005121944e277c2cd89fca23b01bc13182368b1b443453080132242174c33883d70b1a11442d38b6d0b7e124c3da911ca24f2f5c30a89b707c6277288ec5930ce21964893911d0a0e44a489589bd225b278c50f8853142d44ae3388659223244a64ef8a13224a29b2893d11f137a278c50b8f771235449650983e3137144868868a6100260ed4318836907b62db43328c6b223e1ed48904ce78efa339a635cc6b140e171c5025123a23e44865128a1f141a274435690eaa23f445c88cc7d122314476037806d17660e5a88dca2d143e2f5c50b51198fd2280a88bca270faa268a88ac9751e52246a889c78319cd163688885ff0ba62984141801307ae18842288b6d0ace163419b861f02fd44462e9828319f5443e4f0859b13fd44363da9002a2172f34488417982f21d7a884c5d90b7d2986141806f00260e142d690fb200629842e986710bfe1964339875f039e128c0bf83d7066e11442b34a618b5a298400985ad21f6400c1c2828300de0ed431883dd06d20f6c02c8b6d0ac6159c332867d0eb2124c2548337039e05fc0d490732212289450b8a1f141a274435685c721d5442688090ffa1fe441e3f591058fd2266a881c7690ed6271a880d1012206242428a89c4a2071424287890ea203275c4e08521121543fe50489cd13fa15dc66950fda1fa1e1c3c289daa1fb25943c1896ca1f743e42199040a1f3159c19587ba8c4317fc2e9828300260f5c22884570ace11f419b84010c4205fa530c4a314c1400e8018a2514521fbc50050f7804225cc3c389e0a1eb158c25183dd07b6115c209847ca1e7106422b83d6a1e329f415b50ef80b610ec6064f9584ee1a8c35d8a871f223e52876c66d16693ef62578fbc8de31d642e6850109fe11dc1d641b183621bc430750bd801642f2875c76f0bc943a63b18bbea1cf128c7768be50ad143962be84a31aee1ed435f823b026e0504776856917ca1362871c7330e5a08f4111866f04bd43865fd84b9092e275286ec7050f99436e3ad82aca1a71734313862f0cba072a863c4ad01ca1412846c5cd218d410e05d8e668ef7173432e86288043410c010877b12bd410e3bd80210ef1363e2d985b111cd1de63f9896880431de4010904e9a6f1734821477582b209f41a18d21044e0872010d08d00421dd46c78d36a1a31f2c86a82db209a3552867c5b30b6239840e490cf0eb609fc86b862ea19f072416d90cf09f62dca730c281001207247ec4d37a1a216c42d98d3701ce0a04004838b203134de86885b10b66434c3e38e61070a0e2c7ba908f1fe234dc4788acf0b9a3d1441950d3a1a216c42d987110df636b469b90daa1a32ca43e487c5211e0e2c1c686fb1a6e002486d508984fe01923bbc7030f8d00863bb8021133e1ddc0109088a11f0e2c1c6800c852f135c6a380be80430a5c3ba87790042413a52bc66907da295a476c66907e100860e088ed1e7e00842ec8d3707161c44586862f09f61f2a010c1c111da3cfc867838b215e434c847862f0c5a175c3318020a11f0e2c85790d30e1e43543e1800d0a0a128444b48ed83821d6c140827f21ae18bc388827f05021d6c0e0862f0e1e4354847888f00ca1fc63f98ed8852f1dd46c787770ef21e2425a88ed1292254414b81c121ba1fc42ec90d1219d1fc63ba8d8f11da1ddc4a881c10fe2250a86ecd8f11da1dd43bb8951128607043ad87f19f161fc44aa48ed91da42321fac00d07ea423a476c7750ef2070486e8669052e0fc4476871121560e3487082db161a0a0452b83ed113543863ba877921ba0a5c0e0866907e223b438890ab0192037448589970a4e1de46a989d691db1dd40e090dd0cd20fc43bc829703a618b431483ed0eb6176444d90df21560e2c84982db11da265c064890b13ae149c6a950df871a038c16d43f18e1e0fc214bc66903820fcc5698be314ae18b43ac90cf21aa0a5a86ec4b50eea1de43c4904f21ba1f1c0e0871121aa0b6c58682d90eba0a0418587c91b5a15345ca50dd83821e241c5838d1a6e42bc86990d11f1618bc387800d21b72b3c3f88014a1a30e341c58d37215e434c3ad90d0a1b30e3406e82d89f171bec7c54c0f814e25e460789a6a1af0fe401a50d581d24242869d0b90b620022868c5d70eb2070484f8b9505ae0c2c2a650cf9e7e0b6c7ec9091213e432c0184f3f871a3cfa85fd0bb217d4336623862a947f173451f50cb87f218ba864c0e7213d431e32e90c5832a2ae2861c7e3144d430609b87b8a17f057c23d824f217b00240068882a17711ec0af824f001542e607384ad0a09363e6c787758eea42d285bc7090e0e372a85ac9a90fe6280a859c7350e5a08bc12f504d8b6603a41c6806b161a18948478505095a01926c7cd8f19964132398c6cd0e6142c62218ff2a15f0fe41fd80090069) (ReplayFast.packedGroup 6 0x44ee8bf9107227545fe4aa87eb128545c620d84570919309634490e702ae298c251856308a20e8c61246898f6a1a2282bcb9518451a2682b831f22e21a2488b4f658cce3d928bec009002945ee28e89d6a2f300c46a2517590e22c544414689863e1a2482b917506d219dc1ed84af074e15a48bbc3350ebd45d68b8912ca2e71f3c72e5171a2060da489f83b50c6245ac006800918da45b643f88330d6236028afc1b314dd415e3448369063e45342b48127066a457c0334a3d947a25cc16f89a4947b0b9451e4689863e415c3da86889fbf289c50187ef14551a261b4913f086618c4344916d1fbe44b48b7c677222d45b61b485690ace12bc25484b118451a261b4916b076a355c344516b8b5a158c8b4c4af096201a2344c58d0ad2159c006800911d631b43ac87c310fe20cc31786889aaf00340048d5707b9459e4d8916593f2458e45189d6a0af1ed482b51618ede1d945055151a2a21e9c3d18988a2a326443d58a20a0af0da418f914d0ad2158c82b9151222d298e0448a62a2bf0e9c3af51519b2601ac7ef914d0c620e2c2d490030cca45428aeca25134e1fd45004d939b26263c3d58a1ea2a3440c8a8898f143e274450b897513c609bc8acc49515f5454663583b50d5e025c8a883a700cd454687e875f04ca17944ec8bef138d453625784b100cd445e88f9116a2731d243be89c9126628144a88c2d1225430e8618a2b0fa2288a82bc24f0482339c3994fdf87b60f7c0088d5699cf106c22b83de8d03015c02c836a8867104c1d083da863f0c7c3409157001610cc7ef914d19cd3f7e2e985ff1fbd339e219831f0d02455c005838721ce0cac3dd84a3023e0a0c1208247049e004c1da86312272415c8a88ce7222f28b451287df134d339e88b8ce6a1ff43fc4bb87851431415e552801322a2415c34183cf00b6065c11b51518cee1ccc22b83d8a27310cc34090e706561eec18f915700160e1c8964433863e1a048ab800b048e093c47584a3002644e42e985ff07a60f54351817f22a22f9413c827f21ce158c21981370f76456c5b991590cd619cc2a085332232212c8838a13126e25c448b8d1113bd45668ac800aa1871f3c861515b89e60ff28acc241049e12348aa515782be055c5cb42c7858e1e4a8aac73320054546251800f22a1454e3b885eaa2a3135453190e6a2971abc8a58a0ca29f09041278732a27344e48a6c5dd229144e603586810946004c00790e70252298c02b8c25a27a0f62340c31f00261a0461285d30bfe36147ef800b024a057c2b38be5087608641eb86a30cb619b438d4fdf8506092c748c21302fd36161c38389001530963408283063e004c1da863107ba0da41ed805916da104c748815f001623ac1098387227219f433b8c25167a451c7ef4c25a206361488b8a0d143e24ec6128a24a22f1f4488b514b943e1ab4512513982be002c1c3912d0b7a12a489c51478eb244e63dd832b0ad143e62e285ea9d232db431890f90ace0494005824f070e2dcc635912d0cee448a6c2cd8514591a06009800f0d021d642f983dd06d2015c74885628d030c7c8a386810ce244e28a4c24f048e1a8a340c31f228e106c2098013076a0f741b4913f00ae10cc02c800f001604a412785670d421a042b484a90b7943fe3be878112d91a0600781290ace002c120824f0b5215a43998b7309261ed434081a9151319f48014681a20631ac31881930d0241cc88090ff1511440e8818a0d0ede2742544ca0d144a2a2450f514780260f6c1eb85d30bfe015c2288433886644fe0af81570acd10ce007800b11d604a412385690eba05fa1ccc38d0716002a18fc31f08660e6420e806d0946003c77684d514c704d40944399863e298c2198399227d451602a821e8733128c036806f073245062e99140a28719ac896514184fe1d7a89fc06d063e10cc009800f07b2015c0948eec9e0344bc81a8d851e021f4c4fb4a638866128c531513d883a135289dca1b1412289449b86b1183543ee317862182ee1d7a219c0130c42174c2ff90fb08663a741eb91398cda4432629c9cd18a6274289bc111022604ec0624aa380422a8c4f05135939a12544ef51339396171c4e45011a02224ba898c9cd12aa2c1c48b5127895213f288ec66b223e446287dc31f00da01bc87d8394a22725fc24a897ca223107420984fca1f718842ff85d3063e01b4009800f0b1a04a402b81370f763a7487ac3d715eb19b48014aa380421e0c50a4621863e01bc0368013001e0f741b4805702520e542c6c5ad0acd0c7e141862109462a8c310858d00260c7c33b83d900b2114422b8af49f6728845168689141d2bd6251856308f619e457a4f0198d640d42f5868912a6063449a4ce7a06a3612602d11319ce279218fc6211dda0cac3dd858d063e44b23b0c7610ec62832530c76918090c7e776811f094601b400985ad21ea10cc23883d9083a108433d84fd070a016c0b384d5063e3e8473a81971f2518862c680130c4219dc33583da8c43163489885d30cda195c89986210b26169c3da82830ebe124c88e8a611e0228a44de8fb313c518862c691312266004c33683d708a22db432b85ff0ba60a0c31890fb2222159c31083370dc605fc0d5911d19ce449c53051338cda16b438091110c4144c62c6801307ba0f6c02c84570cf644c423d8af580de2bd2898c0130b1a))) (q (ReplayFast.packedGroup 6 0xd741af832b1d3e016a3cdcbf11d5e455c3f187d1119246bc08b831f0f360f144418871225a19dc58a479ba2ae164c251836f1d6234ec2b486e308f642fc19b8c6d0f361a9c2ea8add0efa1f025f8ceaf22ae1f4446481170f8616b45678a490f6a3b643f68c6c91931f44757915709461f8c08b831f00de093c1c3838117e234ec758841d0826232426a8fff15a216f23e8ceaf22ae128c3f18117063e3ef44058b970ac6019c419806906563ac43dd8c6d1dda220c3e880150cee3f2c72e4eed863e045c3f1880b1f7a019c0349157172e0cac3dd8c6d20f2084425185630c623bb434c87c49ddb3ef4033915700d200cc01a805315ba170c3b483b50d461bd47d680149d5f1f8c08b831f06d244fc7d38a5b17e234ec3e190bf08f6003475791470d4e0ca43dd4eaf87b601a443891731aaf19dc332871a9a771a843528759066e15a25f8c24f1492019a52dc5630ace1d6419b86a68fc71ed452d87e3079a0c7c1e99157022e17cc8a483b51a762eac004887117e244b4335911e97e31f8c8ab811714b617cc8a4831f076a0f341e98d3b1756002443d803511d618c43e185a900a61a8c44d91711db22b7410d83e30a22088c3998bf1002934ee25191490c622e5c69d8a630252135402a85071fd61a8c6ab8394987719ac61d4d579a7621ec0188033006a158c22085e900a61bd444d8add002a0f8c5f88ed88fc7045c52d85f322920c7c6ab815f175600340048a890ce219b400a87e30f6a31b23f1c15f00121f8c72e4d57822e296c2f99149063e3ef454486710cda3abc69d87b51aad34ee2588d3b00113abe0ab8065096215926abc87111161f8c00a4a89a34a464c1eb4a5b8f6a2a2418f81171aae455c25191ad14b600440048eed08f6298c89e8eae94b72a2418f81171aae455c52d84a3230a10741e291871845461675885690252015c02a8bcf1fe5296e544831f022e355c8ab84a314b631b418f81171aae455c54484a314b60034004883311d600d46e585e91fe246b43e18eaf083a3f2c445867d0f2620c416e8d4d1cd246141c74fcb801a3f2a757ceaf233a0f628d6c4a30ac615947588a6322792a2618f81171aae128c127867f14923abc21d8067083a106c54484d4a33f1d9c3b1894e951302d41208247049e1ed4399919f151206926abc369227e19fc6ab91690ac62eac23d8fab233b01647f64d5786d2355c006856907ba1d648c9c0591fe519fe1278daf1fd9045e3da867f022e17cc8c984a322ee439a8c9c31f0cfe17fc08b919d232618c48d6866b0cb219cc33891a5236a445a8afd0ff110e21fc00a883122be20e28dacfa7070a45ac77b800d15ba397c43f801523671e148af51ad863e045c8d6912ca363202c8c78562a33b01bc1238241229a2f947d3856900ce0cac08f83cb233946be00484731f4f12c47d351ada3260e1c8d685ad199a2b3c3f38c6ca35b0e1c8c9880b231e45ac5678c6d0fce3972894d135225146ae8d589d10ee625628d5c76d0ed6251a8d4c50509fa14ec5704491892211f2861d0c3145a28a43eb8a24a34f104c89351a588a20e8c1eb468d92ca1a3449551a393fa27e44fd896922be24ba8ccce5d1f971f9476c4e878a1215dc7e54117a32619fc2f9831f022e0e441ca806f229a2f948cc87bb0ad204dc7438128a33f02d40598367233b08dc02d5199822e19fc8c8811722590c960588098864309d47dd82d6822f19fc2f9831f06de0c841e684a321ce045c872875f1b26099404a888f10e20c944104321a32619fc2ff85f3063e0dbc19085ad0f8616a43da8be511d631bc6c9862f233219ac338919d0ebe15a41328095022e298c6c38057026e3a74847828705620c5488c919f222625fc4ae897b130e3be448151a1939627044d589c910a627328cfc325220b44144d1519d895e12c48c08870a3330c8433f85f30f86464c2d6917117ca1ed418f91990ebe15a404a919d050e0e2c8478c6d1db21f94666519d8be632e41c79155848245528cdc9971326267c42989a2a33312bc2589197911e21c48cac7ed1125464e0368be5227d4646335911686430c7c1909191095e12c48a68065071d46462b2856302ae2f94357c06f071d0c8633f85ff0be60c7c1c686af0eba12bc2588033005e00c48c782d70ace298c0948057026e04cc1eb8e9d055e107433a810d06411abe3af85650ac602548c746898fa6224a33fc689094619fc18f90e7024e463c2b1832b0f760cd48ab83b523221abc1cb8067074e31c2778c1b31de11abe318838722d600343575191870a128c896875f074e308c2998b94a31f2f941d180688cff1ed433f518984ea0ab281ad0352311463638a891aa3171bb43e05189941a1dc44ac51878b4e00340048b94a30b13545668f9f016a03b2637c413230519fe34491570cfe0e5433f8c6f222d460e1d083fc98df0904127806f184b45c4399467f8d12128c18f83b50c62439c0ab8c250b5a1f0c2d488eb22e219fc00680090d5f31b443f88330d621da46bf467f82ae298c1da863104820e2c3998c6f00220e841e283c9074e04a431781370cfe3f9c3af878d050e446415881810d5d4606883913b93461fb44fe46af8d5e31ac89d917f0ed217928bfc9b3140e281442989d8a277286c5308a0898df0ed43188067012a400c26a80970f1a199c689913b131e28344d38c6f12b1) (q (ReplayFast.packedGroup 6 0xb362d482cc857f045c22e84210be617fc15f91490d0e34bc612866b233a3a72688c95d124625044c3897f1a22240a697c01317e22eac0af800c8967132c2594c258d0e108408b90bf184931be01781fc984b2e243368e9e8d0f0afc21085f3229217fc08b845d0fe22fc4343866b0ce619c474e804509461344265857d0ebe3094637838f1d7605440868f6e98df447c1c74c25871a3bb48c08c6c8fe315543e186a08d0f045c15f8bf1223a10842f99149234e128c1e9857d205a1fc463786870cde400a343c2bf084217cc34386f50d421a8c2208223184931be2f98d2f0cba2a343828c6f009a18ba3f8d149071a1d7c77682811d2e1fc472e4bf1895e2fc28d3d11d0842045c5c4866d234315b48c2511f8ebe35e413d8064a23b0afc21085f32292045c254875f17e20b34265902d09fe056c0488d3900612fc6008844317e10b365c484b3234d0afe21082cd057e3f7e3358e9f95062c544fe87df13352c563ee87e113452a0e5018a5f944e1fd44d447d792b62eb448e42bf859a297c0af8b15059a0afc52f815f0b4e00348b8914f1fbe1f5c51187dd13fd1f5e3ed87d713450b3621082bf079a0f1c1d080130022297c0af81170aa617fc2f9845d0ada0ed42d487c30b5a1d7c84788eb001a45c4143862f229e000c2c88143028a0ac480183152342440488c876b17f6275c3f489de857f297c08b8553084217cc54183d3099615f415f8e9f0cb244742d3875f07fe0b342804e9f857e045c85f8a82857f045c541857d099613442bf842107a6297c2a985f30b5216b48b88e9f0ce61e4c022875f057e057c782911f071d3a7e801815f229e002476c90a91cb92a0e52f81170aa610842ff85f308ba15b45c484b31d3a104c3368e9f07222a0c8c251b584f209ec5ca4e9f8ada16a48c24a5f822e297c00884af1d3d464e4e78bfb13c1450e0a18145055d297e08b919314be450c8cec57d222d46661829188a287297c08b91930afa450c2104a5f822e464c2bf8421094617cc52d875f199215ac52f8be4a32710842ff85f3022e11742b68b8909663a74209866d224e46128c3c7670eca251a8c2ca31076a45be8aa916f22e727fc51187f5134945be69d904ea2ab27348a3c693138934ee3b28bfa8d271fd44ca443384de2bea210c117086610840af85550cfe1a4c5248c7188f60032349c433022e10842aa867f02be1a4c8168d390afa11741da863107b231c488b857d02be1f0c2d680d9001231b42e09155106531c633b912d02be16b469d838e8d2711745c38fab00262eac0064421822e31c48b7857d08421a4c88b4d39841e002c2ee8d388d2715f433b912c8843045c2198c7122de0f14268841b0842107422e8ebd076a451c816857d09461a4c712867d0f8a093c1c78ebb0f2605440ab810d063215ac6bc86990c8a0192712c57d20050d2e1a58349128530ee04c80648d2718c41c6838b0d26199461d870b0732009261dcd2b1c4a0096636800915ba005441985c300491a4e1c5838d0f8a1a4c3858699187545be1b48b87002212bc5f8514796a610ca69dc38d071631b4004919898e311748b983de886734ec8b7815f162a045c69d84330afa445c08b845d1d7a10cc25184cb228e140469d8677179e0b34638516f9a76045c219857d228e45bc08b845d086645ce2518eb107b200445f8516da2ae28043f089a6a2af1f543e9899aa28f045c2198d3b217f15f48964d3b822e10cc2be84cb094611741da86311a76057c3e185a90b5a31bc47591711f9642fc8a3800d001231b400583d9106619dc8aac0250029451e3c9824107161ccc8a3801100260f141d3875f0c5e0a1c1898682a28f0f6433e8665230244f64c7912392ea269c50b8abf1275447e3af911f0c8a0244861511f80ce03cc13c90c3821a0c6285fc5ad0f86057c3b09155200331b4006800b001245b27e5c5c10c5e31aa69dc4330946045c69d80111d3f0e8c5f84d3b8866128c52d81170afe11741ec855d1a763a7c33287c508ea15ac04b81289ddb09fc14080689d5f280428989e29d3f0e3c34987c50e1e11d46108bf08ec31d845058769145134ee52d8be5187700245f8c31f0ad5296e036815717ca15aa349c75f04fe0a0474b86931125157612787c48867045c22e836908662e1c7d583df002212bc20e831f0aba296c2b54b158b7a01bc1ca42cd859a0e4252dca5b02be12bc1ca815f00de16f41c88a8399f60b342804a5b895e004c00885ad211e23263cd87b68fc71254669479b9b2232b22aec3b5022e11741b4843319ce2e1c7d583df0aba18c43cd86770cca31ac891479ba25a15768818011063e12bc318856b02be1f0c2d688eb001a18bc1208c6b0e66452c8c085e514190c7e09c81570251045e18f81170fc61e6c2f99149119215741e684a322ae2a0c52d91af00d244b433586590e362c543514a838946296c3e18a830d45296e2518b97066a2d22464ce6f06ba0d7c194805b08a21a9a2aec79b0aba2324338912c919323243f181170f3617cc8a4855d234a34ec23d8c3b225923262ae81170f3617cc2ff87e31f7a296c21d91a51d3a19b4861455d8f3617cc3f1811711921f0c69d86a30aba2c561998b4891931f8c1c481170f3617cc8a485ff063e3ef44058a5b00d221c421d91a51d3a19b48008e5c8fa33e44157479b8fc63abc251879b0f76) (ReplayFast.packedGroup 6 0x9dc0128f7b0ada11742598b8717123e442ff84130ce219b463282af0552450c0938557018203fc28191849ef7086c59e8f7b07b647e430c4f1ba206225c43888931e36226a6c3c00b1b0e367c11f8732a3f7368c44551e3939224a44e58ef512c53dee10d8b3d23f61862748cb050612478c7bd4e1392c61dac4ba4d879d22002a30cc21b167a447a20dc6f521dd086e30c841b043510864c28923188a261a166ce131305086e21082cd1b0e086a8fec92112d624fc7ad896e9b0f197c88b421b859a48142518619084247f433b91311d62015c02c845d241e14cc2b185691cf6361c2de800f012e01bc37b821aa41f128c89384d48437086c35241c983920b4a906d1c31a894816166861907b619dc8fec421222d464634082a88c3318648728619059a19c45c487b49567247c559893e9be326844b78a11157e24d2544c991143237c449e4619859a4644210c2cd004a47f454486590cca3ac41ec83db00ae117425184210ebe18643e351fd859a2ffc3da87b708ba2e1c53282310be63a72544c2cd004a2a248fe9204a4172814499899f1e8a2542902d20522f548265048937240f268c7a28954a40b128c33b91310f923ac402b8ff70f8e16bc2d6870304c5480e45d8974a40324dc4d188bb12e147fe498899d157e25aa8c4c275061246243af81731a2547f616691fb8cd645ea544c2cd15120f6c8fcc67722f547de24a850919a547d6500914d8fd6266a544c2cd004a17cc2ff866b0ce23a745c491a500ae10843af87c90f8e16bc2d6914d15121c5a8bdd18122b937866f089ad22f627028f9c929132a47c655f89629c27384c49751db944a15dc4fe4cc9855e0aa418a80c088431d742b48e7b19910b3621091db223e15f45c4866d1d3e10848ed911f0afa0b328f7c8bb12e547b64d889d713f231644fd4cfd9d2e33f423c83fe97e7285c4f18a2514022fcc4de51d1869647444a051eb81ba372a8f4c5c717dd0b664738dcb05b1479e23b83fea3cb023c0184e419c8226428f1c15d23c5443e8878a2aa3c705542b34e439c86274a8f0d0e30d4539ae2208e6a9c6738cc4d151df84ea0c141544f03932a269c4cd8f03132d2f962b285690b5a2f928eec9f9169626c28edc7b5223d476654b8914a3af1d7416d88e7239a00ca8eac9c513ae2534583890ea3a716bc01287c8a3a30d4c4bc51cf92fe25944cb83710d1947363ae81c305b5472e4e489c1138a3fe44d5514d8eba367c8a64a89a34a2a248de800aa37f46fc4b151c984de25ca8e3c8f116e62e028e2c771051d470e0438030a3831d8c4e351bf86e226528dec6a104921a9a7d6c5c31f5946ee4f189d112b22c1c48d4191832205fa8d6c06b0e35082e386820b0d45469e0918064a1130a0484451a18f9a46842b14dfd84f22a9211bc23721ce37f426a51a188ea2f928ceca0b0ee2255a8bbc97906f225728b7c6f5225908562ee82150d45457e2ee820f0d4d3f6e7ed8ef6a25f14043af80e70bba00c2893c5631bfa15a2800c9e3142e309c4de4edb99be3b6a7bdc2d505a600c40e18dca9c3f0df44b14dfd82b2298a697c3e509c134ae4ff89190a42273a172c2e5147a24fa638c1151a4a3dec08847619d620f6422e85628843447c20dc7b5064f15f45c342bf8b5a16bc3b0900084c7002409442378ac646b40368be483b3177c3bb800a834b0dc44ce41179bfa2532012c117057e108401284af07460e9c6388a5b034a17fc3358a471c3e07648d08396834b0afc0128c71095e296c1d383a3022e08dc2be81a51c3e445a0d2c2bf0842009425783a7022e08dc523902d18e2296c1d083a304c60e5c33c82410ebe06941934263870e469c89387c508de003211bc2bf004a31c42578a5b074e0e8c210811708ba0f7c33b867d095e387c0ec80550b22291c1ae8397046e06943af41d994ca445a012c421057e045c22e913103b200942f985ff0cb219cc74e84a3205a098c697402583b2045c22e842122620afc1da86311d7a0f741ec857d205a106c3329117070e0e246958d390049076608b845d084244c415f863103b217cc2ff86590ce63a74251902d04c6291c3af82850506457a131c38704c646720ecc11708ba108489882bf076a0f741ec84a309a215f4816867d0cca07648c0912e83b309dc3e8819703b1069613b81a4a26319ac33b83d888430afc08b84210d0e447a11bc247048208da712d13113bd387e257912722ed339e1c0827d1c3d108608b8ce71c4a1082638c3a7074612bc353914914920cdc2b5815f18e1108608b845d07be10746738421074215b41da916f1d3d46de7958a64a2df3a5c518916ea24f0e1c2d6800c99cf045c8938421074e0e8c15f8117236e299467391b984221a9a673c2bf19ce10841d383a1074612bc52d91a7095e453c5238396a2ef45dc2b551b7857e10841d183a119ce44b48d3c387071200342d6870108f94686120919d864e1d7a52dc15f14b538be71789d8a31b17cc3af41a58506069261dc75b0bba30ea210c1170842449e2be911fa17e280451487f3134d44768c689749a5716b43858d2aa17f1f944d287ed13fd1f963f28eed8fce266a74bc5a9224d1f4613b87d08843045c5c38b890cda108474f4d2fa292084435186a708821c6a612c15b1b951a1e532835d1aed108608b8b87059b2e2433682cd23410c9e1998327046d)))) (q (q (ReplayFast.packedGroup 6 0x252461ac6ad0781308e49489cb138e3d6c4a34aab939a28248fb89fc951f1e0c62c489b99ba251c3b7894e90b325ec49389b512c222ec4c945618492158210dc21b0d0d1fbe2d685af20920032343d173097729a43f987ef134512ce3888e788437086c344432f86ba2aaa10dc071223e299410d85ad0b5e45c400687031ed90afe8b091c1139d086e038802504360cbc15f8687064d0afe22e82bf21ea0f7215fc5570966154c81688591dca0a141da863109760afa42cc283041a0d0a15fc067057e415a25dd18d050647ea197c071004a086c25985550aa615b41da8859065e1d6c14286a711162e54108889b205a225c5188d3a865f155c2a98343231a08448168b8680e301c400884af07460e9c1978a8f0ac50cbe3dd85691cf61d7c19784ba983711ec38c4a8f951e45ea5f2d19b13412f164b88f29122d2b567af8d7f183624d2547c7b500e200944418a3b8b5a16bc3e387030019220e8b68a2d14061fb44d448418b5a333c00647db9146264a3ecc9c7210627623dec6b1078114a64d5852913891a764b18bc5121106960d289848d13186451589a50fc227fa30cd0b50fb61f644cd45df928e06344944561848a18ba263c18d14c1106e29189b087b728ec10ac2eb05de24920ecc1cb0abd05e6236847b0e6501c6012841b00e21ed40bc856308a244c43e4911682f3086c03887b5083600940bc8e191f4e39ec0ec85ad0b5208540058ccf22f50da64fe89df139a25c47918916842b21c4449889b0fd2085400a41d98f6a445c10d841b00e20ed40ec87b502f238647d3836905062a94318866b0cf23c021b4c8710d12220a12cc96f13ba3ca448a42158c6219ac33b865f106621ec2ef883882f3009410d8859042a0da403881d9076a18c412c86190b5205e444988391136005443b88710f7a1db47d6883284b3009410d88590d3a0f6c012821b10b201c420d847310823ac433282590ebd0f6e012821b10b201c420d85f30cb239ac12c8b48842b01c4335867707b636a410a436980e2106c10d802508260da43dd84c71016158c83b806700d208445a287c90ac11f3e5e688968ac31c6c6ab86591d61131e1b480250436104c038841b03b2131c30c85a902f2224c41c889b002a21dc43887bd0f9e15a42b0875b151e0cea3e7c8331d6219f461a88308f7b0ed43188671193a21ea263c369004a086c20984c70d3b3e9c8ba456195aa1a9a263c561067a0a148ba4369804a086c20987bb042b01c4335821b0cee3ac47d388330cf220c432f8839076a076481a8cd710ed01c68868071004a08542638c7b22590856012821b083601c434e821506d215a419886a50f6a45ba1b4c3691b36447a10ac025043601c434e87b5042a44b234ec4130f7a1a74405888b10e21f3c63d88828d3b104c34e8fa723f51a762b0833f0d3a1f1c896485996da158410948418eb6158466844138506341212cc285065a019c7e642518282026210ac41b0be639ac10d86f50b5e05e4351821500ce21045a442138506104a0bcc5af050a049c7bf91ae80e31ed4896910d0436106c038885903b200943188c230f6a2f9408f8283076a0afc381821306760db412c817904a1308e20d80252341216620d821b0be616fc038c41b043646c470c8fa700e2222c78c8da280e3086c20d91b11c323e9c44580710836086c5f2812710b12ea6092834280e301c400a44c78836086c263907695eb0a143af4619804a3dca2f7c2e11789157e23b847b0c5d131e1ae87ba8837086c0ec83b5094612c420d855f098e0f6c1b4867d0bde2db430c45ef8f6a17ba54fc26712e23d6c49046b3941e24f4622895a8c3321dc4199075188a20c22f7c4a30836131c1ed8677222e106c25184c707b619f433b83dd00b2157c0ec8025076a1ed40d484a3096212a43ae87590c323c6a263c4a30836157c25884a90eba1d6410d80250c6219cc33891a50bde2db4350803310f600c483a889b10621b8c16d83e30f06131c7a945ef8f6a106c251855f0ce219ac01286310bde1acc88b488784ce2bea359c66b0bfe1d743ac86198f921f1c2d68d9f0e2d17be25884a910f641d444d80151e6221fa2afc6590cca0f6a20dc7b5004a086c2f79003225a128c1ee805900ae12c43ae8759076a18c43e4841b23f6157c54f82be8bdf1ed425891fb0f6a400c89684a30bde0f5c22b85ff0eba1d6410d802523a61f242d68d868bdf086c1e8904115e9104e10c834283b3086c01282770826076422e84d1205a3e4468487d083b3104c251821b04ee00943188619230a076420e84cf0a661e3475883d90ec20ab43af8fa71cf601640b981a310f6019c41980691136308c3338add0bbf1e0c3e383e30dc617ba0ecc21b0826128c30c9185167a09dc1da863109aa02d40ec865f0ebe2a9400a85d5106621c435987691b01076620984a309aa02d47cf821b0c32461413b80250bbe3ac41ec87611fee07645d4888718452ea62d383ff1d222b8428048878c320ed410d8413167a128c8c2802509aa177c3b08eb103b22db4318916d1f6507662c984a31cf6135405a8f9f04ee33f42d6875f1d22076443d88931072216c44d88870a560f8c5d441d9967a18c45b681d92232452c8bf87691d8d45fe8bf8a088bbf02f48c28277079e3e4402d833b0ebe083410885dea30b09dc8c64f7b933a1ac44d044138436) (q (ReplayFast.packedGroup 6 0x3cbc33682bf08ce447c74d8f2f0cda0afc3448c2514622a8c172863122c229945a78ec6a117260c3f989789e5f1a2488f8e9b05ca1a142fd8d770d9220ac3da8a930b062994246822d04621ccc30387030eb2174479787c89d37128c2be8c7485cb0b9433d868685cb0b943434bbf8f8a3a6c3e4482b8da620aa172d11f0d1219bc15f82e508cf282c23387c885cb1a2433782bf08362efc172908a977f468482e8a930f921fcc1c6908f1db10b96344911f0c6245845328b4f05ca2efa5d1ca0513922e8c4da505da3421f24753838d159d3a6e7b68c88954f158c74d856a832306e40c8905d154d156653285590d8e457a83bc0a920ed489625b828ea4472a8c910cbef13c1487e36a81990c0d48764ca894300fa241290dc475088d48669008a129e373c6c508521793ba3c2448a5215833a4662909c0130ba232b2555c4b1095e45a4555521193fa27344d189551aa6245a357c06d0d5d10f60368011087a04a42b5520d846204dc02d50c18f6a126434790c10acd48164b48963127e2eb448051fb929e170c4a851f7959e0dc477b48cb9196006a8e9c9a3068e25528e0c47908ea0ecc03451a780da01ac38b50058ad6457c8d34f6d88f24012780c4431f7a3c047b64417882e1f2288cc7c9049e446220bc24f0952443420b8a4f200a372a58ec631163907d616c80dd04ea07d28dcc86d044e0daa8dac9d113c630444ac5185a30a1f1a85ad0b5142946861c587c8a16b28ec8f74f53871201942588f529aaf173c6ab443b8b9e1bd435b843b216a4782797cbe7088e3cba7b0c4530ad52e5e4be85ff1622258a531cb971ec2055c531519394ca1b44795414b8882052a6b1c247205e15547ea44678d1246144b9836f184a3edc31891610ada29945a78957147a28c450a85c313c2273c24a898d04de23cc45a886b2326119c6b1519b949625ca8c2c38d07163a9c70c517f84fa45fa03ac8e900ea23528bfc38520fe40628a5c00b001a20ca612c5a9184a452a8bad16f136545c6008844691a7269c500897513c6234c48d4c25895242c420b8ea70f921c0c612516f940a271c60c89d897cf098c0068be6a2c31f1439287b4a29712a42d490b11d4e1f24381910d1b0144a67539128a2630e2c3e34e978a0e28c474b84a90b52391427f51298f8a1f243819119871a31b2886c5a902b6055c2b584171b0d43d61c386d900cd42d65a985ad091910ee02b80590875121602a8484a16316a43e2443b8876016a83cc3891b0a003400488969fdf036c018443b88763fba83bc0a30035418e2be84a30f721ed41ad8d9108be11548938f608a5b170c2964fe98932160c72fc34f0f7114b6560801b0bc9149e2968527138932de0938068905716043da48098886019a401c4990f751ff625490628b4b3fa478b414b996e397a01ec8090ffa20ac40185a5007a052a831c4af0962418a83ac21902fd415e09d813d055533fe67f91b4889f1ccc22786a49f3f14fc7cf4f5d8d763d72820c283068140d6123833c9f9b15b43d84bc38ac62f0c2b3420984120cea7dbc57d14fe3f543da8a79174204dc8738f609f671b443da4fad801a3b626d7ca870df236ba57acc2115e923761ae821123721d6c1a0440d92fe09a44a44079930609a44a6407580f201d446e83e308193e1e25184d29edb004c2ed90b09ebf0eec4ca4f5d88762db272ec2851cba3d740044f579b221ee236cc5dd05061b627a9c2851cb9397e8169078919b002472f4613805a00ac3094827844a23321dfc827077d3cc607383eb006939be798819f14ca39ba7a7cc130c193cc611886bf0b9e066c6c8843b1fe53c6e49a896f11762682780c56b027235ea756c2750c0e0ab42e885d3241939ae2e4860c882f141420b84fe90533c048168eac9003173c65c4485894602f4735444b900220a4225414b829a052c07d444b8816103422584848bf717ec0124f01a05a2e5a763cdb50f153a9e2d68a929d230e0c1c0800a9cf729943da4e79850a3eda735d02d09b13976093880b1dca0cf42b5902d028a114c2c84e198012397228bc00b001a0024855851710f5368e13e8f869b371be47a74d8795c614126c0c00d1b963d5a6abc4410dee1a82682d0b919f914a602c8ea6883714a428f841a99fb154c2824c6598ca0d04123821c8aa717442e98030843712bc00681250ad501c611387b6804b086c01287c900e2154c682845d19f9341610d80250f921a22668c9c1169626aa64ec3731c81316649589db13ba25940d98aee9557019c38b4a3b804228543c289728f3727144fd915912d117fe49481b312c5155e577861507c626da2a9c21b004a1f2464e432f8dea292210dc07108ba086c51d841d1a0a16a4197441d8cb219941ef432f80e2117410d8a3b19a2155c2a9856d004a0ed468285ad0b5e1f1c2ff8fab07be0f7420e867d0022004c006917b0e1a299400187b70f260cbc8aa879b061e316469d8aab0fea24145fe89428bff34142d685af004a01c410d87c70dc6117451d8cd10b2618c42f985ff0ce23a746f0800d0e1a44a46848d570fea265c4c98a8f133d355e4eb89b1151e27e269dc9d7129a2ff44874d0993f61fd44d04d0580e2117410d8a3b19fb3a7c668c66b0cee0f7a51dc0710afa086c22e8025193a45ec51d9130993b01c42be888298f7089c3534c5993ba277c4ec892b13b6) (ReplayFast.packedGroup 6 0x1ed425786bf0476486c64481370b19064617280370ce219ac260910d0afe35dc57186730bf61f243e286e30c6215b453287b30462386c7b58607191248fc55585c10eb611d45538d45061e477c0c8928119a21e0c18f4cd18e4a275a18fccd11ada0c7c4eb4d6d863e1c963fa8996863f30445a58906832325444a48a51128900de6b6857f05ca13043e287c9049e1b8c31880370cfa19e48868191247e0e3c0ab92850ada0c7c66e8725139228144fc89db1c6e26d2392d0fd1bc21c948aa8d399a7235a64ce87f513ed34e68d087f518df264c6b489968e4b277c4dc8edd14110c7e6f0895112aa251c4a78949128a35a44a6419185ca19e42bf87c503221ed43dc8bd1046a430436d419185ca0c342bf87c9071a19e43e2824f0b0229943928c89012e11d418f856b0eb21d740c88aaa8e4b29942c1824f0e162fc424c8a7b1a72239c004883d046231ba20bc951128e3c7c4a740379ada15fc17284c10f8a1f2412787250d06105c94190fd247e0e3c0ab9219250a15b401b884b0a86100c3fa915518bf275c608890e8807265c4ca83279336143448240378afe0b942608725250648fc3e487c5049e0e3c0ab928517e20c9c34184170d5e100c2c0848f1ada43f490c86310f260b7492b9281084e00dc62f87f513ee260c7a2892ea50b1f143da868f0acd401680287590d4d317e4ce895f124a06cc62f5219a432262a941c4c10afe0b943e287250d06105c6b687c91c5a45846448475178615b48ef8c359a12495c61a928193f249fe3fa899e986b49f43fa89f7186a24ba93ec99d24e33d6c492525792861fd44a651dfa48a255204bc0971fbd45863e4838d049e1c2c84783991db33b6400490c39e1a2b3a729cb87095e10f2392cd6d0afe0b9426087c50f92093c33b848116a61c94549804522c21edc2c08583068a394c1c78ebb02a2055c7ef80c523be1e3486151df8f26042c2a34fdf802212c490d856a9ca73dd41c6908f07322f9c6e58ff10012225c3ae8d4504d220cc41882dd185d35b6260857f0f921f1492c85a5191211d45e18581186636446b691df247d35b62bf82e5098249642d287c50f92322423a8bc3186641cc91f830900f52f0e3e487b519c62f0a619c58114ca364411987b689830b947ef84c09747039c6a24ae39aee20ac6c844c185ca49c41728e5305ca130461992570afe1a0c5718ba30b0614ec53c87b7068a49ac76d925f1ada49cc93dc95b127a30b448e4d6d925e25344cd8d6d185d49ce3f08925128630b448244c185ca1304938c6791d3d13061728e5324ae130491451a193623cd44eb4c3398663a6638f8e9e9c5b150c5d94c33a4ae0b94716867d0cf2273450489551426170c3b7898b144e1e9c13489b905ca0acc2bf854f234213742548e99014e31d42b68c32a343289c84189de9c5b495c91482e524e638b4729c6771d3d38b61728e530952495c2bf868318ea160c53c87b7068a49ac92f92711c5a256c49e891d04d24682716d2771c5a24bc4a6899b121e49e617e8c2e9c5b1f844928943185a38b293bc07904d249d63f08942a4e7495c17284c10cee48244c54c91926e3d144d144c18afe1a0c92b863124d632443da86ab098149c64c8925b93061f844bc44c1a4be496c260926f924e49b61e08944992349ac2b6858317f629e4648526b941e49a64ce92678fc227da5fdcde124b6497c9328bfb222632544bd5265937e390c64a4bfb97f6498e4d892618fc2264a5fdc3bb17f6480a92fc9d324bb27143f08994a4b71dc43b78946978744fc5e152578afe496474f500b8466402c92b82a8a4b32d3c5329054a4af022c0604c59a1fa316292ac9210e2a23f2929c715121d4436254910ca4a325241e0892aa49f0f044944ae3895215942b18ae3235136664e68d991411493612581d0a35b01b48d6524b88c21b82924d1b51235491e4e989e518222472922c9df139a304448b52439a0e31622dcc5d30b71490600a87e9112548fe3e487c50d5e3222756d1ff130917c62fa85f11d5948f629e8b18a4771b945a55191861209d46a2819b1ed646447c45239957e25d28bec00b22f945e60cd9178a46f09e4463510d8f922efc3e2910d1956093c6c052359c8a13f2919d1c31a2548c61dd89bea45f08ac11682aea45b0e346238dcb159948ae4e287e91399452e004914a8aff15fc8bd5229a416261a2bfc57f16a6220a638c0bb062a150463852279db61d5a901c92b132e25241788269185d468617b8c2ea32b05b40194ba389522e8c27f4ae7861235e413a91890ebe35142ed91c28aff15fc441437d86fa2b9a8afc59b114544a63e989d2949b2654526897ca0bb00440754e1f9c3e25f25d1c4fd15c62a9a531c9b70dda26fa2bfc2e50cf219ac33b86310f92309475387c50dc61c0c39280251746128c531857b0afe2f9c1c6815721fa15ac2188a8120ba3162540ca0514222a0450b505d98d6341a797c98f1276480c4d34ec78fda264a5d1c2e50f8a1c0c3e48ea7184a19e433586770c622e8c894905d071a0e64847800923292e8e3718f2f174631ac7634ba3a20631ac5088ba3142d3cbe87e86e318b13b1e87e8d0796962162526c963117624a2172c68905ca0ee65a9917316a612ea042c26f0b8612542f283bd077218343078d0707ce06dc55080851499119e5a9868885cb1a1c88f8e9b0d12))) (q (q (ReplayFast.packedGroup 6 0x7c44b80a7068e3ce204bc08524b22d4c24080370f1e1e4416e87c50f92093c1b786e31db60e3c0ab80970eb21a3423f8b070813226c87e840912c6257c49f8901068e3b02204c89b08122efc5d289970e2a24125dfc9491e1223fa5d2cc6b174a0d1c760890a974b31dc48a87ab17dd10264e08409128d11fe44d82dd062e150c526847f130e26144a08923188a0eec4bd468d90561b245ae447f9db6293423f868d12d624fc662892088ff267c4ce899708fe264a346cc6b21fa1a345d2920a974f281c6178934974b341c5ba91d4949b43f452689c8960f25fc4bc8941120629c44ae48c99a1a270204bcea716a631d42b592130b02160c04b844714f2004c1d888c8810b021401b878f160e220c5a5c7c5177e1f24655870d1b012c1e01b80850f1e220c437c7c50f923a9c3818d80900b2014321863b126d20164dc863d124d200650b828b1db91d2e22a86008dd727048808d2c8b93066c7c7459d88ba1802204c71512110ede48a8afb12250a4e4de83b712e90a2e0ce83131f1e081c101825b03a10666053850f160e3924145414d8b9e1adc3008603234a3a2a06bc2e31e75030e86082e911fd021644180c3010a035c0a68a25142e278c50089d10a1200dc14989bd0c76102418481990eb2173c2e885d31b262fcc4388089011e0ed486d819d232110260618a17010a035c0a68a25006e278c3c18293137a18ec1f189751b06102418a913d0b9e3c02204c9bd13a2278c24a83b79df2246a149c9a713c6263c40089751e16231c48d414d8f8a1c0c3809119032a31b206bc8830186269c4c78959068e09a48d589d113c6285c3c18a010a1223dc45c886f010a00dc2e48a25174a1e541db82b31032246c2a189bd07c6120c31d8d830b9e035c2b68fbd15720604204829281af20642848037183216642ce814d0e9618ec1f184950f06126c2738b4b01ae1bac402414d8b9e20641a382690a1205347248ba690330d1c90643b7810a00dc8d580c313a2256450b8a01134e17245d28795144a263c4f1878311ee22e4437897506e229c448d8543137a0f8c31d8d83076e173c4f187832356263c4ac89bd07c618ec6c1856d1f7a25d41a38818876f0dc416f82690a1230642cc8ba7076e2fda40cc34b157117264c78959068e46ac4f18b530f8a1e3c381870122321f243c88c6d12ea0dbc16e815714e22c6c909891b03021d64257854315710d9e1a689f88187030c441419984ea32e480984b1095e45e455c40c3806e0d9c0cc80c2829b0f8c24a87830eae0a4c60c84e70b92172c051814d103106663c788130a8d030e5ea819922f600dc5ad80c2833306645eacbd513050d2e0c081d48333142c3b58367010a4a1c8bd834b0f4200dc5a987c50e061c043e48791071e0c5c0ab92130eb212c42578df700ca2ae40cc825f0e6e1aac3658fcd187d4a1e1b380850a8e3dba941c19b15713c060ce90131dc62ae43ae86c31e0148968d2918fa37a061c3534eab862e1e421b3c3671105231e18a8ea086cf0d9c8bd4801861209d475088c71d5638dc4008d92a2c345843e24e49830239228a2c6af0f99364e2b2856b0a52114c2c8900d0dba050c155875b04f6463c3004a5b9e16243a3e7c3171d410d9e04280370f8a1e3c38187010a861f241b780c312fe25e47f88903071a06544ae8a711281030e3e487c50e021c0c01b80c317760e64847838d1eea2b3c775800904d21f3a061c7c9010a00dc3c887c50e021c0c5a9838f02a2055c28581950ed6030a0cac7c9006e1e443e287010e062d4c39581cf032a1d643ae84b1095e01940cd8a5d228a05fa0cac15714b615942b58453088e17443af82990c09030e6c9836706960c649098759096212bc0618065032a297430181470d563f32909c5650ad6114c2238fdf2425142e77a89c488ff142c3c1847ea41b09a4760515fa2be25428eac8bb1261457e48989b51266336e17b8cdaa21b3b044884f0b86e23c2a860c2df05c6241278fc995121246fc4b189c11e1709bc7854ba5934e263c5d2891b062e0c3c89e4ba5868e09a416e8ba49deb1fb44ca4c83979a240a193c327132d2f563f68978810b45ec44187c91d4e1f1438180370f1e3604283879105ba0dbc8818085131e285c4e88a0d134e44644f190fd12ea09bc23f8f091176320a042c8830f923a9c3e28703006e1e3c6c087910dc62d4c5ea8309062643f41c78149010a260c4fc8d879dea266a042c085069b1fb44cf4085a1fa364c88187ed12f226744ca884d11a222344d0899712be24942bb86b10c721ec41a6808497ab220c3e48ea70f8a1c0c01b878f1b02141c3c882dd16a6364c8818bd513ee27144c189f913f601e44a6834b0d620f04497831723aa48943d84bd591062d4c5ea4d81895214dc6c0815702b6361c2b54bd59b26440c3f689950aee25e44ce89a106962f5277ac969117624ba76ec975117624ea755c13505560ab4340920c9c7708c402d4e3784ea12c42578e3b232a2a1223fc5c3077618dc76e8eab0bca1b8c23f4135811204d40604a618c72298270dc8a3137935b61be8904955725dc4b0915f12c92a9e4fb8a03125e27ec77a89688f67118422c87368bf730bc49e458d938a15fe62f894c8983151c3c742e58c8624c20c8d12b200100de172857f17fe15fc17284c1006e19ac0c8831f905635dc3e487c518ea) (ReplayFast.packedGroup 6 0x164c134901f0ee61024441831f07ba21a423f842313521e9c8414423892a0c7c3b9826915aa19e47ce842322a21d5a56ac347051249ac56a856d17f521a61ee910110d10f761ee89e490d3220c3b98269092a42344cd888d11a224144ce80a709ca02a45fe8c11019615b400d88690f71423613483471d82386e48787e112391026233901f17aa164c14485ad0b5e386c18f840908fe3aac86785af0b5a1dcc1348593092a423456787030eee358c3ab87ab134142366f0831f21191026233859317aa09a480f85ad0b5e386c20489971216408e1a38ec088130c7c2d785ad04d2164c1449023159e1c0c3bb836f0716358c4af90c10811408e880831f204619e433b908ca04709a41449023068e0c7c3b98269206e4432811c79105ba0c7c7ce902308120dbc3bb91f69c37269c4f18c6d0e061f1c1b7838b12ea29c448d847f1c35437e35b9148a19f265c4ec9095868e480a846d17511463d144934ad596ea1dcc14487b51faa1aac93783bb15a9386e70d89e2a06f0d1c1348ec11e8a23f2818cec1121d408e7ea86b90dea299412e872ea03f2f544ca89d1063e271c80f8995063e271c7a289291f3a3c7a18fc66b063e1e3a80fd01f1d5719e4755447f8cee11fa80fcf451251405e0088013050d116e22d848e97df002c13f8399239a1d7a5eacbef17a940163d788829ffb3b1c4d84ff79bba10ea5f7c7a104d21db42858bef20bd2b0648787ed12091ad67a28b8d125d15e63f6899681531dcc05485790979063e35a818f1581119e1448466800f1dcc0034f3b8ee6206211bc4a3046d07d685081f49c6f1adc79d412f801e04ba5d1c4a91c6d17ce0078ba28be317cc2f84f3987163ce23bac15f0ee93f8e3368fe291bb1b1c46e4fd98c7a46ca61dc5db18753f4e14090de9f9b0a047ec4d1fa1ca347a7dec705216217547b98b290f8a16cc475862f11e2091c354914908aa02827d1c7830572035406990f0800f0bcc0034f8f8f0e2fba79ac6471e6906663b981988a5b1dc42964237846e134a797c7831e5d39760938e5c9f0f1dcc5e441f5862207d27bad1ab23753cee2e791e0825f40dc0974ba385022e8a2f8c5cd0be1155e3c1855698cb09dc6324f398e22433a798c5d921f51dd603587749e0301648114a9d8f0e2a7268ec2771a393b063b98ec09dbb093c9164c3b8eb230ea737c013211906c62e381b08ff71e143fd4d538a42354a729c0131ff93926136901e9c8f19848184de99a3e37a267fc75d19fd36be02a8dae9bb71c3487a4d058eb2341267ec75919f9364e8d7880a97e32fc47de4beb8bb22faa6c1c5cd1f45360631a90e89ab7118480b4d578ba63f4a42bc51110ad34e62518ff69a5b1e046ed4d0d80422b223c5c0210f1532761918c9c9a0f174c90f4c778afa3e1a51ec289147931d623b915a98df09e484a4bc78b9a2f1a62fc4f91ab5211e1d18846809308d40244bf38d7e391a233c467010a45ca5a5c7f51445119e0428467010a2d2c845898c969702145518b4b17e627fc4fc89d713f601e43b28c5e97e702145518bf3134a267c4a189a1132e1d941348c5f8f5647a25fbc38d17cd2fce3f9808512ae1dcc50a8a1d0b8e1eac551826924412f0e36487b4969702145a54b718d6e355a5a5c9cf160f27143f98994954f173c35f8601244a180a526c5cf0d7e39bc3014097812e27f236dc4550db5188629b84ff1e6213f22acc3bb10b10c9e5048955122e30b449b41fba4f6283a04bc9cd13be245c4b891211e45021604b8e9f012e021401b925903f63f542b6871d106a108c409832688473f5438e847f1faa1ae43db8a6524b21c74116872f0df21cdc11887910f1e0c64211820103a215642ee862083f7021401b878f063e07ec25488350e3a31d218fcd770d921a343da85d114ca08c41168b7d21e61cda0fdc097010a00dc18f881324b207ec2b68327a4be100c9238c5f0fc20c9a18fc085006e0c7c526847f0e3929363da8c750f7229e436784af026e1e442b38c3f062e486c037846921651c762c0858314ca29e43db8699845a0dca23fc5430f1d11be55389f8863f021492c8037063e12a441a879118ea0c642c0858314ca097453c83738e6e34c4246431f810a496476d8097006e0dcc64e831f1aee1b243da8a650f1e08b411885470e6e10645be431fa4b207ec2b6858314ca29e43db822d04620c7c3978d310e3a09340ff82dd08110f764cb87e113ad07ee3da8c750f7229e436784af026e1e443c783dd0ace30fc2a38b7108e211a40fd842886e725f44c1897f22262644481895d0b363c4218fc403063e0dcc9234403929a250c3f0895a863f100c7618408812f021401b8791012e0c7c2d28309247d0c7e04b847f22c202143e487c508fe0e3452780370f2241bc409878f012e2d2c644854708de10a41da8699063e15b48ef8cd10f1e141c8aa8ba5092a1dcc25c46998f8a11d45e185831ca511fe04280370f1e025c5a585070f221f143e4824f06de1b8c87e847f071e055c942856d0b02160c5328bf114f6126411390050d322d7458383170a8648645268b771a724a025dfc99d18de266a583cedb22aa2e949228cd1160e30444804b0798ee2c1c4824ba5a4ae2552583d24518ee1fd4487447fa47e025e04287c50f92093c01b92591d4e025c3c882dd10263dd4847838d07323bac0048acf1fe2)) (q (ReplayFast.packedGroup 6 0x21565c68916800b27244e68633000902768db87b4800b27043c18995138a236442a89cb10a63bfc53789ab18460f9c1f28421171a258c484910121820ddc53e8163013a001287ac84122f542862948f7f18da0e248784f7fa1420a140938f7ea1e3049410990e980d616bc10d8f52a1bf0e1c1c48ace8437110c10d50a18e1a085c6ed85db211b110c35445298b5a369c220870b156a45a48b5856b0a52492c19b86a4a0f30e1c83c4fc392e223bc83b81d49ecf16bc2c848418f1203044208e5da3263c62420c8411105336613e82d519b20b6a5e6c5db1f8521063c480c1199e3a9c72e85930b5e2104734800915ba1f6c00590ab003e228c5e6847f219d397666787c907123d9c6364d3f932e1f544f1459180d604942b2856b08a634fc29485910682050c72e905f088e004c10e505f888608640325031932a407e3f089d29ecf333c3e483891e5f2b3c747c7ed1f5933461738b54974719cc771474d833a1724233c207040608fc0e8420ba16a24e2060c0c10416255c2338a2924b245ca233c0c1217d108e2e78e8e8183082c233820b08460304105874d174a45ec2d28ae318d51d363a68ba3184349644414ba391060c7c8fd474d8b8e02142c985ad0b5e1d3479788018e56171c2e0879b100227747b390aa900319ac3c78b5b0a0e1d442e088011ece47644b748019dee2a5c775479b8b8647fa3a6c5c123f6254c7b38e688183082c06084679f3625444cf89f924b24292060c20b0182108e4a0898312f2108c3fa898a8847260c4bc92590fda263a060c20b08ce1d340608e9e83eb24947ec895e81831d3404285930b5a16bc400879b018207d45d240c1929242ac060838b214107d62d28ae3018210840fa89b1203e1d0c79a89f681832b8c2d28275061241cc03d8ba318661d7c8c487b91842050406041f59776108421181f5071633423cdcba50b4a2b8c3cd8d6393ae345635a89968f3734543cd89689a2b125487e85091a2a333483992010fea257c54b89049a2b407c3fa90f08f3709bc4fd89f70f561dbc3cd4ccd862634525a5c911152e25aa400d17b0e9b1d34441925908051d3604285ad0b5e1d3492c831f129239a444d87770e06361c6b18edb127e420c4a9474d810a16bc2d6859316961cac79790fd199a40c423f867700821d343b591031002269a818c72b059e19ac8ff4ffd934e48e449d4f2f9b0e372c4738acc9b0f0e2c3bb4ccd8ede43f43a68e7b20be228c7fe474d88fe44043a6905f1b0e1e843f68ccd12bd39ee79789e28e9b278c4ba891b04de03443a68f8e999b09bc7c74b4b929a250c3f6895888cf082c4a3850b13a249648aa4259849a1f1a105c259142a2d2c2e38a1d0b86282c2e084670d12333488f86bf041639ea5a5c259139e27fc4f0898d134a119c34487ed14522d2c66682690ee61c0c8c289731f1e1eac50e8ff79ac61dda027c679009d3fd6451897a9e7719f43c747f193523b0448e4409933a3b04488425988ce102412c89f91e76267c7fa87f11f353cee12c8f2586ce285a12cc2591d3e09642e18883063e49aa5eacf2518d909662d785ad0b8e170c2e08593206209647fb8f3b17aa26144c490df1fe13cee4ec89dd21be42aa5eac5c10b86171c8468f3b17a942368748fac9e77171c2e185c1211a3cec87a90df21f7342450d50f58b8631ac64d896b157e24c45c688a313654236004800d001620cc6ee8cd097ab171c2e185c1211a2f5479d50e993ee437c4fd4f3b9342437c4ce4bd58b8e170c2e08bd521be3cec48a50df8d7e1c348a487c6a11b2b3c79d8eea9fef45ec12cd0310b5e16b42c987f10b8e170c3a985c104b23fdc38187770482437c506908d13ed437e3358ddd0bdb1cd42f6872ea11b170c3f6899c9fef0024006800b10fe3fdc41947f18b820c7c63586f51faa1ae43f887c684b32f343bb838b04b244544f142598eee0e2c12c8f67221626725e6cacf1dd62f3463650318b5e16b42e185c12266271c3ed91551ecf437c3bb440988ce10244fc899f1ece3fd63f08a189ecf276c2d785ad15ba261c4cf834704d227e43f68f671f374a045094f67942e27243bb836f071625b453882df12260c7c7558a05185e24ca668cc8d219d30d62a18f66976b243c434cf2912d11f6e004800d10d110262338409180a43f43c185ad0b5e275c4cb90ab07161ddc35ac7f513bd102620486b513163fd44c146b58812119c2c991551d3e16b42d78bb5186a334474f84950d6a37746f087db0fea309c4d846b58d6a266c8748ace8d6b1fd44fb86b5211930d64ef901f171a38b490c4bb5881245547cd8cd108ce164c204915522f63a7c7cd85af0b5a09a461a8d77068a2ed413487f5206130d614490f5120a2b3c7948c3512bd43d63fa8f3b121d30d664d842318693e6e14489a323a63e6a878cc8d132543a664689930a8638b45c6879312be249493e82dd0366268438687c706de2c42872c971157e24da867c009001a002c43d508d914626c2841c7ab1f1d407e45189b8976b2414794895f08462ed44924f9b84d23b0448b4bfba4fa26825eacf3b12212b5618b8cf690d3002c44b47a78dca272a211c30d0842151c3c944218cfa3e6a204c46717aa10244bf898f12fa25e418f842113061f844c84421930a16b42d78ff10eee0dbc1c5895d14e2240c23f8eab12f60eec210440988ce) (ReplayFast.packedGroup 6 0x10143c78ad50a8d032e4a189930f9e266c4828c110aee14b44d3407593361424468888d109a250c3c184950bc2025c0c889a90b3638f47fc84e113260f8403a8925035a032c48288db12be099c17080d50366034c15b837f1825032e6088bfd0196155a03ac9930ce203244cd85090ee6178403a890501fa150c18f8ecd076a3c0a03ac0c9012e2234426878318222ff406880cb0aea257c6e080750b962ef20c8c99b0a12250c3b9852d134e3c0c2bb83b5182224140c887fd22f5064604b850911a221343c187cf062e264c1f188a31f9e18542cc81ab1542027c4af41838ea62d5207ec317007e150c55b8ecd085a35441e8806d091d025e3c183e51cd5007600e871f000a00f63c480c10a5a45ea00ec005030608e40c18097000a108c8028377000a12dc1ba86430ee61e0c24a8509161600740c8831f11de289c8908805007a138200ec4950a1207943b98b0b05e2178407e831f122e38949089121014e058c60880cb073e007207ec4950a1207943b98b0b05e22394895891b24923dd4065839f014e058c00ec575003a03f441181dd0fee09ac03e44238306025c25b800503a640141bac37506ef27f418f8a0086eb1dcc3c184950a122c2c21185090ee61e0c24a85e10f120ddc18f89171c4a44841ba8c1086ef14243c18495225649247ba83759ff20e7c2ba8655003a20944174183812e12dc0028789018214b48d588d910aa0dd40c189fd199e3a9c4658fac86eb18c4512893b199e190c7538791137a31b423f85af063244643e241838a122c2c46c86310f0612541a98bf50aee3a1c24d83b5029a168c4778937100a236c4b8837703aa06cc0c081831c9a18141ba85c11826185a2d1c6310f1e066423f8ea70f22183c2e087590eb617442e985a30f3a1d5c39d801e8b4726dc3218934829b245c6678ea711963baa04bc005029a08e40a68005012e27f418f8882812f12dc3b9814d0f06125400285091616025c3f684238b4606463c18190833319ac2114097896e12543c1850903ca1dcc585814d012e00142f08a6f03320c7c48b8e252422448449b8c1101963fe41cf81ad0aaf15d46e041998f0623dc51288e52256246c7ba893b0cd6033c06584e1073e0ed41f38c0b0846446a0a6c789018223643c480c1000a14b404b84b7033222fc40a89fd0cd611fc409814d2022155a40ac509102a224a45fca250cd611fc0a689bd151e287a449c5090aee3a1c24d83b50ffa23bc49b889312e209f41c288db061e0b5489280c91895224e3c181ad03660ddc30a8e4d06ea304a3fec66b0f1e11fc75387910c1e17043ac875b0ba2174c528887b0e77049c084460f8c0a18046fd88bf0d9a3614141811f068506663c480c1000a14b48d58097096e4404585860f13fa243c500866b199e0bcc1a98ea71d8206647d682650eb23d9a307c52d0c1e289448d8ccf014e0bcc6a98ea711a603246368385024a3362307c7830aee2fd4743849b122e230447e83b50cd6333c0d684231d4e245477585c7036205247a74097800a23a404b8239929a25544ad831f1cf9025e4748005096e025c11c8a0313fa0c7c3ea8a0084731dcc3c184950a122c2c11c85a3863e23bc51391211ff213844dc803d87ce0f9446d803d12e108e63b9850916161e0c24a87ed032323dc516912b0322138446d83e707ca00f44ba4097896e1dcc47480050ce61e0c24a8789018244045858097063e1cec4718a011406243c1a985a305e62a746088e491d8206644b4856d0ea609ac2e885d30c1a183c6098893035608e46c980e300e91cee5378bc0812f440404b92110e7603242e087fc978344043398a2511ca246c7ba80c901a20ed44ba842300ea06ac88d4a6f97ea1f5448e48e9896e00143c480c10a5a215446cc955199e3a9c73488cb8b5e23161c487c890ab2b548d59101118a0d4c42a89fd121e3b047ce826712d12316512891b014e0bcc7ce88d290ab19cc3c184950aee2fd47438917076a108c7ce8915240a171c3ce8c30896f00143c484b70181210649482f112c617fc1338b548ffb2ef403a44b7932a27143fa84b68e77291c18687fc8a5b35dc415903e896f27144e6818f13a60c7c3e989d0831f333c75390790fb602a62d787c8800b21040028e9e80eb09f45e0403d84ce0de416f8fa2800b2104002801b933a001e4fb87f5141100164208ba521ea1e24060809d1fd21aac420854f000a001c4cb89a3134249c44cf89a313421b9479b89930f0619f42108b8d0f22257c48282dd04ce0344794859319161f22003c00518d61efc44d800713f2275c4fe874313f618cc79a91a100363d6c497401b93ae18cc3c188e310ba074c33e8421171a1e444b4890f22020b7413380d10bca316c1de83e7031e0d4401e8e22800f1ad4002889b0a1231ac5858855003622a44748a111eb62e7c49989b5000e2e34489401b8a1212540548b0b0f060f0439d863303ca0eec2f3801b0ada12dc3dc834500ea23544db89270a5a001c537826d120e06ac147831705be027c4b0407587760f0403a88c50a5a001c13688fd051e38b476140758cfa10843c882dd051e09b413388ca8037304424d801b00ea23145c688c090ab142424a80a91616284c45888ef078224dc46c856d0f720d146cc86371ba6001c42a4d99878224dc47788b10bca14b41dd8ecf10aa26e246ccc111b32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e540808040976b2ed44eb4d9d9e52243a6cdc06b00ca0a1407e4d99904e0d026c9c47708f6189a323ca27141e191c4df441d88be107207ec0fd0685359e121823f0c5135465078b9f137d350e4a789d912d61c544884d3d92aa27345048917126e336c4dc469d8d3a2702690c9c7187e1022681c2110d7a1a8a63fce31141d202e0938c7f101532a602b8d3c841b08341a04c7f9ec231fa645c4af096200ca62ecba711d6293c3144033806600d43154555801a002c2aa4c4b8bae17642aa4c3f929e099c4b54b7193a626fc5b8895a985b18ac313824d0e31302e33381bf0c552ff686691c697eb0fb47294ba9929a2fd44fd46e78dce280a0e2c925128626744d18f5b134105d631481c502ea2ea48194bf5925e3d6c4fb4bcd92922eb44854bc1932a265c4cd89a912be3da44824bbd861a350a5d3c62b188e189a5bac66707fa00ec5ba474b8c5211e431545678ace30fc228874a96eb0ff4019862a96e3283c49e8cdb1239298e53189b4837b0c340de4aaf932e2abc4af4b3b850a2cea5b3c97f130e3fd44be42e596ea26cc1728a0496af21044a34b0b93a649945074ab7802637ea557cf29120921be341878e909b306439dd15f14091c7602c845510e5035e13380d68dc3181411986008527278c1498a168bf70c5c41640858f0a3672002c00501aa16a40428c2510de1e3a042c00501aa16a4042917b0b521f1404e87c911960e146448a4f08ea21322d3c05700aa1b822aac03500621412171c2e300f90946070830f04a237d216cc39505b111be7fe898e81ab3a7c610800514ba02142d38e9f01aa3b6c441831f0aaa20d455785830e3a29e431886790f6e49ac237873b068a14ec3c982dd24be100c5d385fb0fc2267c4af8df312492abe25487b90f6a2f4453c81370ad2111c008801307620a1c67d45ab8cf220522aac00514ba02142d585a71d3e3f5453285551b5e2a865678fad0fc242f206ac0d514ba3a7c0028f9d1c7e1cee92f840315421cec4c84aa18806497c9358aa11306266c487892f00f20d1c93c4aa1a4e61f8493b8978953b478c4e345bf8ba616fa547d035068129be0d98b5494bb3a7c72e888291d31164472c7370e5a090c12f4557933e155c4af48d39392272c494896313561bb42e386431cb522fe4af8905124a26744a182671859224e4e8891b12b2283449d8cdb137921ee0748dca90ab2e540758d02909b12a48d4856a90730a0c73f482f905e26ac2908906905f14742958908885b10b42158457091d209618a8b569047260c4e2899b121e408c4a64815862e2d5a402c67306261d323fec9f713fa26c45cf89fa8fef239c13047cf8782248a3cbc30d0f2d1e764c889d312b61cee13481fa8df3201450989330ca226d237bc143018d19561868cf68c2f15ac76a85648c1f3d6c4ad45cb861a33d22d2cc2313990e9e21583a718b9168e7ad8932837b09f41c081bc8b230b7c173891e8aeb267c2abc9251be62682294c5371e7512de1218204893708d41b6442381c22d9a1efc45f07bd02767f4809c84a323ac16b411f806200cc16b40058f12030400289d7132e047c35a8239999e3a9c46590aa823f00141ee403d8a162742002c005007a49643c480c1023e333c0548ea71196063e7478c6c823f0014610803d807a047c3c480c1000a45ec13b835b0f6e1ee46718a65186608a473c8cc8824b08e450c411f8f1203040028277023e1c7c09284231efe063c5a98bcd092a3a9c2c985af035a00247d68add0a12228c54b887b08fe0532092c2770bba08641288f950dee002c09283411eba3e42211c0051842047a167c38301c62c12128c6f9042e3e5208fc03d0f1203040028e9f1efe1694850852904a243a408f80091f5a1fa46b342519efe002c6c290f0823f3a7c0028789018209dc3af84b1007a16948508bcd248100f63c480c1000a09dc57180d5007a1c7c335818f0f1e333c05482cf0a0e3a9c5dd8b5b0e5635bc87e814d0846047c2e885d309360024128449b8b5e3d4a128c5d30ba23bcc41c883101a23c840d985930f920dbc15e411f84ee1d7c1ba84af0936094402d84470336002c8a1811f0b5e159a24dc6cb1671108e335878f179a066437a90f31c6d0dfe1898cf686ef015c02a86dc86eb01540cf8a5c84a33e4402d811f18c908e65138a2112ee3f6449e41dd862a07720f2c6730626404a0eec2771f223e4c155819f016e016a00ec3151a1500163c480c1000a00744eb89970a5a42120c8cde111b6440200ec0050f12030400e89f9133e14b485240cb91b6244a00ec0050f12030400e86e30a5a032c0c88a0323ea27f466787c51d4e16bc7d641918dc61ba470886ed1c1e27f44fd86b716e2180c6cd86a10d463eb4112812520be43bc25882850b2234840ae825081971e240608005003a14b425b81dd134e032c054819113461b944d040cb93521bb471989a1019606620eec7890182001400e852d0dc61fb406a917b0f8e333c1c48ea718d906b6473800d1b963bdc6d18aae8153333c75390df01522b3a0c8c19121be16b465441919efe369c8788ace81fb3b9410e40d591060c7c74f40cb876a3a1a03ac27d05a500763c184b7092a00143c480c1003a250c4cd87730a1201d406589250c7a190c4d18993063e269c7818577076a30440cc89051342236c2e3879d1862257a065c6310196) (q (ReplayFast.packedGroup 6 0x18046fd902d03d2018c26c8f8b06ee02fa012c1ad013a1b5c63a86d7046e00540d6809d0946009413184410ec2004400985d70ebe394c189828684c708dc01286d71d6206b404e85ad0b5e460c5d3857b179e439c907805704c61c4421e46d7813a1d3c58f8237004a1d3c3c74025804a36a436b457b8af615f45e786d7004a2e9a3a7c4a3013a442411b8eb1002a1e342658e7911963e9c8d8874f0e221bec4144237835a027411b880b18eb197c37d843d0f1d2fde0df862c901708dc73e443d9cf21f143e385af071e092c4058c5c846f027411b8ea70cbe1bec465874e846f08dc00a843d0b5e16b4251809d22121e343a787111d1d1d3e3a79032802b027443a801490ef1c3c8a2485b8bae0ff2427d13b1449005673e809d1f8e027400a85ad0b5e213c6678dae909f00542d785ad013a38dc251809d221238c4414c5af0b5a3094711480b8c5a175c63a4015813a2bc441484a3013a442400a8b9d1a4a213a00ac09d1b82128c73c88cb0f923614405914b001a2334734887f1eb60052414c09d0967199c3c8443d98ee45ea0d6c09d094632dc0d685d50e0a2a347448a471702110c64d8d96835b128c04e8cb710b60c3c1868309035a173432c8e891bde00ca0d6c85b013a128c4148eb1035a10f42d685af230612cc02b8d391cf6098a259c3d9179e12cc612443d9d621d8421e908f0f9106b675884a3013a32dc1598a470bae2f3c3b0857b0b5a16bc7d38067035920a6184830f0946027465b88771cf239ec41485af184a00245678fad1b5e3c32414c09d1cf639e425188290f92016402a8bf690ef0acc04e8e79119639ec0d6485b813a3f1c251809d1b9a21dc65b885b0f2216bc2d6865f1cf63a3e6128ed89cf70e2c824485b813a416c42d8790996f09fc552488f8382098242dc09d0cce39e43e48bff0f8a423c1cc838d1dba4464004885a90ef0e14523827d0bb20b5484988f901f9216e418883310b621dc410888f05fa3532656c2f111f920a62518828984b16b42d7800c88830e843b0414b894616b43858441029615ac2ed8cb695eb059c09d813f09a92a062e187fa8fef173c77744b7a3ee3fc2242c01100260a1c6ba443b8fee311c25b4239815e135a0cac96914b6260a0a6c76913b102a629e8b0e813b05340ca809d015245ea0cac0a91cf9063e75885f70d4902a60a68ea720ca065437a8b530f8e16bc1b780a90e5619e47ce878f0f2217b487e854105ba096c77590ab001a00240058e691dee034400f82b88153053437a87c706de2d4c2d7819520ca3a9c251818f199e45fc11c80a9035a433c56e88cd21fa06cc21d8e4d1cd110ee46682770ebe1704778418f829a1bd43e38b530b5e3a9c7db843b0716063a21dc14d20ca10ec37a87c7032a3a9c7db8b3b048e09042278a870bee12145408f031cf52a064cf89790f363b3a2fbceb10bee1aa20a6c14d0b5a3a9c11b48d98a82211211bce9b22f5053611b814d0e2e1f142d787bd801a42b20a6c23709461c7c7db8195029a15044228b510f1e19ac54088cb11b22bd456e800d001631b4466914b0f7a21fa540c195029a15043c7866b0c622d444228dcd20ca08dc59d86e31d1d06566128e06829b3edc11b814d032a1f242d7818e832b0e340c7c18f159d0536832871f046e43f40ca88cb035a08e40a680a915ba0034004800b219e146406882e910fe0f8c2e38ef1119a1cac46c801f05720dbc3e4859309d1065611b84a31676065439586791db61e4416e88010f9216bc5678eeb21563bdc7998ff090030e3c3e181570ad6185c0088013076232b20cac23716764194540866b0f220c640ca87c90b2616bc56e8ff110023bca0cac38f0f860652540c23716761b8c7db90fd20ca128c63582e51de616bc3e481570ad610c49218a809de72b7486790ab1dee3bc44664b3b8f8a1f1c2d7838e846f2cec7db9065199e1c0c6c38777216209042f6866b0cf239ec779854116a208dc2bd848d229e1aac9148f03124a26741e089429e071fb44fb892f13063bfe7a2894c9de72cec7db9065199e361c38190b10eee09042f686790cd631ac73d8ecf1daa1fb44b4892f157e260a76ac91313b6261c785896c9d9f267c4cb8993124a3bc44af4ecd8fda257a73dce7b142d3a3e63590fd1d0f490c9144b3b96761f1c1c38e7c96772cec2a0917b1b5231da6f7c3cd1bf61e3414b4b3b849e092459d917b094615f483187b91b5237bc26c4b3b967639f273fc53d1e7539f65ff917a9cf316b45934ad78ce22b5a735cef107c61d4461e4d7d8a2a18f46be4daf8cbe36ba384c7091e2539261fe8ba699e32ae46fd81a100b20f5a628c1c1061a3144678441d800a10740124e25a13a344a557caaf132910f62b58563027210f20baca5d1196297400281750cbe333c7538daf8df640ca0baca5d000a36bc2d485ad02ea19947128e3d8026002c1fe871116e53486690894e82eb29746d785ad000a05d4712ce251c6f38c40044e33862a343a0bac5d90506002c6c2871102e9389652e8daf0b5a00147128e31870e41226d7ca5d000a37046d78b270015383e82b81669b5f383c0028a5d1b8236bc712c00d1c47430c7d64e0f800a29746e08b27001137061c38fa89b5f00145938a5c909f175c4274da788b2123a6d1c70f07ee189a1d3c5d90bae465a080c5cd0eb20fcc29b83a70a02) (ReplayFast.packedGroup 6 0x348be40d98cba3b8a029c3850f9100de0068009001621fa00ac015006e098c0028f730e0a17543e2805301b1098e1318037077216b42d78f3284c7447c01b83b91c8a1a1a01bc015006e12a42d487c50f92093c1d485551eda3a9c0ba8686806f005401b8263000a39e4218843d0b5e2bc48bd443d801200340058fad1b5e2f52218d0490e22092c120917b0cbe38da131c037223d052e320878a818318c43c54037802a00dc060814b000a39e473d8daf0f79052e01b80c10d0e3a9c6c38f32818316bc6704037802a00dc0028e791cba030432f8b1f15e21bec21e85af16761f1c4758241170604ce20a862c8183005401b80051cf239748aa80c10f921f143718711071e3c542b382630ada29942c1858102663f7c3f7814b18660d84664875d04ca15ac21884af1a121fd44bc868b133912be89a898b143628243d58f7c82970054002915502661c441c7821b0fc639e45d2889b1002124c257814a8fdf20ac3fa87ee905736a44ef414b829626844d18c7516ea2e34346cbad1209052e3fa89df131622c450491d31f0e3f0c25c40c1802a00dc00287e31cf239742c985af01820e3c612868d02951fbe4cb878712bd1f8e2838dc71bc11a368aa868d132e26844af89a3092a2a5c4828e331cf91a368aa87e30fea277c89a8a1b12e2282454b85c5122e38cc34647e39306296c71987fc82974554220856d02661f8c68487f5132e257c794890518ea38ac0a547e393be44d450d8a09178a1714715868d9bde368a099c9830fc638ac52d40c18b5e39e482487ef215900de00a8e971cba1a1c92c813315e2030401b8a35057e1a3418dc7030f890afe15f87f3133e36044ce41338d0e496400a8e971cba16b42d78f330e0604cc3bb80c104820c6c41586c9229e1cbc336848c8637461c8458a35209e3b6c63582bf0fe626544d0908312bd0afe4fc8d8113ed04ce34385ad0b5e3ccc3818edb21ee0054824824b1d360afc0998995132e26844bc831b133904ce00a86870b5a16bc79987032092092c74d82bf0266170453887f3139e28744f0897318fa2632538c2bf1db643dc4e289d7130627ec4fb831b892a394a099c6870b5a16bc79987032092092c1b7859321ee00543178e471f160f841fe831b1ae612bc0998a710fe6296a72ec01502ea39743434f339c3242a47d64c839906250275ac66717d935de8448a5707da402230bd143199104a600486171d6a002409484468acf19642e68d771056159c0248b5c8fc737844eb89f714a61f8a345c7ab0d15098e3da87b904c644fa798cf09132d296e4eb896914b6266a790c5cd0cae189a293c5271212147c48745e983763e2a166c2cd13f10ea6254815b02ae0ea42f44f1384f233ea2aac0090aa93c3605692149e1717646894ef3833a18223edc9cd0f922a4c1c687da9dc3089410e468d9526496434687590f9220043e2459987ce16622b0c2750ac11dee0e0877a8ac303742b04ed986e2233a2ccc5991bc506960d2896a9dab17640dd874a94e327844d2897312ae29c448c4ebf93760eec5054a53938a294c4fb4eb992fa147c4c14e9b8b9a3e92747c98312d20dc44cd4e7d93262e7c4ce4a3985d628e2729c7ab1b89393632c85cd174d1c262ea86670e11014e00a80050baa1c342d785ad0b52092c1238c5d00a61aa43328ee09c8b1c347fb4e3d9146284a71bcb1f0c5a17b420a8b829ae728c488984e112fd151684a8948826701142d480150a8a16bc2d68fa102ce04cc09d8057027e421c2b491711ae538c647e8a97124137be0a58b769b531e1c4b84da38ede27f44ef850913720eec25c85e50ada476c35587b49a731dbc75c4c7d892a31f2692c93f1e8a248263bcb5f0c5931d693e8942984b005400285af0b5a19642e68c5d20912fde3c38e4c8297199c0a54bf1a1ee466a5f3c34503a92e063348bf688831ee422087b4947b27e44e2916313611ff63fe89c4824700440918be687e307041f843a9875215aa478c03f0401232e37d86610c5921de36690ec83870e2c0e1827f05b5216e4758c5d1d7a18ba414ced5133d202e024902090130c740ff4675947a28d44ab44718cea416221bc65b0b9a1b821d4c4710752185a094c057086e0194094476183363daa104c38704111d3e7d6851321551b6e2e6875e8daf05f43af464b87da0eca2fbc5d70bb2019a2bdc9d71e6e27da2b0c30705a914b6022810a835b18d431f89b2802b06b400a444199c63afa131c2350db5005600a86868247048c30b421b8bae176403241bf8e221f120d6cfb7002a447a0a5c711037e18a442d862c81b316b42d788f0813b17341e685bf013a1d7a05fc5d71b4502761428032812b192c3268926804b06fc3bd4015802a14f46e3809c802b00542d48abd1c8a41b200ac09d094606b400a85d50e0a009405f85ad0b5e025447891830ac2375c2fb86a2817f1c142ea90dd10ee2fc41fe80530c4e3cc41258f64812b0054012809d09462a3438285d50b5a16bc06c8e3d11e21364893808b1011009604e84a3151a1c142ea88391efe0a140a58b81184a086a00ac1ad013a128c00a80250b9a19643af80bf04c60f3422088770c2e460c72480950c5601ac5ba804c888316b42d78e4884c7128c3708605205a0a640b884d9046f022c14340bf894602742e6875f0cb244242968b9d050a00cc1e686e10c0a))) (q (ReplayFast.packedGroup 6 0x3eb428e888b906a433a297c52f001a141c004800b0a2e2e543ae863f006a00bc6e588e70e3e1d3c7d6851d0a42433c775842d15962e343388251062a2b744668833159e3bdc73481b304aa06340ef474f8a0e1e4c28b452f8a0e2d0c28b452389422e5228bce190016003400480351b961d3c86785170a4614bc44b8af91dd51d3e70c800b001a002401a8dcb1f5a357428f8ad1112d18fe283800b001a002401a802f0c621d3c56e888b1c3218d431f8f4e9117141c318878e8e9f18c4283800b001a00243a7878f11151d3e00488e70016372c00680350a0e18c43a78b310c553d3e8a590cf08560f4c44b851f1f5928b65168a009e9b135c22e88369dcb09d48094e0f8bda3b948594c6189f605745d34c218fea267251acce314691f7661087dd141d30862b7876f092e310c71a882f181238d43ee89be94b721d452d83091841054618a827518c237d40a88e0e98a3199c13a8b23219231427a5c5cd1bae355e7fd862a90f701042174033947e0fe40e0865d0b9a1d2c3bd8fcd006609fc5868d5710f53d064bb89e513a63c4448e4f3ba0a2135263dc049028a176c303845d074631ec02d4f35894a0f3426c80490c0d16a625086450b721d7c5ce8b95079a15ac2d44f31893a3dda78acdd707f239c42e68659173205b40f48cf09dcb123402c825e9dc701542c74ec98fc22672274c77f09d106560ca899a9d7f176410d85f700d240ca52dca5b1d2f0c2443a4e4d9a26021c7124a5b8e5615b432f8a5b20aa3a5c00a88750f1e0b7418a8e070a0e3afc7268969121e279c4eb849d152e164c5784e4d8a0e00543c485711c993afe48d8a0112ea27cc753cd6113c53a5e2b69055110539f62eb8e7c9cf7259c486899905d239ea73ec3a11e9939ee2838e4d97be27544868999125a357c7014a5b94b631e44419259206215bc4fa8e418fc2266263cc56d002a41546124a5b81ca31e400a8875184a0c542408d9914b531e607289f7138a25a42b68883140649646cc8fd50f02279c4c189fb04de22ca610cc2111062c7c29b850701ca496432f882518f239044e289f713ce1dbc24b8dd498f326744ca899918f2264a720d01f0fc2283c4fa84af1e8128b64d387e1145937564e28a53182212e2610c0e51842220c6ccc2771e320d6c3db8a79228604e46cc4c219842375471991011106496443a8db105ba38bc21889d7152e25a2218ce2f1b62440464e84311c81390e4ec876f138139064bf8a9712b910c688084311b620f7454b87e112ed38be48e890f1bef1f844824a5b94b6260a610cc210649375632f8b5b0cbe130269fc9d9125626b471781e499e7390c00a8324892b0eec8704325864a12544e04c9d9c8232748bb437586ea1f025b2c9bd077628321bac5a11a7d095e2e281e58776193c87540e583ca3c8437d80e50336330c364888283cb173432f80e50336181413c81e504ae004c3c784111572381c84c83fd0dfa42ca192c49519e5039607285cd0cbe2eec5f6832507420fb41fb86010d9237dc1ba90b30df6220a398cc9d162103962e6865f006609ec0f280e517761e3c1928b650a7a10446ea873096cb42641fe837503961d2a398c65f0b9a00cc13d81e517760c943c78b5b01ca151c20a837503962da444143759ace2e0a192c5cd1e963c8215ecf210dfa3932072c65f0b9a00cc5b2832501ca2e9c0048c4707e6359c2f6411b8f020de415e40e5895a197c2e68b6504f607941ba806b01ca097c73d811b1ce237dc39843258cbe173401984ad0c5218ac37f90af01ca046c3668e7c823709ec08d83249cfb173432f83f316ca09ec0f283751bee239273dc0e50c4a072c863815f160933967728ce5067939e64b4859712cd03ae250850109fa05740754e5d96823ffa723ce4712d1394e54783969c8f1f844af4da98a6635ec6d48dee9c8b1e8c3d289ec841b0a0c1064def8a6612846f74e378a66128473f8e070f262364339866706260c346bd8da91bdf3b2455e4da98a6612840758b4180da05745a0906c81d73ffc07584d5002216141ec4da38cf2381a6bdc4a109ae0a5c04380111ae72af48f385009ac303443c38515190908e62a084a7047133862a087929993029c29284be98fb038489b4c7582da3762619cf43139d309668b89f3140215bc4e84c11905e26c4292890e97e3253c4f48e0d13ed2f665a884dd17892f563338c50978b153c28385430a8226e44e683bb0ede15bc8704b7582ba16da59cc9911ca628822dec3ed078e10a2243c05b04762ce21d9c75b0eba0eca1e1c3c3001a0fa424345b78b6e00542de4b3b97e22632538c7b7146b11842c5487f892a21fc25e4495892e12544ea4487890e10a243fcd170ade27ca08ac5c10bd502f605e83150a8240a408a47f184be08f4120833a84872004300806f04861fc439648018c0234c439b87f1883237da3f7c49713e91ef618687bd14ba26a4189895b12ee099c4e98317123a408c4c847bd86260c5c3d5c9f51406256c48e8e0d13a51a2e4ad899113520d1c13486418fe2274a2d7c9a924b21fd451345ad9b622a5a2d4c75d1ca9160e2b98c108b0313f428085b10b6602440188dcb0e1a2f622b5c5cf1af6181c0cf819b1fe6114c02d4567a1ae14122aac0150d1112be4e99231141d10f675f89ce8863257c482826f1e610ee635e8d610e5d0ea60cf860284c7) (q (ReplayFast.packedGroup 6 0x194438f899b04aa073c58c8968839f266c4fc81d305661e140d982e7059a468c0ef82770b9e2d240c084ab095a376c03281cf20e92cf610c904088770984035843a9627129c25280650eb211c61e9847095f3140463084fc8a4f149c69541d983b200ba576c23303452b7e6c98ba68c231d7430848698baa1154050886895bb283c4fb859713d107b631381ed0c5d2b3e86b8627238230b2034d0d70c5e23ac033c15f19650196032806900ce00ba434c68f0c4d152e26d84d90942152a37ec6ff0dfa00ba218ccdd1b660c943df8cdf220236c432e83dd24be10c47238869133e170c7c748698f7e3ca470d44318f7e36c4192887505ba10c44348e2e9597242c49589ad1382336c4ec4aa1975a2522478c5b10b660fcc5c0802e901323c440448e7860e37d2470c66d1ddd23360b681ca913f265428f899a912f11740a2858e8ef726a400a899887e30e2c1c683f1005d00ce3bd8033038228fc527815b05ae0fe484446c3802a1b0c35186a11fd6016405046c3802a1b0436180a11fd61aa2445c5b30b6200ba438c02900562b7c442440b8ca22ebc693840a9067173c35f87b50c0211745ae48319372245c5c6893690430e34017481f88121d3c49244098512226c1a3828d081240dc2ef47a7933224b47a289e88e9f0a244ce818d2439102620489c68e471e9c4e6465d9696276231fc6af0f8e11ec3e444c995761324825445f88be134a1cbc06f072d185e1dd8906845309dc1ad834118ca015402c82290b162cf2263c91513da41c44b740f7898e03dc291c01514b9131e1ad87b70f72118414a8277001e12dc53d805b1a3a022478044b780aa050c02840f786b61edc3dc8461052a09dc07b82291576016c30b814302de0142056c27706b60c5479682a9055605d405b80ad096e089402d87b708c21ee225bc27706b6411c7cc43a78a660fcc3328c81057b36ac216429584ee0d6c3db87b915b208ec36a81392286066c632428b9bb20eac3154263935a241c4d58f1112c104a64d986ad136d047e32684c6806b1afc2e78e8c801b1974006402f80123cca00fc497175900362e6862a8017077c3918fe08013002c00680091c46047c00f802f20ca433a00fc01f1dee42ac005800d001200bc8678fad112e04a42a180351dd504a60178b13219d047e017888a806b3da485e8015074e2382017caa1002a2384004800b001a00bc08f90ab093a007c77b8263006a452c335878f0a823eb477580378b2a2a5a01ac01511c236bc56e800900160034017811f21560f8c24e801f1dee170c01a883111b230f477540359b5e2b74004800b001a00bc08f90ab07c6007c3fd8ef6805f002c0068009112e00d432f800511c200bc4198add003e3bdc3c28679119a2b3c01b8871025215b478c88bb104104a624b876f04c6302201bc497006d00d6145803511c200340058009005e20cc44b83bb0ede125c131872b1cd21e4418b8eb71dd500d6005800d0012007c77b803511ce00540028a5d217a18b470a862b096e45443c086e30eb22bb4094428b801a002c004802f1066225c567801f1dee2334173828b103e00540028a5d14b620847348edb19890a2e006800b001200bc41988970ede0eec1318497052900de3b783bb04c615cc25c402f801600340048405003e3bdc01a802f057a19ac56e85231cd20a2c31f8199006e171c4668643080a383c3718e5a8c7f002c0068009112e00d415e800511c2148c734866b005e007c145863f18da15cc3b5849704c6307a31fc66b0d9214bc1eb845700b22392297c6090f220a843db4523801600340048035057a001447088970a4615b42b98bc310e1148e005800d0012225c01a82bd000a238424b801f1dee19ac56782631e5e21c428bc6c90ee612e41da860903022f9c3db43a78b2a3c8a14acbb71f59007e004800b001a007c08f90ab0a2e3bac7d68aa1002a36bc83288e115ba433c24e889e823f14cc291401f801600340048897003e047c1868dcb11ce2b3473485171dd6029c56782f3074e42ac2978005106a002c0068009112e23346e588e7159a39a401a90cf052a452c3358cf10b7633f2297c8cd1cd23bac005800d0012225c05380351b96239c15e8acb10660a5486743a7801600340048897003e145c7758dcb11ce2b3473480350a5e197c5fe875b1f5a0e9c16d83950a1a15b478c452f8016003400488970a5e029c3b98263179114be00288e10016003400488970ade3eb200fcdcb11ce2b347348acf0a2e3bac006800b001245fc00f90231041145e006800b00120c3c08f80151b5e11fc4708add1b9a38fc8678fad112e42ac16cc5951145098e004800b001a141c28b852f0a4642ac16c8eeb0c7e098c01a802f0e9e0c5418b8e69119a3eb428890cf0cee10ac1da83d3106618fc13185170a0e311458f8adc85b30024005800d0a0e14bc2918af8823f00340058009023e09f416c4b318eda0b7c7e8463f8c7e433c2978507001a002c0048523215614447d6463f9662141c28b852f1b8e2b74006800b00122b5c41985c31cfe23346e5803515a242ac31f8fad0b6e14543e28eeb0dc638b472d8ef69663141c29785171b8e2b7473f88cd001a002c0048ad71066372c01a8ad1215642f43748fad0a2a3bac7168fda95f33eb428a90aa8a5f002c0068009112e14bc85585091f5914be29782630a2e) (ReplayFast.packedGroup 6 0x1ed4556845d006920ce3398832859f0b3c4948487938a26543958b42859f121c4b188cd132a03dc4be82cf157e2722243c8cd0d8a03dc24382cf00b2015c640925f0006326c3da8aad177642042b586f50d0532067ce9154890f0b3c24387590b9e226c6408ccd15cd320646684870b9e226c07b897d059e27244b18995157e24a41898cf5171a3c7a243c8cd00ae0164243889b0d8a03dc64688cd00ae0164243889b199a0b3c466805700b2121c44d8c81132a03dc4be89c9125247c41848b3f0a8601ea640c0f712fa272433e91f3190203dc3628c8d955a463a640c67d061238b403d44878ce2121a466d1030d82173c46683d10ce21802466d10313a223346a0866b2455233688191ab033626ac2e786c1174624a416789c90e7a23343718f3d0d4210e4032827b0ebe2e0404989c1159a0f8c3fd896298931cf452848cda20646ac0cd82cf1392173c3608ba3125226ac321873d189210e4032827b119a1d7a624c19b1392173c5d189290c861cf48c78b9d119b2e0452889c0859f175464091ab22061b0432c8ba30c02180c1e884510796066c0328c49231e46f42bf8707005e376416788cc99032ab436285d50d421c1492f4b2b850a019255bc3fd21322caa04ec09d1bf5299e3a5862b1bb2460c55b47ff8ede17aa023c639008e1ffc5334c6d97021b6a1cbc06d072d202633d880898cb09dc1a04c618dea1ae44414c4b893a125c4f18e0713a130b63ac86a308ea1a9a5f8c759095612a422ac6a30d5211542224bc999b627125c0c4ad09560192552c7c50f8e333c0af802e9543304441a910094bb138427385951abd279622e84d68f7b0e047c64799a07e161478c468b8a820c5405d81108b5f33cc7a085af1b6116b62d68e7f13a516b625a87bd096a16b43cc800514ba343c3454799896a33d42d6895b140627d42b78b8d248d16b633e831319ea27942598b8d08421e6448e89770a0e14f467980050b59214e64a89c48b13402c5a6457f850a3f5a28bccf500850f965d6891685c726e46578a08817f2f244e6401f82ea162407b856d10a602fc0de82e3003e15fc18b8b8d096628f200fc2e302ea15b42c480f710a602fc0de86791f3a0f9400f81750b1203dc375851713aa2524706890a8a2f05d42c480f70a2e23fc6b0894a8a2f1e1c0ba858922020c942b6877304ce3c8c48687e1248e1e3c2a38aa1122a1ea428b8dc512212a8635c86f50f6e1cb4245903e8dd7265c4af8f2312090f9675580be85c705d42b6858901ee214c05f81bd064a3e744b186eb062e2e3425991ca837b120492f86790f1e141c24088ab0a520f940de81f3928626647068904837b100c70d87e11c1a27d205fc1750b1203dc2b69155017e07cc45582e3037a0c3400fc967127e007c48041bd85c607cc05f8e9f037a25c4384c7f512bd06f60de870891832fc4488470980a6363c04f42e382ea16240f9915505c614a407b856d07c907ce05f915510a607cc4b489d708420c344d884b3114627e20f9c0bf22aa05d42c480f70ada1c240f9866709661e3c18b85468e132e342108901127e14344b241f39f3637840ba832510a621fc6138d14817f455442981750b1203dc2b680bf03e62e344558de122ce1c244a88945191a2522384cb8d1156459c18b870910ff26e441fc7f513251c263b98cf7092a27646468a0483e745540ba858901ee15b40f9852905c62e021f2c9e7129a125c43f41f3817e455442981750b1203dc2b68325220215fc0f9870911fe242c48287e1191a491c483867d02ea162407b88ff04ce230441f890b0ada0c942bf81f322020acc87e879105ba0f941b78389070e00bc2328a7d9a5e3e8a1f3c7a922b10f960ba8589118220fc48b890b01ee23fc2b683250afe07cc88082b321fa1f243e3847b0dc616dc0a491a7106624443198a6d07ce0f947c380a314fa3f82384ca97154107ce4898f2313b502fe15981750cce12cc3c78317185a151c74f8709017e1f1c3e490490e1e16dc0ac81f311f70a0c6498aa483e716246cd80fd0bae0fb43ae862b1b7a07cc2c5903f091e16f4476cce30f6d02fe1c48387005e1c3c76a88ed164e11dc23680bf21a607cc5c384288e13199c3828cbb0e1217547b9815f11f530b674f8c1f96522f9c5fec389070e00ba5f3cb290f9241242d9802e97931fd44e2485382ea16244298995138a270c2cb859513a627042408b438fea2732429c59302ea162407b856d16861f1402987c9049e0dbc1c4802f0e1e2a4c3858bc917ce25344b489f913fa27ec4eb871510a6243c5c689b097cf0c946dc8773175a2f9c486859512152f9e1928b8d15aa37846e184b9077626bc2ca89ac979314a417188ab17032e045d3c49713322e564f387f513dd2e065d2887f175a24143fa8916968705d42c480f71b622d0c4fa8a0312b622ac706891c84030804394862896971d643ad809918952d0e0ba85891b620b8c29480f70ada0a5c24b8597129a21fe3b984bd0972029c5298ad5121d0b8e2948507108a304214bce4113cd02ce059806484ab099c1714087957a444426b8087052d077e1928de1147a21fc8e541cf84ea0c246a2806b02b6073476b41838ca2074c32c81830f1a14ec299890f0072266c17e8b2d175e060403d90108307073c5018e110cb227e432881d313362c644b4901105ce060c72d41cf8cb2)))) (q (q (ReplayFast.packedGroup 6 0x66639c89b1190a26ba00ec01d033227f2129cb1924310666011876b003a28943b78a090ee625543b28a2303320c7c4f7859504a6310c4ef431f8b2603dc00a80052242173432c8cfb09523c4c1d48a4d04f629545328acf234a158a129c59301ee165c2ca8a2713be1f142b5837f03c71f24127804103c60c2431f8ebb0e2e173432c87450b72327c2b341e3849e48dc3c88b810cb2469c290838e83330664011876f003a28243b989550eca288c3b58a2503c6196412992370ce219cc50980f713161e4c2a38b81063e14862f88cb8863f1ce490042538ce6196450980f713161ce4184920083c7008c00e876b144a1dcc4aa8765144603dc4c5873903c6284c3c88309062648020f1c023003a1d94511879100461dbc00e8a090b9a1d94511819903c6010c48b85210ee6255439f8309062625c454b89df04a61d142dc8c9f21ae3d2a129cb15144d078e00e80230eca288c3b989550332245c290873f0f1e2eec29b8971152e277a0ccc0230ee600744aa876514460c543b78a0918863a844ef89b916b6196471e401d80461dbc3b281e31416440c44d89f7033219dc41a8e4304a6007448842538ede1d945058bbb12d649646b089e88333008c3b791030eca282c4fb819909023b24507419980461dbc3b28a0b2206226c0cc89f71366147492c85471b860c5443a916e8333008c3b7910311361d945058199163e281407b89850e5647fa0f1c31f04a6384c011876b1402078c8d587651452039400289f308fe20d4287cea71235094e011876b23561d942438a2883c7008c3b589bd23561d9451480e5142e19ac39e874d1c262d6c48d8043100a24ec01c86431de20bb44f18a2d0366078c72d82530dc617b42d887c4863f008c3b287730a5e255c18f8ddd0be90c7e01187650ee6255c18f88e9106a2e247ce893f00461dcc47f89490a1e1cfc4a68db9152d2e2636480230eca1dcc4ab866b17122df430085d31c2d2e2647483d100461dcc3b28957063e1b2456cc7b51bce1eda474c0230ee61d942fa89569093174c0d045f58d921edc3da866b0bea0d7481f801f11d117d636487b5028a19ac5e8836516ba08c42e88b8916f9090e121822b04bd14be36485f50cd6000c29745f58d92008c3b28c530bea28542e68bb08beb21240cf86c9183217d456c4c198c16008c3b288490336067449c8c53134a27fc36486010aaa19b44f889bb052a263485a851d19722e044f085951831314e364800290931b240018848989309e413d806490931b2466180230eca2df430488490c0e2854318866f0cda28742e99025127226ec6298a2b0dda31245eb89e1035606cc4b9807f01ce15343784c53927228544d286c90f6a1edc14a8b4d1b22263422c8abf12e6361c0e6825f1fa61ccc380802e965b1edc3dc823b0bfa450a416c0b710592b663db87b51b22117422c8609033a2392522ce5b125120b618382aa8ad70a5435f8f1715b2000c0a2856a816302c403243a98daa0ea2011cb07139e008c8a389cd105a46ac0729102905b008c8a389cd139e21d458f865f105a226c2e686c91002090c301822b03ee097a416c9cf0046451c4e68b1f0cbe1cac5ad925914b6270c2408c7b0a8d1f6e2e68dfb0f220c647158f4b19e20fdc8c147458b9a2e0425592830a6e39c41f9870f08591d0654b89628047273c0119154859f1f243e391a7017f11ec2db4023804602fc0259102817f008c05f81999632066205fc023017e0666025889a817f2654167892912c60b9c4e485ff0e821ce407b8a4512f9008e0cc80230e8a1d32011c199138a0b3c49489c9004626ac32180bf1396258c6f989d309023bd44e84199800a270c4e089c9004606644d5474da356440c243c66b1775008e38f82cf000a27242a185370cee01042438bbb113646ac364925d13a61ed46c387db0f6e3f8c0a285d10b16362c2458022890f242468e8928859f0b3c243889a865f36c43e042cf8caa0b3c8aa8b8d106a258c00289c31212270439f89c5220200da167d15513920b3c56a91ab065e27043a2c48124bd0cbe48489ab18ae258a167c67306261d3416783130ce61d344b1800519ea270401f8909138635844e242cf8ce6010c41289c1135600144e189c90333215c4e240bf990246ac881837f190246ac4e89103017e039491540bf925232048d582cf065e26547c8897d139202fc13a91f0817f27244948c812206173c05f875f105a32048d582cf065e26547c8897d22061d145c0819b1ed63e2455f83091c2502fe49489c9000a32048d582cf065e26547c8897d2206173c55f8e13061232e46498d45012601941d28199017d20b664091030ce21e4464091ab065e440c1508cb318a51a76189882c87af19440c08b2c865f320488189d1059e271464686b703321a741eb832f22511a7664091ab059e440c662819f00b6173c0cd8c8d0d6e066467e8cdd01ca27240ce83c700ca02c415582dd061217fc41a869c9a3b17fc4b182ed0d3b1d0439c869c99fb09dc13d8ff30746019266ec31520f933166409103191a32ce2e786b71bbd32366298c81859e233444d8d910f6e1ae48aa4c7b938a1cfc3328e350fc638ac5dd89c1121200dc4b148cd8b9e1afc56c87b5028a016c1188c7b1d3920ce2ea8659154e2fcc35f80f7207e18043dd91a5003e3a2a167c8cd059e226c41980358d8a) (q (ReplayFast.packedGroup 6 0x218419e817b043904ce09186b9083200c4039878f0a0e1b4455d8a650ada1aac02690ff02660b940fd853b064a36c45858417153a39141428267043e0de42ab428592da2aac4b4421f98d600743e087d909720eec53141fb86321e42099c78f0f22150c18c404d82461ae420c80730f1e1b4455d8a7902722994024856d0d56204c02685370806038c09983c1125623f4497850d125104ce4e489f9122614344ed404d809a44e45b8404d809a1d5439b80e302661d04142926d136904ce4fd89e711662712026cb71009a09f419e836f01c604cc4a6892f13622f24487413383f6165c09941fb93d626bc45789c2826704cc4e484b1139504ce20187e1120a249466d899281c723044e3404d896e49ac20181fb24bd00c6039878f0f22048c53c81390da22aec20c86b900920134409873901c601e4018853709022dc493592610e82100c134897d19b6240a018c0e30e92099409186b90da229940248a7902721e4402687390e7a204c039841903521e3c0a1813f15761b3c2a384111b6216d4081813305920fb420a873517061bf43128623043e00c40b041338a8e0dbc16281330dc61f02081c99104d2256a071c1230d721b440248a7902721e440268739102601cc3c78143027e2aec53284190ada1b3c081854701c610466c386fb15e22dbc017817f82be1f1a071c547064a1cf40d48db10b6a49ac3b2874d05920fb420a84110e6a2e0c37e86230c4a087c0b08d77006305fc0718030859330a43b78d950c5a35c43ac8ebf059202623b7c7270dfa40240b08fab059218aa3a6c01d06de0b1409986e30e991d963b28a030efe275a3b2cdbf0fae1dfc5e6474d8f822ce2099c1330e69040e3688abb08321ae42b686ab0902040a39cc27d067a0e0c1a08ce7058a1bf40be8628820714dc08184b724c23b24142c1030e820a1439c47418fc2249239cc73908050a163a885c5050a272a39cc64f003a310225bc94d125e27dc4cd84499e8a260a026c0730f22048c53c813f02721b4455d8a6508321ae42b6804d06310a160fd8953123e095c4a241fb83f62eb447e41fb975a245412b8906820707ec4e9404d8f1e141c3c8853b1c56040c224875b0eba01348848285004601941fb85ed0dc61bec37e8db119de16d40b0836f161639143e044498892004c2eb875f0756008a224cab708921d642ec810900c911263af8c93004501363ad9017156e3764313824d009901ce3c7879102461b4455d8a6508321ae40248a790d9e1aac18480f70e562d6c25b87bf090218fc679854700e611243ad875d04f209ec03287391cfa192a39cc73d18d61ce239ed06713121eb44f64739a1fa099429644b794b6454463584b70a6e1ce437f82652286060439e899104de25da39ec2e518d600742f392688e731cdc54e8497052d1cde3f789d28dff43fc63591510a5b00743ab44b7a1fe0074192886500e7450c25b817300e512c63d1918a858326843f089fa850f14b42a3417793b616844f541238e7a1ed43db81450f221e3c39c805b1b2240fc11687370e5e34c437183730a6e150c29e841515b2005406a8e150dfe18ac09181770ebe322c01d8be3063105de1608177050d048e00a9151001e3a2425881230396327467785930f8216b239ec7b50f6e05143ac878f0e72016c6c8903f045a1cdc3978d3106e614f47d7841515b2005406a8e150dfa1bfc10d811902451ce60a280590b0a1164472801f0e560d9220cc66b0d9210643c887b50f6e0514116805b08ba11645be81f711c9185e3a089c08bfb256c47f894b12922f7449f44198d9219ac39b878f0f6a1edc3d9814506e6016c20c823116f9090e40082430c0517d629b866507e6295423d8af88b5f24dc2b3c92f0fea24922b1c065005e34dc1e391c0853324bc3f98924824b185c48440239aae189a00ec023003a1c7c3434023824a008c3b782988a5f29c43dc442d9b861972207c36311d90a664ce829913ed0ea66558c9b057b332c01742998fea0072092c0230ee6049492b801c845f25246dc859b002a256a01ac0351199060e4a187e112990496092801d0e3e45ea06cc5cd0626067406c8207045e0af2092c1250532310c0c140b7816e399214ccbbb024a209414c8790857b0674793429d857a10b427e850300da403a14cc31301ee00742b582990b9a0a7214cc12503061e3c29b829f17020ea414c875e875304940c1878f0a6e0a7c283831301ee007438f8ab90c0a0ed41d08f4b0df20b343fa887f120a103c49241e38ad603dc0f187c4853f004c2e992828307060c2e9827903362cb41b1823b0006181a0c1c6590ce603dc00e8183061215ac14ecd0925020a7c1664183824a19643398671003a0a742e785f11a124a0414f89b1030624ba14fc7f503e90a760928b810ebe09ec032827b053a0ea414f90a30f710ea615883a906c608ec3da429d8bfa0a743db43a98562364402483cb0c0d049609287bf1d320072092c12513ae1c9400e4125824a19645dd81250cb22d6c75a87e315c603dc0c88f4b07c2065439c873f14b9064664985b8824b03dc00e871f032215ac09282cf0c7e0c7e64487c50333057c2db41259406049456a85ae832319540c882750612001400e87390ad62eec31886710be232e46498d45019206641d48c85063e27b21d4c73d0e721d0c8ee431f8e7a1ce4642923b13d5) (ReplayFast.packedGroup 6 0x4cc37186f500e62f7c4ea892d121a259c73589ea80e731ac18c80731dfa2594528896080e731ac767873d024601cc4bf849d04c901ce62c849d1c623d14039417b8a0e05ec688812303f608044d4899b037a265a100cd1103f60f7424e8a971c3507ee692895e837b127454b8df682f739ec4f3412393b225ac4888c7313d1042652d8109193a048c4c88977127a329c50c41239c8e496c24b826f0dfd04264fa892d121a26044b3837d13d5040e4a3899502f624a206ac94b092e251a026cacb129100c620c80311e3241543dc8345009a1e443c782dd01aa04242a1810302461efc93581bd128225f47698fc1120506f6201903724bd048e4a1892512f209a43a74103809a00c482a879102461ee43c781090a860c6429b80d50a0e0b741a28f190da21ae43558419020600546c3825f043e104418d8133071a1c9c3e4859303f606f4482899b128626547068998837b06f41648986837b06f414289508207256c0818640821303543c78791009a048c01890551e321ae420c8109040214ec18782c105cb256c507899113523d1449e42c1883218fc18d81330dc61bec63590fd05ca3a1a100c547083212043ce41098062415402681230d72106406a87bf1e321aac93582010212086e4a2897b124e3d144c942018b8a0b02084c01d02123c3c92e41bd84d210220bdcf4512f903563c8804d00621ee41a290551e3210640bd80d4830725240de892a81ab013401890550f22048c3c7854106320acc29e85331f6e0b7436886b90d56106406a89e91b8627645078d49136612746c3825f043e383c37d8f77140903567db818301aa23f4496892f127a249c4958595093a361c12f821f1c1e1bec7bb893281ab3edc82a80d512b6252c4a4894d1b7223fc4a28d87093a097c10f8e0f0df63ddc4a840d58f720d1478c8771031a2c6c06a85e68307170463585c51442361c37d8af11b26383a0bdc2dd0212060c0bd9268837b25fc7a2899682f706343b8817b163625e20bdc7e1089104263a0892e81ab248c327897a809b3e7409180310f722e8482a8f190d9e10640848493009a39fc0bd404d8212124c0918a7900621ee478c8f9d009a1ae43c785071d56415409b86cf083203542188737106a06f42588551052d06f60de80311e3241540918a790f723e74755879105ba013464e81090d721b3c09b849301aa1cdc72384190f1e141c218874722a23b6c5d082b9056e03240d587c104021b8c5a58628837b3aac20c878f0a0e00c478c812314f21ee47ce9055009a1ae436781370212124c06a8431106a010c3c882dd193a1cdc723874722a23b6c5d086d10b2613cc27a81bd04031cdc3a387c105821bb492f849713d506f601d81a7037a1d6c2eb80998132019208cc119043506f65af820081ab03542b4856508e6111c2eb8a90821300c478c8f9d009a3aac3c790551db6042429b853d0b5a2f043f088228213048c01887b91e323e7402686b922a23aac82a8edb068a106408483911c8e1e040de84171a4217144d089151d82272a1c8c64112b506f600e9226827b391c4bb4109824629e401887b91e323e7402683910d7245443c785071d56415476d813d026e2e8436784191f6e368c0bd85fd1b6216d43ac84a5094e197403280ef0ee205840de8c6b021106f676a8e48821333bc3ab404d8f1e141c755803120aa3c647ce8edb02461ee45d086cf0d72106400a84810c7e1cf418d804d0266419437d8c6b21fa05ec2498109037909964a0897f130a3b2c4c341bda1fa24fc4b587710ead05ee26c885f179e2a42084c73d1db61d5c0398771085901ce4a4894d1b722a5c47f404d8f7e1204679801d002a1cf431f8edb083205ea018c1230da22aec0188729009a12043e387c5026609042db825f003e3e7431f404d82461b4455d8a65083206f4026801f1f3a1e3c0398eab0a0e10c2026c41902461ae43688a65037a2aec0188049021201340398265180a31ac192840d13ea28843d4852c881b31ac1928e450a59099613287f11db50136026810982461ae43688a65037a36c455d832500621ca453c81390ada21d458f8a5b0fc6097c120823f047a359c31688610b821d643ad85d71d7e0f8439e81090a1a1d24270840c8a1b00743b28756882f39444a741bd80e6048c3688abb14ca15b40de878f0a7601cc3c8803102461b4412f831900de01ac120804d1cc217dc6b3403182461b4455d8a65083215b43c8878f0a0e01cc0188eab003e0c3420b81bd086112c620c801d052e165c4e28a531d5110c61928db10bfa10c47a0441782461ae43688a6515761064018801f0e7a01cc3c8830d1db600743df8481043e33cc0bdc31b02661bec63590fd0ead04ce3e3815f0f8900c6039878f0a0e1e4420c8123006204cc240821f02f611fc20b831b805e16dc18d44178da22aec3df86b905ba29e409c80490d560c64597838d0f921f1c2c9872724520b240fdc94f03f62612164c2850f9e2502142c04119e6007492881fb12a6247c31c8a6d07c21fe46bf41fb84d2207a0bdc133043e120401880730f1e141c3c881230da22aec35c804914f21aac2a3830f0bda1c0c017848108322aec20b8a6502f6272492789c682f743f43df8cf3003a15b40bd87c9071207ec25c85591b8505ee2c9815f02f607ea10fcd33152507ee87e8d3f10b2228c914417b8272))) (q (q (ReplayFast.packedGroup 6 0x106449889b3140a271c4b589111b5239ac4ec40e3896a007414280310cbe19e420c80e302120624131837907ba31e455081fa86f3038c6c383790f922a4c410437981c606240848481096a0a1401886770cbe19e420c85930a8e2c641bc804c84c7062408480e3090212d401886770cbe19e420c8d991542151c02687930632014c2c9884c8313038c24080310cf210641318d99031201cc2c9840d8f922a4c1c4831a84c704240718481096a0a14018865f0cf2106413184110819105e3db8bd115b1103620681bc8823048c018865f083217046358fd50d721bd46f686a0881b100c20686e30f8a164c774440d8c622942201c951140a267c499898705e2331a1eec4810062197c33c8631083201cc2c987c516a61b8c63581bd14a248a2131c10901c6120425a801d050a00c433b865f0cf2106463c82971bc207ee60481fa8213038c24084b5006219dc32f86790832249c4c989b5135a1e0c084826312f605ec14b88bb12c10a5e5a79055062a120409180310cf209d46c3907b04be2b6422c87330e020c6c76e856084c700c433b8481135a048c4d78679083236644d8859500e60626029830f04fa0e1416a815d20fd042601886770832038c2408123135e19e425a8907021236644d88e0d128904260188677135a048c4d782850cf210640bd89b10a8e165458c826281c700c433b80e324c626fa071c12301c60a5c4fa40e3896a038c018865f0cf2106420183dd02120c2458c827500f617cc712817302da2b34278875e8213038c07b8c9d080600c432f8679021226a449e8a19132225dc6b78ca68213100c07180f70062197c33c8109124a257c4cf8d6d12f1042607180f7024612d42018aa1006206241428679083235bc0848f170ada1f8442943dd8312048c018865f07b9100e0718189024600c432f8c4307bb36c48b2837d896a0074201418988322674507841924cd038e25a8123083206241ee8e3f01c606241ee8e3f024600c432f8679081a0df4496894b19b62432206c9511266336c489437d80620a1433c84b503120f7471f83bb003a0df448f8cc911f90df625a801d06fa2534201c56f195d0f7625a8123006219dc32f86790c62106420183dd12b6283c49e8a19095e06342e187fe880712d400e89e9125a27ac731894a87bb00c432f84b5050a048c33b841907ba3c646f08db10ada45bc25a8de1003a30221eec0310cbe0a1433c8419037a16849358ee912a2267c4998f45130d0de6774873a831300c432f8189006219e420c8379133a24944a1837d877631121bcc419006219e432f8123014601cc56e812306f239e44bb437986f2256c2cb894c86f300c433c85c30776197c87f84b5003a0a1420c826706f224f43d2875686f3099c2c881b316aa1aca051c92d12ce27ac4fa89990146252a142c1230062197c33c8755050a0c94240873706f20ef41be83dd092e259c0d98cd113310df6018865f02460a1433b839108320df433c8325090218c471f840301aa0c2403d81811c72497a201c123050a00c433b839108320df433c83790ea218c40c68ac307bb048c14283250902497439b43bd93d6125c4e44391935e125c4d5437d93d2125c4e34379925a125c49443519212125c48642c994fe1d7c5e88bce850b0b24018865f0cee0a146e68533163235ec6f780c9076a1e4c16e84810cf210641a889bf135224f448e8e0514050d4639f840306a21f844ce892519ae267a1a8c92f13ee335c4fc42c9a0a640ec09180310cf210640de849d13d224b44a589811e8a2662142d03b0926048c01886770cf2011432f8419050a0b041328c71093a01cc4f489af125a259c4f584df15010b062a080310832310c3c980730b262af464c80ff09aa135c2c28ebc850b00c433b865f083219e481d8123040209948298da881d713f428080eb02ba3ffc26b4265932e259449589db157e25fa100c751093a26bc49689671de227aa0c1ce1f13a501ce018865f0cf21064039848121fe060c4a7893112d62674502883b141d060e018865f00e612040c18189933e2864018865f0fc227e20c1c0310cf2197c33b80730902060c87f8403031224944af81b305c21cc44bc8c4520763d7a0c4c0730902100c01886790cbe19dc0c1820112ee062401886790246259c78c903b12d215b4420821f892e086e1dd851d19a5080601886791d86197c039848121fe19dc20c8201151240ec25786b28403099c1bc8a9b006219e43f0892e83072514493899312c226d44df80a384ce0b845374073806219dc32f867921fa01cc81d885900e640ec018865f0cf210640fd8073207600c433c818300e640ec018865f0cf210649148073207600c433c80a30313257c49f89211e8a2572051c0310cf2048c039903b07c6170c3fd892d1246247c24e8cb480e700c432f81230cee0c948e580310cee048c00e807301ea197c33c84190402224442889b3128a249c46a899312c226d413382e1008f31141de818d03120d4414880a3008d080601886771bc2197c20c917504023c642b680310cee3784091801d09290806018865f0cee19e420c8b67020605ec0fd9229114615144cb41fb930a47fc50241bd830627620bdc21b1365040e08189c6824700c432f8fb7000901ce018867906321e4c01886770a8e00c428386770cbe19e431884190f1240ec0bd863f0636) (ReplayFast.packedGroup 6 0x7ce018915502ee105c355841110fe07cc3fa8a091ba60ef2208c9b113fa27dc31d83bd8b8629aa081c39b00622e942508255095205dc24981f906321e4c3c884ed0d061f1410283bd01c61b8c3578103080710d43fa83dc8207007416087f512e2099c08143dd93de1ea450d43bd806209540fc82051ede322427687c483e707cc4cd439b89262e0425484a103f245ec67683991b0a0ef433c879105ba0a5c612803d1db60e6c48d8959175a28021cdcac10fda0e6c64143bd9db60c643c8866b1126142c56088bf190635bc3f6839b980625321bcc40313910b963c78f710f250b263d489f285872654346899a83f307e42d887c883f307e43e44297932a2414607894283f30a5c5c0875d0eb213b42d9802f0f8e1e3c3c98d9f03f20c62160c969110e27ea14bc4ad09561f242d985b118be475a142c70b0e1a00ba12ac25517cd09861cc83fb17d509565c08b29073200ec18c879309da00ec18c87910cb23ef460f8af1096e12a401d84a106321e4432c8edb0b4a0c9c12a8259888228d420b42558fd2224a01dcb810cce0e6c01d41038df2095412c85c7020509663c28e5b156623f4706892c815702ac4e44255803a272c4e48afb12c5081603e8d1f027b15ac01a407d8ce6205409e807d0956004c0088cf50a6e0fac18684fd0a02057442a407d9c6e00c48aa80311c6e02440028ba70ce6205471b80310122001409e85d1008608141428e370ce62054048813d0ba2010c1028c1109560074487899b129a029c17984bf076a18140c0894d04aa01f44b48a4700f10816339880506263b920bbc9c9077a02aa09ec1770279078e2e990c482ef078c0bb413d812219540dd8177027a38dc0028673102a14a4102879103d22ae42e981d1249a0962102c9d313ea247439b8c4f12b505de32a86731c6e024440a81bb0212098209ece37012219cc40a813d040a06ec0bb82619db6208a102c81500620c3467a8043040a09841208e771f9a01920bbc673102a02440dd81771c6e00c400282848187030c8608942850b07cc3fa826393de245c0fdce0d12a9078e0188b14837719cc40a88050626145a0bbce370062455209ece370213007c81e4103922a27b470689528157244c4f589f9189e2542048ce370b9a02442bf80ab00ca39bc0dd8ad28157024460f80f71c6e19cc00f85cd102a00c400984ab07f235c42fa8a470c56302c05585cd10661afc1e58b8f0e3a118a055c1030e3201b445340918b9a19cc40a8e37006202ac3158dd7181628fc01d81ab170217d40218aa701b204240818edb0a0a2a4403290c70122424467d813c815705dc33983fb0b9a328c40a83f3008600c421d830d1c6e0fe455c819d1db6208c0188e370ce620541f985cd07f22ae40ce81771946455474f8ba50f1e005405585b301c606f63fa817b93de383448b417787e638dc2e6867307f22ae40f484b2827b04f40618b550f550426018810309fa00c40718e9e8207363c60d40e3933614ec4828533132a00544cc80e31c1a250a071c0310a760dfc0f140a384ea09ec86b802280e717547b987051976057c2db863f175611dc5f5403180e6038c051848100622c64299925e8063042403980a31c7e038c01886770cbe19e420c81030a6612843c98d7b1bde0b0c16441239e8a266a084c0a30902038c81d925e8147038c09180310cee197c051903b138a26ac4e189c910ae2702051c1230062197c05181091302261c4bf88571305042603980e3006219dc33c84190212040c58c8547052e497a084c123006219e420c905302121e9c4a54109a0a600c432f86790832482c20c80310cf20a140519053037a01cc6e6810902f60c6c549859302ee309a0c1c77118d105de283851902ed05ee1f1838d0f92164c5368f770a22243a084c419006219e40519053037a01cc6e6810905c905de48888fd1b9e3d1447f41099a6a144428c890e8147038c01886770cf210644d5905302f501ce01886770cf2011420c810903f640ec0c18c7102f607ec0188679083240ec0bb8ead03f600c433c84190cee0114084818318e201cc2c9865f207605dc09182651e6e1b8c3e282e50b42028a0fdc1770212038c01886770cf210644e389ab1252258c4ca85c31de227042408c4316ae274a0bbc0e30062197c4e4903b0cee26d420c81090cf201140c18c7102ee07ea0c1c10909420b020bbc0e30062197c4e48109024619dc33c8045083231c40bb80728213060c018865f0212038c82989c8830704248298182831314cc0754183821203dc07180310cee19e420c89c7135624a44b1890912fa17fc2e1878505da3bc458889c10902060a084c0e3006219dc32f86790c6204240c4903b135624a44e48909128e177c2ff82f718cd06260718123006219dc32f8419031226d44e48da900e605dc0fdc3dd1431062676d810901c60a1409185c3031200744e1896319d625f20c4c1090b863b6c1428123006219dc32f84191b5243f40c4896712ba07ec49f41898062197c33b84191b5243f408485c31db60a140918679031224b448f892303f71dc47aa41898062197c33b84191b5243f476d81b3031226b44a285ef120d062601886770cbe10646d481090b8606247788948831300c432f8677083236a408485c30cf218c40c682e10312240c7a28ece831306cc633410981c600c433b865f0cf2)) (q (ReplayFast.packedGroup 6 0x2a140ce81cc82a301bc03f923704ea03140a88fbb05a2067486881cc82a301fc036923704ea031427f8d551a8a33dc2a6407f84ea031447380e100fe0e341c583f51b1e35542dc81cd1e1a0192062c7590eba12842568b81095606f416b82d5038606e48ca83991b1e0314308810f008a054431d410f87de14e428140c597021d740de82d705aa0e64154838d095a06e425085f5018a059c311810b021e14e40224623802a188c4f889cf12ae27fc70689188c4733b425d42a98eba06f416a84ad05ae2e040e18d8f073212ac8ca86250552188a31dcab919da4112312c75d037a0b5c5c081c31b1e0b541cc84ad095646540a082ad0c472a4c34385f5986e038a0dec1bd01c2317c3e48b810bea0e622fec9430bef1fcc4a645f5952612ea0dec4f11702128407092370bea03a400e84ab095a1d7448c89cf12ae06f44c68819134906f600a82b3070a353c0de45f5997a038a2f9c9f3140216544f145ef89861e3a2efc63b183916b601a89168b43266424b89948b2f20bc60889c48b1336b427e457f9116231400440ef94e603ba2b5c0b90a8204322b4cd6f120a2494176895e8acb2afc4cb45618d7e1adc8bd45598c8a35d4032439b8286042a17bcb4904730a0c595414f89ba16540a79120808f00843268ae4806b0bdc5098047137208e400289ef006a141c29d8558806b213c11c82f7008e284c3c78bb3108a2d443188971006a0e6a2acc9df07c630544fe455781c20c3c02285f302a244da13dc85713bd08e66e682f70a82011c46c917b12e2284c3c29219077a21ba0a7c01513dd03ce05d83150a82011405e8c630d16053c11c8c4301e631c413d83d51df638ec15642398d160c542a08c63029e08e482180f28aa315043ca42539d622f6c42f86a0815b170c0c14047a30228944d1840505ee284c07a88ef1162219c05689550aa200744e68b8d106238b4761897104ce37740238a08815b0bdc05680870a862e3412945519b9a37745048289010e101417b8a1301ea25c45c68831243218e41cd854589ea0d741a78abb0f6913d63dc858714f507560c6877103a90bde4d182f7144e1f844fe42f789ea460451283dd1c56011429185451412268c49b801513de154435587b7068a0bdc4b88da512aa2d445e289fc85ef460451287b709ea148c504801513de277c1878dcd10260bdc56c8bd917a2027c1c2861f0f8d15468c08a2509ea148c504801513de15445d98bc505ed154627a83dd1c560114291854516ee28244dc893703b2286c2e28c4112aa31c478789cc83b317543828f73197601cc099838703b216dc2398ab48a8b282400e87711b9a31c44aa45238cb2204c56d8ad50cb217346ee854116b614363ed8de514cd13d62168667126e1964504853b1d3e307c5a89207131510b629d878e81b7036c84f4251885a186c06d850080d30c3c07080690eba2d8c5c04069861e14ec6ff8a4107f613d40af80690eb6094227ac71309e901a629d8a4107f637fc0af8251149e09fc140806889f70bf470044f5a1ae13ec586426382be3172043c0211446021c513877d0efe1e0450989df12e2199429b83f309ea2b4425080e7085a12a2043c26314261e0c4ef850d04c6284c3c189df09420084511878512e214dc3cb8937002a27f47038dcd15ae2c640438a0912aa268c2d885b3005e326c3f68a25011e3d144c542638042288c131853d0a45098e0108a230cca00544e6850d1056148c2a189fd1776098a291c0211b8e288a27ac02114461e0427a879712e114360108a230a6e1e3c2948671126e28244e68021144614344ef882b0f06284c3328bbb12aa2e6c48b8517861e342a286c021144614dc71a8a130f0a1e4c4b88309061e30e44aa44f58042288c3be877f0f02284c4ef89710cca13861f9810117c62e0425444df81762ee225bc53d0f2505360a689e2834f199c18681a68187030c480893f05e6257a258c541095f0c5c7bc44a98bea2c92115c667061a33d465b8043034f3b445c8822b034d125631481ef0e6912062118449802a445a1b0c3610f1a1622051c2790145111e4e98a211aa2289a21dc30d1ef110d64a689f7168e25a2218c0311d3d10b62eb85d900c9108e01880151d3d10662918bfe85930b2400a852322a110463fa899887bb0c5c25942c987ba0b220dfc7c9164e06fc201c389005d0b266c482c9143d0f7601883dd0806342216cc2d913b9100e39e87a9133200c420143bda07a2aec36a8f2a811f09f41c280530f8e11ec8d387172032092459b834306be023c095439b8f0a00c44d18955126e286c2c88267036637cc2e38a27189a2a6a12ac94304ce0b1a071c0e317021d7418782550846011217bc03113f90b1e57d89a0806b1e3c01a868284ab14ec25084ad061e31f20fcc7eb163e27f20f1c67303c5038e0fc80e31d3d07e607181f38062220a092c82f003a2eb425c8125122106f61a19027067505de3ae875917a9040e0818905195a23fa081c10305ee0bcc492410392860bf448f40e3970212a425081f9073600c40818399070a0ea42d884170f8a11e40bb825501c645545d281bd03e50956163850283e7266c487898300f2408a0bbca350881040e250825509520e6c018817709262e040fc9155174a040c03e81f31b0a007c65587b50d561044635887f077a1fd44828c4f13310ef65048dd314d5) (ReplayFast.packedGroup 6 0x48c4fb462198421dc48e28291068e0634492458988460962165c035064e0c644e686210f25095e003917b0846095c15cc5ad13de27f44ef8d6112e104a64dc89b7124e26cc09483611289095e3e786e322f604cc3e285b7000e095c318917b0cce196421182b913da24b44f48edf12950ae600386670cb247f43e786e30f8e04cc3e280070cce196433285b71ac60b241658477008a0dbc3c38589126230fc4a782e10e9e0b843c3849d05720adc06481ab0c5e1d642eb85d90eae00742a08af5015e04323a7c6590dc61f622c4c6310f9e1b8c3e381330f8a199c32c85b71ac61e1c24e82c908ee0dbc2c4893512a60b84133874f0fb32d7c7e5474f8ee21e1c00382c90e9d16263c3849d0b8a162448f8771186116262e286ad0b12495a3a1c92f13f627dc76f894c86c317142c442cba2f61f3c37181330f8a001c33386590b6e358c12b8ba90dc61f1c1b783610596350a1b0c953126a25bc1708267242d0b2e37187c706de0b2c92a891e8597108c7ad894b11fe358449f425781ee18fa003c6e30f9e45ec09987c70f8a108c8988385111600bc2258477000e38b401a830f1b9a33cc13d865917d60b2c12b89ed135e27a45cf89c284af18c46f0827b0cce196416c801d04ae249c4d9899313563d142b7894514ea344a16cc9fb13ee27145298d3884af09ec32c86671a121c843fa9155133a095c492427ba2f6108c3d3874325021b9439182d913d9001e371917b22621f1444585930846001c2108667061a1e4c283827b0f4e4a0437289ed1ad6277213dc9b9142627bc6b589de800f45ec37187c52262222c21183610fae001c3ec89b9142627bc13d89fc8fb31e9c3a1927f0dca24d44ee8d7d1229001e3058659000e382a3ebc6650ce21d365028a070dca28221b0d17b0dc61f1c1c2844b0f8a44c444581330bc21f5c332874d06122c64207853d06c201ec0d18fdd018a2b323a6cac521f63244372874c8faf17843e28133226200bc23b87c7070a112c445868317d61f5c074868b21f616bc90387d91eb6250a3ecc7f51dfd1f5e2118547163209623e7ca5f0dcd183e49e860f0a6612844df8483127a310c48e80eb007214ac73647bd94a643aa3d5cf0913ad02f618a80bc8f4f26d437289b68d171a2c8c447a388e61aa2221c6591ba110762ea8cfb1892028c22183f9083a0eca115c0330455067e3cb819f1612135c15583cd18911e5e156879705611dee2ca859b0ef5123e1e986710a7a10bc215846b091d1d1632c84a10e891e7611c86da8f2f1d6c79a8c4889eb174c27a4795879a181a3bfc0590da6237a3b9c7c50f8e0e1c44544b7896e17f44ab44b7863212dc43a8ba4896f25344a184b706321fd47138954896f12dc00280d51296251c00e88ff129e1dcc4a2852507762edc4a6477386321dcc4a485370f251dce25b800501aa252c49f88ff20d2253225bc319096e24fc48f831912a223fc4a28e6b15fa25220fdc9ef03f616b23b7cfff20ba0f6426b476582820cfa3aacabf08951d467a2844a8e9f1d5c54f826712dd1d364cf87499e8a24ca308c6af071e23ac388862e811b1d7c6898611011a426c7cb41e98b9a196437d8f8b1bae07a48c18b788e8f3ad414f80228e831bb4457473d83662aa2201c4030f91033e01c80ce89bf0c4426f473b88ba2f3a2bfcccf19da15fa39cc533061e0c246bd46ed8dda0bba2b9c573043d1cde18c88748e6306fc2368aa48e531dfc68d471d8a22346238ccbeb01ce0b442eb862e8e2f198c0e0862c85971d6c16546fd8dfa1c4e475862c8dff150458f46ed8fda3dea06dc6ed0a0213f406f80db15bd1bb63ac8a4317011ac61fc80b485df27dc35889fa817b02ec2a080bd177105561778046802300440aa800e802347940aa80108dab222c3e446d1861e343a115cc51045500ce186803280e73ef403946cf88e60662359c4b11c6603ca346c30904ea0b4c566815b1f6919761848275038e1972345c275196e1d7c2eb80648cbb0b4c566815b018919166bc80648c8305b40d0463b98921d7a205c2fd007217342058deb1f7d12fe25a801d097d033e0d880ce8aaf14ec2ab462381ce37ba247c3d308b6123c59a860900b221222cfcee5242a172427ac5d100c9139e27a90611e2d112e4bc86231305033e28c83e3093a1e0c273859f019e112a311c7ed0fea188c4c7429d8a6e2c3c020866507e62cfc14e46259b42066c07446238062262a310c5330b6d17d6074875e8b731e1453e455780d2155a2ccc4b50fb916263b88c40811f005404741df803a077a2c0c0150b01002e319800a8ac71db4146455380620b3a274c59b09d1153600e8dd4895b02d489744a7896a2a821fac07910450e666249232855312ac2c441e38026078a140c5090b3109fe3f18a30838704846cd41bd84ea20b20dccb810c41059e13e87bc82a309d4473412b894a3952076ca57016903a625280ec816b09fc0744065816a019208ec11d00c90486090806481cf039c03240af815e0192093c12700c9022e0458064811b023403240ed894e0192044c08900c903a614080648127024c032408381060192008c0110255003e007812a818b003c076407f84ea031403f85b30b6223ac16a87130aa632e203fc27500fe054416a80e9188e1f2a0a8c38d11d501fe03f923704ea0314036806f02a20fbc68290b90ac6))))) (q (q (q (ReplayFast.packedGroup 6 0xa40dd40a5864203e43c28885114a029443e863903ee0b741848b03110107de19080f90efa22f44508015113a020444c8afd0f26225429b856f043e2242052c32101f2228404088990f0a221471f802d1f3a0c342e588b115fa165c4488483014a225207cc321010222640fb80f9114a18dc31c88910a5221f207cc08111320c840fb86311c0e2254013802915ee1e443c7889105ba141c29d864310f221f41bf80f9110107de0408899064200ac01686130b82171c2e188ad114a158430a86e30b3e22f437488b10cd632cc39787910f1e07dc121459f8f8e1f148a4888a864322d4190888c89d72ebc45843218fe622820ddc4fb111901fe339881503760c4c0ce859f00fe0c82040c081113a12743c18029005a13ac3ebc595114102063c18029005a005445e87cf116a228428980808f9f005431047c18eb21ef62e985d10cf91e9e3308b8304822c02160c2c112990236184875d0eb202347268d448edf08bc4a6474f93de00c44f8474d8c0a0e8455c47498cce04062ea87050201189e6b089968203189c84b81008e471f243e2918107121c0418d428b8eb20a2a379cb131cad13d627a860487730ee439188f287731bcc47b8031077223ba39dc541163203ca379c6f311a11c961e284d28e4723443f988e28de71fb447143b991a21fd4471423d8baa1bcc35c86a30e5e0ee411e825e8e430f1426b47158baa18bc85b82d68b3f19cc2cf4713916a21ac40842639b26098a261c3cd098602d2384c783133d1b9e1338bca8db7397c3da41c9839247ac16a467d815e135a323c0130bba11d2254c2310282016a05ac0b50ebd0f4625483f317c62e021e3cdb119de1f020c3c5cf17e61afc8c78601108e0f441e3806f030e11d231dc2390ebd18a613a8bf51891067e05d819e8c4310c444140ff81fe37ba2b1c18106a6099c2b1461b83e62a0a308c53315b5183e250853320da14040ae876e8bf302bc26a45a3879a0bda046c30904ea19740464589844e1a92007c157001d156613b8559043221b459e44758d461a9c23a84448aa3267c2d0825485830b044fc44478ce20f4c57f81051ccd0e9e037806b0b6e37020bdcb7505b504063e282630f8d021e371808702f60e9c0808e9f088e45ec3e287c706de057c2db806f08ee364c31f862d0bb203dc0d581cb07ba12fc3928551120a24045fb88fe8aa3495c38a8708897f275c4b492531299111e74f83a7010e1b8c3e287c70716057c3c8802f058a11dc3164441861e15421ddc60502da37ea080c08702021e4215acf150c510406080917a84f7128429988370e76135a0c4c37104de0ad2080c44107760e9c0bd8189010e1b8c080827b06120c4c2c4891d0dce26fc25f8b8518fe183c22345898f1e1f143e38133165213cc389427b810e0e9c21186e304f61e3c3e287c7183e14cc20b8b2904c616242fc8b9884f71b8c0438189074e110408083bb02f6247437384bf0b4631fa080c529164a09ec08045a38d5a17144df86471c0e29ac4e944bf80fa39c46eb893d137e0f847494441810e10b21ddcd0902f50e9e0bd83a70dca34221d3d28102f7062451386e3010e05ec42742e384ee1d1436d417b8f8a1f1c099878f0f220b740bd80f717760c4c4d1844b071e18fc4b88937049616dc279862d14260b663c2873c82f71e3c3e387c50f2204cc4fe801513de00d40bd89df0b6e0ae423b82c50c5a284c16c853d10ae26e216cc9cd0ade477a0bdc95513fa005401a8e0702f6273213dc041074d095e2eb85d900c9021e04381898f7e2c54373412399c614ba043d17b0dc61f3c3e287c702660dbc0038123010e16dc0c48a131422276c4b686af01ee2b1438a891304ae09ec33e85a30fad095e07b8ac51422284c1de88d90b461d320c4c12303121f3c371917b02661f1404385b70246001c3e3836f08461abc07b8ac505721b944b7826705be485c5e589350cfa236413d40878246001c8bd86e30f9e1dcc2258189010e01f412b82e321c9095e0918f9a810f048c3e786e303121dcc22580070e9a021c01a88ab18862b1412b87488313268c4d086e5133d021e09187cf0dc61dcc2258007031219f416c82e3010e4862171c6e5126a2afc4b742d994261fd44fc42578dca37c20c4d17b0dc61f3c3e387c5111609041258773024618c402186831c6e162418981fd0302062439189c8831306243a68c6b158509462b782e283131e9c4dc41238cca048c096c9b9107e26c2091d17b0dc61f3c3e282571116199432c80070246310c1288b731702062409682cb933a268c4d08b9f132904b68bd86e30f9e1f1c3e2825711161dcc00381330246094430885d70eb62dcc5c086590846103c0968667188615a43328b950596026c68980990f1a0324075859705b216b449b8e0313f90b663fa87fc85971b8c3e787c70f8a095c4458773000e04cc09182510c22175c3ad865916e6199c62186650c620b2c78580650b2e0eec3fa82d8859745ec37187cf0f8e1f1412b888b000e048c1288b731702092c32c8fcb18861994318878d01d60b2a1ddc01d13fa2fa44e642cb9886165c8aa8497059628241dd84be85971fd439087bd1ad109461fc84f70c3618ea091d17b0dc61f3c3e387c504ae1dcc2d886670cb2001c0998edb08820b2c2c484a10a6616143c982dd0632094442d84d70136495c2258621125e) (q (ReplayFast.packedGroup 6 0xc483946139e9216ea223ce370062123c22380408b7316e41e68738863f154c018831e8b9700c47cd45b989421ce48a086228b5f161434c8aba89931324074455f89423a922aec0591dc514fe3b889428a731fd44a1452581d2019426a419f8176067c63780e889f71a2c32e80e889f3243c48287f50b5913de500876d129913be037806b1c9113b64aa8771042913a601884e8829f053c4ef41a7834e41ac02144eb93ee1dc44a644e98fea00dc3a744e38b9a30046b3888e895f16dc017855d0f91125626d84d71576341c0744447888e123a241c0bb062214fc01f8f9f20560442220c4410c92352a220c9370c72284a0e3c0e90942071c14544258fa6186a207c91313d635844b643fd9326250c492864301ca267a1dcc3b913610f464d8892f0ca227f21dcc64313f107a62e688750df607a4790846b09290e360ce8f850626325c267879686ff0e2c41043218cda396217fc0b9028d0bde0ae8b9285c726743f989f6856b2c4c46b427384e2108c2aa4271802a220a0e1c5bf05ee070a067c27304e2033a150c9ff13c2443c2ca801513e10a4e4a4849d129509e601887af1426170c10a42439bd219cc09e4215941200c450641f793c62cc44a440cf87721c4a013c0270772033a0cbc3b90b71064e1dc8fa283130ee4013907682e70ee46094001804e000202ec3b9004e01720b1c99b0ef6265a04ac0950ca624c206dd0bb013d02965b684530c8d027e399914f04bd011e17f8046803705cc0b681630c42006c06d917b014a027c1b340db8036058c0188f9b04f2058c31081730ebe124c01880150336064c0c080db0cca04b40cb8c9322aa310c2d78fbd0b2e0b2c0c489ef13fa3354504419782c600c4310827902e61d7c06d8665025a064c0228493002a065c0c08407017a2aec32e87b903760a843c9850703ee266c4cc8627120907de0dd8621002a07dc01b89ee83ef1fd40c4892e806f16b44ef803713f906263fa8fbf121d036e00a817302da004c315878f0e9613bc1fe8dc919250296310917b142e027e32f8b608037058c310816d00360294184809e814b058c00d80f722f609e431081730ebe124c3058015033605bc0c98181002615fc649906501e60a4c39180c5217600ec05240c58f8e0d0c0ac80be803709e40b1862102e61d7c249860b032e05b40cd81930302006c20380db22f6419402280bd007a18fc149831b018a1f1c37a80a4818b18840af8b53014900f65668ed7071a031200dc27902c618840b9875f002a05b40cd816f0326004c649801b159a13c458c401b8c42112c31f81890376006c1b787850079006e3058c6b0b862fc437a801a837725a44af87f50fda25c401889748313188400a87c90f8e222c27687770e1a1e4c8bd840f054214ba01ecc430ad200742498621002a0624612803d22f6129c41a81bb12d23b344ba41bb8c162c4425c901103662d940dbc7ed124906266218569008200743058621002a0604018915501860a843dc87b70a5e2e1c355845b19c62fc4371818916ee06bc58881b30bce24c20d7c96b124207944b041898a6e38a458e842682c705cc0b6816f032609e4343911f0d12414c00a905501f6058c08d875f035e324c3808703111600bc3e48f3f06de06220d7c27902da05cc343911f0d12058c08d816f20a6005482a80fb03261d7c3e281330f8e324c27c836f19da2fbc0c4ca3b031226344d291ef12710626845818914721fcc4b49011155106264af8925042a3aca0b1cb0115e21bec0af855f0ebe18bc27b85b6823727e48538a1481f70d6c773852e81f347244c640db80622aec3dc82a10f221e4c29e868281871e443c985370d05029604887ed125e27dc4fd8a6113f102464cf899d124a29844d040818cf6109201dc6a908e61152019c1af036e24ca016c9c30b2a2712015cc490eba02ec3904027911a228401387f3116900a633483f30a72036a013c88d005a22440198899010222a40158029007622143c388a1004e21e4719888104ce0b7c15d4027804e00a40b182e90a2a03ea01dc03b112a0204454802d112200cc44c8027005222842848091110238cc43c84fb1d6a21f2048c03b112a00b44488081115200a46a986d110f100ee04088a9005a224433280331132009c014906b088221f443c88a10a2a13ea016c033113200a401688a10a2200ec45e8015113a12743eb84e2807700cc44c88a10a2200a401684e8806702044548027005a00cc4528e351122029443c803b10fa193c06180911129030e44680a510f200ec43e82fd010222a471a889100662294327802b004e14cc58f84ea8077029443c8081115238d4448802700523ad4333803b0456220470380c316f62252052c081115238d44488033114a01a429d8c43110a2204257887d05c2193c58140918a4a392a019c8a10122223404088a900d221e4019887d0cb217341e88891004e00a429584fa8123020445480a5117200c404888b110fa228471a8adb1122141c3288e72814b221405282dd01f2220408d88bd0f0221c208dc88501f2029404088a90cb2173408d86fb1c0e0ad208dc8a10fd222c207cc0a505ba0204454802b005203947c0888d01f222f41718189111103e6052888d05ba00ac014811a814b02047e388a881030c840408899014a2bdc44880f90f0a221432a887d114238fc43c852b004e) (ReplayFast.packedGroup 6 0x17b433c846e8327197c37d8b1f16021f1467685b309e61bf206fc7111c0e222c30e906c80ff01fc13d85db0bba02ba03fc07f04a61944142407f802a08d47b1805908a6492c35091bd0e16222c01780df157901860ce807f032625640728060832719cc0c98815123600541e5819d13a23834500407f8ce6064c40a891b033a274400a8a01079601fc7068958832700541e5819d13a2125c4de8a010a3a17cc0c99000833b00541e5819d13c612742f98a01137a19cc02f891b0a5640040c9819d8ce6381a0c9c67303d245ea0a7c06b071203f209bc6cb0b39027688485cd0cb20272098c14f13f904be09b8010823f173c2b0860281b306743338ae901b22de41c6841f00c102de3d7822f09ed020e497892b005b166c2ca861b002a0f2a013c7af0b2642fc0b1918111061fb43f58b53002a1c8c4f389d713f6020c1b38783016e18c433b86790cd626c4022892f1b861d04781802d017a009c56040b78fda1ebc441859323022d4c4fd808306ce1e0c00a89e708961fac3c882dd016e04547ce8813125e2b041fa906513620ee40134115859a0c5c0ca40b78fda1e0c5f68bbb125e1cf40dd40838f5e220c5789180805726c42bd89f8803302841ff84790d41005e8cf919c800312ec05b87890056356482785130a0e28dc518851b010600644fb818d0c9a005c1ce876710ba101451981150ea600042f3844d22a5045651b904f0a261e240158d59016e005c2838a310a36020c00c89f7094a0f1426b809b031a0be457940018ea609ac136915300020efa041c7891462005c2528a37078a141c6a380b70f1200ac6ac904f0a261b345438a7913ee27ec08f8eae802f1e245188193002e447c03bc58714f1005e0c987890056413c2898a31002e01e41128585207e02ea038c585157615f481f812f041900661e987c121d9005e05b8789005635648278513146e28c42838207002e27ec17c87890032135c3ac90ed13ee063452c8345017500663b383b507a627dc326818d21f1005e0c980b70f1200ac6ac8767209e144c28d8a31146e141c00b8585157615f410780e90cfa0ed41e989f70c9a063408a807108e9005e0c980b70f1200ac6ac904f0a26146c5198a31146e141c757823d01d2005c4fb83d30f7a238200bc0830e3e03d4202818d0c9a0be43b3829114b204c41aa83530032205c4068807002e01da11ec2f90bba43b44fb818d14b235341a28983167a104c5b681390ab6003a103c7890056356405b82f9209e144c28d8a31146e026c05c80af040e27dc0c68af2841f161455d857d041e191a0c9c7890056356405b82f9209e144c28d8a31146e064c04d80b9015e081c4fb818d15e601e478c911e840f174c43b41938f1202dc0e9904f0a2628c451b850709b60f4c4fb81930b8617144fc89fb0cc208f488f4193816e1e240158d59209e144c5188a370a0e136c1e989f7031a19341da87670bd502ee53f911e816f186428387891462413c289892f016e146c05d8a37040e0f3c02d80b90466064c37989f713f60ed40158d5914d217143b384d501d217a44fc86350bca1aac17787b51d5d08ce3ac84d4840f413c2898507146e1e24518892f016e02ec28d803f09b602e402d8a690cf6122c2174193a09e144c3f28eaf125e02dc7ea8a688177413c289892f03261e2405b8fb30d0d02de3c4802b209e144c28d8a31146e008405d82dd061625a405b805903261a1c53f825d046240fc40489831d1e233a0c9d04f0a26266c3f38eae812f025c0c940bb946e1e2428d803f209e144c4cd80b7097602ec11982310fce1edc75740bb8cf6097410340b78f1228c455d911e8057413c28987890a3628c451b8507005624bc01f8311016e120a015c7891462146c05d8507146e413c289802b09b60f3c7768f571d5d00ae3c4851b146202ec283802b09ae1324112c789223d00ae82785130f12146c51b899b146202ec283802b076a0f4c1e783c513ee1d8c32687e71d5e36447518abb055e202c11281810bd617042e2847513f502de05b84de8823198437d87a721650f2e4f383cb082227ba233ce2d0d06204a215c36f0c4d048e09187b68797279c01889f30fda2662158cf630dd220da0d3c177196e069a11ac4a10a663d8c6a3858e83c7164c5fc41078dc218042178107171e1b72083c601085e10ac3608e9480c319cc0f18313033a1a7411f8043020e018486d82b118922e8c30282350796158436e423f833a19cc1898203040e08fc06c883d030a119a3a2c74501461d7a3b8c3850f8e11ec6c3917f02ba056466c439596a60e52367c7c70d9e1a821cacc9b0f8a0e543e442439a3e090a037c06f00d616da3b4cc931af11d3e78b86890d0e1bd435c87b7169e36441ad874b88a63fb43e345cb8b96046a1b1c14306c60aaa39fc5cd18ea180a39cc7df0c351c863b4885713d11c4e3df86208dd339746f74699937a1da44d9466d94021da44fb41d180da01ac1ff801303a1194e33c878e872b0e54385837e839f01940e78fb488d70f4c215842f08d63ee470e8eee8ca32d046f7422f8e7e1db447f822f1291193e3e28e0f08da42ca324c277156a3e440284637940a1da450b462f810e396a315c19f015e1744439419f8a820c540cf453f8a7e2672313c6e30dd21f1c30d45898b123fb2117c22f116d0e568d683948c4740e43da46158152))) (q (q (ReplayFast.packedGroup 6 0x12c33581d6809f06dc115820f21fa09c408f872b002a0f2c0588c6b0dda06bc02a804f089501563cf84970ed6292a027c0b1036e09c408f8015096a09dc2068ccf009e03143e380bf02b203f464986d6809f06dc138840d023e09dc395801501621bb425a83cb0f3e013c2bb876b0f5e1f0c552846d03be324c3af817d00aa036c36f800f1f920d0202ac05506ae003c10641df836e09c420687c3154a11b408f82770e5600541e5804f03be01640f0809b0fa248bc576873283c312d46f084970aee1dac25e41df836e09c40588027041e005425a87af03be047c13b82710dda00541e5879f009e15dc3b58fc900a102c60db802704e2047c107822b002a12d43d78b530dea1f1c0af831b08e6078435e8a870d7602c43b48bab0c92077e04d81de816317742ed80b10c921aba0f0cb5308da11cc37a87c70e561a940bc8223013d06de138811f0e56083c115804f06aa310c22581e10dea15a43e3836f04da06dc653834c83c3047c138835508961cac107822b002a0f2c3cf84970ed6078463586ed035e09bc6748a05126607944da41e1841e013c1a68271023e1cac621822b0ad20d542258289009e07842e081bb0f0a06dc39e81b307fa313458841e18cd6047c1388c43094e0d54225872b045600541e58497009e15dc3b5826d03c2060461541e18ad206dc76386430366078401c8125957e241208fc117052e0b14092827b2302012c335853b04da099c138801507961e7c24b804f0aee1dac25a87571c1a0b0c46185c70302047c48a42c5841e013c1a6878504db08ac766804e824b0b140928271002a0f2c24b804f0aee1fa401a83e4824b09c413d8355041e0b143b5804f0aee00541e5835104560d4c1918835092e12d413681250f0a16ac1bc4355999e33b4445840286a715fc66f4351802a0f2c3cf85c118d61bd43b9859f23a22f82191c271002a0f2c3cf84970ed61d5a162c27b04e200541e58497009e15dc4a787e912aa20d410d894484f7013c2bc827b052f083c1b3427b809e09ec13880150796215c027830b006a11fc763427b8456009c162420f8456013c13d8297004e083a179c22b058b083c027429784e2064c8c0427b87ba38ac138827b0cbe1e3c29d819c84f70a5c027422b845609ec187804f10ea0a5e3f4803484f708ac138827b04c30b1414b82610f950b1679c888a852f1c3c38890d506fe00bc586904d17023cfc358850484c30dfc13083fb17021c64282427b845609c402784b50f5e1fb48bd86fb0cbe3a5c3c788750a8e108416e84110e620a5a115c22b06120b7413882f3096a013c3d7827b230108ae16282f3096a08ac2a387910cee4602185c7e9009d0bce115854305e63b1c02742f38456150c28382c5004e013c25a830b0fd20bcc8ba430b84e200541e58573009d0be6384899685e70c3c7138034845708ac8c040cb85de1e0c06589b485df242c46d89ac845709c40bb8b19009e12d43d78f9d176608aa16cc01b1c9908ae081822a858b09c48c082bd9b0e0ab667682bc85231fac2d6427b82ee08ae3f6829682ef1dc4029406982ee01a41154271884a013a136c961043e25aa107c7ed0dd5013e027914d13f9013e0278835096a083c00283cb004e275c027867708fe1e444878bb50612160c4a6420f896a083c68b804f22ae280c58f8e2b04da1054208872b0b1909b637d8e2b10ea232c6ca87c70bb20dbc162824b097e33340e5420f8f5e09c206cc7af0891013e3d7899b01b225348a689fd009e243c54c888305e60d4c3b58c03051e112c13381bb01cb014c1c28b010ee1013e8a689fd096a4014027820f01ca09b2107c4b501b225348a689fd200a013c4cd835313620a444fc865f10260f744a6892f12d2099c21a404f832614ec0278557055903968a689fd0f5e039444181930a4503968a689fd096a40140c98547009503664cd89b1096a1ebc13d82d901ca036432c85cd13fa24bc5ad820f121e0f5c3a642d984f612d488389fd0cd64014243872b00962d6c2a382ad8afe0b3213dc4b504f600144fc83cb1a2e26c41488497096a310c2a6429193ae009c451427b896a09ec88389fd10ea064c58f83150a8d09ee4cd87d50c3509b60138a3c84d712d42cb87f50fda0184018856f092e26e401b807d04bb3254504423d8fc2186a117c94d128a251c1be894e81ab165c117894d128a251c06a8cd5129d08be11782358b2e241c484891106a23354487422f868e0c8c76d8ec122a9089609d816a841f2eec3a34207861a12ca0a0c68d07310186441814100c20054103897517761e3c40985370a7a246c61291b4840f00541e5814100c228043c785370a86143a0c5c5c31cb505068fc8060814f1d6413a8015030a0ab40a0868123720dac7c4870b044e062c3534061940226f403089e30a2200541e5849d0be640048ae80a70e56256403089e316020dbc7ce83dd2239029e0538a01137a01844f18511002a0f2c24e85f322ba40040cec6fb15e201bc32740a7940226f403089e30a2200541e5849d0be6457432f900080c345740c9819d0e021c0c017888b0f9244641c4844b00c219e48914061889645740c98a17134e00541e58e0718961e3c3c8801d184a2744283853b1236029c49d806116ca12e2053c2dd097a029c4ac830905b225d20ced15d0326285c3e28ced0f8e1dcc445837f0482) (ReplayFast.packedGroup 6 0x9241268167067604bc16d41078fe6279a082c7c915260dfa076c38504fa1c0405f8b7502b206ba012c28320e9003632d85cd166a0f4c5bc81051dde14f40bb81e101da1afc0068025225a1c143ce86c303d9009632d85cd166a03b435f81051dde14f4896865b0b9a2cd407686b7020a3bbc29e855502ee0784546870510d2009469b81070386365a076c10501da1e74006c65b07a605dc0f38b7907da066c0f5800c820f05dc32d83d316f20fb40cd81eb0c5903b60bb83d3192e078432d85cd166a10dc0f38d5b056a041c076823683cf196c2e68b3502ee0414777853d07a61b245bc820b082a079c37d912c83cf3a6c0f38734841705dc32d83d316f2173459a8f21001a1c9c69441778cb6173408281770c521d7a0cdc10507a6196c2e68b350b7a192c234845a82ef196c2e683d316f237ec0b881078b9a1d7c082c3d3086e196c5bc85cd166a2c4c0cd86411b0604140838177092a136c56b8d5b0e0a44b20bbc1070a7a1a1a083cb1307a610dc32d8b79033619042e68b350d9237245b4912c820b2c4c1e984370cb62de40cd86411b06173459a84c5020a0f4c3668727017221ea082c4c516260f4c32d85cd166a04140bb86d3008228ba082c4c51626196c1e985cd020e01040828ea12005066e1e980e903362de20f0c5d308e106c607484d309aa0f3c059805a834725a40dd89730fe6257a0c1c63f063d05e657f84a10a6635ec26b82a509e9033e1f1871c80bf19e402f406f8cae098a00bc9a5223e1a1c344801513e2033c82980bb12ae1e644c68bd1002e1ed45e18fd51742282c7428183034605e4578815f00de0e3c0ef8f451271068e2508ced09aa13641bf853107b22f3c80b84068307414c00a89f1160205e43bb86d482f3282c4ab87ad13c22a8c24e8182802f414c3cc898d002a27c45e889ff00ee2aec1168231002e2c0480e8a15151628742e380f902f2361c3e4901b13c22a8c24e81a31ff20c844dd41a392ae1eb40c18a0a82f326944b9837120a619d45808a1512ae05e43718703034626ec1b9863114a21b544f041a3947619d44b989a5216a24e476c880882f31cbc399848d0cf61b9c49c4017957608c4113822d00ee161c829879917a2005407d86af002e1bd42c4900707622e2a07dc37f01f305e45494017943a01dc4c689a50cea1abc07c802f1d76057c57880fb0346005c19083730cde082a0d1ca150b8e28ec4ab898d04d200547aa89f081f700544f88493093a278428284ff0a6a14c4265831d06e6010c1d681d10c0e07f434240f992e60dbc4ab8703229e1cbc246867b0cc224e43738a14819f1a2400a8687223e30cc0678355146203e41b7838507120e1c01781d7034603ec82a41a3802a27c450e90f712e6273c24b801d12ae19d413381b115e211b423b81a3097210f415b81ab1195075e1c48387005e1c0435c8a9308e61a9419487b6836328544f089cf003a0f9a07cc0cf0d0e1a241aa911f0f8e1f2437a8701017e2dd40ac8ab101f209f40d7c7751f8a0b6a07cc9570f8e1bd450e801513e21ea44b982670361033e3448687223e033c0eb86af03c2083450e81af01f2171c50a420d802a1ae437a81330b3e00bc2ed8b8b0cfd03e63438689019e263407c801513e21eb44e78497003a06bc51d8756835f06bc4e741e1939e078400e801513e226343d689cf092e2cea0f0c5c103c228742e381af1429078635c86f50d9e1f120ebc98d019e03e4344801513e21eb434381b1960228544b989cf003a1f243e3877711161bd44f091591439033e34486871b0e0ab434486871b0e005488f80cf14161b245e187b7028a162c02c8bd108b209d40c881a303621c041bf802f0f92057416a82db060a07320d8c6c90f8e37e4337809e83471bec32b8df8819f1a2400a89f1139e125c619868713fe033c5788b0103be0dfc2368411043626ea067ca31054227844c686890d0e361c00a89f10f5a273c24b8c33003a447c4d289ff142a2a8c0eb88a30b8624e44dd86391e8a255c3a79055169e068c50e825f1b22012424587570e6612e414081b10e020e7c0678149005d077e57886fb16021c5c23b837e83af263451889cf13c20a843438a151546228c2e189bb0cf61a2400a89f10f5a30cc4e7801d093a1a1c88f89ff0eae12f46428269013603244ab8aeb20aa068c8cc8d9103ce1eca0d1c27520aa2d3c3db852f0d920d8c8a183050036068a07dc35b04ee14bc07d9143027205bc11441b7a0aa005414a835b04ee1edc297907b01f6450c1888826835f2c0437d813315e200547a189f113fe18fc47585b71d36282c0bf821f137505fe1f988ca82fb00c479241698e1a222a0a9c1531e0a05a402b813b027e15047f34177847602e424a411f805e16ec27f8fff15c2135426b8897151d036e0278995220a4194025c7af0096220a048c9971326267c42b899a8097013c4ca804b0a66265c4c9899f1336005442b83ca809744143b680db124a401400a804b079626743cf818d01221e4c16e804b133a267c37a87c706de047c1d486e712bd047e4cf85c3002a0f2c4cb82f9093a3b2c3ab895f04d205dc22540db8ca6441200cc3d5079a0f4c25080150ac2173c3af80190b0103162e686590a19013e027830b227502c64b089b5086626da027c04f106a009c23f82f280ab18fc0bf831a809f047c25a81b7009e)) (q (ReplayFast.packedGroup 6 0x3a402d803b0c76401c6818bdb0b1e136201dc00f00b61b64074875b0b9e203c2c7803a801f1514007403b8466136429e818e801f00440248337066a35d400780e9024e022408e8157011e45ec54386a500761114423845309b100ee54a8396801f012419b883909460cd46ba85dd001e015c23a81570022023c22a803b072e2d4c2a280ae80930dbc0088053020e012441c8219094201c40878c2d0dc6361430d8cef0f4a0cba038c049167a0d3c10c85dd002601c4029849b11063614385803b16a602be2b085a6809315140248d750666176c05786a90d4e31848bd40af809210fc04f88828143012c4a1409f87120e1c004404981d201c402982390c76012434f8341013e1514030811f195211142398722813f1514299823901d218ec024869f068201c4029811f19520e1c44580a109f901260a6854507120e1c01780fd01d218ec11c807100221dcc3e2846d00920d04108869502b202bc04c80f10a82211404f917a815f02bc266814e82b303a407180f1013202cc02d8463099e053e172917a809305342a2838901fa08e4074807100220ca4352849b009202cc07180f10131053607e80e90c7608e40088397023e237455d814d005e056c61d80b30932200c19486a4829b091c547834f0d49047e008839701d218ec2ea823900e2014c1b78061029a053c2998393023d053e30d84bf24ea1fb406d414d847203a400880af01c602642ae815b025e394a07ec0e90c761754008808f071207cc8d640e581d2037c078854113ca038a06fc5331e9901c6029810701ee01843cf836f002201c43ac80e909422cf41ac85590dc6023c1c4861b19de0dd2038c2771aea004441c8b9d194a191404c815b00e2023c06f82110652014206fcc650d4a40547c8408f850a3e0a038c69f18ca3e44229845109b1014e00a8545110500463e7801101c90096336814d0c6e1c8434c40118c420e140088bbd004a151404740118c420e14012827d01be01c400887c700a62aec2a2847b029e0d7410480088023009403880e901be18841c2827d0aba05640a2812f1dae2c140088343048a073454680fc82b30e1413e8b37165e04e400882db048a0734546821c80e3037c012827d00e20392097c14506d9037e31080df01cb1884072917a81bf0e1401287c700a608342a280df0e1e02fc5ba8b0d0ee9038e07485410bf102ae25881a6812701840188441042a281431e893080eb45b430d406ba2ae186a026c3e11a310096105804d04520134012827d00d218841c287c700a6053c05f406982ea23ea026c04d02b21f1c310404d82ea00940498069009a087c05581cd00d6056403a830f098101ae0ba806b01570e04097406b843e00940ba809300d207340ac827d00d60b6a049cc931d0101ae0ba812f043e013428b804100d20094018827d11f2059c109833d0d3640fc3af809318be0f0c02991ac80d301340808620809b01a40ba802501ee00c410f810704fa01ac54685d50cca324c02286db009a0c3c0d4838307020e14017861b0b6a1c1c05580e30a5e04fc1cd41a98db6175413e82d301ce187c071404d804a01a4035827d0db619946f085d502ea03dc10f8107009a05647b9861b01ce038c30f8f5116fd039e691852e81c740fc1a78aad0d4102ae6f085d504fa024c1d583af0156037438a90b705a21a840e486c5092102ae0648b7f009901ae07185db0bba1d640188069043e03dc0ba827d08ce1b6c37b80e723ca056419e835f0db605d42c58459043e038c3ac85dd0bb603dc034803108ce1bdc07380c9170e010401291010b821a0c318832504fa059c035869b0f1a1f1c2138c0507c200c405592110c4e1832073c6db04fa026409c849914f6162c1958331155a0b6c352812f0399038e10f8175004a09f43af8c9301c61b6c0738159870a1882073c27d05b63cf40e68499042e2182071c175004a324c0188069043e1a0c04983ab074a038c035830f0f1a41bc7da84270db601b46d340e382ea0094649809300d200c410f838308ce3ed2035c21f02ea09f40b38075042e0732034c1750485009601282050445009607180690452038c29b806901ee00c410f8175004a056452388390bb606e407384ad07de06a40358383024233620d4c009193616ea0acc03103622e0410c810f1d220294097820d0e350096363834f035208ac3ac8b810956086401284131d222cdc16883ef0a06056401d422b869e126413e8a471072083e2ed8695023a0d02071c223041e038a111c2230453023c31040e381ee038c523821f0aae05d413e8a8d1072176c07387b715b20d7c55680c701320cac19882db10c61a92107c0f701c6291c018817504fa083c02481230a5e1a54773420f841e088e60f8620843f082c00f8207041f1884106c6db011d082e03081ed809e142a034c66500d21382047c031011d07ae4fb89f9097e18cc46c874283cf112c4c641e18c3628aa0edc27505ae076c6a241518d6e173c35190ed0d423d64871410f8bba206a083c3cb13e2041c4cc40e182a20dfc07085b1021d06f613b8307070a06f4597801105a901be2e68af100de2c020ebc5d10f29070e37a81d70f8d06c65c08219185906be0108d810c6a0b745ac8aee80e3161c038415988f646b42dd414f82b2053a0cdc0e90e4a06c20bbc0e90e4a14920b3c33b06860d7c008412f84fa) (ReplayFast.packedGroup 6 0x8e48c68e06801b14cc250800b157a140423b8ad707fd002e024805b00161aac04785cd00461964008800d08860f3404e8239080d02762e6873f14ce13bc0e5408f811e002c35580090dda1edc030408f8012002c04786ed00c21aac3118022811f002c355805b0092008c2e6800d0cb2110c30183d5079a12a411881a1207e1cfc09788368017002c32c8023001a173402d8049013a128414585ef0775002e047800b0c41027e0688c8e81331bfc39b408f8092008c6e48b770012016c5d2808f01121d0a047ca1b14120d8449b40898fea2fea02dc0f7110603dc02d407191fa358449540498cce2fb402440698a66128406f84d707b20e84307405b801645ea024c04900b6002c441405ba2f601262118031004638dc25886670f1e141c0248d15004612c400881bb0846041c0188d6109f1012608380110376275c487878701a212fc647836f0b261f246d84023802206ec024804f00c2016c60f827f037e164c011801f021212cc1ee87b90f6a0b741a286ab00d236744eb4069809e018407b8175003a002400881bb020e15bc24b8bcd116e01a447f891104ce12e42f1828c80d3041c2b78497116e131c47f89110b8a3e1c25c81890bcd008e02d8049009e01840df8593183e09fc03483a7001200c407b8175020e125c00e80110376072c029812306be3c1403880351c562ddc02281290e8615bc5f4809b011e0434085878d01121e1c6f183e1004618b408c80be811f15bc2c984970192321c044c21b13b101c678283191b1a031c3c887930cca0a1a02dc049009e10c40304049932a271411e80090a16018401880f70022307c02485a500a7148c18c8fc6809300440dd8c1f13821e1c13f81751b6e041c1ee88c9191d002e32f86fb15e2333c5528731216621d439a847703de18b2004c00b00c2013c004850a8017002c3108773011205a43e4403b932a15bc4cd400b801205d401d80f7006200440dd8e9f174a090c36d87b7003e0d140ec90fd0b96002c09880488017002c6b44049806a0da2005c049124a06cc170818d001501263fa81d5125d00ee01d80f7006200240ba801103761aac1a784990d7e014c36d801f027201243af80e70682124c5c0836f0d220ae431087c5013e07642c9846524ae4a046b483c11086099c1e0892f078224a449589250a120b7c0cb404989321b6c09c86bf069e00c4008875d00e21a4419f824f0112023c02d806d08f611e4024405b8d221a3c11c800902ea1c6c309805a811f00240ba810700e2126436d8139069e1a4419f80890c361e941b786e300220f1a044c70b013d01c624c803b069e014c31087c70f8a0ccc3d1809e80b71d741fc8a5507be0eca029c75b041d012627e85050a762e4a01dc03b069e126459e81390db500ee0048175043202943da400f80c203642c740098012151403a86f522f5002600786d901d200ec108821700a61d6c11c80090a660124035805b1a8e0e84154862080d7118422f40498d42292421c8d4700b5002601d8053067208e43ad800f0db209cc10b821101d2004402486a1149210e421f805b0012351c2a080ef0f8e16d40b0813f02761362024c54500a608e404483a10076085c035800906721d6c00786d904e603a4008807109b2134c2a080ef044a0122038c053047202241d0803b042e01ac00483390eb6003c36c8273042203a4008846100e2016c2a0813f01de01260248160811300ec10b806b00121a5c0298339065a08e413b875b001e08440088b2107660f141e4805b0a8a01841298089099604fc172805f008a15ac0ae87cd20090226044816505fd022617284cf028e054c057406b8112014c11c82770076084400786d901d201ac1f483a108ee0fdc26c87cd1576186c03087d5014101ae01d869700a608e4007827307660f141e4808f0f8e01aa047c06100621f1c2da84908113003c047803b0d2e014c11c8277001e1b6413980e9002245ec04d875b020e06ec60681430172026404481f7132d02661d984cf05c902261f083a108ee134c3e685070e52186a038c4d31aca118422986a080a7003c36c85f50baa00440388d7501c600ec108808903360ac420080e909aa470c0598b4909a62f3c22b80530d3e09cc10b87c70b6a05ac23e8161001102260078089011f00c43e38e9e8113003c36c8d7500a603a404780890131023e299800f0db200446ba807101c603c40ae80ae80e3003c029833d0db203a46ba803b0422051402d8071011e026406f8b75015f1f34310408f8076003c36c82111576014c0748d75011101c600786d90076084455d8053067a051402d80e91aea0044036807101131914672407181d2039404c40538076003c36c85f50baa1a7c0748d7504e6085c108811d0112048402d802f01be01c422e845909ae14f40294071801e1b642fa85d501d235d4044803b0422047402d80df042e0484017869f04e608cc26c853d08ae014e200847d00931f1c2da403b801e1b6401d80490eb6423411c40499aea049c1a1403b801e1b6401d80491aea02241a14049809200ec00786d901d21d6c13b82390d520e8c26985411fca39d43b240498076003c4308053009212642c740498db22d143518f91207e1d6c2ed808919c900ee024803b00a7118422986a48077003c02488610075012600786d901d2135426c853d0b46063a01dc00f0db2)))) (q (q (ReplayFast.packedGroup 6 0x1504059c92f01662b6c4fb40b393362534004875080bf243c4cd806100be02cc4fc804f138a15040fc405f921e018402789c51336017c14840b3921e0184305804f138a00246e682cc8057243c3058009006216b401580b3059900ae46c8ad5171a28f40f1802a816724bc31e803113ae1e0c3058e2d1b9a119c09e808723d902be00480a513ae27e449789b1121e1e0c1dc80af0b260e545fc91ec815f14641f18783002a346408340a5814a1fd40be8a12814b029405086b4814b005408385950f061fd406789b9014300c404fc7ed00c1024600a8091020d022e26e8063001606ec011808a812f002420b408f802a041c0118ba51c7e13e40458e0d22a9022e57e8e070b721a0a03fc30915fa1e4c5dd80c303b613c429040639f36008e011866b0062018470381ec804700c4030804f0046142a025cf4513ed008e018806109ba0024310836715fa002c0dd8309022e3c0c02540198012112c0dd826f14ee34b471091ce8023005400484a10a6600340088e3700460ac42ae801900d2492c0a184d10b1e35ec2298d790c8a176c7f940198a6619cc00c8178804738dc031807e8017002c011805880bb38dc01c40238f0a01742998009089609bc159808b1c6e1e3c57e89250d060b741b8808f0b0e2aec11d87b70462075c7418022811f14cc25084d51ec603fc158408ba2f6017629980310f1e018433c89250fda24ba02cc9d71ac600c42bc806080ab00240c140398fd20182005c1d305660024225800b0aca004600484a10a6600442e785610032101c6a384d70c0e05c42d4848501150046299886f001b00245a986f500aa32ac0a887c7094214cc44582470482063c2278d47150d002e00580610062074c04387850012112c1598f1b0062074c37c80108017074c1598009059a00343f6800b0c86264a006c1d30566003406d890501e6250a006c0090ea9002e0d987850012112c17687ed0016264c01c89a1001a06cc00886e50dde017440e8220802306cc3c28aee801b0024225826f06f62f2a005c26f019a0aea004c00d0022025c02c800b001226844cf80db00c200c40fa89a2801b004404b805900160034004808f02c6036c4cd899500c21bac0188b8d17c9023e04b80590016023c06d8060811f023c29e854100b200340058423020e02764cb8163133e24147988992811f00440dd80590016003487e809d00c2108c083899702c6266c3c98317011e241204ec09700b2002c06d409780b2002c008800d0376025c0188061009e265c4cf89430c422654395801520ca03cc10089931df22412049c16f1dc1016602c8093012f45ec07b8ba4812701643108015020e002c008800d037600c4030804f0fda142c1b389d7129a419424e872b01e626c477c890e80b3188400a810700160044006800903760164018817d00c2013c3f6850b13ae27ec832849d13620f8c24f892f187a236456040598512188400a800d00160024008917b059e0dbc15c87f500b245541de81ea80b3188400a800d0022002c00482cf06de0ae43fa885d13ae45ec2e5831f08ca021c0dd82df04ce12d402c89f70c66025a047c515013d020e29e867108d50166027806101ee004400680150012002c2a9836f05720c7c2328087064a007408382c9037604242c882c1011e013c03080f7002200340dd80831256247c421850904ce065a007c40f13b5003602c803100c2013c007800d001602744e48929138e18e4049409d9c0e18c4049c059006201841aa861b0faa0024007800b002215d40dd4059801e00340058009002206ec043805922f6460457e80f70b96024c18c80351ad2062c2b34059801e0034005801100b24554027806101ee0c640614059a2f600d4004800f001a03dc61180f7006a05d4083801d0016002416480110376125c16085cb00931fd412a400f801e38dc030804906aa4012024c00f003f38dc8c08060801f003c4ca89c522aa0d5411e400f809e018400f80f702ea041c0068011037614a445587b9068a08bc08380d7046900360248af7001e0034005800900220164018835500c2186c13888d280b305d4083800b00120b2400881bb010e015c07b84b704ce1be400e805b092e0b0462783b680af0184027915480930034009c07d0415003e6ee800f0092018402c86d31b75003e006800b00121e24007805703ba0164030804f0092251c00980db0faa0ddc2bf81e080b3077429d85fb001a05d400e800b00120b2400881bb00b215440058031006a00240438175020e0b2400881bb0b96023e31e808f092e016a047c01d0fea0b0202cc031006a17ec2b3400f801a00742f0800b00120b240088059006203dc11d800f0eb2124c30082c100d60024164801103760954705406b8fea00d202dc9c92266291202cc00d00c2013c0248013132a1b343f58034809314ec2fd804f0022003400589c90bfe24a44d5800b009e272432180092266272c00881bb0c5e15fc5eb861a8027013c00881bb0ce2231c7508609128e0b742b18994801f14ec2fd800d0b7e003c2e88fef1bba1bc2007c23b01ee05d4439877f06ba162c3dd400d894214cc00680130ba20f340958d470092067c0318dfb0cd601641de800e80b3135c02c806b0c550126299800d09420f3426b8d470ba22e747f2400d894216fc00640238a6612846b9400d894200348e1853309ae) (q (ReplayFast.packedGroup 6 0x1eb400e8007199a172c04680758f0a00c4004844b0fea01d2046c785182e2672038c069006e0044666856880d301a401b8043001a009c008820b100a04f2034c027001a00140838069092e001c2b78037105e004410581bb003a1e2403c807109d101e64c98c95133901c60dd80090896125c003826f0f5a09ac031878500e101d639e893680e31e6c3ab4069801a0196003820b00622d0c4ca40518062082a008c0110612003401b86210f260ea42a34011804e003400280370416004400c8421000a1da40468ae6803300243388186802300dc00680270612082c0188cf500fd0036006853d1632009c0068037015200440048019002a041c132801b8376001c004844b105201c46b0812480230034250801b002248f4006401b8a7a19c43fb4011806e003429e8011189233fc1f582f715a10046006853d094235e40bb8d750c8a139c008855d002a01d2008c009201a0142006c4e7006e009c00480110c4245ec395800d0612121c573805f0036029a008c0270a662c6400886208033186c0048c9d0ad2006201bc31519c20c540138037186a3a845c69072806f188400a8027000e082c01880351886090c6f0914700571fd45df9280804f009c01b8031005601f432c85cd104a028c14e8611053e31b2015c027006e00c4015803500f212842998e3700620a746fe868b00d203ac1fc806480f300ac01b8031004e00d414e89cd003a001c2118251020d00ae0138c430056009c01b8031000e0a7403c80a1825a1fd416540799d6a00ac013841d020e001c7de85990d2500ae0138037006200ac14e84a10a662bf458c80b480971fd40034027804e265c003803700621ad201bc027000e01842bc917b03261882013c007004e00dc030804f1de900de26e80270f9e0c940838007001200c402591010c4201cc03c8547025a2b6c58c82cb03761fd401b407980621f3c01384dd000e012c27c9101064a00b43328bbb152e06ea025c031006a38cc3e78107004e13740038523025a45541be8d68804f1f3c01580270f0e06ec1848fc70056137432e80e9040e1a2a015cdcd0d65009e00380270a2a00aa013c4dd004e0324025865d164603a465f84fa8097009c00381bb01a200ae48280a109f1009e0838c85000f002401580f5004e02cc4eb800706120652003c6211336009c003802b01ea0c6405989d700f227f449780410096031c32c80c5091e26c428c840a818b196400a89c51a760ed406240c79336001c497802b00f202cc0258009004e03d418c8041015e123c1fa404b8012112c025894c818b17346fd8c93196d02ce013802b1336001c49780f50012112c059894d063203147a289f715ee16e41fa40c5933601e44fe8739004e001c01580f50166098418c40b380f2009c01580f5000e01040048621018e38d403980b3018a1ff2063c0090896009c18481bb1d1e00ac4cd8007125e0bf44fc90111e8d03162508309016b01a414d82570ebd02ce32c85cd0e8901e6003803100c2013c4e280790c4241940c980228137197c0ce407993ae00c4030804f138a0024225899b0692009c0158007125e0bf407a8195061201e44a684f71e8a0a3c56389f7013606043358b6b016617345bc81c7079a02d2059c061009e2714015899b000e24bc17e80090896009c07a89d7032a0c244a68ac703023d144fb8079069213dc147809b16d602bc4414027804e188202fc2751a26073c6a24027804e017c4e2804f00c200c43c88793016614dc0628fc71f7a1ff2062c9c5009e0184018801d0012112c00a81070f5a00ac00380f513f21a0c10289fb086606ec03f83f48167017c3c987910012112c003892f005603d44cd85470ce219944fb80b31e8a253403d827501730b640ed403d959a00f40a0405f8f2614f457e89d70012112c015899b000e24bc07a805f1f8e27dc7a2894d09f6065202fc007005603d44cd80af0165009e3108793002a041c24e849713ae14cc4e240078c420054083805f004e001c01580c51c6e02e424b89c4818b017c0038061009e2bf44e240b993ee03d471b8529138a12cc3c889b10b2e27e431885c314d614a44d88e37138a1aac3da856d1929017e003802b01ea0024189805f00c238dc1fa405f800e013c4e285330ca64602013c00700fa19cc030804f1c0e2712003c00700be275c004830d0229001e67c89d700be27e43c1802b01ea002422580b3061a188400a81070f5a127401380610caa10843c8879313ee151c2e1800700f213ac3ab400793ae27e431887bf0f06139c00391ec804f275c0278027138a41ac7bb89b081670024225899b005606ec174826f1d1e1eaa02fc9d7005603d40048207032900ae48780b307ba02e402f89f90056188205cc0b31156243a059c05f121e0024225892f017200744e280cd129a031c00a8107012e1eb424b86ab019e031429d80b313f20b041e0824313ed03160678009018e017c06680b9006216b4487802b13f201cc71580c507a21d0a067c05f018e24bc4cd80cd129a0bc4004844b068e01e405c89c5121e0c3c71f802b13f230bc7e389f6819b188402f8031121e03347198315017200240398fc70ff9033602f890f13f2031c621802a818f017c01885ad0e72266a05cc05f121e02e439d819f1c66185205cc90f125e266c004894d05e202e44fc8dcd03763a3c37340b9921e) (ReplayFast.packedGroup 6 0x9c0058012800b009c005801f0c1600140838025001a002401181bb001e001c22586f903da01841218087005607ec4e6402b8f5a182c00e805b092e0122013c01f0c160094011800f001a009c0618683085a0c62013c8ab0016007c3058005020e0094003882f004e26542d0803b00f1009e00680090046112c005801f0c1600140838025001e035200fc00f1f36007c29d800b001e0034004862122f63ef456d801504b1007e00f800b004a003400480231db6003c00383190c4245547de8fc701420c9a00fc62100161d2410580150016003c006800900fa0962005c00f003e188400680271286002c4cf800f134614cc56d8fbd17f5002e01284dd004606ec305800b0c41009e00380270fea003c00f8936804f008c007800d03a6012c01a831915f900960068023001e001c29480271b9200ac0128afc805b1e145e9402b804606ec2948925001a250c170800f1346009c4cf91050c7a0184223899d0dce10ac0c540278a52188400a8537001a009c4a18995124a013c030878f1c6a2bdc04b8631133e31544ce40278a5214dc011800f001a001c3c9802580d60c62011c025001e00345d284b5004e00140838007004638fc70684f8804b008c310826100560094940402b804a003c50980278c42098401140258046003c0128027003e2732013c025004e012c4ca40278046017400340258c420094202860b004600340478006804b0194008860b0046003c0068e37004a111c04589930e7226e2012c621004638dc007800d000e0ea4012808917490096007800d001248242254023801e009401a830f0046009c002800722f6455494087f5132e0be43c88e2d0a1218c44c9802b07c6090c62d8d08804b008c0138005020e0c94012800f000e455462784f8804f008c0328023004e00b4187800f006a378430580070c4204b458a87f50f2200540838cf300763254705402d804e008c007800d000e00242a3843b0c422b6c03980a11a79009e01387cf020d009e011800f000e017c011800f22aa1b440118665004a1084880854f064a0b0c004844b001a040c1a38269003a12e42048deb05190096007800d1749008e007800d000e008c8358025004e00b44a489550ede251401b861b1c9e177a01bc007001a25243b7801505263fe2016c02700460094007800d000e0024225826922f6460420c8655020e1eb401687f51ad2265c17c80318a7e32c2016c00908961eb4007800d13be09e427687831941009e0118025001e3e6a012d06b0962010c186800f001a199c27180aa80473734011800f001a00242258041020600944a18925134609a406d80610c420244041853f133a3d6c0c68c071c110096007800d174a016402080230012112c3108015020e02bc01287ad093a020c49989310f0602b2012c0410046003c004844b015e020c0258024804718846e480230cb2006e0048073001e003400d4023801a071c00781010f1e32dc011801b838a003c006800700360024225800f000e1fd449b80259e8a2822011c5cd098637ea00dc53912a900468bd800f80a2003c310865f20ca381c0088f9d013500460188061001e197c3108e070dfe41940808007002a041c2b8800d0012474422587a10376026405b81e90021003e310805120ca006c299800e80370144832878f0cf2008c00740118dda1ec2007c007014a0242006c00f062a00340188c3500c200440f6400d801e009c0068b8d062a3a84839400d801e2d6c0088057004e006c3418011000a0074006800f062a03d416480070012112c01289ab072202c413a855701960bbc6f0802d03223b146a240258022003c01a8027000e45543fa85cb1886265c0b188a28037009c008800f006a001c3398039025a45543fa85cb188614745df4011801e02f446c8044801f003c00d8037003e003401b8025004e004401e899f132626544d0899d13461ab4457403d806e12040038107007a017e2b79154807b004401b80250902001c417810722aa125c09687f504b900de395800e804b003c1898011008619cc2e4823e8037003c0088027000e18843958015020e45ec09684f9013a172c3fa89df02623cc200cc015020d003e0088027000e00dc0118621002a00940078027002200640308037004600940dd8621002a041c0f6801b00150096006801900c200dc31084870dda009c0088007002a041c2b882c9004600940f6830900be00f40b68fc9030900de8bd8019802200341648027000e00242258423003206ec2b4826f0c42015426e80630016007403a85a1058d006600c827506120044013803117761a0c2f886250ebd00660188011004e2c6403f8546802300443388bbb003200c4832820a80330044006802722f6188457b805480230044013899f000e027c01385ca8023009c3e78107002212d400c830904ea108405c807a803300343e78107002212d400e8497004e31ac1648009089606ec1378ce88023004491e80648023153c008831301522c3c67a89090a0e0c946db86168023001c0088925125241943fa8936802306ec0d987850012112c0068027002206948df90650882021c7f040118ad200242258ca7037500360138009089600dc0068011037609bc03480710032272448491bf0f0a3c244e08537161e2e5a00cc027001a0014083849700e201a4008820b0032002422581bb04de))) (q (q (ReplayFast.packedGroup 6 0x106c02780290072147c4fb892f14d207541aa834700a9000601d800100060024006801d00822c0437d835500fa33b409988eb02fe0052000c03b000201ec02040018076000c00480210026010458086fb15e20dbc5fe8477002e099c000863118ed005e3bc895e802b02543c54003800a00ec0068003002e005402280e10835005e00a80030a0e008400680450836227c02782eb0056005c02a80390a3e0a8c55480c903564044534867b062200fc101811102260a9c58b402b801a000c44f82eb0076106c010801700aa2c1c28f8a69155206ac0bf4017801a000c02280390a3e016c01d800d036d0056001800d003d000e015803b00060af40204003802a00ac00b8275007601045a781051b0e1b2400180710ec2097c0e680f901f605ea00bc02b002a0104364801680570054006801d008241545a78b330d923644001845900e2239401b80c0802b00ec00a80238016010200ac0150055005e01d8d871602018c1bf40158076010c00a8041057a00bc01c801700462682017c28900c200c2011c00d0076006415e90550046266c2e28b4f1b0e09d402f80c9008e01244578d81035e264c16e86e306c60b5453c805d01f61164017825e808f00ec15e81df001e24940f28992802f00ec021800d00820af40119055007204142c98275004200643f98047125e005c182804906c6360453c805d0602000c22c8031115e243c4d8803f0cf601342144039801a2c1a00ac275007600341ad8385002a00e2021c2e30082010c034803b00420064006801d0b8a1ea40298b07092e0144525895e80a300ec3f9896905d60554497807d1b020122021d05506b609dc0218a79228604e4032404f92c6147c4b4404b9396147c4fd404386b61eda017c67b0e59003603a800d0076004c00280410012014481d8083005600bc26e84a10a620af403c81a311161ddc125824106de05fc02486e7008601cc33d829880871ed45d08f3a805f0014020800f009e0002015c2e30009003e580807b00ae0dfc2448410801b01d401d8013001a0014020800900a22f0c03f80810d9216bc3188000801b001403a803b002600240208059009206b400082bd00ea0104028903b17a233b424684a1001a1ed455d85af046208b400787330e06222c01787c900f2019c29a81d10056010a006c077174200342af806d0095000601080011591016603a803b002601040048059057a077c00080951a1901660208b0115e2057c37d807500a240ec5e8807b0c7e0e3c24688eb229e016403b8ba100190206364808080ff1734364807e81072f0c59986c9157608c4190408189422f0c5998ced15761614118822d091a075c39983ff0e06222c660802e80ff2f1c32b8b5c80db2f3c036407d95e21bec03d86631652222c478825b0bd901ee5808af10c7e0662006c4a1001901e691a84fe80eb414c0204037806e0f6c01940738e0601dc39740718cde3bca021c1fd03fe19ec021403d828a195c66181371c75006e00d801d007901b61d28a9080d704140768f0680cb3194547809280730d6c7cc8ab1026a0aac1578305104d00c601182e3000200e40188049000e1aac3da87b71b2211645a6830704ea0194034c9a10fe627ea032c1050b26361c00c849d0d56139406482d705aa06bc07d86e304be07c4396404f8c6a0122018c019093a000435580070092414c08287b50f6e000c01885931b22116403287f3120a265445189931b020c0c0278f1d01010196487899b06023602030c6ab0026001c030837f07160104031c1df01f22d3412f40619602010202fc02111e9004e4a185f7002500de51c802705ce00da02ec54f0b15016e5348034802b00540de40598bae432a02bc66907e1015675c81e680a7422c0f34023a09e008a027c299006d00266da804f0bfa0bd4004899f002f00ec0ef8040801317f417a87670042013c003803b0082361c00a81070016041444589a1132e1ea42e3849d00121d5c05f82691e0e25e2004cdb5009e0b7417a82fb120a00244cf81c121b200ea004c04f05ea0bec48280dd0ece01b401082dd00760054083800906fe12744d082d50f52171c4324005800a005a028c0050175013e0028674809700142a54049800a046a022c0050a4d01060028686807b0014911403b800a1a2201cc005154500de0028938806b00144ff4033800a2692018c0050a9100b60028a1c8057001418e4027800a25ca012c0051445008e00289e0803f0014518401b800a273a009c00512ad00460028a14801f0014342400d89aa1364298885e8017001c004c6b90f6e3f5400486b903861bd400a814506ca08b411380f9200e176c5c5902e80131ae40e186f5169e1edc78b874b1b21001e88f800580160024011800502c62abc002800b132e001c00489050a2a008c0dd80d10f0e003c8bd8419190a041a004c6210012002c0068b8d1325003600a800b0012003400883dd11b22b5404b899f132a3ec44ce400b8f121c4c00581e0801318840028023001a0024029801b0011002e00780050046005402582b88013002400780050046005494082b88013003c8bd802303761e1430580090896005408387ad001e00340028edb001618fc25781490266212c37180130b222afc4958931108600b455480d3036a00cc0b9808480271e144cb80311339002e00a80050046090c02a4005800a) (ReplayFast.packedGroup 3 0x26544cf8267092e052c25c8925076a19bc680400f808200543f9800e802b000401d8b331786051400580030032003415e805d00d62f42007c9690082003c000803b178615b459983450d92000c00980090032003400e8d0d0c62125c25c83b506961822007c00d1389001600085cd00822ccc5e186c900790006002803b001a0004007801f057a12ea007c00300120afc006803b0002000c004801d00820af437d81df1e0e003c00a40018076008c01d8019001a000424b8b06800300ec0018013001a005c02782670032012c3d4800118d6008429640178002000c00482be8003000c01d8013001a0004022801f113e)) (q (ReplayFast.packedGroup 2 0x401d804116662f0c0a2800500060064006801f00ba0d545e84005800200ec001801300320034002800900162ccc5e18015005a051401387a904ce01745e8806f06aa00442e3801a8013001401280330fea00d4002c0010076000c0098019001a0074004800500822ccc5e186c9068a15b400a800f12be) (ReplayFast.packedGroup 0 0xe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2189536 : (runProg 6 (evenMask 217) (s2189536,get4 s2189536 0) p2189536).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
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
  intro h64 h96 h112 h122 h123 h125 h173
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u210 := (R u173 Z3737 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u137 := (R Z3405 u209 209)
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u176 := (R Z3758 u206 206)
  have good : Claims4 f s2189536 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3328,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1000,(R Z4145 u112 112),Z1000,Z1000⟩,Z1796,(R Z2588 u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3947,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u121 Z1258 121),Z2022,Z2695⟩,⟨⟨Z561,Z4017,Z561,Z561⟩,Z1394,(R Z2220 u123 123),Z2840⟩,⟨⟨Z845,Z4081,Z845,Z845⟩,Z1571,Z2363,(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3613,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u6 Z1069 6),Z4161,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1841,Z2630⟩,⟨⟨Z428,(R Z3963 u112 112),Z428,Z428⟩,Z1306,(R u121 Z2093 121),(R Z2747 u125 125)⟩,⟨⟨Z618,Z4033,Z618,Z618⟩,(R Z1427 u96 96),Z2236,(R u64 Z2861 64)⟩,⟨⟨Z892,(R Z4097 u96 96),Z892,Z892⟩,(R u65 Z1670 65),Z2394,(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z188,Z3904,Z188,Z188⟩,(R u71 Z1144 71),Z1892,Z2656⟩,⟨⟨Z469,Z3979,Z469,Z469⟩,Z1350,(R Z2143 u170 170),Z2785⟩,⟨⟨(R u70 Z676 70),Z4049,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1479 u125 125),Z2265,(R u57 Z2918 57)⟩,⟨⟨Z933,Z4113,Z933,Z933⟩,Z1716,Z2488,(R Z3237 u191 191)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3926,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1213 u96 96),(R u70 Z1951 70),Z2679⟩,⟨⟨Z510,Z3998,Z510,Z510⟩,Z1377,(R Z2191 u171 171),Z2805⟩,⟨⟨Z735,Z4065,Z735,Z735⟩,Z1525,Z2317,(R u57 Z2947 57)⟩,⟨⟨(R Z975 u148 148),Z4129,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1746,Z2541,(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3372,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,Z4149,Z1032,Z1032⟩,(R Z1820 u164 164),(R Z2593 u122 122)⟩,⟨⟨(R u65 Z399 65),Z3951,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1269,Z2043,Z2700⟩,⟨⟨Z569,Z4021,Z569,Z569⟩,Z1405,Z2224,Z2845⟩,⟨⟨Z856,Z4085,Z856,Z856⟩,Z1576,(R Z2376 u112 112),Z3052⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3696,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u70 Z1093 70),Z4165,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1848,(R Z2642 u123 123)⟩,⟨⟨Z440,Z3967,Z440,Z440⟩,(R Z1317 u122 122),(R u121 Z2102 121),(R Z2752 u125 125)⟩,⟨⟨(R Z627 u69 69),Z4037,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1456,Z2240,Z2889⟩,⟨⟨Z897,(R Z4101 u96 96),Z897,Z897⟩,(R u65 Z1679 65),Z2420,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3910,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1152 71),(R Z1902 u69 69),Z2660⟩,⟨⟨Z474,Z3984,Z474,Z474⟩,Z1356,Z2150,Z2790⟩,⟨⟨Z686,Z4053,Z686,Z686⟩,Z1485,(R Z2272 u112 112),(R u57 Z2922 57)⟩,⟨⟨Z942,Z4117,Z942,Z942⟩,Z1724,(R u57 Z2502 57),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3932,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u57 Z1223 57),(R u71 Z1988 71),Z2683⟩,⟨⟨Z519,Z4003,Z519,Z519⟩,Z1381,(R Z2195 u171 171),Z2811⟩,⟨⟨(R (R Z790 u96 96) u112 112),(R Z4069 u112 112),(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R Z1530 u96 96),(R Z2327 u125 125),(R u57 Z2951 57)⟩,⟨⟨Z979,Z4133,Z979,Z979⟩,Z1773,(R Z2564 u178 178),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3384,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1039,Z4153,Z1039,Z1039⟩,Z1827,(R Z2617 u179 179)⟩,⟨⟨(R u65 Z408 65),Z3955,(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1293 u154 154),(R Z2063 u112 112),Z2730⟩,⟨⟨Z577,Z4025,Z577,Z577⟩,Z1415,Z2228,Z2850⟩,⟨⟨Z872,Z4089,Z872,Z872⟩,(R Z1582 u96 96),(R Z2381 u112 112),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3823,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1100 70),Z1852,Z2647⟩,⟨⟨Z453,Z3971,Z453,Z453⟩,(R Z1321 u122 122),(R u121 Z2109 121),Z2758⟩,⟨⟨(R u6 Z650 6),Z4041,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1462,Z2251,Z2908⟩,⟨⟨Z905,(R Z4105 u112 112),Z905,Z905⟩,(R u65 Z1685 65),Z2425,(R Z3183 u190 190)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3915,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1158,(R u70 Z1938 70),Z2666⟩,⟨⟨Z484,(R Z3989 u96 96),Z484,Z484⟩,Z1365,Z2161,Z2794⟩,⟨⟨(R u71 Z720 71),Z4057,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1493,Z2277,(R u57 Z2926 57)⟩,⟨⟨Z950,Z4121,Z950,Z950⟩,Z1731,(R u121 Z2522 121),(R u64 Z3266 64)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3936,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 Z1234 57),(R u71 Z1997 71),Z2687⟩,⟨⟨Z525,Z4008,Z525,Z525⟩,Z1386,Z2200,Z2819⟩,⟨⟨(R u65 Z826 65),Z4073,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1535,Z2332,(R u57 Z2955 57)⟩,⟨⟨Z984,Z4137,Z984,Z984⟩,Z1778,Z2568,(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3424,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1048,Z4157,Z1048,Z1048⟩,Z1836,Z2621⟩,⟨⟨Z417,Z3959,Z417,Z417⟩,Z1297,(R u57 Z2072 57),Z2738⟩,⟨⟨Z586,Z4029,Z586,Z586⟩,(R Z1422 u96 96),Z2232,Z2856⟩,⟨⟨Z878,(R Z4093 u96 96),Z878,Z878⟩,Z1586,Z2387,(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨⟨Z161,Z3898,Z161,Z161⟩,Z1110,Z1884,Z2651⟩,⟨⟨Z460,Z3975,Z460,Z460⟩,(R Z1345 u155 155),(R Z2138 u170 170),Z2781⟩,⟨⟨(R u70 Z668 70),Z4045,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1471,Z2258,(R u57 Z2914 57)⟩,⟨⟨Z926,Z4109,Z926,Z926⟩,Z1701,(R Z2431 u112 112),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3920,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1193,(R u70 Z1946 70),Z2675⟩,⟨⟨Z503,Z3993,Z503,Z503⟩,(R Z1373 u123 123),(R Z2168 u122 122),Z2801⟩,⟨⟨(R u71 Z727 71),Z4061,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1513,Z2307,(R u121 Z2942 121)⟩,⟨⟨Z955,Z4125,Z955,Z955⟩,Z1742,(R u121 Z2529 121),(R u64 Z3270 64)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3943,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u121 Z1251 121),(R u71 Z2003 71),Z2691⟩,⟨⟨(R Z551 u140 140),Z4012,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1390,Z2209,Z2836⟩,⟨⟨(R u65 Z834 65),(R Z4077 u96 96),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1541,Z2342,(R u57 Z3002 57)⟩,⟨⟨Z992,(R Z4141 u112 112),Z992,Z992⟩,Z1786,Z2574,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3352,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1001,(R Z4146 u112 112),Z1001,Z1001⟩,Z1798,(R Z2589 u122 122)⟩,⟨⟨Z368,Z3948,Z368,Z368⟩,(R u121 Z1260 121),Z2028,Z2696⟩,⟨⟨Z563,Z4018,Z563,Z563⟩,Z1395,(R Z2221 u123 123),Z2841⟩,⟨⟨Z847,(R Z4082 u112 112),Z847,Z847⟩,Z1572,Z2365,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3632,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1086 70),Z4162,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1843,Z2632⟩,⟨⟨Z431,(R Z3964 u112 112),Z431,Z431⟩,Z1307,(R u121 Z2096 121),(R Z2748 u125 125)⟩,⟨⟨Z619,Z4034,Z619,Z619⟩,Z1428,Z2237,(R u64 Z2868 64)⟩,⟨⟨Z894,(R Z4098 u96 96),Z894,Z894⟩,(R u65 Z1673 65),Z2401,(R u57 Z3116 57)⟩⟩,⟨⟨⟨Z189,Z3905,Z189,Z189⟩,(R u71 Z1146 71),Z1895,Z2657⟩,⟨⟨Z471,Z3980,Z471,Z471⟩,Z1351,Z2145,Z2786⟩,⟨⟨(R u70 Z677 70),(R Z4050 u96 96),(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1480 u125 125),Z2269,(R u57 Z2919 57)⟩,⟨⟨Z935,Z4114,Z935,Z935⟩,Z1720,(R u57 Z2490 57),Z3257⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3928,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1214 u96 96),Z1952,Z2680⟩,⟨⟨Z512,(R Z3999 u112 112),Z512,Z512⟩,Z1378,(R Z2192 u171 171),Z2806⟩,⟨⟨Z758,Z4066,Z758,Z758⟩,Z1526,(R Z2323 u125 125),(R u57 Z2948 57)⟩,⟨⟨(R Z976 u148 148),Z4130,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1754,Z2557,(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3373,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1034,Z4150,Z1034,Z1034⟩,(R Z1823 u164 164),Z2594⟩,⟨⟨(R u65 Z402 65),Z3952,(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1290 u154 154),Z2049,(R Z2721 u181 181)⟩,⟨⟨Z574,Z4022,Z574,Z574⟩,Z1409,Z2225,Z2846⟩,⟨⟨Z858,Z4086,Z858,Z858⟩,Z1578,(R Z2377 u112 112),(R Z3076 u188 188)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3750,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z1095 70),Z4166,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1849,(R Z2644 u123 123)⟩,⟨⟨Z443,Z3968,Z443,Z443⟩,(R Z1318 u122 122),(R u121 Z2104 121),Z2753⟩,⟨⟨(R Z628 u69 69),Z4038,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1457,Z2241,Z2897⟩,⟨⟨Z898,Z4102,Z898,Z898⟩,(R u65 Z1681 65),Z2421,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3912,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1153 71),(R u6 Z1918 6),Z2661⟩,⟨⟨Z478,Z3985,Z478,Z478⟩,Z1359,Z2154,Z2791⟩,⟨⟨(R u7 Z695 7),Z4054,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1488,(R Z2274 u112 112),(R u57 Z2923 57)⟩,⟨⟨Z945,Z4118,Z945,Z945⟩,Z1725,(R u57 Z2503 57),(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3933,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1225 57),(R u71 Z1991 71),Z2684⟩,⟨⟨Z521,Z4004,Z521,Z521⟩,Z1382,(R Z2196 u171 171),Z2813⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z4070,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R Z1531 u96 96),(R Z2328 u125 125),(R u57 Z2952 57)⟩,⟨⟨Z980,Z4134,Z980,Z980⟩,Z1774,(R Z2565 u178 178),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3385,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1041,Z4154,Z1041,Z1041⟩,Z1828,(R Z2618 u179 179)⟩,⟨⟨(R u65 Z409 65),Z3956,(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1294 u154 154),Z2064,Z2732⟩,⟨⟨Z578,Z4026,Z578,Z578⟩,Z1416,Z2229,Z2853⟩,⟨⟨Z873,(R Z4090 u96 96),Z873,Z873⟩,(R Z1583 u96 96),Z2382,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3854,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1102 70),Z1880,Z2648⟩,⟨⟨Z454,Z3972,Z454,Z454⟩,Z1322,Z2112,Z2764⟩,⟨⟨(R u70 Z661 70),Z4042,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1465,Z2252,(R Z2909 u128 128)⟩,⟨⟨Z907,Z4106,Z907,Z907⟩,Z1687,Z2427,Z3204⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3916,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1163,(R u70 Z1940 70),Z2667⟩,⟨⟨Z490,(R Z3990 u96 96),Z490,Z490⟩,(R Z1370 u123 123),(R Z2164 u122 122),Z2796⟩,⟨⟨(R u71 Z721 71),Z4058,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1494,Z2303,(R u57 Z2927 57)⟩,⟨⟨Z951,Z4122,Z951,Z951⟩,Z1733,(R u121 Z2523 121),(R u64 Z3267 64)⟩⟩,⟨⟨⟨Z315,Z3938,Z315,Z315⟩,(R u57 Z1235 57),(R u71 Z1999 71),Z2688⟩,⟨⟨Z526,Z4009,Z526,Z526⟩,Z1387,Z2201,Z2833⟩,⟨⟨(R u65 Z828 65),Z4074,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1538,Z2335,(R u57 Z2956 57)⟩,⟨⟨Z985,Z4138,Z985,Z985⟩,Z1780,Z2570,(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3425,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z1051 u69 69),Z4158,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1837,Z2623⟩,⟨⟨Z421,Z3960,Z421,Z421⟩,Z1298,(R u57 Z2074 57),Z2739⟩,⟨⟨Z607,Z4030,Z607,Z607⟩,(R Z1423 u96 96),Z2233,Z2857⟩,⟨⟨Z880,(R (R Z4094 u96 96) u112 112),Z880,Z880⟩,(R Z1608 u160 160),Z2388,(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z163,Z3900,Z163,Z163⟩,(R u7 Z1116 7),Z1886,Z2653⟩,⟨⟨Z463,Z3976,Z463,Z463⟩,(R Z1346 u155 155),(R Z2139 u170 170),Z2782⟩,⟨⟨(R u70 Z670 70),Z4046,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1476 u125 125),Z2259,(R u57 Z2915 57)⟩,⟨⟨Z928,Z4110,Z928,Z928⟩,Z1707,(R Z2432 u112 112),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3922,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1196,(R u70 Z1947 70),Z2676⟩,⟨⟨Z504,Z3994,Z504,Z504⟩,(R Z1374 u123 123),(R Z2169 u122 122),Z2802⟩,⟨⟨(R u71 Z729 71),Z4062,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1514,Z2311,(R u121 Z2943 121)⟩,⟨⟨Z963,Z4126,Z963,Z963⟩,Z1743,(R u121 Z2531 121),(R u64 Z3271 64)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3944,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u121 Z1252 121),(R u71 Z2004 71),Z2692⟩,⟨⟨(R Z552 u140 140),Z4014,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1391,Z2214,Z2837⟩,⟨⟨(R u65 Z835 65),Z4078,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1545,Z2360,(R u57 Z3003 57)⟩,⟨⟨Z994,(R Z4142 u112 112),Z994,Z994⟩,Z1789,Z2579,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3353,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1002,Z4147,Z1002,Z1002⟩,Z1799,(R Z2591 u122 122)⟩,⟨⟨(R Z391 u137 137),Z3949,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u121 Z1261 121),Z2035,Z2697⟩,⟨⟨Z567,(R Z4019 u96 96),Z567,Z567⟩,Z1403,(R Z2222 u123 123),Z2843⟩,⟨⟨Z849,Z4083,Z849,Z849⟩,Z1573,Z2372,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3639,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1089 70),Z4163,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1846,Z2639⟩,⟨⟨Z434,Z3965,Z434,Z434⟩,Z1309,(R u121 Z2098 121),(R Z2750 u125 125)⟩,⟨⟨Z622,(R Z4035 u96 96),Z622,Z622⟩,(R Z1451 u157 157),Z2238,Z2886⟩,⟨⟨Z895,(R Z4099 u96 96),Z895,Z895⟩,(R u65 Z1675 65),Z2406,(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z190,Z3906,Z190,Z190⟩,(R u71 Z1148 71),(R Z1900 u69 69),Z2658⟩,⟨⟨Z472,Z3981,Z472,Z472⟩,Z1353,Z2147,Z2787⟩,⟨⟨(R u70 Z679 70),Z4051,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1481,(R Z2270 u112 112),(R u57 Z2920 57)⟩,⟨⟨Z937,(R Z4115 u112 112),Z937,Z937⟩,Z1721,(R u57 Z2493 57),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3930,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1216,Z1958,Z2681⟩,⟨⟨Z513,(R Z4000 u112 112),Z513,Z513⟩,Z1379,(R Z2193 u171 171),Z2807⟩,⟨⟨Z766,Z4067,Z766,Z766⟩,(R Z1528 u96 96),(R Z2325 u125 125),(R u57 Z2949 57)⟩,⟨⟨(R Z977 u148 148),Z4131,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1760,(R Z2562 u178 178),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3375,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1035,Z4151,Z1035,Z1035⟩,(R Z1824 u164 164),(R Z2615 u179 179)⟩,⟨⟨(R u65 Z403 65),(R Z3953 u96 96),(R u65 Z403 65),(R u65 Z403 65)⟩,(R Z1291 u154 154),(R Z2059 u112 112),Z2727⟩,⟨⟨Z575,Z4023,Z575,Z575⟩,Z1410,Z2226,Z2847⟩,⟨⟨Z860,Z4087,Z860,Z860⟩,Z1579,(R Z2378 u112 112),Z3098⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3756,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u70 Z1097 70),Z4167,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1850,(R Z2645 u123 123)⟩,⟨⟨Z450,Z3969,Z450,Z450⟩,(R Z1319 u122 122),(R u121 Z2106 121),Z2754⟩,⟨⟨(R Z630 u69 69),Z4039,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1459,Z2242,(R Z2906 u128 128)⟩,⟨⟨Z902,Z4103,Z902,Z902⟩,(R u65 Z1682 65),Z2422,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3913 u96 96),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1155 71),(R u6 Z1924 6),Z2662⟩,⟨⟨Z480,Z3986,Z480,Z480⟩,Z1360,Z2156,Z2792⟩,⟨⟨(R u7 Z704 7),(R Z4055 u112 112),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1490,(R Z2275 u112 112),(R u57 Z2924 57)⟩,⟨⟨Z947,Z4119,Z947,Z947⟩,Z1727,(R u121 Z2516 121),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3934,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1226 57),(R u71 Z1993 71),Z2685⟩,⟨⟨Z522,Z4006,Z522,Z522⟩,Z1383,Z2197,Z2817⟩,⟨⟨(R u65 Z821 65),Z4071,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1533 u96 96),Z2329,(R u57 Z2953 57)⟩,⟨⟨Z981,Z4135,Z981,Z981⟩,Z1775,(R Z2566 u178 178),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3390,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1043,Z4155,Z1043,Z1043⟩,Z1830,(R Z2619 u179 179)⟩,⟨⟨(R u65 Z411 65),Z3957,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1295 u154 154),(R u57 Z2067 57),Z2733⟩,⟨⟨Z579,Z4027,Z579,Z579⟩,Z1417,Z2230,Z2854⟩,⟨⟨Z875,(R Z4091 u96 96),Z875,Z875⟩,(R Z1584 u96 96),Z2383,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3866,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1103 70),Z1881,Z2649⟩,⟨⟨Z457,Z3973,Z457,Z457⟩,(R Z1343 u155 155),Z2117,Z2766⟩,⟨⟨(R u70 Z664 70),Z4043,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1466,Z2253,(R Z2910 u128 128)⟩,⟨⟨Z913,Z4107,Z913,Z913⟩,Z1693,(R Z2429 u112 112),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3917,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1181,(R u70 Z1941 70),Z2673⟩,⟨⟨Z493,Z3991,Z493,Z493⟩,(R Z1371 u123 123),(R Z2166 u122 122),Z2797⟩,⟨⟨(R u71 Z723 71),Z4059,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1499,Z2304,(R u57 Z2928 57)⟩,⟨⟨Z952,Z4123,Z952,Z952⟩,Z1736,(R u121 Z2525 121),(R u64 Z3268 64)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3940,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u121 Z1246 121),(R u71 Z2000 71),Z2689⟩,⟨⟨Z527,Z4010,Z527,Z527⟩,Z1388,Z2203,Z2834⟩,⟨⟨(R u65 Z830 65),Z4075,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1539,Z2340,(R u57 Z3000 57)⟩,⟨⟨Z986,Z4139,Z986,Z986⟩,Z1783,Z2571,(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3545,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z1053 u69 69),Z4159,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1839,Z2626⟩,⟨⟨Z424,Z3961,Z424,Z424⟩,Z1300,(R u57 Z2076 57),Z2742⟩,⟨⟨Z612,Z4031,Z612,Z612⟩,(R Z1424 u96 96),Z2234,Z2858⟩,⟨⟨Z886,(R Z4095 u96 96),Z886,Z886⟩,Z1640,Z2389,(R u57 Z3110 57)⟩⟩,⟨⟨⟨Z164,Z3902,Z164,Z164⟩,(R u71 Z1139 71),Z1889,Z2654⟩,⟨⟨Z466,Z3977,Z466,Z466⟩,(R Z1347 u155 155),(R Z2140 u170 170),Z2783⟩,⟨⟨(R u70 Z673 70),Z4047,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1477 u125 125),Z2263,(R u57 Z2916 57)⟩,⟨⟨Z929,Z4111,Z929,Z929⟩,Z1710,(R Z2433 u112 112),(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3923 u112 112),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1202,(R u70 Z1949 70),Z2677⟩,⟨⟨Z506,Z3995,Z506,Z506⟩,Z1375,Z2170,Z2803⟩,⟨⟨(R u71 Z730 71),Z4063,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1516,Z2313,(R u121 Z2944 121)⟩,⟨⟨Z967,Z4127,Z967,Z967⟩,Z1744,(R u121 Z2532 121),(R u64 Z3272 64)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3945,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u121 Z1255 121),Z2005,Z2693⟩,⟨⟨(R Z553 u140 140),Z4015,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1392,(R Z2217 u123 123),Z2838⟩,⟨⟨(R u65 Z837 65),Z4079,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1547,Z2361,(R u57 Z3010 57)⟩,⟨⟨Z998,(R Z4143 u112 112),Z998,Z998⟩,Z1794,Z2580,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3355,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1003,Z4148,Z1003,Z1003⟩,Z1802,(R Z2592 u122 122)⟩,⟨⟨(R u65 Z396 65),Z3950,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1263,Z2038,Z2698⟩,⟨⟨Z568,Z4020,Z568,Z568⟩,Z1404,Z2223,Z2844⟩,⟨⟨Z854,Z4084,Z854,Z854⟩,Z1575,Z2374,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3641,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u70 Z1091 70),Z4164,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1847,(R Z2641 u123 123)⟩,⟨⟨Z437,Z3966,Z437,Z437⟩,Z1312,(R u121 Z2100 121),(R Z2751 u125 125)⟩,⟨⟨Z625,Z4036,Z625,Z625⟩,Z1455,Z2239,Z2888⟩,⟨⟨Z896,(R Z4100 u96 96),Z896,Z896⟩,(R u65 Z1676 65),Z2419,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3908,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1150 71),(R Z1901 u69 69),Z2659⟩,⟨⟨Z473,Z3982,Z473,Z473⟩,Z1354,Z2148,Z2788⟩,⟨⟨Z682,Z4052,Z682,Z682⟩,Z1482,(R Z2271 u112 112),(R u57 Z2921 57)⟩,⟨⟨Z939,Z4116,Z939,Z939⟩,Z1722,(R u57 Z2499 57),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3931,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u57 Z1220 57),(R u7 Z1978 7),Z2682⟩,⟨⟨Z516,Z4002,Z516,Z516⟩,Z1380,(R Z2194 u171 171),Z2808⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4068,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R Z1529 u96 96),(R Z2326 u125 125),(R u57 Z2950 57)⟩,⟨⟨Z978,(R Z4132 u112 112),Z978,Z978⟩,Z1763,(R Z2563 u178 178),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3382,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1037,Z4152,Z1037,Z1037⟩,(R Z1825 u164 164),(R Z2616 u179 179)⟩,⟨⟨(R u65 Z405 65),(R Z3954 u96 96),(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1292 u154 154),(R Z2061 u112 112),Z2729⟩,⟨⟨Z576,(R Z4024 u112 112),Z576,Z576⟩,Z1411,Z2227,Z2849⟩,⟨⟨Z863,Z4088,Z863,Z863⟩,(R Z1581 u96 96),(R Z2379 u112 112),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3799,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1099 70),Z1851,(R Z2646 u123 123)⟩,⟨⟨Z451,Z3970,Z451,Z451⟩,(R Z1320 u122 122),(R u121 Z2107 121),Z2755⟩,⟨⟨(R Z631 u69 69),(R Z4040 u112 112),(R Z631 u69 69),(R Z631 u69 69)⟩,Z1460,Z2243,(R Z2907 u128 128)⟩,⟨⟨Z903,Z4104,Z903,Z903⟩,(R u65 Z1684 65),Z2424,Z3158⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3914 u96 96),(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1156 71),(R u70 Z1935 70),Z2663⟩,⟨⟨Z481,Z3988,Z481,Z481⟩,Z1362,Z2158,Z2793⟩,⟨⟨(R u71 Z717 71),Z4056,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1492,Z2276,(R u57 Z2925 57)⟩,⟨⟨Z949,Z4120,Z949,Z949⟩,Z1730,(R u121 Z2519 121),(R u64 Z3265 64)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3935,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1229 57),(R u71 Z1994 71),Z2686⟩,⟨⟨Z524,Z4007,Z524,Z524⟩,Z1384,Z2198,Z2818⟩,⟨⟨(R u65 Z824 65),Z4072,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1534,Z2330,(R u57 Z2954 57)⟩,⟨⟨Z982,Z4136,Z982,Z982⟩,Z1777,(R Z2567 u178 178),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3417,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1045,Z4156,Z1045,Z1045⟩,Z1833,(R Z2620 u179 179)⟩,⟨⟨(R u65 Z412 65),Z3958,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1296,(R u57 Z2070 57),Z2736⟩,⟨⟨Z580,Z4028,Z580,Z580⟩,Z1421,Z2231,Z2855⟩,⟨⟨Z876,(R Z4092 u96 96),Z876,Z876⟩,(R Z1585 u96 96),Z2385,(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,Z1105,Z1883,Z2650⟩,⟨⟨Z459,Z3974,Z459,Z459⟩,(R Z1344 u155 155),Z2135,Z2780⟩,⟨⟨(R u70 Z667 70),Z4044,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1468,Z2257,(R Z2911 u128 128)⟩,⟨⟨Z916,Z4108,Z916,Z916⟩,Z1695,(R Z2430 u112 112),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3918,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1187,(R u70 Z1944 70),Z2674⟩,⟨⟨Z495,Z3992,Z495,Z495⟩,(R Z1372 u123 123),(R Z2167 u122 122),Z2800⟩,⟨⟨(R u71 Z726 71),Z4060,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1512,Z2306,(R (R u57 Z2929 57) u185 185)⟩,⟨⟨Z954,(R Z4124 u112 112),Z954,Z954⟩,Z1741,(R u121 Z2528 121),(R u64 Z3269 64)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3942,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u121 Z1249 121),(R u71 Z2002 71),Z2690⟩,⟨⟨(R Z550 u140 140),Z4011,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1389,Z2207,Z2835⟩,⟨⟨(R u65 Z832 65),Z4076,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1540,Z2341,(R u57 Z3001 57)⟩,⟨⟨Z988,(R Z4140 u112 112),Z988,Z988⟩,Z1784,Z2573,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3548,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1054 u69 69),Z4160,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1840,Z2627⟩,⟨⟨Z425,Z3962,Z425,Z425⟩,Z1301,(R u57 Z2078 57),Z2745⟩,⟨⟨Z616,Z4032,Z616,Z616⟩,(R Z1426 u96 96),Z2235,Z2859⟩,⟨⟨Z889,(R Z4096 u96 96),Z889,Z889⟩,(R u1 Z1644 1),Z2393,(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z187,Z3903,Z187,Z187⟩,(R u71 Z1142 71),Z1890,Z2655⟩,⟨⟨Z468,Z3978,Z468,Z468⟩,Z1349,(R Z2141 u170 170),Z2784⟩,⟨⟨(R u70 Z674 70),Z4048,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1478 u125 125),Z2264,(R u57 Z2917 57)⟩,⟨⟨Z931,Z4112,Z931,Z931⟩,Z1715,(R Z2457 u176 176),Z3211⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3924 u112 112),(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1210 u96 96),(R u70 Z1950 70),Z2678⟩,⟨⟨Z507,Z3996,Z507,Z507⟩,Z1376,Z2181,Z2804⟩,⟨⟨(R u71 Z732 71),(R Z4064 u96 96),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1517,Z2315,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R Z973 u148 148),Z4128,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1745,Z2537,(R u64 Z3273 64)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3946,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 Z1257 121),Z2011,Z2694⟩,⟨⟨Z556,Z4016,Z556,Z556⟩,Z1393,(R Z2219 u123 123),Z2839⟩,⟨⟨Z840,Z4080,Z840,Z840⟩,Z1552,Z2362,(R u57 Z3011 57)⟩,⟨⟨Z999,(R Z4144 u112 112),Z999,Z999⟩,Z1795,Z2583,Z3327⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2189536 ok2189536)
