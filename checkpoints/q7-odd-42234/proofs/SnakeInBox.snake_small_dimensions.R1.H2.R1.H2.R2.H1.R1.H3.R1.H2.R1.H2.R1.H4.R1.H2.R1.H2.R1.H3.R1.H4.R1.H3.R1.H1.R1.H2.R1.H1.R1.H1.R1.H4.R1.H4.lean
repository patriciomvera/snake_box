import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3187075) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127004935774371) (lf 10200743953) (lf 127004935774371) (lf 127004935774371)) (lf 96718788228421268288241696) (lf 14967070935)) (node (node (lf 1187977) (lf 3522863) (lf 1187977) (lf 1187977)) (node (lf 3154468903) (lf 109963242962996) (lf 3154468903) (lf 3154468903)) (lf 127007083520195) (lf 130857387475110)) (node (node (lf 88520954929301) (lf 3440987) (lf 88520954929301) (lf 88520954929301)) (node (lf 1499191) (lf 131955757547606) (lf 1499191) (lf 1499191)) (lf 15906611405) (lf 139104127639781)) (node (node (lf 8191210140627843104918) (lf 11274616837) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11584834533905444192282) (lf 103367511432038389123694614) (lf 9445818464107210014896))) (node (node (node (lf 1122437) (lf 3244301) (lf 1122437) (lf 1122437)) (node (lf 89464347826474012186542088) (lf 14362001425) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9445602263833815416992) (lf 1712289)) (node (node (lf 46731190509587) (lf 3391803) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737416622121) (lf 125356540198966) (lf 35737416622121) (lf 35737416622121)) (lf 12101532530700077023300) (lf 128108608659625)) (node (node (lf 120407060603027) (lf 3359079) (lf 120407060603027) (lf 120407060603027)) (node (lf 1515577) (lf 16644882534) (lf 1515577) (lf 1515577)) (lf 16040714443) (lf 62129856929895)) (node (node (lf 3422855203) (lf 14630469637) (lf 3422855203) (lf 3422855203)) (lf 103916399665309) (lf 2040021) (lf 7852564565))) (node (node (node (lf 7379454313395251101828) (lf 3375385) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560081976655523119240) (lf 92369177608216) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 46734412161093) (lf 64328208785445)) (node (node (lf 7822122132367603810436) (lf 3342661) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7084346957107568115856) (lf 16912957498) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 58829979623499) (lf 136904835670185)) (node (node (lf 6241624093) (lf 3457393) (lf 6241624093) (lf 6241624093)) (lf 106115288719529) (lf 8855378520966094717072) (lf 132507192058063)) (node (node (lf 55528357437477) (lf 10200743943) (lf 55528357437477) (lf 55528357437477)) (lf 1564735) (lf 50033349713947) (lf 2072795))) (node (node (node (lf 9961593105864873607174) (lf 3227941) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288703013) (lf 100066832859176) (lf 3288703013) (lf 3288703013)) (lf 8412670170696942895236) (lf 1892455)) (node (node (lf 100615582834835) (lf 3211601) (lf 100615582834835) (lf 100615582834835)) (node (lf 33538930286613) (lf 128656283091016) (lf 33538930286613) (lf 33538930286613)) (lf 6241755211) (lf 13355938164705535279146)) (node (node (lf 6375612447) (lf 3416479) (lf 6375612447) (lf 6375612447)) (lf 7084382990303170461848) (lf 12544308438262509879364) (lf 111225898279995991999184976)) (node (node (lf 8412490009117514285188) (lf 14362001415) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691405487) (lf 16980353237) (lf 14093888997944969642046)))) (node (node (node (node (lf 1204359) (lf 3260675) (lf 1204359) (lf 1204359)) (node (lf 100617059360931) (lf 12080021521) (lf 100617059360931) (lf 100617059360931)) (lf 106115691421881) (lf 14967038111)) (node (node (lf 1204243) (lf 3424565) (lf 1204243) (lf 1204243)) (node (lf 11879702699) (lf 125356405981236) (lf 11879702699) (lf 11879702699)) (lf 118211393151171) (lf 57731273498665)) (node (node (lf 10805780629) (lf 3342685) (lf 10805780629) (lf 10805780629)) (node (lf 93696104703966975552176150) (lf 126458467762266) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 5436465223) (lf 139104127639725)) (node (node (lf 10625473221738958618640) (lf 12214255621) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 35738222026797) (lf 122609976533143) (lf 9445818463007429755056))) (node (node (node (lf 73735) (lf 3162383) (lf 73735) (lf 73735)) (node (lf 101716168335525) (lf 15301640209) (lf 101716168335525) (lf 101716168335525)) (lf 5570601027) (lf 6778806339)) (node (node (lf 46732801155093) (lf 3522875) (lf 46732801155093) (lf 46732801155093)) (node (lf 62125695672361) (lf 16644489270) (lf 62125695672361) (lf 62125695672361)) (lf 12101532530700077006856) (lf 136904835915977)) (node (node (lf 981886983952629915) (lf 3506535) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 35737953558569) (lf 16913350762) (lf 35737953558569) (lf 35737953558569)) (lf 8781650092566125297862) (lf 7584211047)) (node (node (lf 6644097059) (lf 15435874309) (lf 6644097059) (lf 6644097059)) (lf 106115557138605) (lf 16711852185) (lf 974951))) (node (node (node (lf 9887797121271134814212) (lf 3490073) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58827831877675) (lf 105563317338136) (lf 58827831877675) (lf 58827831877675)) (lf 97926681079912863791333380) (lf 107598678058756990325784612)) (node (node (lf 30238247673875) (lf 3408201) (lf 30238247673875) (lf 30238247673875)) (node (lf 3959857203) (lf 119859653066816) (lf 3959857203) (lf 3959857203)) (lf 12175328513094859710530) (lf 9150666052578913616040)) (node (node (lf 12684861595) (lf 3359091) (lf 12684861595) (lf 12684861595)) (lf 136901614297257) (lf 5704933395) (lf 1080995317913796782)) (node (node (lf 88255274378863047984037892) (lf 12080021511) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356211759) (lf 12765561280206010400794) (lf 1794235))) (node (node (node (lf 1302663) (lf 3227943) (lf 1302663) (lf 1302663)) (node (lf 11611234469) (lf 116559507521576) (lf 11611234469) (lf 11611234469)) (lf 43435608825923) (lf 108202919607636519910162470)) (node (node (lf 118209782145171) (lf 3424597) (lf 118209782145171) (lf 118209782145171)) (node (lf 93091568007182266614972436) (lf 117661971955796) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 7315529805) (lf 1071986469458493610)) (node (node (lf 6375858207) (lf 3441023) (lf 6375858207) (lf 6375858207)) (lf 1531963) (lf 102762974726246480931749908) (lf 111225898279995991730552880)) (node (node (lf 30239321546787) (lf 15301640199) (lf 30239321546787) (lf 30239321546787)) (lf 105015911309487) (lf 139103053717709) (lf 211114890494016)))) (node (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (node (lf 6715398561535624495238) (lf 12482723857) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115557171377) (lf 14967087265)) (node (node (lf 82814444134824463330082835) (lf 3359031) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11745452199) (lf 16644472884) (lf 11745452199) (lf 11745452199)) (lf 7896134315035445444742) (lf 62129454227529)) (node (node (lf 1269787) (lf 3514795) (lf 1269787) (lf 1269787)) (node (lf 105015777091735) (lf 16913219674) (lf 105015777091735) (lf 105015777091735)) (lf 6375989319) (lf 139104396091597)) (node (node (lf 106113677893785) (lf 12885426181) (lf 106113677893785) (lf 106113677893785)) (lf 35738221977645) (lf 16711868629) (lf 958515))) (node (node (node (lf 1122439) (lf 3326223) (lf 1122439) (lf 1122439)) (node (lf 128104984289447) (lf 15704342545) (lf 128104984289447) (lf 128104984289447)) (lf 13356277955) (lf 6913024035)) (node (node (lf 99516339626131) (lf 3408193) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030849709) (lf 116560715481146) (lf 132503030849709) (lf 132503030849709)) (lf 110514274869385) (lf 132506789388489)) (node (node (lf 1946378261) (lf 3391851) (lf 1946378261) (lf 1946378261)) (lf 35737953542169) (lf 12396576851988690042896) (lf 7449960551)) (node (node (lf 11476967587) (lf 16107044869) (lf 11476967587) (lf 11476967587)) (lf 139101174472861) (lf 16711753881) (lf 7986798647))) (node (node (node (lf 1417349) (lf 3522847) (lf 1417349) (lf 1417349)) (node (lf 837765199746654370) (lf 119856968712216) (lf 837765199746654370) (lf 837765199746654370)) (lf 125907840311491) (lf 130307766132901)) (node (node (lf 47832447000599) (lf 3539273) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691405347) (lf 131954281152576) (lf 3691405347) (lf 3691405347)) (lf 120410416439491) (lf 59930565173323)) (node (node (lf 12684861589) (lf 3506547) (lf 12684861589) (lf 12684861589)) (lf 136902151184565) (lf 6107586627) (lf 70926084202605)) (node (node (lf 99517413499043) (lf 12482723847) (lf 99517413499043) (lf 99517413499043)) (lf 4362592287) (lf 999920078253801626) (lf 16980484317))) (node (node (node (lf 1695903) (lf 3424553) (lf 1695903) (lf 1695903)) (node (lf 15906250925) (lf 126455112319016) (lf 15906250925) (lf 15906250925)) (lf 56630151028807) (lf 131407277777095)) (node (node (lf 7896026202252887867526) (lf 3359063) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916265447573) (lf 128657088397396) (lf 103916265447573) (lf 103916265447573)) (lf 100344827939109294114947140) (lf 62129722712109)) (node (node (lf 12819112095) (lf 3178881) (lf 12819112095) (lf 12819112095)) (lf 33539064422427) (lf 121510330671253) (lf 132507192107185)) (node (node (lf 56628540153895) (lf 15704342535) (lf 56628540153895) (lf 56628540153895)) (lf 864796144299262110) (lf 52232909938767) (lf 17249050865)))) (node (node (node (node (lf 73733) (lf 3547567) (lf 73733) (lf 73733)) (node (lf 22542605918217) (lf 13422362641) (lf 22542605918217) (lf 22542605918217)) (lf 9445602264933595545776) (lf 2105565)) (node (node (lf 84672462880915) (lf 3506487) (lf 84672462880915) (lf 84672462880915)) (node (lf 16040452263) (lf 109963377180726) (lf 16040452263) (lf 16040452263)) (lf 44535120453701) (lf 13282128667113555558440)) (node (node (lf 10404368998033204142098) (lf 3424613) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 104465954168982) (lf 16644866148) (lf 104465954168982) (lf 104465954168982)) (lf 14966989007) (lf 8855504637150434525356)) (node (node (lf 7084274890716363292816) (lf 14227767301) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557187757) (lf 16711868617) (lf 811091))) (node (node (node (lf 40134926082057) (lf 3227925) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160357) (lf 2031633) (lf 128105521160357) (lf 128105521160357)) (lf 1613893) (lf 1876069)) (node (node (lf 117108525703317) (lf 3547567) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751766697) (lf 126456320278586) (lf 106114751766697) (lf 106114751766697)) (lf 15638012101) (lf 128108474212521)) (node (node (lf 4093911069) (lf 3285391) (lf 4093911069) (lf 4093911069)) (lf 106115288719541) (lf 16174948559) (lf 7449960495)) (node (node (lf 29139809902627) (lf 2064389) (lf 29139809902627) (lf 29139809902627)) (lf 9298023808194401697964) (lf 52233044189211) (lf 17249018041))) (node (node (node (lf 918828892453732484) (lf 3277089) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053944579064422562) (lf 131951596797976) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125908377215173) (lf 129757943210148)) (node (node (lf 47832447049751) (lf 3440975) (lf 47832447049751) (lf 47832447049751)) (node (lf 1482805) (lf 117661166649416) (lf 1482805) (lf 1482805)) (lf 1053962173398212802) (lf 61030076604459)) (node (node (lf 1302559) (lf 3252619) (lf 1302559) (lf 1302559)) (lf 106115288604825) (lf 64327672045637) (lf 70926084186217)) (node (node (lf 125905692598437) (lf 13422362631) (lf 125905692598437) (lf 125905692598437)) (lf 4228341807) (lf 1567303803656044572) (lf 1720445434319454302))) (node (node (node (lf 139273) (lf 3195179) (lf 139273) (lf 139273)) (node (lf 8707709976289488486564) (lf 16912810024) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630687948871) (lf 130857454854342)) (node (node (lf 10330428900450345598996) (lf 3490135) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 103366442524820) (lf 119861129461846) (lf 103366442524820) (lf 103366442524820)) (lf 14027432133) (lf 62129722662957)) (node (node (lf 14966579355) (lf 1187845) (lf 14966579355) (lf 14966579355)) (lf 11584834534455804051498) (lf 12618104422856248672326) (lf 132507057856689)) (node (node (lf 88858040197222780681601030) (lf 2031623) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 70922862583841) (lf 6376087583) (lf 141303956250817))))) (node (node (node (node (node (lf 1204357) (lf 3195139) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 10201735192) (lf 100617059377319) (lf 100617059377319)) (lf 96718788228421268288176160) (lf 14967070927)) (node (node (lf 1319057) (lf 3211569) (lf 1319057) (lf 1319057)) (node (lf 7449468971) (lf 116560312827956) (lf 7449468971) (lf 7449468971)) (lf 118211393167559) (lf 1908841)) (node (node (lf 10268893333) (lf 3490139) (lf 10268893333) (lf 10268893333)) (node (lf 34638307680279) (lf 16644751446) (lf 34638307680279) (lf 34638307680279)) (lf 8707854109071898132676) (lf 130307900350669)) (node (node (lf 1318945) (lf 11275378728) (lf 1318945) (lf 1318945)) (lf 855787295844155546) (lf 14967038151) (lf 8892402629997261095088))) (node (node (node (lf 1220741) (lf 3260685) (lf 1220741) (lf 1220741)) (node (lf 89464347826477860678582280) (lf 14362484822) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1597507) (lf 1153043565163184288)) (node (node (lf 46732801122323) (lf 3440955) (lf 46732801122323) (lf 46732801122323)) (node (lf 62125695688745) (lf 126456051843126) (lf 62125695688745) (lf 62125695688745)) (lf 99135754491495030974873608) (lf 136905372803303)) (node (node (lf 120407194820755) (lf 3408231) (lf 120407194820755) (lf 120407194820755)) (node (lf 35737953558581) (lf 16913317990) (lf 35737953558581) (lf 35737953558581)) (lf 14966972615) (lf 7584211051)) (node (node (lf 6644080675) (lf 14630821978) (lf 6644080675) (lf 6644080675)) (lf 139100906021045) (lf 1745049) (lf 7852564533))) (node (node (node (lf 237585) (lf 3408153) (lf 237585) (lf 237585)) (node (lf 8560118005452542083208) (lf 98966247473176) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55530505183301) (lf 107598678076773038304280644)) (node (node (lf 7822230220957683957892) (lf 3211591) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8855234388183685070992) (lf 109964048269376) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 58829979639883) (lf 8855486620552901755048)) (node (node (lf 85837127663781805736280084) (lf 3482023) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115288719513) (lf 5839167571) (lf 132507192058031)) (node (node (lf 55528894308389) (lf 10201653272) (lf 55528894308389) (lf 55528894308389)) (lf 35738356244535) (lf 12765570287955625001034) (lf 2072763))) (node (node (node (lf 1302673) (lf 3309861) (lf 1302673) (lf 1302673)) (node (lf 7315234853) (lf 102265856147496) (lf 7315234853) (lf 7315234853)) (lf 8412670172895966150788) (lf 61029942616103)) (node (node (lf 100615985504407) (lf 3342673) (lf 100615985504407) (lf 100615985504407)) (node (lf 93089501971846011145191444) (lf 131954818023496) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 7315497035) (lf 13355929156955920744490)) (node (node (lf 2080595991) (lf 3359103) (lf 2080595991) (lf 2080595991)) (lf 9150418326558640242840) (lf 12544200348022960848916) (lf 111225898279995991999184944)) (node (node (lf 8412526040113556504708) (lf 14362402902) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691405471) (lf 14832803997) (lf 1720439936224313406)))) (node (node (node (node (lf 1335431) (lf 3293443) (lf 1335431) (lf 1335431)) (node (lf 127005338427555) (lf 12080783412) (lf 127005338427555) (lf 127005338427555)) (lf 106115691421873) (lf 1004422578034032798)) (node (node (lf 1543675923) (lf 3473717) (lf 1543675923) (lf 1543675923)) (node (lf 11879702695) (lf 126455917625396) (lf 11879702695) (lf 11879702695)) (lf 127007486173379) (lf 62129454243913)) (node (node (lf 10268876937) (lf 3277151) (lf 10268876937) (lf 10268876937)) (node (lf 93696104730989123407757334) (lf 128657491050586) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 6376005711) (lf 139104396091621)) (node (node (lf 10625612834976808796176) (lf 12214902838) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 35738222026781) (lf 122060220711062) (lf 974965))) (node (node (node (lf 188423) (lf 3211535) (lf 188423) (lf 188423)) (node (lf 128104447402149) (lf 15302008932) (lf 128104447402149) (lf 128104447402149)) (lf 6644342851) (lf 6778806307)) (node (node (lf 46732801187861) (lf 3309885) (lf 46732801187861) (lf 46732801187861)) (node (lf 62126769446957) (lf 16912924726) (lf 62126769446957) (lf 62126769446957)) (lf 114912455614661) (lf 136904835915945)) (node (node (lf 981886983952621714) (lf 3539303) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35737953558553) (lf 16644964464) (lf 35737953558553) (lf 35737953558553)) (lf 1712209) (lf 62129856897071)) (node (node (lf 6644129827) (lf 15436128358) (lf 6644129827) (lf 6644129827)) (lf 106115557138589) (lf 2040009) (lf 974935))) (node (node (node (lf 1286289) (lf 3522841) (lf 1286289) (lf 1286289)) (node (lf 58827831894059) (lf 109961363914776) (lf 58827831894059) (lf 58827831894059)) (lf 112713432342723) (lf 107598678076771388835266596)) (node (node (lf 47830433718291) (lf 3424585) (lf 47830433718291) (lf 47830433718291)) (node (lf 3557187619) (lf 125357211287616) (lf 3557187619) (lf 3557187619)) (lf 113813212455107) (lf 1925227)) (node (node (lf 10805813397) (lf 3391859) (lf 10805813397) (lf 10805813397)) (lf 136901614297241) (lf 6107619411) (lf 1080995317913600174)) (node (node (lf 88255274414894044026257412) (lf 12080701492) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 35738356211743) (lf 12765570287405265141786) (lf 138554170359994))) (node (node (node (lf 1433735) (lf 3309863) (lf 1433735) (lf 1433735)) (node (lf 12684992683) (lf 117659019165736) (lf 12684992683) (lf 12684992683)) (lf 47833655337027) (lf 108203214755541699262988326)) (node (node (lf 118209782210711) (lf 3473749) (lf 118209782210711) (lf 118209782210711)) (node (lf 93091568025196665124454420) (lf 119860995244116) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 6241755205) (lf 1941613)) (node (node (lf 86441664369572614550798358) (lf 3473791) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 34638710399019) (lf 12544308438262509764628) (lf 132507192107241)) (node (node (lf 56627600613411) (lf 15301927012) (lf 56627600613411) (lf 56627600613411)) (lf 105015911309471) (lf 139103053717661) (lf 141304224751857)))) (node (node (node (node (lf 1597603) (lf 3449251) (lf 1597603) (lf 1597603)) (node (lf 8486285992611741450374) (lf 12483436602) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115557171361) (lf 1827025)) (node (node (lf 10134659219) (lf 3408183) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 16912908340) (lf 12819226795) (lf 12819226795)) (lf 8486430125394151096454) (lf 62129454227497)) (node (node (lf 50031738724379) (lf 3342691) (lf 50031738724379) (lf 50031738724379)) (node (lf 101717107859607) (lf 126459138850916) (lf 101717107859607) (lf 101717107859607)) (lf 7449862223) (lf 139104396091565)) (node (node (lf 10805813401) (lf 12885991488) (lf 10805813401) (lf 10805813401)) (lf 35738221977629) (lf 1761481) (lf 974947))) (node (node (node (lf 1237127) (lf 3391763) (lf 1237127) (lf 1237127)) (node (lf 128105521160359) (lf 15704662122) (lf 128105521160359) (lf 128105521160359)) (lf 13624713411) (lf 7181459523)) (node (node (lf 117108525670547) (lf 3440961) (lf 117108525670547) (lf 117108525670547)) (node (lf 106114751783081) (lf 117660227125306) (lf 106114751783081) (lf 106114751783081)) (lf 15638012103) (lf 132506789388457)) (node (node (lf 4093878299) (lf 3441003) (lf 4093878299) (lf 4093878299)) (lf 31339638497305) (lf 12396716465226540220432) (lf 61030076833871)) (node (node (lf 11476983971) (lf 16107217008) (lf 11476983971) (lf 11476983971)) (lf 139100905971885) (lf 1117010369560772760) (lf 7986667575))) (node (node (node (lf 1417373) (lf 3178785) (lf 1417373) (lf 1417373)) (node (lf 1053937981860438178) (lf 125354526933016) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125908377182403) (lf 128108474179749)) (node (node (lf 30238650327059) (lf 3244363) (lf 30238650327059) (lf 30238650327059)) (node (lf 3691405331) (lf 16644571200) (lf 3691405331) (lf 3691405331)) (lf 981897982156300482) (lf 59930565173291)) (node (node (lf 14832345237) (lf 3539315) (lf 14832345237) (lf 14832345237)) (lf 101716973658265) (lf 6107586579) (lf 62129856946257)) (node (node (lf 125905692565667) (lf 12483354682) (lf 125905692565667) (lf 125905692565667)) (lf 34638576148527) (lf 1810525) (lf 16980484285))) (node (node (node (lf 1695919) (lf 3457321) (lf 1695919) (lf 1695919)) (node (lf 12684992677) (lf 128654135607336) (lf 12684992677) (lf 12684992677)) (lf 56630687899719) (lf 131407277777063)) (node (node (lf 7896026205551489900678) (lf 3408215) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101716973625493) (lf 131955623329876) (lf 101716973625493) (lf 101716973625493)) (lf 14027432139) (lf 59930565189709)) (node (node (lf 14966595743) (lf 3211649) (lf 14966595743) (lf 14966595743)) (lf 34638576115755) (lf 120960574849172) (lf 132507192074449)) (node (node (lf 30239724199971) (lf 15704580202) (lf 30239724199971) (lf 30239724199971)) (lf 860289795624386718) (lf 6376087639) (lf 141304224686273)))) (node (node (node (node (lf 172037) (lf 3383707) (lf 172037) (lf 172037)) (node (lf 57727112241189) (lf 13422960712) (lf 57727112241189) (lf 57727112241189)) (lf 9445602264933595545760) (lf 1810593)) (node (node (lf 1220629) (lf 3522871) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 116560447045686) (lf 16040583343) (lf 16040583343)) (lf 57729259987013) (lf 132506789404901)) (node (node (lf 87421711769747) (lf 3457381) (lf 87421711769747) (lf 87421711769747)) (node (lf 101167352037526) (lf 16913301604) (lf 101167352037526) (lf 101167352037526)) (lf 16040730831) (lf 9298240007368015970476)) (node (node (lf 1335331) (lf 14228168788) (lf 1335331) (lf 1335331)) (lf 106115557187741) (lf 14430052505) (lf 811059))) (node (node (node (lf 110512261243017) (lf 3162391) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521225897) (lf 2031761) (lf 128105521225897) (lf 128105521225897)) (lf 46734143692867) (lf 59930162520133)) (node (node (lf 117110136316053) (lf 3391811) (lf 117110136316053) (lf 117110136316053)) (node (lf 132503030833321) (lf 128655343566906) (lf 132503030833321) (lf 132503030833321)) (lf 13490495625) (lf 136905372803273)) (node (node (lf 6241394717) (lf 3375473) (lf 6241394717) (lf 6241394717)) (lf 101717107974313) (lf 132505178579145) (lf 7449927759)) (node (node (lf 55528088969251) (lf 2064517) (lf 55528088969251) (lf 55528088969251)) (lf 9298023808194401697948) (lf 51133398212635) (lf 16712016057))) (node (node (node (lf 253969) (lf 3391779) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 16644243480) (lf 1417261) (lf 1417261)) (lf 125908377247941) (lf 127558718357668)) (node (node (lf 84022336846697872777953286) (lf 3457359) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339638579237) (lf 119860189937736) (lf 31339638579237) (lf 31339638579237)) (lf 1679437) (lf 58830516477995)) (node (node (lf 2214846491) (lf 3449251) (lf 2214846491) (lf 2214846491)) (lf 136902151184553) (lf 51132995510293) (lf 62129722695729)) (node (node (lf 125906229469349) (lf 13422878792) (lf 125906229469349) (lf 125906229469349)) (lf 4228341791) (lf 16980353243) (lf 1720445434319454270))) (node (node (node (lf 270353) (lf 3440941) (lf 270353) (lf 270353)) (node (lf 1433647) (lf 100067638165556) (lf 1433647) (lf 1433647)) (lf 98531217785703672605851654) (lf 130857454854310)) (node (node (lf 10330428896601853558792) (lf 3539287) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 101167217803412) (lf 125358687682646) (lf 101167217803412) (lf 101167217803412)) (lf 15906513101) (lf 13429734148748914294828)) (node (node (lf 12819095703) (lf 1187973) (lf 12819095703) (lf 12819095703)) (lf 11584834534455804051482) (lf 12618104422856248672278) (lf 132507057660081)) (node (node (lf 88859811084653856798556166) (lf 2031751) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 70922862469153) (lf 6376054863) (lf 17249018049))))) (node (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 127005338443943) (lf 11274616849) (lf 127005338443943) (lf 127005338443943)) (lf 96718788228421268019740704) (lf 14967070879)) (node (node (lf 1450129) (lf 3375413) (lf 1450129) (lf 1450129)) (node (lf 4228243495) (lf 117659824472116) (lf 4228243495) (lf 4228243495)) (lf 127007486189767) (lf 62129454243941)) (node (node (lf 10805780631) (lf 3539291) (lf 10805780631) (lf 10805780631)) (node (lf 93696104730989123407855654) (lf 16913186902) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1695823) (lf 130307900350637)) (node (node (lf 35736342749209) (lf 12080021509) (lf 35736342749209) (lf 35736342749209)) (lf 1548349) (lf 14967038103) (lf 9445818464107209818288))) (node (node (node (lf 1351813) (lf 3293453) (lf 1351813) (lf 1351813)) (node (lf 89464347826477860678565896) (lf 14630469649) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 4765294659) (lf 6913040483)) (node (node (lf 29139004497941) (lf 3473723) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446959) (lf 128655075131446) (lf 62126769446959) (lf 62126769446959)) (lf 12101532526851584983048) (lf 132506789404873)) (node (node (lf 837756402579759250) (lf 3424615) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 31339772813353) (lf 131957099724906) (lf 31339772813353) (lf 31339772813353)) (lf 16040714439) (lf 62129856929871)) (node (node (lf 2886000675) (lf 15301640197) (lf 2886000675) (lf 2886000675)) (lf 139100906021037) (lf 16711852233) (lf 7852433461))) (node (node (node (lf 368657) (lf 3424537) (lf 368657) (lf 368657)) (node (lf 8560118009301034123400) (lf 100065759117336) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55531042054213) (lf 107598678076773038304280612)) (node (node (lf 1237015) (lf 3342663) (lf 1237015) (lf 1237015)) (node (lf 8855301943827497320592) (lf 116561118134336) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 58829979607107) (lf 9150634525732254580904)) (node (node (lf 10805813403) (lf 3506545) (lf 10805813403) (lf 10805813403)) (lf 136902151184567) (lf 6107603027) (lf 131407411994831)) (node (node (lf 55528894341157) (lf 11274616839) (lf 55528894341157) (lf 55528894341157)) (lf 35738356244511) (lf 12765570287955625000986) (lf 1925339))) (node (node (node (lf 1433745) (lf 3162407) (lf 1433745) (lf 1433745)) (node (lf 7315365933) (lf 105564391079976) (lf 7315365933) (lf 7315365933)) (lf 8412670172896167501956) (lf 108203214782563847118798918)) (node (node (lf 118209782161559) (lf 3375445) (lf 118209782161559) (lf 118209782161559)) (node (lf 93091568025198314593337380) (lf 16644636744) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 5436448837) (lf 13355938164155175485482)) (node (node (lf 6375596059) (lf 3383707) (lf 6375596059) (lf 6375596059)) (lf 9150449853405433495704) (lf 12544308438262509879316) (lf 111225344864161882050265136)) (node (node (lf 1368103) (lf 14630469639) (lf 1368103) (lf 1368103)) (lf 106115691372719) (lf 16980353229) (lf 2105473)))) (node (node (node (node (lf 1597575) (lf 3326211) (lf 1597575) (lf 1597575)) (node (lf 127005875298467) (lf 12214255633) (lf 127005875298467) (lf 127005875298467)) (lf 106115691421857) (lf 1827037)) (node (node (lf 1812111379) (lf 3506485) (lf 1812111379) (lf 1812111379)) (node (lf 12819243183) (lf 128654940913716) (lf 12819243183) (lf 12819243183)) (lf 127008023044291) (lf 62129454243881)) (node (node (lf 12416458905) (lf 3318163) (lf 12416458905) (lf 12416458905)) (node (lf 93696104730988573316399126) (lf 131956025983066) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 5302214727) (lf 132507057823949)) (node (node (lf 10805829789) (lf 12482723845) (lf 10805829789) (lf 10805829789)) (lf 33539064504365) (lf 1761493) (lf 958563))) (node (node (node (lf 319495) (lf 3244303) (lf 319495) (lf 319495)) (node (lf 101716705222823) (lf 15435874321) (lf 101716705222823) (lf 101716705222823)) (lf 5033746499) (lf 7181492323)) (node (node (lf 83417800140907063963435012) (lf 3350935) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62126769446953) (lf 105565599039546) (lf 62126769446953) (lf 62126769446953)) (lf 13490512069) (lf 128108608430249)) (node (node (lf 1286173) (lf 3178857) (lf 1286173) (lf 1286173)) (node (lf 31339772715033) (lf 16913399920) (lf 31339772715033) (lf 31339772715033)) (lf 62127843434569) (lf 7584211023)) (node (node (lf 87650737709102135901454371) (lf 15704342533) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139101174472885) (lf 1646745) (lf 974903))) (node (node (node (lf 1417361) (lf 3195163) (lf 1417361) (lf 1417361)) (node (lf 58827831861283) (lf 116558433779736) (lf 58827831861283) (lf 58827831861283)) (lf 125907571876035) (lf 107598678076773038304034852)) (node (node (lf 30238650343447) (lf 3457353) (lf 30238650343447) (lf 30238650343447)) (node (lf 3557187603) (lf 126456722931776) (lf 3557187603) (lf 3557187603)) (lf 120410416455883) (lf 61030211084363)) (node (node (lf 12684894365) (lf 3424627) (lf 12684894365) (lf 12684894365)) (lf 106115288703145) (lf 5839151171) (lf 1076488969238724782)) (node (node (lf 99517145063587) (lf 12214255623) (lf 99517145063587) (lf 99517145063587)) (lf 4362592311) (lf 14967087323) (lf 17249050861))) (node (node (node (lf 1695879) (lf 3375401) (lf 1695879) (lf 1695879)) (node (lf 11879686309) (lf 119858042454056) (lf 11879686309) (lf 11879686309)) (lf 56629748359235) (lf 108203214782563847118569510)) (node (node (lf 6715326495144419672198) (lf 3490133) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93091568025198314593222676) (lf 125358553464916) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 7315497029) (lf 62129722712165)) (node (node (lf 10805829787) (lf 3506559) (lf 10805829787) (lf 10805829787)) (lf 34638710399003) (lf 14832804037) (lf 141303419363565)) (node (node (lf 30239724216359) (lf 15435874311) (lf 30239724216359) (lf 30239724216359)) (lf 864796144299327662) (lf 9298154428528259072156) (lf 17249050873)))) (node (node (node (node (lf 873787397950718084) (lf 3482023) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486322024707295297670) (lf 12885426193) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115557105825) (lf 2105567)) (node (node (lf 10403094675) (lf 3424567) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 102266795671606) (lf 16040452267) (lf 16040452267)) (lf 8486466157489704943750) (lf 57731139051561)) (node (node (lf 50031738740763) (lf 3375461) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015642742935) (lf 128658162139236) (lf 105015642742935) (lf 105015642742935)) (lf 100949364644900102929465414) (lf 139104127590605)) (node (node (lf 12953329821) (lf 13422362629) (lf 12953329821) (lf 12953329821)) (lf 11658630518499183001628) (lf 2040023) (lf 974931))) (node (node (node (lf 1368199) (lf 3490067) (lf 1368199) (lf 1368199)) (node (lf 101716705222821) (lf 16107044881) (lf 101716705222821) (lf 101716705222821)) (lf 13624729795) (lf 7181459491)) (node (node (lf 117110136283283) (lf 3473729) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030849705) (lf 119859250413626) (lf 132503030849705) (lf 132503030849705)) (lf 14027399365) (lf 136904835899593)) (node (node (lf 6241361947) (lf 3457387) (lf 6241361947) (lf 6241361947)) (lf 35737953443865) (lf 14027448525) (lf 61030076833839)) (node (node (lf 93469629776035) (lf 2031621) (lf 93469629776035) (lf 93469629776035)) (lf 139100905971869) (lf 1794139) (lf 17249018089))) (node (node (node (lf 1679517) (lf 3211553) (lf 1679517) (lf 1679517)) (node (lf 1053944579064430763) (lf 126454038577176) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 117111747322053) (lf 130307497435301)) (node (node (lf 47830836371475) (lf 3342667) (lf 47830836371475) (lf 47830836371475)) (node (lf 3959840803) (lf 16913006656) (lf 3959840803) (lf 3959840803)) (lf 1053955576194228418) (lf 59930564976683)) (node (node (lf 14832607389) (lf 3195253) (lf 14832607389) (lf 14832607389)) (lf 136901614280873) (lf 1744981) (lf 70926084202577)) (node (node (lf 125906229436579) (lf 12885426183) (lf 125906229436579) (lf 125906229436579)) (lf 34638576148511) (lf 51133398294605) (lf 16980353213))) (node (node (node (lf 927837191354318982) (lf 3506473) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906218149) (lf 131952670539816) (lf 15906218149) (lf 15906218149)) (lf 56630151012419) (lf 128108608413863)) (node (node (lf 1253401) (lf 3424599) (lf 1253401) (lf 1253401)) (node (lf 103915996881045) (lf 16644735060) (lf 103915996881045) (lf 103915996881045)) (lf 13758980293) (lf 59930565189677)) (node (node (lf 10671579287) (lf 3309953) (lf 10671579287) (lf 10671579287)) (lf 32439015923739) (lf 1761367) (lf 132507192074417)) (node (node (lf 56628540137507) (lf 16107044871) (lf 56628540137507) (lf 56628540137507)) (lf 1581121) (lf 52232909938719) (lf 17249050817)))) (node (node (node (node (lf 303109) (lf 3178765) (lf 303109) (lf 303109)) (node (lf 89464347826477860678582308) (lf 14227767313) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9445602264933595480224) (lf 14832771233)) (node (node (lf 29138736029715) (lf 3178809) (lf 29138736029715) (lf 29138736029715)) (node (lf 8781505959783715651750) (lf 117659958689846) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 40136939708425) (lf 136904835916005)) (node (node (lf 102815008792731) (lf 3506533) (lf 102815008792731) (lf 102815008792731)) (node (lf 855785096552431766) (lf 128658296356966) (lf 855785096552431766) (lf 855785096552431766)) (lf 13893198023) (lf 9298226494919463764140)) (node (node (lf 2617548835) (lf 14362001413) (lf 2617548835) (lf 2617548835)) (lf 139101174472891) (lf 16711868569) (lf 679987))) (node (node (node (lf 6198790635083801870468) (lf 3211543) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6789194545579406164104) (lf 2064401) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55530236715075) (lf 59930430971941)) (node (node (lf 117110136348821) (lf 3490115) (lf 117110136348821) (lf 117110136348821)) (node (lf 132504104607917) (lf 131953878499386) (lf 132504104607917) (lf 132504104607917)) (lf 8560226109437932765320) (lf 136905372803241)) (node (node (lf 4093878293) (lf 3408241) (lf 4093878293) (lf 4093878293)) (lf 101717107974297) (lf 16174948557) (lf 7449927727)) (node (node (lf 55528894275619) (lf 1187847) (lf 55528894275619) (lf 55528894275619)) (lf 9298023808194401632412) (lf 52232909905995) (lf 140754200363192))) (node (node (node (lf 385041) (lf 3178789) (lf 385041) (lf 385041)) (node (lf 3020251173) (lf 16912678936) (lf 3020251173) (lf 3020251173)) (lf 7822338331541218279556) (lf 129757741613220)) (node (node (lf 84023517438318590189256710) (lf 3539279) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339638579221) (lf 125357748158536) (lf 31339638579221) (lf 31339638579221)) (lf 5436448843) (lf 13355938164705535475786)) (node (node (lf 2214846487) (lf 3187075) (lf 2214846487) (lf 2214846487)) (lf 136902151184537) (lf 64327672045589) (lf 70926084186161)) (node (node (lf 125906229502117) (lf 14227767303) (lf 125906229502117) (lf 125906229502117)) (lf 4228309023) (lf 14832853149) (lf 1720445434319323198))) (node (node (node (lf 401425) (lf 3522861) (lf 401425) (lf 401425)) (node (lf 3288719399) (lf 102266661453876) (lf 3288719399) (lf 3288719399)) (lf 98531217821735768159698950) (lf 127558852591782)) (node (node (lf 10330428900450345598984) (lf 3359067) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 103366241058964) (lf 126458199326806) (lf 103366241058964) (lf 103366241058964)) (lf 14832738501) (lf 132507057873125)) (node (node (lf 14966579351) (lf 10200743941) (lf 14966579351) (lf 14966579351)) (lf 11584834534455803985946) (lf 12618104419007622332438) (lf 132506789224625)) (node (node (lf 88859811120685952352403462) (lf 2064391) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 96716463925156082222497824) (lf 6376054815) (lf 17248952513))))) (node (node (node (node (node (lf 1597573) (lf 3227907) (lf 1597573) (lf 1597573)) (node (lf 127005875314855) (lf 11275477032) (lf 127005875314855) (lf 127005875314855)) (lf 96718788228420168508112928) (lf 14967038159)) (node (node (lf 1712273) (lf 3391797) (lf 1712273) (lf 1712273)) (node (lf 91277957943850287122169894) (lf 119858847760436) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 127008023060679) (lf 57731273498697)) (node (node (lf 10268893321) (lf 3195229) (lf 10268893321) (lf 10268893321)) (node (lf 93696104730989123407855638) (lf 125358956118106) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 5436465227) (lf 139104127639757)) (node (node (lf 35736342732825) (lf 12080685108) (lf 35736342732825) (lf 35736342732825)) (lf 35738222026805) (lf 14430036119) (lf 9445818464106941382832))) (node (node (node (lf 1613957) (lf 3326221) (lf 1613957) (lf 1613957)) (node (lf 97318121824421) (lf 14630920282) (lf 97318121824421) (lf 97318121824421)) (lf 5033730115) (lf 7181475939)) (node (node (lf 46731190542357) (lf 3506491) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737416605737) (lf 131953610063926) (lf 35737416605737) (lf 35737416605737)) (lf 12101532530700077023240) (lf 132506789404841)) (node (node (lf 981871590655615122) (lf 3457383) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 31339772813337) (lf 16644915306) (lf 31339772813337) (lf 31339772813337)) (lf 16040845519) (lf 62129856929839)) (node (node (lf 3422871587) (lf 15301910628) (lf 3422871587) (lf 3422871587)) (lf 139100906021021) (lf 14295834777) (lf 1675403389523623988))) (node (node (node (lf 630801) (lf 3473689) (lf 630801) (lf 630801)) (node (lf 8560118009301034107016) (lf 102264782405656) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55531042086981) (lf 107598382910851810972958756)) (node (node (lf 17044108140563) (lf 3375433) (lf 17044108140563) (lf 17044108140563)) (node (lf 3691421747) (lf 117660629778496) (lf 3691421747) (lf 3691421747)) (lf 12175256455500821782594) (lf 9150666052579047833768)) (node (node (lf 10537361557) (lf 3539313) (lf 10537361557) (lf 10537361557)) (lf 101717107875993) (lf 5704933443) (lf 1080995317913796814)) (node (node (lf 88253503491431971867082756) (lf 11275395112) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4362592315) (lf 12765570287955624935450) (lf 1925307))) (node (node (node (lf 1695889) (lf 3211559) (lf 1695889) (lf 1695889)) (node (lf 90673421238059478307651620) (lf 109962437656616) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1630279) (lf 108203214782563847118798886)) (node (node (lf 100615985488019) (lf 3391829) (lf 100615985488019) (lf 100615985488019)) (node (lf 93091568025198314593337364) (lf 16913072200) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 6241787981) (lf 16040960235)) (node (node (lf 6375596055) (lf 3408255) (lf 6375596055) (lf 6375596055)) (lf 9150449853405299277976) (lf 12544308434414017740820) (lf 111225898279995991998988336)) (node (node (lf 25841275035683) (lf 14630838362) (lf 25841275035683) (lf 25841275035683)) (lf 106115691372703) (lf 16980353181) (lf 8657969217)))) (node (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 12215001142) (lf 127005875364007) (lf 127005875364007)) (lf 106115691389089) (lf 14967087313)) (node (node (lf 1812127763) (lf 3522869) (lf 1812127763) (lf 1812127763)) (node (lf 16040468655) (lf 131953475846196) (lf 16040468655) (lf 16040468655)) (lf 127008023109831) (lf 57731273269289)) (node (node (lf 6789122479188201341064) (lf 3342687) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105015777091751) (lf 16644784218) (lf 105015777091751) (lf 105015777091751)) (lf 6375989323) (lf 132507057823917)) (node (node (lf 12953329823) (lf 12483338298) (lf 12953329823) (lf 12953329823)) (lf 33539064504349) (lf 14430150857) (lf 958547))) (node (node (node (lf 581639) (lf 3260687) (lf 581639) (lf 581639)) (node (lf 97318121824393) (lf 15436226662) (lf 97318121824393) (lf 97318121824393)) (lf 97322144410151951708749891) (lf 6913024067)) (node (node (lf 99516071190675) (lf 3375425) (lf 99516071190675) (lf 99516071190675)) (node (lf 91882494582086001678942224) (lf 109963645616186) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 128106595147973) (lf 136905372803301)) (node (node (lf 2214830107) (lf 3359083) (lf 2214830107) (lf 2214830107)) (node (lf 35737953542185) (lf 2064632) (lf 35737953542185) (lf 35737953542185)) (lf 62127843418185) (lf 7584210991)) (node (node (lf 11208532131) (lf 15704563818) (lf 11208532131) (lf 11208532131)) (lf 139101174472877) (lf 2039961) (lf 7986798679))) (node (node (node (lf 1679505) (lf 3375389) (lf 1679505) (lf 1679505)) (node (lf 10994736874783114616866) (lf 117657945423896) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 117111747289283) (lf 130307766132933)) (node (node (lf 47830836387863) (lf 3490121) (lf 47830836387863) (lf 47830836387863)) (node (lf 3959873587) (lf 128655746220096) (lf 3959873587) (lf 3959873587)) (lf 120410282221763) (lf 61030211084331)) (node (node (lf 14832378013) (lf 3473779) (lf 14832378013) (lf 14832378013)) (lf 106115288703129) (lf 5839151123) (lf 1974385)) (node (node (lf 125905424130211) (lf 12214919222) (lf 125905424130211) (lf 125905424130211)) (lf 4362592303) (lf 14967070875) (lf 17249050813))) (node (node (node (lf 1433759) (lf 3408169) (lf 1433759) (lf 1433759)) (node (lf 12685025453) (lf 125355600674856) (lf 12685025453) (lf 12685025453)) (lf 47834058006599) (lf 108203214782563297027211302)) (node (node (lf 7895918115861830975622) (lf 3539285) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103916265447589) (lf 126458065109076) (lf 103916265447589) (lf 103916265447589)) (lf 7315628109) (lf 62129722712141)) (node (node (lf 10805829783) (lf 3539327) (lf 10805829783) (lf 10805829783)) (lf 33539064487979) (lf 14295802005) (lf 132507192107217)) (node (node (lf 56628003282983) (lf 15436144742) (lf 56628003282983) (lf 56628003282983)) (lf 864796144299327646) (lf 1826911) (lf 141304224751809)))) (node (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 12886089792) (lf 1384489) (lf 1384489)) (lf 7121298999747529801888) (lf 1810641)) (node (node (lf 10403111059) (lf 3473719) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 105565330604086) (lf 12819226791) (lf 12819226791)) (lf 1646665) (lf 62129453998121)) (node (node (lf 50031738707987) (lf 3391845) (lf 50031738707987) (lf 50031738707987)) (node (lf 104465954168998) (lf 131956697071716) (lf 104465954168998) (lf 104465954168998)) (lf 14027448519) (lf 139104127590573)) (node (node (lf 12953329817) (lf 13422862408) (lf 12953329817) (lf 12953329817)) (lf 106115557187765) (lf 1761433) (lf 974899))) (node (node (node (lf 1630343) (lf 3178773) (lf 1630343) (lf 1630343)) (node (lf 128104984289445) (lf 16107315312) (lf 128104984289445) (lf 128104984289445)) (lf 111063963566275) (lf 106993846205060452603936802)) (node (node (lf 99516339658901) (lf 3522881) (lf 99516339658901) (lf 99516339658901)) (node (lf 132504104607919) (lf 125356808634426) (lf 132504104607919) (lf 132504104607919)) (lf 128107132035269) (lf 136904835899561)) (node (node (lf 2214830101) (lf 3342701) (lf 2214830101) (lf 2214830101)) (lf 11511025036863824265240) (lf 132505178595529) (lf 7449960527)) (node (node (lf 1351717) (lf 2031749) (lf 1351717) (lf 1351717)) (lf 7084401006900703232156) (lf 52233044189259) (lf 141303956185273))) (node (node (node (lf 1679533) (lf 3244321) (lf 1679533) (lf 1679533)) (node (lf 1053944578930204834) (lf 128653061865496) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 125907840344261) (lf 129757943210180)) (node (node (lf 47832446984211) (lf 3375437) (lf 47832446984211) (lf 47832446984211)) (node (lf 3959840787) (lf 116561655005256) (lf 3959840787) (lf 3959840787)) (lf 1053962173263995074) (lf 61030076801067)) (node (node (lf 8117414157133615939732) (lf 3277173) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614280857) (lf 46734814781461) (lf 62129856716849)) (node (node (lf 99517413531813) (lf 12886007872) (lf 99517413531813) (lf 99517413531813)) (lf 4228341815) (lf 51133398294557) (lf 1153060608667254972))) (node (node (node (lf 1187857) (lf 3522857) (lf 1187857) (lf 1187857)) (node (lf 15906349229) (lf 16644374568) (lf 15906349229) (lf 15906349229)) (lf 56630687883331) (lf 131407143297191)) (node (node (lf 18143619768341) (lf 3473751) (lf 18143619768341) (lf 18143619768341)) (node (lf 103366442524836) (lf 16913170516) (lf 103366442524836) (lf 103366442524836)) (lf 15906480331) (lf 62129722662989)) (node (node (lf 12819095707) (lf 1105925) (lf 12819095707) (lf 12819095707)) (lf 94902964506261946789871642) (lf 52232641470487) (lf 132507057856721)) (node (node (lf 56628540203047) (lf 16107233392) (lf 56628540203047) (lf 56628540203047)) (lf 35738356162593) (lf 6376087631) (lf 17249018097)))) (node (node (node (node (lf 565253) (lf 3195149) (lf 565253) (lf 565253)) (node (lf 89464347790445215167578120) (lf 14228267092) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 9445602264933327044768) (lf 2105553)) (node (node (lf 46730922074131) (lf 3359035) (lf 46730922074131) (lf 46730922074131)) (node (lf 1450033) (lf 119858981978166) (lf 1450033) (lf 1450033)) (lf 44535120453641) (lf 128108608659657)) (node (node (lf 102814874558611) (lf 3539301) (lf 102814874558611) (lf 102814874558611)) (node (lf 104465886920854) (lf 131956831289446) (lf 104465886920854) (lf 104465886920854)) (lf 14966972619) (lf 1957999)) (node (node (lf 2885984291) (lf 14362386518) (lf 2885984291) (lf 2885984291)) (lf 103916399665325) (lf 1745097) (lf 13651122103079349665842))) (node (node (node (lf 7379382255801213173892) (lf 3227927) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118009301034123428) (lf 2064529) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55531042021443) (lf 57731139018789)) (node (node (lf 6641530511650192507012) (lf 3227973) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132504104607913) (lf 16644522042) (lf 132504104607913) (lf 132504104607913)) (lf 1663051) (lf 132506789159081)) (node (node (lf 6241361941) (lf 3441009) (lf 6241361941) (lf 6241361941)) (lf 136901614297269) (lf 16174948553) (lf 132507192090855)) (node (node (lf 29140078370853) (lf 1187975) (lf 29140078370853) (lf 29140078370853)) (lf 9298010295745849426076) (lf 52232909840411) (lf 2072811))) (node (node (node (lf 647185) (lf 3195173) (lf 647185) (lf 647185)) (node (lf 7315234859) (lf 98967321215016) (lf 7315234859) (lf 7315234859)) (lf 8412634141899923931268) (lf 1062977070777794724)) (node (node (lf 84023517546408279781031942) (lf 3178833) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 33538661834789) (lf 126457259802696) (lf 33538661834789) (lf 33538661834789)) (lf 5167996997) (lf 13355938164705535475754)) (node (node (lf 4228128799) (lf 3219847) (lf 4228128799) (lf 4228128799)) (lf 136901614182553) (lf 64327135043605) (lf 62129722499121)) (node (node (lf 6641602578041397330052) (lf 14228185172) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691405495) (lf 14832804045) (lf 1720445433782452286))) (node (node (node (lf 663569) (lf 3440943) (lf 663569) (lf 663569)) (node (lf 4228259887) (lf 105565196386356) (lf 4228259887) (lf 4228259887)) (lf 118210990497987) (lf 1071984270166769830)) (node (node (lf 10330428900450345582600) (lf 3391835) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 846777897163456660) (lf 128657222615126) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906480325) (lf 139104396091627)) (node (node (lf 14966841503) (lf 10201636888) (lf 14966841503) (lf 14966841503)) (lf 11584825526706189451290) (lf 12618104422856248573974) (lf 9445818464107210014928)) (node (node (lf 100616656707747) (lf 2064519) (lf 100616656707747) (lf 100616656707747)) (lf 96718788228421268288241712) (lf 12913148743045081579550) (lf 3162371))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19c03289bf0d7e090425e824714760d242cc8495842a004c24a481d903a0122621c5ef0c4531062a180a90ac930fe2228642987b2e7c3214b4190022d0261dc4730af130e63c48a36986f02a41734c35888a190c619cb9d0ac130c6124824d0b8a170c0898117098a130459f4c2b8f261e2c0e18c2b185f2e443224c2d8fce0f1c3ef4c2b8f2e1e2c614c0a903860ccc17443bb886613d423143b98776014c1dc4be38a7a2f8a613c20704892e9e1d88ba6984b13ec27c865698471d0c105867a98430d0418b4bf3891e2fca38ec50100b2179c38e4c1f89fa117260ec48d183619e42c587430e8203ac03a4c1b8026123433c867d0e86084260cc59515f5305e2d5859515b130366068c1714ce1a4c56e4c178d2e1a445374c158e861e1a609c59514453046026804f010e1c743c44c0d981a2c5a607c333007203fa606cae30d2a29d2605cc0b15be1a545384c0b8d0e1a245334c09875a0be2603c4850cf13016352867a98071a9c3c448cd928623325f9c7410cf12f860f2867a97ab0d5c3de4bd39036258c3f14b87970e26d25e8c7ad079a1f725e7cb7f0af123d64ad88f497572d2c2bc4b8992ca23c25c3c0170b5e25f25bcc2ad04492dde5b58914802f005c4da4b738a56188a4c0c1db12ef1acc32c49218a6a140a443c4730cc920c61a68baa902f0e5c17b480f921e1936030880f1061005e5b980d11312031440b832117122de44c88017130a0ccc4c0801f003a1ef45bb8bc10d061adc46489a9134a204431287a3122e192200bc0c516e603444c4881706422e245bc89910c9a206c490801717962dbc3de83e517e625da439c92112ca231a40bc01b018a2dcc06889891712205c4c8834517b2263400f801d10e6261416485a11332150c3d28b9a90e72dcc0688989018a2e2440b8991068a006400d8bd9131a21cc07f8183175a0f945f089b890e7007400d8843108e204440a888710e623345e8898505922f3a40bc0f5003a006c2d0899917a626143d28bd511da205c4468b8705c52f4e5e989b8970f0e1c5c34c018862124a5ffc7a90e761f625fec70d00b121de40c887690e3256c4384bfb971e24525fccb9f16d12fde22c865697eb1c443c44be38e1a1e225c2c71117c52de6190801f00320cc419a898513022dbc10387bd13521a0c36087af132a2de42398b8512512fce3d587bd17821a0c36086bd0d6e26a44ca89b1134a11cc5b6c7290c4a19924bbc97713521a7410689b917c20eb430d82f70fae09d40f0497792ee198410981af16da0bda5bcc68303ca081c36086b7135226544d284730ebf1894335464d864203d4463864d130a0ccc4c08b770f79193648a88c710da007c00e801916de2f2c0f283e50f7a1a0c5bb8981043e2de44d486a90d3a1a8c4ca89a5136212a43af86478c8e1e343264b7992ee007c00c80170cc2084c00781af05ee0bec1d58b7901812dde341801f00322f043608b7713512f3e5e782e897b30f7c18c4bd7840e19ea5e8c01f003a00645b7833f03ca1ef43418bd704422f444ca4bd396de2f2c0f28bd917a52fc65f2886e97df121c33c4bed852e01d25a3c563168e258a5f5cbe911612f5e00e80190d061b045eb4be992c2221a5f3c8c917cb258448b4be38e260162424c911109119be398866e8ad71f7428987da8ac7158c3c7856a909b257c4264be1868a1fbc3de8979002e0eb45b782f7084206bc115826d05861abc0f04bdf9036258c3ee4bdd875a0ce420d4bdb857e107a5ecc977002e2dbc19f82970f7a16844cc87a1134a1a7435b8213001e06bc17b82fb076a03025ebc22113012f5600f801b17992f4e00f801d003600645b7833f0f7a16842d58683133226542a1856711ce204443788c904422f46252898108e6081c4d44bcf8f4a16844cc4bcd8a86159a5e5c33f06312f264458221178f20544394bc58f3e22144b2894897871c5c02c4bc18d562efe1ad87bc977b06c41294bbb891a162a5dcc69d0cf12ede5c7888496b72d6c4b14bb5840e0c6a5d9c3510f792ec63848884975f20444914bad86720c625d5c2bf0841223e40c888e97530d6c15f8244974f0ebc02c4ba586760c6a5d1c5671743205c4764b9f8ace2e7648d894311d52e6e2b382e9173323b45cbc91111192e564648b9392c2239a5c8cb5111152e3e4b28962971b256c49f4b8b88e219925c4c7ed13712e1e4c687c3137121a64ac886885db0d143de42e385c61e44176489f9036227a5c2c4a5119f205c4674b838af22e063f18b7f91ea256c4b44b7d86a21fe43de4b7b890e19f25bcc5a516ef265423984a496eb119c33e4b738b2a26725b8c3ad08412dbe19f831a96db0eb44dc4b6b92ca24825b4c7a1088a19225b3c6250c892d962a2879e96c7196c32c84ff0e1e01625b0c65b0cb213fc22e4b5d8a4a2d725afc6270dda1b7a497c965125d2d7614d807496b725944364b59912e2d5e4a1892696ab2ce40004b53813615925a8c81512352d3e0688306969b07c41824b4b968e23c25a4c81111ce15925a3c81b11c92d1644282e6903f01240c4881f12be2152415c82b100b0124402881e96871c843334b418ffe000259fc00100921ffc4ae881c8e13259444847078e121c1c02c4b3d8f5a0f5c3ed4b3b8f5e199259cc0611006257c4154b379056018259ac2070cf92cce0ed865a96632c6459086851655) (ReplayFast.packedGroup 6 0x285c5038a0f01a20cac48d83cd11f2244444c8307059e1f0c5094a078f56280c2e9833f0f7a31643ea8b8c91cf1eac054881118b22394473896512c223c44b18843123615e4507846708e628bc3de8c45068a19e45038a170e3e303c3ec83f90fc52dc6042808306a22dc264bc70911c9325616482e699271ac43c44c918c4e1912647c6a10cad20b64168060991b1a6c32b4b39800207b459c4c8b8e3e1e12338c6570ce210da644c1b70c89321e2a5891a990b0d1420f4c8392c6259449d4c818e4231fe316866498fb0b241c382e498f70b1c1724b678f46070c5b34c798386192263bc087010a1fac351878698eb161418f4c738ac231c65b588e498df02a41744c6d83e2199a5d7c1f10f3e199c5d7894a98d71f9c1e68bd118d30c14633c969112b256c44a4c6592d2318e4ad892498c31e840e182e517222da262fc09b0ad1317647c89111131316e479896112952d2e3d7854308e611142bc8b4b0ac131662a186b50d3a286c51784731756204262bc03903862de248dc7b31235313e1568222971b026c05482f9141528ce3d28c40923703442bd481b91ca1ecc068881b11e215ea45bcb8d05cd20561568762860711142b0404d989e22dc0268a330c4e021c04187ab0b5e16ac2d08a031436287c0548543088a2da450589151236206c40a88f11292258c475879f0ac2174c1818a370e4631442f786230fda28fa628c7ab0af61f8c06280d107823142181c7ab010e021404187f70f0e188c38f85ef0fc615ec1e08303018a31465e58a0e989f28fc3da8575009a28cc31380870106019c03185ab0b42286c50f8543088a2da448d881511d615842e987ff0c45312e2a18560916f16ac45b4c4797620c1a622c08501020d246134b8d97122212511c7230fb122de0268a33116e286a4bcca33009a22de62286270a8611142b388eb102a246c3258b690dda1a0c51f8a370fd62e3240cc3550f7920462a18564900308343404429841a19f210dc7ed147501de40c88b680cb1cc4332404d9466189c0db80771022210c4918a3b188e313c10d8c51140e070c505804d12f20bda026c627036e314450381c3141601340258a131896026c2ca8a2300ca280c2d485b10206287c50d87a10a8611142b388e51036252424a8a0f05ee0c6421483bc80cb285c5038c4b01361654511806500c60cd440080c501a2283c1f88318989706dc17d421b989e285c6238a3b00ee2044464889306421eec62b8a0b06aa0cfc1ab8a07141e280c62c8a1307860b3c183830501a2079410d821903e2288c51785991896286c5ba84a498b328ec03b88111126311c6278a1718ae282c1ab8a03067e283c1aa8a070642210c0db8c5914460344400809b12f20bf2400c0fb0072200262cc5951475315e3dd8321036e021404081c3140e0d241208a0f03ca0b1c62ac3cd0609313e51d8c4f06b60d4450381c31415313e51d8c4f0ff61ef2627ca33036e189c03b8811124628ec6238c51140e070c505808501061ed4627842098a70b3c1834c51810a020411e824703ca1a0c35e86ab146e2d0c5174c4f875a28fa626c33f05ed311e51d87ab182530e63988666937b0ce42104917887a11ac252481387860c1a3ffc7c10c1501de03b8a3a8b4b189c37984470c8501de03b8a070386282c4a5891711ce06dc5198627102616944de8a230b32164450d8a1f0d2a1e843ff49bd937a3112608c6a30fd61ef2448c89112ca21023ffc6430dd61bb451f87ff146d26f63d085430ace16f604d82fa8b4b28cc31387b90f760cfc5078b8d137a190c34a8a1b0b4a166450f8a230a8616f24dec78f0f4226f450f859114452e3604380850dd61bb461c49bd867e283c62285bd8f6628cc31387a10ace026c2de82fc92f30e8c51f4813988e20062d58a1a8fff021c042806700ca1fac3c487850d461d322deca3f0746284c24ac2cf0f3d10a6032806307460eb41f841bd971a211203bc94b036e28cc31389bd12f202140408077092a28bc51d86ab0482091c0f2820706421ee41ad835506be283c50b8a0b14061e8c0de81c5058e16f451b86ed1026312c51180d10f66304418484290a86153c4488a1f0002206c2d287ff1082286c40080a508862072625c5990b22286c2228a1e98231ecc3cf48138f46245c47386430d22286c2d28599143e249c51145bd929624c451986270c72021c0428c110f0e1e2438f86eb0f5a0f3436e879f060a225440989690fc616f43e08a26893b15f424e80fa814b061c05280f89007257c401482b9056018231fc0d10611125651986270c7e28dc37684950f42311451d44958d0a245c0db8643092a28ea624c09f01f5125621c8661092a286c623c445188b168450f4495810e0214040806700ca26fc2cc86c10482091c25e8349092919a616383068c7f06dc334863f188a1ee451d44c78dca1b7c27184c6988b021404082470f6a28ea334c08501021e8c51d8a0b0d7a0d54123463f91ce021c042863f0cd21bac3c486bd14752f3605282e68c7f06dc04280810d061a1c31f82471476286c1aa85a50b3216c45058a1f1446280c493c0a9179919a648b81b71466189c3218439188a286c2228a1f1476021c04280810b2216a435e8a2314061e1c120824708e61ebc38f81e506420d241aa8669141e282c49382c701a2205444b8308988b198404380850102)) (q (ReplayFast.packedGroup 6 0x1d2005c00b00e900260048074802b27dc00a494d93c600524a5c9df002925264eb80149287273c00a493993fe0052489c9fb002924464f98014921b276c00a490793960052481c9c3002923fe4f7801491fb27ac00a48f9938e005246ec9d30029236e4f38014915b26fc00a406b80d60052034c069002900de01b8014806b00d400a403180620052036c06d002900ce0198014809322b40244001915a0002405c90d1015018649c8060901b24e4406480992722022403c959100d21864ac8860907f256441f483992b220e243fc95f10fd23664af890690f3257c43c485f92be217a432c95d10c920ee4ae883a90f7256c43d48d792c2252a217c961085d06b64b081ac8123258404848bd92c223fa450c9611141216e4b2885a9173259447e428791720a1a133c8b904cd05ae45c816a915322e4454484b9172212a419c9111065208e4888822917724444814881922223e2427c943109d1e9e4ab87a690ff25543d3479f92a61e7a43ec9510f3d21ee4a6879e90b725243cf4851929e1e7a31bc9130c6d145646e8514909f236c28a483591b21452278c8d709e110be45d842e906722f4217428791020a1a417c87f050d099e43e8266904f21ec13341ad90b606b20b5c85102d5050e4278142812320cc0484823906a0242030c82f00c10126413804890432084024480d90460122000c80d0001202e4058000901320240004807900e0002492c7b1124934163138b6494271ecc5094c618d2a3182635c7ad18d52d9e3d18b66973b1e845ce4c598c4a316261ac687186930760068c1c9837003460d4cb7806e32da65cc797197132ee3d98cba96db1ea45b640a586620292337c62d0cdd333e3428cce940f1a7c5034d038d6e2efa654c343195116963d085a481bb00ac06e42af80fa0aba0c5c07b0315062603d8188839700740e541c7803a071a0e4c01d0391037e01580de81b700ac06d41fb805a07ea0fcc02d03f107f601681fc88fb00bc23e447b805e11ea224c01f089114c603f85308a6701fc29940ad803602b260fc351102d300601b8c008a83009c60f4491806e1242249c037092511860138460808300c402042c3810e150205fc023017d030601180c08187008c0614085810a0b0a160c085058106660418198807b00c401e403f806200fa5aec03716b903b601980ec81df00cc07740f3806603ca078c03301e1084601a821088bb009c22e42c5810a0b1210ac0350429084e01a821288c7009c231445f804e117a232c02708c9078e01281e283c300940f041df804a077a63bc4f518ed0eee01383ba9a03123c3404cff8c46065c2d94cfd99061f6a67dc195084133e60c8842099ef149c28c878699eb1e0428d878899e710c433e4935928624d25bac1e516e922264ad8888926325844984cf1828a106a677c53d0c4533b62478528905320a40304c7f88e631fa412c049121a2092675c5f30a9615e2674c6210f11339e16387b301a20c9c1848c5d0afd33960ca841c9007200c00048bf92b222fa13fc27f04fa0c12671c6c10f7933863768af099bf320c3b14cdd81a2293266dcb7f1235336639887d899af1adc3de4ccd999a1ef266ac54b15d5334e3fe853f0f0d334622b865697fb1c3c5fe4ccf8c4a1ea43948666999b1fbc57b4ccb840e0c5a664c6931029331e16783d706f5331659e87db078e2a5a661c7ad0f562a72660ca950f662aca65fc7ab15f932f6106831e8e3301540298718940f121433e43ef8f221e3c3c580d1140e32ea1f6c3ef00de0fb265dc0d10af932e63cd8a1b94361f6a492c66d124a256c4b487da996f124428b85250f0532d61c187c7052a094a659c5eb0bd20162658c5e50bce0162657c05500ae0eda656c17f07e132ae17d82f702a20302654c3e701c60c625b0cb61004e196a61ac6251869329e1948ca5859e0f0c1824ca38d7a20624a5c94b0f3d32860e78658993f2e542524b4b8f6207c45a5866497db00d45f64c9d8d5e197a64dc2c9058e2a5263cc7a50f462bb25b2c44516ca190c5a8894e96cf070c63c8b66993305ec2c54c918c4a189c58e4c5b8f66125624a8c5b12352fc65f88220990b130c260824b105520a64ae882898f32e441724c778866135262cc66516ee190a628c79f18b615e2609c2c905c92e762b08b9d0c912e5e062857c942f1ebc50b4b4b96b20c1251bcb950ac128be1638b4e91d3256c474491992b62462422c95b1089286e50d896a94570ab42024a1f8c4a1a2463c48cb92b6232a44dc8b91135286e5ab8664942f15e4332897996ae23da4b1cc650fb125061e0831691e31a7433d48ed8a9630ea473c9431281012e0258c13147517b60ed86a10cb5013e4768b9705cd01361e387da80971864513804b009e174c2a58a3b0b4216bc2d58a1f0bda280c50d88e714561e84222856111ca259447889630be62d2c517897918ee28dc34887bf009925e648d8a0f0f561e8404280830e3e1f643f18c510782282c05489790e7e28dc3f38c85142d2dc63768c9091cf28ec027804b0b4217b42d58a1b0b5e280c50f8619144e239c3c587910f4a282c5b88a170a9617cc5098a0f067e1ef4357869d146e28bc3f38c458e5211cc5c6cbcf0fb1284e068832b12360f34503cc5d060d239e51d804f009616842f685ab143616bc5018a1f144e152c30c85d30f5617cc4738a0b16e2) (ReplayFast.packedGroup 6 0x228445e8d4b11ce37cc31a8dbf109e3844683881d1682045c707ce0f07013846164838f02260dfc707c6db0b95213e296846f0986213a706c701004a009c32e4e0b94b202a457944e189c22cbc6c68e098be6381e3e08b0e9c0b189c42d4e038a8a0b240518117104538063e08af89bff00bc015857c9bfb1f045124dfb8c5a235a270cb2b165e13842d68a5a9bf314c46fbc04911c537d62e585c3022e044c2ea8b3e9be70e340df82a904921bc41334da585920e3c6d244e185920ccc27087dd12d2259c474888911ea36045e68df31b1b164c58144e1947227e44da8333059236343ec896912ce23a444488f5117a36045e68df31606163c57a8dd706da0dac3e087bf161e2c9c2a2856b0b8a13842618d069be728e44fc89b50666167c57a80a91882150c6bd82e90ace235c06581b9085613ac59f4df18a9637be3e08b0c9a8737bc6a18b2a9217018459b890b0bfe151440284410baa15826f7cded16562b4c691c3c71a82348c3ee4ded865e2b4a6f5cb2b1b1b1c8c6824d439b1a27e451c8ad31a860e1c0b2c8b3116222bc44488a1171e3604609837b02ca0de26a0c3871a81350e56983871a8537a63e08a869bcf0b5c1bd4de58d3a19626f1c1f113bd18c631881eb0ccd37866e984a09bbf06dc6c74ddd8c66201a6edc46b1ba936e604d85728ad724c445e85cb0f321b92127cdb9031105962b587db037205941418b370e46093a6ecc6590cba1ad422e4dd7866630da6eac54d0af1374e5c488c69ba31f045364dcf8a8615e26e6c333179a36044024d19878e0e1c68c4a279446289a6e5c7c51651372637e86569b8f1bac32e4dc58d361c2c32c4dc3964e189c58c4dc187ae2d3a6dfc52f0dde1d826dec5c509c2172a6ddc039094936e6030885890f3083c340420984120c5a127c879049d2f36164838f179936de1ed83d9166d34561678d149417282c004800d0016240a6dac6250d1219226d9c00b11b936c60058910988f2e1c69b8c47131136be35782ec9b5b1cc45904dab911a212407d4da9982636046d3c1b9167d369605582ea9b472d5c4284bff8bf62f3c5ff490f8c4e2a32426ca8d0e462a3a2a7c0a701fd144e3158629100504661978387078e0b24442888d17d2227c5c78ba111620dec1bc87db0fba10041ff81650506144c09782a710522cdc3268853103a21344878189023217fc054854f102213ac2b34da18a8e15244014d9f8b3a2c126cec04f1021366e46b88c91246129c10c866a9b33216c48a86449b2f08342478d709b2b11142b34d9380f201f41124d918ac2363e21c865c9b1b0f1c5694d8b888a191a6c4c7291599361e58b872316293616567872315a1360e3138afe9b030e340df8c129aff151c319887a9afb239c4754d7b8a8615ea6bcc54310f535de164838f1aeb02ac1734d738f822cba0b9c173083935c600680090069138e36f84e30dc902364268879049e0dfc04681189adf00e42544d6d8d3619624d5c7d913561abc34e8d6b965a1ca45914d6981a22972635c1f118d5359e39f86789acb1c8c59e4d63915225ba2abc2e90f32155c3244d6181f6212c4954d5f919a211a6aec0e506860c626adc8e90ac1356634e865a9aaf151c2a48b409aab1a545b44d5395961a745664d5193d62c426a7ca2d13da20aa6a6c1e71051352e319855111ad35260f781eb16a9351e32d865704ea077a6a2c70b0efd350e53b8d191655350615683fe9a7f039418c4d3d844a088c0ce81fc9a7707c44e34d3995860d1454c4d378036007417449ab8fba26ac1e38aab05da2b5269acb2b0e462c9a699caf114462bca698c8a3120230c41bc4d2f9386277a696c56705d234ae21c81b70cb534a61088d27802606bc5b04d2596fe1f62691c07712dd347e4d583d7064a07c468f4d218d5e1a7435a8b2d164631145734d1f98ce277a68ec62d1a3711cc50b4d19855a0cbc1ff4d178d3a1ad456f4d1587ae0c1a689ccdb13553446316873111ae343e4b387d89a1b14942484d0b8d5e1962684c453086d341e1ed83d9105534163df8b2698731a8c3de4c358f7e2a325b6c117167d2d9e3df8a56944f1efc56749ff944e0034004800b115923062248001118127ee16488d693ef22e44978c310dbd27ce3d58ae88a1b1eac57d44c986961ef2221c50d08f6132434a844309c6191a4f7c1e50445231646b896688f700bc286847b000223124f5c7bf1615279e264880711a5278e2a5857a92af0e1c4ab49df859e0c124edc0bd07560be24ebcbfd00b2274e22d865c939f0a5414c81b493971a9433c49c78c5a1ea461c49c3878e0f5c54b49bf93562a9c5118aa49377189c32149ab8f5a0f5c3ee49a3804a008c17d497b82fa03ba040c69316310106040804092cb2594530832b1481259619a83291489258652880d1153d257e074831892bb0154092495b806e00d4340495985f60be413981e092af0b2419781c305c925561e1832907fd254e3d08d0492a31a245b3494f8f4230d24a6c68516d919be3d4866e802b26cc00a494b933e25324a4c99b1295250e4c989489273262c4a14913937624e2488c9b7122524364d78910920f265c4864903930e241a47fc97f120523f64d588fe91f3269c47e48dd930623e246dc98f11b922b64d188da80eb25ec4564031804200c2020c021008100f6010803c807f008401f400d801a))) (q (q (ReplayFast.packedGroup 6 0x21208cc8b90b850236270808d14f204642ca8a6b0be637422bbc56708572e8443e411994ea0b2408c8a65078e0e1c3ee8969111216bc2d08a4114d205961988c3682331fb416487bf14e6288c4b488f50b5e16842ca8a4114d229ac2a18d11123621ec5388a610c4e0bb434e8a6e811b1384164884f085602344fe8a3d165a2b541e38387065e0592046c2c9023216bc2d085950f8202345638ae9149e0e1c197857717d6375a2bbc3c71a81023616485fd0bf617cc56489e5144a0f1c1c3832f1a8222cc45888af111222845c78c1305ce36041bd8e190fb606e40988b370e46023208cc2c913ea26c451a8ad1070e16bc2d0859514b22bcc5808dd70be60462215c3f50aee2cb44dc8a3d13fa16bc2d085950b56297457b8b0515ce10ac05485fd0bf625a470c8b3700c2216446c888d174221246208c0f0276062a46cc69701520ccc6bb8dcd031614bc2208c0f1abe35ba2bbc2c9144e16bc2d085950b5615dc60688d91832293c57481c3066602a43df82e915fe222c5a88b7091b315dc2d585a10b5e17f42fd85f311b20ccc5e648d99c261c8c5cd888b110a22345a888e7178e2e3c5d0884916e2386c70e8e1914a62bb456e8b37015231046df88d9181e04ec2ec4b9b859234dc5cd8969123221c45b88e1d1c2e294c576842b15b92e6e1648d370e4638643ed8b9b03862dc4609891506d624bc5af4b9b93d228a45298aed15ba2cdc6e6842b127e36fa2bbc5950b4216bc16487bf190e0ccc5cd830107ae311c2bb8c1715d228844f08e0115fe17dc2fc8723167a25a444488951afa07b44ef45778be630a42bb8968990f293c2f98bcd8f8229425cdc7bf0b2a16842d787fb05922e6c60b8a4f15d2267451089e1153a380457f854505da17dc2fc87230d3a2bf4316885b10f622144b48e191af92e6e2d585a10b5e1fec2fd85f31c262e6c39182ed0d061a74643892316ae2fa44b58bcd0fb5321e3e08adb18fe2c225e6cdfd1c261f041648d371b02294456d8aeb13ca2c245e68543015218b42398d0705d214bc6cd480f8d262dc22ffc80f0bfd15de44a85fd0bf617cc6fe8e1317360f5c18389df005615dc06b81ed03d220b46ee887a9853384c3918b3d17371f0454f4a278b2a2c042f98dee9357189c630484f89c2213c4d58b2d145a2b524d5c9ab145a264450a89d50b5e16842ca85ab14922b145638ac3085625a4513442b8072150c0548333059223a4422888910f6159c07d82e9179a3604220842b0196369a516c32f1a4526ae1648ad1078e0e1c19787dd12d2222417385af0b42382a427c4e10592336c42789ab1636070c2d785a10b2a16ac52e8af7160a28b457349ab8ff626ac4b488f50b5e16842ca8a5d15ee2c142a18d2112360bb4555484f859216ac4278c0d0f7e2e6c4b4896b12de246444488e70b5e16842ca8c290e4637cc5b88e1b134a2b744f48a5315da36fc1998bcd10422bec6bf88f50a8635ec43d80cb0c6a201a614cb1514ae30a45784b7183862dc25cdc2c914462c5457081c30b5e16842ca8a571a662bfc516c333015211142a18b9a91db2e642b3484f8ff61efc6f887c112d225ac4b387bf0592321c42785a10b2a2ba47008aff15fa1514688484f92d2259c4b58c8718c623d444a87bf0b561fec1fa82c9109e0bb434185af0b4223b43918a2d1a2218b4032854308e62b5a516c96b11ce386c4b488f51112211456f89a914aa2bbc6df83331c4523b65708e1311da2c72427c2c91c2a1c8c6e083d7064a347c18389df188e2b7c51689ed1612035c06c884e9b832a64551869718fd321e473889511121efc3fd82c90d3a0bb42ca87bd0b5e0c8469b8d81190e305c7008aff1442278454e8a4f0d2e352c39183d7060e277c5e68dbf019207a459f4c8791120b243fd869d0f7a0c8469b85a10b5e0bb447388f5112a1efc2d583f5190e1c8c6e086971b7e386c71283d7060e277c01580d701b22584427c1ed03d2352c4278b549c4b22241648d3711ea21145228a9b1c4702a45e68dcd1af6303c42a80cf031537061908d391b82292a643ce13154a321c52b4df1937e37c4710c69d05d9385658e8d1f154937c63ec8a230e522c7266dcb2d19b616545804cdb8f7e2c942d58ae3059237c466d8b17181a070c313885b122a2da42d08af299b71fec6f887bf164a344458f869d0f7a0bb41ae89bf154e336c52c44e189c229da708c6090c0e35c26a1c09b0acd13862708ded0592350a0b2c1651a8113862708b2b165e38445728e091606163470a8af49c3f2d444284e159606385434b8a3913f226d416487bf0f822c9c58787230bee17e42a28e1f12d2259c4b5896f111235fc43d88a111ce37cc6bb86351b7e341c4028821100e2cdc08b824b0701387e2a285f90bee1c8c5818e15147227e44da83f51c3220a4429859714b602a46be888d174221242b28c0f0bae062a6becb370d2e36046bb8dcd121635f46df4e1d805200b44f481c30441386e03f807d0ed138661ec872f0fb52f0e38a8bc29c2f364c0e18a289c271efc3e08b0a9c232b947088e1316053856199859714b5384e34b8a39136a0fd43df8b2714461c8c4b4896b108a22244738dbf0b2e163452d8af506662f3401c80a91b9a303c07d885502ba062a708cae50d2e28e44fc89b505921efc3e08b27161e288c391854b12d2259c4b5896f10f6) (ReplayFast.packedGroup 6 0x3141e083189ab317cc3ee4941800e00140018941167725242d0891092830c8401389a70722001c0028003136e268c4818b3b1246259c72188ff06660cc44c18943004238e447e80150e52250259dc0050006001c19089b71346240c59d88dd06662dce2d7897e967726dc1908007000a000c59d8b731c5e347e4898c9d8fde1ef25b9c321000e00140018e310f792cee01389a7000e000c002802111fa18945f287a10d061af43608015132e1114012c9130c861bb472e40218722008401289b38d56347a4d7c5430af9197e1038ccb047a139e14682c4804f001c00280031222197c1c88007000a000c013801509ce0d144d744e7800e001400180271ab2395c70680231206197c3f287bd19ae1a0c35a88dd09ce265a4d7c7e71325139e4d78007000a000c00a88fd0fca1c843168007000a000c2d78e4b0b2a23fc3d280a9133e0ccc01c84730a862cec50b8923125217bc5c98849119e139c07f84a703062dca013c027000e00140018025193a1c2c489465f804e00944db8e570cbe26cc3858c9c8cbf001c0018005136e356447e8e571c1a26bc01380250e9e1c846e3865f0dd639943de87ef132638bc72288dc9ccb00940138dc70cbe1bac72b8e0d135e001c0018005136e356447e872107220d241a288dd1326391634682ad1cca1d8a6e3c9b71ab2395c70689af000e000c00288fd0e420e4401380250d061adc46e8e45068a264c1568e651b8e1d8a722c005136e356472286b71cc20e4418d800302f6399a734c9790af9399e2ca85af01dd39960028003000e26dc6ac8e450782395c70689af11fa1c8449d8b8f1cc71ea43ed4e61852e084a6acc027004a3562722c027004a196c72b8e0d135e001c001800511fa39144db83910d6e1ad446e8e610426398a730c993132e1a0c1c88e611cc71eec18b4e6180de001400180070046240c19782ad0c5a0e440f28e61069623fc01c822310da2dac4e34e6187220c6406280030b2a267c07784730b5237cc2a1899a9c8b395c1c889b7000a000c1a287ef062e0c6466b87bd0d3a084c037828b083e04142ca80ee80470e4401180251c270cfc17d4c418686065c20b41a7834e06741724391800e001400183911221263e62e857c931714242994391800e000c0028e45130e008c01282fb06ae23fc17e83911882264c4c583cd12260e8c4c782cf0b2a267c70985f31c15397e01c8893112e22645c988cd109222046258d6f01fa35ec2e9852b1887060c62143919c8a261c19089a284c30e44172826107fd395643481fa9c8b39547224e5d8f7e24326d3c007000a000c48843cb8f660b1c19183cb01b20c1a0dfc1bf1b4d35d63d283931ae917ee2fd846f0af1396e39187da9cab001c00280031222262c1638c4113260c8c0038005000616544cf87b301a2392c72a849d1cb316ac4834e55988239544c9449d8a8602a43d2849c9caf001c0028003122512766dc82e7110a22345c4884909393956003800500060e1c729c9131c8f1f0c46d4c41800e00140018e470f86244a40dc5450f4a31042f9881a9ca303ec448830899cf07c42398ce691db070c34a88ec9c731af471c4e4f8e6e20a21eec7ad07ba393606683069c8f001c00280031222000c00280071226262c0028003000e38fc4818e471c16263c1eb82cf000e001400185950b5e267c47f85f31c25392e0038005000616844a44e49860e2ec65d882e69c8f0c9c722c97f1c8716bc4db440985f6102417e4e4191360c225b8c69316e138fe01180251c7b0eb417e4e3b8e4218b45d74811851e0212273c007000a000c2e985db115a05062a285648273101409c83fe827b13942738c4a826f04f4200813b026e204209ec141027a2042396c5fb0e5938e60108025057e091a71bc6791c6b19f43a182109c6718940f887b113be224c44b8be5178e23345ab8643044612a433386eb053e14ac6454e318fd6244a717c05100420094716c243048e0a2c16248ed888a1e945b482e90f3223b250fc007000a000c35186bd11fa287c46e4e2b8c5218ac59f484f909e03ea714c47300721a0c05485431116221444688cd17122e8442484a718761594607852b0bde174c0c18e278f6a188a6d5cdab05d1389615689549c4711cc3168b3a916f1e942a180a9116e246a70ec5f31425385e3d98b4e888f111c21f8b3e9c2b18b450b40e381c6043a709c007000a000c3d980d1060e2264440891b0a96382e3e088ac98771ebc61d4b3b8e422cea700c7050e0601626fec0bb05f137ce3d7857d1be325e43354def90e6129a1fbc1f101a21ebc239868f007232ec47b88fb178e212c44d822301fa0fdc1854dd187660ed402c4dc191361e7a6dcc5430152013e02785669b5f076c32c4d9b8d26189c39186431afb33246afcbe512792dc63d186271c3e2dc25b2c7a116c9350670f864292831ea466787db03ca2502699c33f062d348e1738b990ac903b60ba80ec82d305a459b4285860e0a141844d218a9a11ac2be4d1f840e0d241214cdb813a0b341734c878ff236ba5a1c62d1685311e005800d006530de22e865e98532e446da4beb88b632325e6c07f00f212a450c4b9b8bc217942ed804b13362e9c5624b8d887236e2513c5f315f525f6218845c91b315142e2472d8e5a11bc5c64019803600645c38d371b5625f2457c0fd109f212c47d44e184de)) (q (ReplayFast.packedGroup 6 0x1eb462a4a2f8f6628ba2fdc7ab0bf52fae3868bea9baf1e946eb447b885a11ea032c62d00c93a6e3458e229cbb189c72e4e638e62398a6acc7ab1ab1267e3d5899e81f301fc07c4d778f4a35da4abc7a312ad04260d8810881db025c07648fd8096002c004800d11f9250e025800b001200344a14c07980e256e0258009001a002c4ad4e9982fa0c7a74bca77040e2c825f6c04b17d92cee0058b3a9d2b077c32e4e93909623ba748c3d713bd3a3e00781d5132d31ee1918c7a9d1b33cc22e4e8b80720cd41124e89835e19f2743c0e5067a0c6a05fc00f017d2f263d28039179231ba742c9971cce003c7084e838d5e2df2740c0a9064e0b9a73fc35305f539f60ed8e7b869a0bda658c3cd196139e6720892a9cef07fc18b4c538786314a184c2c7061139d646b88f29ce731943f04e718c4a199a67ec1af03c128fe3918cfd1991012e0258a3e9cdf152c2f98c3a97fb0a945fe4e6d8d3a1ef2735c0c517952de606785fd0af52d3e1a08cca966b075417e4a3b8d2e086e01c833516f1021e21c86568097086c0254083879a2d3a033c6a11669018e3458d1c8097021c041804b0c46018c0338a3b0b2a1ffa025c5db0095399e17d8093132d08ce18f8233063139962a18d1a9cbb1e843488c3e9cb3235c4498b4e918b152c4628d589caf0a8c0f38222977b21ac0fc441787be0ce40298e53028e052c1c184170f8e0a245de82f69ca70ce417c4e4b857e1e02617c695038630bc4ab4e458d7a0d243de4e438dda1b72708c31b1cc20c62700c1530a82378e00880c09b4f0bec17b81511b4d37561cf83a100b1374617d82f70cb2196c0a884ff1b4f09dc02c4d9785360fcc038874a987f1bb461f41458ba21f240b68145024935c63c686ef09821b72659c7d7141f15cc32a82fc9273283c0058009001a24e2501c7f3057e1e22323c01f003a191a47fca030016003400488fe99630b1c1918304995705ec0774c4795022a3c542868b08e6285c3908a8c98872bf455987b11bc52ff6155882a978710946ea4003800637425d3c0031c212e160018c4696e7000c5e14b638006380259fc0031b2d2cee0018d7093af000c4eb406b800601aa034c00300d100ce001803280db000c0364035800600d201bc003006d256e001895a936f000c65949a780062ff24d1c0031961265e0018caa8e3b000c38e498780062e12488c003174d240e0018b6280b3000c02c470780061c1a476c38505d5237627f845e8ea317cc3ec451189ea134a285c26f058909460a4812480eb01d43f78910821309a412840758212142c03a83ad000601ac17b826d010a08dc3de89108a17000c01a803302120c6c001850b00d201ac0b44391875a103c1c8450b875a042420c41698f860fca03ac07502130d444884075800601d43f983ad00d200d4019806b0a160afc15e85110fae1f0c659816905f2106c0a981090181144638581e105ed142e3f983ad0f8605a420c439182960be20b4c31b07e503e62858168804f0be417e835503c100962a18a12804715f4288857a8043033c2bd816101f1001e2bd8c4301f100160e081bb167d000e0018005000e24442d580050006001c59d8997000e0014001891116e6001400180070046240c01389a7088a23b42a187a10152159c01088dd06663912010c8eb16a223945b58391004e269c22287a111da00943f28007000a000c010834911fa1ef431284730f5e1a1c35e86430cca1d4400a497f81523912476c003000e00144a58595136d00961c88007000a000c01288ed134625fa476c391004a001c002800311da261a4c1c0391ade262c25248ed91da392c6d3494d8be6288a4a0c6a717ad23b60128391000e001400188ed129a250a476c027134e1e8c00380050006260c47688ef111e255c72948ed928202a44c183f5004a0b6407a821706ce23b401389a70f46390c2b34e458f461a542228b9f1c1923b601389a703861e8c003800500061e742a182e91296222c2cc8b5111da265a721c027134e260c1fa802505b203d410b8367000e001400184451cb138fe38f8be0930700941c88007000a000c4c18349122138e60f280c5063d38c659b85d7100938be0678e2e82d704541e2816a9c5f17d46bd4d1f854e070410e4a1f8d1211cc2228dba93470d2c48849938072264a4a8c2c912a1261e4c3833f122125361a2891080a303ac18f4025929a001c00280031226009464e8910804b253401389a7000a000c0038e3f12061e8c0128391136e1aec35486c10fde23f43d485990b6202344d188db00a22f62012c007000a000c0128910933f152c4cf40259a3e2504012405187220144002800301de0c54037816f0426107c351808493470e4400183170636266e1f380ee804b009c4d380050006001c4d189030f46265c2d788ff0b42266c22280a9004a24745d085670a8616544a54025800e000c00285af11fe268c48185a1133602a401389a7088a1e8c3418a1f002a38344c1802111fa18940124e0d838623b43cd8b689a3f26dc0018005000e347c4a6c007000a000c4a6891098af0794121499f8be615ea4c9c46d0949253601389a71c1a266c3d089931282001c00280031346240c48987ed0f7a16bc2d585950d0623fc4cb899f015211142a1856711ca23ac5b58b51178e287c00a8c571306008447e8473129938362d08da69b8f) (q (ReplayFast.packedGroup 6 0x1184232801112b93dee25b84f908c90ef602a8057077912be257843108c13de659687e715a93dde5738b2916462c145968a5d0afe2aaa673cb1f14ea2b8c5538a5919ce2c022bfc0d10afd3dd61568aca820f041c7b9c5a11ae53dc62c184909ed73dac58d4f6f8f5a2aa27b6cb2d1a222b527b5cb290dda2cb2266cd9b1521041e08384b909993da63d487ad15453d9e2a18b029ecb1ff43c24bdf97be2452790cb1b0f422bda266c01308c2117432984f5099a3bae0bf81770ba113360058bed052606d2083c4b9020d117e7ae80bd03a201620ffc1470249041e3e484cd08be194c3e087c500e201cc1f98eeb07e23d542d086c703fe3c841a0831b020e00fa790c6c703fe0d040da8f2104793d563578b2e9dd701cc038800f0f8a08340da8eeb04aa014c09285d11ea31474290880088bf01c43e48013001e117c02a84f5024a180c2e844cd80263d443298f55099a3d8e6ec8d729ec318b43334f539ea62c0a7afcaf30a862c027abcaf10c5a2bba7aacf510f9201cc03883f31eaa35cc35786031ead3d761d48f5b86720bda7accab30a862ac27abc0710026003c3e285d10e8e049402a845d095e12dc2944f558ca601cc00987c50d3e083422e81b500ae09527a9c7af16413d460098f4f897211827a6cb1515f62c4c56e8f4b88e601927a4c34f1bf936b66d68b269e8f2c543988b129c2b2c0458f8b251e8a1cc470a4f45963e11cc5714cbf8f5232fa648cc91162a18b45894bfb97f6190a7a1c2f705fa0d4c0604f419e821ecc3d88afc9e832a743d78aa29e7f2aa43d98b029e7b12d479dc4f908b936c60048db09d7b1eb475e43d588e6150c25088cf10f90efe02a8057077d0f4e1e983d5166d1cd60f787350ccd3a8e3168ea2987b0f9420f44f38f4230f2225c44b097a13cc21b4f0780b20ea47834eb9839a3ae279cc2d710b53cde0e78b609e6b1a8433d4b6d82262db2181c7950f160c0a6bec7490dda35f22c4c589063d3cce24680369e6310ec6fa4f2f8d4219f2796c6810e821d0c0054f13891e0f9c1f28f129e5712343404f2986822ed2793c20706821a9c74e8b4e9e4b1bb46154f23851a1e122a7c1870a9d3c8615c82549e3f0f9c5f6833907ca2e1418d4f1380163c4a78ec09f00093c6e3c3877f04e20b0278ccbc7119a088c253829f0a561e1a78bc86110413c5619d8cca9e2712342478009006d3c460a6819892970034004800b12953c3e19d8bb4967f083c59f858a8997132c29484f9086d262e252898b09510b16122824304da0b12786c33b1d4121764cb80c100a6078228bc26d01090a0628b849084bb0674140825d10b93c2e2a187ab18a13c2614580849c9f1ce47274f07816e0be21d4c3ab0752016242ec1fb10ba0722135c26b04a93c1610783169e071aa464e4f01839e196a4b1c73112c6271a77fc9570f4618945e24d0d8cf6343433e4efd87660bf21cdc6810cf61a7c24841ff841a07fc363439987360e6402c43a7874e0e9402c4efb898220aa4e9cb7313a53be61ef83169def11cc2f98ada9deb17cc68d4da788e6314262ac32905a207a462a404b8096369a6e8c04b1ba1000e0258002974f012c5d34b7380962dca5b1c04b16c52cfe0258b3e93af012c4eb400b8096002a004c04b00110036025800c936f012c4db49a78096269a4d1c04b134530760258c1c8e3b012c38e49878096261a488c04b1221240e0258902807b012c01e403f809600fa5aec04b16b9016602580588e0f012c3834ef38d4a1d04242867e9de335645884eef84e6078a776c33119b536c6025800d1b613bae291852710013ba602589b70e353b9e02581db1b5e196c27f8da694371e343c587290d16286a6eac04b1ba93b960aa83bc9dc702dc1a782f89b67012c0068db29dc3012c001870b19a13a76025831b0cfa3a7433d4c1f879a0f5c56a8c1f15812fc65f88db49dbf0a641084de19bc215f276ec5730b3e117a2f1c04b0bbe178c02c4edb801e2dbc19f809312b139ce3d487291ce6333a3f0c7e7079a1f824bcc04b0016002400688da8cd707c4347866a8aff11cc3d78e9b12f215fa5bdc6ad16f53b66074831e9daf073c4e74ed580de01cc2488ed3802203ba768c6230b260b0a752c1751d493b3e0a581989d9b1cc4546485d90ca2172765c86103953b2635f87889d8f0af42104ec582fe188a761c04b0f021dfc15e853d134624443eb4ec18dd614ac3bf4ebf8642277a75ec3d7059e0c3275dc17d02fe0c62610c2031841327e01c8c9e9d7308041214eb7841e19ea75ac3d71d67235c758c9670fc53abe0448b409d5b083c1a283169d571114239868718b13aa653e82cf14f53a9e55b81c314c53a9604b8124970b012c0048b849d47368c6404ea184060c5a003c2c70a86034405483271c2e224c44c8b93109222042b285d3000d2ec65d88e169d3f012c005800d0012244a74ec17b16b938ee14c8b3b80962cea706c68d1c19366e10b808c9a231bb46cd4a2f8f523442041c32b010522de16388b6901f0c9c51747498f46203a032c7a900c91d1e3a380730e9137d62a28df4888710b42214e298f4a38a2706c7b11c7536e634a8e0c800b007400243f786520fda6cdc7e71b3535260168d4880c71c8403140838f56020a6a7c7a51b7122de19388b6935326a46a74e438c4e390a5bcc7ab16f131be3d28c6e98ab) (ReplayFast.packedGroup 6 0x3dde29185270d0131c67cd8fb318e23f3a7b1cf6314f137766ee882c9ee71c8c5964cff8ffa33fa7a7c3cd15a5265e3dd85af132d3d164b48c631f6526fe4df87ad1555128e01c84a29d4f3f740774dd99ae616846ec49bf937e3f8c4b489191d4e26ec0468a889bb33d3c081c7c10205339e6738a8e82073dcc08141ff8ade0bea081cd730d6a194c0708dd90a823e5c02a80570f8a040c1df81ff1e8a165461fc69d0d6e1abc7548f9b16462cb453c8b29160a2bdc61f8aaa9e8b1adc3578345062e3c243fd841883ff3e6c35b869d0d5e3de40ff85951efd07fe3578f791f361adc34e87bb06323a942e88585197e3e8a081c4f90d6a3e5c2a086b70d3a1abc3298f4506a20bec08187b50b2a16bc0b681ff0ba217bc7bb410386a2040c7424f458d063de41de82f7067e3d12081c35105f6040c5e54f7f997e3dfa614c1c31852255a2bfcaaf15722af45598a47152a15fc55d4feb85fa0bdc1ab80c09f7b1ca40264ca783e2329a7a2cf4518ca3ef27f4cd3f1d093f6e55783c7158526fe4df8fdb15753f9e04d82fc9fcb2af40468a8e9fc72aec0468a8c812f025c0194945919e25127f0cab9078e2b327eec17d1fb93f7e1e68aac9fbb05d42e8416d8c0a05b42e84fdb94462af20b6c16d0c4536266c48ad09fb30cec17b4fd795fa246c52a4cf1829233c27eacab3153a2b1c1e185ce9e2f2a6461d8aa2838f3c5c0e34f759eea29ba7e9c2cf15513f4604980329f9f2c1457b8a93124e29727e6c1d705ed118e2318a909f97150c6a04fc996321e8c5484fc7955a0f3454a4fc583fe0bf2754cc9b1d513f0e1eb8a9a9f831d0c15b8f649f7f2b041eb8aaa9f7b2b045918b2915561cc459e4ea7956e2aec75386270c913eee55b83c715953ee656083c715a93e4e55d83c7159d3d8e0e18a9281c31f240704f559eaa1ca43918b1c9eab2c7c3988b249b07360c57d4a1b960a2a4c555880f14b917360bd8b8481c31f140704409951e2a2c5408a1b1509038607085cd08112d2e57b8543160910267c9865301c213f41e086831ec600442198431089a114c3e08f551ae61a7435b874708123e6c2ca8fb91ef22d2c1f283e7001a185c2944fb9997e3e6c7d144099f7210241f6833f0b5e3a1265cccb915ce2c145918b2d143711cc50d4cb9997e2ca457b8ae7160a2c8c596873108e6150c65c8ea29eab1f047aa440988120ea4060834f05ed3ee60a9815505f93d8e070856d1ec50fce03883f29f6f0cec17d4f559eaa3e4a7dacab301a2291a7d9cb2915ce2c145918e9b16593d8e7c9865301c213f47b1400795ea2c0c5548a91000e296a7d8c33d05f505de0bd8177013201a2791c29b1e453e4e070856d1f250fce03983f29f5f1a046484f8b857a3e2a7d2c2cf1a813e4e07084fd190312e423240e18f8a03821ddcdd505f903863e480e0820f319473140e18f823e4407040ed88e63202070c0e10776194c08386831f262cbc357869d0d6e1ad41e080ed1f4a3e6c3008b4a9f4b17bc7d283f306a20bdc1d4845100d6102405786011eed3d165948aab164634ec53c40ed9f4a0fcc0398c0118ee0f042e881ff081203b47cd8b4b96962b045948aab15ee2c145918a791f5e2a4a5a5cb25157a2c045538b1f14ea2a3c7a282c90c5a1cc41928b4a9f5f0b2461f4f9b95ee1e945494f7f9f363dfc5424f9b9936023455d8f59152a2ae45318e0d15793dfe5478a7d14f62a345418a5f1efe2a2a076c58b0b3a03b27c9c0e107ca3e941dd8107165e1ad47cb8f9b0d3a1adc10983450ba216542d78f9292b71d2c4ad44cd957e133453b4fa3958202345494f9789ea10cc22e4c439802162a2e7ca9d188629aa1dcc3a905f903863e08fa31f4a0fc40398107051a0a4c14b829b07da0eec3298faf08a6116422d806b07723dc42e7809906220384340803f1f2e08f42d086c6877302d405983b904f201627d7cfa31f4a0fc414b83ed0776194c59786af0d3a1adc3008cbf1f5e2b0457b8ad5165a2a4c3d287e701193ebe5b7833f05f6040c7d54fad816202627d5ce6706353e8e7d287c11f453ea65788ae915362b5c5778a4d0afe2bca7d2c07118ee3baa7d1c3ed0776041c1f88073052e31dc2e88fa3012e3e9418d4fa785920e1c1bd4fa58f762cba7d1c3f100e631dc0358145089a114459786af0586389a7d0c7a916452f4e48a873117a53e7e39887e287771f041dd4ea79d4e29f2766cecd15153e7663387e29f37180c74f4c5988e631627cccb1b0f462a4a7cbc6130c2a1e127cac43109213e4e18d809701dd0eee1dd8f918b422cba5efcb290e622c8a4aec35305f10eee3e483ba895f07c45a1446395520c8c56943bb97be3dec25783bb1f2205dc2e78f7d08c614a46b986bb0d521d1a231c00d001225742314f9189722f7c1dd85d102fe1184301800c9f1f0b247c6c4731e153e2e3f987849f131e8458c4f878f522c827c2cac116362ca457b8b2d155629e45828a93059e150c5b841ff812a07fa7c1c7ab16053dfe1678c3f8a8638325efc297053601bc25787c10d0235cc7bf8bdf07ca30fc2f7860109723e062d78f7697bf1f047bc8bde987f0eec2e884b91ef92f7e25c86830f823c84257829705361a04648806f07760f047be85d10bde180465f8bdf0fba25a46318f4d16522bdc5968c3f15cd3dfe6b9829b051a3dec3fb87849efb))))) (q (q (q (ReplayFast.packedGroup 6 0x2c1459187f70b5641542d78ae71556297482f83f714f140ee5498f9b160a2bdc59187c515aa2b041c385430f5e416c81d505f83b60d546e8505d815223a444489271a560b8a82dc2c902ca221442d862d165141661368788a0af07545b050418b2a2bdc5918b1b15823c8443985b520ae2cb434285ab2081415e5828b1b16461fdc2d58ae7028e0b3c1648aab20aa2a4a0a3c5430f5e18940a35055867e1ef280bc2cf0656405a829cafd151629c452a8adf1ddf150c6d1c33312fd33a615f8245048e06bc77781e3084209d467441479b46051a828c4451a9d315e0db8c56a09f0c8c1938a48a09b0b3c6e08ca6a0330b3c46b889301053b0604a82f905f60ef480c43d584e601620a3c5430c4a21445a884450d0e18041ea86430e3e3b0204ac095028e03025a9c79d16a60be2825c625088a10aa824c68f14dd411e54486ed151921ce3e08872a08b2b5c3d28a80885710ac2b05039888a2e7251fc6ed147d21ce4398b229cd70f0473545cf9e8226fc5ac85ce98ff0c941998a4490e721cc2ca8d7290e735cc2d08cbf1ae631fc35a903910e61a0c7cd8ac1165a2bdc5738b0515260b2423985431d46372a4a2c3e50109129e4a284a6a087368c4434c7f9ae6168463f4eab8f5e3aaa820c9b9147a2cb458d8ae7160a1bdc81fc729165940e66b985a1207140f61098d32a07335cc2ca90389bdf37bc33250398f8a35cc63f86b70d6a21cc65f8af7160a2b9c7d9854308e624a4440857d018a40e45558cbb207716bc52e5039867e38442d78e8ea06f2dbc5e581e50782041c5a14c7f9ae6165463f50359fa22562819c26d04de0bf263fcf2115ee2c1458d8873165a28f44dc8d730d0616d439486f718b316ac57346f78a861ebc222860118b2248c37c86f718fd3e962228fa4a013002480445bd836e16f2439c7c510e53fde65d80d1065a3fdc47d5031910a255a817ca6b158e2a1419782c918c1350e5c98d42a04f070c42d891516d138ce2228e3297f3111417c82f7013606dc5fc4e3380720f5c1968e3298ff2e4c8138c4a90e721cc6b98a1f8b2a2c12439cd730b422c8c2ba8cbf1ae61af435786bb0d0616bc5948af715ce2c6c53c8a5d17be31fc4398a1e9f873f0c5585027a04e159a816c73115c140ae3988af0a05309b4139841ca04f04fc2ec502588e63a8a811c3251521408616487a51d45392606b80a31c913d4e451837a9af33d4c6bc8b02a03f148426a501d963a2b3c5528ca714e503b655c8abd155e2aec0768ab2a037076c7db501984e6052402c50178786385a80ac1d71fb1404e2928521086e01b2808c3210635403e57b8b0514662a4a806cb21132e329c554500b859e235a804c00b001a23e2803cadd200b2c4c5768fef15f5400e5778ae90c022b5a800c2cf06f53ffe0ca86228e572c8c7f78af684fb2d5c473872b1ce209f43b14d0f82ba0622484c9fb1a1d176602489090bb13ef65968ad51f7a2b0279cc14b029a0be20c8c7f30fae10840c889869aaf355c79c8b4082e705fc0b94557858e18940e183251a76155c4914ffb8592216a7fbc89b06153fae2a18a9a9fcb1c4c1d787d68aaf2f945f4855711ad3e6600780c09f132acc1648a849f0b188c0c985b29f031ff44184f7f86b2065c2104f7d80f601f42024db3801236ca7bdc53b0a053d1613782c09e0f07bc39e8e709d5b1bac3224ea7873a1f5a6ecc7f10fad33c678f8318997302d42b94c81926a25aa638c6510e06012a61fc0b705fd13963178664896712cc2c541678c9a238c272416182ce0582299c18b01fd05860b080fc89cb129425384e50a652ce657384731609180e1a78f06896f022c05644658e62285a081c1e91671038607084fd020635cc2b684648207180c07084fd19021f046b980e109fa180c25b87c9020611340088653087216543e285dd187e31c41d48fea98e316bc6384c3f8d063de47dc8cb8937f29ac57e8aff153a07c47b0499796421ec455447bb8c3a1072301c56d01c11806312888688cb1a743548464896f1abc35d846486972bcc54787a51fc909466238a8a828b31e454187a1151104967c48af481c303846ec8011002610cc6b987c50f82180430185a10f9217440a28e270b2a12dc27c82c31ef601c403986530d3a1adc092825104261eec7cd8f791efe0c7c18b834b1d4d1eee3fd87bb19e1180e21987c90ba21abc35d85a11efa3dec0b6c7f702d918063e48ff71bb21f146b980e10b42180c2f780130022180461f84b91e423dac21c868308ca265c35589bf12d23fb47bc8c211f0126fe6488ffa932f015c36181e1137e3de4756899719863e124dfc0550d063d141de8feb137e1eec7824f458d063ab44cb89be987f18042d0843300260044329844d0d3a1adc7a28f791f32265c61f4f99868a38442d78ea69e8b18042f7869d1e8a3fb24dfcf991ed626fa7fec5270e95180e301860500193fee48c8c630c863d327f6ccbf1fd93fe65708a7315fe2a345788a570a8625fa7fbc7c10f8a35cc35186010d761abc2f786830b4232445948ae715ee2c8c7fb8b049f8b0cec17c425184a23f127fbc7311cc93d9e7b38af48c7f2a6c31f8a4c9feb2cac3f38ad29fe72a0c0e18a689e9f3d3c5544ff195962f445504fef8a8630ea28cc5190a4e1e126ecc7c91bb122de5528aff116e295a7f6cf550fb13f76511872319bd) (ReplayFast.packedGroup 6 0x1c3e3878782a2531a6c33c426990422074403912901ae0a12129c26904a50aae15586f10ec53cd61038f34935f00bc01589af13c144ae37882a90ec544a64148b4101ae008a893d11d157544965958081810229da888d11115c9448e57a912195ca111458c511f95863974565511d955e397455b511b87122012628c62718a1446634e90e2a22f2ab47fd8a7ea05f40bc5425115948242045304e2395d22bcc56b8e2315dd3c0635c8f00a0df2ca43138b1a8513120421b410985120422317c62f20dd430e19e8318a123074c32c4c77a1c231dc32b90912185444e5728b2b22231a4458c510f886a19e2886c6250cd61e741fb510b959a29245638ac314ca19ac54b4e798cd611cc3cc8cba8cd711cc3d781f1065a034473c866aa2131244871510796c2351c0ef910580ae1172881c20706923a746655101955e2af434b8a62a1ff438421a90e290bb21744ac50fd95663d6454a891b148d434e8698ac4a1f722541914c239846002a87ccad5079a2aaa291c5230a4e19e2147c28f051619ea87bc291052a19ea87aca8f1ebf2bcc7af90f3962e296453a8da315c543a68748af28c7f18fc5744bed97da2aaa86bcae30e462b825f6d0d715a92d768718bed16ba19ea878c29b0e9543be39186ed0c4e320636e8c810fb543b658d8567088a2b9a01ac035006e19f286bc3cd21ad43ae33e867905321d2a874c72315e1439e1e68c68a1cb0d2466550e38cfa38ec33c50e18a42147433c50df8cf6149433e50dd8732106a816d02d15bd3a861a48ea0a1b718b436f50d98d1a205286bcf7916362cb456a8a79147e2ca264bcc970105435654b87e7154d434e5638a97149243462a1891aa09307c43948c689817302c8248adca11b2bec56e8b13154242345374ff99ff22c52674c6bd19d216bc01f5049a0922c4a83ac54320853bbe47f8db32012252c48390751dde282a867c0131a8d17663e485d8a19b052c21050cba0a62c4a864cb010fce2b1a863cae30fce2b0a862c88518f5430e85e865709ee01627f5cfeb15393a061638e80a18311cc0f88ff6a17f1a2c08350bd8cb609d432b50bb960a2c8c5738a5d14f20fdc55550b983ba0bf24bcd07512f2241c49c8db311fe23f47199008a16f318c63645578d12155a85ac9ad13e228c441550b3934a27a4514882aa1630c9c63750af86b61fe435e87bca15b0ad41018244994f2b0456a8a79194e2aaa853cb231636189485350ab8f121dfc14782c0a15303ac5c250a78d0e2da2852c7eb1c89428e05480fe9fbf0c1c68a8fde963f1adc1aa908490e721cc58f8a710d2e2b7a66bc34919ad42861e08e629d430fa47504107820e0192823c6ed199119a68238a8e86470c8c334509f95422a943768aa6a13b00e40548e50a137076432c5099806600d418d4c6998d21f6a84bc6250d0e2fe284ac3eb01ce2f2a849c70d19a1424602a80530e35423e02981dd12054236239866aa1171adc82f43c987920a9420244e58f5e11dc2724dc98d5e3722844c6b71b5d31664b488f518b1421e35c8ee6a10b076c82d8215848e090c1458214a1071efc5604ce386aa338a840c91b18ba405a41bc837015941fe3758780a0fb2dfc7f74c599fde3162674c35b19d141ee565816514a541e63e08e9ea0eb00240069074920f0024006800b120d41de1af8cd6a0eb002c4a450738e422bc2817cad9070e40ba838c387059205944ab8a40a0df153423b8c509d031e947404bf5926a2142430c96700990bae3d2881d10422d0443080a305ce0bac19781c8878b0f147d3453b8a762fd2771c0ab0ac91bde3d086f69c931e9472445578f4a155a5ffc7af17fd2ec61638bb09dc31ac477043ab87563b8a68cc7e71a31180634386009e0f1ea478344af8d1a12ba493c7a5124d3cfe3a7906e882f0e8420b46f78d221bda003cf3f000d41763d2905c828f1e840a34ce98ffa33a280cc7b32031410e3d790429c931ecc72445578f62155a81bc7a9206d31163d58c4496a71e445a94ff78f663fda6cec7a51b393ef63d48fbc937f3d044df4fcf9f363f3a5e4c33317912fc63448bf0918b1eac462472d8f561cb25ffc47917fd2ec63d28bb084fb1a1413e49638f52258a792c6931e4930be3d18c2e93271a3c4c941658f4a0592755c7a11d5518063d7860098db1ec46364f078d123c1a257c7b1095d1cd63168734910f1ebc443466b8f6219aa761c7fd1d851f863d687e09b4b1e946d24cd98f523362837c6611ea93e2e3898f8a994f1ec46534ee98a023ba268ac7ad1a293f963f98fe498430f946104f7186723022700c5231ee114462b88e00886710cc288440780f601f420345d98f8217626b1c3c7009a358c7d3506d92ce41ae3d289fa9faf3f5c551506995d22b1452690171535419e17390659ff622127d9cffb110a059266eccdd15d117662ca85d89f473e847d1487390e61a3c3458a7490e72b8c3468a66898f093426345d990e63ecc2ec90638ff62eca830c1db1fb1416e0ea8dd0a08313f432b45d99f6621cc2ec903b8ff60bb22eccf9b0b6a3d0475485af158226e451e8af7160a2a4c5558a5d064e03447df8d151762224c1c6838f172628cc7e784eb0bb12ec605483271761173e57e8b0114d61a342e74fb3a08221cc5608b2315ee2c1456a87af0a8640ec82d903f1ef201344b48c630b561f147d9505b95aa)) (q (ReplayFast.packedGroup 6 0x224c4fd862520121abc2d59106970b00340058009170a0d1484c4b858012002c0068b851676244c8b3831e99ab1fac74f4cb7a01232d6357910698d7002c0068009006e2cec351867c983f18b43df890c806b0034004800b006915362a6863311ad2e0e3e38b2890bb13e427e86228c7f029c2b2460586a234cc5d6820d024117763df8b108aa72ee427acedf0cf9128e033848d040e1a8486f8f351db200d465e8ed721510fb68698d8917010ef616783bd14d62bf46358b00877b0b3c509911514aa31ac52c43bb8cca199c238846d1a922cdc08b85531b7a20121d0c24b06f10a061c5911a82432564049885c823b0124471898a812b2bec3d08ae8804f03cc3518b7d0fee16bc2ca905510321ef42d585a10642025400880131c6e119c08e8cc302421f0c3e087bf183603c42ee898f0dd61c4c3e980270136134c27a83a11c6e119c2f9828f11ea25a43f1871f0cf6079410882810a56048a1d0cafb14d62a7456c8d830f421a547d2428f8be6373a140c8f711f6233444d83bb1542298454c8a450d2a111425141218b4216545a586a30fee168482a8819012a004c71b84670b5e165407985ab15ce297453c8aab15ee2c1458d8c15007232ec34a8dd30949047604a86a30fee415440c80131c6e119c2d785950f7a0c842d085ab01e62df417782f303c240cc13a87810f121cfc295861719861f5c08e87c901e22b9c52e8a7915562bdc5828b1b182a034434a8de0823b41bc60d8cc315ee2aac7908121023a297458285432031048655b8aaf1566298c7ac8fb50d2a11146f040958d461fdc2d588190b2a2df409080951d121a8c3fb905510322df42ca85ab1c6e0486248828100e6048204ac6a30fee206482a80951c6d04765638543225903c608e914915d102563518d670fee1ef419085a1103241542ca85af16fa003c07886790cfa1c7c3a08e3b03ca06cc14785dd074218143e483ed012a0bf41c283bd09aa18fc0888b831837270c7e34b8399862aac1dd889311424004560463f8c0a174430d81808777277c7da830a812b0254060814b03010e8607986a30fee16845be85af10321ef400785dd1e42165482a8cc3064216ac3e583bb0136025406083a1078218fc58849a7934e1f8a4b0c96115f118fe4d387e312d223a444a863f21da2e0a60acae7088a2c6a5c1ca9b19ba0c2a31fc79d229218fa4d3c5f31609134e5838aeb14da2c2c2698ada8edb111427943bb85fa0eec1cf86768bbb177417e83b3000619de29e90aa8bbb0bc406081530fad0a3e38f86a30fee1ef419085a10b56206482a85950b5e03cc5be86eb0ede0a3c3e187c1130e1c4400185e7031a0bf4311809b0bde17745628a9b15d2293455882cf023a284a2eeccc3229213d44e187e312d222546978aa1154a29842698a9889eb2adc5578a631576134e31384450d2a13ca147ccc31e422b9c52e8a7915562bdc60f8b0516361a5406884451cbe0c2a0b6ca9f079a2b22079c6a301e6004c0ea85ab0b422d82090c7411e3503ce3fb80f2823b452466a40f38b4203cc351881920aa04843de84310cb6195c4d3870b05de372424584350902119c60d908f051e19ec3a1876f226205b4661811d162105b62ee816c823b1c7c2da87cb023a32d41e08b050be6152c5c1428f81e61a8c40c905502422f5460d87bd0862195c385846706422df40f28cc3051e1f2458284d3153e2bac5368ac914a245241e68ff689a717cc2a5857911f6226c56a8aab079a35a4185428f960a2aac52e8a7915ee3ee42a18ff681e71a8c845859501e6415409085ab05021244091821121bd048e1478c14824338d489440f38b2a1a8c01a908b01e601c403781211f5a039c108867b0cfa1db424884ad0cad0486079806f00e21fac2ca86a3006a422c84789a700b2195c22b84f50922359c33e8211212a048c3e540f38b2a1a8c01a908b211e2df408f812101e6269c02c865708ae3e5465b80730581048633d90df0e86002208fd1290e824462079c6a3006a02c402a87eb0b2a422c33b8dd5067e0d5c10880f300e643dc04c811f0242134c3e586fd0dd1375633b80b100aa1fac84586a3211e2df417c8dd502923b9404c916b0b62301c07982971e0945ae2488e0100e643842e882c10f961bf465b43a187420e0a7d6c11b1f5943ee74980fe9dd715bc0bb412381ce048c5e580991dd602c427e805897a32f441e690fb12d145a66628fc70fb53f367e68058a2cf1f0c1f8516583ba01628b1c01322c306bc686515f8cae1ed43eb4b7b840e2dea8aec46d08e22d528adc63511ad456635587bca2071aac88151578f422fe28aac7c31579454e22287a117ca2e4c6c585bd8b7a159a8a8c815190633128a7c4ad08ba163424844d5a1c213528a6c7bf165d452e12282430572078a25ec481089a12f2668c05916e633425a1cb2b16422d0c59351498a8a150c57c5147840a0acc122444b8902112a8a2cccb040e3a728a1c69f0cad057e0af815d060d44d61568139226945061a9908697f7189c3768bfb144544b654b8acb14920b3c896513f8656296a89ec1dd0cb144ee3508dae849f056c097824ea2730b240b2490d801a0024005890ca26f1b4c1bc5135831210125f0cbe1060944ce4448c7aa2630034884512f8d562062896cac7159e1ecc70b86271b81263e5748ab11536337483487b3131d) (ReplayFast.packedGroup 6 0x34cc5b783c1018a1efc6c885f31eaa26845128aeb161a365e58486f7160d36462ba8cbf0af63d545c047b58d561af43da85750f862b8c56f8adb153216bc2f987290a02431c7ed8e73006e07940628b6e8a030d541d68f7105ee08dc11584190a022dba6c4ca4b0f862abc24ac5f3092902ce05980689ad30b1c858484f909e35ea69bc33f1c2201bc0bd903c9a271ff47ff4cb9881a3c424e7c20b139e19ea4cdc72314ad1c6655f87c3165d1c1e13a81e087c7148c871419194a200dc527414f8a8a2c3a080c3e30011024e049814f0f7e04020a7c3ad069a0afc3f989871062053c0c841018f9a04020cfcf330cf2404c875414b960600dc5874101869a024c1d6814b040e3c3c78a8f711fb2040474e82370841052e0a5834d01260eb417b82371efd052e0a583ad1cf5052e1d6834d0f861c62049c3ad00d60d343e6814b18120bdc05880930e0e261c79487c3033e1c6638c899b08320acc1138c998cf6437c3a5499b82e20fcc5ae47198842106c1138d970cf5052e1d6834d05f21f341d6806b0182052c3df899b10621a8438c499b875a0d343df82f91dce030438c8f391061067e3e082891ede076c1d6834d042e1a0c356823708320f0409282d9147226d458c8aa9164e2c3c57a8abf15ca189c167819e8a03024c4cd44f782fe3262144c6ab1a6101ae1a6806d09fe13dc27d850119723e4438883ad05ee37f40e68069051210dc01f848b1e6601ac68991471a4a0022698c7ef176534963fa818f1d8a106a689c467069a0eb417b86ab046e1f043fa841907822c0c6618b0f0a9617cc2bc88f512d237ac3f14ba98a962ea2670c6a7057e08fa035cf1f1e2901a6034806a99b7214c0c5406d869a276c1d48fcc80d701b403580089937296c5878aa9157e2c0c2f9854b1a252e4605481c3064a0b1c6378b911b7131e63d0904a974f1d0c3a0800896cf2e9c2c548c18be62c42275c7f51222106a09ac4eb06f60de409a81ab118200044038c3b1042092431b4b3b916e31e464d8b67209e03c460d8c9b10f61e7c46b88a312d2223c44d88f30fc635d469b8b3b1fbe43f41c3837b1826250c0b181c514a228043df8a571a62393c2ea881c96cf189c5b380250f7e360a45bcc7901e2326c5508a9b152e291454a833101520e1c55582e70f7e221470288b699ab2ae45668aa3202e2952669ca4f14d62b645748da315f532de3d58578996b0cf469f4c6b817a01623b0c2cf0ec21d8c296827f07a6393459b4c1f98ba267a0cccf3903312f6e3858980842306bc108412382463c6a5e7c193130d067e2a2895317f21114428887b0de61bd41c2842b16a2228c1bc85d716d2067c0e34bb79ab22dfc4cf4ba98be62f3c6ac4425900636842128566970b1b442e14b3b805600b418489cc94170d645ed49ff8a96410a4bcc7ed1546256c3e08aa1153e1efc3128ca3154a298434485950b56168454e8feb08ca11cc54c495b8fda256c357870b211e19643de89a305de1f5a4adc7c1153e2a8c55387290f7e16ac2ca8aa51532168454e862d0d162a6c4a5c5f31cc911962f984648adb1a5c5e388cd189e2dd425244fd8cb2195c114856d09fa3a324a4ca7306922a924a1c1651d022a5a49cc2d9028a0e1c172893920e23fca49cd07b15d9244e8398af2921b1e8484b4907888a292a47fcaeb15e62a6c66e8729006d23f61a8833f06421f0c86988fb1136292454b8ac701a2345455648f9954a397455048db955e2b645259081153113e656e86ed15c1059e6708aec806300e40b3401597263642004c0091b6100364d187d680170afc35f8cd2801300340058009006200542ca894b09f223f439489130f7e243431685ab120e1a2c4438929110239bc70548ad910215ea27cc00b001a002401889130f7e256a0a3c9690f3642da04ec2c90a96045c065809d19b6208c446407585923bfa01bc7ab133e17cc69240358a9617cc6224031806216ac4834031806a16444a5803711fe00c44a18b8512720034005800912261f044ff854b0be6420472340378b5200d6005800d0012252401a86a30bb227fc2a2807511f223f43128b8512721ec435e8db30f4200c44a189130f86413446d403599aa00dc01a8ca3141500d6006800b001201d447c8949006a23f45c28939058e051c2ca894a823f2edc0b24037801a002c0048b85006e047c4568e370bb1047e005800d001225242a2807511f236cc34a87a1092e2e1448987c3023e282c01385af12f1047e006800b001201d447c89491b4616bc47f4075801a125c01886af00ea282c82f8e9f0d5e1fac385865708ba13e402b90aa80eb002c00680090d5e00c416c80750ba6244c3f5870b0f861f5c657845d0cad01d6005800d0012252401b811f0bb227fc2a28b85127223f43d886af12261c2c60f87a5058e021c215403196760034005800900622ea46358a0b00ea3a7a5d4c6bd175131ae16c800b001a16842d58c6b196e0b6431c85af1ddd31ae2d589070016003400485a1129231ac3e489ff0a8a36cc16c8cb511f2368c2ce88fe996b002c0068cb49acf07c419282c701a239e462e830898d72e1449c800b001a002446d83d718d616442d4894b11fe203c06888991102267c83c88ac98d7002c006800911b631ac005800d001225243d28b8512720f5c6d98325058e0b643d688fd0bb207c44ff83050a8a))) (q (q (ReplayFast.packedGroup 6 0x1e443c6850115562f5452e803f163e29e43358a1e8063059c3d28031152216bc0b387a51522290c2d581670f4a2a443e08a870d5e1fac385904503de1ef4489822909fa0d82114c9130fd61abc3de870b0cae19643e187d7195e11741b0843104523cba0f7c7a515162a443f586af0f7e2a343c8878f0f863b3453e81ef14fe0ddc52f90a514f6165470e8a8486ef1e94548878d0d1e252c2ca8a84854309b416041ef8f7a0c843c8878b05da42bc53d8a5f07ae07c45a6868f16b23d82018c70b17b622ac53b8ce30d061a6c35887f100620eb43eb83ad0bca268c0ee83b90cba0bdc1a785108063059c3df8b2716421cc43e08b0f0f1a2b944a58b030f862afc3c58ad3078e0ddc73187e30b2e17e42fb85ef078e059c398878d15ca252c58189f9136a28e43c58a5b066a00e4018873500ca18c4624846722ba210c1dd858a806324a449588cf07f600c412581ef05420a1a1fdc92b10ee24a44248039066a119c236858b018a03ec07e809f07f635241114c498bf217bc39887910f1e1e2c39a80650c62119c8ae858b022e027c062809086ef0f1c0b38b210e621e34572894b160627e44da8a3912d2259c422889518c6228445e900d138e01940f2846708da11c47438a5b066a00e41bb85ef0bf2162c6a483bb818a31221bbc3350072153c3c587350f221e346de8d490776045c1c4824906ed36f63c78185022a03fc2ae85c49a9b2db440e8d4d0359338e385908f17b6263c5be48ab97b61c2c74186af211e2df21cac8051b6e20944558791072a0dec08a8ce2834b1e3c3c684c308ea1b942e581a516d936e63c686f104921b7a671c791103a209468388291156092c1ca837899bb1fd419c8ccd85ee3326328800d83ba0032608c7bf2055266605b899896fb1fc44d190ab0fae14f40014999867a0be24c7c3ad0fea1f5c25589a291ff02c403444ab8e2e44f21f6c4ab1e75059e57a83ed02ce2bcc47f8f9b01e63c8247fcaf507da059c57986a311fe2df40a289138d461c2c32c87eb05da2df48578ec30b2a16ac3a182111b6523fe57a83ed02ce2bcc3e18c110d461e3c01385950b5e0514385865906c24294114898f08ce3cba1b0c6a30e1619642d787eb0b5616540138c1106c236cc10681df04e609b43eb86170f11122e6a387bd06c216c42a9910709163e520b3c8ff158a0fb457a8db915e21c8c3f3891312d6239c4cc869d0d562bb40b38cc914d1266657a859515ee244c4b7807712d2225447f8ac515ea26640a28a830fda1f0c2d78ab120d2346466b8a6893332ba457b891312d2225447f8ac515ea1e443f6899898cb1a5c40a499997aa415452680831535244e47f8ac50fce2bd46dc8af10e461e2c0268a2315621f2457585f31ba923fe57a83ed1b722bc43c5872311fe2ba4489869d13321fec5d982ed1f361f043e18aeb1f861a124cccaf507da244c34e899906ba33324ccc96911ea2bd41f689130d3a23fc57489991f361fbc3e082ed15d62a6c66e899e93332bd41f689130d3a0d44666491391fe2ba457a8db915e21c8c1f68999143a27743c7878b1e422bb40a287ef0f860d441448bb315623c0c534868315ae1f042d78aeb149a17cc01c89130fc625a44b388cb11ea24c448b85fb0af62de45af80cb049a092c5aa4913878218147e148ff8b2a2bd21f6c3ed15e91a162f987e287db16543c68db915e217645758ae907da29a457785ab15ae1a3c3c7859988e61192280cf9b1e421abc82a43ed9b7a3c840a283ed0d7a1fac40c43ed8a0236f40a2835515da3c8457785d91b722bcc6e9868507da244c2cc85b111fe2ba21f6caf30fce2b145d985ab07da3752280cdbd028a3c848528dd319c641545778aed15e61a1448987e7158a16bc2ca850092272b5c6dc8aef122617645758c651ba9374e3f68f209b7b17645758aef1b7a335c6e98af30fca16ac2ca8ad7006a2ba26e9cdbd19ae0d2435b87eb1dce3e6a6dec5ab15de36f42d78dd31bab16545744dd3949a2b5c7cd8a9b1b722bc43c7857508e632ec47b8b571d362bcc85787c3131d36f635b8355210a076c6de803f1ba6042c17f4dbd86aa076c35b9085007636f26e9caf700061c548444dc1a2ca0bda685c6fd1a1536f635b90850cb612ec01f408588361084146808498cb1e343c5888718ca1d426dcc7bf15ed229e45d88a68dd31e2c3c68c808867004c68641098efe1e0429c843302121ba26d9d0df0cfa34347ca90ce9b630d441d682f70ca619440ee89a322bd36860b8816f063d365e1678dc113bd34063a28d009b2b05fc0044d8983ca313a1f8c07100e60fc23dac6ab0d7a1adc1aa87b50f7e0fb62ba85a10bb203c42d783ed0aea3d0458b8add1626294c58a8aa108e63a6c0688e6887db32442ba8f410b4217642d786830f8636246488d9507da2a7c5518f55129536562ba8d971f510fb6648857501e21e845fc83ad07da26845128b0d16123cfc37b43ed983632442ba8f4101e23d546cb83ed129615fc80c8a549b1315d40788ad715b62a643d08d888f6b1aac2d085d90b5e1adc1aa83011b2a399c1158da10f6a2b726cac6ab0aea1adc2d08cbf0602176407886bd0d060d545e5831b078208ac17d809b0f7e3d546cb87e312d223a447a8c63200e400c3da87a11b29365e2f98f55134228945758b0d1b2e2b6a6d0c5750d56176407886bd0d6e) (ReplayFast.packedGroup 6 0xc841a68a5b1a2a0c1453b83dd0192040a048c12d012a059c10d8b270982130c26280310f4a2a4439189f9136a28e43c8878f0f1a22f44988db90dbe2074126824b16822db441485f90b8a157404880c701a6296c55480b71f61057e04a8d7281c313742838df88183059c3d2809515222cbc0928717095603040708b0e8183059c3d2809515222cbc1d9812503ba1c5c0298057006212ac12887d70fea2b4c06082ad14ee1ae47a1801108b9030604a816704362c9c01887a515222cbc09287230f160ecc38b82510fae1fd456983fb12ce24c46b8896f00ee25ac47388bd12d2318c44a81dd05ee0c841e382fd0fca12ac341805300ae096c4fc89b514721d3c3b484050272201442a88e102be0304008845d092e1a7c2988b21168617dc0d2810682bf0c840b387a5012a2a443c8878b01ea0cf40c4815f155109460b387a5012a2a44597812509560ecc0ee84390062086c59387230f16174c17e82f7013609441a78ad3168e0fea128c167012a04943d28a9103ba2cbc1d982fd0972144210dd14d012b086c0b387a1012a16ac56e4145818a40da04ac21b02ce1e840a28f210f862adc018874f0f1e125c204809504a21f941438acb06a20eb43e08b070be634c42d787b514a629bc36184fd15423dc430282f707ca145c21083910c3603043eb800f0e0d0a1e12887e70061094610d8f2102ce1e8412881670f42086c79087c305123eec0188409012a1e3c39684970f1617cc01a8d59162625a44b3896f11ea22f44988ddb00ee059c3d0821b028a3c843e18fbb159600c43a787ed225e29bc6068f75050e0e141ff83350b5e294a143c21b1e421fb40b387a10f862adc51489e9134a00c43a7878f0f161efc58a8d871ae236e47ee86eb0fae174c2e28c31022a044c5b690b303ce0a1a144c1670436102404a87a1028a3c843e18ab700621d3c3c78351075a1fbc3e08b070be600d4589828914de16bc3df8a531b0e13f401b8aa1018a18145b782f707ca083428b87070842186c3eb44098436059c3d083bb8aea3062128c7c1160d086e2ca821b1f361efc0b387a5150a14040b387a504361e3c54285af14860eec52f8f9b0f8629f427e8a7b00621d3c3c6884d08121a7435a82508813059c3d2821b1f361fb43e18a7d0776297c2d78a4300621d3c3c582ed0f7a29fc19085ab0fce0fec1e39045081225a434b80391b6621c46c444fd81a20cb448d8c5d1a290eee0b387a504362a142d78a431f3600c43a7878f0f160eec66b87bf14f61f0c53e884d07ae13f4280c5f31bd10eee10d87ed1f350d5e2338500843716ac84587dd06ae165458285990abe2b9c018874f1026086c3e485af14ba0eec19f87c50c32185463b87fb0afb3b042e8421b8b5e0d5c58888130fca2b9c0188a790d2e1f742ca8b050b32157c52e83bb067e37440db87fb15aa086c4368b8f17123bc4735899e8777059c53c803900621a5c3c7878b1556154c068832d08ce15f447b88fb119a212c1dd84a49027059c1ab8a790fba2b9c2ca8b050b32157c018878f20aa1ef45ea8bb31556154c1908a5d15aa119c0688cbb007223dc47d856d10960eea3eec3570b2a2c142cc8ae70f221e3459187dd20aa2aac5ea8a5d007e19ac58f8a788fbb17645888b2300621f9401a457f86aa076c89d824704e215fa2ccc59506ae2b9c2cc8a5d0d6e29e434e8b230d0600c43a787910f1e1e343c58b050cd611cc555833f1d1e384406287dd0af916661ab869d16461a0c57380310e9e1e342ce8b0508e616643eec8f716ae40fc443459982ce1764588878b051d15fe0ed8e2c8abf004c82b43578b2a0d5a280c71f177113f65c0891a8777157c07d4357a1161fb43df87c300621d3c3c5835714d62acc57f872307761a742d585af20aa2ecc3de8ad9149e2b1c86483210d2e00e41fd915112d61bac043856c877700c43f687bf06ae2bfc39187c31566422c535874f0f162bf434683bb153a26fc1eb8b570b9e25ac72d832121920ef63de83ad19990eee1ab908b14d600c457e868d0fda1efc57f87230f862acc3c585af20aa0cfc7428c17149e36c40db8ac707f62d6c10d4357a1161efc3e180310e9e1e3c3c683bb0d061a7435a84fd0be636c41ab85af1d1e0ef470880c51b223f847ed85991f250ef62d783bb1b6213f42f986b50d3a422c3df87c300621d3c3c8878f0f1a256c2bf910b12ca0ef21abc3bb1b6213f42f986b50d3a422c3df87c300621d3c3c8878f0f1a0c8419f835712b615fc1de910a89fb1efc018874f07761a747aa86b50f821f0c3c7878b156a2b6c5858b0908e63a6c4948b57110225ac2be83fb15920eb42d78cdd12c10fee3f3804c87771fb43df87c10f8600c43c8878b0b5e41545d987bd0b56306c19083bb0be62b2455a8b0b12c22a7c3f38e5b18ce204a1ddd08b0f8600c43c7878b11fa1f9c46d87dd12d2225447a80310f1e1e2c6228cd50af2119c5dc867d0aa60a64108801316c100c60b387a10f4a1e3c0188b2b151e2c5c59687c3157a1f043f68b0d0f7e165458085f306ee16bc82a8a59154e42046988ad086ef1a0c34e86b51c2907be35b8818806300c40f74361875a261c3bc90cd05f107be0b387a11e42051458c87c1160e1fac3c6802716261efc6518f470b562b74605894b183100c60188b2f0b562cbc3fb8ae71f362cbc0798b230d5e)) (q (ReplayFast.packedGroup 6 0x86e10d86af0e16196413686570fd616844d187d711561ef411a841103be42ac0098f3c84371c2c35787eb0f7e1e243c0871f043601bc3a1829b05321f0432b8659184a10e40db87c311561ef419085950b4216bc30b8cbf006203c479e87d700220e1448880ef063e306c754825105ca22144468b8f113e216c5d08f570ac2159c3f180a91492294452385b91f4d09465218a7f150e29f45428a7b045317cc840421b8e161fac3578cf50f021e243df865711561d3425a85a10c2e08a20f3c6ed0d261f9c40a893f1232189c51f878b0c8a06dc49e89311c86344426f87ad0f2e24ec5c787df0a1e2d7c32388a11afa17e42df81e704960dec1c28251050e313450489c904350a1e51c89f90435094650689cd04370a0459b41e78fce28fc3d581e70f862afc108c5951565079e50f8b2e835b2a0472e8a82834b065c3fe8420833f1ac4849416793460ebc763415f8fae102c28c415b856e30f2097c1970fe60d3c1d6842107560af44c389a301a504964838a4c820734cc6558b6e81c317846ec40c19ae62c3a04ac4f50cf102461a98c3e80970e0445385c88063025459780310f862afa018c03102ce02543d28a91165e049410d8b270e461e343c580c10096228c49989691b720fec56983ad0fea03843758b730dba04b404840e18cae332432e404b818200c40b380950f4a2a44597812504362c9c39189f9136a28e43c8878d0f16012c32b865d0d0609440db81db03ba29dc4d1828712ce25ac4b788a11262239c03b8db901a62b4c3f388150dde03841c588050f822c3c08186d5098a130c1c0811516da2cdc0f381ac820702540b38b2f00961e945488125018219740ee89a30cae09440ed8a770f1600c410d8b27050e259c450896f00ee1c8c4988db901a62b4c3f3896b11ce1a0c40a86ef01c21f0458788bd0f1e1e34372810306e215642e440e180620ab404a89b514721e441bd83ff08060cd4097815b103d034e1d680b18fea1f5a025cc63012a059c10d8b270f4a2a44597812500621d3c375871516e61c5c001812d0096076c53b80e101a602c43f287e716422b4c257819515522f744a289bc81c30f041e383d715a62aa43fa819517b902c60b380950f4a2a4409281db14ee07543288b2f16e6179c09687150dd60304018821b164e1c8c3a7878b01a61f943f387c115a62c3c0ca80e112ce1f8c2f785f31606067c76880b100e6437c7b8821081c30254597812516e604b4375803104362c9c391878d114224c46dc80910db9034e018809504362c9c39189b514721e343c58e5b1902259c4b588a11262239c6dc8091102a0ab434b80e10ecd024604a816704362c9c3d28b2f13f226d451c87c1161e130c260839480970254597812516e61bac060803102ce1e94548821b164e1c8c3c6878b0cb609440258e5b1902259c0488e06809702540b381250182196c44a80d30d3e2b943d28a910bda29dc59782510d062dcc09687150e2e232c42289f9136a28e401887910f161f9c56983b91eba180c025809b1552296c1908d15060a0f740f681e90072032407f818b10a620a45a084690a5a10ec25040d382ce02540928b2f0f4a2a44128871500621e443c58b211ae62c3c06987e715a63d740258aa906420d345a68a7681a70254597812516e61bac018821b164e1c8c3c6878b1cc6320404889668183059c04a8125165e1e9454881a50182268c018821b164e1c8c4fc89b514721e2c0af8b0f01a6228c49989691b7235c41fd87e3050e17dc5b9812d072906961e383d704a22b4c554898f075a0ce432a82f681a7034c44a809502ce057c5878b2f0182268c21c80310f4a2a44092821b164e1c8c3a787910f1a1e2c0818ad3075a1fd43eb86eb0e2a2dcc327865505ee180c36e8f5d032a0c841a68a5b126a2aa453b896b060a385c5a687e303ca2c0c59085ef21be3b42081c03102ce025410d8b270e4627e44da8a390f1e1e343c587e707f632044b386f10dde22f449886e50496040c2e585c90bf217dc7184103812a086c593878d0062049439189310dca092c12689f9136a28e43a7878f022a044c5b6881d085e20a4233850508ea11a45908ae50d3e43aa069c895012a059c0af8b0f00621e945488b2f024a086c593872313f226d451c87910f1a1e2c26284c30982034c08181b703b6194c53b898f15a60f1c1fd8967114224c46dc81a506f20e0409981151a990696018809504362c9c391878b07f6259c4988db912d6239c45082ad078e1f9c26084c3098a27e44da8a390f22093436a8b6d0ec61d9c1bd8697071637e2081c09502ce057c587889501a6086c59384c1098a23a459780c1134610e401887a51522049439189f9136a28e43c8878b0cb21a0c0818251050e259c4b588a11262239c6dc81a5049a1b545b6837b070a1f5c3f287f50ec62b4c156838b14ee20747578f42850f1c8c1fd8e5b15a61f941d687d684a30f1c1eb8ad315520eb466e41a582ce1e9404a8a910f220de41c083850b763f9c2b14103912a034c04a816704362c9c4748b2f0182268c21c80310f4a2a4439187910f160ed43eb87f505fa2b4c04d83c707f6259c45080910daa0e042dd856281a702540b3821b164e130c26280c100621e945488b2f024a1c8c4fc89b514721e443c586eb0e2a2dcc32a80030122259c1fd8ad31eba2aa417b860307ae) (q (ReplayFast.packedGroup 6 0x165403a40e78b422ac203ac13500ea193c3e080e70d461a0c10d85a115da2bac577862515d2304477a43538f460b2443e41bb88e637c461d413580ea039c35d85a115ad01d632787c101ce1aec35186bd0d06086c2aa803107ee3da403a87c30f7e3aa42ae89230b5e04d42ca81bb19221554204908d06a617cc2508d3b07b901d607380750fd60d441d6836107761f5a0ddcb1303762b7a1fbc075068a039c3f583f7130e1f4c3bc8cfa87ef1fac03a8345077616542d787c101ce1a8c35e87d7122214f4201815b1c4e0fdc1f3815f0c150fde18c831707ee25ea201c415081a063c7b28319062e03bc14c83f7801e084a1ddc61b02cd0eae2f28910860b041418e41038786365a03ac0e70d7a1aec03a8a670b5e292c3e08adb0d462b7c10d8add143226544ec864f0d061f0c5578fdb0f7e2b848168c170f5218942aa80310be6119475987e308f211dc16b82d512d2201c47a8c6316f23c1c41640758aaa01d41d583bb0b5e1f043e180e70d461af42aa86bb04361fac182859502050eee2ca85af0aaa01d41d587c30062039c351821b02060eec28080e70d7a25943e186a3197e193c35d868312f21efc25a84dd14c62ae41fb8ab282071554018864f01ce1a8c35e868304360cfc74287bf19222fe41d98cfd1db6040a1ddc55500622a5c5668ac7155a0b3c31285f31f190eae10d87c101ce1aec3518683077608d480288f70f7e2d5c7a640758aaa00c432780e70d761a8c35e821b085e167403a8a8914de2b2c5898a53065e1ea43e185070592143c3a14075885e167432787c101ce1a8c35e81bb00ea29b45438da314a106ee5458a711b46295203ac0e70c9e1af42aa842f0b3a111401886250f5201d452f8a410152159c472885b0f86100a03ac64f0aaa10bc2ce87a9075601d452180e70d06193c3d483350ec607040dd89851392282431285750aaa00c43e18a7d078e1efc24a8a8d0f3216943ee892912da21f478386650fc60b5c2fc915c8fbb0cd401c84450aaa00c45d08849119e159c2a789931e391e6619a80390f5215540188915123a2e3c5b58ba110921f8c783854f0bee17e44854763807226144e48625088a1554018874f1b6a2fc45ce8915123a07ac2ea88cf0f86262c4c98a7d1aae237a03acda300ea1f0c523442f8c9e1f0407386bd043610bc5838a6d150e368c27ac5af14a110be3e180e70d4632fc32786bb0d7a1a0c10d842f0be616bc8658555187623cc5f484f515122adc5298acb0e870b24198893889eb30ec47b8b57119a23cc5f284730aaa00c4222862509ea1d7c2528b690432100a335c351075a0bda327c7c10c8f1684302c59501e1166656d854515ad158e3ce87990a962b6c5368a51153e19ac584455d9922235a2acca6714d630ec538450f910a216c280c7bf192113d63128da6892b039c35187bf1d9910be57d8ab3150a2b1c535807515f90f7653d8a61153629146d18a98826b04d454f40e78b4216bc2ca80e6860b302c0188b0715b629b45288ab515d62a7c7198b08826b2c1c56d8a6d150e29445c88aea823b2a1c2a28a8281cf13d43e080f10fd600c43de83210f7e1f0c10d80e7177e39147548c1b19860944182811d026a2ba45598d8301520e1c42d8b44826b03c401881350be6284c45b413596162a7c2178ab4823b330c3e187c1149a294c5278a510be62cea073c4f50f8203c42d580310fd61ef419087bf0f86086c7fc8409023a1eac5218a4d14a6290452580e70c4e1a54813411d843616ac3e080f109ea10243f587bd06421efc7fc80310f86141c08e83f5068a3aa46618135085e0f74550442f82860344449889911ae2204313899f160d10266698a8487bb29ec5308da31535050e1eb8e16826b2b7456c8adb1a72189c24a411d84361f0c3f587bd064216ac3e080f109ea141c3df8ff90062047456e8a8115b22b5c5618627085d047610d87c30fd61ef419085ab0f8203c427a8507006204744d289e914522a245768afb1f762b2c2868b07046a0b240548387127236746a7809d110a10ec44f8b89026a216a08ec21b0f861fac3de83210b561f0407884f50a0e04745328a5f08060e1c1ee411d8fd61ef419084f504361efc2d58ff90c4e1f0c3e080f10a0e00c41d5811d150627cc7fd9030823b086c3e187eb0f7a0c842d587c101e213d428383ab078e1a5401c87bf1ff2189c3a78da3088a40bc5048985150e1eac280850f08121c7c3f1811d171e044c1c580a70bae061c0a144098cf619e40f284670af23c6447b411d8c4e00c475987e3081225a437986f511960472287d0531d9a3992283ca7d15622adc531897f155d13d63e080f10b561fac01887bd06421efc3e1821b067e009c651897906a2306c6618c9118160c1425a84dd15662adc5318aaf221a2ae226ec2cf2032235c4498fd4896b291c5278a57149629541678731208512865528abb14e613f452b446980e201bc3a6442f8f56419483844098c4e00c43cb8f8908061a540738a09139226145418a7d1486140422282d505ae190c48a8b8f17121f8c5bc85fb1bb61ce45aa440394c60b2452f43dd948229a4535905114bd0eae5248a7f1b462b121cacac9078e2ad21b8c88518250d4e5398a671e9629aa04cc09900d10c168968aac8513243c54440e785922ac46d18a468067039c019428787ae3e7a11aca27160d) (ReplayFast.packedGroup 6 0x25a4597887b0f82053a102cb21164e18b459587291f0e1c645488b2f0f822c3c2a289090be6363206ec2170c7201a457a80310d061c644da89f91472198406e867d0cf2019c0f282050e3e2aa47b78b3d059e0f5c4b48967120e23a444a88f511420c8475e8ee7018a2a448a68b2721d63ff45978d7f0a0a162c3e08b0301e22c3c2f988c501b2035c31a8807168220b4496824b0d320de41708dcf0936159a06ed14d0cc2085c31c806915ea00c43418719136a27e45958b270e46037424b84870d322c0c7c1892d0a8609dc554914508960c841a3833b15a6296c548804d070e41744b4427790ca12042428217059e0f5c59e8969112a35fc43d8635168210d404483211e02073c10084b1048503765958b270e46198410b806915ea00c43418719136a27e438282770aea12342c78b6101122aa47b781b703b60b3c1eb8b3d152225a44b38889112a35fc45088bd1ad22cbc3e08b0f0a8a41ac31a8803107a219c33880dd1d7a07940fd827b193119c62fc81151c1d10d63308be1120e1d2c13d81fa84ef2cac593872308ce1c64581827715522cf44b488f5051e030213bc661042e2f5c74b91450a4a32641a3871a80d31a0c595806915ca444c3458697164229dc2c6827717ae3a5c49591450a4a34341a38f95086a19c4373893999321c6e8788ed5063d09de554893908ce1c641eb8f83160609dc3e28ba9161d09de38c83d71f062c0c5958b2704ee1c8c3ed8a9112d2225438d49398e320f5c1678b030cfa19e40f2871f120e2cf419089691dce2254548871b901e1aee2d18a5a8b1f2cac572869714ee1a2c59091130d062f5c49584a30a4a43c213bc1db0bda36bc2b7845b05fa1f4c13b871a80d301a42bcd14d164d03a601980e90131112e1a0914480d3163c58180690be60302034cb2b0e461b2c34187ab144625a44b388f512722aa44a2845917ee169c85e865b14b63ba42b9857903b6075405e82f3007a01a402c86bb08962c822bcc6eb126215d438c8369136a27e45958a3915222cbc16487c116e62c3c0a5812d0a96033c2bc8467129a1e346dc86df190a1b724a6c4cd1bf6019c59049458d061c645958b1916620204313914506760d045488b2f15a61e8c16487c1078e231458749398e320304180857506d216d42d38c9a92572c8434186971d2e19f2489c9cf1931243e87d856484d31ecc134490b8fce4542003c031000d15763d1855c89931e8c26443dd814e0f723efc5750fbd12d63f384b483771ebc0dd44658c5a1192483c7ad18d1079e39181e691fb1eb47ef48b7860234ba317c7af0c5d22b61638e488ea31f9c51f449580261252382c0131e6d050e16781428e071ec45a646fd8f562532147c7ab051d046e3d88d66816b1eac3a84069816a01a2074c11b00d1030e0748068815f02bc0344089811201a2008c0110185049e008812682570044095400f801e049a077c00f01dd1ad600d85430aaa00c400f8566880717542b243258f8a1c0437e85a10b2a0c9465f8b2316222bdc582903f0be631643a843258dfa1c045b187c508060c942d085950e061f9466b85af1e821f947bc835b032a221c1e090dd1f7d0c962d0832508061c145b187030e021bf445687e51ef22c8c17685af032a0d1435a8595010a0e141cc8031152629e457b8a5d15ce2c1456080a9066638a464a48ad80621c0420186fd0f8e3e8a455c5af14b10c962d58324914f29b48248b08910f03c45888aab14362974582889901a217cc4564325910e3da438087c508061bf44398b2315262aac53c903f058e0c940f88b4d112e22545ab89690cda1f8c77b8a1e910f1c043e38fbe903f2b242a28ac4902703ac18c47eb8ac642ec56a47df9e823f5c78b857b1876034452547dd83aa06d23cccacd158e29245328a9721822b0a3b1c5f3153a0f3456344038f8e1c043e286fd2116100c638908b08061ef43f285950b562cb45828b23162200d4573440386a20cfc201474595822aac5828a7909fa297230ac4210c2a106a201cf791646329c63384028e87257c73b8068854738641518cde8d771a343458a77210e2b9235cc0090e8a301a327c05316e6076435c86588c330ba42b38bc3037d185614685168b631a840498dae8b4b17cc83e8d588afb02ec7d8455d858e070c42d90c489930b1c0e18d9889171a7426490770d3a16c42d48bd50916349c6d943e39e260f9c33e83e3062a2cfa287c7ab1602165459544f3973228ca267c4332295078e2d784f3215e165426785d90d561f243e085ab007e143c1a482071366309c219826d03c513ce2d584f28a1f2974018906f15822d2c5828ad520322aaa279c5950f82133c7b58b1b20de2bdc52e8b2d16962a4c5738c1501521a4427944d58a46380487544cf8a1e0d542ec86ab1032009c3e487c10c2a16ac30c87fb007e3ae4034857d099e1352287c3550bb21aac40c80270f921f0400886150b5618643fd85951d821744870849121d51356287910f09a9143e290874b203e01bc87f43b782a209cc17a83b68a0303443d68bd089bb165457c44b58f621ca487344958d6e3cda217cab1148e2abc5318da3156d0eee52e8af707762b9a201cfbd16450fde14d800887bb153c2eb8b4910850eee5498a791b462c6a0d6ca8f035a2a221b0c03115e629a45788aef1c1a2a6a10dc4c31df504d63d58ac680eb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26dc0ee85eb16e615c432e470380ae1c5474a46f98f920012373c5a1006117c65ac87028a2b14b4392846f098617c428a45cd85361732370c54b0ce11ae60c780088d3301d458d467f94b201d452e46718f6639622ddcc250585166e312844506a72e8c1a9458f93c226745108a851f1202a41c38165110a223444f88b917423e9c1bc85650ace16e42dd8249049a3cc22b6c03115de2b5c5758f571506157e16489fe8ab7402c54c455395de2bc456b868b1c4514de5438adb059214dc3a788730d221a2c66b8b128a6f2c248128b0a8a3731fc521832d14f5082e6d9851b00e601bc1059109223210c46a3451b9a5236ca283ca8d0c5a311a242ca5101522baa240c1f10205112664180b4882f152c2fa80cf0af50e8619e8dfc87071ff415f83098a7e3b2209dc13b01fd0a463d58cea851f0c5434042198d4e081c33f41b38f0233d43a641758072243a0b9c2d122b5052e1f283e70011049e3fe83a9083610640ca82bd00b1025e35285370efd003e1cb841706720f7c5ec8317001e0e0c14881b304a6205a007c09702ea003a04bc09702ea049a076c005157d008e39d8b8a8043065c3fe8a0a800b16ac2ca81730b422ac455980211eb22a540a58abd0062001407685af148e2b043df8abb08922adc34e8cd705da41541478aac804300842d08ab10a8a1202010c5a1156203b401086a9155e1a7455b844502962af401880050ac223ac5a883a08043141c0108485176500862d08ab10b5e291c2ca8ab31f6a0c046608f59000a03b43308a1113a229f475480a9064e28cc47288ef0e122e24425888f06120a1401180fb004235a40ce882d04323952242c4850a0f2b0455685af0b2a2acc7da811f0f7e052c55e8abb0f821c8c01b8ab489ef0cfc106831716de039e0bd80ee800b00140734211835e077a002c5ab042203b40138555155e00143fd859506a244bc7ac8e6d22022adc56087bf075a2aec3139156800b16540768211000a05cc8974005955e2acc2aa8aad01da08440138abd14c6440415680050d3a16bc2af8a4700720cd428384f71476088c0db81e516c233cc32d44f781da298c34e85af148e00e443a88cf094a119c27b85528a0f03b41088027157a2ab4531869d0b5e291c25e8847066a00e42ad80fb01a22a5427bc17320a912f619a8039178e15b46958a3a800b2ab455b844501da08440138abd14c60ab455985551eb200c42d78a4700720cd400280c501a22a5419f8b6f03ca083411189591a8621ba002c21109ee2acc2aa8f59088a03b42d78a4700720cd42588027157a00c44c68a1113a210bc04d813f097a23dc0028a3b10de2f9413b8e2b0c9100165598a1113a206dc0028d211c26330227bc5d50903120456044bd80722f1c4668a3b122e35bc2978004885f1554018842e8963155401880cb013e10be2b38e9301f508462aa80ed14fa084434e86ab0d5212c47ac85af085d12c607682110d521a743558a7d158215543e0859d156a15142174211842216ac5578a7d0b5e291c05484b1155a2b043fd857501da1f0464e8bc105da2ad41908a63152a330401c80d10be6213a258c5af148e16ac2a1855515821fb43de828f06922a5475487c11c3a2ad2147c075157a29f41988575155e03b4531850722021efc01c82ad0f822aec6d98ab503ca047c37e8b5b044503de34687030f3631b2076c5ab01ee2ae45578595156611cc2d08ab10bb22ad41478ab90b2a2acc3d78aaf0d161d3c076449b91ca159207bc0f7158103b647b8b5715821efc07644858fde2b02240c7c1156911360cb8343083d112631c8aaf223a111421ac91d1742312a1fbc207063d0e86841912684ef1a4437c81c11b1505ce3f68ac080170afc29f86bf00161e2437f870b0e26261c38e8d13032a149c0b983f7083908165f1870b122235b43eb81d91345053e39783cf0fb5052e03a8ac0823f2b0455f87e701ef01d455e40dd90d607ea060c6e10dc61c9c3928ddc80d30b3c4038803105a0f4c1d0403d8d061c64595806900622bd401e8b1922262cc4040859316063e0c0608aa917ae4514225871f068e0cec5698a5b152201341c382c9023d030616783d7018223143138578807b01a457a80310d061c6459580dd14ee1a3434b8b2115ca053c01e8b2f0f7e1f042558b27161e3344391854500aa04b407b8aa9059e0f5c59e896912ce225443d8d7f114222f431a867102962c0c24380950cfa416c0f28ebe82971c8c59e896f00ee259c45e896911ea22544da89f9147217cc8688a5b0c062b4c7128329194a0e240f6821b1be903de57284ab19a20ed409687c1161e151459587bf164e1c8c01e8a770c721c644da8a391332296c1028ad3009a0f1c156833512d225bc47488f500ee0ffc202838904ee175441088bf0b262c0c0a585f301ee159c5e1844884ef296c3e08b0f0a8a159407b8593029508162558cd1076a015419c8f5d1ee2416c79c88ff0c2a11343e69142807b3e0c7b7848717de166c33e8429053200f41028ffd21d6162c28d84bd01850816243867d17de0a6421486b90dce03ac27b86590cae162c18c82f3089a05e404c414f80621c641b484cd1f063dbc2438bef0cfa10a414c8d47089a030c2c5914d1ff903760348af500622cac06e8b210d162b948a68b2b16421ca47c38719164e18b41029087069a0cec5548cc5059e) (ReplayFast.packedGroup 6 0x1d451a87bf216a16ac50c87c1144a152c2f9806280fb151403dc6ed090101e651e80790fca28e403f8a0500ea2f044d98a3480f328f403f8a0514721aac4b2807f140a28e403e807900f60c841aa835f06b60d245048a01142a28341e682c7080a22cc4228895010628842c890a314391d96385891101c11aa62b8857308b6000c17e400b8706002c38889108d47076c07f46938e2a034a253c6b317c501fe03f8a3881ff0eb47ad407f80b60174022805f0086011c07f89a90f5216ac50c8a3d00f201fc3df8595216a243c51044078b42176210fc0a9181d06f63fc8c3881ff28e40de8045008e016c02e805f0086087c85980ff036e101c25386931359129e022805f008e0174021805b216a01f403f8d9310e224fc51e8075146a09dc3768764880f011402f804700ba010c02d81bd216a087c859862701fe06dc03e807f080e1a0c35186a9146a09dc50c86ed0eca24fc48c8b690b422872203c321131a1ef210fc0ff036e06f403e807900fe251c50c8a390d3a101c51a82770d2e263c6c9821f06420794736867d0fca119c2538e1a931b26343fd8a14931f1a7403e807f10ea21c4467893f0eca1bac4c7865693272f744bfd02903bd251e2d58a38880f267451c40ff9472011402f804700ba010c02d81bd216a28f403a8a3501fe1bac3768de5145103fe0de8a3d00ea09dc51a8407141201f403c807b00fe251c2d589650b4216bc50c8321143a280434b80a901fd251e022805f008e0174021805b037a42d403e807f0d061a743b290b31abe1d22203c993140228f451c89bf037a01d43e1866b146a284450a899b066a251c03b8f7d080e25fa4dfc99d146a28f433589b38fce28524d6ca35133b01d451e499b808a017c023805d0086016c85a874f04ee01f403f87671c361bac37686830cb228a24c9c5af1471101e1c283ad080e28524c7c4391799263619a85af140125fe1e18c4d141906f63df8a3c81ff1d940de80fe92f72c441488b04834b0d3c0d24979857201624b2c7ed0f79257e2d185971ecd243e347862d121d043e5728b1915ea448c5b4864b0d0641fa020c10f0b5a01024adc9f9136a2d524a6c6b31c95251616c851b14c20c9c520492d9592321c54f492b95e6059445549178d4e392a487c4730e6237ba47fce871cc234fa478c571017615ca460c7d7196602f45b948bf85aa216a457c3fb16b628ea44bca6d150e366c55a4873829631023ecc27302a201620b6c7d902da1f6a37cccc315aa297487c8aab160a1f6c0688969006e225458890170df11d8e5828a5d1756249a0b6c76302d920ae346896912d6318c4738735225620aa433ca7514b22a9c27e8b00909b14046d94847972a35ba224c8c116090fae224876887d30fac1f48008907b01cc037860a902f1fec68147cd819e032c5aa4753897a225a314cdcf11e62e4c62545018cb606bc6a3448181521db21a5c7b1090109de280859516022cb43e082770be6143c2a588ab06962a9c068857b11f6226c0fe87ed0f7a0c8468a9154869716840fe8501165a0d2c3f6905486971404596862903fa143c3f687bd06921f0c1a546298a022cb445585af1eaa07f438f87e520aa0bb43de884d1b0a0c841a485ab0b4216547af90e916021f0c4788005041a0e1c1648d470872353a280c723165216842d787ed13361f0413b90e90a8a18a46c287e70e463d540fe87bd0b2a2bfc2f98753042e44bc4a4850110991d4e57f87530f860cfc250475395fe1eac01887528c531f0413b87231eaa07f43f78c9d05da2f041ae85a121d218a42a285f30f861282392c5f309f907f639285a103f91ede457899e8e4b1edc3e082770a8a152c87487250b222bfa3a9c7c31fc51c963db87c104ee1514874854b0e4616445804277961a1c8c58541fda1d21c9413b85af03fa1d4c52b41fda1d21c9413b87b70f9a21343e1800505aa0b3c3cd8f550d3a361c35490d7088a00c435586610f821a0c3918739136228d44558b0d14ea2a9c01c833f22ae000c1d684db1b0a0cd41ee85bd10de23244c588df11c6012443281fd1a3d16f65f28b930b7a19223abc7c300091d4e7aa869d1b0e1aa457084450d5629cc592879b0f6e1a0c6d18039109a1f0c00282cf154a0cfc8ab8385075a36147c987e7066a0ab41ff88b31162232c8a9875309511c9628787ab0e4618a62ca8afe84ef43a40188f550d3a361c35486ab0f6e1f043e6884d0b5e205c59289f1135a28c45858a7315c2295c222872517ca2e4c46b82770ace18a4315809f100e158405385d510411c967aa86ab14e61aa457085af14ae00e434e8d87088a1edc3e08b0b164a1a0c38f886f119212a425287570ea6119c5b28faf0e4a07941968335043e2a946c281b7075a313240bd0e900623d5434e8d870d521aac3db87c10d061c8c31389b1146a22ac5868a7515c6235c5b28039088a232437a86f30856262c2eb8df68f9b43a47aa869d1b0e1aa435587cd0e4629cc5708da30b5e295a3e6c5af21e51ee662e8e1682d7033c0b547b79ee62ca23d9c7231c851cbe3568c268e4f0eb430a82f68e4b1c7c3ab89ef0d011c6e38d8571936e0ecc2b8471b8e362dcc38ec0bd076a283a38dc71b0e3a197417a915f15a51c7638d80bd08b6000c02c87d703ba12ac17b87b715a51c6e2b9845b00060be43eb87b915a515c64db81dd05fa)) (q (ReplayFast.packedGroup 6 0x1f844b4889518c603da3bcca6d14ce169453447778d1e346a3b9c47303e203441968cbb1be623ec3cd8e408ed72c145738a5d02362a4a021c04312b500a6014804310551d8601480430f9901a6014804300d1030602180290181086e02180290435186601480430c31109601484248503010c14041bf808600a40df46f78052010c8ae464d808600a43b044478052010c223424f8052010c12741c78086071a134c029008609a2175c02900860baa324c02900862ff22ffc0430ded178e0148d568b53010c01485fe87a7010c01483d28b2300a40218b6c8b0300a40218e4e8ac700a402189f681f300a407c451d8052010c6fa45138086373226fc0290a25136602180291b51133e01480431b6d129602180291a0d1246014880a800300a4000446180522022219c029100510b60148806884f00a45a044078052010c59b435f8052010c4164325808600a441442d38052010c32640618052010c030428d80862032138c04310490126021804883a3010c41041bd808620120ddc0431039064e0218d4882f300a40218c3082db2c6c57b906f182a1922087c325163102de0dd8b2f03763fd43f281d113461efc05b81bb035e07540e681b700261f040b6859302f2064c0de8777021d06f63eb80030a7a140c2c684608327136428e87410d01043e34185930fca1efc4c3858d0ed61de43408467037a064c6e180310fca29dc8918ae514b6043c5f38dba837b160c311417982da07444d180b70fca06bc0e68b7d0cf6437c61189870ede18240c6862282db02dc0dd81d1035e07540e681b7033606f43df8c910f821f0c3a786c516fa1bac2c6816d1d0e00a40188c0b19223e1c4da8b0f14ee2c6455f8af51642448c5728a5b02f219142a28b9d08da00e448a891d0baa355c46788df131506f62c980b682f3324458c8b21164e19145bb806482db00c47c38b0f15ea15140b640b783761f940e881af03aa07340de82d3165e1f0c3e0835f02f202dc03883f1051a16b4077831f04e10a3603982c113461b145be8cf71f0a261a0bccb2f0f7e32443e0853f18162c3c5818af516422c9c5728731129502de16981bb165e1f0400987e503a2268c3df84d906be07540e680b70fae2df400186c50972140a05bc7e503a206ec59789a30f7e07541af8c9105a61f043e18f83037a00c40d781cd036e1bac4c387d3016e064c79c818d06ca03bc004831f051a0f0414d87870d062c3c58c8b0316422c9c2f98bd30c8902de3f28623107a32b4305817902fa055c18f80b686bf0b4c0dd8b2f0f821f940e889a30f7e06f40d7801306be0bcc17787d7130e1c4426b8427080e14fc3528c23031a188c0bc8156884f3ddc29c8ef31f090d7e16981bb165e07444d187e5035e07341af807100e63ddc29c87410582188c3c28bcf03310d7e16981bb165e1f0c1af87c10fca07444d187bf037a073400984d9080e1a945be89870fa60be405bc0b704e1101e0d781d50026118421984910d021dac3b987d70a06000a1afc1af00260c6c18b817b07e22d7479686a509210c96590862502db05b459042d383763fd20dec1bb1fea1f940de87c103a2178c0dd81af03aa004c3e185a3040a1c443eb82ef04e2039e18d80e7062d09c65698b0f16062aa455f8a5b0453152c11442058bc631ac76e41bd965e06ee0d781d5039a06f410285ab080e16545828271155606ec2d487ea83772c1460580f1164629e458d8ae7089207c431281ba84e32dbc69985af01cd08163f280750f861f040028595219216ac36185af20aa158c4e190d50f321f9c10241bd839a009c2d78f790f8600143e08595219213dc86a82050fce2b2453281bd149108164558a75161a06f62a5872482db2afc5698a77209a2aa208fc99710b603ce7e98abe80ff10841388084805f181c3048008805300a44fc402d857e1a9c102402b857a268a014c0290b562762014c5a1005216bc4e04029892e00b44f680f5007e00ac19080290d3a39b43fb87fb13aa0cd419889c50afe2722014c02b0642125c07a803f0b2a00b44f689e9005227241988333064e27544e289cd0d56081c267402993ba111401583210b2a27842a18031005a27b4014802f004e047a015c59513c227742a18031005a27b4014802b005e01fc4ea80f313d2111421780a913920d440de811f93ea1a4425288c9118e2e246ff87930b7903ce4ee859513c200b44f6869d023e418c4e4407f892e03d401f859513c227742a1802d13da0fd403f89e90d3a047c4e480f30afe27d44e284bd11ee1eac6ff411f8a8600a401580a901f610bc421884108722fa45c4865b1bfe06dc3cb8c6e80ff16544f089dd0a8600b44f68029005600bc222842f0152272401389f50d22129446387ab171201fa016c9f9005a16544f0402d805e00b408f89e50a961ebc01585f30b0223dc5ab866f02da27c2084c7f7064a372468587c7021105b63df89fc823f1f044fe407f8aea26ba03cc2071e2a0cec74e405f8e62041c2168c8080b7150c2aa803101a20cac8688025210223cc47d88f505a20b4c08f8b93117a226c4b485610d6a0c2c3f1802d0f86016a02ecb0d00ea2c3a02dc3f5165e3de480787c9004e2c4459185c30e761cc426f842713cd011e0b687c922d1011632d843116c1010e51c80430b2a2882021c05b00ba011402f8043008e01e44d48a39147a) (ReplayFast.packedGroup 6 0x29dc03687230f861d3c01882a30fca01ac7fa42a3961e2c0c64d8037018a3c3a09dc6e7006204ec2cf8ae48277085c03686e70e1e1c8c4068b030f822c3c2f984c109861f0c55f80310bc21d3c4da878b05463f2409d8ff508be02c45b9812d08c2267c47988f5126225a46dc8641894a1f8a230c6e705463f2438780310bc201b43a7813b1fea085c22f80b116e604b43758a5b15220ccc01c8723101a2c0c3e08b0f0be6130426284c30f862afc4da80810f1a1e2c06587af0dbe24cc49a81bf10e225ac11287e30552129222fc031027f015422d8703017e15ca09dc6e714b60a8c5488333007201b43878723101a2c0c3e08b0f0be6130426284c30f862afc4da80810f1e1bf401b896912ce033c4228871114222f44988db908be17143bc813f0275117e26084c50226164472b821a85471b9c3878a5b101a2c0c3e18abf0f1e1f0458785f309fa2aa410b806d0e46130426284c3136a00c42aa879105b2117c37e803712ce032c45089311b720a8c3d3887f08c20a34267824d02260e02151c06d0dce1c3c3e08b0f101a2c0c37e896712621c8c01b84c509861f0c55f8a5b136a02043c586ed16be0a8c3cc445f8dce1e3c040880d16061f0458784651642125c01885e100da1d3c3f28ff501a6117c07f86c904ea458c0f045e9865a050c6338d6484431e2c1eb8f9d028502c648880b080db20343738b2f0dce0884569867d157e20940368ae516062cac04080310f1e1f0402e85e908ca2c822f4cbeb0ec91196239846488bf0eb43e6406d8dce2c0c5958031165e3f243e087f300ba0eb42f9845f00da17a42d3c7110fad117e3738fc900622cbc1d68f4914b62c0c3c78a7709fa17840708aa91fca1c44729845f03c203fa110c6e70e320f1c3738d7306d21b9c59586cb00621e2c58787cb0b4e200c45188a110e2225446588f512ce20243f185a30dce2cac35d8a770e622c8438f8031161e1304040878f14b60cd44068b030b3e2b9401c8b790522160423388df22521a044c58b1903ca190411048098be6163458146bb8dce00c43c5871f0e622c8435389410cf62aa40f28e9106561aea401c6e7136a1e441bd8379022604543e7c24b0492086a2d3c0310bc21b9c3c8878f070a0e1c0708a910e161c4c38889870b1a169c10280bd1606296c00982fd0be6284c0f08fc515511e8e3e28bec8ee73b3c0b8816f06311c764b4889502851c06068889511ea020c4cf8ac8895f0f5c25745f181863842257c5f1095d19566318b428bd701cc037910888b32a3c3d1869887df2a1c3d18b0684032bec5638a6b0ea22bfa05cc2f50ae502ce1268590810302043b9870f00621b9c3858b2b0e022c9c38b86eb136a1a0c3c6878b0f821f0c5878abf098a130405984590caa2b943458697164229dc05c87cf0d6a1b7c49a896b07f62b4c2258aa90b1a0f5c3428b028173080448940b38dce020438780310ee62dcc3e18abf0e162cac38e8a910d0612fc32d85eb0172296c01e8ff50b3e16345728b030d161a5c5908a7722c6112c0598aa91a120c9c1eb846707dd17ae04087730e1e2dcc01885eb0ae51dce38780310bc21b9c387868301021dcc32b87c3157e00c4229845b17ee2b9432c87bf164e1f04587871d0f221e3c3c587d704e6244456983c70b46163452d8b030be6284c554880316421cc45c08c3a9007458c686820703bd1f3e124824d10051dce37387e50e1e00c43e788088e3b1b9c040870f097e00c438e877308b6000c3e687e51013038401e467d8f861c3a256c80914c9020604084558dce3f22040c70f006217843878031097e1b9c40e808116562c6453b869515ca1154001868916421a0c41080e100621c4c4c380bd05fa33f4256867c90431b9c0408b2b006220844c380bd0ae52086070803088ab17a438884551ef5207638786e7103a2b4c4068b190062208400188291056167c889482b94b61c3c01885e916061a0c25f87910f1e1c443e0859f0a7a2c3c57285030be61a1c2278a1316422aa41038d0c9053168c01848218dce2074569880d163200c44108b030e1e1a0c3c8878f14b620945728687164201e45548e09142520962cf8030904302ec4ae481d8e1e00c4373859f103901ae1d6806a903b0eb458c911315ca1fcc34a868714ee2c84035c06d00d617a43eb480d8b1a00c2405ca4b0d2222aa186c0c506192026561869715a11c3e3738b2e8bdb014c387826d120507fe0ed835503fe17b2403d1651eb920162c883809007116c2298059011204b40e347738ee61c7601885710e391fe660086568fd70edc32e47cd806215c43e647e197e62e9c75b80088f9b1f5c38ecb730e3a00c23d7c24b0f3309343b045a7806202ec2d3857305fa257446e878784ea004c0f047798f2206ec25283810496093419280d5084d1dce01885710ae602f432e81dd05ea01643eb861f0a051ad613b8d348cff29dc8118aa88cc7372459442d199aa2bf20e3c427037503de347805b14920f3407b867e80b71a3c3b94025865603441e685f3133e2edc01288f311f623d43f3879b05a22f945c9889b12d2016c35a830b0fc617542eb86630d32071c571807515cd1a6634c8b16838f11145b4864304c6071a2ffc9a10bfe2c1a25ac3250375051e39487e70ef229ac0f88329096a051c3ed47798fce1de407bc7e70e5207c419489251dee))) (q (q (ReplayFast.packedGroup 6 0x29743d68109182a00c42ba847301ee17cc3b18024872b2aac3d68109004e1e8a1abc5a115ee00c40848b1b16461764312805d0a8a15da109c581037501860c5806110b1042e298804911c504262d081090d3a0e5456a8595160a1eac2d58ae704262cb47bc8357075216bc52e810b0f8a09dc3ed896b097a440c53c410b8b5e29741d487c9000a084c59685ab15ce165458281090d3a0e5456a8aab0216405c3a98a7887530d5c1ca82131ef216545828af702121eac2248ef112d223d46e7846717721c7c1d485af0df10ea62d58ae70b2a2c1457b87ab08920e541098f7906ae3bc44b488f51b9e119c4b58b2d02121a7456a85af00ce297425e8a7886af0e541098f79165a16ac5738595160a2bdc084869d15aa1eac1e08fb921f243943e485af14f201742248a5d097a23dc4b583571b9d084e2d58ae70b2a2c1457b81090d3a0e5456a80270b5e2a4c52e821307823ee487c90e50f9229e46d9805d041a1404883843908623f3c5dc88e511de1c7c5c7884b016a0fe410f421382121fdc73683210b5e29740138a9315ee1a741ca8ad50b2a2c142d582130f9200141c382c91762353c555843919ae2132109c1090b5e009c3fb85ab0b2a2c1434e87ab00ba221c66b8db3041a1404883843908623f3c5dc88e50e3e2e3c4d34109872a2b542ca8b050f5616ac08490f90b4216bc5a585d9007e42ec58f8886821316841d4839504263ee42d5859516462ce458287ab15ce2bdc2ec805d12f6169447a8f7912d21abc084871f134d0ea61ca82131f722c8c2ca8b050b562b9c5948bdf0c5a0ea43fb85a119ae2d2c2ec8a7908921dda1d4c5ab0b2a2ce41ca8ae7165a3de485f42138b2a2c143e4805d0a9611242d58b2316720e54573897b075223cc3f28f791726335c2d786af0b4229e482a868f1f9e119410943a996460ea44b48cd917050ea62ca8b050b562b9c47a85a10e550e561ca85a115ed0e561ca83cd0d5e35ac2d58ae71646205c53c868f0b2a2ce41d48449160a1eac7f788f711ea2d5c4b487e30cda0f040f281f115560d142d78d33063a2974549803901520ccc062884e879b205c53c87fb072a2c8c2ca85ab20c616bc176876b15550e562ca8b050f5616ac573869d079a2aac40b8a790b42418c2d78af7152636cc28d8a5d058e0e521abc35701690f3634e903a875316842ca8b050f5616ac5738af70bb21f2434e88170ff6418c2d78a790f7a0bb45498db314ba0c845558ea9072b0794068909c86bb0cd4422887101f603f4627809f030a064a195cc9f0acd042e52e8af715562c143d58ad521f2042c549888717621f241c38004842710e433141af835e084a151c4e10835091e386904082a701641d4815305f107fe2228b9f1b15042e0ed86ab0afe196c0ff84bb0215091605180ab038d085603686e881bb124406e41fd848609b4122405d83fa0d7402e8215160e0a8c12387e716222b243df8b0b0c4e0cac2ca85a106a216ac57580f122ae2b6a195c7bf16160a8c230800503f229b410a8b07150e0b243238b7085471eac26e42478546168412342a3842a2c1c3768d50848f13d423081f90e9e00c444b85ab0b2a2be40788215160e2bac56d84450062118400281f914da2c443df8b0b09a634442f4809b15923dc454f405d9622091c1c28461000a07e45368215160e01741d687bf150e0fbc58581c30e92247c4478c13066613d2123c385162211841ca8ac903f229b410a8b0700ba01d42d782ad0fce294419a83ff116a239c3df8b0b04ee411a0fec1f914da085458386950b562b6a0fcc1fd0d5607e45648b110b422bac10a8b070fda25942d785ab0b2a20641a48a5115b62be45438a9f088a249c1638c9683fb2c4402e85a115d6085458485ab0b2a2b6c57c87290bfd07e6588807500ba16845758215160e0d6c3f78c9d0f7e45643608b0b03fa2c2456d86ed1d561372085c49503b607e401f810b1cfd085608d8b1083f3076c35b83550486091c145857f0a16313410a411b8fda2c4415181f914a2046c564859515f20cac1e687ad00ba1efc3e187e71616001438e8e5a83f3046c24281f91611121683b811b05462c443308ac914da0ca43d6805d0fce14943ab42a38b2a2be43d58a9f19ae2c4403a811b159201743f382a316121a7482a86e70f86225a151c59515f22a7c66b8a6d162201742d58adb0d2e046c56487e708e611841ca810713d507e62ce848a823716ac2d0811b05462c2208dcadb161e07e468185af023616542424525859e0f5c453448586a23a3c528866114da03c457c805b153e34dc7088ed31fa23024588411b950e2b6c5878d0314da1a3c330803103f20fd45288485066600e429280f115f211cc08d8a9f125a0d1458687290a6e3be45ec81e5018a35843364537961a00142ee85368a4b1654587435d80ba2c42151cb0f03f2340c34e8e6d17660bb4190835d054511863e18b1085472a1c54f82c714a21a7453685ab0b42165456d848512c236cc01c81e51ca107e63d487ad1612388454f413b86be21a40fc4081a2c21962036c6e70af200c42d186e7101a2c0c036874f0d9602043c78a5b0e1e1f043e18b0f157e17cc391813b14ee2094572846516420a8c7e48a910d4211845548f351d2e019c292893888c30c9c11042a38dce1e3c040880d16061c3c3e08b0f104a2b942328b210276) (ReplayFast.packedGroup 6 0x26c0ff41258b421f042ca80f120c61a0c1d683510c721efc2d787ed00ea03fc09287b50d8606b639384f70c361c1c06941258c72049207bc6830c7203dc092cad91b06455c57440f799861a0c018807504ee00142d785f30f6a128443386270dda235c4288eb301ee259c49a8fc3003e05b409240a78b42029a07bc6391a823acc1eb909e814f1f0400280a715060b2430280f70f7e2bc4313807515e600c43f68b7111ae29a44918bc10b2a154a07bc59513e5029e01887c100ba1efc2d780750a8a029c5218a5714b2049440582c90c4e1bb46a087ab0b2a293a053c7c100ba1514018863900ea1efc13b87ed014e2b8c5408ae109f20b2431380f714ce3c945b840f7932a15145e08adf0f5237ec4288967126a05b2053c7c100ba1514018863900ea1efc13b87ed088a03dc1ad8bc10f7a32443418595197e029c054835281ef1f0402e80750f7e09dc2d785950c7230342a290f508121eac05382c91b4629cc3768952814f15140188639130a2a341448669035a254c3b6891505ae029c07e405b8f8216bc5248ac3000a1fb403a805d00b61efc56780f7159607bc38d84ad14ca207c0f18a970b2a1c9456341e3a0aa16546a98465158d003637580050b22003436a824b0a3a17242fc85f70bae12d2006c0050fda0dfc1c083851836003462641c583ba268a0b6c6dd0dbe130c26284c104960934124816d10b623940e281bd0bae18fa0e2c4cf080e17e4759416d85ae0dcc21987e30bf2101a09ac5d5088214bc26084f081fb24bc42d86dd0dbe0b5404ec4c50982027207bc7bf159e01d413b805d0b5e29244c88ad1158618e434886ed0c4e168440f8ac5223e1db448a809f014e24bc3d98b5f098a1304126809d8492071a02dc05d0b5e292403a8ad1158629fc3df8acf00b62b3c03a8277000a29fc164805d1492264456580f70b4200c440f8ac5015202741c6838f01fa16544b28ac7064217cc08486330c6a04c45c78b8911721f8c717851d07b2086a098c8e5110a34b2084c5f305923fec7858eb311ca11bc20184a481fb2b2c567827714fe0b2434186b71aa6023431689ff0b2a432204ec0f71596001453f82c913221fb43d2854501fa22145c78b89222e18b43198635159a39b42ca8321158e02742f985fb0866133c3f140fd9286375c66b8a6481ef165409a405b8d221bb4313805b016f1514240405b8b422b12007c5ab001d00964b388bd12d223a42eb856502621712007c5af0b422bdc02d805d0a8a00940848c1515ce00c458d89b914ba00fc0078a930776368c054856711ca23ac4778b6b16a201dc8818fa116460d5c85386250d0e166c16582cd036e071416f82db158202dc0f28ccf0ebe199c596846d0e7a33a421986f715aa220c0c283d1055e0ff205bc349062e090c11e8ef907821af414f8ad51ef20ffa007c595001d009e04f8426801f03dc0db8025001e02dc8818a790212009c6068661067e2b9c2d08af714ba1b2c02d805d0a8a30540188b1b13722c1422484f712b207843e3809b05ea096c02980050ace0cac8ab8de311ca23ac235862b011222e45a8842d0a3a234c22140f7804a02dc8818a790212009c60685a115ce016c02e8b2d067e2bdc52e8545182a00c462682fb1f56399c04d81511f32083c5e5856706560f0447288eb08ce2e3c4668b671ade2c1422487ab1de21d543f140b780b6017457385a115ee2c8c012803102122c6c343833f182a151431285bd11e639bc50f400f8b422bdc02d805d0a8a00940848c1515ce00c458d8b2920de03dc56080fd14f21a540b68b2303c60eec19f800f0b7a24347428967073e33f40f08317016e42820f1c5a115ee0424837805b00ba2c6c57380fd14f21a540b68b2317be252c6cf416d81fa168457b805b00ba1514084816d0b5e0eea0b6c0fd14f203dc5608b2900b6009408485a115ee30540188b1b001e009c7b640fd804a440c084906f00b6017457385a115ee2c6c5918bdf0d0e252c582859d15ce042458d8b230d0e2f7c7d080fd152600941a4906f0b422bdc02d805d0a8a30540188a5d007e02a424085671ed6239447586bd16d62d447388c57214d03f601280f715823a84084906f0b422bdc02d805d15ce2c6c00780fd16462f7c343894b143d03f60128349004e081c35585af007e0b1207bc05b06d21f2a02dcae70b422bdc018810916361f24002805b15260b240f18a791ec61a543e2816d123e223c07b859d14ba0ccc63740f7960a2d2c3d580f680b716842ec8025220616542d085d9004a009c596833f02122bdc60a8ae700622c6c5a585af09ee256404d856711d62d4472e8dca804b16bc0848b1b15ce009453c8aab0f5a168457b8a5d17222a4c2ca8b051696034402d8b23004e2cb407e805d0892267c3a288f317ca39745c140fd8b422bdc52e8aab004a29e419685951696042460a8ae700722c14068842f014e1eb402d8b2309622c6c5c88a93006226e43e48395000a3efc3a283f5059e345433885fd1132137c4248855031603f2012c0250b5e04242d08af7182a16541d48b1103c71f140f143a994ba2aac58280d10d5616844cf88f317263f3c89790630fca43e45db40258b5e2aac08485a115ee2b9c58d8b230bb21894343805d0a8a16545828b390892009450b90af207d03de018906f1c3e05b2012c5a115ee01742a28ad515ce)) (q (ReplayFast.packedGroup 6 0x141e385af225e299c0f38add0d3a165482a8c170be6236a006c0310fce0034541804715121a442228595150a1eac3e0805d0be62fec61a40478b5e00343f687c1023604742ca8a430fce00141e383f5150a094401a8d5919ae2a2c4b58a5f0d3a12f2006c7e7000a0f1c2d787ed00ea1efc13b87c100ba003419f8595008e07bc7478e6d1c2232fc74280c5036e2edc0c888af14d5011e3f687bf0f821654078905500ba01d413b80310fce0f1c1fa806312d2011c5768af113e62ba43a887b514d1018e3f383c707f602d42868cbf15fe079c8978a6a808f16543df87c100ba24640318d591906011a031cafb1cba2bfa023c8f511d21fb482a86830b2a0cfc3df87c100ba01d413b85af05221ed436184f712b2026c2b3844509323dd43b4400d8fda1efc3e0805d00ea09dc01887e7000a0fd42d7800d0f7a1a0c2ca80f11986011c4b48919112a23d4834807b059e21ec03e80630e02360a03ec005078e0fd40f78e6d028e0b4203dca9d11f217cc7368f16801b1efc3e0805d00ea09dc01887e7000a0f1c1fa85af06420d540068aa5153629144c48a610a8a1a5c15681e700720f7403d83fb121625ac4b786f10dde239c03b8271037a1da42028863115e2f1c29681850396395c203407b8b2a330a006c3550f7e1f0403a82770fce00141e383f50b5e1eb41678b3d12d2246400680630e021654100406394ae293472e8a52801b1eb4190800500ea1efc13b87e7167a25a444a8c53170e25ac4738967117a22841e382cf120e0d543e0805d00620fd42d7806310f606a403d8a57149a29046a58697121644ac6df800c80f7001403a87bf04ee1f9c59e8969112a25ac16787ad06aa0c843e083f50e0201f434e807b203901f603a8277000a0f1c2ca85cf097a29aa03dc7ad0642001403a87bf04ee1f9c59e8969112a314c0648b870f8201744b382cf0062352c1aa806310f618d4219896b11ce22f445083f50d061a7432682ab1b7e00341b040638f821812030c0010032029c00285ab001e1fb403a8a8f15c61efc2d0803115e6165403a88ab0f8201742a28b2504ee143c1e38b010be642043f18aa712ce0cfc82a868306ee2c5c22286270b79000605380050032003c2d5807500c218e43e0811b00c6143c57185a111560cc44d8838705920f1c0188af3125603dc2a280a9110a22346918b8f113e2e847d383790ace045408b85b9035610ec3f1843300020a0c36b84070e7618da031c7c1023600141c382c905b20f1c1fa85af0fda01d43f385a10062165407880630f7e259413b832100f60fec6b1808d12d2259c4b78cd711122254450807720d205941bc84011496295c527824b0e5a093a03dc031078e1eac4f98aff15b2163c52740638d6e1a7465f808c80c30064053800f0b5604642d087e7000a0e1c16483c707ea16bc3f6803100c2294c56e8aed20f60cc4054888517d22e3c44f88b11f4e346453781250a8a018c69185b91fe1018600285af00ea1efc13b87c100ba01ec64881350f523da456f8a5515de2c74030807c826b00c43f382c907f6358c4b4896710f624c42a285c10f662bc203dc7c100ba00c43f382c9078e0fd42d787ed00ea01ec3d588c51ab202346cd862712d2456452b8701129101ee6ea87c100ba16bc2a2859515b21a4457f8ad9149e360c03d41258f8207e208cc019014e001416482d9078e003c03a84590f7e01d42878b1704ee1f04592805d0c4e165458081098a9617cc75940f795e624ac2a28bc4814f1f0c00740638692456458980351831018603a8683181a0d244b24019801e1f0c2ca801880b70c1c44880fa8033003c3e080190b4203c200cc00f0b56001402d80a701ee1f0402e85af00323aa40308a8914a62bec55083270286034460f406199861f0402e80750f7e09dc2d7881700c204242f98ce700c60f5c3f1811912d1018e5528a9900c62a8a08cc7c100ba17cc2d788f50fbd04265428aff16022a745358afd128a12ba030c8170d3a16841054019801e16ac002805b014e03dc3e087bf0b5e1fb403a834505da168434180310212205c34e8cbf00322b645428aff16023e245278ae914d62bf401c80a9066618b47518dfb10b611c44218923110a087c07d87351aee057403040198d3a32fc018868300ba09dc2f9856d1c2a04641648019132a2b8468b8a4b14ce18b47518dfb0c5e3acc23c88f312460f646bd86310ec10066092801914ae119452a41198a0e2a2a00cc2c90666006408c412594e6119453841198be604943f1896d0232032c7014125815217cc1e083d907b60c64062899f109e12744798039071a0e3c1b5836d14e6086c2b54119815225a401288e9111223d4493855908821862084c5a10062003c3f682ed0d0616ac07b87c100ba01d43df82770b5e14345448a530d322b744d28afb046a2c5457682c9015211945898bc114de00e4199884f019604941748d811aee042431981bf0baa1bbc2608119026904960188885111a223c5c78b891ff62e8428a87e3196e18d421284ce81ef1f0402e87bf0b5e1fb403a85a120c616541a8868301e2049456e8afb162a03dc23287b501fe06b4589412586a21fb41de40f78b5e2a845298afb046a13f43da8a6e814f1f0402e87bf000a01d431c80a70b42418c2ca8351075a00c434180f1024a03dc167866b18122a6c54c909f036e) (q (ReplayFast.packedGroup 6 0xfe472d896912ce25bc44a8d7f00ee156489d82cb0ab7046c1294559826a03b41ab83c301e60d641ad8329055a31542ad41e9826a03b41ab83c301e602fc183803106aa0d640ed835b065215641a886f10dde0ab41bf83f90d6a396c483896912de07a444a8d7f00ee156e47e89550272101414081bb10aa109c0648d0e8ab3076c1ad80ed017e0c1c01883550a1e0474007450f826a0d5c165862d0696151428745538c6a109a05fc135017e003c114c3570f86094c11480ec817f154c2cf834906aa1bac00785e10fea02c43eb8253075a0ec422d86570ae61a0c2c685a3068a02fc23287030d420b2a2abc0e1001d154e09a86eb001e0fbc26c80e10f86094c07680f307ae14dc2d183ad05da0bd422a83270dc215462c683448a6f1f0c0768253026a0d5c114c58d0b460d1411482ec89430cf482d84a0806700cc18f453188a21c0a292c20719310b3615f82cd19c1146e1c2838720c20bd2263c2d300862354263451589e2003a287c253001d114e22986568a1b0c9427c450b868a1a0c23245078d42426a093c127041514061e384ea89fb0b2427544f98de21bbc0dd4049809224dc37d44f7873a003a05cc45b0172275a002c00511c913d62ab813489e31fcc75342978496093402140af867a32d414b8e8701ca32b405740b38fc63acc4b3855111420dec059837889d71f0c07644e787460e82270c37907020a0427044b58e6e1ce436685c7022a044c25a44e1822a101a128c6cf04a2160226fc0ed05aa0a3226ec8bd09ba13142e144dd917a235c46c82d50b2113661aa83510dda0b7a1bac931117a1e743cd86e306ea172212cc62d0e662e2a06fc6b3057642443c0825903b2037a12cc29504b1107e1a082bf18421ae420f4329826a0ca41ad44d799860d1409a80ed07de152c6cb44d386aa0b2c03a862d1d6513461649066852f3a1c14b8cb48963150c258434b86520d2a22fc45f08a905ae0c2816a899f16d430544cd8b6a1f2a095c5b5025513062da84d6825316d4094405d89a2017225ec5db00b912ee3e1800e89631e9430c41318f4a04c2257c7a10b35007600e84d8895b1ec45d744a78f4a348a040c01301010f762a283dc804b1514012445f88be003a00bc0170f5d05ae2fa816a88cb152c23244318fce28b20afc7f302bd0916218914e814f1514053400d8f42003200dc01b0489128619e88fe888f005c3b040238f52008a0a7c7e7029d0a1e3d8828682cf1fd40b3401f803e111a24ec6ad0895125619d908689171eb465844858f5a3a42231c33919e1025e3a0809680171fd400541fd868e07f21f6c43107d911860b88cb888b312445de41fd81ca2ed201dc03b0d5a07f2224c5d100b907f6103872f03fa139c665444381ca0d1c18d412586a20b2c1ad868d079900060008124888300046d640f7800203da08dc0010235109600084628813000433f44038002449208fc001023d03ce00080f28087000402143fd8002257a1fcc0011fe90fbe0008dc2807b000401e43e18002444a1e6c00116850ef600091228777000489043a9800244421cfc0011af10e560008f4e8727000467f437f80023dba1bbc0011f0d0dce0008f82800f0004003436d800213321b5c0011d2d0d9e0008dec86cb0004682436380020d921b0c00106cd0d6e0008a7686b300044da435780022b4a1aac001164d0d4e000836286a30004595434980022b921a2c00116050cfe00085b2860f000457a42f580022a42176c00114b50b8e00086c685bf000458c42db80021b12168c00116610b361208359007d043e0008af50a8a00044cb810e8597000459042c5822606ea157c001155244fc56942ab80022aa45818abf18b6296a151c0010ca9055e04d8156851b00044da8abf164e045c08981c685130eb4142c57111810a0e78282a3083d033e2a5823510f6033c49982778dbe1f3c36e42718a8a094e3e0805c84a304541be424f88e601820d8c1b104a508f60e385c2846b152c73a857a80c301846ac421b8592045443d8f52803b006c00e82e2838f131426081c681bf0aec13c40a58726029477680de84170cf400189991b8102be1068959177602ba100c2071a02052c5a741ff8b022cf20fcc339062d017602e8b0e8393217c0e441ef8ede1dc43fe8711130e24442f38195083a188c14d817f0a4e00220f3c7fd19de02c20f1c2bf094d072e29f86b10efd06fe3fe81bf1222179429e87110c4610543c241bf8ffa06b40df89870ef633920dfc53d0ffa3b0c058877d0f7506b63fe807b0fae344c4c341ab8fea24442758419032a25e20d4c5e509f61f5a080c3e10201064615f834d0831051e02c89a30d2505161468858801f003c59741438d5215bc32e413580022aa2093c45b11e1049638f8eb30be6165c581411d8e16371434d81dd16f9046e0188af50a8a37ea048c1db16e6000c04841198f1a01b436e40f7870600842d940f1858e0a12053c4c10baa170a046c35919f101f619c853d0a72052c09340759eaa01d46d6407b9f16268a031c2bf1efd01865bf8290808f015c33b401985d22214446885b174218ec2b4400d888a1a544dd400591722362000c00f0b560064053800100c216843f38005078e1fb4018800d15021efc3e08ae100ba16640238adf0f5218b473189670ab6415460b8683028a2eda023c7ed0f7e1f042cc805d15c2) (ReplayFast.packedGroup 6 0x244429d81bf033f12e4290850282eb0eac00741558a721d0403d800e81ef15540ad83550dd603dc1f7862d059605d40aa869b1ada091c1ea417582ea14f417340f7868a067c2a180f6833f067c183826505c317840074265860e0b84375800102b60994173c0b1001d0b960408f9504e6019c0ef426582961ff429e83bf0c4606fc132818f174d0b861cc85df03d909960a587fd07ea06fc4888b9b0e9a14f40f381bb08260c5a07bc0f705ea067e1d6800e82eb1ff43118393082a324a07bc37301ee13dc07640f78aaa00c4000814b02b61bac1648ffb110a003c2aa83850ffa244429e85e50c46065c07b82ed1bae0d6a0adc0010dd605d400783ef02b5057e0a5841c82b71ff40ad802f07ca0adc610819f016214f43c48fc10b260b6a0adc15b05da1f0c076825305be1ff41a283730a96057c0a5841f099e0d6c0c7817d17ba0c6417a845506420b247fd81c3110a0b94637838501c20c1a0afc2ed0f8603b43fe85390a32149c15f807b06b602c406987d708be0bd41c28ffb03860ccc1b8415b8f8603b412985ef0ffa168c0978197068632a401882f502ce056c164802f00120d141b9815f0632031411a417580021bac007802b04ca1ff401783e5056e067c05887d70b0a05d20cfc6110faa1072015c7fd0a7e1ac40cf8789005602c2132c7fd04a60d142a5834b0bde0d540fa8ec303fe195c32c814b083e133c7ca818f08d210a44c941ff8a72149c3bf41f58d061a6c35882cb1a3a0d220f9c7d7001d07b6375851482eb14f43fe8319063e104420981bb02ea188a0f1c7fd03c506ee15b82990f0905d629e8be30f0a146434d874c8267151421740bf8c660baa000c4bb0001028e1768307006205d41a440018002003a04fc32705d9000600081f301e603b405f8307006204d41aa809f05be0fbc1bf825307ae151443d89690f3e22a437a86f30e9e0fd41ac80a307020de40998115037606f44b987e903fd028e3a783f50d9e07b204fc00103e61d3c1fa80f301da02fc1838031026a0d541ac86eb0c72094c1bf854507ae0d2c04f82ed032e099412e84db09de13b40588167069e0bd405186d303db21ec75989690bf217dc17040a387ae15140518381022e07b41ac8b3d05ce1fa449981f512e1028e45188a5114223a449a89670ad2028c17342658dd6096c132825f13460de40f388a10bde3ac204fc0ed026a00041eb837f0dd607cc12986390e9e03cc05f830700620d541ac809f04ba096c132825f13460de406988a305ea2224740409f8dd600040f9834b01da04d405f83070ffa094c2a2837f0e9e0fd4018835509b613bc27680b11222268c06f835b013e07b66ad8968813f0cb41eb854506b21f8c59e85f90bee1fa44b88975064a07b44ef8d97112618cc31a8b930922027c2b4434b8e3e110434d8ec285cf0d6459e84e30fd218cc31a842712e10b86367824b167a0c944b887e884bb151402485d70226012c451890107021b542e441f3800203cc07680bf060e00c409a835506b21bac26c8351001e1bc4377825306fe1ad41eb81f301a60eb42e989a30bca179c02581dd09560ee44b4865d05ee1f8c1a785ef0be63e646f18511068a3f4425941f381da04d400084d9001e0f5c35a80bf060e094c2a2837f0fea0d541a886ef0de203cc01883590dd60bd40fb888503e6102419382ed05ce097417081a710f635fc175c63500350b9e0768135001e0f5c05f830704a615141bf80f30062134c2f982638b2e0d1212ec5070d42268c32c87d7036e23b20fbc89f1ff618cc31a86d3100907ce1eb86ef0de21bac6bb84f903ee0e143eb85d30096228c49989691aca1f8c3ae85f90bee0c941258381105e16fc0f986e50c661642025c5451afe21ec31a86d30da2164402541f78a8a0b9c05181a703eb35fc2a9887a834f228c4b48558800303cc07680bf060e00c409a835506b20d5c1e1800105ea10941c381f509b20d4431c86f10dde0dfc1fc86b51cb6241c4b488891afe35dc0d382ea83eb003c12980ed06ae000417a8387084a04d41e180f3017e0c1c018835506b21bac2a2834b04ba0b2c7b4862d0236047c10d84d110f6365c49188850156228c0fb81f518f60de40db82630d9e0d8c379863d003606ec332847506490d8e4bb82de84bb0d2c10b80bf060e1514076835700020bd41c38425026a0f0c079803106aa0d64330837f06c627ec7fd887b1b2e259c44288a318f60de4131825d0de615621b1c0ed06ae000417a8387026a0f0c07980bf00620d541f786d31b8a0de40db913311450d2e05f83070a8a03b41ab800105ea0e1c09a83c301e600c41aa835b021e07a41658dc5036e0dfc63d8885113e44dc7fd41e98c5a0d2a087c35b060e15140768357070e04d416f83ef06fe1572000c13501da0d5c1e180f3017e0c1c018835506b21bac0f4800f05be0fbc26c87f104a61bcc37a837f0a8a21ec46b885b114625a4449891511ca15641c287d70ba6268c2b5835b0652043c45b81e5000206dc1368d55069214fc35287888003151417e82f701360d8c2b48001180a0eea2b5c30700620aec0eb830905fa0ef462f455986f60de408a81130d9e092c0dd87e30a1f17dc19241e981da02fc183803106aa1bac0f485591ada143c1ad8bdb001d156609a80ed06ae0f0c07980bf060e00c41aa86eb06a2003c37886ef06fe))))) (q (q (q (ReplayFast.packedGroup 6 0xb241ab83c70a7a0164096853f06921554018874f06b205bc0b8831b064205f4024c34705da02a40b284a7110a2234277889f17420de42b3825f088a01220bec32105ea0d241ad83610b2e26ac16f869b1b6505c617a866106d6081c1878211008237141768da305bd05be18f820f0012184c0c0410d8dd6007c3f88001021a1e143c48ba70ce63684311817f1d31043637580190fe2007c3eb80970002043415a800902de05fc0be83f682df188c0b7817107ed043637580190fe2007c3eb8097000242ac160877500de3c8c10780df0ffe162443c40df8c463c440868304812f01cc29c87410f0a1dfc13786a70581007e00c80010dd6174c00f8539001e1fc42f084bd134617942f38031060e096c2a280df0e82063c04b878505be0fbc1de8349057609bc136835b03260d141b985f30856312c47288b911b2170c3e184de83270c1c2a28073005e33b424784c11e56165c2c582ed1bc60c4c6d182ff05e9037e00784bd0bc20c1c2a2803113461fc41aa801f0a7214142e9801906ae1bac1658377088218b40d785f30bf20d142c983490f8603b41e380df070a0ecc13782f50f120b244fd868310f6248c45186651f4e0de42368117052d037e3758001003e003c16583550c5a12f400c83570ba6268c2f08031060e0ddc22081af0be60d143f885930f8603b41a485f90a8a096c3a7835903260b7c06f835b0b2e1a3c176833500720f7402484e909da28dc254419386920c1c018850506b2111434390390ac210ac0db88e505920b5c5b582f50cca199c7ec846d03260d6a0d7c62d04b60d6427581a18a8a0f1c3f18967117a029c26e418f80e61d0434d8f350f0617b4160416b8be63fba0adca3305d904ee34d90591ad9007e306801e804722fc2f1401f85c2008c00f800f0c720c1c1a285430062174c00c83570e9e0d541ac84bd1346179c3e1837304b603b42f983c702b60bd41c382c904ba04ec05386d3120a22a41bc415b860e0d142a1835517b6077408e8903088207d200fc2e1060e008c1a285430062174c00c835706aa0d6400782df07de12f437986f506e617cc09d87c301da0f1c26e82c905ae0b544b387e30d9e1ce439b84b51202241447488a9003e0df412882c4803f150c1c5828103a2007c20388390ad205ac056413b90f624042e186cd0a023aca011c2e100320004375815b001e057c22089a30fe20fbc01184690c2e164c3bf878505760b6a011c37705960c1c25e854505be00c42e983570012164c1a4868718f240e40db81a100460ef4639402385960b7c1a4868713460ac413d83770bca12f43f883011ce2008c30b8f230f0a1e2414a82db04f2085c7868385074e04ec17a80ed07a2086a0afc307097a15144d187f105be00c42e9859306920ef42cb815f05da00245d38561056223ac3c28781119a14ac34186a71ade0d6a0afc0eb0b260d2418380310ba6165c2c582ed0c2e119c2b088eb119a057c1ad82bb1805057e34a8dba82b70b8400086eb001e268c0ad815f0d36164c6468507183a15020afc00901d6268c3f8874d0396057c30b878482bf09b4621865c82b7000400c83570fe21f0c07683c71346096c18384bd0a8a0d542f286390062174c3a786eb00de09ec15880f705960ddc220862d0c2e164c2cb81550f120d2417687e30d061acc2fb85f906b60b4c49b86fb09d213b4423856082ab0c1c018896912ce23a4835856505ea026c00190b881ef1a6c3f0401980320c1c1708019060e1bac07b8155081a155a0aac0f7031e1ff400c830702b6167c1a483550dd6003c05887d7037e094c29e8415174e1e24165858d0a150486232834481ef056c37581e7001d00663fe86eb01ee07cc07b85550062056c3fe800106aa1bac2e9800f097a268c2f285e70a8a0af40af81550306063c0cb861d05da06b45d3837702421064190834106720d6c17a80a901461ac416f81c309fa0062090c18f174e0b2c3168377032e0bb42aa83df07ca103c07681bb05ea3dc407f81d7100e3e640d78121063506ee2a28555006202a40dd4155801e268c15e84bd0a8a00042e980f70aaa00c43fe8355083a26f421083df02960bd41a180ed02aa0bb41658377015218b40ddcffb0935057e3fe878919ea18740af417585ea186c4de40f782ea000407b855502b61ff43758265037607b42c987e107ce063c07584a30c462eb465e8c1d0a7a25fc61b41ed837603dc3fe80010dd60b9c0f6859706820afc1c1803f215a06ca173c3e5081606ca0f6c1bb000203dc3fe86eb03da1dfc3c08539056e104410fc813001107b6375826503761ff423481ed056e2f8c17341ed81ee056c00086eb001235740f6834a8377099407b83850aaa056c00086eb0d061a6c35986b106b60d242cb82ed03da00e4076834b029606ec16480a90666375c4468849043e03ec0ae837706b60b246eb888b126a2d5c1aa82cb0c5a0d2417585450a92151c12c87350882131a0ddc7fd05ea0ce403e8fe903f206ec0d7434b81da0bb41aa82cb0c5a0d6c1c287fd0a720ddc689862308c2104c20a83191eca3a9429084490a8a0bac17a83ad09990bae2aa803101520ccc268426581ee056c375800f05be0e741d681e701da0bd40c7819708c20bb40df859301522e9c1a482cb06ee09c425740f78aaa056c3fe86eb01ee14e40ba83930c46003c2d68461082a) (ReplayFast.packedGroup 6 0x196432b81b70292118c18f82f503ca0b245e4414988720314075800902920c8419c842f01520bd20a4c209062e17c4145845112221062088c0670b2e0ddc08883570682308410f41118692019c165868b022225a41fd84ea82230bb42aa888918c6271c0f2810505ea13ac06fc51b2271012600f8001001e1ad42aa803106aa0d4437784d907820fa40a590f101da0d5c1fc80490b260d2406f82cb1cc625a44448c6300521a2c4e385970a360794176810522720bd2082c1db06763eaa014c2cb1cc625bc03b834906a242fc238837706b20d6c15682e306da12841768335080a04e40c2802881bf1a04147880110f22d9a024c14b07f20d5c1f480ed07820d4437786f10dd6119c024848708fe0b2c0838e630d061a343ad896912de0d6c63180771942146c33780c307fe0794808404988ce052c1fc835707d203b41e0855500620d441a490bf05963cd4246835b055a1a5c06f80eb01ca0c5418880c300120bb47478293066a0bd40da8387036e012206fc3c102960fa407683f906a2119c1a490bf05963cd4246835b0d2e0d5c156863901be10e408286750636165c190835b06920d5c1ac82ed06c200e46dd82d911a2212c43b854f1d16088c0e8819d1d95041679a835b0aaa00c433d8b5d041a165c0bb82ed04a6026c2a2832a81bf0d241a8835b0d2e0ab423390bf059612342aa803106b2197432b81b70cea0c6c1908049070e0e2c17a81d1067a075417982ed0112026451d88af022221bc43a87971142233c1c08dbb049a10ec216404987fe22cc43888891d16304c1768e8705e9007e00086eb0032007c02480df001e038e1aa82cb0c5a0d5c3f887d70f860ddc076844104a60f1c0828031060e151407183450be61f8c7598969059223d417a816b1dc20d22071c7f104a60d54165862d0fae1f0c22080e3020a0c1c2a2803101da0e141bb83570b2e0bb40a486230a7a000c17a82c91f6505263f886211e221184037846901d635143c282331e8904161ab87c301da0f1c1bb82cb0b3e16341a483450be61f8c4b488f51cdd038e1ab87c301da0f1c1298377059617bc3f1896912ce23d463180e30b3e0d242c68e6f0689038e3f882530f8603b43eb830702360b2417a800317b63b8429e804706921a0c0b589c7068a07940178f2318e9037e37580010032007c024800f01be038c3f887d7070a0ddc1ab87c304a603b41e381490a8a152c2a8830681c714e403987f10fae1f0c00183b307e2038c02382c105b6067c3c240e38a7201cc19d8317063204140d985190456038a082c33b0a7208c411381ff01c73edc31181050ee5037e375801f001e1fc43eb80010092006406f80090e9a038c00183b30a7a1e143bf82c1047608c45d2817b062d038e16f804905961bac00c800f0fe2007c3eb80df0e9a05441a4868708820d5431682f508aa038c3e1858d01da094c2af834482a314fc3c2877f04de1afc16040e388aa0124000800f01be002422086eb003e1fc41bb835505be1bd437987d7059600641ab8349077a1a1c0df81af01c61f0c65740e384de0e141d3805902ca072c0c6815105da08b411780e2835f1bac00c8049001e007c3f887d708aa0b7c16583490d0e0bd406f874d08820d541c283770dea1bcc31683570f0a14f41d380ed02ca0b241768597068a0ff482140df8092000400784410dd6007c3f883770fae0b7c165801906aa06bc01880df077a06fc0dd82030fe2000c19d853d1e460c5a0ddc2030dd6037c1a487f103761f5c1c286f50de60d5c3e181cb85ea0c1c018862d01da0b240b282ed0886069e83a834482cb0bd407682c9078e0c1c1ac81651112069c12941bf8fe20b7c165835706b60b6c02383a7000603b461482f481bf01bc3f887d70a7e3c8c0df87850532037a0dfc7f10a7e3c8c03787d70516037e06f82530b26133a0ddc6890d0e0d6c1a482b5061106be16f8049059616340d7859f0d0e0d220d7c00f04a601242208355059618b41a2854b0be6167c68d834880930124007419380e203ac30482450b1505c634d817100de250416087810c3e1e0a0b8cba712823adc004853905421e0a0b7c69b174e44a475b8c0712f903a634d859f17d6114c6b682730fb201642c691631a1a17ac0748207058200245d385390f050126000801f00321bac3f887d7012e012418387c304a616340b7817100060ecc2cf853d17d605f40c082f10ae6113c7ca818f067600cc023418f80122e9c43c40338d4e01bc13582c10f0a19cc0da8eeb0065060617d87730c463aec267417d87660bbc0be86a702ff33f407381e082fb45145be41718dd6012418382530002006400f87f10fae025c3e1858d068a152c1b9835701da0f1c1c281490d3637142cf82e51919052617a82c906aa0d6416f83ef08aa1bcc37a814882df01240a6c5a3060d052643d81a6809309c400f86eb0fe21f5c1c280010cc2006402483a504e60ecc13780ed1b8a0bd416f83ef021a0d6c1b583090d4e08fc1208347007d0436164855500620d5c1b3895718c222141a48ffb0b260dca024c5550dd6007c3f880190fae025c1aa8001070a0d5c086853f0a7a0d2402c83a7000604b40a4814d02a203b417a83c7059205bc024835b06ce26ac16f869b1b8a32341088e8c80930bd43a78049199617344a0404985920d242aa803106b20c84024416f85ea)) (q (ReplayFast.packedGroup 6 0x9c00f84d9001e00041aa86eb00e6141400886b500261984503869f228601240f2836b0872115c12984eb068a17cc1b9854306a21bbc378835900521f8c00284a480530da42f985430aaa00c41a886ef0de20d64375896912ce22f401483f90162174c5c284dc805323d44388659036e1554018835106b20db4255820b1346334417680b1025a03e4717803d06ae192410e4013801e13ac1aa82cb003e1ad40138373002214141a2800f09b20004009862d0a86155401883510dde1bc41ac86eb04a617cc01482f5092a034c1ad835707f21a341e381a1009728bc08385d705ae0b5423b842709f100a62f985430aaa00c41ac82c91ff63acc47284a50b5a175c0ad401386aa0b2c316801f0d6a009c1b980110a0a0d142a1855500620d4437786f1001e136400083590ba612f44d185e50bce17cc0d084dd06ae248c4b3864f100e3fb43f1835b024a0bd43ac83c107b60f6425281e503d60b24272831f0086044c055887d018a208a008c6eb0002007c26c807306a2003c013802900920d142aa803106aa0dcc35a80110096004c7a8820d0f8601740da805303a6268a02ec1b104aa441432e4053836a1f74329836d07f22484058404b8f860d6c1a480730a86155401883510dde1bc41ac86eb01da014c32e851704a617cc02e82f506da1c0c16487e507f202c448885d300ca0f043f1804b12d1019617a835b0aaa25fc226841903060bb419080a9014501760db80ed06a20774032405381da0d6c1a4850506a210e432980418a86155401886ef0de20d6412985f300ba11ac00281d1094a20e43f1804112d20bd4474887111ea03fc2b3899f06ae026c04582fd015a10b41c28a3b03460b5405940058aaa00c42eb8113000a1582020c2c90aaa00c40fb8eb311ca02fc2b340118d6a0dcc1a4835100e600a4024835b0d2e0d142aa80310102196432b8c99036e145c0f282530f8603b406182f506da077c16487e507f2015c0298bc908ba0bb4008844d032e0d0c18a8040818703b41a884ab00cb268c069835707f20fc4457803705da0314861405d86b21f0c0768555006217cc148862911ea175c4b4864080931a842924029868a0d241aa82cb1d3624a44408e6f04a5009e2aa801f09b2003c1a8800106aa1bac024860700ca009c033859705960bb439085930f86162c07683770e8e00a47cb865d03b6073c0ec82f50186268c16484cb00ba02c408d835707f22182014c355003e0d4437786f1001e1bac1bb87470a52187c29a86170fae02c41c2800302ca0d5a013c59306b60d54000801f09b2003c02480650c0e01cc03883510dde1bac1a486b501d6009c21c827100520bd409580c501ca0bb401c80f9015210ba095c6070b1500a6014858a81f30cd4199835701a60bd2014c35b0692039417680390aaa031421c86b500620d441aa80d30f860d5c1fc80ed066a00a407c8e67062604ac17e8253013604ca095c00304d611440da80c281f30cd401c80e5018a10e40db865303aa07744578c9901861e54129831308a210bc095819900b2000c0ab402786920d6c2aa803106a20d64375865d036e162c06280e505da00e407c82f501a61f0c0ea835701da030c19a8a3b115e108c21b825310de21d43c984bf07ba24c442486e509f203ec126802681f315540188333015213f46d540eb86920d6c30385550062268c075865d036e077417a85970f86162c17680ed018a00e419980a9059236aa075c4bd0a8a17944d185d306a20d2434b86070a0a15d42aa803106b210e47cb845d0846165c3e182ed0a2203b430b85610a5223ac4778747119a223c3308dbb08fa230c28982f503ba3bf2052c01301a614c405840878aaa00c42e98141097901962aa835108ce123c241848905960d24345837700ca0f0408387e507f21f0c12980ed0a8a408417a833901fe1a8c393839103ba051a032c35106920b2c34580651252233c1bb85050dd602941ad82e30b2e0bb40438dba814b0d441a4868b00ca2d5c4b589291092248c5f4857500620c041ac859705da1d0c1a0833b06ae0fe417a814f217e0f44192835f09f220fc0524049803e0d4426c800f00021bac02480f90b2605240a887470926300417180130cba08e411b822b03b21f0c18e825701d60a7400441518cea161c18f41498692119c2aa80310ff2128c32c865706b606dc21c86970b2e0bb41298dbb0a8a0524468832b10ee02a451d82f506720d5a0a4cf05043d03e62c980f882230d441ad868d06da258c0f281f881f3012400f8001001e1ad426c835106aa1bac1a4811106b605241ab83f902a203e42cb82ec81f3000400f837705960d44156869700921ad42ba855500620d5437786f106b20cd401c8161079e0f440b5893f12d21da466c852d01f216a41ee81bc82d72114631854f04b214320b0c0390d2e041c731847108da25a41518e3906b900a61b483c7005105463758001003e1364007804906aa0d4435a811102920d5c1a4835b0d2e165c17680390b2e0bb419a8661055a1554018830106b21f0c129815101da0f7407584f90012219413d8d3d10da21d45c78849185a0584287414986b60d242aa80310fea094c2cb87c30a8a0bb407680390292054406280eb0012083c78281f906420bd405482c9085e377c6d541518b160c7c107802e82930d6c1a4803904a615141a8869705c6) (ReplayFast.packedGroup 6 0x22c0048d77011a1c7c5d3815904ed023638987f10f023b0c15d810e81171a0c35384c906b501ce4d185e1060e00c425e85d30cc218b43d48731000e0d5c03987c306ae096c1ac80ed034217cc040c593068901ce39887a90c5a12f42f083070a8a268c12d80310ba61b2c000835900e621ec45189330dba436c26287c301da0f1c0d0824d0bf200f203ac68712a501ce4d187130f860d2439887a90c5a12f42f083070a8a268c12d80310ba61b2c000835901da068416485f305ea0d141d98597129e0b7c02ec1dd0043197428882fc800f1fc416587310f521b2c000862d06b201741768007069200842e984bd0bc217944d183ab00620c1c15e8545129e0b7c3e180ed02aa05b4499887b01e60b240ba40218fe23f940398075130e1c441d8819509fa0bd43e180f3137a01f419c82b71a26276c017802080eb034c27882f5059203b2039c34900ba0bb43f887310f5218b403987c30e16094c07680b101a61f5c0f182f5070a0d6c22f868f13fe0d142c683070a8a0baa039c34905be1a1c039806f006101ce032807304e20c1a039c34905be01c6343806f8026094a032c34905be1a1c39887a90d96000431690431a820d142c683bc800f0b2c02e82ed07ea1d3c39887a90d960004316800b0a7e0d6c00380650e16261c16f8d130d12167c2f7859300620c1c1a28543142e11e40378a2f11ae1fa4479892312e22de4783832480df1b2c000805d05da01944c3859f060e164c1a28543006214fc68985ef0e161c447f2800b0c5a1f0c07682ab05920bd419c817f1eb90196005835b0fe2034c3eb84f1005603e417a838501da254416f4007859601743f887310f5218b42e984bd0bc2268c1d5825b057a186c183854500621b2c0008359083a0f042c98345000e17cc07687e31d660b5c16a8967004a071c1ba405d80ba16b41a4405d8fe218b4032891100c60d6c2d18307032e1cc4347806f0fae0174385877b0a720b7c097887309ea0bd2037c5a3060e00c40cb84bd02ce15141a1834f026a0bd416384ac80cb168c1838031032e1c442f281e701a616b427885970bde0bd41a480ed1f1e0d12029c6cb00ea168c18382cb0c5a0d443fa81970bca16b41a4868b00a6017631185ef0b2e39941a240538fea17942d683490d160c1c414862d09f606a4069839d05ea03b41648597034d001e1a282ed0a7e1ff41e083df0202001c09a837f072e3e04068835b133e0cb447d889b061607940f88ef30595012e000835506920b7c18383bd086a003201ec0ed06aa000436f824b0dba0d6413b84c3051a0e2c6f380428043180c19f400980a600240258409084a003c0cb803d003f007c0104053809616b41a8800900961024212800f06fe01740cb87f5007a244412985a3060e1efc1aa800100a61a84647845109aa217202ec37f001e04d417a82c7009605341a882cb06921a2c3d28597068a11cc2a18ea306c9015e3df800080a70d2409a82f5058e0b7c1d48952807b1fd47bf87d70572268a004c4250812012c004800f057e261c3f9803c809704d404f82f480130dfc00485ad07c204d417a82c705be1154375800f0b460ff41de80271a81010606c80d70085009e3df83ee8013009c007813505ea0c9c1768041081210941908b730e2a0ec43fa85e71efe0acc0048d250b5a0b0a024c48f21be148c0f2830d0b1501060208b73001d0106212840906420154007807300e205a40d5403d87620232013c70b001d007e3fe891107620e744c383ab0a7a0fcc7918d9503cd00461d88cd080031bac000801f09b2003c00883070d6a0d443e1825301da009c2c6834506e617cc020807300920d6c2cf83490bc2168c01e82f508620d5c09f80b0808316341b9859f06921ad42f0835100ca0d6c01e82f508620d5c058805500ae116c02e865c807b168c17685e101a6050c1ab81b7115d009e2cf834904a60d541a882cb0d16004e2c6812080230d5400f83510dde1bc426c800f00020d6437585550062009c1a285430022004c1658cbf0f86094c07685f3007a052c020875900960bd406981c501fd012e2f987210c5a150c2aa80310592408443d8eb308f2240425285d702262362020c0ed06a21c84316811112121a8c17a403d8be60d44390862d0a86155401886f106b20d5c1fc83c7034200f402540378be60682009c00f04a6007c00780530bca015c02a86b5004e0dcc375800109b20044009806506b60d141a4854306aa0d4437786f1005200dc32e84390081019603386a11f2a195a01bc1b7068a17cc35a85430aaa00c41a88359042e1a5c02e835707f20ab405a803707d625a401288e910e223d40e88a3b052220e424f8499044a159c19784b680bb052c05281470422077c1cd8317063e1d2c1a1806f01dd014e00f86b5004e0d14375800109b2003c00880130692150c029865d0cae06dc34186a106b6094c02e87f5029602c448885d31346077413681d300c901761a8835707f20ab405a83eb12d221c447a8a3b05220bb424f820b044a0cbc17a4053803e1ad40138373068a1bac00084d9001e004400983490a860d441aa84391f2a019c875835b0ca6094c01480418f86010407640298be6130c237852d0bf623d441a40138d3e450c875843908ae119c3e1825306e60d142aa80310be6004c05885d30c51004e076834506ae0fe41e380608023))) (q (q (ReplayFast.packedGroup 6 0x21ec07982d505ae3c3c23d8b96807b1efc01e404185da02a4198804e807b0d543e1807106a20fe43918041008a1e4c1bf837706ae00041a480ed00c20f1c1ad8697102a24f449d88a112622e3c36e86df185a092412682530bf2131401e404580821f0c03883510e460fe40098357069203b402683c712d2259c4b58889112a318c47380670d161a5c165835b00c20112033c0ed000220541ad804500c20b2c1e6855b03ca0b242cb810505e901863508f3509460a6c292404581da00c407981350ab60b2c02281b703b60bd40048c7c808b1a84024804521d501063e1807106a21c8c1fc801306e60d5c000834901da0c1c1a2804d0a8625ac39688e7008231941ad404186920d141b9872306ae03b4026896918c63a6c16583c70082019c233806104a50106350872306ae03b40268969112a004c183803101e604d40208083166644ec17684ff012101c63e183f9002600c41f0835106ae00041a480ed060e0eec16f83c70d6a26ec48a891d171e24bc5d08e5b185a390c18185b704a501660478163018101062a1872305ea0d5c1ac8009072a04d43ed82c712d2259c4b5896f0a9a23a4444889511ea05cc4738077026e09841e5832304d2010409e827f0ecd009e21d84c508d620ca009c7bf0b3e009c1fc85e100261c2c070822900b204d2009c34900260b7c1aa80710595004e0098455004e0fe43e1834906ae0bd416f800101da0fbc61782c9078e0d6c29b82530b1a25041b983450e3e042204bc71f08ce086201dc35900020d543908276806b04541e24033806a0bb2013c58d004e1efc01985e100761c2c070805981d2038a01dc01308aa1f0c3df835705ea0d1407683ef05920f1c4628252804f16340134035868e00ea013c59f00260d5c1b980330f86009c07683c7068a0bd41a8834904a617cc01a806108620b2c233806706b5009e1ab80ed078e004c17a82c9068a11541298027118900ce2d183950b1a04d4176834501a2030a009c59f01561efc1a4825306aa0b7c01982cb0d0e004a019c59f0a6e02ac02c83f901ca000c05d85a30fca14f43e983b30b1a094c3e185e10f7e025c0c082f1067615cc5be844f1f2a00cc0c740ab80b217843f280b9050902660c280aa80b31efc2f085a30b3e0d5c29b8059013202e41f782df074603b41d98349007e0f842c6834506a200041aa835706e61ad41e3804d042a1d444b4835b1232318c19d8645015a06dc32f40b980060e8c38a845b0fd615ca04cc0990b3e0fbc16f86b506a200041aa83e10b1a0dcc3e180ed078e013410a875112d2036c1ad40998d6a0d44000835520c2167c1ad83490d2e205449d8b8f04a6163437e834480b30bb400083550a6e0d5c02c87f10f86094c07683c701ca0e1400183b3076a1f4c29e859f017216341a483ef068a356404c806112ce25bc237846b126201dc00b83ff0dbe0a7c64540e58fe203841428713130e1c4405e820505fa3f143c340db923232247ec40b58492164204cc3c7176d016605a832106ae168c176833506b603ac02c80b506420d5c07780990b4601542cf80db01760bec2f087e507f2094c29e87110ee616342b786230302147c28140db8bc21f943eb898707f102ee2f0858d068a0d242d187bf07de0b7c1d183b70ae613fc1fc825302fa11042f9854b05961a1c68d4099816a0d5c077832101ca031407c857d074209cc04c8cfd0635026607c80bb016a0e842be8273136e0ed400184e701ea0394062830105b2085c0e683370ae62274227883b0112026406d81590252094a02cc00300b202f417c40f98b3e1f0c17680ed06ae0f1c2a88349016a0d5c07280c5066a0d6c78782cb049e094a077c12705da0cd41ad901b03b6418405e89d300050396072855081d70ecc80a40e586ae094c2808bb681872edc12940b58b460aba059c32906ad02b62208601059502ae0c38648813b1b2c00083590dba027436f40a5860e151401886cb00020d64428887b1d6624d448083db0dbe09dc2eb8178813f04d41bf80ed01e63ad2045c59300c901ce18385450d960b7c00080730596164c045408d878e1f8c0d08967049224c486d408b860e253c1a44073860e00c436583ef05be00043308593077a01cc1ad836b0d4e07f4176803f0ac223ac5a8864b036e0b34121835706420cec17a82c9070e02a42534073877a0d2418380310d960b7c000808a806f1b2c00085d3097a178401883070a8a01cc165808d05be00dc35386a506b60d241de808b9866003201bc6cb011a0fbc04587c301da01cc16584bd0bc20c1c2a289a30e2600c42e987f100020d6401b860f0a7e14e404f83bd06b6057c15d83450f0217cc38f856311ca158201bc6cb011a0fbc04587c301da01cc16589a30e26096c2f08307006212f42e987f10f121dfc15e871f0e820d5c01b82b1005e057a01bc359068a0dcc01b409f93461c4c2f080310ba6183c29f85390096057c1a2408d80e60b2c4d187130fe2185c09d408b80e60b2c4d187130bc21fc40458dc50d36141c64681d302760fb404a408b8f8603b409a83d701e60dfc03982cb097a1784183854513461c4c01885d30fe21b2c00082df07de21ec42d8969122a239404582f5076615ac1ad800d06921a9429f85930efe0d1438f8684811700c4183854501e61b2c1f7885b110a21ec49982df026a03b4000835905b2) (ReplayFast.packedGroup 6 0x94c35a835500021f0c2c980ed060e00c41ac801b069101c6001834d075a024c03380d280830d4410b82f500e218e43df87c304a600041aa86b501da0b242c68031060e151402082cb0c5a21ec3cf80a5000a24cc44785f70bf2093412582490076101c0e48da4808301c42c687c301da094c3df82f500c200242c9859705da018409a86a105920d541ac821700620c1c38285450152010409840718f7e01c42c6830680e301c41f7800105be0bd403a8b7b03fa0d241f082ed016e094a03ac3ef00020b7c17a8135058e164c1a483e116ca094a038c35500020b7c17a82cb0b1a0c1c3e180ed059201c4039c593069101c603a825280d30d3c0cb872680cb17cc4cf8dc70fc5016601a8003075a39f2026c00301a600f401a83ad0fea38f459a8651012a123c2c185bb0c45012e2fa80a713c602fc06a84b08093109c0e384f90181011e21384f9086610b4167806906be0f4c1c680f104960e040e38058808b035c701404187ae19843848ffb090a0124319863503ca43ac64c848d011209ec06e403d8b62000a01ac0030fea0eb407f833903ba18540ca81468067225447a848516ea0a42013cb9317ca000c1d688d716a60bdc2e981b71d5a034a011c7b91235004e1448002800b2fd436f40038f7e0d5401980370002004c183835706b200d401887c301da000c1bb82cb0882094c00285f3068a164c1a4801b05be1c2c071401b8a8a18b43438075088a253c32182d70bae03f448a40058a8a0d5431683c700020d640468eb30fc6175c16a82d712ce24c404e40038f8603b40198355006e004c18380350fe200c4129854500060b64026800500360b7c3858c8d032605ba00dc59306920d5c1c382c900ca11141ad81fd008100161ab83870592004c1838545078e00cc01b80350fe200c41b983450be6001416f870b1b8a32343eb8273087205c438f80a50fc618d4319896912ce23a445088bd0ace0de40538249003500161648357078e189c0328c511d66025c1ad40038f86094c07683550002004c183835706b200d4019874f05ea00f416f804506b6000c2c980af00e60d241dd82ed0bae175434a800d123a247c467898311c206f4140824903820a9c1334003806600d417a804506b600f416f83ef00260c1c3e182530a8a03b41aa803700020d643f8803106e60d142f9804b0fae000c02386830d4a0d241dd8953001a1db400282d505ae245448e80fd1712009c39b8739133e008c2238836809717cc022835b007a0b7c1f78013060e15141ab83c706aa00043f8874f0062261c3e9812d13320bb403888c911e6259c1488b790fc6119c2c0871f11be272c33c83490776012c34185d5130501c61ad854517ca24c446b800d05aa0b5c1a4809d0a7e1a9438f812280cb0d5c1c38627021901562a285d71dc501163538078806b1efc09a839500260c1c1ab835906fe00cc018800106aa015438587c3008a03b407982530a8a00d416584410c5a07a404f811f10f60d6c2fc88851266260413b8d7705e900d600983070fe21c2c01b82530a8a1f5c1c287c301da0d5c1ac80311b8a00f40db82f51826221444f88b91ff600d466383790c6a18cc08b82490db601a42fb851c80ab0d54009830706ae00c41f7805505961f0c0798065068a094c2a2808a80cb03cc07681350a864064032805f8b5a0bb202ac3ef06aa0e54009830706ae0dfc01887c301da03cc02a834504a600c41f78355060e151443d893311ae259c16f8001026a0d5c1ac85930692254c341859705da0abc0b68e3f0205015607985430f3e21f445488bb04a6150c07980ed06b217cc04f80a70e6e1ce427082490db205e42e585d7022a084a026ccaf0b4d01160048bdb016500f65ed811c806700cc2c9803c8067011401e805f00e21f0c3df837307f2004c018835706a20c1c1a2800106aa1ad40768543009a25a44b3896b1112239c02a803305ea0b2c316906a80ab12541ad8335102a0bb434184ab04160154668407180be011401e87c30f7e0d5c07683c700260c1c1a2854306a20d641b983f9006200041aa86b51cb625a44b3896b12de24c4473807700e20b2c31690db21b227ec1cf835b05ea0dbc8a0906107fe1004176800317fe136c04c407186ae03b41e3835107f20dcc1aa8e5b12de01dc4b588e712d223d444488e90d6a00041a28013060e0d6424b80310d3e00cc129849509560d6c66882ad025a1d9c1ff838905221424038403381da0d5c1fc82f506da037c0194071827a042a02fc045007a017c00482af228202ca02fc373008a00f41fc801300620d5c1a88307068a0e5409a87c301da03cc1b2854306b2396c02f896912ce25bc17a88951afe05cc03b8c53202e036406b82ed084e4504429913506b5017e72d896f00ee150c4b3817312d2225444482c707960c8c245880f0a9a21ec6ba80d7084e1244316885310d6017c0c48a2b03f5019e17b81d71345017e15283c90272343a022c7bf007a164c3e18013008a0dcc1fc8357060e1ad41f7834505ea03b4026854320d901161b987c307f2004c018804519220b447aa835906ae00041aa8351060e0b7c16580ed078e01343a8805f12d225ac631839f04fa0f3416782d505ae1162022c3730f8600f424b83f9002600c4330835906ae0d541a883070d6a0b7c1f7834501da150c1e3804d21de1d444b4835b11ea)) (q (ReplayFast.packedGroup 6 0x1efc35a835500160d6c1ac835100620d142d685f3069202943f180290c6618d44b4896712da23a4444889511ea228445e8931008a36040258046803b000c3df835500160d6c3fa87c301da094c00d81350d6a1f5c05883850b2e136c1eb82c9060e00c41a285f3115a02943f1863312d20094444801c801b001c17a801b06a20014005800306a600345b981950075006e00187c301da0b243df86b506aa006c0cb8343007602c40298023078200ca01dc0030fea002c3e9807e8067000c3fa87c301da1efc1aa835904a61f5c058838509b6165c1a285f3014a18cc31a87e312ce22841bc80b506f5008e00187f500160a0a00dc00504a60c1c2a287c301da0b243df835506a200c40068b73025a008c165801b0c5a17e443d89330075008e001800506a200345b981950fea002c38b87d3010a008c19f802f805e10747848811063e161c340402f87ca0c44789802f0b15008e18382ed0152002c1ad83330006001412985450fea1f0c07682c90f7e1ad434f8593068a17cc0988b8f171200463f1899f0782031418f8f090839003618382ed0152002c1ad83330006001412985450fea1f0c07682c90f7e0d54000835900620fd43eb80b1070a136c6eb82eb111a22243168ba110920b2c00683490072303c027805501f605740c5843910aa19740de81b705520924413400d80060ebc002869f0021001e00180050f7e002c385802b06aa001c01b8dc50d363f94006916303bd003600180050e1602c429e87f50fae1a6c7e08789005e10540f340058006002c01183ad0f7e094c1ad83ef001a1ad40028f490f860bb40768019026a03cc1eb832d0b1a0d142f982210dc1006600183ad0bc2034c7a4800b0b1a03fc19c82750081001600687bf0d6a002c201825306aa0fbc00082df06b200c43e1830701da151400c80f3013e216c43d8d41000a17e42fb88e5126610fc126824b04ee010c2eb80a10ac900660118253060e151400687c301da00c400187f50f7e1ad4005840306a20fbc1aa800105be0d6407f8339036e1c9c3228019032e2454176892f02d90036011825300061efc1aa83ef00020b7c005835b0f8604bc01f80ed05da00c40198307026a03cc2a2872510b60d1448a8593001a0d22019c0330006034c0f78fe5025e002c07f8339007a01063838cfd01cd00fe00183ad001617840708fe5130e1c4405e82050f0e0bf201ec003075a007c03e83e5005e06b2019c5e7000604bc005801f1ee20ce403e814b1f32378c81a807b0e823842011c45500461efc17a82df07de17843e180ed00160d6c0e187bf0002168c12982ed066600cc2a5855080670b243cf8ffb111e24541748b8d0c9500b60548c6f1732021a013c4f318dd008e3df845505be0fbc129835500020c1c17a800b06b61514011833305da16b41a4869512a60b743b640238a8a002c1ad84eb03860b247fd8915110a3554637805f0691006e00d8354803f000c19c80ff075a1fcc00581f908320af467e401b8596110431680a4803325a44b389191262191403687b2801700641b9801b005a000c00d87f300320d143df83ef006600c41838543004e04d401182cb001601c41de82f5058e21f45d0892705da065c00f80628067006c00187bf07de00641a287f30f86094c076854b0be6009c09a83d700460b2c353806b08aa002404f8e3f09ad008e3308022804f000c00d87bf1e4e001a011c0770037006c00c8345004600c418385430f7e0d5435a8027026a00fc165803d0d4200243e1825301da17cc1eb87e3006625a201fc019068a18b43e182530be6027a013c01b00060d0401382cb0d424512013c00300361a8c17a87bf0d6a0d540118019068a18b412985f30f8603b416480a48047006c00c83450f7e167c1aa8349004e0b2c01f803d026a0bd400482c704a6152c2f987c30b4603b417683d7004500fe16586a10896000a013c3510d1601ba00dc7bf06aa009c00d82cb05a200641a2825308ca167c1a4402785be0d4400d82cb0e521efc1aa803f0c4a0b443e180ed04a600641a283070a8600c4001834105be17cc05282c905ea009c479896700c900fe00d82cb0f7e0d5416f8019068a0d4439081350c4a094c2a585f30f8603b404f828700da01044b3401b8006006c24e807105ea1f0c07682c908aa00641a283e1007e0d241f0807105ea1f0c07682c908aa0b7c00c834506a20bb43df800106aa0fbc35a82530a9617cc6a08029000a08d421e8016807f1efc00083ef0b460b7c18383bd1f95006e038845500320d143df83ef0d6a094c2a585f30f86027a00cc01906ee00fc00d801900060dfc1008060807f006400182bf06fe0ddc3538b7b007d006e00c82df0f2a1e4c001837706fe08045bd858d03fa01c400083e106920c1c176848105e9006600d8067003200b600187f30d661efc385894d005a01d2033c0030fe60eb41a6819110620e444c380670fad006600c801b00ef1efc003407580060afc3f981ef0366280c14d853d12221eec05840078006001c1aa40198b1a000c00d82bf0d4e002c01f807508aa0b7c18383bd07de006201fc34103fa00fc61340198006006c03a801905ea002c0048135058e1f0c07683d704e21a9c4288d9716a2079432581b7059901d600187f30e7e1bfc48b404192621eca00dc00300820eb42c68e7d008201c43df82df0596) (q (ReplayFast.packedGroup 5 0x1e4c2c987bf0f86094c00083550d6a03b400880130ba6021c25388e5071e24bc2b185f904ed0046005800506b60d2401c825305ea02a419983590f2e1e543c9878b00060e141d780111bae129c0ef81b71116175c0cd8dab126a027406382768027000c002837306fe1fd4003800b0fae1c5c5b98195005e01fa008c00505ea02a4005835b066600243cb87950f160e143e98d8f009d0026002800905da165c1b9400980120c1c002800d8b1a0dca004c00505ea002c1ad82df000e100c02b8c2a800f001400187f306fe002400383ad01fe0ce4006870b0d3607743eb824702a50036002800306fe001c0048373003e0f9c5d3803c80130ddc0024007800a0bd400187bf06aa0dfc005835b0f2a0ddc1b9858d0b2600dc18383491fca165c1768da305be371434d80f704220f8c02840058016000c3fa8007001201a400280030fea001c009800b00120eb41ad87c300b2094c1838545026a03b41768725068a164c00689a30fa20172006c00b00120d6c00180050f7e0d543fa8007075a1f341a887c300b203cc1298013060e151409a8e0d059603b439283450b260d2401c832d07ae1ad41fa80d30e2a2dcc0968195009a026c02d80c5019a032400685ef0b16188c24782c2801b0d6405287e30c6618d44b4842d108a215c29940098006001c1d680050e1600ac06989a3057a07740d28020800f000c00282530fea1f0c3df800b07ea001c2cf85e10b460024488876501620d442c686eb0e2e2dcc1ac835b05ea0d54076834905da0d1409681950d6a00e42a585f3007600a41a9800d023224cc49a88f512d60042006c5f306660b2406786330c6a00343f1896912ce222447a89311b02267c20b80cb002e0122006c3db07b2111c1928cdb0f6d002600280070b461784005813e800f094c3e187bf000e0bd41aa80ed0d6a00342e989a304b6005400481350036098c1eb83070a8a0b241ac85f3014a1f8c31a896912ce25b444488bd008a35dc11e401b86a2094c1838015026a174c176801d1036020200ac003000a1f441d585d304a60c1c2a287f50f7e1ad41a880310016006c0cb8343083618541e08597068a17cc3f1801512cd006e4d1825b0ba6094c3e187bf00160d6c176801b068a164c00ec30705da02a4005835b0666268c12d8003000a1f442e982530a8a1f0c07682c906b20fd41a480a30d2e00e404384a7005a23ac477838f036e2334425865d01f610e40ae8d6f031614bc0a2401b866603b4164830706aa0d642f98027146602940dc88e50c6622e428e828d11b1003600382f5003600240068597000a00745b9812d0f8603b400d813507ae094c18385450592) (ReplayFast.packedGroup 2 0x1e002c002800700020dfc01a8001000a0dfc00c8005000e00041b98003075a0dfc19c800b08060b7c3c983070f2a455c0394001800a00340028377000a0dcc2cb800506e60c1c17a82ed0152002c1ad83330012001c1ac87970f2a)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h60 h62 h63 h108 h112 h122 h123 h125
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3318,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z928,Z3979,Z928,Z928⟩,Z1610,(R u112 Z2409 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3543,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1122 7),Z4051,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1775,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z554,Z3737,Z554,Z554⟩,⟨Z1322,Z4128,Z1322,Z1322⟩,(R u70 Z1951 70),Z2784⟩,⟨⟨Z735,Z3905,Z735,Z735⟩,(R Z1454 u61 61),Z2196,Z2907⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3375,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z975,Z3995,Z975,Z975⟩,Z1639,(R u112 (R u108 Z2479 108) 112)⟩,⟨⟨Z428,Z3591,Z428,Z428⟩,⟨Z1168,Z4070,Z1168,Z1168⟩,(R Z1820 u44 44),Z2677⟩,⟨⟨Z613,Z3784,Z613,Z613⟩,⟨Z1375,(R Z4155 u60 60),Z1375,Z1375⟩,(R u71 Z2000 71),Z2807⟩,⟨⟨(R u1 Z800 1),Z3921,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1513,(R u112 (R u108 Z2261 108) 112),(R u57 Z2954 57)⟩⟩,⟨⟨⟨Z190,Z3432,Z190,Z190⟩,⟨Z1000,Z4015,Z1000,Z1000⟩,Z1704,Z2561⟩,⟨⟨Z469,Z3641,Z469,Z469⟩,⟨Z1210,(R Z4088 u62 62),Z1210,Z1210⟩,Z1860,Z2693⟩,⟨⟨(R u6 Z653 6),Z3829,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1406,Z2060,Z2838⟩,⟨⟨Z858,Z3943,Z858,Z858⟩,Z1534,Z2294,(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3491,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1069 6),Z4033,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1743,Z2594⟩,⟨⟨Z503,Z3690,Z503,Z503⟩,⟨Z1281,Z4108,Z1281,Z1281⟩,(R u6 Z1914 6),(R Z2724 u61 61)⟩,⟨⟨(R u7 Z695 7),Z3875,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1422,(R Z2138 u44 44),Z2880⟩,⟨⟨Z894,Z3959,Z894,Z894⟩,Z1562,(R u112 Z2367 112),(R u63 Z3236 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3323,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,Z3983,Z935,Z935⟩,Z1614,(R u112 Z2415 112)⟩,⟨⟨Z368,Z3566,Z368,Z368⟩,⟨(R u71 Z1139 71),Z4056,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1783,Z2651⟩,⟨⟨(R u108 Z566 108),Z3749,(R u108 Z566 108),(R u108 Z566 108)⟩,⟨Z1346,Z4134,Z1346,Z1346⟩,(R u7 Z1965 7),Z2788⟩,⟨⟨(R Z761 u48 48),Z3909,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1483,Z2214,Z2911⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3382,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z979,Z4001,Z979,Z979⟩,(R u1 Z1649 1),(R u57 Z2496 57)⟩,⟨⟨Z437,Z3596,Z437,Z437⟩,⟨Z1176,(R Z4074 u60 60),Z1176,Z1176⟩,(R Z1825 u44 44),Z2681⟩,⟨⟨(R Z630 u69 69),Z3791,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1380,(R Z4160 u62 62),Z1380,Z1380⟩,Z2005,(R u63 Z2811 63)⟩,⟨⟨(R u1 Z808 1),Z3927,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1518,(R u108 Z2265 108),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3437,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1013,Z4019,Z1013,Z1013⟩,Z1716,Z2565⟩,⟨⟨Z477,Z3653,Z477,Z477⟩,⟨(R u57 Z1223 57),Z4093,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1875 u5 5),Z2699⟩,⟨⟨(R u70 Z667 70),Z3833,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1410,(R u57 Z2074 57),(R Z2854 u127 127)⟩,⟨⟨Z868,Z3947,Z868,Z868⟩,Z1539,(R Z2301 u61 61),(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3501,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1089 70),Z4037,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1747,Z2617⟩,⟨⟨Z516,Z3710,Z516,Z516⟩,⟨Z1293,Z4113,Z1293,Z1293⟩,(R u6 Z1921 6),(R Z2749 u113 113)⟩,⟨⟨(R u7 Z706 7),Z3883,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1428,Z2142,Z2884⟩,⟨⟨Z900,Z3965,Z900,Z900⟩,Z1571,Z2372,(R (R (R Z3290 u48 48) u60 60) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3331,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z945,Z3987,Z945,Z945⟩,Z1624,(R u112 Z2465 112)⟩,⟨⟨Z391,Z3572,Z391,Z391⟩,⟨(R u71 Z1148 71),(R Z4060 u60 60),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1794,Z2659⟩,⟨⟨Z580,Z3763,Z580,Z580⟩,⟨Z1354,(R Z4138 u62 62),Z1354,Z1354⟩,(R u7 Z1976 7),Z2793⟩,⟨⟨Z777,Z3913,Z777,Z777⟩,Z1492,(R u108 Z2252 108),(R u57 Z2918 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3390,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z984,Z4005,Z984,Z984⟩,(R u65 Z1670 65),(R u57 Z2503 57)⟩,⟨⟨Z453,Z3615,Z453,Z453⟩,⟨Z1193,Z4079,Z1193,Z1193⟩,Z1829,Z2685⟩,⟨⟨(R u6 Z638 6),Z3803,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1387,(R Z2033 u48 48),(R u63 Z2817 63)⟩,⟨⟨(R u65 Z824 65),Z3931,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1523,(R u108 Z2269 108),(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3467,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1051 u69 69),Z4023,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1725,Z2580⟩,⟨⟨Z484,Z3660,Z484,Z484⟩,⟨(R u57 Z1231 57),Z4098,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1889,Z2706⟩,⟨⟨(R u70 Z676 70),Z3840,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1414,(R u57 Z2081 57),Z2861⟩,⟨⟨Z876,Z3951,Z876,Z876⟩,(R u63 Z1544 63),(R Z2324 u105 105),(R u125 Z3192 125)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3510,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1099 70),Z4042,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1752,Z2626⟩,⟨⟨Z524,Z3716,Z524,Z524⟩,⟨Z1307,Z4118,Z1307,Z1307⟩,Z1926,Z2757⟩,⟨⟨(R u71 Z720 71),Z3887,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1436,Z2161,Z2889⟩,⟨⟨Z907,Z3969,Z907,Z907⟩,(R Z1584 u127 127),Z2393,(R u112 Z3304 112)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3339,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z954,Z3991,Z954,Z954⟩,Z1635,(R u112 (R u108 Z2473 108) 112)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3578,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1155 71),Z4065,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1800,(R Z2671 u60 60)⟩,⟨⟨(R Z602 u5 5),Z3778,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z4150 u60 60),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u71 Z1993 71),Z2802⟩,⟨⟨Z786,Z3917,Z786,Z786⟩,Z1509,(R u108 Z2257 108),(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z161,Z3415,Z161,Z161⟩,⟨Z992,(R Z4009 u60 60),Z992,Z992⟩,Z1693,Z2541⟩,⟨⟨Z460,Z3620,Z460,Z460⟩,⟨Z1200,Z4084,Z1200,Z1200⟩,(R u108 Z1839 108),Z2689⟩,⟨⟨(R u6 Z647 6),Z3823,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1402,(R u112 Z2045 112),(R u63 Z2821 63)⟩,⟨⟨Z847,(R Z3935 u62 62),Z847,Z847⟩,Z1529,Z2280,(R u108 Z3097 108)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3472,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1056 u69 69),Z4028,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1733,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z493,Z3683,Z493,Z493⟩,⟨Z1269,Z4103,Z1269,Z1269⟩,(R Z1904 u69 69),Z2716⟩,⟨⟨Z686,Z3854,Z686,Z686⟩,Z1418,Z2134,Z2870⟩,⟨⟨Z884,Z3955,Z884,Z884⟩,(R u63 Z1549 63),(R (R Z2353 u48 48) u62 62),(R u63 (R Z3232 u61 61) 63)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3519,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1105,(R Z4046 u62 62),Z1105,Z1105⟩,Z1763,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z550 u44 44),Z3722,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4123,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1944 70),Z2766⟩,⟨⟨(R u71 Z727 71),Z3900,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1450 u61 61),(R Z2191 u44 44),Z2898⟩,⟨⟨Z919,(R Z3973 u60 60),Z919,Z919⟩,Z1597,(R u63 Z2398 63),Z3308⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3319,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z929,Z3980,Z929,Z929⟩,Z1611,(R u112 Z2410 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3546,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1126 7),Z4052,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1777,Z2647⟩,⟨⟨(R u108 Z557 108),Z3739,(R u108 Z557 108),(R u108 Z557 108)⟩,⟨Z1334,(R Z4129 u60 60),Z1334,Z1334⟩,Z1952,Z2785⟩,⟨⟨Z739,Z3906,Z739,Z739⟩,(R Z1475 u89 89),(R u108 Z2201 108),Z2908⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3376,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z976,Z3996,Z976,Z976⟩,Z1640,(R u112 Z2485 112)⟩,⟨⟨Z431,Z3593,Z431,Z431⟩,⟨Z1170,Z4071,Z1170,Z1170⟩,Z1822,Z2678⟩,⟨⟨Z619,Z3786,Z619,Z619⟩,⟨Z1376,(R Z4156 u62 62),Z1376,Z1376⟩,(R u71 Z2002 71),(R u63 Z2808 63)⟩,⟨⟨(R u1 Z802 1),Z3922,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1514,(R u112 (R u108 Z2262 108) 112),(R u57 Z2955 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3433,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1001,Z4016,Z1001,Z1001⟩,Z1705,Z2562⟩,⟨⟨Z472,Z3644,Z472,Z472⟩,⟨Z1212,Z4090,Z1212,Z1212⟩,Z1866,Z2696⟩,⟨⟨Z656,Z3830,Z656,Z656⟩,Z1407,(R u57 Z2067 57),Z2839⟩,⟨⟨Z860,Z3944,Z860,Z860⟩,Z1535,(R Z2297 u61 61),(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3495,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1076 6),Z4034,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1744,Z2601⟩,⟨⟨Z506,Z3696,Z506,Z506⟩,⟨Z1290,Z4109,Z1290,Z1290⟩,(R u6 Z1915 6),(R Z2725 u61 61)⟩,⟨⟨(R u7 Z697 7),Z3880,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1425,(R Z2139 u44 44),Z2881⟩,⟨⟨Z896,Z3960,Z896,Z896⟩,Z1563,(R u112 Z2368 112),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3325,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z937,Z3984,Z937,Z937⟩,Z1615,(R Z2434 u127 127)⟩,⟨⟨(R u1 Z370 1),Z3568,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1142 71),Z4057,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1784,Z2653⟩,⟨⟨(R u108 Z568 108),Z3754,(R u108 Z568 108),(R u108 Z568 108)⟩,⟨Z1347,Z4135,Z1347,Z1347⟩,(R u7 Z1967 7),Z2790⟩,⟨⟨(R Z763 u48 48),Z3910,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1484,(R (R Z2222 u105 105) u123 123),(R u57 Z2914 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3384,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z981,Z4002,Z981,Z981⟩,(R u1 Z1650 1),(R u57 Z2497 57)⟩,⟨⟨Z440,Z3603,Z440,Z440⟩,⟨Z1178,(R Z4075 u62 62),Z1178,Z1178⟩,Z1826,Z2682⟩,⟨⟨(R Z632 u69 69),Z3792,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1381,(R Z4162 u60 60),Z1381,Z1381⟩,Z2011,Z2813⟩,⟨⟨(R u1 Z811 1),Z3928,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1519,(R u112 (R u108 Z2266 108) 112),(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3439,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1019,Z4020,Z1019,Z1019⟩,Z1720,Z2566⟩,⟨⟨Z478,Z3654,Z478,Z478⟩,⟨(R u57 Z1225 57),Z4095,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1879,Z2700⟩,⟨⟨(R u70 Z670 70),Z3835,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1411,(R u57 Z2076 57),(R Z2856 u127 127)⟩,⟨⟨Z870,Z3948,Z870,Z870⟩,Z1540,(R Z2302 u61 61),(R (R u125 Z3155 125) u127 127)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3505,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1091 70),Z4038,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1748,Z2618⟩,⟨⟨Z519,Z3712,Z519,Z519⟩,⟨Z1294,Z4114,Z1294,Z1294⟩,(R u6 Z1923 6),Z2753⟩,⟨⟨Z709,Z3884,Z709,Z709⟩,Z1430,(R Z2143 u44 44),Z2886⟩,⟨⟨Z902,Z3966,Z902,Z902⟩,Z1572,Z2374,Z3301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3333,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z947,Z3988,Z947,Z947⟩,Z1625,(R u112 (R u108 Z2466 108) 112)⟩,⟨⟨(R u65 Z396 65),Z3574,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1150 71),(R Z4061 u62 62),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1795,Z2660⟩,⟨⟨Z590,Z3774,Z590,Z590⟩,⟨Z1356,Z4147,Z1356,Z1356⟩,(R u7 Z1978 7),Z2794⟩,⟨⟨(R u112 Z778 112),Z3914,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1493,(R u112 (R u108 Z2254 108) 112),(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3403,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z986,Z4006,Z986,Z986⟩,(R u65 Z1673 65),(R u57 Z2505 57)⟩,⟨⟨Z454,Z3616,Z454,Z454⟩,⟨Z1194,Z4080,Z1194,Z1194⟩,(R u108 Z1833 108),Z2686⟩,⟨⟨(R u6 Z641 6),Z3805,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1389,(R Z2035 u48 48),Z2818⟩,⟨⟨(R u65 Z830 65),Z3932,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1525,(R u108 Z2273 108),(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3469,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1053 u69 69),Z4025,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1727,Z2583⟩,⟨⟨Z486,Z3665,Z486,Z486⟩,⟨(R u57 Z1232 57),(R Z4099 u60 60),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1900 u69 69),Z2707⟩,⟨⟨(R u70 Z677 70),Z3841,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1415,(R u57 Z2083 57),Z2862⟩,⟨⟨Z878,Z3952,Z878,Z878⟩,Z1545,Z2329,(R u125 Z3193 125)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3512,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1100 70),Z4043,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1754,Z2627⟩,⟨⟨Z525,Z3718,Z525,Z525⟩,⟨Z1309,Z4119,Z1309,Z1309⟩,(R u70 Z1935 70),Z2759⟩,⟨⟨(R u71 Z721 71),Z3888,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1439,(R (R Z2168 u105 105) u122 122),Z2891⟩,⟨⟨Z909,Z3970,Z909,Z909⟩,(R Z1586 u127 127),(R u63 Z2394 63),Z3305⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3341,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z955,Z3992,Z955,Z955⟩,Z1636,(R u112 (R u108 Z2474 108) 112)⟩,⟨⟨Z421,Z3579,Z421,Z421⟩,⟨(R u71 Z1156 71),Z4066,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1802,Z2674⟩,⟨⟨Z607,Z3780,Z607,Z607⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4151 u62 62),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u71 Z1994 71),Z2803⟩,⟨⟨Z792,Z3918,Z792,Z792⟩,Z1510,(R u108 Z2258 108),(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z187,Z3422,Z187,Z187⟩,⟨Z995,(R Z4010 u60 60),Z995,Z995⟩,Z1695,Z2547⟩,⟨⟨Z463,Z3623,Z463,Z463⟩,⟨Z1202,Z4085,Z1202,Z1202⟩,(R u108 Z1840 108),Z2690⟩,⟨⟨(R u6 Z648 6),Z3826,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1403,Z2049,(R u63 Z2823 63)⟩,⟨⟨Z849,(R Z3936 u62 62),Z849,Z849⟩,Z1530,Z2285,(R u108 Z3098 108)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3479,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1057,(R Z4029 u60 60),Z1057,Z1057⟩,Z1736,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z495,Z3684,Z495,Z495⟩,⟨Z1271,Z4104,Z1271,Z1271⟩,Z1905,Z2719⟩,⟨⟨(R u7 Z688 7),Z3861,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1419,Z2135,Z2872⟩,⟨⟨Z886,Z3956,Z886,Z886⟩,(R u63 Z1550 63),(R u112 Z2358 112),(R u63 (R Z3233 u61 61) 63)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3530,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1110,Z4048,Z1110,Z1110⟩,Z1769,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z551 u44 44),Z3724,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4125,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1947 70),(R Z2779 u62 62)⟩,⟨⟨(R u71 Z729 71),Z3902,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1451 u61 61),(R Z2193 u44 44),Z2901⟩,⟨⟨Z921,(R Z3974 u60 60),Z921,Z921⟩,Z1607,(R u63 Z2399 63),(R u112 Z3309 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3320,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z931,Z3981,Z931,Z931⟩,Z1612,(R u112 Z2412 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3563,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1127 7),Z4053,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1778,Z2648⟩,⟨⟨(R u108 Z560 108),Z3741,(R u108 Z560 108),(R u108 Z560 108)⟩,⟨Z1344,(R Z4130 u62 62),Z1344,Z1344⟩,Z1958,Z2786⟩,⟨⟨Z745,Z3907,Z745,Z745⟩,Z1481,(R u108 Z2203 108),Z2909⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3378,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z977,Z3997,Z977,Z977⟩,(R u1 Z1644 1),(R u57 Z2490 57)⟩,⟨⟨Z433,Z3594,Z433,Z433⟩,⟨Z1172,Z4072,Z1172,Z1172⟩,(R Z1823 u44 44),Z2679⟩,⟨⟨(R Z627 u69 69),Z3787,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1377,Z4158,Z1377,Z1377⟩,(R u71 Z2003 71),Z2809⟩,⟨⟨(R u1 Z804 1),Z3925,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1516,(R u108 Z2263 108),(R u57 Z2956 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3434,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1002,Z4017,Z1002,Z1002⟩,Z1707,Z2563⟩,⟨⟨Z474,Z3651,Z474,Z474⟩,⟨Z1213,Z4091,Z1213,Z1213⟩,Z1869,Z2697⟩,⟨⟨(R u70 Z661 70),Z3831,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1408,(R u57 Z2070 57),Z2844⟩,⟨⟨Z863,Z3945,Z863,Z863⟩,Z1537,(R Z2299 u61 61),(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3498,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1077 6),Z4035,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1745,Z2615⟩,⟨⟨Z510,Z3707,Z510,Z510⟩,⟨Z1291,(R Z4110 u60 60),Z1291,Z1291⟩,(R u6 Z1918 6),(R Z2726 u61 61)⟩,⟨⟨(R u7 Z701 7),Z3881,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1426,(R Z2140 u44 44),Z2882⟩,⟨⟨Z898,Z3961,Z898,Z898⟩,Z1565,(R u112 Z2369 112),Z3264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3327,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z939,Z3985,Z939,Z939⟩,Z1616,(R u112 (R u108 Z2462 108) 112)⟩,⟨⟨(R u1 Z373 1),Z3569,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1144 71),Z4058,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1786,Z2654⟩,⟨⟨(R u108 Z572 108),Z3756,(R u108 Z572 108),(R u108 Z572 108)⟩,⟨Z1348,Z4136,Z1348,Z1348⟩,(R u7 Z1971 7),Z2791⟩,⟨⟨(R u112 Z769 112),Z3911,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1486,(R u112 (R u108 Z2250 108) 112),(R u57 Z2916 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3385,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z982,Z4003,Z982,Z982⟩,(R u1 Z1653 1),(R u57 Z2499 57)⟩,⟨⟨Z442,Z3613,Z442,Z442⟩,⟨Z1181,Z4077,Z1181,Z1181⟩,(R u108 Z1827 108),Z2683⟩,⟨⟨Z633,Z3793,Z633,Z633⟩,⟨Z1383,(R Z4163 u62 62),Z1383,Z1383⟩,Z2017,(R u63 Z2814 63)⟩,⟨⟨Z814,Z3929,Z814,Z814⟩,Z1520,(R u112 (R u108 Z2267 108) 112),(R u63 (R u57 Z3012 57) 63)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3443,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1022,Z4021,Z1022,Z1022⟩,Z1722,Z2567⟩,⟨⟨Z480,Z3656,Z480,Z480⟩,⟨(R u57 Z1226 57),Z4096,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1880,Z2703⟩,⟨⟨(R u70 Z673 70),Z3837,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1412,(R u57 Z2078 57),(R Z2858 u127 127)⟩,⟨⟨Z873,Z3949,Z873,Z873⟩,(R u63 Z1541 63),(R u125 Z2305 125),(R u125 Z3186 125)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3508,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1095 70),Z4039,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1749,Z2619⟩,⟨⟨Z521,Z3713,Z521,Z521⟩,⟨Z1295,Z4116,Z1295,Z1295⟩,(R u6 Z1924 6),Z2754⟩,⟨⟨(R u71 Z714 71),Z3885,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1431,(R u108 Z2154 108),Z2887⟩,⟨⟨Z903,Z3967,Z903,Z903⟩,(R Z1582 u127 127),Z2380,(R u112 Z3302 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3335,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z950,Z3989,Z950,Z950⟩,Z1627,(R u112 (R u108 Z2467 108) 112)⟩,⟨⟨(R u65 Z399 65),Z3575,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1152 71),Z4063,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1798,Z2663⟩,⟨⟨Z596,Z3775,Z596,Z596⟩,⟨Z1365,Z4148,Z1365,Z1365⟩,Z1979,Z2796⟩,⟨⟨(R u112 Z781 112),Z3915,(R u112 Z781 112),(R u112 Z781 112)⟩,(R Z1507 u62 62),(R u112 (R u108 Z2255 108) 112),(R u57 Z2921 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3408,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z988,Z4007,Z988,Z988⟩,(R u65 Z1679 65),(R u57 Z2506 57)⟩,⟨⟨Z457,Z3617,Z457,Z457⟩,⟨Z1196,Z4081,Z1196,Z1196⟩,(R u108 Z1836 108),Z2687⟩,⟨⟨(R u6 Z642 6),Z3806,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1392,(R u112 Z2039 112),Z2819⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z3933 u60 60),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1526,Z2276,(R u108 Z3095 108)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3470,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1054 u69 69),Z4026,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1730,Z2586⟩,⟨⟨Z487,Z3670,Z487,Z487⟩,⟨(R u57 Z1234 57),(R Z4100 u62 62),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1901 u69 69),Z2710⟩,⟨⟨(R u70 Z679 70),Z3843,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1416,Z2117,Z2867⟩,⟨⟨Z880,Z3953,Z880,Z880⟩,Z1546,Z2334,(R u125 Z3194 125)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3514,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1102 70),Z4044,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1758,Z2630⟩,⟨⟨Z527,Z3719,Z527,Z527⟩,⟨Z1312,(R Z4120 u60 60),Z1312,Z1312⟩,(R u70 Z1938 70),Z2760⟩,⟨⟨(R u71 Z723 71),Z3891,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1445,Z2170,Z2892⟩,⟨⟨Z913,Z3971,Z913,Z913⟩,Z1587,Z2395,(R u112 Z3306 112)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3372,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z973,Z3993,Z973,Z973⟩,Z1637,(R u112 Z2476 112)⟩,⟨⟨Z424,Z3581,Z424,Z424⟩,⟨Z1158,Z4067,Z1158,Z1158⟩,Z1803,Z2675⟩,⟨⟨Z609,Z3782,Z609,Z609⟩,⟨(R Z1373 u123 123),Z4153,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1997 71),Z2804⟩,⟨⟨(R u1 Z795 1),Z3919,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1511,(R u108 Z2259 108),(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z188,Z3424,Z188,Z188⟩,⟨Z998,(R Z4011 u62 62),Z998,Z998⟩,Z1696,Z2554⟩,⟨⟨Z466,Z3629,Z466,Z466⟩,⟨Z1204,Z4086,Z1204,Z1204⟩,Z1848,Z2691⟩,⟨⟨(R u6 Z650 6),Z3827,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1404,(R u112 Z2051 112),(R u63 Z2824 63)⟩,⟨⟨Z854,Z3940,Z854,Z854⟩,Z1531,Z2287,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3488,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1063 6),(R Z4030 u62 62),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1741,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z496,Z3688,Z496,Z496⟩,⟨Z1272,Z4106,Z1272,Z1272⟩,(R u6 Z1909 6),(R Z2721 u61 61)⟩,⟨⟨(R u7 Z691 7),Z3866,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1420,Z2136,Z2874⟩,⟨⟨Z889,Z3957,Z889,Z889⟩,(R u63 Z1553 63),(R u112 Z2359 112),(R u63 (R Z3234 u61 61) 63)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3534,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1116 7),Z4049,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1772,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z552 u44 44),Z3733,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4126,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1949 70),Z2780⟩,⟨⟨(R u71 Z730 71),Z3903,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1452 u61 61),(R Z2194 u44 44),Z2904⟩,⟨⟨Z924,(R Z3975 u62 62),Z924,Z924⟩,Z1608,(R u63 Z2401 63),(R u112 Z3310 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3321,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z933,Z3982,Z933,Z933⟩,Z1613,(R u112 Z2413 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3564,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1132,Z4054,Z1132,Z1132⟩,Z1780,Z2650⟩,⟨⟨(R u108 Z562 108),Z3743,(R u108 Z562 108),(R u108 Z562 108)⟩,⟨Z1345,Z4133,Z1345,Z1345⟩,(R u7 Z1962 7),Z2787⟩,⟨⟨Z751,Z3908,Z751,Z751⟩,Z1482,(R u108 Z2205 108),Z2910⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3380,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z978,Z3998,Z978,Z978⟩,(R u1 Z1647 1),(R u57 Z2493 57)⟩,⟨⟨Z434,Z3595,Z434,Z434⟩,⟨Z1174,Z4073,Z1174,Z1174⟩,(R Z1824 u44 44),Z2680⟩,⟨⟨(R Z628 u69 69),Z3789,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1378,(R Z4159 u60 60),Z1378,Z1378⟩,(R u71 Z2004 71),Z2810⟩,⟨⟨(R u1 Z806 1),Z3926,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1517,(R u108 Z2264 108),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3436,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1003,Z4018,Z1003,Z1003⟩,Z1710,Z2564⟩,⟨⟨Z475,Z3652,Z475,Z475⟩,⟨(R u57 Z1220 57),Z4092,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1874 u5 5),Z2698⟩,⟨⟨(R u70 Z664 70),Z3832,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1409,(R u57 Z2072 57),(R Z2853 u127 127)⟩,⟨⟨Z866,Z3946,Z866,Z866⟩,(R u63 Z1538 63),(R Z2300 u61 61),(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3500,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1079,Z4036,Z1079,Z1079⟩,Z1746,Z2616⟩,⟨⟨Z512,Z3708,Z512,Z512⟩,⟨Z1292,(R Z4111 u62 62),Z1292,Z1292⟩,(R u6 Z1920 6),(R u125 Z2728 125)⟩,⟨⟨(R u7 Z704 7),Z3882,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1427,(R Z2141 u44 44),Z2883⟩,⟨⟨Z899,Z3962,Z899,Z899⟩,Z1566,(R u112 Z2371 112),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3328,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z942,Z3986,Z942,Z942⟩,Z1619,(R u112 Z2463 112)⟩,⟨⟨(R u1 Z379 1),Z3570,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1146 71),Z4059,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1789,Z2657⟩,⟨⟨Z574,Z3757,Z574,Z574⟩,⟨Z1353,(R Z4137 u60 60),Z1353,Z1353⟩,(R u7 Z1973 7),Z2792⟩,⟨⟨(R u112 Z775 112),Z3912,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1487,(R u108 Z2251 108),(R u57 Z2917 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3386,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z983,Z4004,Z983,Z983⟩,Z1661,(R u57 Z2502 57)⟩,⟨⟨Z450,Z3614,Z450,Z450⟩,⟨Z1186,Z4078,Z1186,Z1186⟩,Z1828,Z2684⟩,⟨⟨(R u6 Z635 6),Z3801,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1386,(R (R Z4165 u60 60) u62 62),Z1386,Z1386⟩,Z2023,(R u63 Z2815 63)⟩,⟨⟨(R u65 Z821 65),Z3930,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1522,(R u112 (R u108 Z2268 108) 112),(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3451,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1027 u5 5),Z4022,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1724,Z2579⟩,⟨⟨Z481,Z3658,Z481,Z481⟩,⟨(R u57 Z1229 57),Z4097,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1883,Z2704⟩,⟨⟨(R u70 Z674 70),Z3839,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1413,(R u57 Z2080 57),Z2859⟩,⟨⟨Z875,Z3950,Z875,Z875⟩,(R u63 Z1543 63),(R u125 Z2318 125),(R u125 Z3188 125)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3509,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1097 70),Z4041,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1751,Z2620⟩,⟨⟨Z522,Z3715,Z522,Z522⟩,⟨Z1306,Z4117,Z1306,Z1306⟩,(R u6 Z1925 6),Z2756⟩,⟨⟨(R u71 Z717 71),Z3886,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1433,(R u108 Z2158 108),Z2888⟩,⟨⟨Z905,Z3968,Z905,Z905⟩,(R Z1583 u127 127),Z2382,Z3303⟩⟩⟩,⟨⟨⟨⟨Z35,Z3337,Z35,Z35⟩,⟨Z951,Z3990,Z951,Z951⟩,Z1634,(R u112 (R u108 Z2472 108) 112)⟩,⟨⟨(R u65 Z405 65),Z3577,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1153 71),Z4064,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1799,Z2666⟩,⟨⟨Z599,Z3776,Z599,Z599⟩,⟨(R (R Z1370 u89 89) u123 123),Z4149,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u71 Z1991 71),Z2797⟩,⟨⟨(R u112 Z784 112),Z3916,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1508,(R u112 (R u108 Z2256 108) 112),(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3412,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z990,Z4008,Z990,Z990⟩,(R (R Z1687 u105 105) u113 113),Z2511⟩,⟨⟨Z459,Z3619,Z459,Z459⟩,⟨Z1198,Z4083,Z1198,Z1198⟩,Z1837,Z2688⟩,⟨⟨(R u6 Z644 6),Z3817,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1399 u60 60),Z2043,(R u63 Z2820 63)⟩,⟨⟨Z845,(R Z3934 u60 60),Z845,Z845⟩,Z1528,Z2278,Z3096⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3471,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1055 u69 69),Z4027,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1731,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z490,Z3671,Z490,Z490⟩,⟨(R u57 Z1235 57),Z4102,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1903 u69 69),Z2713⟩,⟨⟨Z682,Z3847,Z682,Z682⟩,Z1417,Z2126,Z2869⟩,⟨⟨Z882,Z3954,Z882,Z882⟩,(R u63 Z1547 63),Z2336,(R Z3210 u122 122)⟩⟩,⟨⟨⟨Z315,Z3515,Z315,Z315⟩,⟨(R u70 Z1103 70),(R Z4045 u60 60),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1760,Z2639⟩,⟨⟨Z528,Z3721,Z528,Z528⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4121 u62 62),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u70 Z1941 70),Z2765⟩,⟨⟨(R u71 Z726 71),Z3896,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1449,Z2183,Z2897⟩,⟨⟨Z916,Z3972,Z916,Z916⟩,Z1595,(R u63 Z2396 63),(R u112 Z3307 112)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3373,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z974,Z3994,Z974,Z974⟩,Z1638,(R u112 (R u108 Z2478 108) 112)⟩,⟨⟨Z425,Z3589,Z425,Z425⟩,⟨Z1163,Z4068,Z1163,Z1163⟩,Z1806,Z2676⟩,⟨⟨Z612,Z3783,Z612,Z612⟩,⟨(R (R Z1374 u89 89) u123 123),Z4154,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u71 Z1999 71),Z2806⟩,⟨⟨(R u1 Z798 1),Z3920,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1512,(R u112 (R u108 Z2260 108) 112),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨⟨Z189,Z3425,Z189,Z189⟩,⟨Z999,(R Z4012 u62 62),Z999,Z999⟩,Z1701,Z2557⟩,⟨⟨Z468,Z3635,Z468,Z468⟩,⟨Z1207,(R Z4087 u60 60),Z1207,Z1207⟩,Z1852,Z2692⟩,⟨⟨(R u6 Z651 6),Z3828,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1405,(R u112 Z2054 112),Z2833⟩,⟨⟨Z856,Z3942,Z856,Z856⟩,Z1532,Z2291,(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3489,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1067 6),Z4032,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1742,(R Z2593 u122 122)⟩,⟨⟨Z500,Z3689,Z500,Z500⟩,⟨Z1274,Z4107,Z1274,Z1274⟩,(R u6 Z1912 6),(R Z2722 u61 61)⟩,⟨⟨(R u7 Z694 7),Z3868,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1421,Z2137,Z2875⟩,⟨⟨Z892,Z3958,Z892,Z892⟩,Z1561,(R u112 Z2366 112),(R u63 (R Z3235 u61 61) 63)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3539,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1118 7),Z4050,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1774,(R Z2645 u123 123)⟩,⟨⟨(R Z553 u44 44),Z3735,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R Z1321 u122 122),Z4127,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1950 70),Z2781⟩,⟨⟨(R u71 Z732 71),Z3904,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1453 u61 61),(R Z2195 u44 44),Z2906⟩,⟨⟨Z926,(R Z3976 u62 62),Z926,Z926⟩,Z1609,(R Z2404 u48 48),Z3317⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
