import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2467179 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16980345020) (lf 155653) (lf 155653)) (node (lf 89464347826477860678582280) (lf 15033171975) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 9371810785588751483038) (lf 140202833862875)) (node (node (lf 270353) (lf 3195157) (lf 270353) (lf 270353)) (node (lf 11745452199) (lf 138548666662936) (lf 11745452199) (lf 11745452199)) (lf 118211393167559) (lf 128108608413863)) (node (node (lf 828750302635262088) (lf 3547567) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 31339772813353) (lf 123158187999296) (lf 31339772813353) (lf 31339772813353)) (lf 6375989319) (lf 13355929156955920744490)) (node (node (lf 2617548835) (lf 3219847) (lf 2617548835) (lf 2617548835)) (node (lf 68723570860085) (lf 131957099724906) (lf 68723570860085) (lf 68723570860085)) (lf 8120967253) (lf 140203907735787))) (node (node (node (lf 303109) (lf 8523817073) (lf 303109) (lf 303109)) (node (lf 58827831877675) (lf 10200743953) (lf 58827831877675) (lf 58827831877675)) (lf 106115288670369) (lf 9371950412022486253726)) (node (node (lf 10403111059) (lf 3178789) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766697) (lf 138549740404776) (lf 106114751766697) (lf 106114751766697)) (lf 128107132035269) (lf 62129454227529)) (node (node (lf 120409073901723) (lf 3473749) (lf 120409073901723) (lf 120409073901723)) (node (lf 66524816023593) (lf 136352864600136) (lf 66524816023593) (lf 66524816023593)) (lf 123709085573321) (lf 59930565189709)) (node (node (lf 55528357437477) (lf 11275378728) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021045) (lf 12765570287405265141786) (lf 1974385))) (node (node (node (lf 79791760533807327459983364) (lf 3162371) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1053944579064430763) (lf 14362484822) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13624713411) (lf 7181492323)) (node (node (lf 810733705035423876) (lf 3244331) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 3959840787) (lf 139650057355316) (lf 3959840787) (lf 3959840787)) (lf 113813212455107) (lf 136904835915977)) (node (node (lf 12684861589) (lf 3514795) (lf 12684861589) (lf 12684861589)) (node (lf 136901614280857) (lf 126458199326806) (lf 136901614280857) (lf 136901614280857)) (lf 5839151123) (lf 139104127639781)) (node (node (lf 6641602578041397330052) (lf 15435874309) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1564735) (lf 68725718605909) (lf 1085498367919390896))) (node (node (node (lf 253969) (lf 3227913) (lf 253969) (lf 253969)) (node (lf 12684992677) (lf 17046839422) (lf 12684992677) (lf 12684992677)) (lf 8412634141899923931268) (lf 130307766132901)) (node (node (lf 7896026202252887867526) (lf 3473719) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103366241058964) (lf 109963645616186) (lf 103366241058964) (lf 103366241058964)) (lf 7315529805) (lf 9150634525732254580904)) (node (node (lf 14966579355) (lf 3441003) (lf 14966579355) (lf 14966579355)) (node (lf 105016045559979) (lf 128657893703776) (lf 105016045559979) (lf 105016045559979)) (lf 52232641470487) (lf 9298226494919463764140)) (node (node (lf 127004935774371) (lf 12080021511) (lf 127004935774371) (lf 127004935774371)) (lf 106115691405487) (lf 1135028616763637916) (lf 1761463)))) (node (node (node (node (lf 1204357) (lf 8523735103) (lf 1204357) (lf 1204357)) (node (lf 128104447402121) (lf 15435874311) (lf 128104447402121) (lf 128104447402121)) (lf 35738356260913) (lf 123710025162911)) (node (node (lf 1450129) (lf 3227927) (lf 1450129) (lf 1450129)) (node (lf 16040452263) (lf 102265856147496) (lf 16040452263) (lf 16040452263)) (lf 7896134315035445444742) (lf 1908841)) (node (node (lf 50031738724379) (lf 3227975) (lf 50031738724379) (lf 50031738724379)) (node (lf 35737953558553) (lf 131954281152576) (lf 35737953558553) (lf 35737953558553)) (lf 14966989007) (lf 131407411765419)) (node (node (lf 3422871587) (lf 3441021) (lf 3422871587) (lf 3422871587)) (node (lf 68723839311925) (lf 136355548954736) (lf 68723839311925) (lf 68723839311925)) (lf 8120868889) (lf 132507192058063))) (node (node (node (lf 1351813) (lf 8523751489) (lf 1351813) (lf 1351813)) (node (lf 10994736874783114616866) (lf 12080021521) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 869299194305052832) (lf 123710025113761)) (node (node (lf 46731190509587) (lf 3309861) (lf 46731190509587) (lf 46731190509587)) (node (lf 7084346957107568115856) (lf 105565196386356) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1044949476249747652) (lf 57731139051561)) (node (node (lf 981886983818403986) (lf 3490135) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 101717107974297) (lf 14630469716) (lf 101717107974297) (lf 101717107974297)) (lf 132505178579145) (lf 68727060930661)) (node (node (lf 88255274378863047984037892) (lf 12483338298) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115557138589) (lf 122610245001371) (lf 132507192107241))) (node (node (node (lf 7379454313395251101828) (lf 3227907) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4094009387) (lf 15033573472) (lf 4094009387) (lf 4094009387)) (lf 55530236715075) (lf 7181459491)) (node (node (lf 47830836387863) (lf 3211569) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339638579221) (lf 12214501430) (lf 31339638579221) (lf 31339638579221)) (lf 129206375243971) (lf 132506789388489)) (node (node (lf 1302559) (lf 3457381) (lf 1302559) (lf 1302559)) (node (lf 136901614182553) (lf 138552827412566) (lf 136901614182553) (lf 136901614182553)) (lf 5704933445) (lf 139104127639725)) (node (node (lf 8412526040113757855876) (lf 16107044869) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 35738356211759) (lf 68725987057749) (lf 811059))) (node (node (node (lf 9961593105864873607174) (lf 3260685) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1433647) (lf 102264782405656) (lf 1433647) (lf 1433647)) (lf 1630279) (lf 1062977070777794724)) (node (node (lf 1677893641) (lf 3211577) (lf 1677893641) (lf 1677893641)) (node (lf 11437260579666835947542) (lf 123157785346106) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 13758980293) (lf 61030211084363)) (node (node (lf 8191210140627843104918) (lf 3342701) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 104466222637226) (lf 139653010145376) (lf 104466222637226) (lf 104466222637226)) (lf 122060220711062) (lf 69826572574827)) (node (node (lf 100617059360931) (lf 12482723847) (lf 100617059360931) (lf 100617059360931)) (lf 106115691372703) (lf 69825498701915) (lf 8121032761)))) (node (node (node (node (lf 1335431) (lf 17114718399) (lf 1335431) (lf 1335431)) (node (lf 128104984289417) (lf 16107044871) (lf 128104984289417) (lf 128104984289417)) (lf 106115691421873) (lf 140202699612375)) (node (node (lf 3422724115) (lf 3244315) (lf 3422724115) (lf 3422724115)) (node (lf 62126769446953) (lf 117659019165736) (lf 62126769446953) (lf 62126769446953)) (lf 8486466157489704943750) (lf 57731273498665)) (node (node (lf 10404368998033204142098) (lf 3195211) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 66524279136281) (lf 13422461000) (lf 66524279136281) (lf 66524279136281)) (lf 16040714443) (lf 129758144315562)) (node (node (lf 11476967587) (lf 3383707) (lf 11476967587) (lf 11476967587)) (node (lf 68723570810909) (lf 139654620758136) (lf 68723570810909) (lf 68723570810909)) (lf 1794139) (lf 131407411994831))) (node (node (node (lf 319495) (lf 8389599297) (lf 319495) (lf 319495)) (node (lf 129204227498147) (lf 12482723857) (lf 129204227498147) (lf 129204227498147)) (lf 4765294659) (lf 123709958095008)) (node (node (lf 46732801187861) (lf 3227943) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421747) (lf 119858847760436) (lf 3691421747) (lf 3691421747)) (lf 1044949476249747592) (lf 108807751488355205487820872)) (node (node (lf 4093878293) (lf 3440987) (lf 4093878293) (lf 4093878293)) (node (lf 101717107875993) (lf 15704342612) (lf 101717107875993) (lf 101717107875993)) (lf 8855378520966094717072) (lf 68726792429645)) (node (node (lf 125905424130211) (lf 688133) (lf 125905424130211) (lf 125905424130211)) (lf 139100905971885) (lf 999920078253801626) (lf 132507192074417))) (node (node (node (lf 9887797121271134814212) (lf 3350935) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7315365933) (lf 15436226662) (lf 7315365933) (lf 7315365933)) (lf 55531042086981) (lf 57731139018789)) (node (node (lf 84023517438318590189256710) (lf 3391797) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11363464596172608782356) (lf 125356540198966) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129207314800843) (lf 128108474212521)) (node (node (lf 6375858207) (lf 3408231) (lf 6375858207) (lf 6375858207)) (node (lf 9150449853405433495704) (lf 126458467762266) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 6241820741) (lf 139104396091597)) (node (node (lf 56628003282983) (lf 16912449541) (lf 56628003282983) (lf 56628003282983)) (lf 34638576148511) (lf 123709890977997) (lf 2040039))) (node (node (node (lf 1302663) (lf 3211535) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 117657945423896) (lf 3154468903) (lf 3154468903)) (lf 56630151012419) (lf 13208364209916567371846)) (node (node (lf 101715631349909) (lf 3506491) (lf 101715631349909) (lf 101715631349909)) (node (lf 12819308727) (lf 131953878499386) (lf 12819308727) (lf 12819308727)) (lf 14832771277) (lf 59930564976683)) (node (node (lf 123705863954585) (lf 3391859) (lf 123705863954585) (lf 123705863954585)) (node (lf 104466155389082) (lf 136354743648356) (lf 104466155389082) (lf 104466155389082)) (lf 5839167513) (lf 69826438324327)) (node (node (lf 8486322021408760414342) (lf 13422362631) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 105015911309487) (lf 52232909938719) (lf 2072701)))) (node (node (node (node (lf 1597603) (lf 8523849849) (lf 1597603) (lf 1597603)) (node (lf 8560118005452542083208) (lf 16912449543) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691323553) (lf 140202699579599)) (node (node (lf 5570256915) (lf 3293473) (lf 5570256915) (lf 5570256915)) (node (lf 132503030849709) (lf 126455112319016) (lf 132503030849709) (lf 132503030849709)) (lf 99135754491495030974873608) (lf 66527500755017)) (node (node (lf 120407060603027) (lf 3359055) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339638497305) (lf 125357748158536) (lf 31339638497305) (lf 31339638497305)) (lf 8781650092566125297862) (lf 68727060930667)) (node (node (lf 29139809902627) (lf 3539327) (lf 29139809902627) (lf 29139809902627)) (lf 106115557187741) (lf 12765570287955625001034) (lf 9372026984762366017710))) (node (node (node (lf 1368199) (lf 8121098337) (lf 1368199) (lf 1368199)) (node (lf 129205167055019) (lf 13422960712) (lf 129205167055019) (lf 129205167055019)) (lf 6644359235) (lf 6913040483)) (node (node (lf 99516339626131) (lf 3457321) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959873587) (lf 128654940913716) (lf 3959873587) (lf 3959873587)) (lf 58829979623499) (lf 128108608659625)) (node (node (lf 14832345243) (lf 3277149) (lf 14832345243) (lf 14832345243)) (node (lf 106115288703129) (lf 17046683732) (lf 106115288703129) (lf 106115288703129)) (lf 5704933443) (lf 132507057873125)) (node (node (lf 99517413531813) (lf 15033171973) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808194401697948) (lf 53332555817045) (lf 132506789224625))) (node (node (node (lf 1417373) (lf 3514795) (lf 1417373) (lf 1417373)) (node (lf 15906218155) (lf 16643981329) (lf 15906218155) (lf 15906218155)) (lf 125907571876035) (lf 13134550210374361710628)) (node (node (lf 100615985504407) (lf 3522869) (lf 100615985504407) (lf 100615985504407)) (node (lf 103915996881045) (lf 136351656640566) (lf 103915996881045) (lf 103915996881045)) (lf 1053962173398221003) (lf 136904835670185)) (node (node (lf 12819112095) (lf 3539303) (lf 12819112095) (lf 12819112095)) (node (lf 11584834534455804051482) (lf 138553095848026) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1761367) (lf 9298240007368016167116)) (node (node (lf 88858040197222780681601030) (lf 10200743943) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823216672815) (lf 139103053766813) (lf 2089175))) (node (node (node (lf 1695903) (lf 3326223) (lf 1695903) (lf 1695903)) (node (lf 11879702699) (lf 126454038577176) (lf 11879702699) (lf 11879702699)) (lf 98531217785703672605851654) (lf 13208364209366475784230)) (node (node (lf 720660063086346376) (lf 3277119) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12282290327) (lf 109964048269376) (lf 12282290327) (lf 12282290327)) (lf 15906611405) (lf 58830516477995)) (node (node (lf 123708011454621) (lf 3539315) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738222026781) (lf 131956831289446) (lf 35738222026781) (lf 35738222026781)) (lf 8120885321) (lf 69826438324271)) (node (node (lf 57727112241189) (lf 14362001415) (lf 57727112241189) (lf 57727112241189)) (lf 140200551866527) (lf 69825364418591) (lf 1711436585126035516))))) (node (node (node (node (node (lf 286739) (lf 139104060407996) (lf 286739) (lf 286739)) (node (lf 89464347826477860678565896) (lf 15033491552) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9371810785588483047582) (lf 123710025195679)) (node (node (lf 401425) (lf 3227925) (lf 401425) (lf 401425)) (node (lf 12819226795) (lf 139648178307096) (lf 12819226795) (lf 12819226795)) (lf 127007486189767) (lf 131407143297191)) (node (node (lf 1269787) (lf 3457347) (lf 1269787) (lf 1269787)) (node (lf 31339772813337) (lf 125357211287616) (lf 31339772813337) (lf 31339772813337)) (lf 7449731143) (lf 13355938164155175485482)) (node (node (lf 2885984291) (lf 3375485) (lf 2885984291) (lf 2885984291)) (node (lf 68723570860061) (lf 136355146301546) (lf 68723570860061) (lf 68723570860061)) (lf 6510256153) (lf 132507192090831))) (node (node (node (lf 565253) (lf 8523817057) (lf 565253) (lf 565253)) (node (lf 58827831894059) (lf 10201735192) (lf 58827831894059) (lf 58827831894059)) (lf 7121298999747529801888) (lf 1843297)) (node (node (lf 84672462880915) (lf 3195173) (lf 84672462880915) (lf 84672462880915)) (node (lf 132503030833321) (lf 139649252048936) (lf 132503030833321) (lf 132503030833321)) (lf 114912455598217) (lf 62129454227497)) (node (node (lf 120409073868947) (lf 3490133) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279021593) (lf 138551887888456) (lf 66524279021593) (lf 66524279021593)) (lf 132505178595529) (lf 59930565189677)) (node (node (lf 55528894308389) (lf 12080021509) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021037) (lf 122610379350219) (lf 7584211053))) (node (node (node (lf 110512261243017) (lf 3187075) (lf 110512261243017) (lf 110512261243017)) (node (lf 1417261) (lf 14630469649) (lf 1417261) (lf 1417261)) (lf 13624729795) (lf 6913024067)) (node (node (lf 1237015) (lf 3260715) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 102266795671606) (lf 1482805) (lf 1482805)) (lf 120410416455883) (lf 136904835915945)) (node (node (lf 14832345237) (lf 3375461) (lf 14832345237) (lf 14832345237)) (node (lf 106115288604825) (lf 128657222615126) (lf 106115288604825) (lf 106115288604825)) (lf 6107586627) (lf 130307900350669)) (node (node (lf 8412490009117514285188) (lf 15436128358) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738356244535) (lf 51133398294557) (lf 1085498367650955440))) (node (node (node (lf 385041) (lf 3178765) (lf 385041) (lf 385041)) (node (lf 15906218149) (lf 92369177608216) (lf 15906218149) (lf 15906218149)) (lf 1026930679425286276) (lf 128108474179749)) (node (node (lf 7896026205551489900678) (lf 3506487) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 846777897163456660) (lf 12482936890) (lf 846777897163456660) (lf 846777897163456660)) (lf 6241755205) (lf 9150666052579047833768)) (node (node (lf 12819095703) (lf 3457387) (lf 12819095703) (lf 12819095703)) (node (lf 105016045559963) (lf 131956428636256) (lf 105016045559963) (lf 105016045559963)) (lf 12617996332616565440534) (lf 9298240007367613317292)) (node (node (lf 100617059377319) (lf 12080701492) (lf 100617059377319) (lf 100617059377319)) (lf 106115691405471) (lf 1135030266232406172) (lf 1144050660230742198)))) (node (node (node (node (lf 1335429) (lf 8523604031) (lf 1335429) (lf 1335429)) (node (lf 101716705222821) (lf 15436144742) (lf 101716705222821) (lf 101716705222821)) (lf 4362592317) (lf 140202833862863)) (node (node (lf 1712273) (lf 3277079) (lf 1712273) (lf 1712273)) (node (lf 16040583343) (lf 105564391079976) (lf 16040583343) (lf 16040583343)) (lf 8486430125394151096454) (lf 62129454243941)) (node (node (lf 50031738740763) (lf 3375433) (lf 50031738740763) (lf 50031738740763)) (node (lf 66524816023607) (lf 136352327729216) (lf 66524816023607) (lf 66524816023607)) (lf 16040730831) (lf 130857723322570)) (node (node (lf 6644129827) (lf 3473789) (lf 6644129827) (lf 6644129827)) (node (lf 68723839311917) (lf 138554572243056) (lf 68723839311917) (lf 68723839311917)) (lf 8120967241) (lf 132507192058031))) (node (node (node (lf 1613957) (lf 8523620417) (lf 1613957) (lf 1613957)) (node (lf 102816082665643) (lf 12080783412) (lf 102816082665643) (lf 102816082665643)) (lf 869299194036617376) (lf 123709890896033)) (node (node (lf 46732801122323) (lf 3326245) (lf 46732801122323) (lf 46732801122323)) (node (lf 8855234388183685070992) (lf 109963242962996) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 936859236700815496) (lf 66528037642313)) (node (node (lf 1286173) (lf 3539287) (lf 1286173) (lf 1286173)) (node (lf 106115288719529) (lf 15033172052) (lf 106115288719529) (lf 106115288719529)) (lf 132506252353741) (lf 62129722662989)) (node (node (lf 88255274414894044026257412) (lf 12885426181) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139101174472885) (lf 122060556427466) (lf 132507192107217))) (node (node (node (lf 237585) (lf 3260675) (lf 237585) (lf 237585)) (node (lf 7315234859) (lf 15301640209) (lf 7315234859) (lf 7315234859)) (lf 55531042021443) (lf 1876069)) (node (node (lf 47832447000599) (lf 3244337) (lf 47832447000599) (lf 47832447000599)) (node (lf 33538661834773) (lf 117659958689846) (lf 33538661834773) (lf 33538661834773)) (lf 129207314784459) (lf 132506789388457)) (node (node (lf 2080595991) (lf 3506533) (lf 2080595991) (lf 2080595991)) (node (lf 7084382990303170461848) (lf 139652339056726) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 5704933397) (lf 139104396091621)) (node (node (lf 1368103) (lf 16107217008) (lf 1368103) (lf 1368103)) (lf 35738356211743) (lf 68725718556749) (lf 679987))) (node (node (node (lf 1302673) (lf 3293453) (lf 1302673) (lf 1302673)) (node (lf 3288719403) (lf 105563317338136) (lf 3288719403) (lf 3288719403)) (lf 56629748359235) (lf 127558718357668)) (node (node (lf 88520954929301) (lf 3359035) (lf 88520954929301) (lf 88520954929301)) (node (lf 11437233557518980268054) (lf 125356808634426) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14832738507) (lf 61030211084331)) (node (node (lf 35736342749209) (lf 3285391) (lf 35736342749209) (lf 35736342749209)) (node (lf 104466222637210) (lf 126459138850916) (lf 104466222637210) (lf 104466222637210)) (lf 6510272597) (lf 69826572574823)) (node (node (lf 127005338427555) (lf 12483354682) (lf 127005338427555) (lf 127005338427555)) (lf 140200686117047) (lf 69825498701911) (lf 991289)))) (node (node (node (node (lf 1597575) (lf 17114587327) (lf 1597575) (lf 1597575)) (node (lf 6789194545579406164104) (lf 16107233392) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691421857) (lf 122610245099679)) (node (node (lf 5570207763) (lf 3277083) (lf 5570207763) (lf 5570207763)) (node (lf 91882494582086001678942224) (lf 119858042454056) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1646665) (lf 66528037642343)) (node (node (lf 102815008792731) (lf 3244363) (lf 102815008792731) (lf 102815008792731)) (node (lf 35737953542185) (lf 117661166649416) (lf 35737953542185) (lf 35737953542185)) (lf 14966972615) (lf 130857655943338)) (node (node (lf 11476983971) (lf 3408255) (lf 11476983971) (lf 11476983971)) (node (lf 95509714830349899919622172) (lf 139654889193596) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 51133398278219) (lf 140203773485263))) (node (node (node (lf 581639) (lf 8389533793) (lf 581639) (lf 581639)) (node (lf 129205167038635) (lf 12885426193) (lf 129205167038635) (lf 129205167038635)) (lf 5033730115) (lf 1013431976714698912)) (node (node (lf 83417800140907063963435012) (lf 3309863) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959857203) (lf 123157382692916) (lf 3959857203) (lf 3959857203)) (lf 1044949476249731208) (lf 132506789404901)) (node (node (lf 10805813403) (lf 3473755) (lf 10805813403) (lf 10805813403)) (node (lf 136901614297257) (lf 16107044948) (lf 136901614297257) (lf 136901614297257)) (lf 8855446076609906966672) (lf 68726792429613)) (node (node (lf 99517413499043) (lf 1089620) (lf 99517413499043) (lf 99517413499043)) (lf 139100905971869) (lf 120960977551514) (lf 132507191877809))) (node (node (node (lf 1286289) (lf 3416479) (lf 1286289) (lf 1286289)) (node (lf 11879686315) (lf 15704342545) (lf 11879686315) (lf 11879686315)) (lf 97926090784102505085681668) (lf 59930162274341)) (node (node (lf 87421443301523) (lf 3424565) (lf 87421443301523) (lf 87421443301523)) (node (lf 11363446580124630417428) (lf 126456051843126) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 129207314768067) (lf 136905372803273)) (node (node (lf 86441664369572614550798358) (lf 3424615) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1531963) (lf 128657491050586) (lf 1531963) (lf 1531963)) (lf 6241820693) (lf 139104396091565)) (node (node (lf 56628540153895) (lf 16912523388) (lf 56628540153895) (lf 56628540153895)) (lf 69823216705591) (lf 139103322218715) (lf 2040023))) (node (node (node (lf 1433735) (lf 3244303) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 119856968712216) (lf 4228243499) (lf 4228243499)) (lf 56630687883331) (lf 13208364209916567371814)) (node (node (lf 101715094446217) (lf 3522875) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015642742935) (lf 136351925076026) (lf 105015642742935) (lf 105015642742935)) (lf 15906513101) (lf 61030076801099)) (node (node (lf 123708011454623) (lf 3424627) (lf 123708011454623) (lf 123708011454623)) (node (lf 1548349) (lf 138553766936676) (lf 1548349) (lf 1548349)) (lf 6510272585) (lf 61030076833871)) (node (node (lf 8486322024707362447494) (lf 13422878792) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 105015911309471) (lf 69825364451407) (lf 8389501021)))) (node (node (node (node (lf 873787397950718084) (lf 8523849841) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8560118009301034123400) (lf 16912539772) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115557171377) (lf 8265145767599913156766)) (node (node (lf 82814444134824463330082835) (lf 3359011) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 106114751783081) (lf 128654135607336) (lf 106114751783081) (lf 106114751783081)) (lf 114912455614661) (lf 66527500754985)) (node (node (lf 120409073885339) (lf 3375445) (lf 120409073885339) (lf 120409073885339)) (node (lf 66524279119913) (lf 126457259802696) (lf 66524279119913) (lf 66524279119913)) (lf 1712209) (lf 62129722712141)) (node (node (lf 55528088969251) (lf 1187973) (lf 55528088969251) (lf 55528088969251)) (lf 139101174472891) (lf 12765570287955625000986) (lf 8855513644349823500462))) (node (node (node (lf 1630343) (lf 8121098305) (lf 1630343) (lf 1630343)) (node (lf 129205167022243) (lf 688145) (lf 129205167022243) (lf 129205167022243)) (lf 6644392003) (lf 7181475939)) (node (node (lf 99516339658901) (lf 3522857) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691405347) (lf 131953475846196) (lf 3691405347) (lf 3691405347)) (lf 58829979639883) (lf 136905372803303)) (node (node (lf 10805813397) (lf 3277151) (lf 10805813397) (lf 10805813397)) (node (lf 136902151184565) (lf 119861129461846) (lf 136902151184565) (lf 136902151184565)) (lf 5704933395) (lf 139104396091627)) (node (node (lf 125905692598437) (lf 15033475168) (lf 125905692598437) (lf 125905692598437)) (lf 9298023808194401632412) (lf 68725987057755) (lf 1085498367919587536))) (node (node (node (lf 1679517) (lf 3547567) (lf 1679517) (lf 1679517)) (node (lf 11879686309) (lf 16644186232) (lf 11879686309) (lf 11879686309)) (lf 125907840311491) (lf 13134568224772871192612)) (node (node (lf 118208171548823) (lf 3359031) (lf 118208171548823) (lf 118208171548823)) (node (lf 103366442524836) (lf 138550679928886) (lf 103366442524836) (lf 103366442524836)) (lf 1679437) (lf 9150666052579048063176)) (node (node (lf 14966595743) (lf 3309929) (lf 14966595743) (lf 14966595743)) (node (lf 11584834534455803985946) (lf 139652607492186) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 6376054855) (lf 9298240007368016167084)) (node (node (lf 88859811084653856798556166) (lf 10201653272) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216672799) (lf 139103322218701) (lf 2089143))) (node (node (node (lf 1695919) (lf 3490067) (lf 1695919) (lf 1695919)) (node (lf 11879702695) (lf 128653061865496) (lf 11879702695) (lf 11879702695)) (lf 113812943986883) (lf 16040927463)) (node (node (lf 828750302635278484) (lf 3350935) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 855785096552431766) (lf 12885590080) (lf 855785096552431766) (lf 855785096552431766)) (lf 8707854109071898132676) (lf 13355938164705535475786)) (node (node (lf 123708011454617) (lf 3252619) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723839311931) (lf 136354877866086) (lf 68723839311931) (lf 68723839311931)) (lf 5839069209) (lf 69826438291535)) (node (node (lf 89464347826477860678582308) (lf 14362402902) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 7084410014100092207262) (lf 105784551419033653416149022) (lf 139104127525053))))) (node (node (node (node (node (lf 548883) (lf 139104060407996) (lf 548883) (lf 548883)) (node (lf 97318121824421) (lf 15301640199) (lf 97318121824421) (lf 97318121824421)) (lf 9371806279240076607646) (lf 123710025162959)) (node (node (lf 1187977) (lf 3277077) (lf 1187977) (lf 1187977)) (node (lf 16040452267) (lf 98967321215016) (lf 16040452267) (lf 16040452267)) (lf 127008023060679) (lf 15503777959)) (node (node (lf 32437673631771) (lf 3178821) (lf 32437673631771) (lf 32437673631771)) (node (lf 66524279136309) (lf 126456722931776) (lf 66524279136309) (lf 66524279136309)) (lf 100949364644900102929465414) (lf 131407546245323)) (node (node (lf 6644080675) (lf 3391869) (lf 6644080675) (lf 6644080675)) (node (lf 35738221977645) (lf 138554169589866) (lf 35738221977645) (lf 35738221977645)) (lf 8120868937) (lf 132507192090799))) (node (node (node (lf 1122437) (lf 8523817025) (lf 1122437) (lf 1122437)) (node (lf 58827831861283) (lf 11274616849) (lf 58827831861283) (lf 58827831861283)) (lf 869299194305118384) (lf 123710025212113)) (node (node (lf 1220629) (lf 3227941) (lf 1220629) (lf 1220629)) (node (lf 132504104607917) (lf 100067638165556) (lf 132504104607917) (lf 132504104607917)) (lf 128106595131529) (lf 66527500738633)) (node (node (lf 837756402579759250) (lf 3408215) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 94300641436780481776779288) (lf 139651399532616) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 132506252353743) (lf 68726792478797)) (node (node (lf 55528894341157) (lf 12080685108) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021021) (lf 122610379350171) (lf 7584210993))) (node (node (node (lf 6198790635083801870468) (lf 3195139) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288703019) (lf 14630920282) (lf 3288703019) (lf 3288703019)) (lf 111063963566275) (lf 6913024035)) (node (node (lf 30238247673875) (lf 3309867) (lf 30238247673875) (lf 30238247673875)) (node (lf 33538930286643) (lf 105565330604086) (lf 33538930286643) (lf 33538930286643)) (lf 129206509478091) (lf 128108608430249)) (node (node (lf 14832607389) (lf 3391845) (lf 14832607389) (lf 14832607389)) (node (lf 136902151184553) (lf 131955757547606) (lf 136902151184553) (lf 136902151184553)) (lf 6107586579) (lf 130307900350637)) (node (node (lf 8412526037914533249156) (lf 15704342533) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 35738356244511) (lf 68725718605901) (lf 1085497268139327664))) (node (node (node (lf 647185) (lf 3195149) (lf 647185) (lf 647185)) (node (lf 15906349229) (lf 98966247473176) (lf 15906349229) (lf 15906349229)) (lf 1026932878448541828) (lf 129757943210180)) (node (node (lf 7896026205551422750854) (lf 3522871) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1499191) (lf 117660227125306) (lf 1499191) (lf 1499191)) (lf 7315497029) (lf 1925227)) (node (node (lf 14966579351) (lf 3539307) (lf 14966579351) (lf 14966579351)) (node (lf 103916399583387) (lf 136354475212896) (lf 103916399583387) (lf 103916399583387)) (lf 122609976533143) (lf 1957999)) (node (node (lf 127005338443943) (lf 12214255623) (lf 127005338443943) (lf 127005338443943)) (lf 140200686117051) (lf 1826911) (lf 2039929)))) (node (node (node (node (lf 1597573) (lf 1720444884026638398) (lf 1597573) (lf 1597573)) (node (lf 128104984289445) (lf 15704342535) (lf 128104984289445) (lf 128104984289445)) (lf 96716463925156082222497824) (lf 140202833862815)) (node (node (lf 1543675923) (lf 3293463) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715651750) (lf 109962437656616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8486466154191170060422) (lf 66527500755045)) (node (node (lf 50031738707987) (lf 3457353) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339772715033) (lf 138551351017536) (lf 31339772715033) (lf 31339772715033)) (lf 13893198023) (lf 130857723322538)) (node (node (lf 87650737709102135901454371) (lf 3506557) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 68723839311901) (lf 139654083887216) (lf 68723839311901) (lf 68723839311901)) (lf 8120967193) (lf 140203907735759))) (node (node (node (lf 73735) (lf 8389599345) (lf 73735) (lf 73735)) (node (lf 129204361732267) (lf 12214255633) (lf 129204361732267) (lf 129204361732267)) (lf 869298094524989600) (lf 123709958095056)) (node (node (lf 29139004497941) (lf 3162407) (lf 29139004497941) (lf 29139004497941)) (node (lf 8855301943827497287824) (lf 12080283700) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 8560226109437932765320) (lf 66528037642281)) (node (node (lf 1946378261) (lf 3359067) (lf 1946378261) (lf 1946378261)) (node (lf 106115288719513) (lf 15301640276) (lf 106115288719513) (lf 106115288719513)) (lf 132506252353737) (lf 62129722662957)) (node (node (lf 95119098552483) (lf 12885991488) (lf 95119098552483) (lf 95119098552483)) (lf 139101174472877) (lf 999920078253801626) (lf 132507192107185))) (node (node (node (lf 368657) (lf 3293443) (lf 368657) (lf 368657)) (node (lf 4094042157) (lf 15302008932) (lf 4094042157) (lf 4094042157)) (lf 55530505183301) (lf 59930162520101)) (node (node (lf 47832446984211) (lf 3309873) (lf 47832446984211) (lf 47832446984211)) (node (lf 29140480991253) (lf 119858981978166) (lf 29140480991253) (lf 29140480991253)) (lf 120410416439491) (lf 136904835899593)) (node (node (lf 6375596059) (lf 3539301) (lf 6375596059) (lf 6375596059)) (node (lf 9150449853405433594024) (lf 123159932829786) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 51132995624981) (lf 132507057823949)) (node (node (lf 30239321546787) (lf 16643981317) (lf 30239321546787) (lf 30239321546787)) (lf 69823350956087) (lf 68725718556701) (lf 203416228479026))) (node (node (node (lf 1433745) (lf 3326221) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 109961363914776) (lf 3288719399) (lf 3288719399)) (lf 56630151028807) (lf 129757741613220)) (node (node (lf 101715094462613) (lf 3391803) (lf 101715094462613) (lf 101715094462613)) (node (lf 11437260579666835849238) (lf 126456320278586) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 15906480331) (lf 59930565173323)) (node (node (lf 87046200935750735069642768) (lf 3482023) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 855787295844155546) (lf 128658162139236) (lf 855787295844155546) (lf 855787295844155546)) (lf 5839167561) (lf 62129856897103)) (node (node (lf 6715398561535624495238) (lf 12885426183) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200686117039) (lf 52232909938767) (lf 16712016057)))) (node (node (node (node (lf 1335443) (lf 140203773386943) (lf 1335443) (lf 1335443)) (node (lf 8560118009301034123428) (lf 16643981319) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691389105) (lf 140202699612367)) (node (node (lf 1812127763) (lf 3522847) (lf 1812127763) (lf 1812127763)) (node (lf 91882494649641645491191824) (lf 123156577386536) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 7047028805) (lf 62129454243913)) (node (node (lf 120407194837147) (lf 3293515) (lf 120407194837147) (lf 120407194837147)) (node (lf 35737953542169) (lf 119860189937736) (lf 35737953542169) (lf 35737953542169)) (lf 16040714439) (lf 1941613)) (node (node (lf 93469629776035) (lf 3441023) (lf 93469629776035) (lf 93469629776035)) (lf 106115557187765) (lf 51133398278171) (lf 140203773485231))) (node (node (node (lf 1122439) (lf 8389533761) (lf 1122439) (lf 1122439)) (node (lf 102816082649251) (lf 12886089792) (lf 102816082649251) (lf 102816082649251)) (lf 5033746499) (lf 123709957996704)) (node (node (lf 83418980732527781374738436) (lf 3375401) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3557187619) (lf 125356405981236) (lf 3557187619) (lf 3557187619)) (lf 1663051) (lf 136904835916005)) (node (node (lf 10537361557) (lf 3490139) (lf 10537361557) (lf 10537361557)) (node (lf 136901614297241) (lf 16643981396) (lf 136901614297241) (lf 136901614297241)) (lf 5839167571) (lf 110016382146554406048989228)) (node (node (lf 125905692565667) (lf 14362386518) (lf 125905692565667) (lf 125905692565667)) (lf 7084401006900703232156) (lf 122060489179290) (lf 132507057856721))) (node (node (node (lf 1679505) (lf 3449251) (lf 1679505) (lf 1679505)) (node (lf 11611234469) (lf 16107044881) (lf 11611234469) (lf 11611234469)) (lf 97926681079912863791333380) (lf 13134568226422340206660)) (node (node (lf 100615582834835) (lf 3473717) (lf 100615582834835) (lf 100615582834835)) (node (lf 11363464594523139899412) (lf 128655075131446) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 981897982156300482) (lf 136905372803241)) (node (node (lf 10805829787) (lf 3457383) (lf 10805829787) (lf 10805829787)) (node (lf 34638576115755) (lf 131956025983066) (lf 34638576115755) (lf 34638576115755)) (lf 5704818709) (lf 139104127590605)) (node (node (lf 56628540137507) (lf 17046741118) (lf 56628540137507) (lf 56628540137507)) (lf 69823216705583) (lf 123709890977949) (lf 2039991))) (node (node (node (lf 1695879) (lf 3260687) (lf 1695879) (lf 1695879)) (node (lf 7449468967) (lf 123155503644696) (lf 7449468967) (lf 7449468967)) (lf 56630687948871) (lf 13208337187768711561254)) (node (node (lf 101715631349897) (lf 3178813) (lf 101715631349897) (lf 101715631349897)) (node (lf 12819292327) (lf 138550948364346) (lf 12819292327) (lf 12819292327)) (lf 14832738501) (lf 61030076801067)) (node (node (lf 106113677893785) (lf 3473779) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738222026805) (lf 139653278580836) (lf 35738222026805) (lf 35738222026805)) (lf 8120967255) (lf 61030076833839)) (node (node (lf 8486322024707295297670) (lf 688135) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200551866551) (lf 69825364451359) (lf 8389500989)))) (node (node (node (node (lf 73733) (lf 8523849825) (lf 73733) (lf 73733)) (node (lf 8560118009301034107016) (lf 17046683655) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115557171361) (lf 9371954918371161129118)) (node (node (lf 10134659219) (lf 3457315) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849705) (lf 131952670539816) (lf 132503030849705) (lf 132503030849705)) (lf 128106595147973) (lf 57731273269289)) (node (node (lf 102815008776339) (lf 3391829) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524279119897) (lf 128656283091016) (lf 66524279119897) (lf 66524279119897)) (lf 114912858317001) (lf 62129722712109)) (node (node (lf 55528894275619) (lf 10200743941) (lf 55528894275619) (lf 55528894275619)) (lf 103916399665325) (lf 12765570287955624935450) (lf 9372026984762097385646))) (node (node (node (lf 1122313) (lf 8120967233) (lf 1122313) (lf 1122313)) (node (lf 837765199746654370) (lf 1187924) (lf 837765199746654370) (lf 837765199746654370)) (lf 97322144410151951708749891) (lf 6778806339)) (node (node (lf 702645114753925252) (lf 3162411) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3691405331) (lf 136351522422836) (lf 3691405331) (lf 3691405331)) (lf 58829979607107) (lf 132506789404873)) (node (node (lf 12684894365) (lf 3318163) (lf 12684894365) (lf 12684894365)) (node (lf 101716973658265) (lf 123159664394326) (lf 101716973658265) (lf 101716973658265)) (lf 6107619411) (lf 132507057873101)) (node (node (lf 125906229469349) (lf 15301640197) (lf 125906229469349) (lf 125906229469349)) (lf 9298010295745849426076) (lf 53332555816989) (lf 1085498367919587504))) (node (node (node (lf 1679533) (lf 3383707) (lf 1679533) (lf 1679533)) (node (lf 12685025453) (lf 16912449553) (lf 12685025453) (lf 12685025453)) (lf 125907840344261) (lf 13134568226422339960868)) (node (node (lf 118209782161559) (lf 3408183) (lf 118209782161559) (lf 118209782161559)) (node (lf 103366442524820) (lf 139650191573046) (lf 103366442524820) (lf 103366442524820)) (lf 5167996997) (lf 9150666052579048063144)) (node (node (lf 10671579287) (lf 3359083) (lf 10671579287) (lf 10671579287)) (node (lf 11584825526706189451290) (lf 125359358771296) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 6376054807) (lf 8855504637150434525356)) (node (node (lf 96218610196643) (lf 11274616839) (lf 96218610196643) (lf 96218610196643)) (lf 96114251527134608856825886) (lf 139103322218653) (lf 1892567))) (node (node (node (lf 927837191354318982) (lf 3522835) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12819243183) (lf 131951596797976) (lf 12819243183) (lf 12819243183)) (lf 118210990497987) (lf 131407277777063)) (node (node (lf 828746454143238280) (lf 3408193) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1515577) (lf 117660629778496) (lf 1515577) (lf 1515577)) (lf 1695823) (lf 13355938164705535475754)) (node (node (lf 7084274890716363292816) (lf 3449251) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 33539064504365) (lf 138553901154406) (lf 33539064504365) (lf 33539064504365)) (lf 8120885273) (lf 69826438291503)) (node (node (lf 89464347790445215167578120) (lf 14630469639) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 9371810785588751548590) (lf 123710025195735) (lf 16980476124))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 2089087) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 101716168335525) (lf 15301927012) (lf 101716168335525) (lf 101716168335525)) (lf 1581121) (lf 140202833862871)) (node (node (lf 1319057) (lf 3211543) (lf 1319057) (lf 1319057)) (node (lf 12819226791) (lf 100066832859176) (lf 12819226791) (lf 12819226791)) (lf 118211393151171) (lf 1071984270166769830)) (node (node (lf 32437539397651) (lf 3342661) (lf 32437539397651) (lf 32437539397651)) (node (lf 35737953558569) (lf 128655746220096) (lf 35737953558569) (lf 35737953558569)) (lf 14027448523) (lf 130307900137643)) (node (node (lf 2886000675) (lf 3416479) (lf 2886000675) (lf 2886000675)) (node (lf 35738221977629) (lf 139653681234026) (lf 35738221977629) (lf 35738221977629)) (lf 5704851481) (lf 140203907735783))) (node (node (node (lf 1220741) (lf 8523751521) (lf 1220741) (lf 1220741)) (node (lf 10994520702001000833058) (lf 11275477032) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 869299194305118368) (lf 123710025212065)) (node (node (lf 29138736029715) (lf 3260709) (lf 29138736029715) (lf 29138736029715)) (node (lf 132504104607913) (lf 102266661453876) (lf 132504104607913) (lf 132504104607913)) (lf 128107132035209) (lf 66527500738601)) (node (node (lf 981871590655615122) (lf 3473751) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115288719541) (lf 14362001492) (lf 106115288719541) (lf 106115288719541)) (lf 123709085556937) (lf 68726792478765)) (node (node (lf 88253503491431971867082756) (lf 12214902838) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115557138605) (lf 121510733373595) (lf 7584194665))) (node (node (node (lf 7379382255801213173892) (lf 3219847) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3020251173) (lf 15033171985) (lf 3020251173) (lf 3020251173)) (lf 1613893) (lf 7181459523)) (node (node (lf 30238650343447) (lf 3178801) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339638579237) (lf 109963377180726) (lf 31339638579237) (lf 31339638579237)) (lf 120410282221763) (lf 136905372803301)) (node (node (lf 8117414157133615939732) (lf 3424613) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136902151184537) (lf 136353804124246) (lf 136902151184537) (lf 136902151184537)) (lf 6241820755) (lf 139104127639757)) (node (node (lf 8412526040113556504708) (lf 15704563818) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823350956091) (lf 68725718605853) (lf 811091))) (node (node (node (lf 385055) (lf 3244301) (lf 385055) (lf 385055)) (node (lf 8707709976289488486564) (lf 100065759117336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1026932878649892996) (lf 129757943210148)) (node (node (lf 1253401) (lf 3178809) (lf 1253401) (lf 1253401)) (node (lf 11437260579666835947558) (lf 119859250413626) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14027432139) (lf 61030211084387)) (node (node (lf 14966841503) (lf 3309933) (lf 14966841503) (lf 14966841503)) (node (lf 105015911211163) (lf 138553498501216) (lf 105015911211163) (lf 105015911211163)) (lf 14430036119) (lf 62129856929895)) (node (node (lf 127005875314855) (lf 12214919222) (lf 127005875314855) (lf 127005875314855)) (lf 106115691372719) (lf 53332690034775) (lf 991337)))) (node (node (node (node (lf 1204359) (lf 17114718431) (lf 1204359) (lf 1204359)) (node (lf 101716705222793) (lf 15704580202) (lf 101716705222793) (lf 101716705222793)) (lf 106115691421881) (lf 122610245099727)) (node (node (lf 1812111379) (lf 3162395) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 11274977320) (lf 1450033) (lf 1450033)) (lf 8486466157489772093574) (lf 57731273498697)) (node (node (lf 10404224882845128286226) (lf 3162443) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 66524279136297) (lf 139650862661696) (lf 66524279136297) (lf 66524279136297)) (lf 14966972619) (lf 1071986469458493610)) (node (node (lf 11208532131) (lf 3359103) (lf 11208532131) (lf 11208532131)) (node (lf 68723570810925) (lf 138555109113976) (lf 68723570810925) (lf 68723570810925)) (lf 8120770585) (lf 140203907735727))) (node (node (node (lf 188423) (lf 8389599329) (lf 188423) (lf 188423)) (node (lf 102815948431523) (lf 12215001142) (lf 102815948431523) (lf 102815948431523)) (lf 1597507) (lf 1013431976714698912)) (node (node (lf 46732801155093) (lf 3211559) (lf 46732801155093) (lf 46732801155093)) (node (lf 8855301943827363070096) (lf 117659824472116) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 1044945627757707400) (lf 62129453998121)) (node (node (lf 6241361947) (lf 3391835) (lf 6241361947) (lf 6241361947)) (node (lf 136902151184567) (lf 15435874388) (lf 136902151184567) (lf 136902151184567)) (lf 8265082710607389065360) (lf 68727060930637)) (node (node (lf 99517145063587) (lf 13422862408) (lf 99517145063587) (lf 99517145063587)) (lf 139101174472861) (lf 122060556427418) (lf 132507192074449))) (node (node (node (lf 630801) (lf 3326211) (lf 630801) (lf 630801)) (node (lf 7315234853) (lf 15435874321) (lf 7315234853) (lf 7315234853)) (lf 55531042054213) (lf 59930430971941)) (node (node (lf 47832447049751) (lf 3375413) (lf 47832447049751) (lf 47832447049751)) (node (lf 11363464596172608782372) (lf 123157516910646) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 129206509461699) (lf 136904835899561)) (node (node (lf 4228112407) (lf 3359079) (lf 4228112407) (lf 4228112407)) (node (lf 9150418326558640242840) (lf 125358956118106) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 46734814781461) (lf 132507057823917)) (node (node (lf 56627600613411) (lf 16644087928) (lf 56627600613411) (lf 56627600613411)) (lf 34638576148527) (lf 105180088500219139439820828) (lf 2089209))) (node (node (node (lf 1695889) (lf 3162383) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 10201235480) (lf 7449485359) (lf 7449485359)) (lf 56630687899719) (lf 1892455)) (node (node (lf 101715094462601) (lf 3440955) (lf 101715094462601) (lf 101715094462601)) (node (lf 11437260579116744491030) (lf 128655343566906) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14027432133) (lf 59930565173291)) (node (node (lf 106113677910169) (lf 3359091) (lf 106113677910169) (lf 106113677910169)) (node (lf 103366643761306) (lf 131956697071716) (lf 103366643761306) (lf 103366643761306)) (lf 8120885333) (lf 62129856897071)) (node (node (lf 8486285992611741450374) (lf 12886007872) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200686117023) (lf 69825364451415) (lf 16712007864)))) (node (node (node (node (lf 1597587) (lf 140203706269886) (lf 1597587) (lf 1597587)) (node (lf 8560081976655523119240) (lf 16644104312) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691389089) (lf 140202699612319)) (node (node (lf 3422773267) (lf 3178785) (lf 3422773267) (lf 3422773267)) (node (lf 106114751783085) (lf 125355600674856) (lf 106114751783085) (lf 106114751783085)) (lf 4899512329) (lf 62129454243881)) (node (node (lf 102814874558611) (lf 3342667) (lf 102814874558611) (lf 102814874558611)) (node (lf 66524816023605) (lf 123158724870216) (lf 66524816023605) (lf 66524816023605)) (lf 16040845519) (lf 62129722712165)) (node (node (lf 1351717) (lf 3473791) (lf 1351717) (lf 1351717)) (lf 106115557187757) (lf 52232909905995) (lf 9372026984762366017742))) (node (node (node (lf 1237127) (lf 8389402689) (lf 1237127) (lf 1237127)) (node (lf 129204361715875) (lf 13422362641) (lf 129204361715875) (lf 129204361715875)) (lf 5570617411) (lf 123709823778976)) (node (node (lf 99516071190675) (lf 3408169) (lf 99516071190675) (lf 99516071190675)) (node (lf 3557187603) (lf 126455917625396) (lf 3557187603) (lf 3557187603)) (lf 50032947060803) (lf 128108608659657)) (node (node (lf 12684861595) (lf 3539291) (lf 12684861595) (lf 12684861595)) (node (lf 106115288703145) (lf 16912449620) (lf 106115288703145) (lf 106115288703145)) (lf 6107603027) (lf 110016824881924623227781164)) (node (node (lf 125906229436579) (lf 14630821978) (lf 125906229436579) (lf 125906229436579)) (lf 9298023808194401697964) (lf 1810525) (lf 132507057660081))) (node (node (node (lf 1679493) (lf 3482023) (lf 1679493) (lf 1679493)) (node (lf 12684992683) (lf 16107315312) (lf 12684992683) (lf 12684992683)) (lf 112713432342723) (lf 13134568226422340206628)) (node (node (lf 118207768879251) (lf 3506485) (lf 118207768879251) (lf 118207768879251)) (node (lf 11363464596172608667668) (lf 131953610063926) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1053955576194228418) (lf 132506789159081)) (node (node (lf 10805829783) (lf 3506535) (lf 10805829783) (lf 10805829783)) (node (lf 11584834534455804051498) (lf 136354072559706) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 12544200348022960848916) (lf 139104127590573)) (node (node (lf 56628540203047) (lf 1187975) (lf 56628540203047) (lf 56628540203047)) (lf 69823216705567) (lf 139103053766861) (lf 2089191))) (node (node (node (lf 1433759) (lf 3293455) (lf 1433759) (lf 1433759)) (node (lf 7449600047) (lf 125354526933016) (lf 7449600047) (lf 7449600047)) (lf 98530627489893313900199942) (lf 13208364209916567142438)) (node (node (lf 6789122479188201341064) (lf 3277117) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12819292311) (lf 139650460008506) (lf 12819292311) (lf 12819292311)) (lf 15906480325) (lf 61030076604459)) (node (node (lf 123705863938201) (lf 3506547) (lf 123705863938201) (lf 123705863938201)) (node (lf 35738222026797) (lf 128658296356966) (lf 35738222026797) (lf 35738222026797)) (lf 6510272537) (lf 69826438324303)) (node (node (lf 1384489) (lf 1106004) (lf 1384489) (lf 1384489)) (lf 140200551866543) (lf 69825364418639) (lf 8389369917)))) (node (node (node (node (lf 172037) (lf 8523849793) (lf 172037) (lf 172037)) (node (lf 1400875) (lf 17046757502) (lf 1400875) (lf 1400875)) (lf 106115557105825) (lf 9371954918370892693662)) (node (node (lf 10403094675) (lf 3522851) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607919) (lf 136350717116456) (lf 132504104607919) (lf 132504104607919)) (lf 128107132035271) (lf 66528037642341)) (node (node (lf 120407194820755) (lf 3424597) (lf 120407194820755) (lf 120407194820755)) (node (lf 35737953443865) (lf 131954818023496) (lf 35737953443865) (lf 35737953443865)) (lf 123709085573325) (lf 68726792478821)) (node (node (lf 29140078370853) (lf 10201636888) (lf 29140078370853) (lf 29140078370853)) (lf 103916399665309) (lf 12765561280206010400794) (lf 9372022478413690945710))) (node (node (node (lf 40134926082057) (lf 7584096321) (lf 40134926082057) (lf 40134926082057)) (node (lf 1053937981860438178) (lf 14362001425) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13356277955) (lf 6778806307)) (node (node (lf 810733704834072708) (lf 3195179) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3959840803) (lf 138550545711156) (lf 3959840803) (lf 3959840803)) (lf 12175256455500821782594) (lf 132506789404841)) (node (node (lf 14832378013) (lf 3342687) (lf 14832378013) (lf 14832378013)) (node (lf 136901614280873) (lf 125358687682646) (lf 136901614280873) (lf 136901614280873)) (lf 5839151171) (lf 132507057873069)) (node (node (lf 125906229502117) (lf 15301910628) (lf 125906229502117) (lf 125906229502117)) (lf 9298023808193998979228) (lf 51133398294605) (lf 8892402629997261095088))) (node (node (node (lf 918828892453732484) (lf 3178761) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 15906250925) (lf 17046683665) (lf 15906250925) (lf 15906250925)) (lf 918844288368394372) (lf 130307766132933)) (node (node (lf 6715326495144419672198) (lf 3424567) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101167217803412) (lf 105565599039546) (lf 101167217803412) (lf 101167217803412)) (lf 7315497035) (lf 8855486620552901755048)) (node (node (lf 12819095707) (lf 3391851) (lf 12819095707) (lf 12819095707)) (node (lf 11584834533905444192282) (lf 126458870415456) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 5839052823) (lf 9298240007368015970476)) (node (node (lf 100616656707747) (lf 11275395112) (lf 100616656707747) (lf 100616656707747)) (lf 106115691405495) (lf 1008927827197264028) (lf 1892535))) (node (node (node (lf 139273) (lf 3178773) (lf 139273) (lf 139273)) (node (lf 16040468655) (lf 136349643374616) (lf 16040468655) (lf 16040468655)) (lf 127007083520195) (lf 15638257831)) (node (node (lf 828750302635278472) (lf 3522881) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 35737953558581) (lf 119859653066816) (lf 35737953558581) (lf 35737953558581)) (lf 6375989323) (lf 13355938164705535279146)) (node (node (lf 8264866511433774596240) (lf 3187075) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 33539064504349) (lf 139653412798566) (lf 33539064504349) (lf 33539064504349)) (lf 6510256201) (lf 132507192090855)) (node (node (lf 89464347826474012186542088) (lf 14630838362) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9371810785588751548574) (lf 123710025195727) (lf 16980476092))))))
set_option maxRecDepth 524288 in
private def p2467179 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x236a029c05500a601ac03686070c22177a528c1a30cb101b6036806b149228f42c08a26949b1ad43ce4a39815e0b4a51ac1d30ce501b6035806d144f1f4c52d485383a61f34339885312e1254e4ca88df92fa237a487c99510bb25f44a9485983460b3c6108c0680db28f442c8a6100d617f45228537196228ac4128a35121e28bc18282b10b12288c2c28a39199a208452b806d0d7a1b5c3648a51144e293431c81a300df1f344b7885d119e250c16985550cb101b60458089010a01bc03684b10f8a1f0c242873b0f3d333604580850d1212c4242856514a2320c34d8a26921f243c04380851997037419680fe996328f442c8a610112021c4128a35075610b419c890f8b12288a42cc06b00aa014c2f185fd0bc101ae51e8a41121e28f4042806b010e216407f8a230ae2290242cc06b148228f40458087010a01bc4eb8053133621642b88a2301f202fc00b8ccb0fa212442588cb0999728f4520808b010a01bc4eb80551336332c232856d14721b0424884aa99971b34658c56d147121661a08571144501ae51e8a41121e28f42f28ccb00d6275c42c87d501c521665158087010a014c4cd885901aa0cd405f810090b3030c51e8a410a6a022c043808500d6275c02a899b145e03941588017013a040417e8349144e32c447188591252158c2b68469147212c43668465095532c617581d31961332e043808500d6275c6658ccd14b61f540718341020133362b78a409997290403589d7013a03943ea890f8ade296a431c051097e243c4314cc98ba6200247fc4d70b69216e42d88fe998f1dc433848558ff221544a34cc588de19d2661c7710ce53306193842c997f113432a4cbd8e3e1fe265dc0cb19730f0c1744cb783a619d265ac5390a762efa659c63b0e42114432a4cb18fa22942422c981108921964328068995f032c1754cad85620ba2655c0ad05a132a618b82b306ea0b3a653c86300a12f0e22786549087210c5e14ca5815e0b42651c221044a166c2cc8109021a12f425c8bbe9943308432b490f92fe243a1dcc44109d211921dbc3b900b20eda64fc6390c762dec3bf8b8298a314ac6284949875e252264dcc9b193b176c3aa87fc993730c43fe87ff0bba252264cc4f900be17743b04c9789ea117a64ac4f508c9324e59f868b1681323664487550eae3232648c689005200ac4d786a90cd626fa647cc890ea61d44646cbcf00be322e1d7880099131ff43ff83ad179d321e6428b1b0d522a62642c68f0d222a325e7c5d9179d257628885070f85165e3fc898310ba25744b786fb0b2e1f32641c343190305ec07f4c7f87560b72613c17b184d30f609f84f9187931f6153842498f71f1413f87ba98f3077410c490d92da243263bc26100bd263e4a1876b10ba263c4064c7585fa1fba639c991128523e64a7894290eb21d44b588f898e306f4637c6cb0ccd31b63a98c6b87621ffa634c46f0ce1319e19b88b898cb12142584c63866e309a49fc39505b521e619b82a70845214649f806910a221e2630c38106b1317e46c82d698bb0e844014c5b82460dc262cc39b1001315e3a6805e9177216c45d4c5592861962629c7510f8931463a687c4989f0f7c1b54c4d8ea230f2625c85511a531263b58c478c7219c2622c6390ce9310e345867298830a1c03e4c3f8be61ddc40648f591ea0e4a468c98711a125164c38944987b1d4c02f4c3b977622d261cc7710cf1223e4bf888e986f0eac40048b9854e10aa42bc857117130d63e688cf132225ba619c39b06d530c63ab805e930b261c4c24c2f901a30744674c2d9776233a615c3e51761214e4298950985314b431a4c27854e10b2612c3ab18470cdc16d48d990b623624a4c3ad00bd248e42c8922924325244b68920923b261c48e4c2197be235260fc337037a085260ec991131d306e2368670916325ec4584c1986ae23ae42e88ea982f1d043ff4c158e961ff2484c97b1211304e3038634982314dc4d84c0f87561ffa606c4750c821dcc33848c392d6230a605c2b307020b3a4a7c991129d302627a805e980f113c32c4c058c72195a601c5370f992fbe2758bee980309ac1134bff8cd6199c27b874f00bd2fde28a8bf697fb08ec3894bfb8c761c5c37e4bf9932225725fbc28b00f92fd6276825900bd2fce27685b297e316ac5f7c4ed0ff92fb606780cd17c92fae53a80af15652fa6173867317cf23844aac96d12a92f960ea81d7175f2ebc0034be382260daa5f0c1230b5d2f7e42b894897bb032c1744bdb85fa2f660e982e697af1f3c5eac7d917292f4e42988d105a12f4633686650d9e07025dec007034a2ef25e7c5d700bd2f361fb837097970e945db4bc98e1a1c4c13284ed00bd2f1e143819490e31e54386486590e2211e028884710c92f163b38672978721040034bc189a61c425dfc007177b0144420897f10c52eee4c888da977309641b44bb78e921d1c02f4bb589a22ece30a85aa97630e541b54baf80d221144c08870975b21c4034485590aa26225d5c4410e152ea60d782de974f0c5c5624ba5958a2e8e1908a8697432e8459e858b16252e862ba8579162d2e7e563857915952e765cd8ac5062e2a925cdc30506162aa25cccb9916e22dec3458b8897332e645b5869316dd2e66346869f16f12e565ca8b97972e2c9c2ba8b2a972f16042b78b3c972b2cd45a3856b16c9) (ReplayFast.packedGroup 6 0x270c49e4935937e24d2497c9a1125d24b64d4892c925326dc494498187be30ca47dc99b11f500d6012803480fb00a46994049804a0122022c0250089011e0128046803b01fc016801c8027004c03e4011802201f2007c00f00f9006e509801a92ff27ec00d497d93ee006a4bdc9ef003525e64f3801a92ef286c00d49759406006a4b9ca17003525c650f801a92df283c00d496d93e6006a4b5c9e3003525064ed801a927b282c00d4935940e006a497c9df003524b64f5801a925327fc00d48fb93ae006a039c073003501c6038801a807700ec00d40398072006a01ac035003501d603a801a806f00dc00d405191f60142003c8fb000d22ae47d88aa80d324f4034484d927a213248ac93d1229226649e8898911b24f4446484f92d6213a425c96b1095229e4b588a6909325ec42448a592f62292444c97b1111220e4bd888290c325ec43049119302244245fc981117d228e4c088a29103260444048bd92fe22f2456c97f115922564be88949233261c4b84903930e24ba476c98711d921f64c8887c8a0b2644282486d932221b2480c991125921de480887682a724040a9409b9202026a479c90111e521a64a08868913f250449a489d928224a221ec96d087906364b6818c8f9b25e43e6489b92ee1f3244ac9730f9921f64b787cc90f725d43e645059232141221ec9030879063644e818c90ef227c0c6486d913606320a9c89502a5026e43e809a90d321ec04d406990ee01a2028c86d00a1219e4338050909f21a40284007909e001a426c84d000d212e4258006909321240034d9989f2017a6cbc63b18050f763b583dc90b31aa442c4ceb8c7233aa5f6c02f17d92f960188be4987b021c61e4cdd8d2a3372420c021108130e63208c389a1f0d2469b44798d16343a14ac3491a5901ae348806a81a300bc068429381060a520b6c08305250206040816c816b007c05a41ab804206aa0d3c021034d06a601081a883b700c40ed41d98062076223bc03308ed1156019847888a7008c22a40418046114a00ec01d008102ce00f80b29a6709546994d13867624fa64bc3371a2532560158c968a6700ac64a449180761242244c03b0911123601d848c891f00ec247448b8076122a231c02b08c5012601a80488a5f022c2974531811614ca155c08b0a6102f601380bc817f009c05f408981120aaa154c08905510ab604482ac855f0224157417d810e05f2022c0350089011e01a804698030914600417f810e05fa5fbc03b17ed037e01b80de81c700dc07140e1806e03820f9c03903e507b601c81ec81cb00dc072445f8056117a060c0270181072601481c883e300e40f841f5807207d20f7c03903dd1196015846488c300ac23044678056119a0e3c029038d070e01481c2838b00a40e241c180520702691c0871a4534d60138d3499db13a467643b980560ee2420c6390c86191400381a9108225fc4504d95868a36326c9c4d10b55364626887109b1f14742554d8d8daa1fba6c5c39b187a10b26c4c39b1991361e36787ee9b0b15cc5884d8382f618da6c0c73b0ffd35fe268870a9afb05d42164d7b8a2e14243e14d798f7a142c3e2479189a21e443854d77808612c26bac30317b9258e4b689629ae71f446b64d71808604026b7c6890fdd35b63ee8b9491a725f44694d6b8bde2ca24afc98712bd35a609984269acf163c5884d6584560a326b1c13906d535860b0836a9abf14f45934d5d8a5618ca61ec7ff187a20026adc73d0e7e017a6accbb70ffd355e119836890df21bc0344d5596222ce43ec8d4e9aa7096411f48db88de236a13bc27704ea0b9a6a8c0ad07220b426a7c579164d21ae028893d10d535360a1862e9a97162c5954d498b762ca26a3c7bd09e61f0a6a2c15b0855350e2b98b2a9a8305e42144d3f8c722cb2422c845000d34f605282d09a770e6c3ff4d3982f62e5269bc6d90fdd34d604f8135017d34ce0c881c69a63064c1b44d2f847e0da2696c04301fd34ae0658a6e9a5309541b4487583aa191433943dd8eda1dbc034887507b9349e11d83689a4b1f4c5934d2382aa04cc0bf4d2182e604840b44d1f8086320a68ecb270afa29ba68dc13306d5346629e8b289a2f14b43e14d158e7a1c2a689c1bd127d344622e866498af0dc41b4813717911d6e3a78c568eb31d6402e875a9a1f18e43b586729a1b0ae41e983589a17016c02c875c87ff16bc2d58265026e2fbc02f43fd87fe01dc1fe4d09850a08fa683c5db0bba017a682c05b00ba0ed2681c2df05b6050405e4d01805619aa67fc30705720f0c173497192e21f3267ec1d317d319045f44cfb83a633943384c418072310267cc29d0f1e1f0a67bc25d076933d615982b11585300e2278c030caa2f7c4ba4cef834633bc0354cf38f9e1f645a34cf18c7218ec5bb486f92fe21ba677cc21059d33b622084d699d719c447c865499d3174c5ca4ce785660b3a490c9210cb133965f382e699c715ac5244ce18d16195248fc97d123d251e4be894694a318e43488a5099bf19043b88a3491cb24044724cdd8c721ca45e14cdb9492160451e4cd989aa1c4266bc71719a5335636487c499a718ec32b487390e601a2668c6b30cc9333e3a587fe999b1c543334cb78eca1c543e04cb18c7232da639c79d0e15296e45d820294af1d9c46dc6410ce101b615882ce80d7068c602405598e6)) (q (ReplayFast.packedGroup 6 0x253c5dd867305d60b9c0a783dc9ddf05543174eed84e2061c1134eeb86d60dbc1418d529dd306f43334cd78c763a8c66b4ee78f920b3a772c15b02f93b8e751865494932924008800f12e92ef60ce8bbc9dc318fc15a89189dbf0ce449f4edd82ba037a053c0a7056e0b4276dcb8716fe2f163208bc49db3198433184fa9daf004400980369dab05ec0804ed382820ef2768c14507793b3e2c38b209d9b0b4c61089389d9717bc59f4ec98a5618da763c17b065a0402762c2a508513b0e29b859a9d830a943e04ebf82f6109a74ec5fd1d393af60c1824704513aee34f8a969c532a3c2b78e289d7306140d44eb78ade2a4275ac55505a93ace0bd8df69d632854757c56f13e937de1968df69d5b05ec3184ca5862a3292755c49d087e1182754c6a319ad214642885fa9d4f110c28684889d4b17744004cd78346335a503c0530d9a281c64d85dd19153a7e6d885dd1d3d3a8e5ef887a9d37161c53f4e918b0a2ca2713cb1d0b0a2cc2618c7551861271e71381a31495021e0438b53138e3232045cb210ada2cd2043ce910e8200a4015866c80a73a6c043808b00a618da665c17b19953a8631d887c9d3f36c46ac83ad1a0d3a762e983fe9d37021c045863484db21bc42f801c8407080c0ff826d05253a6632089189d2f174c2fe86309d2b16842cc810d021216fc5df4e4185660dfc7204e9388a21cac32e4e91982e0ebc64d4e8f8e2e1952746c58916593a2e0b984289d130c6c1898b0a9d0f15bc57d4e858ade2cca741c2c106b13a060e98da49cff19140e786729cfb110427484609cf739dc5b44e7996d22e4473bc581167139d63238848811b02340684e7389d216ca738c6670cda1b3422f4e6f86323292736c7d515ad11562b58afc887310e422a4e6b8a1a135a72ece5d0b5539a639c86649ccf19b4732c9a10e21397e359874b0ccd16f62de8e5e9cc72e0c31d8b709cc30f4c5ee4e5f8212166a72ec1610b65396e3f08a2c9cb31f8451f4e578b022b22655c2b306fe32aa72ac21f0e19394e1eb83d51759266e399899a9b930ae46e44d498d92199a515c4e70a5d25ae515800f002600444b545c98b92352204ac14b012a044249cc6390d2219622e7c5cf109e24e2728c011125d393e00889729c9b1f4c51f4e4b8fc227e2724c2a50f89391e3b88b7a9b831f546e04e458fba2822721c199177d306660c88ce9c8302c416a4e3f92aa21ea71ecabb0ed62ada71dc8010ffe1d5c5e74e398b022aca71bc5390a76211271ac193047938ce60b87410d9a1ff43338261179d38c629a8b4a9c5f1f4c5a54e2d961e0f0c56e4e2b90fa250c32b4e298fc22a42713c07f0106080a13ac7e1172909be137827503f538963f08b469c471dac5824e218fa62d1270fc9bf0e821d2c4e387691395387631d8b429c3717646454e198fa62cfa70bc14b05d1270e3e889c29c2b14e432388949c2708c43864e118a6a2252707c2b306fe383605882d09c17056c21440398026003c01c4e098fc22d22703c7391c0538163a2866c9c071acc333465d83461972700c7d316910ffe40083ff0ff936ee6d885d70bb236ea6ffc50f19d937f618d8de78566379a2a7c2d30f8e153c32c4cb58332067c65a4dfb8a7214ec4214df98d52301a6fbc0dd01f537d62a28848949f293c50488649be71f745af4df18c8e37be2a189189bdb07440e78bae9bd71f8456c4de98cd6199413181c09bcf0df40cf82ce9bcb15142a1810b175d378e00f802105a5378659b8b671bbf15ac5a44ddd96d22d2c6edc56b16713766477893119460d5a6ebcaad0ad62aca6eac7410ffa1ffc33284f51ba705142ef4dd19ba22cac2b68b169ba315ac6c24dcf87a62f626e6c7d114f1372e1a387ee9b930f4c1744dc78d8e199a6e2cb67171e15d45a44dc387ae0f544324885816a212c4424dc18fa22b4a6dfc10d177d36f61e18b0e9b772edc4a487fe948b2914009800f002224a26dcc8e505cd36de15989189b6b15ac5ae4db392022fe465186fc9b631ff440083af176d36be48c89929b5b1f545664dab8c7224626d4cda9061e0c6c5524da9950a0c1454349b786ea26da6d3cda71b522d342f78b3c9b5317a42f58b3a9b4f2da45a585e716b5369615c82e69b47142428984b09b4308ec62b4d9f95aa1c7c5684d9d850a0a240ca4d9b9ab61c2a699c07b0a1e1c4c4d4823c9a03144c2484cc38c82330a677cb610b762d4a658c3c707a62b1250dca1b18932e1c38f8b7498671d9c37d4a1f82c2049250dcb8714162dd250bccf114271c7c32a4a0f92de24d4505c63b0ca927ee4fd8b810e3e2dba503c0291a01280e5ba8aa316fe32c456e49eb8052009c16f49e393d6278a356c16501c9021635186ad16e10126042804893ff063447049fb8e321ca45b649f794e6032c56649eb93d62cf42be8a7493e7022412f89ef84a61c324f5c5750b1a29c24f3c9750aea25fa4f1cb65168e15dc53f49df80b604924edc70b13521d8a4d0c1911341275e0d18c0a93a70b7c16e8261038526de159831303460b3a4d7c4d3088926a638582590e25268612a81c09337068460249918d2233ba4c3c68b1891006e4e5801a92ff26d44bf497d936625f24bdc9ad12f525e64d3897892ef274c4bb4975937625d24b9c9cf12e525c64ea897092df271c4b7496d935e25b24b5c9a512d525064cf8940927b) (q (ReplayFast.packedGroup 6 0x27ac4e789cb135a00ac00d88291e9500ae4f589cf136600944d28027005215d4006800900160b7c19f892f134e1f440158c91127a26fc0e9863905ce237447089550f9e2754661896f12321cec29b87fd0ba624a24f5c9cb135a20944dacf3313a915d601289a505fa27aa015c02b00521b1c3354025939626b401289bb0aea20ac4ea4575801200340058f45136a00944dd87cf0aea25ca7a2c00d001600244be80090016003401289bb0fa63ce62c089729e6b22940d44db98f9a270e0e98db8804b272c4d689c313aa0024006800b004a25fc3e9882512e5387e45881da979b0a2c20149c3801200340058f39004b3d240128f4a933f08e45e640578b6e18c2012c00d001600244e589ad004a207c4bb4025939626b44d383cd001a002c0048f45133e3d242ac8025069224bc4d9853505620bfc02b8029138624a42f787d1127a074c17388dd11be24644ca8639101a26fc70f8e7093873d244e589ad134e0f34006800b00123d144cf8559004a0d2449782b105fe3cd44e182e69e6b174c3fe8f35001a002c00488dd11a20b3c0d189bf0e9620a400d4f4f847e0dba7a4c9b3001a002c004856f12e5390e15882ff0796033c1744e0d833e390a1c3c3871c1900960138025001203f4080815701c93d16006800b00123d247a24f4d879a3d2e3e789d49e930024005800d0fa626d479fc57112f93cd6006800b00120dcc1c4880112ed272e0058009001a25f44e589cf0fa626d42b5857113763cfc4cf4efd83a63bf278fc6d30fdd272e79a89cb13a93c5e3bb886e9397208c41089bb139626cc2c4899f02f63c5a063c3db018e0ba247bc10306d50e4e1c9884f11ed3c5e0158027004a003400580090ade161407c897f12da14b478f84aa992300ac01286891e2e32427a3c0c301f13d164be8009001600342c489729387074c4e14f3f868e3cfa7a1c81912e53d0640d801a9e7f009c0128ed49e7b0b7c20782e0886710cc25f4f3b8b0225f2799c7d91e6626d279ac00d0016002479a8f398fb225fa79bc6170b553cd6006800b00121f3c4b98f33801a002c0048f318ade25f266bc6a319ad3cbe1cd83689e5b1f3c4e74f2b872a0da2794c7670c82214a793c29b05193c960f183e705f53c8e11c870c9e430f341734f1b8d4e3c6a78fc5650c693c7629e85989e370c6c0d1863b0cae250c4a6887d11b2152c1694f1982f610aa78bc52d096518fe31e863f10853b360d18ecc9e2b11bc52b4eff88a2112c5df4ef790fa260a6ccc2dd05b61ffc40080bb04c63662669c1a519a53b6e3a2874300bd38ce02d80590ec136f636984b2981311cc23a8bae94c30ec41d9805e91af1ffc3fe83b107663022136c7d116fe1f5456e87d316961fb417e8a6113aa0ac46de844711ae3bfc54183491546074c59c853504da2dd47878b2508ba38cc5c3864118ee1d2c5c686971c7e3b6a63bc7ff0ffa199c0a28c769c6738cc3a08c171baa1ff433382611a0d376e1e18efb05d1235e3e98b4b1dea3bdc5ba87ed11ae1c54333819717261f5456e82b105861f445bf82fd06920d1c55189a1161e074c1c482cf119e2eec17383c107862bdc1b8836904c2376a46bc7d316963bd446b8b8d17260d1c789c835161d235e3e98b4b11ae3c465928f0f8ada2ce2786c57b1505235e3e98b4b1672235c58783471e1715c454148d78fa62d2c6de8ef716ea2ce429a84591726111c3ea8add05621f445bf87ed05fa0e242b88a8311ae3c340cb8f0b059d3c3653089d50cce2ffc39c8b870c8222544c487f9106e16dc5b4852d02ee18da785c8d31312154c3fc48d785fa2d2c2b88a830a6a0b4446b89230aae15ac2db8b690a5a18dc31680f51a0212c2784c52d09613c1e21f84909def1f5417e87d10fa62d2c6de84471dee09b2779cef315053c0e29686369e032d6c29e88949df7246446e426d96fe18e43258add0562297c50e8aa303a6068c3488939128625344a78bbb1176280c33982eb03fe11bc23a8277019e032c1364dbd8faa2b7415882c30fa22dfc3f682fd1b7a2e4c7808349068e2a8c58781d31e060e2416788d5119e215c4aa8bbb05ce0f041e18af71df62dd431c89910d221c5439481fb0ce62e3414787650f793bee3358de9036a26841b483711bb704dc1df4dbd8faa2b7415887d116fe1f4c5a587ed05fa3c1455181d31e06376c57b8efb0e2a36f47838b75132201ac1ba8943161e2eec1a382eb01962a0a783ca6113aa305c71d874b170e2d6c5c68b390c8214dc48c86970ece3bf64a886729b7b1c540e982b114c227541b982cf1322233c5ba8bbb18620b9c1d78dbc9df72a8c7818b7f15ba074c15887ff0cca0dcc5ba82cf0d22235442b895503fe3bf45014ddb8fa62d2c53089d51df61ffc3fe83a31a0e376c5b44efb9e0a2a8c3ea8add05621f445bf82fd14c2275438a8efb06e60e944c88c3116e93bee78287ed0fa21f4c5a587d505fa200477d8b389e0b1f4c77bcef716953bee38a8add05862dfc53089d51546074c7818f0516ea1a440358943129a253c45d8a030ada07fc2348efa9e0b19ac61889a102720dba781c19703463c0a5e9cbd311b93c0e3358b749e032a0c77fc7d31de73bcc5a54efd88d211bc77dc03d095e2c9277cc36b04ae0dc277bc3491deb2a0c779c57116713bc60578b3887bb0ac4345863900d626440e989430712) (ReplayFast.packedGroup 6 0x3fee45688a09ff305ec31a4ff7917a329a7fac6d70f893fce152842c9fe3059c3194fef80a61ef43dd82a50a56341c4a488049f2f3e5c7f6c053041e01127f5c3491ae128ae2838a2a9fd30f4c15c82ee9ea705740508f529fcf0aac3164fe590362aea087c0530c5205e468187c0812f025c0874fe3843e1bf27f0c1e104313f262278fc89fbf0f4c7eec919132620327edc51318813f662378fd78ee233aa7eac053103e206c5548abb0da614b478f8347068a01147cb4fd380a6207c40d8aa915761b4c78f8d17068e0d1414f80451b4625aa509c63b14253f4602986d30a5a3c7c3168347068a01147e7cdbd1f9b12c421f85329f97113c2378fc98d1e33aa7e3c6d309513f1655382b9154932e617f8cb89f87058c1fd4fc18b6a16ac09c81249f7f02840924fbd8d1e1a2c58f4e9d80a6003c74e4ce18c7233822e4c5c9165617045a64fbb81ae02fc0804fb9877216d42d5813909ea178a7dbce3f14ad2f4e5e98bdc9f6b014c0088013001e25da7d9c4911f6312bc25884ef08c93ebe0cb89ea9f5b010c10e4fab8086086a7d4c28900713db62c18a708073014c01c43dd8e520f72794c6971e51285e3728a1693d71a2c4f54cd38e46334a3ccc053026a017a3cbc79700f61e6274ac5371d2924a60108928934b00844d24c098066302265ac021196937b60188dec898313047b64a4f9382293a7b3c63b1ecd3a4e3518e929a67145c6994cc78c82331a4cdc69113353e9e34a8f14978718ec5e14f2586563c92136c7cf04d938d61408e349f1b14347c649bb832226ea76ec0a11db9338e0298011001e004c49e497b80a60044007801312f531060298c408073004401c4cdb85720baa64dc3d31b49290600a81b7193528f61c4806d85fe01b2513c9a106d1014e5138a41147a014c6714a2799b6289a7d2c0af06060b42611c1bd18453e8e1e68e9e8cbb0c040d1865d1842339a7d0c19103853e7e11d870c9f3b005405f4f9b85620baa66dc05319b53e6609285ae98770bac61d81fe9aeb0ac46ba4f979b7a3c1c2584f958c7219ca7c9c1c903293e460cb82da8e5b1cb46534f8f843a086c0c781c69f1b110c2454f8b8e761ff27c4c2b105a13d1e0528f469f070c24057838905622f4c7c14f87836e0b827c2c0bd05c13e0e1e68bdc9f03134c2d54f7f85be027464d4f7d82460dba7bdc71f0cad2f0e3508bc29ef3048c2d94f77860226427bac2b91c7d3dce48c88dd17b93dc608080ff013a03927b7c4b11e0e12ca7b6c74308b61c2c28a84449ed70a9c3de4ca18d52068c65089b69ed30e841b44f678e2e1bea7b2c01701793d8e11d8710978f0b7c16d8141178d3d8616d839f873a0e7c02f4f5f85be0b6c333866b028213dc5e3c26500bd1c163828263178e315a438c23910e13d7611c836905161c327adc36f0b521c427acc36b06e2051412b805e9eaf0cfc1a0804497871c5c5e14f5589f2051402f4df58a8637d27a9c13302493d467a585dd1a0e31347a6c3a30ffd3d2e40087fd074a31327a4cbb707662002773c94711a63b9c32c4f458a5a18b265fc731197d28be5178011001e004c4bc4f33854e1f124b2c8f312c93cb676d8b0d104a2e4a76dc81910622c3a4cec99d144221aa76bc05112d21cd2511c64d1dcd250651180110026003c4a04e9f85620bfc1734e8191ae0b9c17481d3019629e246bcb411d022b92004c00911ad29860048a609d3b002476b4c31801230c271dc0091db535660048d589b77002474e4c77801231da1ffc00907fd36c60048e3a9b4300246dd4c898012322201cc0090071366e0048db09b3300246d04073801201ca6c5c0091b3501c60048070806f002401b4075801201d201dc0090075356e0048d8a8eb700243ad4d078012341a62bc00918ad340e0048d5a993700246814c9980123262626c009189932360048c8c9923002464d494980122522647c009191d2f3e0048bce97eb00245fa4bff80122ffa5e8c00917a1017e004805e979300245e44bb780122eda5e5c00917950f7618083dc987b13a426a4bbd826e04924f5c729180927562b487e29377095411e48fb801226ec1d5807313aa23ec19b808904be1ffa47dc3ab186e002447d82dd0286366405e49d58756200400483ab13d623ec4ea8d5913761ffc61884f90eba098c16d49eb86760ce44b989410b1225f24eac009075623ec02c89cf085a0cec19c8973128230dc683858d12e9273e1d5813f100126ee1d589bb0ea61ffa4ddc3ab137620024e5c13b085126ee00489bb066e23ec1d587ff189a1d2c0a181c305c126fe09c812693770eac4dd82a7054a1ffc3a581c305b526ee00483ab187a10b24dac14313670b74170833f038526b60a182dc934f002474f49a588a2112c5de426f83a209bc33949298342066c5df45758f5618ca0a9c10b078a054a224c2b313210626224863d0cb100ae29287ba805316ac28b870a801327ac4e787d50011009e196817b084500960b9862e801b06240c082ce80170af429d8918801300944d289cb135a269c006800b001200ac15c892d004e25dc40f88311e5a2752013c02700520e84170402b801a002c004802b0aea25cc4d389cb135a0f344da4575934e272c7a689ac8057272c4d6800d001600244f589cf005625dc40f8f4a805727ac4e789cb135a00ac4dd882b1e9500ae00680090016)))) (q (q (ReplayFast.packedGroup 6 0x1b2430a878d21661a0285dc2f5003211941dc846300ba13bc35e86d72175371676d8dc4a17716ac30786150a2e01ec85d83df0fc542fe40e8b64a17b2e0c50b8b70a1770aa43e0509d8cc61b3c80a4fd7a1762c8a33ec9fb171a2de45c08b6f168a42d47eb414f96e6286452e8b7d15422b6c55f82b1029d0f7652f8a1d15462dd45bf8ac107ba2b7217ac67d00f6006417a86cd0cc61ad4367845f09d24272786cf0d169542ee5a4857316cd42e65918b49216f15ec54050b596f211bc58f4f0d9e1a2c9284ec5b306ce40563ea81f303290bd633e909d003211941dc846300ba13bc24e86c10db20bd485a4cf199e22db43208b6a85eb17fc2d9836705ea072462e8833202a2e2a17ac07b05e920ce4198b8d103a2d8a419c81b10650bd60ca82f503e520ce4198b68a1632e3440f8b088cfb42c4331909d0cfa183c28790b9216e16ca85cc5b30cfe0d9c0ca467da162198c84e90b30cfa1adc2d790b78fc60d9c17a8194a16b3d8c3cb85188cfb42cc331909d0032117c34084e91ec616c43cb83670cfa0652859c66300f600643f085ab0b5e1f74261836708be065436881f28bd72d1c2f58b64a1630ee4857c5ab215b183c855c5ff172942a616d82e1067a02f2853cb8b172620845c7509d8c2a427c3e7909ca14b20d44198b00a14342848528a6f0aee2caa852c56b214715c453a50a1967a3db4593509f8b56130c8168802a13b4274331861507ea01ec3eb909f0da207cc0ca83670b5d427e00c845f09d216aa340c6630032117c27484ef0b6214641b3848d0d02065284ec6150fae1b6c250862d1f71426e2048b8b171e20e45b3509989de117a84bc11b02820dba84acbe505cd424e08d87d30b5e17f43099091801e2924727800f1e75057602f84cb1b1502860ae80a101c9423e38b863b1dc542365be85c116a1422e02d805d077942262c0856f16d217f45a54ea5879e0f445d64c919d4a3242843c1d10eea19ca1d3c17b06720e9c2168c63053e0a9482f86310c6a30a4295804900be050c080505f8c12181483043a7867205ec81f83a70a563b2431a8f550c121814830829f0856417c3e0506180224182842c4ef09ea18da7dbc6411f6d420e14d908187ce10aa83fc2a70d7e086a83ecbcf075a17642e9898107be04842128429065a05fa83dc83b105a2c3c6468b92a0f31f043dd827904a61b2c1544edb9db62c2c40f8b90a0ef115c256907589ce1112839c05f207e410a7f0c1af1fc10e0e1c187f8a0e306e41714dbf821236fa837c801075e30c2836c32d05f541ae14d8212a0c716242c28a6ca0bf417c8315069855618da833c82d1719419613e87c0a0c7059c28b828b20c3003c0098970a0bf145c0b3828b00214176587883b1719416e3e187bb04be0aa282cc8a510cd1e1e3c388169fc73f8c1b450578026003c008897ea0ab20c45be5053808a12c276cc25b0111274e16f82dd13a63b6481f5051809203fa827c1bf178e19b2826c4810ad102a630180a89ff71e1414e87be84e3060413882471ff5412e1a1904982f603ea823c4f91ac7358c214813f1772017a6b1c4f904be358c02f5045868a109421382a1027e017a78bc7791e2d410e05d82dca08317042cf503f87520e9c02f503d8b5e16ac08d84cb00bd3fee0ed8ffb03510cce19a833300893b9631b8ee50c5940ee1d582db0ffe30dc13184f90eb940e640087fd0ea2298281bc9b70c7230d281ac045095540ce11b8010a0630dbc0af8126a05f0e641cb805ea05b0e941d1805ea05712e4432502988de17bc58a47058f061e14007405380a61c127aac0531ea93d5e0298f569eb3014c7ac4bc780a62f1a7b0c0531ec13d460298f509e97014c7a54f5f80a63d7a4d3c053134d0026029800894c3014c5304c3180a630c2043c053010d38ee0298e3a9ab3014c6ac4dbb80a636ea63bc05318ed0ffe02983fe9b63014c6d84c8980a632226cdc0531b3536660298d989b17014c6c5401180a60042007c053001d004e02980129ab7014c6ad475b80a61d6a683c0531a0d315e0298c569a07014c6814c9980a63262626c053189932360298c8c9923014c648494980a62522647c053191d2f3e0298bce97eb014c5fa4bff80a62ffa022c0530089011e029804697ef014c5fb405f80a6017a5e4c05317912ede0298bb69797014c5e549bf86de0da40af89bea04f1af43c484830d0d3dee31d8f7aa04b09840e3502380a629843ff902184c60b82727c0530026393a80fc5e719e5407602981bd1dd219ac27b8bc6a03715bc5a55019929e2eec80287c905d5405e56781d316bd3946318863509e20aaa1cfc053073d358605d833905b923d60298bb70e19140e02980131ca11026204882d105e2d8a204cb6510662e22137c82d10622c22126c1671ac1053e18081d30d2218e40d18659128625344a78bbb117623647ca867505ce0bac13781fb059e0b4c281814f049a1024098886f11e9405630a85ff1726404e4138b66a0231c4438582850479403e408870aa01b014c2eb85d914c235627a4c0531e921ff2805cb07104a2e0a796cf2d171d402656f882515e536860298da0a00f014c3a58d1118ed40160e9869d0ce9400e00c84cf047d02a602984cb00be175408a85ae8137211c42280a9020e026a7dfc15d1f7d40060af85ae9fff1dc455c4ffd8dae3eaa188c3111549) (q (ReplayFast.packedGroup 6 0x1ec67682f10b56429c3649157a18a17f48aad10b22a743ac8a8cb351642453e2b68b46a29b162c5b450cfa28a44d489c824107ce1f543f090cf229743142ff90610026003c7a1cf431f6945265ca85ff0026003c798cf3120ad277e4ef8d4f9a9e2c428a3c4e90882117a8a2c7d90f9e204c867c5ab19da141c86748d79596235c5485143a07e0b8289ac7fd226945065798abd05660d6289fc26700bd44d689a83fd0faa391a858c9df15f53c4e85890ef1e2544d64099134a27b2c9c588913b8af629ba89cc07919da435a89bc2b306ea0d6289ac7db0b5e16ac0af8ced226701ec1fd5131a16e2c8a897c771101944b6676844100e944ae5a58b250af22e427ffcfff156d44a65b88b83171e2c845a38b7b1fb31c7c7ec50eb903243aa88fcb8515b62afc5a48b7d15021dc46ba89531019446656e8305158143ce5ba8b9316962c946248b7f08de33aa85ec819217943965c2877116f942968528b09106e2d8a86ccb19167e40662bd8a76974f0cf416e4a0f894213bc29742f185e20ee48728ba705e20ee486b8241141e436480c90bf21e6100c88c80130bfe404a88cc353088e1a24232846300ba1b0436c81c31a264374809814f0bfe206c87ac00f003543ce3ea90d8a13f15fc59e501984820bc45d390d9141e0d4c1dc90d721fe111c34486d30daa1aec23184670092004c02e85b30b56183c2ff851703861f04154841907be344c84f80a11a6a053c07b9019103a447c59550d9941e0ee486b90bf215a41840078fb51032393a85fc3b90b55283e1dc90d7088e1a241fa8bb3145e004c0078fb508c625f44b789350fb21c7c82b8a0f1286253c2b78e4f0da61b0436c801b0a06338c5e2c1d317892e9e17883b905160f841fb827d07e216cc2d58363100642fa5cdcb9b15b20bfc5854b9b97362e9a85fd0ff088e1a2485f90d91c8e1b0436c90f4a1b31b4c35e86d721b142fe34487c12232391c3e890f314372e1c5c68a1b16962dfc5928943129e3e9a4efc56f0b0a2c4a178c3b921ae0bc44ef90bf224b3224200512390462d8a880cb8d16d220e45c850bf8772435c89149df8772435c89290bf2202277c2d591278bfe42b43699012a24b0ee4891cbb3224316cc4efc013001e277c232511f903a447658b856d1679446e209863685e31ff4178510d969615bc5c842f180ee0ee412085b321aa44042d5828b21fe111c344910d10260bc41f390a70d821b6487190130c6e17f42098179024a005c232805d1366197457a8b73170a2cdc5c58adb15422d2455f82b91fa714d466b465d903619747e950a7a14e419e83391071721435604f90d4a23317f480942f1877216ac409807700f60ff41dc85b3220212942d590ff0fc2187c31b813302fa04947df809f05e203f288bcb8b161a20fc5b34c6198c2445647987cca22742bc889883515f5444e8578535106a2bf2888c2b9221f14d4794510d84fa0a2c87f87c0a2172ce4884cb250ada2d2a809c8331726404c5c54e8f96e62e147478b8aa20f206c5c45105966e440e2b78b489437286c5c9510188c6119c00b89dea1ff12842778466a1fb13bc3e050fb8ade2cc21ddc05b00ba0eea87cc49d087e118a878d0f11725419e40c9066a1db2c845a3857b14fd43ae59185791691438e86d83e721b943064fd90ed16e5090612080192182438c33190eb21f2004409081670b5a33b4265823b08be1c3435b86c90f3943e614390f7846a0652875c3f707f20042871d0c104820064223868908ca0ee4231805d1ec616ac0b38011188208d41f083f707e2438c87586d90da643d462e8f92a1eb4374879d0ef21e32e2c4148b0ca1df206c85850ed970a1c5c5c550eb82ce00441fb83e121ca391a874cb4721cf15c453f50e58b660d8c40250e3846a1b0436281950392317472350dd95462e4c5bf8b87171a2b7450d81d31286253c5e250c18482437433190c119da4384008816721c2400400850e18516437e141870ca1834304870816721bd43862d6811521bf004462082830329437600c84650772016c86050db97262c3c41a8b8ca113422459c50d98f821b72860d0c121af059c0af85aca183005486050d5826a04925d0cba116422d1c2b98b64a18b3cb45c890c5172533165a58b7f198a2c92869ca1b216620745ae50d19566207456050c38566318232ecb8115e22dbc5c58a9d15ae1c7c1c0865c9faf2adc5578ab91f4e2aaa17ac1950fb607ca120c2f500f601e400c90c30cc63f5c26184d10a0e143c738845f0d6e1b4412084050fc2433e3168b94a19b03f407f813b017d432e320867284831f6c0f98240a15f2ccc29a8b449f332cc43208b2e848300540ca824100b23e6280bd01715293f5e861866305ea01e400c8015176642bc738805b024a16c430785ff0ffa1b3436388331fad432681f90c7864e0b6a862c82f16d1430e17a80790772005400c846500b6430609285b2a17f0ee42d95019964a2a8c5c38b9316ea2d2c5bf8add150611bc50b81d301960c3480c8942a16733c485950bb96da2cfc5b58b1908de331a859c659142e2ae40d18a9aa13f10543e04f2d9e5a42fc5c74f2d9032208c5b34e479db63cb2340ce4717050bd617a80190d02371636986c708c51a0685682f521761a0400c86c908be13a427786b30d96198c03d909f216616c41b3819503e60f7c3168dc48d03) (ReplayFast.packedGroup 6 0x438c7dc8fc30b691ec613390650f6214640094fc39c8e0f7c7fc8fc30fc5438e13a834d088210fc87f90b52003059c8569001002542d61fb83f9002618543c68518931f059c4c74e1d9c3a2cfa848c07b141e41927e1cedd0ad13cfe3f0840302c6059c2b44a4d949a2d9c5c7883d1619364e3c0870c949b2934585883716c92936417883116010d361208533192a1b241a68a4d1b253cee87082330e1a1c44268879c9b2712942994d9182c63a72356cbcf076f0e8c6d8434d848214cc64a86c904ea1f645ca85d307ca20d48b24275848213d43568663076e43841a68e7104e90d3600c84011a66059c009427584820d341db86ad21c2325435b86c9102a09d4526c5d3214d20562d1870b0a2e1e7213acc95093a1adc13a840502c62752252d0c5191a462a1a6c3b7048212943e7834c894b168c40a870a869b0edc12084f50fb210041a685d5192a128402f87db081e43841fd8d911ff2403c2689057001e3cfc4a0440f82b218d21a6c241076e10043ec83b70d5a198c12084f5192a1294368840f21c213d43ed834d07de32342f181390b6a1344008909093c73cec524434d869a0fec7e1815901fe278a207d127201a178a200c01709a6364a1dbc6ad0cc6090427a83c10d12438c2f28167222611648bf84010d8e1ad436780490fa629342ff85d50c4e174c009805f050609f4133918d076e0f9c207910f216a3dc440d911ea31b1f5481f83fc949b059c526518ba31646345b1882916014636413882b1611462e5b48b8d107e2c3a878caa3158239bc5414401a2fe1ab488990e302ce0904878918b0ba6187c03d8c8d0801462e8538167218a460e2ff862520ca004a878d17f0d5a460c3f090f0a3132e244138b64a30f20944108b08a30b2cd4590857f16c9460e87185fd22fe43128c0c5d500bd45fe40990e2a227438c12086ad0cc613d464a8e710d92204c85385d304ea43c664683fca1af01cc86b50e38482438c8894f139e2643c28bec56d155545ee17082db065202f28bcc56d164145de5718ae10ada2b928bacb3722e72c8c8b5c56d1691449e0a1916aa24b01e48924fd79fae2aea889c6ad0cc6090427a8c951ce2127425086b70da21b2488990a70ba617648938b94a2e340fc16d516f882e18d28b6c5890ade29c28b5c14505c1444e27a8e710fb233a427a8e71222545868b0883584de2e2441a8b0aa2cb2cdc5a4856f171d444e3ec8b950fb618d4889817b1eb645948b4cb3722cf2d242b88a80a2cb20b48b1cb330b1229f2889d11322c32c345c7883b1715444e889826f15e62e0c54f8b7b15b22e248aec2b91e513d6e8748b349067145c00946ad906609047ad85a30d5a059c29980191a66004a8a4c2570e2136461188d91002145161c0837b155141961459064a27f40fc16e5139a2722d9c4158b0ca273207c40e8b00a24f44843f0856919da058c892c07b080944862b48fbf0b69438e00b84411b253a3e3eb8cf0931f01e40af8ced0b6920ce12083b90a66005c1788833131e16d2526c61f00f61f54202498f9026059c89281670ba601ec30f87e119120ff2419c24109ea119c29990ff0772111c5268f5b02ce20cc8938012906717941e0868920021b4c36c86c121c633c44198b8b1d1e263c5be483399e24304789883310360f9c2fe8af116de42bc56b910785723b8a800c27d05161f048534f5b84820ee429980171b270bc42da4a4d802e0bc440985b485e304e40af812484830bc488390e11b260904890900102ce4514526845d0d9a11647ad915e949b40040b38d9305e2441c8709145224209048a3870b0a2e004c4b68a4d0b154006178910721c2198c6c982411f022f842d5900112fa01d401b803b099639c4727856922b944864098d9307f20bc488390e10cc609047c08be10b5625f403a84cb0fb239c44bf856f1c9d424e1cf82e09eb7451403a87e10806424c02f8233072e3d6a1eec3dd1719441e6c982f107721c441b385b29ce71b4c360879c8b17003c2c54a4d8d8e29326c9c2f11ce643841208d9302ce34cc0098bb30d9a059c007801321ae10143f0915ea1af003c72786112291364e1788e7321c209047c08bb3093a1b348008d93006e42ae2b4915e9b27364c0074bb3a28e2ecc22f4e73848239cc1784f3d9722441c5c74e738772435c3568e731a6616aa739c3b922412ece02e90108d5b0a2c38542f19e7a0bc4401836307460e94739805e8b1701d44b985790b16415c2fe8a4885e3090417886631e7a44fc89c90ab0d8e1b3c3668049228e3de45d987d50806344c8ac8013219e16cc2ff860f0d5a34d43f680fd214145664bb8f4112e12ece7bc83e5176625ec0098fb5106a006a855c24105e2198c79e913f2272456486791452156457e4b9897d22bb15bc4bf5159a19e17f43078013212144fe03d828304fa33b47bc85b300e60d8c08d845b227d4516007850f1ef142ae8558012a26b18043088b94a19f2f8489685aa9e7b1ff48a2913522720bc433183c10d12433c202807b19da456436386b50d9e1b3402487ed0fa616cc86a80a11e7a03f485c910f103642d28adcb8515b62df466f8aa0a16b2e045788b4515ae2de454e8abb216a0acc320877119f70c0467d510f95ee2e1c59c8b8d15462b045bf8b4b15ba0acc887511195762a9c5528ab9155a2a148888ab6a2b3451489c90cf080a))) (q (ReplayFast.packedGroup 6 0x1b4c80983bb06ce16c423186c10db21b4c1dc90ff0a66445c223868913a6474c0128f4f0c6e05ec3ea91e118e617943cb865d1a9e447a4e9c3670b62118c36991171e250eee1b385b108c61b4c88b901306ce16c423186c10db21b4c232805b077243fc299911704820eec36c833b1e9e466c2d989d3002a287a1ddc5330772119402e805b07760abc8aa81c30322063c00a8711206646bc3cb85ff051a3d028f0cb7515ee2e4c5bf8b8d15ba18e439482b923ae38c477145b18b620d9c3668c950ff945fe3f682de98e746cc0148c728b630d9c36686b50d8e198c88b8e71192a16c402d86cd228e325436780490d6a1b1c8bf91e1233616cc3e987d50fda3efc07e9183221d478636691470cc60cec8cd82dea2ff1b1c7895155a3360b8288bc7cf06cd42965b58a99160a26dc55b509fa14a445a6e8cdd11626427c59344a585c20b6c1a080bc86cf0d9c8aa917f0ba6325436484a522aa45fc2e98bd4a3bf1f6c56c517fa2aa0d9c8bf90a70d9232528bfd17f17a933fe0e98cfea2ff45541b38601192a1f6425086c922fe2e3c8dc8834a2ff18048dc826f84de45fa8e1c56f237546e67fc8f36a2ab1ff48aa4deb99be37aa33dc67b0e1545561b391c30d9246e48a3915523ae43128eecaf317062a7c5bd8b3515b22d1c15c8cdf0c8214d471f4cc595ee2e1c5bf8aa315ba38c415c81d30c82331443d51db8f7210aa8ecc5e50c6145561b391c30d9246e48aa51d78bfa16aa8eac2df08360b828a7d14f1669474e250849d0bfa18bc2b481791f7e16ba8cbc17b232d47465c891cf967247362c28b24a3973a1c57e4e2d9c5a2bda662c955198947261e68ade8bd717ac5c84e319c622ce2777c6031dde16b27a1c7850e0a00447a19060a38f04642d751c5a0f21c32014c4d10051388e14b82669767388c58445b1a28e117c5d9870b0e2246cc02d80150b6201e43ce51c3a372429a8e0c4d10bfe16aa012c603004945b62d785b30c2a33b27adcf2914c53cde7ad8d1da2da3472114c35d06b209cc1144e138c2e01e479b85af09d233b43c08e12a37f1e0440b49a39bc6268a6b4c1371ad146f62379004a3772b945658afd0786235a8dccbd50c0216ac7a791469b0b2c9c6c28b2a939705044e550d78c2a435a8dbd059034d46d615c8ad8813b027401b4367a3220d9a819c603235d16c609290330a2e16c28d9c70b050a1c428d8c305063a299a7a0c00f1f6a00447a09060845b08b403981dd032946be2d8862f02aa04928d3c3b9234b46942d5436786ce469a8d6c81b15ad46ae40d8b08a34f469c85351a98a6a3b8a8d3c533226b0ee489a85aaa34b18045ca51a395be0f3456151a187020d728cfd0330e190d9e2998366a33b08c4388519993de1f02709c115023e384c02f4367a3320d9a8cdc5ab175616ca8ccc4650772016c02e85ab0b66287c00a90109c27384c0384fc599ea3f128cbc33901fd46561e98ac886cf0d9c8c8c5330ff92eae0b090d486cf0d9c3448bab2322118c25086bd0dae33c42fe85330bca111c8ca8e470c6e05ec8cb89cd142a29645798b7117062a7c5c78b7b168e42f438f8771128633ac60e894f17f211cc23a880d1cfe1bf47298355108a1504771519790322d242be8a80a32b2e445a58e470c6e05ec2be8a82921f243c40651938f1620ca8c8c367218942268448b90a31f2d9453f85831669353e57a83d315b5284e6a783d314253d3e250862c9427284c5754d4f9a9e2b42509ca1315dd353e56a8d9f14152eae29990be931f068c55f436788c612841b38bd490670a7c3e04461801e04921b3c601055b14cc3164275966216045b042418d120f0412084f504ea0ab42308441087e20cc4c78d4f0cc6116436386b50d9e1f543e7879700922eac02c8f4f0026100c69d83971a26178c2ff85b50a320d9c3158267082a1f4c7b887b18f62460e85a9113903645d285acb1f168a15ec53e5091a1221dac3b48b76a1232de43b88b808f631ec45604f4f87c220441d18f129e7f0cec16e4d4f84ea1184419898f087e1104156824109ea119c87f86d30d821f3c5d580590f2e3d342f18f1307c2004c67dc5ff0a312eae5e7805f0baa404a230c24109ea0ab423086631ce11ec65bf8b25171a2b745a58b87154619042378767056233ea230c53304810d3636386d308c10ab613a824117561ab41a68bab08b2198c13a8833131e10fc220824109ea1ec484d85d500be0ab48534811850609f413343f5a2da353a156c5d5002e0fdc1fa83e52226004c2da836706c6099c156821110221f64854851901ca02fc31580f9106a2cdc8318b8e97432cc42c48a7a8f632eac3318275069a20cc4c7843f0882090427a8ba10baa017c8c185b506ce0d8c13387b90f612e865d5824109ea09d41a68441087e20cc4c78f3f08b200642f18059023605142da8f4f21220f84009860f17413d3e1f88f4e9e7f0fdc85a80130a1214942da81390bc52eae13a834d1e7e20ce220871121c22eac1b385b502ce20ca79fc24104ea3cfc800cf4d179d3cfe13a834d131e43fc79f843f0882400485383f7002646364088518a2ff2e2c41d8b0ca0034004889c3f70c2a004a871cad1060a2ad2848d09108053f0e11987109e7f3f0c13a82410ba643fc1a6843f0882323c85a90651e7e2e527e1c24109ea119c35e8275069a110421f90ff216a) (q (ReplayFast.packedGroup 6 0xa60ae8441005216cc08d8e5d003209046c98615218a391c8a5829f03d2464c2778629205e10a20f4ca0f0c2a43142fe80192296364c723829f088e1a2487f87c10eca07a422b90ea83d3364c8a58e47053e07a41208f4fa05e0da2507c6150032198c22d8f4f00bd18566c986150c02004c5268a0f10653d3e723914b205e384a73ec38910b1388e1cb8e138456388a6ffcad9079a2c2a6e2cb37164e2c447ec8b2e974b16042c28b1693cf251c50b493d83462a7a384cba506160c3c545434d84f20da20f5c22b06d107a6115828521fa017a0e4c56f167100a672e80292366004a0aec02502ba1ff40e48be10b5644b4274834d0f9e404c0f48f4f219e33b473e87d1045e01ec84e41e9804a08cc274834d04823c4c0f583971a4d07260ae87cf004a05743fe87091bfe16cc08d8e5d1ef20d4c1378241088e1a2449e87d103923c4c80987970bfe17f4008823506d240bc4f390c119e2371436f9085083e0a340f4814f21ba3f5440d8b6f215e2b5c1588ee29b8b0a6c85649e78d9e1b343ea80490fda02fc05080fd12ff42d485c881b22150726012815d088e09bc3fe87091bfe3de449e87d11cba1a2436386d30daa0d3402e84ef0392279c1a9823500221f5430785ff029e434c4a1894f12fe2dfc5928b4b08de280a4bfc81d16c2405c6618b5e927b1a244b7897712e2206c40e801b12ea1b1c36986bb0bfa24d44b6893d1fb225fa384c15d0f9e09040128f8502ba37143848e131ef245626cecb430ae229ea4f3cd9d00f640523ccc6cd1ba107ae274834d09a201cc0f5870c8e1300943cc83b9004a057436689e683d71e7473986b51cf90576012824103d605743848f93207a427c1cb91609f271ff46c9d0a70c02426a384c805214e3e4c40b85ab0e120da20aec1eb004a09047d4815d0b5e40f484f8365072e364c723415d848200940f58fa902ba0ee43cc415d848200940f58fa90ffa05743cc8e4709d240ba7d4cd27100a3e4c5f0903d12e625dc11988191b2625c27c9cd271c263de472e897312ee01cc417914b0c0225d27c2cf630b5219ea709c5a906d5279e8a387998b660d94388415d805200943c086010e1a283c119815d073247120f5c7fd004a42fc6ff85b3023639747c281eb1c26279c3cc826f0482111c34490c51c8e17fc2fe8011046a0a7c1b4839700be13bc3e087651f523e4c36b90eba1e643ac89450bf8f3242fa856c1dd05193e167098f8490671e3c4194e13a26a1e663fe81eb0cc6279c85686cb1c260094120916d1bfe16cc72e8799045e0da412e915f0fc643dc284c5090a2e1f028afd1d70c1e457a3ccc11b00be13bc3cc90c4a3372ce48c8c589150545b6896822f06d20e5c7235155968615e458e4e13804a384c8aa86150c02457e5078d9ca2ab16ac8968ced045e01ec17a50ada15a3e12896c5ab0b5e13a486bc11b00bd42b601289e703d61f648d2916d0236198c2748ced00be01ec11782f50da2451a4f3c025219e37fc7bc8e5d00e6279c3fe914a93cf25cc308860113cd427e01290d72079118e35990a683d7427c0f586bd08c5203e180803f019630ea0f5d09f004a09bc2328463077201743628f791cba16ac0e487d7225a42b440781eb002144b64b9801b104225c286bc3a3100542ae1178194a13f1acc3eb8f858ffa429a777c2b115ae3aa45434d29971a2a8c56e8c5d85623ca24e9cb7910362dfa4c7c98f15411e662ff8d9c8cf708ec1b8449d873e34a484943bb96061c7c583426f804a090413784f50a6632541cf8663093a1b341b4836b05c20b6c89381230b4a1e6405e80ed045e42aa137c02504820eec7bc8c5d04de119423190ff21f2016c33d86d30d82274c7c291590fb23bba7c2cf85072a427a7c2c36903221292777c97d12ea15ac4bf49d39ef231743e790d722b23d8c3cb8cfb1e8208d41b483951e2519ee4e98d6d04de274c232805d00b6009462e824107763de433d8eef1c8e0e541b48f8500e608fa7c2c39506d23de40c88f849ddf475c8d3467b804a09041dd867a93a7009462e89d31dde43126cec011101e367413d87c0a1ef00440f4880e9ddf2f544e9c26f08ca01740128c5d21fe118c12089d30dae447c77781c303220da41ca8e469ddf009412083bb18ba3de4137846523ae274c23190ff223e3bbc02d90f71e060e540bd8f4f06d202f42ff82e308421f04142879ea1ef447c7234eef9ec6457a4e9c02504820eec86b826f18ba43e487f8f790dba274c8ac8f63035e1e5c67d8eeea1af048430185ac9ddf203c0ee8f408cff15bc59f426f804a198c13786c71a2631742c5c7cf1e2509be0128241077609bc35b845f09de35b433186b7004a3de43168eef0bfe19fc407896d00e6162a407d0f7002109be331802504820eec7bc8c5d04de1b2422f805b1f0a203c7235079963615e45a04f85872a3b7c7c2480f9c261b2422f84ef0cc600947bc85ab101e185486b87c120f2004413d8194a23f18043164b9f8f020572137c02518ba09041dd8f7904de1b8c64b8b9f1c8d445e7b1807520671c2c8d9879c973f00943ec8b9504820eec4e9c6010b5519765cf8ad884df198c22e839f21260da41b5811b0f3202f41178edf04de25ca1ddc4e907720e7c331836906d6424c0918799046608bc89640258b62464401243678fda45fc13082dc804b16c488b836708c6) (ReplayFast.packedGroup 6 0x1b2c014815d1c8e09042438e468b6320648ad42418c5a14ac817824121ae16ba243c15d0d923ab42d7812123ae3e345f087e101be15a2231cec100bd06d640f8b8482bb1b2c01485d10baa017c723902f04821b2c01485d1205e175402f87e10cda06d40df89a123a60dbc1f081230b4e05748af42418fc619b41ef81bf144d0576222848701d900a601287d1004a1f5c01440ed802604842da4029805203b42e98d6d004903b6076802909ea009423386bd214d03b62318025804a1f3c0ae8025005213d430885d319d1009607683b9005213d4012815d0ba61764755824122422e52120c029200205760ae87cf048200a427a80ed08ca005c87f83b9004a3ee42da85d50b61090601484f501da119c0ae86d90c22119487f83b91d5600941208fb90b6a1754090805f1f861e5c28c80131e2644d486e415d81da00a427a8465002e43fc1dc80251f7216d42ea85b1048200a427a80ed08ca00947dc815d0fb20ee42da90ff0242198c8dc9160996306e48544663a30a004c3c788168b6304940aa863482bb057407680251f7243fc8dc8e4687132c2c1c48abc82bb00a427a80ed077200947dc90ff1d561f842b485b51dba3fe472340ed8052198c2e980ed0b6211646e2815c8cc700a427a802501da16c4220845902ba184400b85b5027204942f1807902aa39420aec02902ba174c5ca802901da16c4220815d0bb2009421f9120894332c4716415d81da16c42208017004a00a427a82410b6a04e4092805f00f201dc0aa815d0942198c5e0825704a610a48b046638f36205a250c0ed0b621104012815d0b6a005c0148139024a055427a85e3048209bc40b43b795222d045a18acb03a6432a0aed0a701da16c42208025002e00a421f824102b909be3d7863482bb16d409c812502aa13d402f826f1c8e0a940ae426f82723efc2b440ed876e1f3c0769001005103b61db80ed004a00a427a82410cc6128422c86d10fb209bc8b08b95205e175402f87db1ff20da41a786ad84a61092331c3b701da009401484f50482451c37185b50272017c2f187d922c240bc15091a6876f03b43318025005213d435686cf0d9a39c48a38017087e1f542da81390242017c7e191e5076e04e400b80bf0f2e01242f187d301423c4c70980130a3218ac07c90b52172206c4e98b87158238c469451e5873e1292356c0290d5a47928f3c0111e61479607690a6a3c718ac2144d65971e275659b82998b0a2c8a076c025005213d412086c70d961b24076845f00321f6c7ac918503e204e4090801300be1e3c14c8d6481db009401484f50d92451c22f8017087e16d409c805f01da0edc8f140ed8cc60e7c849917b1ec202f407689d4a3c700a427a86c9228e00942da81390bc6017c36582411c8e0a9481791d30fc2009c79b51e1951e074c56451d3854a40bc214842502f60d3a8d7c52519f5469e21491a582f63cda8c3c63918d146163c68816a2bf00ec01b85688b470a948178266804b00a427a80250b461ad436084668b4700943e7802909ea0094308824119d2457c23384650db2168a8afc025005213d43088ce90482198c36785a31ce133a68098c892315168e00c85a30ba617542ff862722da3c4c02f90330f2e33a2308c6c70c21448e5bf8aa3170e2c3c56e8af7178a2f9c67f50f7a05e0db2674c2970faa10a40f8825705191846369846688b72b845468b1b158e33fc57c4025805200942e9845b0c2233a26a5d185174b2e946a54ce99912283a50fc821224520e641c8b088b4b16947ac4615991e283a22dc02919d20096012845b0c22431222dcb95004b364c2fe8601005213d42ea805f0c4e1894012916d04820a643e0878b1c8e057621587e3065a3cda012c0290b4a13d41208f59004900a60ae84410ffa16ac01487cf21ee18540ae8029230e01ec03b915f0882005c22d90ff143d44a6678912888b7461c220801708b2116c03d82ab143f287c2d9519386760b6a50fca1f026618da8c3d16d2025460e36c8dd0a2db17fc3018012a1ef185401490f70f9e404a86ed0dd0032071436f84571c25457e3e9861e9a5f0e5469750f782ba11042d9811b1cba185401482410f9e17fc2fe80131e2643dc36c83450536442c215817b230543de78990dd003244d40e28e1308ae43da8a5cb33168a44e62b88a7ca26b0e5419d90f2a25b2e1459b8aa116922dcc7e98abea253251c42e8655217543f612e8368a1ef1f4436f50f386d209e421250eb9686417459850dd8cc6116c709d02f1c26017a86cc29f0851434e6b48a1e906f44e45c98b69106e2c3a867cb39164a15b471746158c2a00a485fc6d31b8b1f4c6e846158ffa057422086030bfe004c8d985fd00521f3c35d86d30d8e111c34486151b8a42b6885909fa2ea207c5decafb177a2bf26e2c629053e05ec3e0876521e643646e2909d9fb241762b690158ae229b27eccb131fab161c5384dc59b8a2cc27d4c2b113212ef62b68af88c2b1b1c87f86368053057422085ab02ba110400b80290c2a16cc72e8bbd100518566c9802902ba110400b82410b66397450f8bbd0c2a04cc8628fa91c8d352e6a58b10995f2b246578a6e9f5317fc214829f002500a63fe80289f273de45c88f85971220a45854f79a30e4172507ca0f17222c2c4158b64941f283c41288231601283e5b4883d161d07a655681a3151d))))) (q (q (q (ReplayFast.packedGroup 6 0x2cd472390c51e46185472390c50a5a05745c78db916e207ac57986890dae105c8ee8c810c5937ae1318bc699031b5c54f8b7117061c7c5bd8ce9054a46946404cc18f521462640c42d19820bf45fbcabd0702112220bc52d1ff201143f08c8083d714b43168b8f17061c7c59a81eb168e30a40bd90e683d733a42ea86d7153e14b45c18b7b0d1218d47fc817303d62af40358943129e37aa0f5c6d7008a07ac12c8bb904c63df420b922683d700a476084ab09022fdc0f58e4e9b73185459a8e47218a05745b88b7b0c7247fc90385fd0bfe180c5a38e4f0ada14d414f87851642043c36b842d085248d454f82fd07820f9c5798ad9057236e2920c8dd05cd481e8628615166a391c0ae89d51e471b8459082a724423a6a4ead1ff240e1e0c3c28e4f02e630a230acf230c2a3c8c64789d4a44b05ec81a49d593aa17f4881c82523953c8e88189d593aa18544ea8f2324821ff43da9225189949063a987fca47704dc2d749d5903227540ae90c51e463d143704f23a4763c8a91fc01314913c8e79191039032431459b85fd220548d681783e108513c8e91d92351e4548f67fc87af0e1948d691a923b8ba618522a7c94511a2153c48c5239802a02f291bc3370372084a91ac819218a391c59b852d1ff248ce2c48a80a463161451d522f8b0a2c62916cae505662aba915cae905662aca914c2a7066e40fc21251ff8a5647fa704ce09097d3e367c68568a3f71ed48fd5227817a0b8a912cce90c6604cc2d752238cc6488c0085217a42e25f2911c785233d275636b89d4a4430d0c90fc17b0859487626989a8a43704f431952198286017a90bc58512d948565308800a427155416952119ec6349c265902ea41f1dec23a8670a41b0f841f18e4ea40340bc9004503801e140a231cd0308c5482e3c2829f07c2043c2145209947615bc51f520186d60da408d9200a3ff1cf401491fe83a307443be8f94a40f14b490192058e7e3b02901c05f02f2435a900c23300bd47fe39e84cb23fb174427d51fb8c5a1cfc6744fa184aa3e828fcc4510e6219528fbc5d3207147d627f8432a3e70e6c40251f18a5a3fe2831c47d0075359e8318d6714dd413e02e904ea3a714ac02f507b8ee22c1a7c2caed0ee22bba0aec15d1f0a2e4483d8c8d171a474c5074f8582ba323450791d31ef23e128f7c963132d474e3a591d2a38f210448c51818bfa15a28a7c0d5006d43ee87d8b42a2573a145a2506d8ade2b8a0aec15d214d3d0e09c85b4987717ec2c283a68bf72aac1828ac6874f2ab41828ac882bb057401286890d961b241d387390bf62e4457b8aa3164a3d0c3368197037e06dc80884cb09a6017c4b8811901722ce40518c3b0fc2406a61dc0c317222dfc56e87e30572074c18780d7187600fc5414f438d922c943658739004a43143368b910cc6268438687af0f0a4184301858f1c8e212e7fc8a828bf70e9c39c86c90d96057401286890bf619b40cb81bf036e404426584d300be212c54f8b2115e625cc08c80b901463d0c3f091809e87030c5bd8ad90fc60ae40e980d714fe00fc1868c3a909700942fd83a70e7219b40df815d036e212c0db81bf0e72404426584d300be391c40c8327207e25dc05c82dc9097212c3f1493b8b0a2a32425d0110996017c26990c5103233a42fe91c712ed17ee0ae83a70e721b24365868920da2c842fd87e1229d17ee57990c50c462af41598b8f07022a7c5bd8a15139a198c2c88ad903a60f4c1808da511ba238446f88d111da25544ca8c0b05a245041ab8199011e087c5e0870d0eca3d0c33b880d029211bc236846b0bf6212c49d4d6595b6353c5ec4ce587020acc1ab49c3955615e455745b186360c8c53243a78d9205744e190c51c8e16c45928b9122560e9c6b245b18d921b2c34491ef171e33945508af516fa16c456d8d4f12b20c3c0e988e51b4947be36486cb00921a2440c8c810fc220648a851d18bf22032640caf3153e2e0c5bd8ad90572337c0e983d312b2239417382ef05fa0c340618c8114fd389626d805e9c132444729465f8b0a2b22012c65f0049270e0ae86cb0d921a244e14d658b1e2a0a672cb8f164615e470449c3938633943f0910a99cb359440c8b7b17062c8455e8af3166a1dc41598ce512a2236c7124ce59d3214d471249c3a3a23f146728da90b6220644ac8b7d15422b6c6a789c299cb3f145bd8b83153e2af456c8af30602337c0e983d319c905760ae90a697730e5c5dc515789da13e42d5415d82ba1b243a7875b22ae046c2d78ce9218937fe6ff8b90a3db1e3c14f828ca3d7004411f51e98f1a1f028f2c7e1039307245a551d7979e1ff20aec15d005219b43fe8bcf04c236c28e9c5d30ff946e60e98cdf05622f9c790518589a61114385851520651e767b1823b032a134438682890f39460606a8f36a29b11f422251218b5e16ac08d84c700bd43760918be11df20dac2da8ce9028a13ac2f1415d82ba429a86bcce90c6134c61cb8d31215542e619c90729c9f003c727506d8d923c8e40c89d49d5733a481e4d6d8f0a3c8a674c5d12301198e26887830e15057633186c9164a0574674912a9a970f7c8364ce9972217f48a646638d92198c8a9486d87c24362331c15d0d9217f46a5429390de231c149415d82ba1b246a5461183320ad40e7886c890f1334009424186d60dbc141823e82bb) (q (ReplayFast.packedGroup 6 0x2bea8ccc7811b76467c007921690d34664434483d907620f45b1483990722c0286bc75521ad4a2e5a4882f16794a0e56d882f159d21a6045886925061f64945910510622e549468c8115f94a3679b91f11d0d4a2e0458f7910d14a265af882f16f94a1e5b58b2f16822c6c569871f089e0ae48d452858a5640fa941c86901164a063ec927fa25622ae41691048f371e6c6dd4869970622ac434508786022af2455c8ab153e022c3ec8b4716f619045c78af30d122cd429a927f16e2421c3b287db15b20ae442950878e3e190452c89cd0fb6205c56c83c10572074c74c887b11ba25445ef82ef210e311460280cf019a066c604527f81161f645a38b7b15e61b24590846f0fb62b648efc2b91c7e4012455c08b0fb22d1c5bd8641171e2bcc34486d70d962c845b8871f166a14d422791df1dc521a65c18b7b15e6022c2c88b890fb62b6415c8b350fb22d1c43485351e522a7a434cb4703ee0ae45c7871916f61d9c3208a59142a27343448b350a6a38443e6889b1f6e3a6443d896108de11d4239895117be1bec37e8b2110ea19cc11082230da22fb45b88655180a32cc219809b122e2eb44558051000e069c058810510d149f6065830d05d549ee46f8bdca4f323bc1ac527787da0fbc7274e119c222d1a26bc51109ad49d65bc927396122b5c67f8a9ca4e32cfc5a28f6716821d9c5a2513380f244ca266c079002e133409285b4a4df04dc02f5199a3ba4662936cab50c722ada935c5150a22111403a479b80f201dc3cd51e78026003c8f352698f2613444d4926799d216aa6bfc7931afd499667480a90b55498e25a8c338c8230ca4d4c4d11351498626889daa4bf2b242b78acaa4bb05640b180fea27f0cdc89f5245a15e491456b525b87da0fbc7da52598542108a92bcaf5166e2d2456d8535057221f2923d24716f549563c783ed102d494e237925199fe2f9c802446187f2437403841558b5e18cc0aa813308c1493e261805ea49b2cbc8f08caea493438438689bb0cd93d365e787531e993d0e33a855f05d92ed626892491e862ed2925c4c30b5523d639d88f49eef0ae41c08f76a493340c33151df8572477a923ccff15b1491615c8918a4870c6c4eb523d8022004c49a52278c024772911c7db07f5486e5978b27230e2c421fdc07900f61e341fd8816a41b2a5c5818cff15a1481e30085d523db05e431951d7868610aa6ccc3f71b3201ca8cccbd5011523d647a91d69ef31f644ef48f580b21e0447a82570ffd3d4e3c0852d23313a5e1f691ec974f02ec5d34dbb87de185c40b46dd8fb62b220aec0d7006d022e0ae808b0dba1b6c7a991f7172244047bc8e97150636ec2be8b4aa3ef3d4c0ae808b0db61b748fb8b891052209c5858b651d2e36ec79b51f790423de450f8e9722c547762e983fe934b18e44d251a7976e17645e58800934b30144d28654a3032ab42c48a648b1b46042c68a6ea30316242c08a748b1b16342c48b2aa2a708cc7be4281979e0a8421241938502064c0fa50e7824601d274bc3430086174c0bd8c830c623a5c2ff86031ee2420c74e50d78bae1ff285ecaad0ade2aba84bcae90b022b8a263c4c3098e1242806d00d1e9142260dc805ea0d7206c5b141dd83ba41aa805c30519593d4e04590a69e4704ec09e82dc9d3718c4316849f23023d4c2d74e798b1229da6dcd0a9212e0b824eac5d10a4e18b230acb3310362cda141cb4510362d22049c0930169022e04590890506323c30a48db900a10b40ba8c4c8c2b022c0ae8283218a2e4459c88db1722185437048db8dae4732425c58f16491856296858910950a0e0458e470c2a0a0c6dc8a0e8c2b391c664808b1cf10a0e5c885d31cf5022e0ae861516f62dc40458283191e17943448a0f1616174c8fb85fd157a2d1c4ea8af3078e3e2c8058771101a2654469885d136e236c54f86d716410a0e0458c8f0506022c5078e0b8ba636e63fe8cc18f6a486c62649d58ba63d2a141c08b191e0a0a382c1671c15118e158863903460c0466f84178a9e2542141ccc9141d07ae141836a8117057430a8b71218a391c5c781eb082e17f45a3808b0c0617fc72785fd168e2dec31c86d70a5a2a7c2318b830e3e1c1457989d5234a3c0a4eac3730b6e17443fc8b35207e260c29a8abd10c70acc43e47058ee20a7c31c8689072e40bc1ca920d19d22af40358943129e2fe466186fb0dfa072c25a821f051a1ea401484fa88c714b430185ff1c9e47fc3c2810f08c61754781441783d60dcc30a8b8f1c8e43140ae8b7116f629644e686890b22105c59087051706218c1cb902f19d214ac316486395e62cd43b8871f0c72113c7e490bd08da11ac4a18bdf17f2262c37d86fd0ff208842e685cb10c51c167238615218a07ac8ff89d502f205cc681805f2446095c5e089730e0a2f224ead0c503d647fc4ea86330b5e1ebc09b805f17ef095c5e449d58c2a05745b890c51c8e07ac20b8b21166a17546748d0304ae48f474d4417971e2dec34486d7153e2cd44ea8b830e3e2fdc20b8c81a34a30a262fc4c3198213ea5fbc373072e0e5486b8abd02f6068c0358a7f129a02bc18c8c5e821f0a7c3c2810e83d718545c78e47218a05745b88b7b0d1236e45c1871f03d617f42ff860322a6393c36b829f153e320457991dd07ce109417e832717ed32062fe85ff241a469a0f5c61502ba) (ReplayFast.packedGroup 6 0x2dcc59b8aa117262d244c7811f056618e429a8db70f9a21f44a8899311b2250c0e8920f1c823a4c6e18ca7101a17e443746ad85664a7431c881b0e522a8c7188ea300d500960128caf01361f4c8ba8fc50d124a6c356863910361ca459c8b251c62113c77146ad965a133658c856d167d07160128caf0dbe3c4c94a90131d3618c40bd8e8a818332bc04d868901824a540e286d90fa608b4889929a845b23fc5ba41c5804a32bc04d86890fa63f148879091038a44b45c541c59036286a060ccaf013607147898345038a4a547bb8caf004a026c36c87d31e26175426680c0835b0a1c0fa411f97161dac5c940c18baa026c36c87d319d232bc150811f09a2169c728817302f63d0407180c1014645640d6822c823f17542e88ce90b6a047c35682f184ca0bc27bbc09b0db237123b1c4f90ec5071604d87ed03893a2e74591689e17206c7794e8ba52627cc5c68b7515462b745608e738e523dda4f9c81b22950bc61788e8b024910067858b4a846344e459941c5995e1b7c012809b252a404c6748f130462071403e826304b60984386919d084a14441458e7284631754674809b195e1f4c11889f30802461412f8265084927ce04d85d119d232bc36f9159023e1344248903513e6097c132842c93e727cc14b90e1085540d60bd862b206927ce36f8e7313e63d04386817304ae10b208fc5b513b6047c356825f04ca109414584048d5b40cc388912504ae1ab2118c231032a07cc13d8289050e2f2421250f5995e404a266c9af099a123a827d0910ece2e1a1b3c01121e9009604d87d301360d9c3668025195e374436687ed209e33a4883c5ab0c5a141c27382aa94372bc45c086411df90d9e04d87d306cd20fe58f857f16c519f62278b2486cf026c8f08367166e2d243e78535195e2e2c57a809b0ada2c8c36c8aa10cfa2e143ea928e8cfb32bc948809a86cf32bc41f929f220e32bc04d868906ce1b6447f881b0c2a2c7c227867c91ff2ce4592844f14350d9e6579293220e33c48f0809b0dbe4a541b3926921b50d9e19d89d5240640fc02c836705b6096c212842d224a05ec0b980bd21aa005c47f51078136441c3e78caf253f2dbc94ec81b16e9441e04d87cf220d4a563ea809aa20f32bc949809b252a1b6434487d50c724a6c394881b167238c45928add089e441a94dcb4516664a662b68b1ea52f132c2e885aaa52b026c3e7809b23c232bc948c6df25223c4a949d25315ed49a640d9268a5230cec4ea9203207e0b6c0d9825504c6096c5e0870d0e2210942169159051613440b9800ea3c347846f0528fa2ba2b6a77eca9d15ae491477e523d801e48f2946c7cf15ed4a063e78b74a4d32a7456b92451612237467f51e1813647843e78ddca3c332bc8f0525390362bc28f0c2830c2a206c2b58b62a2d7207c5824caf813632bc3698b1b165e1f4c2b68b40995f026c3e78caf0da6433a657c09b195e1b4c80ccb23166e1f4c8b54caf81361b4c92987d3103e2ef404d87d3195e1f5436986c716322cfc8ed9018995f026c36987d322ee1f546574fd58c7244ec9404caf8c721b5436991db24d23f5431c846f0ada2a3c56491e114de0ae4802830d17ce32ba943ca9115fa2abc18982b310b1203e5478ac923c22ab40f4880f14dd476e36986d500920d1c0bd80ff0c6a3dc40b191daa5032a445938a71155e0acc1c0831910b149a65368a8d16222c4c56380cb0a6a0ae40e98efb1fd13f567ea8b26a27715b489d525b82f603fc7b88163084d494e04d86d32497467c6e851fb8ada2b828efc6d31ba1467e3e9809aa3332cdc57d8fb9903e2ce2509ca131f7142ce22790b29fff2b8c5988ac9165a2a3c556871f1eed3ee65898b4916862c9c59f8f53089e0edc47c8a169eeb005c06f4a1399e215846628fb91eea353c634895112aa251450991950a6a113c7ff887aa32b465457145618ab233c46628fb90ac23dd65468b1d16222b8456385351eea337a2b0cc6912b225544728997101a15b42b04fff95a20ae4575456195c62b248f082b905de158443d4fb991ea29247c287710a6a11bc54d91df15a93d4e5a5877116853a167ff8ac094932c743b88b2491eb2cc43b88b3890d31744925483f8f9e026a41ecaf516462a84586925315b505566788aed16ee4a1c5be409b811621a404d91dd02a920e63a087fc82ab23d40aa8b8916ca20fc6d08b0a82ab23d441e8da11071026e0aa9161213621a4045809b004a49a45249277102e1e547428e4e9493426c8b08a49102e1f643ca8e8520ae2ed47da4e85a4ca05cc7028bed84b60984214409b8116055484d91610fb621a434492691d0a273450a8a5915e62dec5c78b3516e22e2456c872924ee205c3b287951c9e0524932824319e60ae431c853510f61f34771895508a2112c338867310ea11d40eb8bed01362eb2742c08b02aa4a025dac82d1d0929261f683ef24b600440078013105a006a0aac08b10d21e045da8f53102e29248fd8155005249243704f53902e293492a8dbb24b60044007801312ea20bc72741558f022ed440b91fb0a5a3d4c8708ce902a9292604587d90dae454404587d910d21e045da86d7091e1b2c40b9199149a3ee492a8dbb24b626bc4178a48a333022c3ec88690f022ed436b848f0d96205c8ff91fb08ce43844d79199233e15bc90bcb4910622bf28cfcb371062))) (q (ReplayFast.packedGroup 6 0x3c1c8ce8a1b004a372c7838fc507022f4c6e58ef49e0f2ce46f0c81b16652f4e40d8ad717a629f22fcc5f91671235e0128dcb1f8a1f3c7408de1164e2b945658aaf169629c41e98381015e0c0c16888cf1776365446b4e819b961ce40d886630cca14b47838d9520a537860128dcb1bc246745714de1804a372c3e78ef51f8a17e46f08ab715a629e41c08bd387a62f4a6f0c0251b961f3c77a85f91f8a37842b88a649bc300946e58de10ae2299a6f0c3810a6a00946e583d317a629ec74c88dd0fde365417e8e8114c52f4e057830317a517e67e28b2f136228ec4fa8aad1592465459888f514de0e046ba830311ba237c46888ed1d3226540538c0b19ca14fc4068183044617dc2fc8bae8bc7178c6f04d238ad62d7a2f1c0a1004a1f3c2f14ced9eee2cba2f1cdcb0bc6455c59e45e39dea178c40e90a28bc7207459541b5854e0d142f185ab0b5e25746918ced085a199409b875a814304d401281c5014206d43e78f13169245f47dc9130836b162c3ea81c501422afc5a48b3716fa04d401287cf22fa06d40d8c1b11cc906d65868af506ea14d45c281b50c822a04092883c814304d40e280a10f9e3c4c3e7802522fa3ee4786cf0d15fa29ac2bd8af89e1b207c7864fb986821fba050c58b038a04d43ea80a09ccb1ce43328667228e39920dac2b3194a233c43e8641036a2e1a050c0250f9e45f47dc80a124062c127dccafd103e2d2a092c3490fdd02868a292571a6a02840928fb925032bec934c57114d504963f78349009203e40bb81710eb604943328017228e32542d552578b5e16d467491470e9e19928a2c73903624a5c332866708be26845e04fb99f8a3ee45718af7154e2b0c7c18a689f7345147dc9257103e2b7292bc53524ae0c2446e88d11d32329455c5257903e2a0a8bec52d0fde18d43168f9702ee33a45ff875b04b61f127e7c33f20393f3639c86650cce451c0df81b7202106c639c86650cce451c0dd81b1202139f68a388ffa36626ec38841c58f9e20da09ac7d3038a2cdc5be8135004a39f43e7917316e618e457a8fd117161fbc34582fd065e0cec1a29257157e23fc55088cf1bcd39f60e28b37026a00943e78f13169232142b68b22990b1fbc7e78f96838b1f4c64281c516de1f3c94e41c5990a3f340e28c850f9e274a0e2c7d50c7239f464280250fde0bf419d83451f8a1f3c8be8a1b0f9a071446c89d715393f363e7929299773f34259430985720c2465d517da15e206c7184e7d8b16321609a917d05fa321473e832f1fa20cec1a283470fa647847e2916b10b24174572516ba0ba2d0242cc63920ba2c4c5578859152139f63e987d5026a45f464282fd004a45ac5768aeb15be18e4925834106923f3c5538fc5151239f4570524b95ca46762b88a68a2d746748b5919ea407207c5bf519da33a2c0c40f9280a3c32cfc2b88a76a33b04d48be8c85004a18e48ce8afd06f647841a083491f9e4a1c58951e1804a29c48f08587162547863e78f96a33b18e464280250a6a46741a083491f8a246446e8fcf0ada116a7e7c52d185218b407a8fcea33b00943e7905d1f2f14b431a862d027e33a40be807900ee3e5c3e287c30e7e1e7a642cb2f165a46741978fd106760d141a38fc5162232144078d24a33f1f3c5bf519d95f6207c3e78b38a22b0bfc1818a6a826b1f3c09a506b85723bec67f4ddf96ce41ac5b44c2da22a343209ac837225a45f417e8345065e0d1c6ef8b6716ba2ba45b48ab3152a2b3c80b89d707a630b46d240bd813e04d405e51858d223dea6efc7d31bbd460e5ae8b2b16d22acc54a8b61159e45d634884628bc744e48ba85e2a27313e489c517d804a1fba8bac145027e10b289cc4f10f8921661c088589bbf44e46ef9157903a3bca89ccb37103a2ce2896c025221f0cec3f749ad875226b2745c69d152d382e556917d155d1e668518b3c81372a745788b7916de2aec58480c124e5009604d87cf004a382c3cc85d319921ff491d8c308f33026c70587d30f3136c66d890d714c1382e0128e8b1c16174c85bccc90ffa09945f883b5027a18c25f8ccc90ba62fc44a44e0b81361f4c04d91831d16009404d8e0b0da642dc8878fd31b42462a85bd0b716f1444e4138b5ea21f2dd44138b5ca1eb15ac5744fd3a1c23f4c4138af715822a8c7188b870566335a7e9d22b152a2acc59e8fd316c1438659c8827165542de74580250136382c3698af116de2aec54e90af0c720acc43e8943119e01ac4db871519122c22705c0250dbe37447058cc8a06b2dd4581882b16b9403659c8b2b10562bea745c02501363c2c74586d924953dde5af856b16813c2e2e98cc90ffa455c5304e8b8136009465786df1d163a8c8c58cc913aa2982751ccaf1d370cec81d4e9396622d0c2b58b609d1740340124caf98da2f3c81c402581361f3c0128caf1ca3274c5be402581361f3c8cf80249437286c55d40258136009436786cd009232bc7288b231692404c78987d513a242da728c09b004a1b3c3668049195e374494a8e3f13a23c4a71fcf0b2295286e40d8ac093a305ec4c7c3471ca201e47b842f19c7e31a2012c09b0f9e0092060cc2d136d009694a809b01821b6401241c5a526206c5ba8aa31ce62b72060c1c521ea32bc78986df13aa480c02c80c10a660ee401480170b6a097c17848ff95ea274450c8a5d1716) (q (ReplayFast.packedGroup 6 0xd148a5881b23b5216616189910bf23ffc42c86c70daa1b4c8fa838105660b0c6178fd5162530be29a856d10fa29b454688cf1cdd21661c082b30586461c42c905d169629c459f87d51d022b2c7a983d3185e3e9242cc2b3058636543f782fd10b147d682e8b3ea3b738c461a90f0a30f14b46ca90f5808a3dba7ffcdcb02f60d1c65c86d500923dc408080ff01aa3a7405f829f07ce272a2fccb2716722cdc640881b166617e459c881b1ffe2cca2fccb2d0faa1b1c7408dcb0bf13ffe14f864b1ffe44f46e5817b068e1b54215804907ce3dc27ffc29f0da6345c3f78d950f0a0cbc7ff4991a33226445edcb4b15fa207c5a449918a6a3c4c4c88bdb161a2e4c5b983c71b6e264c2b6880d16461d94872852d230d2f6e29a82b3070221f43e688cf11ca15b487a91db103e2c0c57c86c71a1e1f543f78a8b09422f6c56251db964a471636991b984da1fba87ad19d103e49a24c8cf130a6a0acc8dc8991161a21f4467856d136e2c8c6878aa0932314d415983810ada43d443e88cf238a207c57c86d318f6343c3f7871515160bf44c851c5961e2c944db8d0f154546e67898535056646e45868a8106ea30d465251b98a6a0acc1c0856d10fa233c8ce881f15f229ac05782d105fa3c7a8cecb0f194a2a0a87ad061103e25ea63dc6d30a5a31ea81acb03194a29da676c81f166d03be0778ced206a3f4c3e7903521d335fc80950e1997242826a2c345054e35ec30f81671a8940d63e7918b0f9e18e441b88a720693f4e6468da119e103be0778cec82b7343c58d40ef8f4603bc6bf87cf02b620fe5a58b3d104e2d120add0e121ea438429a87cf1afe0b0c15990a1202632346d08c890e2a21ec5ef856d107e3f4c4138b5d02b644727e9cb75164a056e0ad8fd2907f20fc5b7815b00d62a72870c7cf1afe43845994ef5904e2ce26bfd0a11ba232e61a38f1e9903003c0098c8081df03bc14ac7cf2315056e02186d91b46187c0b2815b052925b60078013002225b2640c01112f9221617f806d05a2067444244558faa3f12077c2c30f9e20dc8508dd1114e1b4c3ea80ef08a92fc62b68ac6914f1b1c77a47a789e614c23d1c591004a02845bd919d114e1e8c31c864116e22e0c04387a7214e3cdc0bd86310baa33a471d8d7f24ee2fb433347a78c722dc43208b83166a0b0c65c90e88f47229c8ce80a117e22dc464880a117e22dc4453919d168e2cd45bd8025171e32048538b8915e60acc29a887b12aa21f4467898307021f6c56c8fa514fe05ec31885b719d21fe43d187a705e228d45908a9f054206ec7d64cb9a3e206c2640d19d114e02846404bf1914e46740508af317e232e28d0c96310f532e632582b3168e2cd429a8b8f070221f44a1898319022e245cc87290caa15443fc4c81966a2d1c2b68c811641229e8ce88a701422c2c5a38b3519722e2441492271721447e0b886309973174c2b68f451641229e8ce80a116f6009445386390c822dc45c18e47197245826bbc45d00bd32ee2968d7699731ce43c088170f761c2c924852d228d229e0508af3233a2d1c0128b3505662e3c29a87cd11e6239443e88cf16160dd45bd85911c8e458465d87db15b22e6c92383c300da32e474f81d519ca430c12381a9114e383c449809499772cd41598375194a29fc32589b70ada2a7c59080430a5a32ec88f43c5878a44da88fc52d223d46760508b9498a714a462951878e7247123fdc7fb1a75401e36490069ac30ea46b050418d1e461a5e2c6971789327629b90408c8b1e843224c6d98da341c81c4c91992232744a4509585d2033c0669094901f1a3c407518380b23aaa8abc629244945168ed8dca99833d5466042819eaa0a02149c083052544d618991b8a1e70f84879504780263d023fdc7fb208d408e02e902280a708ec029512387c244d20e8c69103a1168e02e85a2893b017424e4cb9856232e26ccc7951b31413e15092368c8b19bc82746118c8a1842877c7531d8142de15991a0a1070cac8414fc78a5a3f1a250c3530941137626e91f497370b0c5cd505f900e43ba829c60720bd400e03d9002886713742194c3d888230f27aac2651ea93eb61a18faca01b1dd40eb90ca8cc71ce43314f0b811e08a273ece7d0ccd3bce5bf91230d2e2a8a3cccb2715f629bc1848ac889db2d2c57b8a83161e38c456e82b91df60c221ffc4ed0eb903ce0df86668143028407985d31e1642da079c0f30f9e00948518dcb231506565ba868b224503ce3e780a1004a0ffc77a87d501df1cec3ff8f8b179e095c5e085d320a61f4c12e8d7909221ef43c282610a661e6468781f30fde12bc07780f30e2206542d380a300691e667c585d30fa6323c3cc43ff81420ffc2e98cc90ffa48ec62643ff8faa0ffa3ccd00d1de61e644159131a4d22bf21ffc0a1191e32bc3e7802521460ffc8298ef50fa61152829c5d70bb22f3c62687ff04ba414a22acd0f0fde40347af826d225a20ac22a512da3062d7a851c7d32141414e3e28d790a5d3dde9258ae29ebf2acc554882b15813c1e1688863119d3bd686b874b18ed34ae447811097a734ac59340a18fa6028250dcbe70ced235e46b869d0d2a2a7246bcb1f0d2e2a322f1c135037a087410c829b03e904d60db8f5e8143028489687d5014204d401285e31b9645a446b8a1b168a1f3c40d8b4a9437235c0128dcb0f9e) (ReplayFast.packedGroup 6 0x274c05086010bfe1b1c7dc85cd1f9a3c345c241b18362274e05086011e2506c605086010bfe1b1c7dc87d50b9a3c347e781b08b9b14b43f78f571edd13b619f86cf2039065621b80a10c0206545828b7f09da2df4657853f90522de2276c0a10c02480a0cac437014218042f2853f0b9a32bc2e98f4919e2065484887d509da261e57e8829168913b629a84a1101a264c92284a1101a265444a82b910522b120caccf1171a442c3ea81951a1e13b22e6c0a10c022f6c0508601130e18e42e6498781421804789853f014218043ea8535130e274c5868adb057215c448c8a8111ba3ee467f86d51541274e40f856d15f21b4c7dc9268930f2c3c56e84ed05723ee448c86d511ba33fc551453f8142180457d8b390a7e32bc2a0453f814218048cc44378142180455b8aa9158214fc320926d157210dc4c3453f8a7e2aba4c3c81f157d14fe55480a10c022b041e38aad0a6a17944c38abf0ba6274c29f880c93a72b047428f8b1c79261e40f8aa8883b10745ca4953866e407241ec1bd026a17e610e821904f607d220ec087083a17e43e7883d1072404a459c6c70fdd20f68ef910e907332346d08ea28f47254480245f9956617e455d87cf104e2b022fccc8f157e1f3c86845cd96e626445ba441d810e0a543e78837195e3d7a0fcc7150f7906c641e8b48810f16443d180ef166a2dec57981b10c0617fc3008e4f172247dc20e81f90c7219045b88b83010e364c23ac29f0e721e143de41f98c022e448fb82b3168e14d45bd8a1514b217942c88db71c2221f44a8899312c226244a181f919222dc46478b8917321dac4c3920f101a11cc729891108ea269c5c144759ece32cc25f41f98c022e4430185ff1c9e17945c78d93070214d46db856d16420acc43e88cf132625441348a1514b2273414f852d1a2e1f143b287850e2a20345c187f90dfa0f4c2e585cd044208944358dc3116611d490785530cf20b540fc81d8883b03bc3d181b10c022bcc59a8b470a6a2dec2f2841d0c7219045b88b83086e391a20ecb9116160f1c6db8993101a391c41487710ba62e247c58b8283632e54077c7a3058603bc300841d03622bb457b86390c822bac577843715ea17e492986c71d0117e65758aef086e2bd457b881f15bd10de2e98838836318042ff86030bca10dc7e981b1165e2d044e98b7c83633f4c3e482c30c7219042fc8c2f12a606c4266d17310364a648ed41b185863ffc26686c7036236724a9c2c310b2324c69b86cd0faa372c3f782fd13e6353c08f8aa1101a254c6b24d3796e6206c5b74c93868a34da617c63916ea442c453c6cd237110de30085ff058610dc2e98cc90ffa099468283b5027a229c6178b7916fe20a45824c2f8c7219046179068914f229c7c58cf0985f30bc7818c930e822e044148b0699272c0c4148b6e985f2dd43a08b86886f180421b8a4996fe2c1440f8b7c886f18048cc82c30c72190421b8f13099a1b1c0d88b430ada2c7221bc6010bfe180c78986410c720b0c21b8a4904161ce45c2881f160d082e36987ef0a5a31ec3e286670022096c10581c0949318e45b98991903e2c0a21bd06116ea2e1c39c8c7a883b1e8c07786010bfe180c21b8b2f16822bb45bf8535056621f44a188cf132229245be85d3191a36846448c8f19922dac5bb8b7904ca25245e183ff09ee13cc20e8b1a94932cbc5a089d38586274c7ff857114f126461598b2f05862c141ba8ca51052207c53c8b7916fa229c85288f58daa049221bc7a301de18042ff8603086e2b945718af711ea26442e98c8d1b4232246478cc915d63e1438a826512923f2c1ff84f709e61074570499195c62b948fd8af50586216492948f595ee2b8c1618adf0d5a174c3fe880104ca0ed409e91fb15ee3c0c442c82915e11ab656f881f15e914fe4ca8455112910de3d180ef0c0217fc30185e50b220acc35685d30ffa200438a82650a7e32346d08c8f12921e5c1ff84db09ee13cc442841d11ea28fc5a589f916262d1459f8c931ea62d0c5e1844f1f92250c771843708da30745fc880d1c1249c247ac535253221ec48c864512aa258c4c9856d163a2c944b68b1919ae2fec4068479151a087c1e081cb1e4d10762ff8637223610743f786d922ae16cc248801721a522165938b3911ea1f5431b8ac9232a05ec4068a6f132a0c0c93d453f8ba61ff4400826506e60b0c68283b5027a050429f9069110a26447188535215e20a457e4991910a0acc43e87cd1232233c4728993149230bc3ea84a1132249ca7eac7ef0faa0d2a617cb0f15461f5467f8adc94930acc7f587d5233a12848a589918ed62032442cafb167215064148b328a7f174c40082c30ffa09941da813d02560dcc38a82b3114e1cec29f8f030a822d2c57e8b13167e3d4c1e3844f0d1e203489489948a8314d448c89930ada2be45928a49078e203229fc2b315f62c9c4d889f516722cb447a83c7101a1f544ca8ac911a6237c44a82ff17ba14fc2a088848d5b0acc3d180ef0c0217fc30185e5058626442fc86ad16922e4c29a8919132615b45918859023e20343ea8d4e90b33ffc36991868d5b0b0c30185ff0c0217944c885f910b2476c2b686ad1faa2c7a356c2b323b614d443e88cf12860e0461786890d9a1b643568a9d16de068c75a8658985f372c61787eea3b72d2c40d8b449fab206c5924c2f8586)))) (q (q (ReplayFast.packedGroup 6 0x418451789411f0625aa029c17f0fca014c0778195086e1f5409181551072119e57b8af110362bd2091c17f0fca03bc0ca80a10c0632344e8897e80a705fc02985ff0c06130409186270ba2174c6749047052f0a5c91a412382fe014c2ff860309821f5462c8123208e15841f0917322120a0c23385a98ae226ba233cdcb068e05ec7b886df042210aa091c17f0982316402986030faa048c4e889f32246274488585a908cd27ce30185ff20ae25b42bd894093a3372c1a3817b1ee21b3c02445a9903642d20e2c34702f63dc2091c4c1024640bc0e28d130676325c89181bf1db20b7402f813b085907162608053024640bc0bf86030bfe071490091470b520f841b7801104662f423d8c34724b5130688589f3098215b44c3479da02a2c4a260cb1f10522be214ac8cf00d908b614a880080a705fc4cf805309821584116917310364a6a260c05302fe1e744cf87d5220e17446748f27009227442608f270faa38f41e087b09e4f0d1436782a10376372c023821c9c7b40bc8228bb906d2094c4d084250fda199a694c3472091130619d8a4109811ec635787b08b4f2e1c6948ac088cf2b6c55f82b116fa2e4c5c58b8521ca190479340538f3a05fc4cf85a708ce16bc090805288cf15848b985d119d240bc23383e307c2411c2b08f3b24c21c543b2929b10363d32233cce922a6349c23349db85623e924d7c81b14f9169e0bf879d0246169c4d784d11fcd26be7c08be1222e38f42d645a7824617546748e3b04663cec7e185a721ed1e760bf899f1e25014e5f085ab238240f4233801100a63d74130879c88cf45642698f810ba2119c4ed89af24d6123a7a6cb7f16962c947e58b749e4f2d2459b8b230a6a1a541784bd18e0e2f42786c66b04c61992116cb7f045a3ef45ba4cc9910a2b72076c0ed0242437433d807081db01dc03c80ec933f174c664899f205a13cc31648f991f22f12501cac11fca2afa20bcaa315ba2dd4501830103460ac420b4efd938a28345298864937b26f45028a4b10c93bd627c875e9d470c0c51c417f8fa605fa580c29d03c7078c10d4ae995d22c045678cff1529386e08d81eb83d60dba6d8c7c50f7609fc154414f966e2dcc591844f029d368638f8ab89aff23e46614531896212bc27785309a8b49d45784cad85d237248e44c898a960b42639c8a103512c5e367833f1079235e57d88b315591abe46b8b7915321abc58d4a1385fe0c1c54248b385fe32b241fcb7915762a7489a8b80877f09941df47fb89ee119a20ed1a7133d07166398e3d0b6505fe3e7817f167a071420e8b270afe2c4c65c8f6c883b05fc41f4281856237020bfc17f1afe07120bfc7cf038a05fc41c8db082ff1f3c0bf41b58ff631620bfcdb1116606d40e287e5083a32241cd8c591c362f3c12f907d14262cac896856d068a0a0458b842d07c6343c0bf4a138ad63bd459948b38f9e07146d08db0836b07140da833b11663a8a0dac7cf038a3a8c64687e5083a3bf40da8a130faa1b1c29a856b16be2acc5b08a95202e2b3c1588e99060223747cd80cb1b9629d20dac1c50d8e32346a28dcb03693bf63638663195e1ce46b686671b2a39944d08d9308b240bc7be8f0d0ad6320477e897c9e1b48fc4ba8efd87c64842751c7cf038a32348094e818246480271ec11b1c75382615e88489b6315842b58dde9b333e840e182611ef9364e3a68d109b1b016c02c875e902b01640df8bfe89830e7c7b082dd037e02f412041238e86132c8d9903318e6205426085b50246445a6b7c39f1ec20b740df80bb00bd3596564856b159d34de33680290ccd32be3638e68985f046c1b84bdb85622252524cd0f2141284e59c8b2b103a2cda14ad0d7205907160e2829493e72ccc4148afa93a70ac41e682ff2129267e80087fc88c30fe4230461793a6048c4cf4461824219ec03b861708c203b626980ec93a71e5411c8d9909a61c4a0e2c7e5083a07147a68f4a93931b343f74293867622ca0aac0a10c0617fc3ea88390c0217940aa90470526394242cc42d04fa109a149c26910720cec42c8283110a0f4c15c85610a6a2724149881b25310a4e203849319261fbc344829293932dcc08f89718c723f72149c5350572206c50889c914aa2dbc54e863903a6246443e8efd116e23744a889430ef63fa42b886751336033c066886f0526302442f819b003a07f2442d1ad15b5216641c856106762d2c7188b9316ea2b745c6910b0c720ae4394868b1926246443e8ee30fde2a8c4a88943088e3ca42b88a03146a27ac5c38a8308d21d940cb89af1ac245fc16d8bc9016e08dc4b845618c2a2ce20aac8390142180c2ff87d5067606c42b08ce3110a35bc0aa45618142180c2ff87d50c02216405085ff036220e4300833b0c06158459f905716261a3c4428d8d1425221614f8785021e10b481f91ff1a8d158605085ff03621804885856d0676028430085ff0c062b1c4b683d30fde0a7c34486d50ac2043c8ff903f085921660d8833b19021f545968b110d1e2ce459391950fde1b542b0913d0092043c7b84437814218045608aad155e06542ff8603086e2aec40d856d157e2aac6d08c930faa444221bcaad155e3ffc42c905c832b06545538adf0142180457b8ae30bfe10dc6578884886f2b9457a929323f606c636985cc832b02843008437032a36c452481b10c82) (q (ReplayFast.packedGroup 6 0xa478f8cb90da614b419d91870bfe3f448b780e0805305fc0918053192600a468983950676448c76c89c9085a0b747d0807d82f602f41b7402982fe048c6c480530faa324c1a9802907c60f8403e90470bfe148431a817b06c501f61f083e3191a272403e85ff22da3d0203ec3e107c645bc2909046805305fc0918053192606d40a780ed0eb201f42ff8603208e0d941df80290fda43cc81785d109f618dc2639156877f324c6e590f486cb149c314902f052e386c02f407d824605fc02981b5029e03b43ac879721ba27548178bd106d2048408d807d00be34c471191590526411a076c12302fe06d42b087d501da0d942ff90470472316c07283711a6a34a4116436582fe014c09189d524010d8e2b0916907ba083e4d7820b8ae2476a0a7c17f0246014c64986cd1b96011474080e10bfe180c7b785270c5240bc214836904f2094c8f540e18d9a324c4ea902f17a203841b4811b08b2268402f8bb91ce1048e0bf8053029e1b4c29687ef0faa082c09185cd1f7217fc7cb420b883a180c207412386c605fc029814f0da61f543f78f510a5a082c64285ff0c063dbc1ff86d31a1e083c09187c30f8a0a141df420b8da645f42ff860304161d3c3ad8ce902363c0c09e836a86c705fc029814f0da61f54296836506c63214301841d979a130420143638da645f4301836286cb05fc029814f0da61f543f78f510a5a03b41b18c850bfe3dbc1b283ff9faa03d478185d10b490d963698d0f041e048c3c287c286c7198c39c820a829f05fc0a78f130ba60e8440042af8c821bf2146c6d913e508b68b384010b520a0a115c0bd05b9053e0bf814f1e26174c40087fd205a0d8c5f9414f82fe014c1158f13045a01ec3ea814f02fe014c2e988010ffa10746878373074640b438a879707fe0abc29384f706ca0a340f88019092212a4344846316fe2c3c5ba8add15822a8c5098fa888c7105c2318afb1f022c0a231c829107d105e562882915ad08b60bf8053045a08ae1158f128527148423d848719f508b63ea814f00a605fc789899f083a343c2ff860312d641846718011001e48f428186911c7908ae2e98801074a40b42938ee481db180c076414f82fe3c4c2e9822c81c3289c335405382fe1f9402980e101de065421b829302aa45da070c17f00a63e0c0708d13072a0cec16e814f07be08ac20b80bd06de36547d044179b961ec436a804884570cec0a783df07c60e5468989d1036e06fc05e8ce9048216cc8a38cae829f0e545d8842702f602f2070cf8300a605fc7a8835301c20f8c1ef83e104563654024814f1f9e3cec7da880f082e1e0c7ae848d0f51105e5f08cf1082e3c9c231422b82fe1b1c4e8822b0bfe1ea42888c5f1af21d3c3ad8ce902f215d2115c22b19011ea629285ff0f860a9420c8ce90c6508ae4a0857120ad0386029817f1ea23e0c070807b00ee3ffc3d48d951ea61f54407822b0eca1e146788be108c6105a5f0cc871d162c62231ccf108c639948b590b31286253c63483b68457014c7c180e10f5205fc6ca807b00ee3ffc7a887d5101e3d4c14f8be10d1230bc678822b0e2a105c8758d7f1a423db40e5821f051935fe3b8916a9a43118c6788d211cca45ac6bf90b29ccb2cfc29a8e64882f2dfc5a58b25158211bc20b4f27a2d61dc46ce4e65967e2dac55a8f4d15a134865bb8b431f962db21b2c3650b6508ae14f87c10a5608aa5f0c29f1a8e1f0c115d02f246a18a4315822b06d11ea614f817f0d8e3e9462882851e9d0386029817f1ea23e0c1a980e10eca34846ca80490faa053c7e78fb51e4e3cec29285110f06399434487a9005247f481790eb06d2087c4078f6d17c1203e5648aad0562203a7b6ccf11eda118c4b086fd19e2367c38f8b3f16d62ad429a8f4d85620bc2732c05302fe3d440708f831a4236543ea80491f9e3ed47938f3b0f0633c42888353029e1d9462f8d790e2a39948758f4d12c23f8a7a6ccf110ba3d7c643921b1e9a3db6678885d1ebe321c7b684629ebf2cfc58c8b6b15a246f454b446388c62aaa732cf550b5534860bf86c71b2a39943cf85ff0a22317c6288d79205e35043ad4c5f854a499a070c05302fe3d447c18fa51b2a01247e187d51f9a3f3c7da90dd01c2348479d848d1c662fd462f8f4e901f2c9c5978b11101e2cb2231cb1b158e2c7458c84631519317e02e85d11ebd12362928ec1005233a48908633091a05e462f805e9f9f451430181c49f9b47fc9004fc382fe3e947a88dcb0faa3ed486e8fc301c2348479d85250f861eec1528ce90ec23d7e89084c31ebd3f0e7da80ed1e7614947ae87ba9f6b17fc3018f3a9f4b05fc3638d951f4a14ac8178fb5144e371a7dac52b205e1d3c3ad87b719d205e408d89cb028d3e963e187bb054a1d6c6748f8582f218da7c1c05302fe3d448564e8b9d162daa62bc23918ad30be11c8c2f0e190efe71983be985f30bc6814f81960a2a2c5548b0708c62b127b6c94710ba42cc85d4e3d8a0625ec0098ce31c7a28ba5facd5317ea00640088f5f891a46ba7aed1831a053d4e59b8b230b0e2a0279dc94112da161c6404bf195962fc45644235846a0aa2793c07901da1e7a71ed13512dd2f866248f4c97a33d642d749f3867e1fba1dfc3bf06d125fe1368ac0898309f43e1423584a643f2115cbe1046a08ac8908072824725ec7da90571902) (ReplayFast.packedGroup 6 0xbe40f286850072147425842f985f207d403d82891a8e14c42b38491002e0392434c16308091ec63ea8ef28f37142c28b8634812302440988bbe8d570aa413c827d06d11a7e29b8b5a8cfb1ffc3fe86178bb62982300ce3b0cda06fc0db901109d6017a1b3c3c102f6475a12dca1f220108f672b8ace83e71ae426341b3967219f45ba41338d3e2cd2012c7cf17ae18040d9823d02662cd40d98bd70c021f5c3ec8b471a6207cc012825b22c21e04230881724ca15b47278b2104fa345a12dc13317ae18040d987d70fb234c40f98087157a4a5c93b87b104b6393a0f9c1330366185c355413383662f5c300823d03660d9c5eb86010fae07cc01287d922561e042308ce9173e16bc099863088c31cfc4f787bc86cf1f6469888aa85eb097c132842884b72f5c300926502e61ec43eb903f0852109c150825b04a6097c8ea833905ea2f0404e80bd02d107ce69881f2847b01ec3c9823d09a21e4c5eb860117fa3aac2da921d21cd0d46009836685271ae477441f38c2e118464087d91cc906ce5eb86010f362ed43eb886917121e343ed8817036600943d4913283672f5c3008bb50f3621a45c4878d102e0f0459a8cf30a6a1f6c56c85250fae2dec03c8b83183e0f9467d8b0b1c36279c0f98a9f20b61b840e9830705262ee41588abd06a206cc6cc897286a3017485590931ec20d444b94bb99d3249024f3c79b10d22e245da878d17ae149467d8e1b16e234c4243805917062cd467985350fb62b643ec87d716f6190403c8c1f05461f0c3e086890dae2fd413182650d3e2f4477182b1157921a63ec87db0f362cd45a38535176a1f5c5c187a11a622e3c38c8b7b0ece190460f8bd70c022b6441a89e715e621a4012808705722af474c88951e5240fc4a88961153e3e9c15783371642087c6468ce903720a841338fad042a1d6452081f493cf1e843cd8bb51a622e3c41a8b35168e14d43eb8b830e322dec3b38bd70c020f9440b90dd19f6388c5dc821f045e0954157926b1a6e25842238b711732279a5e8cf7d1b712ed63ec879b183e393c5e88af30fb62b6415c8b83166a2f5c3008b470a6a1f5c0128b7b010e190474c8abd12a22ed468e8b0b24ee05cc6dd8c670eca2a7c51a869d0d222c845b8852d1b262054903805e9a3b2ed43cd8c1f1c9e2f4457987db15b20ae459a8b470a6a2e0c3eb8b7b1d3223745eb8601061229fc0b88c2922f12ed63cd8c1f1c9e34c43eb8e3c8f371f6478a8bd70c021e6c3eb80251a3a3a1c5da8d7f105a2d125dacf1517ae18043cd87d7004a34745da8e878f1a1ea440b4bb5976a35fa646c07917ae180464682dc9a3b3c545eb86010f3635fc3ed83fb10691e6e3ec8c1f17ae180475d87d71d0e2c9c82b8afd0f36161468e91f116253c9e53489db154d3a1e60f8ebb0fae3a1c2b78bd70c0232043cd8d1d0af247c45884f158fb235fc60f8bd70c0220b478a8f2707ca205c3c6912a9e4f3aec8e54cfb97ae180467d4f1597a2479a75dc8311afd3a2e392872710cd25be009800f002225ba740c6ef06ad39962b790569c7b1e6c8b04e1b8e9e34dc12d87c099f733a42d58cfb0b5d2f465eb860107f204845e885d10b5d307e5eb86010fae1f6470d8b3517062d1c60f8b890f1e205c1fb827d004a1f0c2969178983f34c45c78b3517ae18043ec8b470a6a1f5c5bd86410fb62b643d0871922c20fb440b828504fe0a247118025010e2bcc55e82b910f63ca45ef8a9f066e307c10a8faf16e1388e3208bd70c020da481783950ba22af42d582b1096a22544b08c329c372f5c30087d91afe20c470d92552395386e6bf8e05905a36263ec912a9aff2f5c30087d923ba4412698d22717ad2ba60b791d6935f4a2c5a349a991a601b2252d1270949235e46b8ac88edf2ba45af423d89a226a438989af002a08f2352c76f0d4934b60e98200831f3eb40c781f49a532b2c1828aae9a432b5c1828aba99f7046c92749d584aa08fa352c1d71f2913062b789f886a302dc1a84085810a2e244ea8b6e810b021475d8a9e891b12345c48b6f0d4a2c7a246c4c1091a2c8234fcb21089e2dc2260c69f0981323686a85ae990f2ffc642c1bb00bd2e8e1858ba286ef0ddc4234c5f884a10ac817903f04ca316e09e83bc985f2b7c4318aa888cf2b445528467150d2fce5938b3316223c545974bcda23a2caa5cecb5d105e2dca078c42901e21092513c33100862c024e3ca29138e2892509d20d15d527ce0218f6e93ab1a9c54e49d19eaa40824d7c07909a23f024cfcb9b173a2af2188d1b10622299241fc1bb042920e61a18d2c901f06dc33647b187da1e5440b479d86022b62355c4611c9d1a0e0df8e048cd71f2c1ac4663a0aa2c122e6c2a3037208722d4c047042d1696151821d04c61efa263c33d203913063558b18891b1a845b842078542108c1038266890f2e0c5b8871f171d119e4db8c211d51118e8528aec886f44c457d41b183622ad220ecb8d16ea1a84592440f8fa2014a1ffcb4b15822b746ba8a8286cb03d40224363889e1e720d8cb2d01de40d20cac2330e7e1c320aac6830f7d053e5488ea91685048e117836e81df2ad41588ad081db2c942c38a8280a71f3c02940e18db20d247d540a180860d2486640538fa600a60bf87e500a600a407780a1032a10dc2ff833b107206c44e4815508cd00a60bf80530246))) (q (ReplayFast.packedGroup 6 0x4c007803b0d1200d4258852d247e1d2474e87cf00a625f430e856b0e551e5e3a48ce300260044007869d125e1f4c82b857b11ea25023a4c0110026003c3a487d112e51d26007801100261f74798435186a225b4258852d13c51cb6007801300222094411881912f648fc4bb89a712fa25bc396877119c61f74732472d904648fc41083510022004c007881912ee31b4412897b191e29144be853712d63d4449682b3134e25bc64889350c7622544ca872d12f21f84732472d801e004c008803b1d3a0f4c40685e50bde1cae2b490568d0b11a42b4461f890a15a2277c1450bc10b7e27784f50c65035e021833d01b6035c16f803a8c370eac66746198fa61f540bd9145131d17e64ca880c82fb3dbc03c8da30c5a18d409f817c8bc712ec3b986fa88833d540a2866d09ea11048a4805e8b9b290c0128a5e8b93059407f456794ce15c4564453184460d5a1bbc37906ed1476718802508ad14661e083690941115e22b8685164d128671684a1234513666cf8ada890731245c9447793ee2cea22bc6851a3110c658685c115f50e8e562881f15b50b665558af9158e0f3445941e39672078c2c28b90840f1cac39641f3881e2d6a0f1c493219d078640087491a0d07760df805e837311ac2368bae831f10c423b41558b922d645b385b9166d03c6302904c81d71ffc3fe83a31a0d0386324891881ab37d4439409d80be30c4688403980860d0c45582a720fe3eb401c816f013a098c12a826124ba081a04ec043006e0a9c1a1907f1f5a078404e816f00be2ba42168163028203da04ec05b00ba14a40e3845d0eb60554256408b8686010c0c7821a806f00dc1a1804301fa320c4f38839016e05bc04580d501c203ac04e80f1013a035401b883902de010c1a186c503e622ac0098fb081e32ed47b784af0a6213bc2e6805e813b00dc021834301fa02dc045883902de035407080eb19062ed401b883900860d0c07e80b71906279c04e808b01aa05bc07080eb007611fc0098f251ede17e40dc805f0a52120a075c56908fa457a06ac08b006e413468780370086320c5ca408b813a00dc0218c830116368c36b86d901aa18645ca40d59e7a159c2b040d390362d52045c037107205bc021834301fa02dc64180d301c2418c0218343006e20e40b780e11906034c4f3808b01a903860d781dd002103560218343006e03f405b8c8312fa25d43ee87e101aa1b6479c40d58bc63ec2045c0d30032004c79287dd0fb21f4c30e808b0bf241dc84440d38c36009430f409d813a00dc021834301fa02dc4f382d911f620e40b7847b00263c9414d847d08fe034c1f68c4101c21f8a069c0371072010c1a180fd016e279c16c88fb02de11ec009829b075603c204ec043068600dc07e80b713ce0b6447d83ab19060274658805e813b115c25784ab0dae14743d384f1100500de1a1804301a6078c36886d9143e035406b89e7013a0eac16c803708fa31fc16d80eb0372083402f842308ae146426c84aa85ef13e42ef409d813a0bdc28cc0d501b6035c06981e30db2287c4f3812701ba0d0c02187d90a320a6c1438213209e06bc02f803708ae13248a645199d3a1014240839506de08cc11d805f006e115c6c742f7813a078c36c80d301aa1b4406d80d70dae0d0c0218759102200dc17b81af21fe43e41dc81dd1d3a1f642b08f3d0f2e146430285669023279c06a80dd01a6078c36c8a1f0da2010c00c847d09b212ac22b903f00be06e4827881103e9279e1a180bb02ea35c226cd0ff088a139c28384d8813b035406d80d70686010c04e82f708fa12ac83a834313ce35c40ba82f893cf0d0c05d80eb13cd0bde01b81af03ba3a7424084ab0a3a45c204ec0d501b6037406b80d30686010c04e80eb02ea0bdc74e82f908ae00dc0d781dc85ef01ec17b801908ae07d443cd04f00bd0bde5d48036813b03540f186d121f21b6406d86d70686010c6b880bb13ce115c04e81af03ba3a743ec85611e7a0bdc2b3c5811bbd0bde302856681ab0d0c0f1887901aa2e7c05d80eb05ee1b6436b87db13dd0bde1d5917b041a0bdc2114bb58db22e525cfc1e30db20d0c69c8d7090f3078c36c8343008621e469c8f70943f0094045487983c61b641a1804302de05946b880bb10f2127c7fc8b9493df158479e856f050521e60b189e70db221e404e84570956149c5ca487982c6279c0b286d90da200642b38b948d0b14dc29a8b3a8acf149c25585330c5d0b660d783ab2151078e06983430086078c03c80db01b2178c16c80191f650b661a181e302de35c405d80db01a6036402180791ede058c2fc81b905b2017c43c852709e213cc4018483972a1f3c102c5611bbe15ac14141e3840a034c1a18043016e02ec07582df013a120c257847b08fa3a74072829b03c50b7e00c81af026a31e400882df09023ec2241c09d08ae40fc02f82a10d09034e1a180430d8a22ac0698e9d0906159c05b87df0fba0392069c6c50686010c7f080d302c605bc0388d7108fe02ec25884af09de279e81f925900bd22ae0f2829b04351a16342821b08460bcc0fa468580f601dc14d821b1882108a2b3c343008635c425884af02ea13bc17cd03f20e2017a141c28316950b7e01b80e503bf06bc0ef8218840b0d0c02182dd040a086c20f8d70840b0d0c6b8834305be08140d7913f008605ec0b780fd0086) (q (ReplayFast.packedGroup 6 0x3d2430b826c8e8f1d1c4d149d38d9a274c04e83b3068127be3e78b8c93cf1ff46e987fe8cc31ffc4008c310cc2449a1d8c9e307620ecc61882508c03341c6d888050a562982128cd070ff9002612887411e92305c00481450c01278e3ff88010eae341a05cc0b900e1274e3ab80f28937126c84c498f8c16263a1a0c341208526fe39c8dc6936b109c216827d01110cfe19f82dc93670cec4d649a38e82305c3fe814500be09842208e708e8f1d1c3fe80a197de13d4050498f8c1a003a478c89f11e125f6289897b82ca003a3c2c7830f0a003a054c0a91cb925e62b58c9116d10276366809c852301e4148405596ea2dfc56e8aa306020ac4035805517b125de15c8efb1b4925d638685110e2125ce0b3800e851b1b6414691b91581100e58f881b1645057e1b7836902be100a4b6cd0b0ffd0fde1fc83f7001d25ae6e28d0f2145056e5af85830afe056c53c49418ae22cba49ac2b11d4524be5bf8b0f15ba2a8c67f8af6925b08ec1b748fb8c8637ba46dc3ef07da003a1fac3f521d9235e2bd8b208b1b16348c748c784c6070a45ccd6714fe3b3c59a48b182ca3dc2455c3e306d1216e1f1800e8f2f2134455885b0f2e2eda455c3ab066e0a9c6268c63027e236a44cc20d0859223602f85df0542488242dc337184a06f481d484d8fa21f7479b481182e63fc421347ed8ed22e223d3c6bf054e085210cc04704311e5e02d8a61174d1d262e08b388a071cf429587ba887740bc1f1842886932cd42e08b5684ef1e2c3c4800e8317394c8e88bac82972524213412991de24c44c4835906ae16643fc818b0876137c1258dbe80231e5c008911508ae201c2508cf5112a1f34477899511b2239440683871bc6140c6568f7704ee0dd41ac8ce70692052c0d28a7314e228840948a7b1bb23c5c2df8ca6825333d446c83750692239431186e502521f443a440118c7237342b880111c391e5e22b8cf515a22b245628a671586207c18a80af06ea2b6c1688011119e3a846ce474995da2c14569830914f11cae5388b130b0e2c9a2f6d13b20ba2c42129c2530111153e30388168a7f17b4752403b808600ea06bc47d01ad078666f8be703c1140e01780311f36279225bc3431171115645f8845021a08a2178c53d05e10e960758c310bba0e9440043b58e8207663fe866509ea31da0b6cb1f14fa343c54e412991e644dc085835719ce06940ce8e0f0c7221ec4aa885b11ca26dc0948ebd05d2231446088bd113222c4463808103b210340b687a5188504a6017863910b623cc67381a5033a0b4405582c31346383c89b835710f6042c75e88c5111a226442680d1010211cc225840d087a020c25b886a8023006c67a826d06e6269c1a488d900221f440948053160a2bfc31c85370f9900464d3826d06e6006c67a8349119e1f4467a80530b0e00421a4cca513b62b12008cb1500222c6a094c26d06e6006c67a8ca5119e2eec07382c3134e04a47c5873b0da614b46838fd505461f12094c7d1062a006c4d383490db21fbc8dc81290c7214fa1a4c0e719ea0b0c3e787d3094246ec1ff8bdd082d004631c801084db20042ee8d58825304a417e801b134e1f543e887cf0fa61284029845708aa0b0c1368cf50692176c2ee8d071ab22edc12b87110e1a144426a8765085e21f444a8919119e265446e89a3101a261c20b85ef0bee290c57f89d316a10d2600d81290fa2014c22a826d0faa33d416187d308ae269c3e784a110021ff413283b5027a1d0431885e5112a24644ca88dd101a261c20b8bb31aea20a453e8349013511564d387cf0a063d2422a4503934e1f3c2ee8d071ab20ec422ac97f07fb2aa44148aba82533e2c09485d305b31f4c22b412998da006c22a873b1f16176c2ee85d30ffe341c12e825717921e0c3c2800f0f9e31b417e801b134e1f543e987ed12fe1c4425083fd0f8a135429686250c56246400b88dd025205a406182d9195a235c2b68aca894b237c44a863914250e4e7798b8c852301ec20140758522103c03a429187421ffc40084f904a2005412a8d5900be3bac04f902284ab01644da407587421ffc40084f904a226fc12c805f094a050c0c889b280e70e841a082db05ba103c05d80b70522095402f87ff09f22002038c07500e601c40074291874240c47b4425187421ffc4008c1718621d5c09c9127036e0902098c2d3059e04c4128839283f71ce438641e1861e074c64d40a18e82399a00dc01b01d500ee29686d7096100d615386d71a2d006e5e581e080270acc81b40118a6e21f2007c61d0022004c007803b006a3a744be872b20ae15ac2b68571247e25b44a0872d0036028407f817b12f61f3c4149060814300440078013006a00ec30e897d0e56415c2b5923f0ada25b4396801b0ae2250405082fd068e0cd41a0834912f628bc4b5850305620a443a486cd0d8224d467181a303a618e40fd854f116d1d2630e80110026003c4be872b20ae15c44a0834112d60d1c4bd8035007615ac91f856d12da1cb400d8fb11052229a396c6d31e111cae3e9861d9c9e0044009800f12fa16042b7923f20ae457c396905286a314b425540a18022004c007803b006a1a243a48ce30142393c34c869306a102863a48ce30022004c00780351d3a187400d868b0d2a1a5c91e896d125e1f5458b897d014225042b887d320ad18763cb896d0022) (ReplayFast.packedGroup 6 0x124c0b6830103a60ac43e787d3171a2d1429e891911ba254417388091f292f460398347157627245e889a3934640ea5e8c7d116f201cc1a389c916de18e43f786890f9e2e343e98b450faa2b5c55d8037153a074c809817b10ca2bc492288dd12a23fa44e9c55f188921961ca893f22463b6421642ff82162192039c9ef20be38845c5855905fe2aec3e88b7913a62dbc31c807315e2343c3ea8d45248a237217fc5591612124c3e88b7901ce0b0c59990af0ad62d8c5e887d50562343c0b681d305fe3a645c087470036026a17fc2ff056223744a88f2105d6229c8dc855f16de1a2462242958562068c43e8294984b0ac40d18e2a983f0f942134bfd8aee2d125fac66f00a510765c6841d16ea06cc8474be186e60db25eeca851e522ae25e7caa905622f3a5e8c0111cd92f3e5458f29160d03b658b80ec9797161c5924b1790362c7c2c38a7c94c346ac586494194e629b46018a768d7729ec7ad8a7887ff2ccc5478b31165e3ca4564434b897640aa008c7d50021076654985ef154500461ff89410696004436986d503b22cb45888a8f15922bec31c8d2508de49445718f511a850ffe4a0834b07fe004436986bb0daa07643e98b2d16222a3c5648b270c7211bc80289510ae62cac7a889a718da3f1423149418696004435d8b2e86970044369834b0fa642721a5c9410faa0d2c00886d30daa01243e9817b068e07148a28a4502ca2c5a524c5db129125ae1e18976928342fc008434b8696004436987d318da37421ffc3ff05b124be5a88537165d20ae565853d15991e665a5853d16b51dbe8ca8b388d57107c0b7869f8f0a1f02231ccf112310d2e3e9846300221b4c1a5446383b2004436a86bb07fe115c29186d308c615b422d45a995822dd457b8b0f1546004c5bf4523967e2b945578afd1522004c5a0446396322aac5708a8d15f2004c58d445b965a2b8c5478b2f155a004c57d43ff80221aec029434b9ea237420d8c72b02ff417489e405580f201dc3cf4011802205fc6268055100204f41d790391e961cec38a81d90faa3f143e88cf10f9e12843e980290d3e115c44a87cd123221ec4ca88e512a22f7c49785a91e062f8422d8f5f0cae15b40f4401182fe313402a8801027a0ebc81c8f4b0e7607643ea8fc50f9e1f443e984a119e200a422b8895132a00441468f030b51004647a817f0e7601547a587cf20721f547e281d910021f4467887d30052115c3e688e511b222544ca8c4d075e128409e837303620d2c1ff87990b5241743188aaf15fa179400840a3814601c21a5cac31e4e2b8a02ac7cf02fe1d4c0ec873b19321f4c29181d902fe1cec3a98c99179e1f4c02a87b7189a050c09c8f550ea21f443ea834b05ba3d5c19d82a900f63dbc6e8434b9b4e115c1a584631ba11a7e5a58aaf164e2a4459f8b41159645d45a1434b9eb21aac20a87ee86830fbc214433f95ee0acc560427b8d3e2ce202ac17f189a050c3a981d90e7632647aa87510fa609ec02a825506820cfc6e88019008a11946de405584f61f0c0bf8753179e1f4c22b81d90e7632643e78da70faa1f44626813f02723d543a887150a460d2c02a846300f614541b7823f00321194254434b8fa6115c3e88cf10faa1f3c5f0834b0f3e0a2c14281eb085214647e2876f1989148e5248dd084f705fc3a98bcf0fa6076439d8c99189a1d4413d85231ba10d2e3e984570fa233c43ea87cf17c20d2c21682911eb23f144158cc486971f443e984570f9e369c67887d512fe0d2c1a382911eb23f14415c4a10edf36bc2d4434b8f9e25fc3e987d50fa21cac1a590eb08520f04892836f043e1dbc4a08a788edf1dc440691ef055d148e0bf8753179e1f4c0ec873b19321f4462681391eaa1c542918a4900aa09541a08019008a124425740558fa6115c3e78da70faa1f44231836b06de07ac1e0821f001e0f8c3b7805515811dbe3e88cf10faa1f3c2d489951326251c44a895f01de0a043b782b100d62a1a3b7cab91d0a1bf2140c7d105022ada2d4c7cf0fa6369c3e8880d0b521dc4582882b16bd16a6583882b16c1118e6788fc5112a21f43e68995119e23948508cb90942118c497876f101a20ac83d44a387a644ba13dc7d308ae32643e78da70fa21f540a1813f02723d543fd85330946005c00c87ef04aa25fc870827b11ea428213dccf1069603e407281631eb23f1425084a510fa2654467880d1d261dc4231417f8ffa1ffc0bf805d2272176c278827b08361fba13dc96b1b6105fe3e987d50fa21f3c3fe87ff028a076402f8a61129240b412b826104ba12847e287c50f7a35e43b2817f0ba614b422b87ef05fa25fc13d85a9094a265440685df122a18e43e6891911ca254422d9041237524565a085ef16a1177e7658b4e894b3f1446984a508c516a647a85a884f709ec0fa879f003233620bfc5df0fa205fa0ecc74b0d8e076213dc28904f61ef2034c4ff044e231448a80690bea13725e0c6c91b252ed627c82631a061d6c3b04ba984be341a5d3c29f07da10aa5cfca9b0e3e2a5a5b4c4f91eaa358a5b3ce291b510d361a68088948b29146834b1782f63c0c8284a45875a3fca517c5db1d91284e14f908093ef05ec19c83ab085a35841528c4d1a0e25b24d9c7d716f523c61af88f10b3d25b61d5880485ef200417b87fe87670ecc4b649a38756366c4d98d588c2f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1240d98bc31296248c4f7446795aa119c5624153827a2ff45b140c98192054a322c7d10c8927be2ab8587014a2a0c1a38ed48c8b27bc3229091233d19163e7864493df42444f741f38b8207ca08fc11f16f92e761c089da8ed31da47b34b778756186416d4b438fe2162a58ec0b500063c2a586cbe717b12ad64a388951dde0ac456a47478516364230ec53d1ee5120e0b9800e801300243a343bb965e2cc4588869517e50c860e9896a835f0c841dd87f1035e207c24144d99fda05f20d7c7f109b20c8441883ba81af11f4240804301ae03f407f80b702e206bc63c861c83bf010c0ef852d197612cc21f80b7229e03f24fdc5150f3d13663e7848686470a9c2968ff486431fc4190848706462c742c28d0a86471fc419084871032120c5ce89fb06460a7c4c791f11a22162468543238fe20c842438b43064620642418b9d13f61c544c8858f131e003c0b986350fe20c842438b9d13f62064241852d163a15e426c458f90661e3c29686e10f790c8e3f88321090e20642418b9d13f61c542c7883324aa14b43038b1d0af20c8a2c7c71513f61fc41908487173a206424182a71322003c1f78ae91a222ad4296858f16392ad63f889fb054e0c842438b9d0e2a20642418991001e05cc4c78634932314948f444d98fb20c8a190c7f5168633c44fd87f1161a344469887d5132213646ca871f173e0c845bb87cf0906351469c8ab49a8b1a4415881a3059e23544678955177628d44048bd8961b27ec3f88b0d197223d40248d258faa05b2586cb0d103a349261ac2b1186a276a5a1c7f116861f442434b438fba2d0a3d9c1730f6614ac21d4d1b8c1a346a6a1c7bd1af21e7a4c8c7d1132134e63e9833b06463c7c2bd8b1c932326444fd8d95008a344438a87d3064615ec58e86d30a5a1cb41df85150f7526463f289909a632c3468587d30ad60c8a4c8c7f1090e2644692c7cf090526463f884871a1627ec4c88cb9163a34762b68e18805709dc0158d189a370fbc3c34d1984ee003c14f87bc81c30aec070452f89e214ba586cd1b16b90c865868b9f0642121c1878d1909b12e765ce882f1a371c7c5b04d198fc22d0e191856f1a150c8e5a1871f167d0c861908323218232e43e980490faa05b46e84d0b96621c7c5964b1d963a1c7c58c4b0d95420c8419190c1161a136418784871972406267fc3e707d2003a586c7e10faa4414243432199fe2a841908b0c99ff2e7c67f8321160533fe5cf871f160e0c86190830719fd2ad66d08ab48647342c5cf8d11061a0c8c6cf87d5090d344653d871f14ed342e5508a8106460c3467fc4870faa136267dd03f084e10940bc8ce3854a017a66cc98f102d0d060b98340998b3fe4419898e95db0a8c7fa4ac38ef6306a52dc17b096d1e8e19787ee8bc71f442f146a594b625322f1c7a30bc62b0c3668dcb0d492b0e5708ac315c52a266ca8cb9009205b22f1c5e30f4729a457185710f45178e5768ae300a61f3c57b8a890bc62b7a544cae70a6e2a245708ac38ada1e8a544caf715d618e41a38cb915e24a4c345876b15ea159c3ea8d0f15863f144298a88907b1b4441e4c8d8a5a29f258bc17b065a10aa572c7cf0fb22b948368af294fb1b5c67c49a38f023e2c2ee8d0717ee09b23d1c7d315c91c161f5832b08491abe153852d0dae00d43e2873b0e961d4c6268c990d5b47b40bc85170e0a10a4145800e8c3f182406d861e8d4b2b7c94685e3880e1ab4804882900222bc20a8c14d02a24502298c2b9109221144398ea50a61159e00889a28123007c0484431857239820f0c69b03c1096e32085e2823b1a2c3524029804a00a208bc7e504b501c608b8070817f047403840b7816e01c204fc09f00e1005e00b80be824f005c0934015802a049a06fc01501bd039600a80e4869b10c457f42318ace2b2a092c7390e8203b43e986cf024a1f3c71f9168827b01cc53e40ed8faa1d043e7813d0e72331407686cd1392372c3e9897f22d2476c40d8230841f15c459940ed81da33143e7874118ce04f43a28e3b0e721c54357820f02f239441a68b93157e2b6c550811f05620c040e98bd911c2237c4aa89950cee20348148e00869b0d3440d807314fa2ccc2c38b1e869b2b045ad8aa315ba2ce459285c105620c045ec88dd130a1fe41b989b50b0e0d1c541420f8f9e1d0464640ed8f46083c1e08cc50f9e1d1471d87430e821ce4076902f069a346c21440ed8ede2c5c0768b92962f2c5c6a747a38e72083c02483c1198a1f3c71d874102ea0d1c21381411daa404a107ccc50d9a372c36683c1198a1f3c09e87410e721f4c3d1876f0fde25fc1078d4e8f4738ec3a1902f1a4e0dac6f481170f45331639c87cf0e823c4a656caff0a6e2bea276cb410d2e2a4209ec7cf09d904ee09e813b05c12f1e8468b2e89db38ec3a187410e7232b45e38f2309da3c4c81f8619885a18642134cb180e6452a656c7410e720cec7894c8d8e72404a054cce90151046608c8070990304d463fc0b905b9319e20787410e72312601290a68c5f05ec3174c4389f2109c212813f04be017a3cbc3ab0f2e1ffa5e8cc3709f21ffa3d1c45900e1186613e8ed880e72ccc0398b1f0ada38822e4c46f0a7a190474c87a282db1f4c1a3817b038a172430c407380e6103c5aa40738fa22de4039834713922dbc31c8bd10fde1a243ea8ad701ce) (q (ReplayFast.packedGroup 6 0x1782051c44501450fc604d8aa306362e421b2c6b3143d0cfe35f8a1e804f33fc013431384c2050402f420580fa3c4a08fc2830bde206c5ac407d81da026c19d82050fa61f443ea80530ace115c03e85610506178c08f85ef01a62d6208fccc90572026c1e98283041e206c5b98b7d023e25c2107c571027908163e980ed040a0cec2b340ed8d9a0fc4887840f01da0cfc04d87d50fa61f4422b8e510626206c8ed820f02790c4e5508b8b157e2e1462e8ada81db103c1f883650d9a0cec09a87d101da199c33281bf08ba116481f831300bd0d963e886cd01da0d921f8c33f1e250f765a985c116610ede293845d09650e4e6b58b2686cb199c33289a108ba11640be433f81ea0cfc85140f58d9a281c07a433f8d9a0cfc6e580f4867f372c19a409b8fa6026c6ee4335906e00448c5431381723cfa12ac7150ff1026e04d90ce836705cc21d409b8fa22dfc19a8b750c7209543698b8d0366026c56087d515ba185c5c9872906260cec3e98b4b00fa178c15c8053167209ec5ad8f010b8221f44c487f912860dcc7c889ea80fb0cec689839510ca3e8403e8f3e86270954369809b158206cc30b8f128137095436981b3066a1f4455182c3067e2c3c18990db00a6006c2f187d501350cfe12a86d30366269c3ea8add171a0cd45ba87d116fe2a8c5c98e73067d09563e88b7f01ea443c3d1825515810cd636688a7080203d212ac66f04aa0d4c19a91c5067f2e4c16188a707b90cd6008801b0365095633782c3066a2e4c00880530366229c4d38254866b178c56e8aa3114e2dd473991c517190cce6e5834702f610ac213908b04ba017c0a281410c6e3b54253804882fb1c34388851109a9026e04d825507fa05f41b98375082e09b45828cad179d095613d85a882fb0ff4414841716062a2c58286391a8903d610587cf0fde0bf407a852702fa1f443ea87d3076e03ac33e805318ee1ff43ff84a1013625fc68385dd067e095c22b84a51792148c4ca8765105220342f78afe82fb082c0be87ef066a3ee417e87cf0fa21f4c4bf83331e261f4c039805306ca006c12a43658fa61f3c039833f04da2edc7aa81770c62115c2f2841c867f1f3c25087d30c8a115c19f4333841601cc076805304ab115c4148417179e2c120bec0f50a4e082c3e7817d1faa4854789423586d20fcc1f8800e82fb3d5402280f50a42082c3e88fd50fa605f42578491046a3c3407689e31de908d600c8f55046905f60be8f550032116411ac255118e3d94170417d8fa205f41d8853282fb149c29980ed00a636342f040f582fa1f4410587cf1e261fbc07a862d0c6e0d9411a40f58f9e1fbc7dc897f0fa6082c039833506660bf47aa8d070ba617746ac89e304b2115c3228519067e057c03d80770422188407a8634867f33c42f18523067e119c4bb81d903a62452199c7ef04161f3c1c983330c5a18d41b284b3096210fc7898c770a650cce1c987ef046a01147ab80f50c6e0ccc3e8820b00e617943f787cf076e1f4c07585d312fe115c63b841d867e20a45d943b78416162a1c9c7ef04161f3c1c984b3008a03d431b85db1e250e4e02d87ef09ea42143168ee501ea08d66d182118fa21f4c7b7420b8da614b4105821100ba13dc6d842118416084436987ef0a5a08d4781862d01ea05c40bb8da30e5a003c21f8c7b0eb6119211ac20b0da61fbc10883351f7214b400887cf0fa21f4c02984ef0bc201640bb8db10c6a08d439c828d20b60a463cd879e846b01646d884651c660e4c00c8d3300f635ec14882348727179422b862100ee093482d85a90eca0cfa105cfc70a5a1b4c3f782111b7a03d431a85130bca18dc19a8fb90f9e1f443e980531a0225fc22b8621003201dc0b381611bd2416c3b2879f067e082c39e8f58867f128425285f8851b01ec03b8620842314b4369817d808a1f443e9817c841714b463d82350f89078e27683b6836706cc4c4885d170e2e343e887d50fa62dfc56e8b4b1f4e2f14592828d154506ce59c81b3081e404c3ea87d104f62dfc0f181f3851a433a0f1cadd170e2e3455185a722ba01d42f141b38366103c5c9827b03e6082c0f183a50d6a1b3c3ea839283c707cc5c38b8d03c62b0410887d515ba0ac420e4211971a07cc0f186c10db21a8c5bf41e380ea078c59286c10db21ec2105c27b03e62d6c5c38b8d0c8a084459287d31696082c1d287d107622dfc19f86410d2a0bc2108c7d123720a3456087d500ea0e4a105cb4b170e2dd45c687170c8a08420f9cb87171a19140f987d3169625e45ba87170416084659287d11f962dfa0f9cb87171a191434481f316ea1c5c3e98b4b04221b0c36c8b7f1f962c92108cb8716ea18ec5c6871715461f5456e8c251d362b020f9c9791c5d06ce5c38b8d0e322d0c0f987f90366084436690ce8d471f542d342118fa60842200d10f158108466e5840083672d0c207827b170e2e3438c8b750366372c5418bcb041718ec6498aa3221e1fbc3518ac1065e309456e41b39686103c13d837303e62e1c5c689ef16fe06cc36c820b065e0cec2d3420b968607cc1b9840f04f606cc36c87f104222a0c3e9820a842305ec2168427136a09f402e80590bc23ab46c1905302ce148431041b3971a2e1c4f78b7f16ea1b7c59281b3068a33744a5858712462a0c2ab817b24420294108810093df2dd436186c1164a) (ReplayFast.packedGroup 6 0x11546df83590a7e166a2c9c5bb0b25173601283488b7705f470245a79cea24622c9c02501a60d222c7cba7131d0d76324872706b914c6212908b18bd0f7692a878d090615d20bec80702fa1f6428e417d856605f448c898507021c543fc80250fe20f743eb8bc687bb190431c83dd0e722cb42e08b4e8a3318e459f44cf8b4e2d5a248ca15139a2eba0bec17d100e0acc3ec87d709222d0428e8e9889231f5c0698025056612445bd856716ad12463eb87d9100e147415987d90fb61b944688e9912323a3c56983051816065c33386c920f10d36012826f96ae2d1c29e8e99136505f60698381056605f41378781069a2c2c3ed80d311da2b641e184ce869b1e043ec88ed0e1612d401289030fe220c457f8afd0a7a1c3410f83570782205c2f2834d0b3109be5c18831160d05f60aa802501a6119c47688d1130a0e04159817d09222e0c0d78b53141a27145b6826f24861fe46058a9b0b8a171c0d288670a32118c35f85239a3600aa248c15501a623b43c084ed0fae1f6466c849110660a7c296858f09ef0d0c1fa44918f0246fc66c810f174d05f60aa80d311a20e04161817d032e339c2e6826f970609bc18e817b14f509be1618b8306360c1418e8b6715aa29ec1f584b682fb05540be83ef07da003c4c789910a4a06ee20c863482fb05540be9255237e205c3c6896f0cce05cc137417d82aa181c305898f0f1e20cc296866d004a034c61e870b22aa2e0a0aac02501a623b446883810fe20acc2488409149a05f45b28b5d037614c40aa8b610f021c2c386821f06ae0f0429191be82ab14c446883810566034c0be8b6502aa2a5418d8c0b0332379c20487f1149a12445ae81bb1372280401284f708ce26142c987f90e4a0d7448c853d0fb226ba2c9c9b91402119c47682b30b8a171c4338e030a323a645af453182fa055454a88d101a62d9418d8c0b0332379c2488b5d1372280401284f70fe21024233890311da26141c082b30e2a1ce43ad87f919de04ac2e28df110ce36fc28c8359216e3a6448c83c125121be43c385e50b410556069817d16ca12445ae89b91402009427b87f1149a102423388ed11a226141c082b30d960a9c0aa83c107de0fac1f68ce521864a0c91f810b021a0c1427e8d7918161c5439c81830ff233bc6f8853082ab1fc40698a4d081212440be8b5d11a22d940dd8025130a0e0415982c30b260b442dd871502aa1fe22ddc2a70d963dac6bc878f247e2cac5748bea8b270a9c36582fd063a10ac53a817517fd06ee1c087f105860d4c0cb8ce706360c1418e8b67250629d415381bb07d61c1462d84b682fb034c01284f70fe229342048491130a0e04161882f0b762dc43fc871502fa164c5c185cd8f021c344d085a98d963daa2c9c0d3004a13dc41782b30b250bfe06989cd142a119c4768ce52186088c08482fe82fb034c01284f7105e0acc0be85931705169e5a3856716f5164e3eb8b7b19e6159e29e8e9882fb26141c080d3004a13dc2dd87f90e2a12444178b710fe22934204817d0f0246fc38585238a1e30f4336435d91da37c4377835c8a3316546fa8183216d124601280d3092213de5ab882f169913b61e084cf9caa3392248c4ed0c96240c4c28381092220bc2dd87f90e2a06bc3c0870b096a407c78e8cf282fb23b43c0870b004a034c1e0927719ca133c262821f02f912463f880d311a225141c08b6509ee12440d28ce70fd230143eb9288892326141c084f70ff217142e389b914020094233895f0566219c2488cef0c7624642c98df5044a1c02248c9b9130a0e0427b87f90b8a171c2338867110621ac4628ca70b82034c5b28a010fe223b446882b30dca1f6c941830518160b440ce8b1d1bea029c24844f78fe2034c52684ed11a22d949218a95054e26e4500864b08ce23b41c082b30e2a06bc39987310f021f6c7b587c125061b5c35f8a2b060a2d7c3878c0b11f6087c0ce835d9b7e0d72276c0d30811124631f891885b3093c82c849081a7103c16c80d3130a0e043e78b7501362d6c59c85c10ff21ca45c686d51e0a1fba197cbd903a6286a16cc0d30f9e026c36791b881a7103c3e8881f11a20b641978b29169e2bfc0698a73173a36b2069cdcb0d8e034a197c2d9103e2344159832f15f62cb45978de10d8e1f545648dcb0fa629bc22b83031d32302c5988197137d0cbe40f88d110362074197813d173a39b2197c3810b820acc2768b5d1606234427b8ad1065e3c7c68e8b1889ef276c53b8347197223d40248a971daa0c0469e44ed930a0e043fc871511a21b1c333819718ea339a16cc98507021fc416c89c1165e28245a88bc7125e1fe4272c71f0e621ccc23388ed11a20e041598db71dc218f43268dbf045239047fb42d9856618e416c891889c7206c25744a58d7e3daa233ca3b130a0e0415984670ff2129452c8819105a173429b891909ca292c2718a4b14aa1b242c28a3689cb23443f58a2289c7129452c898508ce0e043fc871511a2199c0cb87eb19cd12be3e78a5e894b103c5218537130a119c1c087f900ca018c030804f0096013415987cf14be207c40d8a3314aa1f445278e99123218e452587350d8e259c3e98dcb133a15c451f44678b82290c233840f14b112463268eb888cf170440c85cc883b139427187f88803089430843fd853e05ec90f842b1eaa41921f9c05d00b2))) (q (ReplayFast.packedGroup 6 0x2dc40cc817b01ce03e41a48b830e7202d42b68b4701b6097205ac739142a02d469b887f16ae029c42143498332067c50a898509ca285439286ef166a32d448c425596e205ec5c48a150a5a47c436482551e0617942db87f90e2a1f1414f82a5001e33a43048b5708ae166465184df1dad0bfe0698155030a021c0be881917121fc486281a316e205ec468898507020acc17f8ad906020b4405280fb069214b48f886c904aa3c0c1fe897a869307dc024810085ff034c0aa8185010e05f440c8b890fe243140fb81a316e206640cf817b142a0084233890311da26141c082b305860d4c50982ff168e0d3427686c90d662d5c0248b7b099e14f42f784e111f6115427e8e530692430c3fc859909be36fa1a6c381130a021c069817d10322e243f88155218a07dc0c281a316e205ec50982ff05860d4c1a680490b4e13860bd8a1319fe003c58b842701b20a9476980f6869b05ec3f882551e0633fc58b8427054a3b4217fcccb009247c4364825504d71824007408782aa034c3f890a701a61fc479680d3103229fc135808685b31ce469b426b81a60e0446882b305fd071e66687f8814f23ec6f88b7b1c0e2e0a043c0d3103229fc05380870fe20b0c1a98a9f04d62b6418181c684d70cac2c941c787020acc069881911a229fc1a682d081ab0084427886705b2224c42489190a860442053c8190d12021c0c2802101a6119c4768985128a0e041598a1514fe13b45ab80a7153e1b2c36b86bf16e22c845bd81a5033a23ec31c8919197e37d46df88c110ce08a42e38cbc814f034c0c284ed16ae1a2423388d1130a0e0415981a306322dc46a880a70d921acc0e38b2116f610742e2803f0ff2138426f80d508da17cc3bd85051216126206ac0d3030a13b446882b30702068c5b8898516ae119c18c8d51014e071c2e287f90e2a065c3928b830cda30f40cf8021142a06643598b7b11f6212446088ed0452042c42286c9164200fc3448e531bda1244672826904d61df410f800f04021c3c0b988b50f5e307440685e50c69021e0c280d3130a0e0427e8087103203543fc834916ae13b61b2833f127a2dc21a4c0d3142a0614010846711da0e0415985c70b8a079c1ac90b7048e370a0f3c5c50b8e034c50a818508ce0acc2ca810d038e2a7c36586bf16e22dec0d291c6838f285401081a31c1a2dc435988fb16f5035629280871032034c53f8a1509fa01e4468838105661fcc0e38b5701aa04240f3873116e21b2c54f82ff9cde2cd206ac1850042119c48188ed07020acc1ac90b710160f5c1ea818301aa166a0f3c185049e1c540698a15004205f42338dc305fe2e0c76b878503461f041538a9e838f1c541b28a1f0f2206ba043c8190a4a06140cb80d311a226141c087f105660b0c1a98a7f166a02bc7378b9d05a22a7c56c82fd054e087410a87c5008e079c38a85310ff20bcc1a480f1010d06160aa80d311a20e041598ce705aa02940c2857509da071c0aa80d305660e044688ce705aa02940c285750fe2431476d82fd02f6153454f80fb06022b647598a1301b22d1c0078b350b4e1b248bc45a7968e2cd44c2917904ab14948f88d830a2e16dc12a87ba8a9b1fc40aa80d3218a3b6c0bd81c705660e044688ce705aa02940c28575142a0bf423388ed130a0a9c36584b70bf20f0467290c3025a023c0fc800f051611d43de8b830e2a088411284e58ff22cd4192c01f0b9615342d3886683f305ec0fc84b683f71dfc0fd41c782aa034c159838111a2339c16a80a5030a15d43f890c51db60bf44a282c306a60c9456c830106062a7c53f82a702f610ac89281c703f3058c82541c794fe05ec153842b243e02940078c41051607e40e3904a83f329fc7fe8b2116e22cd40998c070cb61a240fc41c796e218e45bd86bf1a321e9c3ee826501ca071a192c2b301a605541c088d119ce0b5405281850aea2dc450a87f1218a3b6c00f82fd130a25141928a9f063229fc0bd8eb3142603ec06c800f0a4a18446c186890b6e3dec3fc8b830e2a1e147608ce909c91846069815511a20acc1c082d5014a1fc48628edb19ce06142ba8b71064a2a7c18c8a7f1d66285400f82fd130a14942fc82a51b0616dc67487f909cb2d5c59a845709c917e60bd853f243d0c960aa80d305660e044688ce705aa02940c28575064a13b22c9c2a719fe10ac29881730646003c0238b00864b034c0aa8edb030a0a9c0fb82e505660e044688ce705aa02942ba8a15080e1fc4862801f05fa23b44a280e704de05ec90f8325078233fc47388e9218614fc440812d011e1a2436b80b50c7e301c59045758fe2431476d82fd05860c6c18e881916ce446454182a71d6609bc0bd921f19fe14fc19f86cb0d7e1e645ba8dab16fd14fe2928d790f8635ec7aa857489db29fc1a6c0af166909be1538b1684bb1e14386418581a60554833417d81a605543f887a1214d055606987f102fa458406985bb02aa23b44c283810fe20acc1a981850fb20d345c187db15b20c0c53f825d07da49dc4c7879309da1c543fc85b71d59097617e82c302f610ac213825d077a0514137898f0c6109be3ed829b15b20c0454f41858fb20acc06985bb004a09bc2dd80d30fae2dec3ed88d11816009406985bb16ae2d1c29e82b31232061456c817d1712273450a8467120623b44c2838111f6164c3fc824f0e5e) (q (ReplayFast.packedGroup 6 0x327c31c863b16f62e0c06ac6bd0e763dac06a408396aa00445ab4071903632c2025c07114b239340388a59010629740088a55022228cc0258a25192628dc2b68a3a810701c40418a5882ab00946c185dd111904b636b852d19f2263c01a8323054e1e34007817306823d54319407f854e01fa07ac6cb12a501c60aa8071009628944118825103220845238a3314ba295405ac3230d5e1d444a4407f86863ff2038c07f14bd0196038805e80c70d0c75f4061873603ac5b4880080a71b2c628404b80a629640259208809f2914781404b80a62964025830f1cb5012e0298a5901ea013c025881914b9013e07a805314b2208452a404b809628a40278c6d148d013e07a805310462962026c3ab218d012e0298a59058603d40308063009a0194025804f016a293c34d81f7104a208c5198a47191e269c7a88a431dfa28c415981e1145a04b464889c6825b0184031804d00ca012c02780b5149e22dc74c853d1cb103d652f805314b201fe3ec920880a7020c52e801114aa014c0888a3280a7020c52e80f5002202d40fb87d5145a014c514833b07561fbc33086de80a702d40298a4300c2018c02680650096013c5278a3b0a6e020c52e801114aa1a5c0fb82b100fe3ca445b8a531232002431c89bc81eb12bc07a8a4701062974008882714a903d60418a5d03ee03d472687cf14be020c52e80b500a6290c0308063009a0194025804f149e26f431c801114aa1a5c29e882914661f544d38a2d1dfa3a6c38b8c251451020e04184e314a9020e096817d146501fe0308063009a0194025804f016a293c041807f060234b20bec17d19721f4c5108a3f0ae228ea0bec7d5146e39342bd857314422a245234155a46228da097cbed038104b640f84ae822320a425741078756464a06ac77f0e761c3438587bd0f76118413c84e7055225246c040d384ae341a05ac7d10fba482452c40a982e618ac34f40a78672487a04dc2a100bd026659c910d010f07cc04d405791a2055402b808707e202647078b388133026446883810566055402b808701a62e445519243030a06646fe87f1218a05f45c68a1d0042119c4818985014e02a44338df5123202d43a487f8816b0d7476b40a98b220b0c2e287f909be2ce413d90f10b3217942c291f11649029e468838102aa015c04380d317222a8c9218b7502fa2e340c28197130a2d6c05380a90ff2172c59c40a98e4a0b645c340a782aa015c46880d31722021c551924316ea05f45c68b5b06ca0e040c28197130a071c0c2802111a2055406980571722021c5518dfd08ce213c449886b118a329c9218b7502fa2e345ad836501321fc4862862307020acc1f882d10332287447685cf1bf602ac48c8e0d064a190c5c3822916fe319c08881490055026606981551db5021e0aa80d30132021c76d409982aa034c3f890c4810f05540be8057171a0a9c04380d31722061423388ed05660b0c05382fd063a4464541826f19fe0f042fc8ce521860cfc0c1824716b6043404c40a782aa015c468838105660b44053815502fa015c5c680a916ea1b2c1c08185032e234415982d1014a0a9c06a40a982aa015c1c08185032e034c0be8b8d11a20acc16880a9011e0294153808708ce06940ce8099016a2a0c06ac17b0686296c2fc82151882058c07d40b58566034c0aa818500ae05f45c688d107020b440cb8b9110960a9c36b8fad014d02a6468838105660b440aa817d00ae2e3447683590782296c053cef1150502660fb8a1d00422514344833f0d961b5c35f8b5b16ea2c945bf884111f632fc5df408782aa05f402b8b8d01a623b446883810fe20acc76d90c5054e021c1688cab025a2a0c1b38358810f05540be8057171a034c76d82a70fe243145c888ed05860bf418e9119150609bc1e08cff218617e4084833f16b5015e0aa80d31db60614010819702fa0554069846711da261448e83810fe20acc1618353010e20645c490c502f602d454f82a7068612dc90f83c1211633948618183048e067c02b8b7103521b2c45088a91f5a02a4435841d014e026459a85cb0aad029e0bd84b7054e0d0c36582150bf231040a4888f142a210c05381108153285409581070eb6210c334842f08bd015e47680d302fa2e240bd8a9f096e0f048618343054e487c0c28197130a0e043f882c306a6192c0548057025604bc08483bd0ff22d5c132848709da17e410a87bd19fe1d1c3bf904b1f3a06b2054c8ed0782339410f90c301a606140cb817d17120a9c1598099021a24645ab863b193e13b45c187a90e1a085462082650151015e0c288ed01a605f45c4817b153e12dc1e08ce5048e060c8618155142a119c4c2838105660d4c0f381f90292059c06a80570ff1035639880d483f305ec54f84b7050e0d0c1538c41080a17e4179820901fd067e0c288ed01a605f45c4817b153e12dc1e08ce5048e060c8618155032e0d4c052812d011e067c5b881e7050e412c179886883cf034c54f8343030a065c0be8b89054e28542338985128a0e041598ffd042a1e9c590868909da2dec5ab88410216079c65f80d50ff1067e052817b096e0d0c15386cb03f217e46208214816b07dc1c089851206119c069817d030a065c010808710321fc40aa90c50346067c46882b305fe0bf416880a511da0cb456c8d0d025a0f4c672825500922c8410f808f1712) (ReplayFast.packedGroup 6 0x15b459444db85e609ea248c07310522ef2108c6d30a5a1cb468b8515042106064878f94823f0a0c2f7811f16a900b601681808097012c248434b809600b41a54069805a012c034437780960dda103c04b040d062e025802d03151366025802d1c1906e6016804b037104a6016804b02510246016804b0121133e016804b1dfd04c602581308993012c8db44c180963a2a257c04b005a269224cc04b005a2142233c02d009636fa22ac02d00963c5a20ec02d009636ca20bc02d1be90fc6016804b12510ed6016804b1d290e8e0258c0886cf00b471b4365805a37ea1aec04b005a370a003c02d000d0d3601688448693012c0168dd8867f00b40258de4864b00b4424430f805a210a17fc02d00962eb217bc02d009621ca179c04b005a21ba16cc04b10d5014602580508553012c43342878096211a13dc04b194d09e60258dec84df00b40258ca284d7012c5f2423180ba37aa014c7d30fa200a43e7808704d61f541188adb00222b5c3e98acb1056105c4138acf134e32445648ad515a215b45638c931d362a1c5528fc519ad09ae3ea87d3159608c456d826b00b601646b2801101d6006c1d2875c84d71f541188adb00ea2a946e087cf010e004456b876b0fa62b2c3e88417104e06d4207839b159e0f04566882b1ab2278c2f78ad119e22b24406856d132a2b1c6498ab484631f3c04387d50fa609ac1188ac6841723d465c820a84d71f543e98acb0ada2b22118c7f1074601c465c823084bb1a74634425580221f3c04387d3213d094e54f8b7116f646145c141e796f62bcc5858a9f20d62b620e0d1b515e5066636b84a880670ce40e081e7030600cc3f28c490382079c3f28198830705ec0c18f02833300cc0bd8037067206641f98183214e26d46098527207d091e0b780db01f5079e0f381c10fca1f6486241f9a086017a0f3c1e7004a323c08b41e7875607e20e0c1e7004a07041d5803303f108ee0128339072a30ac1f282091ad205bc0938015046b02dc16e422984f2094a104c395183d07060f38339172e070493f41f99ac20bda0f3c1e7172d07ce00c901083cf00cc0e3856f166e206459c41c7969620645a441c182f6163c8f841ad885a097c4da419982f60ce431881c11b061814293800f207e21620c2c6070c61060e2968ff907fa013e302826a806705ec01b8339009e2dda018c17b1e0500be5e08815217100b64fa802f142a13040168e44805f00b43e88a08805b060c4fc87d3142a060c4fc81ad005a2084508402d805a27642c489f4805b06640c289e50cde00c40178033038e00b434486990d361a344f889dd140a010c0f381f305da23844aa8c39141a0ed440c8a1883e70f041e68a5b13d9079e4f282fd060a20f44f0402d806200bc01688e11fd227a40f382fd060a0c2c18789e113da27741ca8c2683cf00bc01888191f36286463689e0805b00c4016803310ae255461c8c450cee283450287650e721f043dd828f0d9627741878200838f14b44f8858513e90706304911e8333066450041ad8fb228720cfc197147906662c089f4830b392c0c1c183143a1f3c75841839d62060c50088271422004440e8a18830700cc018819913fa14f401785ef0ac6249c4aa8c39141a060c0c286790c7206b40cf8a04830b00cc018819913fa14f401785ef0ac6249c4aa8c39141a06140c185590cde1d943b58a1103822814347869113e2277429688f519261fbc26c87c28383049465787bb0a4a30f438541ad806600c40cc89fd0a7a00bc2f78563124e255461c8a0d125623940c1866f0f9218e450281251036207c50889ed1b961f544ec89e505d60c0c18689e118e227720c2c19913fa14f40c1866f006200b401780331d5e28540d68a19030a158c493890d12aa311433a8677140a19043b28a0d024a199422387cf143a1dac508881d14021eec28d852d093227c20d6ceaf142a06644fe853d005e00cc0088a11038228340d68a5683833abc50a819913fa14f40c18031005e00cc1da8a05188a06b64ab889d0ac61f3c2f78a1c833f0ed450c419997ea3ac20c2c5ef0f9e021a0c1c03300621a240c28a05188a255c44e8eaf142a00bc3e78a1d081e060a0c2ceaf142a1b344f8856d13e9060e4fe853d0bde158a0c0c2bb1c11057e55d8bdd156d044e11d8233017e044c264805e822301dc03c823502bd035639d8011181e2af40c08183022203543ff41838e761ffc3bf873b0e162fbc4a441818e76303c0088b710ffa305c1da89490d960282088c0110e762c843ff8011166a113c5bd86390e76303c55e87a107362bcc64782b3010614dc0c08111054e21f454f894314a106064a484f11b350446025801107362bcc3d08949191e020c59a85370e76303c55e82b309b60dcc5bd868f089e18e437289cd142a06143e08b910eca36dc43e87cd12a2250c4798ac30ce219cc32c846b030206946df84551ca60d6206ac9490e760044294900716e203545bd8111153e1b5c79940d58efe0352088c01107362bcc3d08c8f01062cd429b82b30222068c348818310fa31520c2c9490e761e045f7870a8307068c0888011166a1e8464780830a6e0e6c57982b306e6060c5a3887d119e0b3c3ce89490a5200441cd8af305660dcc59a873b1cde0b5453f80a50d5637da0c1c01115e6068c1598b350a6a21f44678eb482fb1b5c7b541118022)))) (q (q (ReplayFast.packedGroup 6 0x18da1a6c00f0a4a18147fc415d802e05721a5c44f0d52282a0dac1b508a50d1e1608355069a20342fa82fe868b12f425c822109c10cee19288c0817f02fc1b5433588aa09ea199c8bf05fd0bd605580b109c10bae179809c851b157c17542838eca311a140c9d305d5077e36b81de84bf2ca42c08b4c845b315c66c41b38f82149429581b3001d057e2b787d91675056e3eb87d910021ffc38a825f02b608b41f283eb03822bcc5c18b8916f61d9c320802516ae16dc4e68083168e14f443d889512c624c40af422d87ca0fac0e08b7b11b60fb45c18b890c8200945ab8c91131e2dc45cc8b35180614dc5908fb710f614842348963186612d48c6415b82b6341c3ec91a505e9056e6218b65045a2af419c815b14fd08b65b28c43004a2d5c5c18b89166a14dc3ed8b7b15b20ac4794822c84bf269c5ea422d8b062a7c1a18a7e822f440408b9188842329fc46b8cf2841f13ac6c5420b861a2f62102c9491009078e3a8880483bb088c110834a83b3242417b41c580f201dc245801903e906d60288906835b059c7ed417f9f421c4a0b6cb0d1789057e13782ae82b715dc679415380122e3a09ec883055104ee0ee90c8824b23fc33640ef8c8a03ba08fc39f03d5041e5c18ab9060a2b52077c7ed170503b60e0887c813b1c9c392827a81072d945a385eb0bce00945ab407d8b7a0d2a03acda9153e421c56c4071836e3b7a030cd2b04f500a61f281b4802331c40de875b224e04ec31940098f9e002400888370f9e00443e9800921d1004601480110572178c03a82b10fa62abc0048dd680231f3c00483350fa6103c22b8011001201c403087cf0fa6021c3e881530ed6444a038c0290f9e021c1e083d3036a178a030c7cf0fa6103c0048da7010e3f74406807100c215c42c18b3c80e31f4403880739a7e2cba038c7d3081e00243e88d851f321b346ea40618fa60024030807300e22cf4538857f068e27245894073a0de1ff2038c7d3081e002403889e700b6017404e856b179901c6008813d00521f4461881250eae04fc0388345068e1aea038cf551b0e26d2030c7d3001200a43e88cf11b3601c4030833b181e26b45db4061a4da01840ad86391b6901c628c8b4080c301842b58a9480c3265446f830117b2348a004c40f00521f3c04387d30faa1f4422b800900e200444d38c910c8a33c40398c9300fa03b443d83ff0106255409e86bb03c6372c34480611fba245451a81d880c301c400480290f9e021c1e083d300c2178a076c071002200240398c930f9e01f44d386451922103c01480870fa61f54158828101de3f145578ab1150a2aec34580610bde074c1e081808107039c67887cd02be23648f08935034615c454840738fa200240388c91134e33c400887d3081e115c01480730b6e341c1d687ff0e2a098c12f929b020e382c158889b10f6248c4aa83bb01da47840418363015e155a076c34702f648840d64083928247843508a6c80e71f4400480711922269c67880110c8a1f4c207845700521f3c04387d510021ff462c8c3706e61c542f18fc508c60f4c3e68fdd12a223642f289150726177c7eb8ead1f7a276c4a040718fa601c403981f70092081404180ed20ba29c2076c7d30ae21caa039c16d005201c40e981f700e61f3c20780090fa6115c04380ed01ce0d1c6e5817b1972272409e8689023e280c3b582b11e5205fc2538d830c6a0fcc14689b501121d8c277842b211613ac1e0836103021c445b6417f801203b465c817b068e01c40fb80730fa61f540e28ed524ba34d4199842b04520dc2076c08300e207dc00487cf0fa61f44022822d0da614b478f872d04220efc28984210c69020e03881f702da01cc3e7840f00121f4c22b8029010e1f543e88b2707262ab404182b1060205fc5e98045249a23744718919113a18e42b18b2d08d21cb4076417f99721852038c0090fa61f3c043817f164e2cdc5478c930bda23d4038417f80121f3c04387d302fe324c5488aa10ae2298c65c807082ff00243e787d302fe2a446ca828282ff1f3c043856d151a15c453688f5080505b63e780090fa61f445978b410ae229e41a3856d16363c7c728407380121f3c039816d02fe0124102905d0f9e0024039817f009208140b687d31fb10816692800882ff05b43e7800900e61f4c0438d95099905b63e7800900e6020c6ca8560810700243e987d5009205b489e40738676324c78f820480131f3c043800915f633b43e7808700122bec00885408013103c3e780870fca002457f80731052020a039c7cf010e103c57f881f16b10026039817f081e00a43e780870fa61f5400483cd09422bf410583cd08ae004403a801b16122f3c687843680131f3c043807302fe1f4c207845700521f441078afd0bde138c008849117662aa440682b113263f7474c8639086e2c1c5818d0f0011138e3e780870fa6083c57e817f041715c4535820b14c1083e107817f0f9e021c3e9858b0416207c8b444e1861e09ea107c7cf010e1f4c0088829041e2d12248c0110f9e021c3e9840f08ae00a43e883b100ea185c2f1864519e20ae47ee85ef130d01ce0bf87d1165e2c142488a7904161f3c04387d1165e124453c882900e512463e987d10ae22d0212ac44f180e195412784c882ff124412a87d302fd124612a87d30e5509563e780870fa6095424844df962a) (q (ReplayFast.packedGroup 6 0x268c0dd8af510622b7a0ddc0a313461f6490b858b0fb6028c1e080e307ee268c04087d9004a052c29e852d0cde06ec15c820f160618e448c88dd250206243848bd91515083e15c852d0cde0c2c4188b730c720c847b98aa103122a020ddcadb10622b120c4c6d713e502063ec86e5010104fe084827a81030024012814b0362039c311813f17e206ec4e681c1168e2c845858af3171e2dc429e868f06f618e44bb854d123221f444a81d703aa033c06688fd128623bc65f835706b204240c4889704f60204122840c831322f41878ebd031106ee85881bb0af220c459141bb90622d2209fc0090cba04fc18590b0827f00245cd8025029627340e08b4716422c2c5798b8f16e214f4237868f06f60c1c31c891910fa22544a8894311de311465f835903aa042412a8b3481c7182c292862d01461f6c30583fb1ea21494071813f0c69038e3c08025041e1782051c0090146204c07191f10fb23cda071c00901c6028c3eb88db0a4a1e04409858b0dc206ec3e141f180124542071c0a311b6149440982a71322340c0bc8634814700242c587810fae1f643ed91bf19b2043c305860d053e2e9c21481f10e261c2c6c582371eaa0ea44e581370146038c1fa834e81c700c43fd40a38012028c1a780310af9028e1a1812d01c6123c05141f180121e0466c91bf021e2e9c305858b0fae1f643ed802509ee1cf438384d51d2e00640f8834307eb04b41fa44f780120a7c41987bd0a5a13dc370458b80122f5c3c087390fb209f42bec9df22a115de29384ac80cb019438645758012336484d4561801245922afc0430dae0094296898f0c6a18b4259813f09ea17822a7c009139a2bcc5c1810d02120fba2a6c2b91bb5053e0a78b3e8a8300940a541dd8dfa077437d450582160d6a0c8c19113a9138644c861886670ccc11344d9855618ca23bc4eb0e151086159810b112a49e2208c5e315e5021e0438b9087df12f425c84e084bf0adc192419f833e199a089c00916ae044c12f41c3872a0b8416e83370385057e1d58d80822700245ab811315fe2ca4412815f16b50d0645181a882db14b436487c28227044c5ad814b8fb21362089c11302da2d52089c11302960f741a08b5887bb1eac3d68751189a25242ee86ac8683044c0a587ad00122d5c40c8b5b0f1e1e344c7800f07ba3d541a0414b87de052c5ac800916ae11dc58a852d198a10420a5c00916ae11dc58a852d0842360c0a5442180122d5c23b8b150226341c59483ad054a16242b78a73167605ec8f884210851138e0b3840489bf3b24102447780123a445ab44379aba0812029c2a700a51086145804e818b372406380c504d509f629686c90f7505565f1805e80cb01943854113884209f45ac811316aa05540048b5710322d6c2a78cd916760a7c2be84370851108613e8b5902262d540aa84210a5a2c540048b57103215e45ad854f167510862108f5504fa2d640aa800916ae20645ad854f167615f431b843782f629ca210c11316aa09f45ac815500122d5c3e0829f19b2104640c8b5a84fb05540898b5504fa108421b84110c521edc21444378842044c5aa836308ee2012210c11316aa25242ed852b0ea21f0420f863684fb09f44a485db0a561d44319841f0f8109f613e8411189a1edc6a044118a563fbc10287b923c509f61b1880523da3132089c11316a609f45ac815509c62ac40048b5710422d6c3ed8c910fb233643eb8acd169e2d442088421152623e4754442185360d0c210441188222cea210c7d9167610ac0bd841194e615c4594411384fa269c5ac4065847208cc089800f098a400c03243ef886e29ca13ec009105a2d5a0a5c42114e5026e4a4814b084a05e404d415589c614140048b5702aa2d6c2af827d07de10445aa87c106c611de7c28c4c882305540b68b5a87df05545ad816d16aa2ca40048b570a5a161458a43eb87c2216a0b6c00910422d5a0aac27d0782138c55883eb07ca0fbc1f6898f159a33d4573800f0822269c3ec87d716a62cec5a8847716aa05b454981550a42137a0aac7d91676150468385db165215c41d6815514e515061f6898f0c66104c40044778a4a26443e1836319822002208cacd00122d5c2718ab116b216ec46e900b08223fe423b441180122d5c292882d16a909f60048b5704fa10442a0856107de003c2928b550a9a20b45ac456196b600245ab85410ac220845aa456180122d5c3dc87b71fde157e40c8b588a9b20045d487fe8a8306ec13e804f09b114c61538337084914a639882868a37269c6078c3704c63262271c4e3165114662938d828a0b2ac40048b57060a2b343f084d989b22cea277c8151b61136600484d916ad13b606683a288ef1f6423b44e78fb22e5a272c61f04ed138e0048b570b0a162458a803314e513662b78b28811f166c2cc808f097a12e426c44cd8eb63b02253c895069103060609246892314f4679446397aa283a22bc74b1cbe1acc0df8600836b2cd429b8e98800b1fe42e68eda8003001400081b4882f304420b43c983ae0f24173444f9e6a0aa221bc00916ae10862c48b2882b314942959229207e318c0ac8179188221e20c2c17b0309103e0bd8329072a0f7c213440380122dea1f9c2a508750f3625c85bf0b310efe1a18d7c87770c9c295852519fe33ea1c9c52d1e060d8e8778d0686c30a9c91043558286) (ReplayFast.packedGroup 6 0x1b561e98cfc8667074c93e427384e60cca2ecc7e106f5175e2ec85d680e301c423146d398e2123a367c7dd08051b0615887db06f512963f081c086cf01444b48736846b1f6c04340718d82163400181bb0e2a133c1bd82b1048a3b7c1ca833900e235bc11a805b0d9e00a440184a506ce17fa367c4cf06f60ac412280030376163419c8d6f04aa10340a9868b17821b362bf830889971a2435984ca8d8b15c414040038e2a192c2438003082234ec23145d78bae017a361c127002a02da2ffc36f03d60642265ccdf0805129603b819102210d9e09385d6860345d41bd419d881a17a429b85b91fba22541e0846312620e6c47b8ec28007192c5eb84870e2a000c20680870bd20606030846280070fd432584870d322f5c12a86c303021f7c00141058bfe132c00740618ffe1ff42eb8948800719bc04387230e4218ec1fd871506f60f4c36282450006018411186eb1fba203429d853506ce0d944ca8993110e22bc13d88d311be23b41bf8e0f1a1a276c180810503b603441774061800609141bd83d30c760fec2318061101a1d943bb8779094a123c03a81a3033a0dfc60c8e40833b0a1c13d82ff06ca22543e688ef11ca385c1af4061932a264c70a88ed00160c3c1ab837f04f5000e122837b07a618ec1fd8003044a0674366853700c21b3c25284628d9f0dec2478075039a27fc6d240618eca09dc4068149132a264c46988ed1c8201841af46cd87a61f347ee887708c61d940e684a5091d1b1638a86c48d6b14d435541818e2a0fd432584870d322f5c12a86c3010e100c30884cf0d8a0dec31d84a31326002c47689951c2a217446983d31fba2664391872107f609148ba848f0d8e0d9417a827b06fe390468689db06ae193c08282370446060462381cb03720c2403f86b48d8f18ec112819d03aa21da362cc0f08c501f629b85b9112a3f7449883d507ae01f42cc46c386a61b0626781c08d7703742b582808d6f16ac5d581128d6b09141bd86071f111abe3ef84028d5b1f8414046ab8fba0a02350c35706be0ddc350459d8eee1de4374859d0d47042c08484da8d43042c17f45058dd6141422a466b920623b42de81090cd51a6e481869b097a166234dc90312323b0c15f84668d330fd4190871703751a2e1fa87190641188632087731835025e48180e11d320af41f780968c270c4452d80748c1f14847fc40098fb22abc004824487db01d41f6829b05fa3c64188430797460dec183848e8c070d0c216814101f517861598f0682d7181c3f0864282531f2409440978f96025a064c16b019100be35b802e80cb3e7c03245918b2218822d9c5910bc100562c88014824f164409344d58b221352089c5b3022516be2d781128233046408945d98bb2044a08ac1150225046e08d81128243048408945d78bae044a2ffc613022517f630181128be317fc08945d58bfa044a2e9c5d5022517462e9811289a7174408944d189a2044a265c60f0225130e2618112867b134c089408f8996044a00fc01f011d035e19e80d689db033c27640c98be20322267c7e101c513263658c86879b14dc1e642f5803e0bd2088c8ab0221077e19481de80731b1401c40238046133a010c02109911a061d58bd08cc73d5462142f9866e0be214bc05d052d198692f837a81e71d14079465da2c60c82326cc4d1769191669482808c87472c1fb463fa12e10422fdc5fb061118f687181ba874f0e9c12a462ba232021a30fce2707e9126e21f849a8c2b2d9c24745ab8b56044a2d6c5ad022516d62da81128abf1b5c513855e801315bc556400580120012308c0090d01118e00484628183002406041b5801206d2083c009020d181e004899e80eb002403a408580120212041c0090105056e004815a81db00240764211801208420e0c0090381012e004804a8c0300247c942538012094a2f6c0091cc5035e00480d682a300240a8448d801212322f5c00911711636004858c8267002409944878012121a2f3c009248d178e0048e108bbf002493b45cf801237fa1c4c0090711173600491608b8b002450745bf8012429a2ddc0091e79169e00490c48b2b00248a041178012045a2c9c0091e6d163e00488348b170024796457d8012426a204c009081115e60048e4689ef0024744448f80122a7a206c00916c90fee00489cc87ef002458543f580122e0a1a7c009069d0dee0048ad8864300245c4430980122c82140c009168d09560048b34848b002455e4237801229fa116c0090fc5083e00486e283cf002436d41bb80122dc20a5c0091731038e0048b94804b00240128bd4812f16642cf814d012d02063488c24804b00242c58781004a052c3ed87d90146268c071822d19b21f5c0dd808116162b7c5818ac515fa0ae431c868d0a7a24642bc88dd12a22be42968a7d0e122a2c0e9828081031e042c587db0fb2028c4d180e3045a1f5c0dd8cd9004a052c0f3820f15ea2d2456d8b73078614f4185863901020c842968a7d1541083e41881e780121e042c587db0fb2028c4d180e3045a1f5c0dd8cd9004a052c56c8b4715e62dc429e83c30c72020464681e6837700240dd40e38012038c05187d70377198c5bd40e380120f0405187d90fb6162c012814b0cde038c1fb89a3010214b40dd8ad903822d1c5858af316e214f431c891903ce2374184818914fd06ee05180e307ee))) (q (ReplayFast.packedGroup 6 0x1fc42bc419f8d1606bc0a6808704aa0fd41bd80030e2a17bc0cf81a9080619040de8c71048906f62f785370562207c2b88fdd07ee08dc1e08a5a8353021c2f782550b8214dc1bd8715052609141588571046e06a42cc86ed1fba0f0452d85ce835309542e087250e4e14dc38a8931123e385444a864905ea12520cfc14d010e09542e081af0a6e0fd41bd87150c221b9c37482930b3209145ed8930829b1a2c0d7825500061c543ec8281029a1d9413e819c829b004434580030fb20a040d7837b07ea1c540a682b1048a31c40cf83e517620e5411d8f2b017a08447c3849d1a1209f20cfc37b0562091412a8715033e1b240ce419f84aa20546d8852d033b15b4184414d8fae100c32087d90502095429b837b036a21f446e8951119e05341fb819d048a31c4247830703a60a3433c419d86f628f40cf81971a920c220a6c7d708061f64140825507ca053452d81478ae208da008c25506f6000c1fa83fb0e2a10440e081a9089e115c24381530022150414e85370806190443e889b119e227c0a3814d054e03d44c882450bbe2e7452d8236829b09542a08537091e214c34e83090a5a09f4419878d131e003c8f881731826164a0a3c7730eea1ba40ce8c9c80230fd422b81530e4a1c9c0e0841104aa0dec1fd808707a600442e0824f0fea06f2008c08708ae054c243844f03520704208837b00060fd4008814d087a191c32486ef0e2a1acc01585fd02e61c943938255088623bc3f9891f092a029417a8245102a199416f903f00be174c08a8146892b09542608556887b0f4c3e688f308861bac21e8fdc88870f4c3fa8356887b1f74221414d802210441bd808707a60fd422b81530e4a1c9c243844f0352070412a80030c461c5420186110c823a647ee887d10f61f343fa87f312a2246c4798d0d06ae053437882250446110c2ac84990a0219e466381d3091e0c8c07a8309048a12542ab843d05e9110e2f2825505020d962b6859306bf47c41844359a07e14ac7fc40118006095429a82810baa1f1c208837b010e0f4c22b8153090e113c0d481c107ea0fec38a80110fba100c30883590b5616bc25a81030936110c095809d06ca08941af89650e05110e7df8442893714ac2748ff90cca08dc34486cb091e0c3436a4443888615a21acc3d309a6174c02f84c9054a123c1ac8bd904160bf490f823686b32374470805712aa091426588148023095429a828108220f4c1fa83730b3e040c09b835911de217412a85350502175424d852b09a6422c5e080110b56451c24784cb0cc9126e02f84c904c2126a2cfc5d50822054c1fa85af09a6051481f83bd048a098402b89510992126e5ff84718996123a233c303046d110e2218e6a88af06a400187150ffe0eb61d6825086cf14dc1b385c30212093c477893106be1bc42cf444f8352000c24d869884e3192417a424f8a6e385444a86490dde1bb423388f0837b23bc4ca845683530fd41fb81bd0c0e06a434c83210e3a1c6c300864b082209141ba837b078609541fd85410a6e1f5c201864120d6218c2f08977119e02c40ea844f00d906a60de8607048a10441fb825507ea093c24381530af2150429b805711ba1c9c325837506f60f0c1fd8e9f0fae100c2f3864103aa218c2f088cf016206a451e424f80061c5412785d10ff9093e20883f7037a09141ba860706f60f0c0e0825507ea0fec38a85370d7609c42018641036a03b421085e1112a25dc4a888cf016223bc0eb81d500da0d5c0cb824f0dd61b64390864f05ea09ec338847105e51b6663781ba8da7093c25184570be61c841798c7284e31aec0fb82550a6e10441fb81bd048a0dd4303837b078607041fa83fb0cde1f5c04386d31b6e218c44a89771326233c477806d06ae093c138872108ad1b4e20883f7037a09141ba837b078607041fa85ed0dde397c1ab8197135223ba35dc2550a6e10441fb81bd048a0dd41bd83c303820fd424782950a46100c72f819700da233c4758e8110c5148e320906a852b123c12a853708220fdc1ba837b037617b414a41bd800606f42438c6d0d31115e1ac835702160424375822304f620342f982f2837b104412a800307ea1c540de84571c06148c369445780061a2c1d88152837b000c38a81bf037a1a2c1288152837b06f4247841104aa000c1fa84570a470dec1fb84030c8241ac29b854118da15e222bc1bd0006115c29146b984aa160e2b686aa8a471f5c2bc44c1888e33420cfc54106f60ac43ec87d70502100c29e85c90c8221f424788cf0d96067a0d4c1a9114a130224dc68b1922054a1eac57b06110bae1e08429084a05ec1a7421786c21b2c15385a9008e350c1448216853b1acc291424b9782205483941e5881a15cc140419d8212042c175400380062f5c04341818fb2021a001cd73000501f635c878b03ca0a7434387bf09361992038c6cb1a861ef4145828506d1000e2318715000606ec038807d033a1c540c0419d87ea100c3208611100e095420685370bd23f7408b85a708c60a9c365819d1a8610442c183d3046e0dec35d8f2480fb118c03e841107ea100c3208611100e095403887150b4e0674030418180c2162a03ec3f5081a01c412a84030c22123c03e87150302162a03ec64107f614dc2f485b9112a1f347ee807d12620f5c1ea824f04963b0c2cc810d097a12ec13c88770095) (q (ReplayFast.packedGroup 6 0x6a2064c64b04aa0a0429a85b700fa0fdc3d0801100060fd41fd87f10fb6174468383a5010e090c20885ef078e31b4122837505660d9c12e83cd0dde24dc47983568167095412782810a6a16dc03e83f70022000c1fa83fb090e06ec2f687db0ba2341c3908723010e17bc12e815508220f1c34d82b305820afc4c9880d0dd61de43bb859d126224dc48f88f301660d6c282813e816714d41bc83770552008c17f88830aae0324059425d912a24c42cd859902061ba47ee83c1078e3be4208424f8fc20042120c3090fc2089e2b682808363134c2e9805e830f12c428a8f6e80fb00443f0807c815b0c8c0238b011a8501f612a828100fa0d94001407d8006004438a807d090e0eb44028d070c4e18941b182a50a2e33fc214407d80063244008807d0d9202b43f0800300220f9c14f8b17036102b61848003009e025e04b828080fb000c00883f50e2a1f7c20181bd19fe01f43b287710f7a021c14f8cd880fb004438a8003037a33fc1fa81530fbe100c32087250e4e17941fd8187001e0a7c58b87c50f7a08dc29683bb0c4a18a43c78309048a01f48418a130852021c208848f05fa0dcc02b869d12a2264c865825d198e1884406828108d60f5c1ae85d504f202b42a285e0837b149428b87ba830f18343048055050209f404fc309012f15b412a407d8e2a47cc008848700fa40bc3f08bc1036101f6008871523e6121c03e83df046e0da404f82a7012d027e1ef84250656025e4d087e10cce0a0436483d480fb0f7c1938395127e10940df81b7053e34ba038c127013d0046001871506f6004404b8541010e089c1278c9102a61a2c0de8071072a061c03e82eb048101f626985d319c601f2120c237030e085c01582410a5a09f43e2827f001e17c428885aa8483325c247840303a60fd4184869d2196256445d82e7051e0a320c3cc97091e0e542a0808707ea1a2435986c90526100c184895903a622ec0c3829100b601741758237007e0c340ff819705c202f491c824085d70e540bd8339013a0fac21342e7807e0c3410042918d66061c364828d054a0a7c02f821702f20274007428d872a029c2f54187872a150426985d300be0a940df80a72286384c05e8f650366135c3cf85090b6901c611380030022025c1278c9102a61a2c2a08087037a0dec1fa8715048a0ac4148807109a6174c817805f054a01f434486b30d96100c24781d305d62fa203ecd790f8a0fac8f1407186f6091404b8541010e089c0018011049e32440a981bd07ea1c9c345835304aa0fec38a828d078201c403e823713b623544aa8963042e0a4c01584030c8230d429a82810baa16bc0c38edd0d0a30e2149c6cb08e1085e09085fd0b5d01f60bd809d042e003c2fe807d0c6614ac817421782f60a7c7649234813b14942f8863280e3025c2a0808706f60a341ed83d90782091411380030022093c64881530d160fd41fd871506e60e4404e82f309fa01c40bd886d001e01f6090836a80e301c4007821702e60d3c21340718a820a7c212834f00fa01c2146c71500060044113824f012e32440a9868b05220dec1228541010e06f41fa82550fea0a32148c24506f601d418186cb054e08dc6bc83eb14b50a361588c9102a61c943938541010e1c5414689db05a208dc0bd8271052214d414085d50c610a4615891d91fb909c63238270851b1504043835307f623544678963183a2eec40682e705d21794061818710fa190420186b3005604840b983e302d1061e3e3853b0a7216ac25a87031dda061c19d424f844e025c00880030e2a121c2e891f2844f00440018227090e3d4434c4227812e15040438011000606a41d281528353207c1fb419f84d2089a04bc0110006025c0a9819f074a1a620cfc011012e054c0aacf5100050536436800e812f095429b801106a60dec00183f507f61c540d7868b0e4e17040a68087033e123c0d4828d013a223c149815502f205cc015840303a6025c4a88cc318721a7423483090a5a1f1425482a51aed0556001828d03520fd41fd87270d16004412a81af029a067c04e888f0e2a0a440aa8583061105560d480030d160fd41bd801106a6095429b81af0e4e17040a68087033e123c14683fb013a223c1498715052214b43e282a50056093c1f1902f02a90a461fa837b06a614dc2e08087091e0a4c1fd840307e6074c04b902f12a221b4661869d06120a4413e429387f61acc2658403012e2542146c14d010e06a40de868b0006067c247825507ea06bc3f8853700220dec38a812b051a100c320829300be14ac1b883f30d121b244298309056215b412282810b0e0e5411b886d009e3fe21f9c52b0f8a1eec14f8055001e145c28a82df09520c247fc8587046d0dc6295817302f601142f586c908ba09f43e28577053e145400742938256017415285b3052605ec2f5829d8a5a3352149d2350876350c0d9800f0f5e1424319428d82561a2c00181a9035e004438a86b3005605cc14683f300bd0a360d480030d1606bc38a8011049f1acc01583e302e601dc7018cd103220b7c0b08370837b1a2c00181af07ea0fec38a87650c221acc01587bd0f760524152852b08aa017c095809c835305340d4419f833e0a043ee81bc842f1b2c153817318a210ea0dec68b035e1b2c0a6801100061c540d482a7064631446a1902f10da085c0bc8c848353) (ReplayFast.packedGroup 6 0x61403d8039019d061604582a1010e1f6414682fd0c0e01d4067820501160a8404380e301ff1504021817b1ae2061407f8f71028616cc30685271ff106160bd8d71030a050c14d42a181160a340a9881b06410a6e0218fbb10710a363038075019e01ec102820d17ae181c03a80cf00f6081408b820d82fa29246c18527129108160458205074e0834366840c841b01ec30380cf00ea0eb40be420581160c24190807f048a0ac42df8541040a041c13d87d70fb2254420185670501081606786070116054c204817b0b7e0c24190807f048a0ac403d807505fa1f5c2018695037208142ef900f1026141c31a4205884e10ac84582a10536017c2ba898f028a1e4c26c41b999e61f5c20187d90a820f9443881b9084e10ac4c78765205e0bc416f863903760814106866c84f71f5c3ec84031f4e0a0210dc5730819081643883e5131e109c81781e585be19920dcc87107ca33640f241ad90ea19cc33881d7037102fe81780be82fb488440282a11a0d026e090878500c900e601c817c811701d403f830500f6033c30382fd074e022c55f85850bf616042b78ab30c8a05ec68f8d7102ba050c02d8204811701fc18280090fe2280c1d3807f060a38e41d381ad069d01ee06780750c0e0bf404d808b054e087461d807b081a181c03a80cf01160bf404d82a7043a039610d830880f709ec3038075019e022c03f824505620bf404d863d074e0a9c90f8f5506ce296c0bd821d0612098c38a8ec90c6218dc02f8761205e059c29287b50c06028c2028c41042a409400c80e500f6175420185370c721a3c771427b85fa01d4067809b0116181c153821d0265098e153831f1899087602186d71f1e098c10e40cf80fe0c4423382448117022c13d40cd819e0334025408b81160a3418487d9050215b41d3428d85fa181c03a809b04f62f5c021817b06ce076c3ec89a70ec603fa13dc0750116026c303811703b6269c2dd41db82f6076c3ac4137921210e42b1408b80fe0c140048a03013601fc18280750c0e04dc0458ab302f6076e1b3875d09e60a3209bc07f060a181c1d389a71c71026e03f809b060a0024560835b00122b043a5812b90322afa04dc71500fe01d43038245060608dc19d862b01361d2c3ad81530b160d841b98f55026e0aac3fc812b0bca0e9c2e085ae82571c5404d874b02a60cec31582fd0c0e01d4175824500fe0ac4181875b0e9a1ce4153823702ea0c6c083858b06c20dcc15587f9096e0fac2088057132623747aa8031026e04ac36583fb03ee203425187650c221ddc3bc833f074e17040ed8ce511de225470a864904f61a1c3ee8ea7022509ee25b81cb18820bbc0a4804b0fba033414041db8ef2088411286f5185a17042e5827b111e22b404a81db05dd0cfe35a83a68557026c3a58153048a0bac303807500fe0c0c11b875b02ea0bf4158833b0c561d3439c82a70636041c25b83eb0822015c4c9858b06c23d541b983fb1312260c475859519ca089411182ab101a1ddc37a8895067e18c41d385d50a6a0a02155c2450c0e01fc181823700ea0d847aa91d881370cec2df807f048a0c0c11b82eb00ea181c17e8c310eaa0ebc04d83650bba488414d800f1022058c68f82aa86cb0cec08b409b8676181c3aa807505fa026c08b433b8c0e0bac2ef807f048a0c0c11b807505fa0cec20687d9050215ac1d3433b82f610ac331829b001e263c88f42eb8e2a01fc03a860705d60cec2a08009060a0ac4181823706ca054c2be860b02f60d9c1d385c106e2205c1e083e508220e043fc898311d60d5c10f8ff90a3e141c389875e86e3182c3c9850b1dea18ca1b3c2a104ca48821b2cc31075e056a19dc2eb0676188c08b435d80861b442908d711b46353219dc33b0c560bac1adc8211a410d3e2c285fa8677103430382eb192216fa18fc3af077d0bae03f80750c0e0bf415386cb0e960bac18f833b048a103418185f9046d0cee03a8607054e01fc17e8311060a17e4559431f8c56188c2c5431b87820f4c211902f08210bae3c687c30a4a2f5a173c4d10be216aa148c08f0b550a264a483af07363134524852b224a41944b98436843715fc1d3407f80fe17ec32f837a80f701ec14586870fba122207fc0ff116218c20aecf9d02b9022e2c083a680ff0dec188821b052100e603f86d7054e0a24045878900710a465678e5706f5086e1bd82910a4206b410d80750086181c641817b05fa198406d82eb001d0a4618881ad043601d430382fd05ce0a4431542eb853610aa173c3110c0e0fb44c78ff8852305ec21582a1110a0a36683863684370bf403a80430c0e05ec0808c8302c63dc414682e709560a44302804f18820a6c842821a85cf01d430382fd0a4e1484007829b1882086e10d821306261382148c0430c5e12c425581430da2005c299428d80ea010c17e860702f6320c0b18f71090215940078c410536086c24f8634835b0c4403a86070c2647c401d81ad00fd09fe34b8693091d02ce161831b0c2900462f78154800702cc00886990d16054c0018c910c0109e62e885aa827f0c7c18c83f712da0912059c71500fa02cc3fe813e800300042ab425d98e214b436484ee849f17bc35642359ea210420aac537078e20344c98903079a1a6a09fc57900231f6c00840b3802202cc11a40c980ba01642d940b3849e02cc064815300fa))))) (q (q (q (ReplayFast.packedGroup 6 0x2dfc5608b750a6e3d4457b801301ae2a8a0f1cc6d0e763d4460b87fd01a634141358d0683ab1c4426a826108810716300826504f202a40468c6d002e1cec4128afb16062b145828aa90a6e18e4158858512322be446e852d1ea212845ec8a8b0dae2bb47fd8d07009e3d12069cf8b01a609b2046c2650ab2180412f84a104f202a41238b0f16722b745c38af716fe0c2c29b82b90a46190443e87cd154625dc2a688cf11e6075406b864b18da2b041ba8ca9038a32942f08357011a08841a0888681af2ce43008585164a162429686d7150600ec021847d01ae12cc232853303c5091e1418601048e099c13282790152097c250882513562bec5838adf160a14dc63689e3057207843b886411d3230bc55483730f9a22544bb8993119e383c21082cf001a23cc4b081d70da60772123c24705072094562424784f233c413280a904be128412380171f8a20944d58afb160e2c0c56f8aa9160a14dc43187710d1a25dc4a188cf1fba334c65981d71c1e17cc2fa84da815317442ea80a884f31f7413241e39a0a078a135c26112ea1c4422084d484d317447c5426798da005a132d1030391097e7a88600848f31b4300411185fe0bcc143820708a2338205bc7e1002d01de1d08d070ba227440888077016e0812121c5fd001d08be4af81b5186612d410ac5d504f1084e4ef81f0840b48e405e8eea83a30ad412f41c582160f120b5c4690505049e08e8be70791048e18b816a822308bc0918111002901de00c8eeb024e01dc6a98110835b0c242bd8236830b0c1c38483f682ab1f6c5c3414985620b4a083c6e500060fec37d83450df903f612a85370dca000c1fd887b112a3f744b1893107ae1bf40ee85c304dd03ae1bd841103823f7a06ec01101ca128c067c5e51e89022e1e3880d02aa264c110895f055d004637280030b6e174412a85370116100c0758411019e041c0dd85ed00221afc35e848f00920c24099809f06960a044a589230aae02942f58ccb01ba0fdc07e8ca106520912008c0cf04aa0044296824080231b9408385ed019e03ac2088d070ea6090c12a85d10b6e1f143dd82a50eca0fdc3f083fb00220a02083c08b0806341c3a985db020d033e04584031a0e1d4c2ed80cf020f1acc63b40cf81d6022c20185d11a0e1d4c06782550a6e070437285ed10fa233c44a896103760dec208800307f60b0c08380171c1e06143b28277029207720c2c7530f7a3fbc151829481d7341c3a980ea820f1a2435f8c25091d022e337802707ee1dc432085d104aa14dc68382430b6e1b9400183fb020e225447789610df60abc25e8f5108220f1c0aa82250bea022a09fc68f1b2d041e683875301d6341c20882b3019f31ac12240278806009c06785ea81cb0c240dd868f0dca000c32081331dc5033e20180cf0dca000c013823701ca322c62640e5816a123c4b6880523e6324409f824506e6104422481ba819f100c01380b5008a123c2968771100e1b94001864107f617446838a4906c6177412a82a50ea6015429b87c519221a240dd80cf0f3e09a4145828504ce065c6028943183a253c5fc887d198e39fc37d82af04b610d41a38f2f0821033e0dd82550a6e1dc437280030c820fec27e85150956111c2998a0b1dc610bc0938943183a253c5fc81d119be39fc157837b068e260420840278ee21904067894906c2123c0138309006214b468380e5054a1d4c34487c4804f1904067894906c2123c12a817b0ee21a7407288050c6e1d2c3db8525037627dc01383010489039612a817b0ba2291429b832d06720dec12282b110a5033e0bd8a2e81531ff440082650b5616bc5f7926e811710441fa80030dfa088c37d83fb03ba12ec2a783791d06012a03fc05f06aa0b7203dc4d3036240fc152873f015210b203ac213042a1b5c023406791fe1adc171406580ca2ec200bc01701c6022c303818500ea01ec1918309012e005e3ec820500ea181c0c282a700fe022c03d80cf05fa18ac08380d502a61f7420180e502f6309c52d8373002e18f40be87c10a56149481780670baa18c40d885d317ed019e184868f0c720914208805712a22b0c46e83c10ab20ac41fd80e7038a091c477889504d6019c3be81ac84d7150c2ac80e704d6052486f800e84d709ac17b8fe911120342123c2450822015c4a88ac311ba0fec2ca8ce50216087c0d6870f0efa135417b842f111209ac0688fe8838b15140868c6082fb296c61382a70f0a1e0c3a3860907c6091c2b48ff921160c4c0e287af0429005e52d817b0fba0a9c36585a908ea17e43c28747009e091c2b48603002e122a072c08b081a022c10280e4820f1f74315810701160614303807d040a156403f82450562033c20186110c820a34208817d0fe2015c1c0858b103a264c0bd84a30bca18c42db87f90b2e262c4c1815192c623ac37d86fd02a213fc111849882fb0614045807b019e01d43038153053605ec0be82898512296a14dc1850c0e022c0a9841100ea0a9c03d80cf05fa0a84216842502de0a6a150c08b081a06143038153020e100c315861100fa01fc1fd807b06e601841e986410bd2128c4c988ed12be19ac686810b03b90a6e2099125080a20142979064851b022c0c2860700ea0a9c17e828d1ab6054a146c62b00ea181c0c282a700f6033c3f8858b02f6296c1f583e10f3606ca102c0750c0e) (q (ReplayFast.packedGroup 6 0xd0c52284de818f01a400680b50bd5009e006802707e903160b983e9085501860308753189a175c64540a987d610a2034c0ab001a01a4054840d04aa031401b858c818b02ac36640a9801a324403480d7029602ac00686170bda06ec20183ab02b6021c03680ef07ea000c190855904aa004c29b84110152124c3f081c101d63b8c0388fb70be617d40c7822303b102a612a8309094a04fa034c00d02063244081800d134e1f743f080ab04aa052c20181030fb2021c1fa85ed01de000c0dd824506420fec00b837b056208bc46e8951023a11e443a814f0612039411b80c7015214dc03888951dc630d44b0844b0492096c61980c500d209cc7ee414f978604fc4a1821517f2498a081c7d9022d02ae0068077015605d40d081030b2502ae00680770d02303c19b80ab0462017a055c00d00ee30dc19b89ac80ef003403b8c9102e901de05587db0156362405581750fae013467880770012201c0d0851d0cc20ac443e83ff128615bc0a741a18fb202aa03bc0ab02ea01343ec807682eb139c0554101867205d405d8100828b00341ef8f2e824f00cc5d240ab822e003464880ab167215bc5a587e1001a269c0558b390b122a0c2c28b2501ca2a8c006803315822b741588b75171a2e1c38b8f1a81cb003410689a703b502ae0068c9101561f8407240d18b621852055c00d134e049c0a280ab10422dbc56b8b8116f22a745999175157502ae0a28127002602ac41080d0828b20840068b330cba16140ed820d163d049e3ee80e4822300344268103867205ec5bb40e5904244aa03bc00d13be01dc2c940d78f2e0032068cad717022de40f08a9c81572084578408b8de61bd41da837d06ad004e006801318b101de0ed820c802b0054006406d801a174461b404d934e003200dc5371abd005628d804c8027177400689a700ee004a006c00d002a006c0368ccf182a1d2c0a280ab1ea2022c67b8255053a0c242b68cf281572f5c006408b803600340368ccf182a05143a580151ea233dc14e8f7880db00343ed800d17ae006c00a800d0a82278c0458d0500da02ac1bd83f7011610441e180d70806003412a8015002e00242a083f50c821f6407240ab81a20032045c3a5003501c68d086fc80db1d0404587fd04a21e4c12b81d48037003400d8bd680d7100c1bd82b10369006e00687db001a150403882550a6e06ec1fb83fb002a00241bd8017056201ac37280250fae006c190814b08061044093863910fa22541e183751286233c47782d119ce0d5c1c380ab1d7a12bc45e820680d7003400a800900e20dec15880170a82095429b81bb07ee000c1fa85ed01ae100c0da813f10fa21ec46e83091286233c4b183c900d60e1c036825b091e1f64201825507ee0fec006801500120a042c98e4302220c847a88103020f14b40c440e586ea0dec158853707f60a042a685e10aba154c253406d834a0e140364071801a1f6c0068071004a0342038c00d0fb2035c07280151f8a33c400680090246201c4ef851d0b2601c4296891911ba040c0c491c308b5040e006860b244503960068f5101a31f64038c643020601c2039c073123100560068015019f0ec45eb4015819e00340838463001a150407282550a6e035c2f683f5002a070443d89631136227c20181b512a203b44a18411000606ec1fd8c6d01a20c840a582810ece338452b8bfb0aa2156c1374015801a2f5c63683b3002905c63528656820f185c5eb40e581a2038c3218c6d01ca040e2b7883b1689039641d8b3281af1f5c00640d18fb20032067c7db0019030681c83a10026313489381390bfd01c6599883b15f5005633e854107422004683825913a23da41b783f9002a01c204ac6bd090a1a1a046c63b0e46068432b400d801a1712045c7410ffa305c0a2870d0e16095c5f7805e80270e843ff400d8c02003406083f7010e095404580d10376025412f87e118da091420882b3078e100c31c873b0502178c29a89950026123c06782688117030412a808707ee0034300808d0806184406b825f0822093c04540d784aa0fdc06b823481bb095414085930ada0c2429686bd0c6e05c40bb8277189a1eea045c53707ea19041e3800307f6022c7ee880d0b860afc160899312be041a06bc3f50c2200440018c6d048a1f8415984030c820f1c14085e30a6a23bc4b08fdd226e1bec2f28103096a16b2068c73b01a1030600680c123c9034e4688c891231030600687e1220502363ef800d8c02023404385cf001a1cec06080d18ffa078c2e840c186f631b412282b1002e1cec372825507ee06ec04a84030c723d4420883750182123c1348537112a1f344b5854d186a1084477899511b2075c2ca8357019e339c08680d11d7a230c44540cf8bde15b440683090eca14b436b87ba812b1cec3bf80d30e19003604680870c020fd40088c15011a0fd41bd8255010e18042f6800d0806184412f84110382025414080a90a6e06d44c980dc812b0704008853501d6033c072400d811a06ec2f6808707ea173c12a83f70c0219bc12f86ab038210441bd8535123221f43e6889b11ba233c479889f01ae31b4122801706ea22cc7d18e0f136e44dc1ab800d012a088c70f889081af14d40e0841107f617bc07583cd0eee1de435082210dee09bc2d085c302160cd2046c60104ca023463682790152078c0e28b0f1672) (ReplayFast.packedGroup 6 0x9541228039010a000c1fa85ed004e021c0c087d705021f6c035402781560c8401c848f07ea3aa44a18bf90006012c077876917f612d410f80270a6a14dc10a8280804f00e42478ea912863094431837b028a1042008c00d0096269c01481bb0bda01841fa800304aa091401c848f0096003429b804d010e009c0088041002e0c6411b80310092332c06e404d8072123c3ed87d706f60204201404187ea14dc01c848f001a012c008823503460acc4318943119e37e451c8309006208da014c06100720104026802915462a3c3ec8eb6809b01045968b750fb219fa014c04100ee01340148b870fb243ea014c2b10d4e00e4059800d0c7601bc59c89b10fb200a43eb851d164e2b9459780730f9a074c363885311ba25447cd86750eea13b2026c03900ee02cc046804d02aa2b52046c6dd167101360258589011a3d44026408d94ce1f6c541407780122b02020c00d009600e44038041151e1614546852d0b12298c0bd8031012a29242ee8d0706c63134152879b0f3e419421440418082012c03b8b6d165a02347a88aea81270fac0078173084d023602581e116d639e404a922e80ef012c7a8804b001a010405a817b05ca3f1403b8b3115de14dc1e9861f23e20e4c04a85e50eca33c47ee407785ca3f14025800d016a05ec07386a7002e1e8401c84070c7601dc0d1806f13622b8c0f08b2f012a012458880c1012622dc46e8c9b1b920734061841701f2232c052814911aa2f7c0468659092e080a049c1a30c762514468808d0cb2339c169844d06fe04f404940c1923221f446e88cf1b923d1c1694095801a05ec018852d0d7a0e4c68383dd1c9101de31d82e5002e201c5568aa700ee14dc1e989770b0a15bc0e58aab155e139404a40b580962e847a882e51f8a00e40228017100e012c31d918100de2b8c3b78a6f03c218742f58b2f164e14b435e8c648083012c01c800d008205ec05a8a87151e0cb45228031127502d6025800d008205ec05a8ad1165a0cb45228031245d02d60258f5100960034020817b016a2b541968a450062187a05ac04b001a01040bd8039009a0bf400b80b3148a00c40248ccb13850136025800d02f6013405a8ac9065a284c52280310c62013c4ef40b580de16142b78fc505662b849168083865a060a026c00d02f62a94556832d0b0a29140188aaa808300e40208a8f0b12298a020cba100963d4401c80d1008229bc5328a7714d20acc037404180963d44746803901a201143d0804b001a101c35385eb0b2616243ee89b1155a2b8c0f48b2f056601342a285430082250c4a684011176236420b8dfd05a6232c074820280830acc249863b0cb2195c223872106a201042348905198e0c3c4ac8225039e21da026cae305662cbc31d807310fa25444a18cc70cb211a422383508097013402580cf022e012c006861b0099012e05a800d009a0eac02580d502b6045a025cbd7016a17b41fa81bb010e045c05a8255081a00e424784cf06f60fec0268061010616e429b85e903821044075889510f61de43bb8931079a16f413785990b3612f4086810b00960fc40e6818c816b003402680a3824e1632041c00d02be0302026c0e30fb2013400680b5009a021c08b80a3009a0914267837b0562103404180611ae610442f480a08147038c3ec804d001a028c05ac0d5022d028e02680870376095407182450072123c267837b07ea45d436740a1816a0fd2041c74b010501de5608ab9154a2a1455381e1156d013603b804d0e96020c05084cf0072038c11e82750c7e1f643ee8e7b01462a540f08b5e809b01dc0308b97009a1f644118e76809b01346f9406f8a6e068c353863b00dd013659585371566133c56782b116ba00e454a81a30d4e1f644dc8017001a101c3f8863910fa30940268943119e0d4c32c8451026102d620186110c8203f2050c00d0072305c7c580a11291028e4118e7a810734ec006404d9cf602cc4118b5d152a48ac59581a30a6e1f745af863910fa250c4679213127100e600680391922040a01cc04d0072003408180b518da020c4ef828081070394026800d020602d40418039023a028c78880290fae3f144ef81bb00fa0fd41848255027e100a051c00d01aa028c06b919a823b01340068103016a020c2a08f1081cb01340068103016a020c3ed8b2500723c3c5a540d781ae0032041c083001a013401c80e5016a277a072c08300722e5a030c0610019020e403800d009a00e414082550106040c2b8823701af05ec144836081070954026800d01aa17b40dd86af001a0cac01c82810a6a013406a83f500fa0a9c33787711f96009c18480830dae314c4a48c7d085a0f041ef8cff1fba10446bc82b3189a273c122404d809a00e40068c9101c501ae055837b00d2091415880170a8214f419084030ece18e4006825500d63edc43d87cd1dc625442398bdf11b2114443a8cd305ea0b441b9815a80d302ac00683ab02b5013601c80e3015600e4140804d000606ec19080d708060fd43b382551f960c240728068809b00e402680e281af035c081c03901c5035e3ef806901ca02ac06b824506f60ac401c8281091a013400180c78bda06ec12a8133235101a62c98039801a01a408182630072031c5d28103001a01a41318039018e047420640398fc200e208ec6cd04a9040e2c680c780d2031c006817b04c6))) (q (ReplayFast.packedGroup 6 0x456a06ec00d0b15035e0068b8481ab00340a940d3801a2afa068c00d1501033e0068b36818300345be40b5801a2e4a058c00d164502ae00683bc8153003457a40a58e6614a204dc06106d607ac1f5810509a216d2046c5b7006101de3c287bb0f7a149403b4081a416013a00ac179002901de14f800e809b14b435e87ba80270034009804d037601dc2dd814b001a054c12a85410a6e100c31c83210e520914204858f0fb60dec1588c251806123c18487d90b260d0c07f4077801a004c3eb85be809b004c0268e0500d501be00685be809b00342df8013802600f607187d9005300342d340138052095401e80170482003401e80170052091400983f709ee0c5424782370abe15e2009c04d007a00a412a82450376004c0378077091d01be01e806f002d01de00682fd080618e40a981a30d220c6411b8183050214d443e8943119e196432b85550fea0b52026c52d007a005c0148013048a01341fb84f7062a123c11b86d70fc2010c01d81890966368c23d82ac809b00a4122803d002e0954009804d00df01bc039404d801a0acc20883df058a0b2416387cb0a5a0bf40dd84030c72054c2478691063208dc6c191f102f616dc1fe8663084e0204817844709d601347b1800310aa094a026c1ef1a9625f4222914e807b004c014840304aa09140dd803d0a82009400183f50d8201342478077027e0c2203bc00d048a0094360800302a609542a08537080618e4096838900eb3bdc002404d804a1b0400185410a6e18e40d1804c807b00a40dd8013007a04cc04a8255061215b414084030bd618e4122806d011a123c52d836107820dcc06988dd00ea029469a814105a20574467887d0a6e17547c685b480eb412c75980c305d20dea01ec013005206ec201863904aa091401e80770d22123c04a832300ea1c542a4865100990256006857880eb00340148013080606ec348848f0a5a18e412a824502a60c8c153806f0e2a164c11b80af012a065c3f0837b013614dc2a385d50c5a18d47aa81b102e60964054838108220da48b783eb07c201d407880df03e902a61688c4b0ff1026e0068255048a02bc31c815310fa30d448d87f70aad02561698c210cb501de006803d0a5a00a404380130376100c31c8255048a054c03b84470a92155448c887d12a2233c40f82d307ee068c247803502d6066203bc00d007a004c01481bb080609541228077011a123c2bc806f80de0c8a046c639034624e476689430a9621f203bc00d007a00a404380130376100c12a824502a6164c11b80af1d9a123c0d4852d0c720c8c01a87150eca3b8c675853708d217540cc85690c5a18d429981570fc23dd201ec00d0052004c20181bb007a1a442478689048a0ac41bd852d00e61f840218187006a15e201ec00d048a0adc15a8493010e100c31c825507f600f4225830f10be023403b80e7003a15e4158837b056610441ef8a5b162e123c14781a302e1023600682b5056e0fec12a844b061e217c0e888cb0aaa0ac41bd849302a61e8438a87330ca6008c1c882d711aa215c40f83f70646123c101801d01ce01ca01ec00d048a0ac41bd87cb010e100c31c825502a600f404686551296248c2ab881f0b6e0fdc0188072811b091412a84030c7200f43e5871500ee0204042c3f7001a021c40f8152810300c419185b7091e155c0d1892080ef0ac41bd80738fc2164a01ec00d05620dec043815307f61e8405280b1015e154c16682cb046e1964773894d131222ec3fc881f0e2a1ccc3988579050e0c8c76388c9091e00f4101406f854e0d0c10e406d85621762014c02900da012c6aa406d8052012c59c87d9001a00a40258b3900de2cda014c0291ef200a403687d900df0034012852d0a82164c41886431b0633140648c9880db00a4035c7d900d1018608d8d03013500a6006802916e620645ba4029805200e440c91cc8073003414c40298072004c030802900da01ac34686a700de2dfa035c00d002600e4030802900da14b440c8b7f0c7215e48f8818301061754027834315ba14dc14f806b154501be2968a990dae010c01d84b308fa14cc40f8031160901b6006852d16fa1a3431c857923e2060c04185d5009e0d0c56d8537053e2a84035c2b1184a32dc4294069801a1582030c06110324642030c00d246501062968f450c6e043c0274039801a04ac56040138fae1f7401c808704aa09140dd884d050214d42b683090d7a14b43ef801706f601843bf8041001a0954140856d061214d404381530026207c3214013801a123c0d1877f06f60ac429686bd04aa054c1fd803123e2004c68b85030f7616dc2f2829f0b661c547aa8139009a01a4208892d03da409c1f58f5880d30e044eb83d311a604a2026c87d1286233c0264061801a0ac40dd8153000617b440f887d07ee250c4c188cf006216dc3fc837306c2123c0d1804da426196a01cc7d700722ce4025c00d10322cda020c043007612cc23f83b91a2a119201cc7dd005300342b781c6804f1f642c94015873202a2009c77f0d7a14b468b850308c20a7c02f81b102f247b404e82428023048410b8ef903610036006804b1922009c014804b0022185c0348039064201b41fa848f002609542088537002a0dec8ae8111080500560258015002100a60258c6d0021009e025801118da02aa008c00d0096269c00880ab0376) (q (ReplayFast.packedGroup 6 0x20c4321401b80020024009801b003e00e4140837b01c61f5c2a0853d004a0fd436084031d32237402582370af6049c184812d091d012e201802507ea150402883090b92123c365804a807300e400f800100db164c4ef805182f614b401891f1198a3d54305898f11b64362025c2a714b60d0c2fc88da80732e5c00fc7d90001006e3ed8001812a01b404c806d0b26022c041804b00da006c01c866f0052004c325813f01fe0474122825505020dec03e848f07ea15b406a82b1050217bc2e083fb01ce101c3d0830923e2000445b88dd124a264c00f86470c92014440682e9187e1de406640518c92191c14085ef01aa0f0440483db07b2014427e84bb0b2216640b08933113e258c4c686ff0ff2087c5f04051819a04dc17b401f81aa17041fd8895113624c44c48923079a16643fc84bd07220e3c16c8051055223344ad890710c21ac4229801d0aae007c10140018b820ac448e89851206038448c87f9079a16641c8838f04e200041f7408b80da164c04a8013005200e40468083009601b404c82131f8a006c8f880310bca16dc08e80d507f60914208825506f601f41fa838100ae0f4c3fc83491326129c4c18e15101a192447589010115020e3ef803880db1f7401cc095010600e40258029002601b41408255033a025e2c986c90a5a0a0429e8403010e091401891f102f604fc04b83e302c202d41fa80030c22015432087bb1eaa02ba05ac3e30d921ce433d812f0cd2117422c80be812f47c401886c90a5a0a0429e80870bde100c03b859107ea000c30881bd0a2619043ad8f55095204e42238097132620341e080af8cc60db4196821f06f60ac4038409781aa09542e0891d130a06d42ab82cb0ff101b601480830806021c12280390096004c03c85eb00da02bc0da83f50e7235b41a683e3012d02be4a888dd00f20c2403687e1027e0dec2478bd90d3a337c1e083f5012e1ce46b6834c81571b2429681070076010c1988515076e169402f817706b9020e04a80830392020c0098029009600e403c91ce812f18240b980db1ff218c40b4852b027203ba041c111005200e40258013103201a403cc0a90d9204f403c8083008a060c027902f083644e2041c13d0d9214b425883b7090203bc007829f0029013e8f8817b10da013a03cc13d00a60a9c01a80ef02f21e6c00a4039812a00e42088245010e020c025802900f20c2404b817301aa015c46e82b30806021c30485eb1ff2036c05a86310a560a9c30180ee80f305cc20880d5048a015c46e82b3080601e40548255050215c411b803123e2041c006816502ce123c6e7837b065a03ec2138143015500e604a8083005200e48e781c9015305cc29680a88073020c0148819019e00e440c81730a5a01a4054c6090c69020e0418411012a004c014804b048a02bc18480d500ae23741c082b30806021c12a85c10ada0a042f580b50d9602a205ac48f0092373c665837a815f03541c082b30806021c36482550b820254054c07707ea000c30880a10c82165a041c083021e020c40c91ce8107020c034808310320722041c029002605142db804b01062dfc5608af7167214dc04a80b507022ce43648077170e19042f08863015e260c54187f923e21c5408b804e810700a4009804b1032034c0548095019e14dc15980c10d9201dc06b8e9912a21f9c06b80c10b12331c0688469010600ec06f4145828a473c0888145812a051401480310b2505160148013012a04f62968f030c5a05e4027875b022f0a7c14e404b8052004c025813d01aa021c08b81450351045e09e82450026012c0148117027a0c2435c804a822f0354208805711ba021c3ee82810fbe0dec2188237022e02520a2c14500230f8c00841458d6609dc0a48179028905263598277028205163ad87bb0f7a14ac67141418ba60e6404e814c827f014c8178360827b04f409f81c8827b04f4025413f8fba012a09ec7dd0239045e29691f1006217f42e981b104ee1332046c6b303f61ce423a89bb1c05012e04a804b04aa02340148013022e0a040ce8131822e04c2093c2b10665012e04680290026012c04a8b39022e406a025c0950096049c40c8038824f023401481270263164c095d1f102f600c42f885fd03620a5c0074127811a00a40098117820617ac07ec5d502f63fe4318852b0a4a06c481783eb1d8902360148013011a025459c80870b0a2c94081901a811b00a40098117048a09542088095011a0c2407e822682431b2c15380c500ed03f606a82450822015c4c9895111ba0e0415982550806188c009855901fa0fd403e86110c8204844068127046e02bc16888d502a2233a093c5d502f61f84318837b03622f6464d8293054a123c0e58343107d03f612a8013048a104404680fc82430f4c2ec40fd80261ce406a824500ae237415984030bd61f841bd83d317b2123c3658f6b068603f2046c0d507020acc201810302360a041fa807d0a6a19042f185e1131202bc3fc808d046d045e08b811d903201a208dc6c90a5a1ce403b829d02e617f415281b10c65045e04a801300520444081c5d51e8a040c2e9875a82232064087c039019d043639c8e7d1cd1040e2ea8f45053a0a940d840778e7201da07fc1fb1342381a064c9830ff1003600680c881fb00340be40f9801a03fa077c00d0b6503a60068c5e81cb00342e640df801a) (ReplayFast.packedGroup 6 0x11c3478fc9027a3b8c50b846d08d614ec4a1894f17f2330c43a86fb03960c940898913036212fc8f68e24811b175401a8f4509a6028a02cc01700e6095401480590502164c00b803703390166062807b00ce17542d7829100b2435408380d080e700a407480ad00e5008601081b0803f03a409b808d00f6007c05780b48277087c15740d5802e0fea067c01701a9006e0bc814080130024067801a81af032408b83e5017a04bc7d080d680fb032408b83e5017a01f4693813a828702f4068413987c208e4097410186e6014a07fc52d02862f043ad80ff017605dc095863702723baa000c101000101fe03f800082870974000407b80f60002032c065000104fe2988000827b0564000413b8386000209bc3bb000104d62078000825f3cac000412b9f0e0002093cc230001048e1048000824307e400040f581ea0002053c0a7000100be0178000823f08ec00040f381e6000208eccfb000104660ef8000822f30ac0004037806e000208ac2f90001008611880008027004c0104113a09e0002088cc630001043e24e8000820f40fc00041059482000207fc39f000103ee7bf800081f304d400040f7992e0002074c3270001039e1d48000817702ec00040e1802606aa06fc013034d035e170800081a70b8c00040d185ba0002067c39d000103261ca8000818b0cdc000406186720002004c1b10012000200dc06103d6006c1b7400980c2044c004808f023d03062ea85aa817f000419c83950a8230ac1f28f2b1f4208a41718423017605bc361409b80020e5404d40578002015c09d40b9800205ec67d805f0e8e02ec07d40b780020a9c35f8a5b184e40fc2958d47227209dc0b3862c816b1e1468187c0816700c40bd8c291426031490f800f1eaa1422058c001207e33ec0778cff017625d47d082e280db000414f82a5015606c403692850c5902be00080ad011a0a7c15280ab0362017c318801f083e003c261822b0b5902b600083bb02f6284c055863309a606c481f82a5014d02ae2f882428147000481f922918c64494145848280cf00040bd8a5b184e019c0b38405207e14ac1fe8ec880cf00041ac8c2680bb000439c805d075226b416e80670171027685c80008133171c1c1406d80020ce4053817b053e0a9404e8427001e058c2fe80f70c5a02ec8e9406b8fae01ba02cc0010b5e16ac05e8115011e0be2019c9890ff1009e14f816c803f05cc2fe8630802f01ac00b858f004e3de400f4027803e00cc0134043a02219942748058807714b436b803b008629f4259843f131e0ab200bc01700d701ac00f403980021b2c26340338066000200bc01f002e1f6401c4017803e005c3ec806c812f465c000406780020cf4033408980020eec19380f50d920224022809700b60ea46408cfb08b233fc23d84ac812f000407a8089008a1b241dd875b027609f414e845d053e12b473489fa8117022c046c001064e016c0bc85d319f6027467f408b800203d4044804501161b241dd875b02760a7413e84d308ba0a7c2bb84fb0a1a1e7a02ec00100ba04ea045c001064e1b2409a80f31cd22f0402f8459207e31fa044c001064e1b241254083800201dc02f81bf0d06117c7b2914280ef1b24054807680eb16bc19e811880d300040db8f87224e02f42d7405d80ba38ec047901080b3451c0f9845e80af016485c40198002017404791b32022041400c880f192a16aa029c2db0001007e04a801f019e00042c28589016200cc068401f812a206459c80010b0a162459280331505007600085d502f60ce403d8630802f028c00040158e2a1a7c0d740138586000600080e50026005c3ed80748027004c3eb8074802701a420180750a820004190824500a61f64140853d0fb60dec158801307ea3a647948951091e09ec184801f0b25004e034805300ea00741f2840300261f64000807d0b2605ec02b8083131e022400a8429041e0e648178e3b03c9020e3ca8c56802b05ec2a0898f0112183c3188ff9002a13c4077405780d209143ed837b05620f94000832102f60d0c031801f07320c2471d86950371007603480d5048a104402b895111ba22dc15980750806014c3ec828100020c841fd87db06f609542b8808b091e09fc0e98bd919b60f3c1e880830eda1e94179820110be15b400e408390ea020a045c06900ea1f6c3ec82810ae208dc00f819c80a7014c071408389da19da03ec3971aad01d6000806e80d301d4029806880eb0004416912b00a700043ec806e803f0d0c07c401b801208cc0d84009842e0b9c00740018002005c3ef8001002e1f6c000801705fa006c00f8245001208dc18c8315091e0fdc15380130242014c36580ad0eb603a40bc8cff0a7e10b2004c009003e0a04122801b0002005c03a84f7091e004c055809e80eb002400f8281013e000400b82fd0036004c004801f0502100c12280d5006209542db853500ea10441c0807d07ea000c3208863019101f6364803102f601dc08d80d9001a03ec5e0921880eb006c009801f0012025c095401f803e002485e401f8036000418e80b30246007c5418001063a02cc091801f1032034200fc2a70002005c52d836102f633fc292879b0c6e3d543e0401b81c6002605b800180021f5c03e80d500360e24000802500060fd400486c10a82100c320801f050214f403a407d803e01a400d801f0073)))) (q (q (ReplayFast.packedGroup 6 0x5c2018001004a0fd43208541000e0a0429e80090fb60dec0f88051025a08dc24780cb03a60c3406b800f802e0dec20881c11df6336a005c7db0001002607180078fb2000604a801704aa0004140819d0002001c004874d0e9e0042004c0cf002e021c005881d081a001c000827d053a015414f800f0a2e47c42c94001802e035406780870012002c0018611103a103420183f50c82001c07a848f04aa170429b800106a6192c03c83090d3a1f841bd81d310a6337c15d82bd12a2256448e898512be22ec3fc86fd0df6092425c84bd012200b418785571182228424b8c0101c207f2005c0010192001c00580190f0a05cc3d9824d0c69006609c873901921c2c0ca806503660fac20c84150a4a131403f4001812a033c00b825508220024003808700020a042f78019014220740e0840d0112067200cc01700020a0412a819d000e00043648bc101e6004604e85928003005c06780d50012095429b8411010e100c00083f50006184432087e1038203b40758895130617d44b0809903b9000600b800701ea123c0048411010e100c00587e100ee0dec0e0804903a617ac00b80cf04aa170429b817b000200442f286311ff214ac077400b802e002a008c0cf01aa0f4c030817b012e030c06d8fe9069a237446f829f123210b41b981288017095420686cd0d922f04079809d0b19002604a801700120a040058007010e03d406480dd02620c24024857b046e01b4053400b802e021400b841100120a040038087080603d4247800b07ea184432082550a6a0374008837b038203ac1e981d312ee214c2f2830d0d3a0d7c11b4011802e0024140800701d202b404581ac8017005c00380f5091e10440048281010e100c00587650f0a037408d801f0bfa0c24086837b03821a7423787af07a60cbc31682fd00f5002e003873900121c2c116808f01d2017402b81048013025400b8007010e100c07a848f01ba040c184869d0012026c03980fd07ea000c308837b046e00443208cdf03a60c3401f801b12a225643ad895f11761bf437d81ff043e12d40cb85a30119002600b8403000e03d4247808701ba040c184869d009210443f0837b0382074c1e9800907ea184466f8be912b20c3447282371fd2030c04b40098206175439c801d0032041c04185d300d201d40604007812a005c0dd80870806001c01480090016123c348825500420a042f7804107ea18440a38017091e0324030817b026a109c1bd83c1121e337a020c017050209542b683090b2600d609c852d019201846c191f10126003428b850f1b16016c0904021802e001c12a8403037600a4004800b091e1a440438021061200d41fa80030696250c3f0894f19be0dea01ac5eb0192020409c80611ff214940494021802e033c06a82550a6e100c0dd848f0d2203241a986390a5a02a4027804500420fd400186110fc20dec66f885312a20aec4a2895f1336285c37e8447089612ac01684811182067c0074021815214b40648139010201040078635001a12040bc805f09ea0d42005c017019204441b0813f02f208dc1f582550bd61b1430280c5064603c47a2864d01f5002600b80cf01aa00a40038403037618e4043841104aa170429b8009091e1a4400582810bde15b418480350b2600840e080ed01d6178c4a1877b0efa24c44cd91f90d463b0a010c0e90a5a360c05991f1001a008201ac01701aa033c20181bb0d22095429b85c10c72021c1fa80030142184420e82c1057e250c4c1899b142e0264011402181d200843c287830f5a03641f480b905f613ac71a8710804303a40108d030cc63d5405d8cff01a6143c0bf402181d211dc058400b802e0024247800704aa14dc2088029080606ec31c80870fc20dec0e083d303a624644bb88dd05fa0c347f482370186060c02480968013005c00382550052100c043800b050217bc2b68009061204642c9400b802e031412a80870fc2019c00485e50bd600d41918f4509f2028a004c017019e035429b81bb0c72070444a89310b8210440758ec30eca1dec3be8109021600d417f8309014a1a3c6014007802e033c06a8403037618e4043802904aa016400483f500061844039837b0042123c3488cdf12a225544a2895f0016265c8c28a170df61bf40cd844b043e001c0978917078213744064021802e0024308800307ea032412a81bb08060314153811106c204fc879817907d602ac01082811f960c2436b832312ba08142d584d30229008600b80cf080606ec31c8021061204cc023868f142e250c4a78bf919861bec0e584b5022602360d880c08043031419180211e8901ce06480e9189e02b40a14059802e09540148403037618e4043841100e60dec0e083d300b2123c34881d3011a0a0429a891910a625dc4a8861105fa0c3433a807b046e11bc0188308811b005c20181d303761a441e98255011a0fd4001861119be2fa44a882fd061a251411b834b03060c22046c01703761a441e98639003a08dc10588e112aa28d43b285eb0a5a010490281b080b3005c043841100e60dec1e981c104aa100c0dd863903ee01641fa80030c22023414085e30a6a25844ca80ed00e23f7437d89430442089411185f70316228c48880df0866196a046c017019e035404380590c22000c1fa80c500e607041bd82550052100c0dd863900ce175404683090266) (q (ReplayFast.packedGroup 4 0x21c0d48017000a0a040018255000221342b6802f0611000e00087d7012a005c00380050502000c12a80090a6e0004426856d00c205ec1848f030d7a47c43eb800d0bca021c00585ed193200ac02681670eca109c06480ea8017005c000884d00c2001c002828104aa15b4184852d02f63c0c1fe87d723e21af400180090efe00d428184e3023900262a08095000221340678017000a0a0400380030376000403080b7091e002418480490d5201b405380c901ce041c0e0852b09a618b42fe8015016a031a004c0610a5a47c401883fd0155001e6b98000800b1f7400040038fbe00060038593002e095400180010a82001c140853d001200441fb8403004a0fd4005837b000a123c291841101fe0672002c0390007005c0008007050200240088025037607c4001803b0b25000e00b80d50a82095429e83f708060fd43208003091e1a443ed837b030a074c0028989128e237c42e8895141640346068675057a0aec22580cd07460f2c1764005802e033c12a83f708061904002838b071a102c5dc82bd0576008c50b8943129e2eec7a14011802e0004012801100121f6c00c81c1023e032408b83e5025e084405e812b021e3424013823e8033005c201801101ea123c00480010fb60dec00382810a8200941fa81b50096237419982368023) (ReplayFast.packedGroup 3 0x1c4715898312c208941108099186612e4009400b8002005c002800b001a003c14080110612083c2bd80f3046e018407c801502f6048c04e87430085005600b821a8023038c2c9806102f6048c00880e7020e117428c84eb1c760492008c0010c32014a007c7d90009003600b8403000e0dec005848f03a600142a081bb0c721f64140853d001a08dc18680cb00fa003a006c0030002005c06780050a82100c003800b037618e43ec828104aa170429e872904fe02fc03081c101da38ac4c1819702021fe2005c017000a1f64140809f001300dc2c940078fb60016000806e8007000400b8320800300043eb80cf002e))) (q (ReplayFast.packedGroup 2 0xfd434580050a82052c00782810a7a001c01e8011091e0034062800901920f9409790f303ce018c0c9819104310046001801706f61d9c3208f29146a07044a883e5025e257c09d4009801e0022006c001002e033c0018007000a150400782810a7a052c0dd840300160fd43b386410d1610440e080ed112a) (q (ReplayFast.packedGroup 1 0x4001801707ea19043458541001a123c13f8491002100360008017019e1a2c07b812703820dcc12a85370b8222540194009819e005c00084030016) (ReplayFast.packedGroup 0 0x6000403540038002039400b8403000a002c0048007019e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2467179 : (runProg 6 (evenMask 217) (s2467179,get4 s2467179 0) p2467179).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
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
  intro h44 h58 h61 h64 h106 h123
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2467179 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z976,Z3963,Z976,Z976⟩,Z1584,Z2411⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3413,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1148 71),Z4030,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1777,Z2630⟩,⟨⟨(R Z579 u108 108),Z3620,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1377,Z4094,Z1377,Z1377⟩,(R u7 Z1976 7),(R Z2725 u61 61)⟩,⟨⟨(R u1 Z795 1),Z3868,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1488,Z4158,Z1488,Z1488⟩,(R u44 Z2235 44),Z2834⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u64 Z3269 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1013,Z3979,Z1013,Z1013⟩,Z1630,Z2434⟩,⟨⟨(R u65 Z405 65),Z3488,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1200,Z4046,Z1200,Z1200⟩,Z1837,Z2659⟩,⟨⟨Z622,Z3712,Z622,Z622⟩,⟨Z1393,Z4110,Z1393,Z1393⟩,Z2042,Z2759⟩,⟨⟨Z858,Z3906,Z858,Z858⟩,Z1514,(R Z2302 u61 61),Z2859⟩⟩,⟨⟨⟨Z163,Z3317,Z163,Z163⟩,⟨(R Z1054 u69 69),Z3996,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1673 65),(R u57 Z2499 57)⟩,⟨⟨(R Z473 u106 106),Z3521,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u57 Z1235 57),Z4062,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1879,Z2681⟩,⟨⟨(R u70 Z676 70),Z3763,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1417,Z4126,Z1417,Z1417⟩,(R u57 Z2080 57),Z2784⟩,⟨⟨Z892,Z3927,Z892,Z892⟩,Z1534,Z2335,(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3353,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1100 70),Z4014,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1742,Z2580⟩,⟨⟨Z524,Z3577,Z524,Z524⟩,⟨(R (R Z1320 u89 89) u122 122),Z4078,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u6 Z1921 6),Z2697⟩,⟨⟨(R u71 Z727 71),Z3805,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1456,Z4142,Z1456,Z1456⟩,Z2183,Z2804⟩,⟨⟨Z928,Z3947,Z928,Z928⟩,Z1562,(R Z2380 u106 106),(R u123 (R u121 Z3041 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3220 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z987,Z3967,Z987,Z987⟩,Z1589,Z2415⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3425,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1155 71),Z4034,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1794,Z2647⟩,⟨⟨Z590,Z3645,Z590,Z590⟩,⟨Z1381,Z4098,Z1381,Z1381⟩,(R u71 Z1993 71),Z2742⟩,⟨⟨(R u1 Z806 1),Z3876,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1494,Z4162,Z1494,Z1494⟩,(R u44 Z2239 44),Z2838⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u64 Z3273 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1027 u5 5),Z3983,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1637 u128 128),Z2470⟩,⟨⟨Z428,Z3495,Z428,Z428⟩,⟨Z1210,Z4050,Z1210,Z1210⟩,(R Z1846 u108 108),Z2663⟩,⟨⟨(R Z631 u69 69),Z3722,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1404,(R Z4114 u106 106),Z1404,Z1404⟩,Z2049,Z2764⟩,⟨⟨Z868,Z3912,Z868,Z868⟩,Z1519,Z2317,Z2886⟩⟩,⟨⟨⟨Z190,Z3321,Z190,Z190⟩,⟨(R u6 Z1065 6),Z4000,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1696,(R u57 Z2506 57)⟩,⟨⟨Z481,Z3546,Z481,Z481⟩,⟨Z1272,(R Z4066 u106 106),Z1272,Z1272⟩,Z1884,Z2685⟩,⟨⟨Z686,Z3780,Z686,Z686⟩,⟨Z1421,Z4130,Z1421,Z1421⟩,(R u44 Z2119 44),Z2788⟩,⟨⟨Z897,Z3931,Z897,Z897⟩,Z1539,Z2341,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3376,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1110,Z4018,Z1110,Z1110⟩,Z1746,(R Z2590 u113 113)⟩,⟨⟨(R u44 Z542 44),Z3582,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨(R Z1345 u59 59),Z4082,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1938 70),Z2703⟩,⟨⟨Z735,Z3817,Z735,Z735⟩,⟨(R (R Z1476 u89 89) u125 125),Z4146,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R (R Z2218 u105 105) u108 108),Z2808⟩,⟨⟨Z935,Z3951,Z935,Z935⟩,Z1566,Z2385,(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u123 Z3255 123),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z996,Z3971,Z996,Z996⟩,Z1615,Z2420⟩,⟨⟨(R u1 Z376 1),Z3445,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1181,Z4038,Z1181,Z1181⟩,Z1798,Z2651⟩,⟨⟨(R Z602 u5 5),Z3663,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1385,(R Z4102 u106 106),Z1385,Z1385⟩,(R u71 Z2000 71),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u65 Z824 65),Z3881,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1500,Z4166,Z1500,Z1500⟩,Z2276,Z2844⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u64 Z3277 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1037,Z3987,Z1037,Z1037⟩,(R u1 Z1644 1),(R (R Z2484 u108 108) u128 128)⟩,⟨⟨Z440,Z3501,Z440,Z440⟩,⟨(R u57 Z1220 57),Z4054,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1850 u108 108),Z2668⟩,⟨⟨(R u6 Z650 6),Z3737,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1409,(R Z4118 u106 106),Z1409,Z1409⟩,Z2060,Z2770⟩,⟨⟨Z875,(R Z3917 u106 106),Z875,Z875⟩,Z1525,(R Z2326 u125 125),Z2892⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3328,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1077 6),Z4004,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1710,Z2557⟩,⟨⟨Z496,Z3564,Z496,Z496⟩,⟨(R Z1292 u58 58),Z4070,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1892,Z2689⟩,⟨⟨(R u7 Z706 7),Z3786,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1426,Z4134,Z1426,Z1426⟩,(R u44 Z2128 44),Z2793⟩,⟨⟨Z905,Z3935,Z905,Z905⟩,Z1546,Z2357,(R u123 (R u121 Z3027 121) 123)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3384,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1122 7),Z4022,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1758,(R Z2615 u59 59)⟩,⟨⟨Z565,Z3595,Z565,Z565⟩,⟨(R u123 Z1355 123),Z4086,(R u123 Z1355 123),(R u123 Z1355 123)⟩,(R u70 Z1946 70),Z2710⟩,⟨⟨Z772,Z3835,Z772,Z772⟩,⟨(R (R Z1480 u89 89) u125 125),Z4150,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R u44 Z2227 44),Z2817⟩,⟨⟨Z948,Z3955,Z948,Z948⟩,Z1571,Z2395,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u64 Z3265 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1001,Z3975,Z1001,Z1001⟩,Z1621,Z2425⟩,⟨⟨(R u1 Z386 1),Z3473,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1193,Z4042,Z1193,Z1193⟩,Z1822,Z2655⟩,⟨⟨Z613,Z3680,Z613,Z613⟩,⟨Z1389,Z4106,Z1389,Z1389⟩,Z2005,Z2755⟩,⟨⟨Z847,Z3886,Z847,Z847⟩,Z1510,(R Z2297 u61 61),Z2854⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u64 Z3281 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1045,Z3992,Z1045,Z1045⟩,(R u1 Z1656 1),(R u57 Z2490 57)⟩,⟨⟨Z453,Z3512,Z453,Z453⟩,⟨(R u57 Z1229 57),Z4058,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1860,Z2677⟩,⟨⟨(R u70 Z668 70),Z3746,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1413,(R Z4122 u106 106),Z1413,Z1413⟩,(R u57 Z2072 57),Z2780⟩,⟨⟨Z882,Z3923,Z882,Z882⟩,Z1530,Z2330,Z2904⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3337,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1093 70),Z4009,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1722,(R Z2565 u58 58)⟩,⟨⟨Z506,Z3570,Z506,Z506⟩,⟨Z1312,Z4074,Z1312,Z1312⟩,(R Z1902 u69 69),Z2693⟩,⟨⟨(R u71 Z720 71),Z3792,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1451 u61 61),Z4138,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2170,Z2800⟩,⟨⟨Z919,Z3943,Z919,Z919⟩,Z1552,Z2365,(R u123 (R u121 Z3037 121) 123)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3390,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1139 71),Z4026,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1769,(R Z2620 u59 59)⟩,⟨⟨(R Z575 u108 108),Z3610,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u123 Z1368 123),Z4090,(R u123 Z1368 123),(R u123 Z1368 123)⟩,(R u70 Z1951 70),Z2719⟩,⟨⟨Z781,Z3841,Z781,Z781⟩,⟨Z1484,Z4154,Z1484,Z1484⟩,(R u44 Z2231 44),Z2821⟩,⟨⟨Z955,Z3959,Z955,Z955⟩,Z1576,Z2401,(R (R Z3183 u58 58) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3209 u122 122) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z977,Z3964,Z977,Z977⟩,Z1585,Z2412⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3415,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1150 71),Z4031,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1778,Z2639⟩,⟨⟨Z580,Z3627,Z580,Z580⟩,⟨Z1378,Z4095,Z1378,Z1378⟩,(R u7 Z1977 7),(R Z2726 u61 61)⟩,⟨⟨(R u1 Z798 1),Z3873,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1491,Z4159,Z1491,Z1491⟩,(R u44 Z2236 44),Z2835⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u64 Z3270 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1019,Z3980,Z1019,Z1019⟩,Z1634,Z2435⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3489,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1202,Z4047,Z1202,Z1202⟩,Z1838,Z2660⟩,⟨⟨Z625,Z3713,Z625,Z625⟩,⟨Z1395,Z4111,Z1395,Z1395⟩,Z2043,Z2760⟩,⟨⟨Z860,Z3907,Z860,Z860⟩,Z1516,Z2304,(R u64 Z2861 64)⟩⟩,⟨⟨⟨Z187,Z3318,Z187,Z187⟩,⟨Z1057,Z3997,Z1057,Z1057⟩,(R u65 Z1679 65),(R u57 Z2502 57)⟩,⟨⟨Z474,Z3522,Z474,Z474⟩,⟨Z1269,Z4063,Z1269,Z1269⟩,Z1880,Z2682⟩,⟨⟨(R u70 Z677 70),Z3775,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1418,Z4127,Z1418,Z1418⟩,(R u57 Z2081 57),Z2785⟩,⟨⟨Z894,Z3928,Z894,Z894⟩,Z1535,Z2336,(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3372,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1102 70),Z4015,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1743 u106 106),Z2583⟩,⟨⟨Z525,Z3578,Z525,Z525⟩,⟨(R Z1321 u122 122),(R Z4079 u106 106),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1923 6),Z2698⟩,⟨⟨(R u71 Z729 71),Z3806,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1457,Z4143,Z1457,Z1457⟩,(R Z2196 u59 59),Z2805⟩,⟨⟨Z929,Z3948,Z929,Z929⟩,Z1563,(R Z2381 u106 106),(R u123 Z3050 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3221 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z988,Z3968,Z988,Z988⟩,(R u64 Z1591 64),Z2416⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3427,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1156 71),Z4035,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1795,Z2648⟩,⟨⟨Z596,Z3652,Z596,Z596⟩,⟨Z1382,Z4099,Z1382,Z1382⟩,(R u71 Z1994 71),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u1 Z811 1),Z3877,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1496,Z4163,Z1496,Z1496⟩,(R u44 Z2240 44),Z2839⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u64 Z3274 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1032,Z3984,Z1032,Z1032⟩,(R Z1638 u128 128),Z2476⟩,⟨⟨Z431,Z3496,Z431,Z431⟩,⟨Z1212,Z4051,Z1212,Z1212⟩,(R Z1847 u108 108),Z2664⟩,⟨⟨Z633,Z3724,Z633,Z633⟩,⟨Z1406,(R Z4115 u106 106),Z1406,Z1406⟩,Z2051,Z2765⟩,⟨⟨Z870,Z3913,Z870,Z870⟩,Z1520,(R (R Z2323 u105 105) u125 125),Z2888⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3323,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u6 Z1067 6),Z4001,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1701,Z2541⟩,⟨⟨Z484,Z3547,Z484,Z484⟩,⟨Z1275,Z4067,Z1275,Z1275⟩,Z1886,Z2686⟩,⟨⟨(R u7 Z697 7),Z3782,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1422,Z4131,Z1422,Z1422⟩,(R u44 Z2121 44),Z2790⟩,⟨⟨Z898,Z3932,Z898,Z898⟩,Z1540,Z2346,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3378,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1113 7),Z4019,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1749,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z554,Z3589,Z554,Z554⟩,⟨(R Z1346 u59 59),Z4083,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1940 70),Z2704⟩,⟨⟨Z745,Z3823,Z745,Z745⟩,⟨(R (R Z1477 u89 89) u125 125),Z4147,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R u44 Z2224 44),Z2811⟩,⟨⟨Z937,Z3952,Z937,Z937⟩,Z1567,Z2388,(R u64 (R u44 Z3071 44) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u123 Z3256 123),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z998,Z3972,Z998,Z998⟩,Z1616,Z2421⟩,⟨⟨(R u1 Z377 1),Z3446,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1186,Z4039,Z1186,Z1186⟩,Z1799,Z2652⟩,⟨⟨Z609,Z3665,Z609,Z609⟩,⟨Z1386,Z4103,Z1386,Z1386⟩,(R u71 Z2002 71),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u65 Z830 65),Z3882,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1505,Z4167,Z1505,Z1505⟩,Z2281,Z2846⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u64 Z3278 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1039,Z3989,Z1039,Z1039⟩,(R u1 Z1647 1),(R Z2485 u128 128)⟩,⟨⟨Z442,Z3505,Z442,Z442⟩,⟨(R u57 Z1223 57),Z4055,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1851 u108 108),Z2674⟩,⟨⟨(R u70 Z661 70),Z3738,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1410,(R Z4119 u106 106),Z1410,Z1410⟩,Z2061,Z2771⟩,⟨⟨Z876,(R Z3918 u106 106),Z876,Z876⟩,Z1526,(R (R Z2327 u105 105) u125 125),Z2895⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3331,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1086 70),Z4005,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1715,Z2560⟩,⟨⟨Z501,Z3566,Z501,Z501⟩,⟨(R Z1293 u58 58),Z4071,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1895,Z2690⟩,⟨⟨Z709,Z3787,Z709,Z709⟩,⟨Z1428,Z4135,Z1428,Z1428⟩,(R u44 Z2130 44),Z2794⟩,⟨⟨Z907,Z3936,Z907,Z907⟩,Z1547,Z2358,(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3385,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1124 7),Z4023,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1760,(R Z2616 u59 59)⟩,⟨⟨Z567,Z3596,Z567,Z567⟩,⟨Z1365,Z4087,Z1365,Z1365⟩,(R u70 Z1947 70),Z2712⟩,⟨⟨Z775,Z3837,Z775,Z775⟩,⟨Z1481,Z4151,Z1481,Z1481⟩,(R u44 Z2228 44),Z2818⟩,⟨⟨Z949,Z3956,Z949,Z949⟩,Z1572,Z2396,(R u64 Z3172 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u64 Z3266 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1002,Z3976,Z1002,Z1002⟩,Z1624,Z2430⟩,⟨⟨Z391,Z3477,Z391,Z391⟩,⟨Z1194,Z4043,Z1194,Z1194⟩,Z1826,Z2656⟩,⟨⟨Z616,Z3707,Z616,Z616⟩,⟨Z1390,Z4107,Z1390,Z1390⟩,Z2011,Z2756⟩,⟨⟨Z849,Z3902,Z849,Z849⟩,Z1511,(R Z2299 u61 61),Z2855⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u64 Z3282 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1048,(R Z3993 u106 106),Z1048,Z1048⟩,(R u1 Z1659 1),(R u57 Z2493 57)⟩,⟨⟨Z459,Z3515,Z459,Z459⟩,⟨(R u57 Z1231 57),Z4059,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1866,Z2678⟩,⟨⟨(R u70 Z670 70),Z3754,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1414,Z4123,Z1414,Z1414⟩,(R u57 Z2074 57),Z2781⟩,⟨⟨Z884,Z3924,Z884,Z884⟩,Z1531,Z2332,(R Z2906 u128 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3339,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1095 70),Z4010,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1725,(R Z2566 u58 58)⟩,⟨⟨Z507,Z3572,Z507,Z507⟩,⟨(R (R Z1317 u89 89) u122 122),Z4075,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1905,Z2694⟩,⟨⟨(R u71 Z721 71),Z3799,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1452 u61 61),Z4139,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u44 Z2175 44),Z2801⟩,⟨⟨Z921,Z3944,Z921,Z921⟩,Z1553,Z2369,(R u123 (R u121 Z3038 121) 123)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3408,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1142 71),Z4027,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1773,(R u123 Z2625 123)⟩,⟨⟨(R Z576 u108 108),Z3613,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R Z1369 u89 89),(R Z4091 u106 106),(R Z1369 u89 89),(R Z1369 u89 89)⟩,Z1952,(R Z2721 u61 61)⟩,⟨⟨Z784,Z3854,Z784,Z784⟩,⟨Z1485,Z4155,Z1485,Z1485⟩,(R u44 Z2232 44),Z2823⟩,⟨⟨Z973,Z3960,Z973,Z973⟩,Z1581,Z2404,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3210 u122 122) u128 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z978,Z3965,Z978,Z978⟩,Z1586,Z2413⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3417,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1152 71),Z4032,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1780,(R u123 Z2640 123)⟩,⟨⟨Z583,Z3632,Z583,Z583⟩,⟨Z1379,Z4096,Z1379,Z1379⟩,Z1979,Z2729⟩,⟨⟨(R u1 Z802 1),Z3874,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1492,Z4160,Z1492,Z1492⟩,(R u44 Z2237 44),Z2836⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u64 Z3271 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1022,Z3981,Z1022,Z1022⟩,(R Z1635 u128 128),Z2463⟩,⟨⟨Z421,Z3491,Z421,Z421⟩,⟨Z1204,Z4048,Z1204,Z1204⟩,Z1841,Z2661⟩,⟨⟨(R Z627 u69 69),Z3718,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1400,Z4112,Z1400,Z1400⟩,Z2045,Z2761⟩,⟨⟨Z863,Z3908,Z863,Z863⟩,Z1517,Z2306,(R u64 Z2868 64)⟩⟩,⟨⟨⟨Z188,Z3319,Z188,Z188⟩,⟨(R u6 Z1060 6),Z3998,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R Z1687 u105 105) u113 113),(R u57 Z2503 57)⟩,⟨⟨Z477,Z3524,Z477,Z477⟩,⟨Z1270,Z4064,Z1270,Z1270⟩,Z1881,Z2683⟩,⟨⟨(R u70 Z679 70),Z3776,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1419,Z4128,Z1419,Z1419⟩,(R u57 Z2083 57),Z2786⟩,⟨⟨Z895,Z3929,Z895,Z895⟩,Z1537,Z2337,(R Z2911 u128 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3373,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1103 70),Z4016,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1744 u106 106),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z526,Z3579,Z526,Z526⟩,⟨Z1322,Z4080,Z1322,Z1322⟩,(R u6 Z1924 6),Z2700⟩,⟨⟨(R u71 Z730 71),Z3809,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1462,Z4144,Z1462,Z1462⟩,Z2214,Z2806⟩,⟨⟨Z931,Z3949,Z931,Z931⟩,Z1564,Z2382,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3237 u59 59) u61 61),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z990,Z3969,Z990,Z990⟩,Z1608,Z2418⟩,⟨⟨(R u1 Z370 1),Z3428,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1158,Z4036,Z1158,Z1158⟩,Z1796,Z2649⟩,⟨⟨Z599,Z3656,Z599,Z599⟩,⟨Z1383,Z4100,Z1383,Z1383⟩,(R u71 Z1997 71),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z814,Z3878,Z814,Z814⟩,⟨Z1497,Z4164,Z1497,Z1497⟩,(R u44 Z2242 44),Z2840⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u64 Z3275 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1034,Z3985,Z1034,Z1034⟩,(R Z1639 u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨⟨Z433,Z3498,Z433,Z433⟩,⟨Z1214,(R Z4052 u106 106),Z1214,Z1214⟩,Z1848,Z2665⟩,⟨⟨(R u6 Z638 6),Z3733,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1407,(R Z4116 u106 106),Z1407,Z1407⟩,Z2054,Z2766⟩,⟨⟨Z872,Z3914,Z872,Z872⟩,Z1522,(R Z2324 u105 105),Z2889⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3325,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1071 6),Z4002,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1705,Z2548⟩,⟨⟨Z490,Z3550,Z490,Z490⟩,⟨Z1277,Z4068,Z1277,Z1277⟩,Z1889,Z2687⟩,⟨⟨(R u7 Z701 7),Z3783,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1423,Z4132,Z1423,Z1423⟩,Z2124,Z2791⟩,⟨⟨Z900,Z3933,Z900,Z900⟩,Z1541,Z2348,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3380,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1116 7),Z4020,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1752,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z556,Z3591,Z556,Z556⟩,⟨(R Z1347 u59 59),Z4084,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1941 70),Z2706⟩,⟨⟨Z761,Z3830,Z761,Z761⟩,⟨(R Z1478 u125 125),Z4148,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u44 Z2225 44),Z2812⟩,⟨⟨Z945,Z3953,Z945,Z945⟩,Z1569,Z2393,(R u123 Z3087 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3257,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z999,Z3973,Z999,Z999⟩,Z1618,Z2422⟩,⟨⟨(R u1 Z379 1),Z3467,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1187,Z4040,Z1187,Z1187⟩,(R u44 Z1813 44),Z2653⟩,⟨⟨Z610,Z3668,Z610,Z610⟩,⟨Z1387,Z4104,Z1387,Z1387⟩,(R u71 Z2003 71),Z2753⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3883,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1508,Z2283,Z2847⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u64 Z3279 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1041,Z3990,Z1041,Z1041⟩,(R u1 Z1653 1),(R (R Z2486 u108 108) u128 128)⟩,⟨⟨Z443,Z3508,Z443,Z443⟩,⟨(R u57 Z1225 57),Z4056,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1852,Z2675⟩,⟨⟨(R u70 Z664 70),Z3739,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1411,(R Z4120 u106 106),Z1411,Z1411⟩,(R u57 Z2067 57),Z2776⟩,⟨⟨Z878,Z3920,Z878,Z878⟩,Z1528,(R (R Z2328 u105 105) u125 125),Z2897⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3333,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1089 70),Z4007,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1716,(R Z2562 u58 58)⟩,⟨⟨Z503,Z3568,Z503,Z503⟩,⟨(R Z1294 u58 58),Z4072,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1900 u69 69),Z2691⟩,⟨⟨(R u71 Z714 71),Z3789,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1439,Z4136,Z1439,Z1439⟩,(R u44 Z2132 44),Z2796⟩,⟨⟨Z913,Z3938,Z913,Z913⟩,Z1549,Z2359,(R u123 (R u121 Z3029 121) 123)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3386,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1129 7),Z4024,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1763,(R Z2618 u59 59)⟩,⟨⟨Z570,Z3598,Z570,Z570⟩,⟨(R u123 Z1366 123),Z4088,(R u123 Z1366 123),(R u123 Z1366 123)⟩,(R u70 Z1949 70),Z2713⟩,⟨⟨Z777,Z3839,Z777,Z777⟩,⟨Z1482,Z4152,Z1482,Z1482⟩,(R u44 Z2229 44),Z2819⟩,⟨⟨Z950,(R Z3957 u106 106),Z950,Z950⟩,Z1573,Z2398,(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u64 Z3267 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1003,Z3977,Z1003,Z1003⟩,Z1625,Z2432⟩,⟨⟨(R u65 Z396 65),Z3483,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1196,Z4044,Z1196,Z1196⟩,Z1828,Z2657⟩,⟨⟨Z618,Z3708,Z618,Z618⟩,⟨Z1391,Z4108,Z1391,Z1391⟩,Z2038,Z2757⟩,⟨⟨Z854,Z3903,Z854,Z854⟩,Z1512,(R Z2300 u61 61),Z2857⟩⟩,⟨⟨⟨Z141,(R u64 Z3283 64),Z141,Z141⟩,⟨(R Z1051 u69 69),(R Z3994 u106 106),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1661,(R u57 Z2496 57)⟩,⟨⟨(R Z469 u106 106),Z3517,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u57 Z1232 57),Z4060,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1869,Z2679⟩,⟨⟨(R u70 Z673 70),Z3756,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1415,Z4124,Z1415,Z1415⟩,(R u57 Z2076 57),Z2782⟩,⟨⟨Z886,Z3925,Z886,Z886⟩,Z1532,Z2333,(R Z2907 u128 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3341,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1097 70),Z4011,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1731,(R Z2567 u58 58)⟩,⟨⟨Z510,Z3574,Z510,Z510⟩,⟨(R (R Z1318 u89 89) u122 122),Z4076,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u6 Z1912 6),Z2695⟩,⟨⟨(R u71 Z723 71),Z3801,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1453 u61 61),Z4140,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u44 Z2177 44),Z2802⟩,⟨⟨Z925,Z3945,Z925,Z925⟩,Z1558,Z2371,(R u123 (R u121 Z3039 121) 123)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3410,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1144 71),Z4028,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1774,Z2627⟩,⟨⟨(R Z577 u108 108),Z3615,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1375,Z4092,Z1375,Z1375⟩,Z1958,(R Z2722 u61 61)⟩,⟨⟨Z786,Z3861,Z786,Z786⟩,⟨Z1486,Z4156,Z1486,Z1486⟩,(R u44 Z2233 44),Z2824⟩,⟨⟨Z974,Z3961,Z974,Z974⟩,Z1582,Z2409,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3211,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z979,Z3966,Z979,Z979⟩,Z1587,Z2414⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3424,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1153 71),Z4033,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1783,(R Z2643 u113 113)⟩,⟨⟨Z586,Z3641,Z586,Z586⟩,⟨Z1380,Z4097,Z1380,Z1380⟩,(R u71 Z1988 71),Z2736⟩,⟨⟨(R u1 Z804 1),Z3875,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1493,Z4161,Z1493,Z1493⟩,(R u44 Z2238 44),Z2837⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u64 Z3272 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1025 u5 5),Z3982,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1636 u128 128),Z2465⟩,⟨⟨Z424,Z3493,Z424,Z424⟩,⟨Z1207,Z4049,Z1207,Z1207⟩,Z1844,Z2662⟩,⟨⟨(R Z628 u69 69),Z3721,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1402,(R Z4113 u106 106),Z1402,Z1402⟩,Z2048,Z2762⟩,⟨⟨Z866,Z3910,Z866,Z866⟩,Z1518,Z2311,(R u64 Z2870 64)⟩⟩,⟨⟨⟨Z189,Z3320,Z189,Z189⟩,⟨(R u6 Z1063 6),Z3999,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1693,(R u57 Z2505 57)⟩,⟨⟨Z480,Z3545,Z480,Z480⟩,⟨Z1271,Z4065,Z1271,Z1271⟩,Z1883,Z2684⟩,⟨⟨Z682,Z3778,Z682,Z682⟩,⟨Z1420,Z4129,Z1420,Z1420⟩,(R u44 Z2118 44),Z2787⟩,⟨⟨Z896,Z3930,Z896,Z896⟩,Z1538,Z2339,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3375,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1105,Z4017,Z1105,Z1105⟩,(R Z1745 u106 106),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z527,Z3581,Z527,Z527⟩,⟨(R Z1344 u59 59),Z4081,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1935 70),Z2701⟩,⟨⟨(R u71 Z732 71),Z3816,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1468,Z4145,Z1468,Z1468⟩,(R u123 Z2216 123),Z2807⟩,⟨⟨Z933,Z3950,Z933,Z933⟩,Z1565,Z2383,(R u64 (R u44 Z3069 44) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u123 Z3254 123),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z994,Z3970,Z994,Z994⟩,Z1614,Z2419⟩,⟨⟨(R u1 Z373 1),Z3441,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1163,(R Z4037 u106 106),Z1163,Z1163⟩,Z1797,Z2650⟩,⟨⟨(R Z601 u5 5),Z3661,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1384,Z4101,Z1384,Z1384⟩,(R u71 Z1999 71),(R Z2750 u125 125)⟩,⟨⟨(R u65 Z821 65),Z3880,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1499,Z4165,Z1499,Z1499⟩,(R u44 Z2243 44),Z2841⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u64 Z3276 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1035,Z3986,Z1035,Z1035⟩,Z1640,(R Z2483 u108 108)⟩,⟨⟨Z437,Z3500,Z437,Z437⟩,⟨Z1215,Z4053,Z1215,Z1215⟩,(R Z1849 u108 108),Z2666⟩,⟨⟨(R u6 Z642 6),Z3735,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1408,(R Z4117 u106 106),Z1408,Z1408⟩,Z2059,Z2767⟩,⟨⟨Z873,Z3916,Z873,Z873⟩,Z1523,(R (R Z2325 u105 105) u125 125),Z2891⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3327,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1076 6),Z4003,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1707,Z2554⟩,⟨⟨Z493,Z3563,Z493,Z493⟩,⟨(R Z1291 u58 58),Z4069,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1890,Z2688⟩,⟨⟨(R u7 Z703 7),Z3784,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1425,Z4133,Z1425,Z1425⟩,Z2126,Z2792⟩,⟨⟨Z902,Z3934,Z902,Z902⟩,Z1545,Z2351,(R u123 (R u121 Z3026 121) 123)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3382,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1120 7),(R Z4021 u106 106),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1754,Z2594⟩,⟨⟨Z561,Z3593,Z561,Z561⟩,⟨(R Z1348 u59 59),Z4085,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u70 Z1944 70),Z2707⟩,⟨⟨Z771,Z3833,Z771,Z771⟩,⟨(R (R Z1479 u89 89) u125 125),Z4149,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R u44 Z2226 44),Z2813⟩,⟨⟨Z947,Z3954,Z947,Z947⟩,Z1570,Z2394,(R (R (R Z3104 u108 108) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3261 u125 125) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1000,Z3974,Z1000,Z1000⟩,Z1619,Z2424⟩,⟨⟨(R u1 Z385 1),Z3469,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1191,Z4041,Z1191,Z1191⟩,(R u44 Z1814 44),Z2654⟩,⟨⟨Z612,Z3670,Z612,Z612⟩,⟨Z1388,Z4105,Z1388,Z1388⟩,(R u71 Z2004 71),Z2754⟩,⟨⟨Z845,Z3884,Z845,Z845⟩,Z1509,Z2287,Z2853⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u64 Z3280 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1043,Z3991,Z1043,Z1043⟩,(R u1 Z1655 1),(R (R Z2487 u108 108) u128 128)⟩,⟨⟨Z450,Z3509,Z450,Z450⟩,⟨(R u57 Z1226 57),Z4057,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1857,Z2676⟩,⟨⟨(R u70 Z667 70),Z3741,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1412,(R Z4121 u106 106),Z1412,Z1412⟩,(R u57 Z2070 57),Z2779⟩,⟨⟨Z880,Z3922,Z880,Z880⟩,Z1529,Z2329,Z2901⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3335,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1091 70),Z4008,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1720,(R Z2563 u58 58)⟩,⟨⟨Z504,Z3569,Z504,Z504⟩,⟨(R Z1295 u58 58),Z4073,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1901 u69 69),Z2692⟩,⟨⟨(R u71 Z717 71),Z3791,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1450 u61 61),Z4137,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R Z2142 u58 58),Z2797⟩,⟨⟨Z916,Z3942,Z916,Z916⟩,Z1550,Z2363,(R u123 (R u121 Z3036 121) 123)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3388,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1130 7),Z4025,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1768,(R Z2619 u59 59)⟩,⟨⟨Z574,Z3602,Z574,Z574⟩,⟨(R u123 Z1367 123),Z4089,(R u123 Z1367 123),(R u123 Z1367 123)⟩,(R u70 Z1950 70),Z2716⟩,⟨⟨Z778,Z3840,Z778,Z778⟩,⟨Z1483,Z4153,Z1483,Z1483⟩,(R u44 Z2230 44),Z2820⟩,⟨⟨Z951,(R Z3958 u106 106),Z951,Z951⟩,Z1575,Z2399,(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u64 Z3268 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1004,Z3978,Z1004,Z1004⟩,Z1627,Z2433⟩,⟨⟨(R u65 Z399 65),Z3486,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1198,Z4045,Z1198,Z1198⟩,Z1831,Z2658⟩,⟨⟨Z619,Z3710,Z619,Z619⟩,⟨Z1392,Z4109,Z1392,Z1392⟩,Z2039,Z2758⟩,⟨⟨Z856,Z3904,Z856,Z856⟩,Z1513,(R Z2301 u61 61),Z2858⟩⟩,⟨⟨⟨Z161,(R u64 Z3284 64),Z161,Z161⟩,⟨(R Z1053 u69 69),Z3995,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1670 65),(R u57 Z2497 57)⟩,⟨⟨(R Z472 u106 106),Z3519,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u57 Z1234 57),Z4061,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1874 u5 5),Z2680⟩,⟨⟨(R u70 Z674 70),Z3757,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1416,Z4125,Z1416,Z1416⟩,(R u57 Z2078 57),Z2783⟩,⟨⟨Z889,Z3926,Z889,Z889⟩,Z1533,Z2334,Z2908⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3351,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1099 70),Z4013,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1741 u106 106),Z2579⟩,⟨⟨Z521,Z3575,Z521,Z521⟩,⟨(R (R Z1319 u89 89) u122 122),Z4077,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u6 Z1915 6),Z2696⟩,⟨⟨(R u71 Z726 71),Z3803,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1454 u61 61),Z4141,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u44 Z2179 44),Z2803⟩,⟨⟨Z926,Z3946,Z926,Z926⟩,Z1561,(R Z2377 u106 106),(R u123 (R u121 Z3040 121) 123)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3412,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1146 71),Z4029,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1775,(R u123 Z2629 123)⟩,⟨⟨(R Z578 u108 108),Z3619,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1376,Z4093,Z1376,Z1376⟩,(R u7 Z1973 7),(R Z2724 u61 61)⟩,⟨⟨Z787,Z3866,Z787,Z787⟩,⟨Z1487,Z4157,Z1487,Z1487⟩,(R u44 Z2234 44),Z2833⟩,⟨⟨Z975,Z3962,Z975,Z975⟩,Z1583,Z2410,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2467179 ok2467179)
