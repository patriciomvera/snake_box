import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s1835083 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 103915996881045) (lf 15101272265) (lf 140203706269886)) (node (lf 7969822190145161576596) (lf 12685107357) (lf 106390194929471084095537232) (lf 3490115)) (node (lf 11476983971) (lf 15235326147) (lf 16175145191) (lf 3539327)) (node (lf 12684992683) (lf 15906513101) (lf 111225898279995991999184976) (lf 125357748158536))) (node (node (lf 1433759) (lf 855784546461073558) (lf 121510733439179) (lf 3178761)) (node (lf 1946378261) (lf 69823350956087) (lf 1013430876934635680) (lf 3359067)) (node (lf 125906229502117) (lf 125908377182403) (lf 1071986469458690218) (lf 102266661453876)) (node (lf 11879702695) (lf 16040845519) (lf 1007733) (lf 1917034))) (node (node (lf 1220629) (lf 1515701) (lf 15101305051) (lf 3195163)) (node (lf 6375596055) (lf 140200551866551) (lf 15772442819) (lf 3359079)) (node (lf 12416508069) (lf 1646665) (lf 16175177933) (lf 119858981978166)) (node (lf 16174686383) (lf 5704933443) (lf 7852433461) (lf 139653278580836))) (node (node (lf 1237015) (lf 855787295844221082) (lf 53332690034719) (lf 3408183)) (node (lf 53330676293661) (lf 96718788228421268019740704) (lf 61029942616103) (lf 3391859)) (node (lf 102816082665643) (lf 12175256455500821782594) (lf 140203907735783) (lf 131953878499386)) (node (lf 12550840499) (lf 121510330785941) (lf 1933532) (lf 12550840499)))) (node (node (node (lf 13020446866) (lf 846776247694688404) (lf 1794139) (lf 70926084087873)) (node (lf 50031738707987) (lf 12953559213) (lf 106390194929469984315408416) (lf 3424585)) (node (lf 55528894275619) (lf 15235375299) (lf 16175145189) (lf 105563317338136)) (node (lf 15906250925) (lf 1695823) (lf 111225898279995991730552880) (lf 139651399532616))) (node (node (lf 1204243) (lf 35737953558553) (lf 999920078253867210) (lf 3195149)) (node (lf 14832345243) (lf 69823216672799) (lf 6778806307) (lf 3375457)) (node (lf 56628540203047) (lf 954875284611965122) (lf 1941613) (lf 1474612)) (node (lf 12819226795) (lf 62128917192781) (lf 1007735) (lf 126458467762266))) (node (node (lf 46731190542357) (lf 12953526425) (lf 121510733455517) (lf 3178789)) (node (lf 12819112095) (lf 140200551833759) (lf 107598678076773038304280644) (lf 3506535)) (node (lf 12416589961) (lf 110514274869385) (lf 8855504637150434525356) (lf 128655075131446)) (node (lf 16174817457) (lf 14698586323) (lf 1900760) (lf 131957099724906))) (node (node (lf 86871620378770) (lf 1548349) (lf 123710025195727) (lf 3522871)) (node (lf 864779649745649816) (lf 106115557171361) (lf 1071984270166999238) (lf 3539315)) (node (lf 102816082649251) (lf 129207314800843) (lf 140203907735727) (lf 1572928)) (node (lf 12282388643) (lf 990910679573217428) (lf 15839494332) (lf 12282388643)))) (node (node (node (lf 13490135177) (lf 93696104730989123407855654) (lf 51133398212635) (lf 3219847)) (node (lf 120409073885339) (lf 7084401006900703232156) (lf 123710025179297) (lf 3408207)) (node (lf 11611185315) (lf 55530505150531) (lf 16175145161) (lf 119856968712216)) (node (lf 1433647) (lf 14027448523) (lf 132507192074449) (lf 126458065109076))) (node (node (lf 1812127763) (lf 12416639157) (lf 999919527894007962) (lf 3244303)) (node (lf 12684861589) (lf 140200686117051) (lf 7181459491) (lf 3490145)) (node (lf 12282355879) (lf 1630279) (lf 59930565189709) (lf 126455917625396)) (node (lf 16040583343) (lf 123709085556937) (lf 679987) (lf 125359358771296))) (node (node (lf 117110136283283) (lf 94905178124558541550665770) (lf 15101305037) (lf 3211569)) (node (lf 14966579355) (lf 9371810785588751483038) (lf 130307766132933) (lf 3457387)) (node (lf 1044936279761125512) (lf 128107668971721) (lf 69826572574823) (lf 109963645616186)) (node (lf 3959857203) (lf 14698569875) (lf 15571026104) (lf 3959857203))) (node (node (lf 18143619768341) (lf 35738221977629) (lf 140202833862815) (lf 3522875)) (node (lf 2617548835) (lf 869299194036617376) (lf 1071983720075411622) (lf 3219847)) (node (lf 1053944579064430763) (lf 1679437) (lf 140203773485231) (lf 126456722931776)) (node (lf 6863008549520194945170) (lf 1777753) (lf 115457138711704186634616894) (lf 6863008549520194945170)))) (node (node (node (lf 1679517) (lf 855785096552530086) (lf 104576584825608357357961290) (lf 3482023)) (node (lf 837756402579759250) (lf 35738356244511) (lf 1013431976714764496) (lf 3424597)) (node (lf 125906229436579) (lf 55531042054213) (lf 109412288176133265261609002) (lf 128653061865496)) (node (lf 4228243495) (lf 14966972619) (lf 1085498367919587504) (lf 1785946))) (node (node (lf 14161207443) (lf 12416639129) (lf 51133398294557) (lf 3408153)) (node (lf 2214846487) (lf 140200686117039) (lf 15369789603) (lf 3391845)) (node (lf 127005338427555) (lf 127007083520195) (lf 15906726117) (lf 105565330604086)) (node (lf 1369129474381430828) (lf 1080978823360118984) (lf 1728691) (lf 139653010145376))) (node (node (lf 117110136348821) (lf 103916399583387) (lf 8265136760400524181660) (lf 3473717)) (node (lf 8191210140627843104918) (lf 35737953509409) (lf 1044961022799544484) (lf 3441009)) (node (lf 58827831877675) (lf 1663051) (lf 69826438324303) (lf 123157785346106)) (node (lf 3691405347) (lf 102762974726248130400632852) (lf 8255266907) (lf 3691405347))) (node (node (lf 101715631349909) (lf 103916399665325) (lf 1008928926708908190) (lf 3440961)) (node (lf 6644097059) (lf 6644392003) (lf 62129454243913) (lf 3408255)) (node (lf 4094042157) (lf 14832738507) (lf 9372026984762365821102) (lf 116561655005256)) (node (lf 93091568025198314593337364) (lf 53332287234073) (lf 140203773386943) (lf 93091568025198314593337364))))) (node (node (node (node (lf 1335443) (lf 846777897163571364) (lf 15101272217) (lf 70927023743073)) (node (lf 7969822190145161576584) (lf 106115557138605) (lf 106389051217826615441096736) (lf 3293511)) (node (lf 12013854883) (lf 13624729795) (lf 15638257865) (lf 98966247473176)) (node (lf 15906218155) (lf 14832738501) (lf 111225898279995991999184944) (lf 126457259802696))) (node (node (lf 1695903) (lf 1515577) (lf 121510733439131) (lf 3211529)) (node (lf 10805813403) (lf 69823216705591) (lf 1859683) (lf 3391835)) (node (lf 1026919682631049378) (lf 125907840344261) (lf 1071986469458493610) (lf 105565196386356)) (node (lf 12819243183) (lf 8781650092566125297862) (lf 958563) (lf 1966192))) (node (node (lf 29138736029715) (lf 12416622745) (lf 123709890977949) (lf 3244315)) (node (lf 86441664369572614550798358) (lf 140200551866543) (lf 15772442787) (lf 3408231)) (node (lf 15637815463) (lf 40136939708425) (lf 16175177901) (lf 123157516910646)) (node (lf 132504104607919) (lf 5704933395) (lf 8523800679) (lf 128658296356966))) (node (node (lf 30238247673875) (lf 855787295844155546) (lf 69825498701903) (lf 3424567)) (node (lf 53330676293657) (lf 96718788228420168508112928) (lf 108203214782563847118798918) (lf 3424627)) (node (lf 102815948431523) (lf 120410282221763) (lf 132507192058063) (lf 139650460008506)) (node (lf 12148170915) (lf 121510599237829) (lf 1933500) (lf 12148170915)))) (node (node (node (lf 1122313) (lf 846777897163456660) (lf 52233044189259) (lf 3162371)) (node (lf 10404224882845128286226) (lf 12953559197) (lf 123710025212121) (lf 3457353)) (node (lf 55528894341157) (lf 8338874188302428700867) (lf 15638241481) (lf 109961363914776)) (node (lf 12684992677) (lf 5436465223) (lf 111225898279994892218925104) (lf 1736788))) (node (node (lf 1543675923) (lf 35737953542169) (lf 999920078253867162) (lf 3244301)) (node (lf 10805813397) (lf 106115691405495) (lf 7181492323) (lf 3408225)) (node (lf 1324114368627269666) (lf 1026932878649893058) (lf 62129722712165) (lf 119858847760436)) (node (lf 16040452267) (lf 62128917192777) (lf 1007699) (lf 128657491050586))) (node (node (lf 46732801155093) (lf 1515673) (lf 14832853197) (lf 3227941)) (node (lf 14966595743) (lf 7084410014100092207262) (lf 107598678076773038304280612) (lf 3359083)) (node (lf 828759099600830600) (lf 119311039013063) (lf 1957999) (lf 131953610063926)) (node (lf 1080969475564880044) (lf 14295916739) (lf 1900728) (lf 139653681234026))) (node (node (lf 100065759912082) (lf 35738222026805) (lf 140202833862875) (lf 3359035)) (node (lf 1008894837821505688) (lf 869299194305118384) (lf 1071984270166999206) (lf 3252619)) (node (lf 129205167022243) (lf 129207314768067) (lf 140203773485287) (lf 119859653066816)) (node (lf 12282388627) (lf 972894631594852500) (lf 2089087) (lf 12282388627)))) (node (node (node (lf 13423018121) (lf 93696104730989123407855638) (lf 52232909905995) (lf 3227907)) (node (lf 120407194820755) (lf 1564735) (lf 123710025113761) (lf 3244369)) (node (lf 12148056227) (lf 55531042021443) (lf 1974505) (lf 123155503644696)) (node (lf 3288719399) (lf 14966989007) (lf 132507057856721) (lf 128657088397396))) (node (node (lf 10403094675) (lf 12953526455) (lf 1810525) (lf 3260687)) (node (lf 14832345237) (lf 106115691372719) (lf 15504023779) (lf 3514795)) (node (lf 15503581351) (lf 56629748359235) (lf 62129722662989) (lf 128654940913716)) (node (lf 1450033) (lf 132505178579145) (lf 111830139851395718072385586) (lf 126458870415456))) (node (node (lf 99516339658901) (lf 94905178124558541550665754) (lf 15101304989) (lf 3375413)) (node (lf 12819095703) (lf 9371810785588483047582) (lf 130307497435301) (lf 3285391)) (node (lf 1044936280432230536) (lf 119311039013001) (lf 62129856897071) (lf 116560715481146)) (node (lf 3557187619) (lf 1744981) (lf 8523833451) (lf 3557187619))) (node (node (lf 84628054252200188107210772) (lf 106115557187757) (lf 140202699612367) (lf 3350935)) (node (lf 2885984291) (lf 869298094524989600) (lf 1908841) (lf 3416479)) (node (lf 1417261) (lf 5436448843) (lf 140203773452495) (lf 128655746220096)) (node (lf 1482805) (lf 53332287332425) (lf 115457138711704186097745982) (lf 1482805)))) (node (node (node (lf 1679533) (lf 855785096552530070) (lf 104576584825608357357961242) (lf 3514795)) (node (lf 981871590655615122) (lf 69823350956091) (lf 1013431976714764448) (lf 3473749)) (node (lf 12148121765) (lf 55531042086981) (lf 131407546245323) (lf 131951596797976)) (node (lf 7449468967) (lf 16040714443) (lf 1085498367650955440) (lf 1835104))) (node (node (lf 12013756563) (lf 12953526453) (lf 53332555767885) (lf 3424537)) (node (lf 4228128799) (lf 140200686117023) (lf 15772475619) (lf 3424613)) (node (lf 127005875298467) (lf 127007486189767) (lf 15906726093) (lf 109963377180726)) (node (lf 1369155862660497452) (lf 1080987069898653896) (lf 15168323762) (lf 126459138850916))) (node (node (lf 810733705035423890) (lf 105015911276699) (lf 1826911) (lf 3506485)) (node (lf 1318945) (lf 96716463925156082222497824) (lf 1062975421309026468) (lf 3457393)) (node (lf 58827831894059) (lf 58829979623499) (lf 132507192090855) (lf 125356808634426)) (node (lf 3959840803) (lf 102762974708232082422267924) (lf 8255266875) (lf 3959840803))) (node (node (lf 119307280490633) (lf 103916399665309) (lf 1144037465621479582) (lf 3506497)) (node (lf 11208532131) (lf 97322144410151951708749891) (lf 62129454227529) (lf 3441023)) (node (lf 7315267629) (lf 15906480331) (lf 9372026984762097385646) (lf 1638472)) (node (lf 93091568007182266614972436) (lf 15101272277) (lf 17114710238) (lf 93091568007182266614972436))))) (node (node (node (node (lf 1597587) (lf 846777897163571348) (lf 14564270233) (lf 70927023743041)) (node (lf 7969822190145161560200) (lf 106115557138589) (lf 106390194929471084095537184) (lf 3342663)) (node (lf 8338730055520019054755) (lf 14161600707) (lf 1908967) (lf 100065759117336)) (node (lf 11879686309) (lf 15906480325) (lf 111225344864161882050265136) (lf 128656283091016))) (node (node (lf 1695919) (lf 35737953558581) (lf 121510733373595) (lf 3227913)) (node (lf 10537361557) (lf 69823216705583) (lf 6913040483) (lf 3440987)) (node (lf 1368103) (lf 125908377215173) (lf 1062978719843958954) (lf 109963242962996)) (node (lf 16040468655) (lf 62128917192783) (lf 958547) (lf 2080894))) (node (node (lf 46732801122323) (lf 12953526425) (lf 121510733455565) (lf 3277083)) (node (lf 10805829787) (lf 140200551866527) (lf 8634112179769926238370) (lf 3424615)) (node (lf 12416589989) (lf 99135754527527676485877828) (lf 15906676941) (lf 125356540198966)) (node (lf 12953460909) (lf 6107586627) (lf 8523800631) (lf 131956831289446))) (node (node (lf 30238650343447) (lf 846779546229620890) (lf 69825498701855) (lf 3473719)) (node (lf 106113677910169) (lf 106115691389105) (lf 108203214782563847118798886) (lf 3473779)) (node (lf 129204227498147) (lf 129207314784459) (lf 132507192058031) (lf 109964048269376)) (node (lf 12148170899) (lf 121510330671253) (lf 1802428) (lf 12148170899)))) (node (node (node (lf 17716936713) (lf 1499191) (lf 52233044189211) (lf 3187075)) (node (lf 10404368998033204142098) (lf 12685058221) (lf 123710025212065) (lf 3195211)) (node (lf 1315079681447600162) (lf 46734143692867) (lf 1908965) (lf 116558433779736)) (node (lf 15906218149) (lf 6375989323) (lf 132507192107217) (lf 123159530176596))) (node (node (lf 1812111379) (lf 106115288719541) (lf 999920078253801626) (lf 3162383)) (node (lf 12684894365) (lf 106115691405487) (lf 6913024035) (lf 3440993)) (node (lf 12282290339) (lf 1026937276964839618) (lf 62129722712141) (lf 123157382692916)) (node (lf 12819226791) (lf 12396716465226540220488) (lf 811091) (lf 131956025983066))) (node (node (lf 46732801187861) (lf 1531963) (lf 14832853149) (lf 3227943)) (node (lf 10671579287) (lf 9371810785588751548590) (lf 107598678058756990325784612) (lf 3391851)) (node (lf 1044936280432230564) (lf 119311039013061) (lf 62129856929895) (lf 139650191573046)) (node (lf 1466419) (lf 14295916691) (lf 1769656) (lf 139654083887216))) (node (node (lf 100066162565266) (lf 33539064504349) (lf 123710025195679) (lf 3391803)) (node (lf 1008911880453079196) (lf 869299194305118368) (lf 1044962122311188646) (lf 3449251)) (node (lf 837765199746654370) (lf 981897982156300482) (lf 131407411994831) (lf 123158187999296)) (node (lf 12550824099) (lf 990909030104334484) (lf 115457138711704186634747998) (lf 12550824099)))) (node (node (node (lf 147339658756124) (lf 101717107957927) (lf 52232909840411) (lf 3326211)) (node (lf 120409073901723) (lf 35738356244535) (lf 123709890961617) (lf 3375445)) (node (lf 15369281699) (lf 46734412161093) (lf 1908937) (lf 125354526933016)) (node (lf 3154468903) (lf 16040730831) (lf 132507057660081) (lf 131955623329876))) (node (node (lf 12013707411) (lf 12416639129) (lf 53332555817045) (lf 3211543)) (node (lf 14832607389) (lf 106115691372703) (lf 15772459235) (lf 3539297)) (node (lf 15503646887) (lf 56630151028807) (lf 62129722662957) (lf 131953475846196)) (node (lf 62126769446959) (lf 132506252353737) (lf 1859795) (lf 128657893703776))) (node (node (lf 117108525703317) (lf 105016045559963) (lf 14832804045) (lf 3391797)) (node (lf 14966579351) (lf 9371806279240076607646) (lf 1062977070778040516) (lf 3375473)) (node (lf 1044936280432214152) (lf 8560226109437932765320) (lf 69826438324327) (lf 1523770)) (node (lf 3557187603) (lf 102762974726248130400632900) (lf 8523833435) (lf 3557187603))) (node (node (lf 84628054252200188107194376) (lf 106115557187741) (lf 140202699612319) (lf 3375425)) (node (lf 2886000675) (lf 4765294659) (lf 62129454243941) (lf 3359103)) (node (lf 3020251173) (lf 100344827939109294114947140) (lf 140203773452463) (lf 131954281152576)) (node (lf 93089501971846011145191444) (lf 53332287332377) (lf 115457138711701987074490430) (lf 93089501971846011145191444)))) (node (node (node (lf 13691617436) (lf 828762948696850582) (lf 104576584825607806998102042) (lf 3547567)) (node (lf 981886983818403986) (lf 35738356211759) (lf 1013431976714698912) (lf 3490133)) (node (lf 15369347237) (lf 125907571876035) (lf 130307900137643) (lf 139648178307096)) (node (lf 7449600047) (lf 14966972615) (lf 1085497268139327664) (lf 1867876))) (node (node (lf 14161240211) (lf 12953526453) (lf 53332555767837) (lf 3522841)) (node (lf 2080595991) (lf 105015911309487) (lf 15504007363) (lf 3457381)) (node (lf 127005875364007) (lf 127007486173379) (lf 15906726061) (lf 116560447045686)) (node (lf 106114751783085) (lf 1728595) (lf 7852564565) (lf 128658162139236))) (node (node (lf 954848893111279762) (lf 102816351084699) (lf 53332690034767) (lf 3522869)) (node (lf 53330676293663) (lf 96718788228421268288241712) (lf 1062977070777794724) (lf 3482023)) (node (lf 58827831861283) (lf 58829979639883) (lf 140203907735787) (lf 126456320278586)) (node (lf 3959840787) (lf 102762974726248130400518164) (lf 8255135803) (lf 3959840787))) (node (node (lf 119307817394313) (lf 12685107381) (lf 1144037465621381278) (lf 3522881)) (node (lf 11476967587) (lf 13356277955) (lf 15638257893) (lf 3473791)) (node (lf 7315234853) (lf 14027432133) (lf 9372022478413690945710) (lf 119860189937736)) (node (lf 93091568025196665124454420) (lf 14564368585) (lf 17114710206) (lf 93091568025196665124454420))))) (node (node (node (node (lf 1597603) (lf 828761849185206420) (lf 1008925627771322520) (lf 70927023611969)) (node (lf 50031738724379) (lf 12953559221) (lf 106390194929471083827036192) (lf 3408201)) (node (lf 1351717) (lf 14161633475) (lf 15638257865) (lf 102264782405656)) (node (lf 12685025453) (lf 15906611405) (lf 111225898279995991998988336) (lf 131954818023496))) (node (node (lf 13825851550) (lf 31339772813337) (lf 122610245066907) (lf 3178765)) (node (lf 12684861595) (lf 69823216705567) (lf 7181475939) (lf 3318163)) (node (lf 56628540137507) (lf 125908377247941) (lf 1071985919098699946) (lf 116560312827956)) (node (lf 11745452199) (lf 62127843418185) (lf 958515) (lf 123159932829786))) (node (node (lf 29139004497941) (lf 1581241) (lf 14832853205) (lf 3359007)) (node (lf 10805829783) (lf 140200551833775) (lf 1876069) (lf 3457383)) (node (lf 15637815461) (lf 99135754527527676485861384) (lf 15906676909) (lf 126456051843126)) (node (lf 16174686381) (lf 6107586579) (lf 7986798647) (lf 139653412798566))) (node (node (lf 1252017190694215698) (lf 855786745484361882) (lf 69825364451359) (lf 3506487)) (node (lf 106113677893785) (lf 106115557171377) (lf 108202919607636519910162470) (lf 3506547)) (node (lf 129205167038635) (lf 120410416439491) (lf 140203907735759) (lf 116561118134336)) (node (lf 12550856883) (lf 990910679573217476) (lf 15839494332) (lf 12550856883)))) (node (node (node (lf 17717329929) (lf 93694038668630720082395158) (lf 51133398278171) (lf 3195139)) (node (lf 120407060603027) (lf 12685058205) (lf 123710025179345) (lf 3375437)) (node (lf 1315106069726666786) (lf 55530236715075) (lf 15638241481) (lf 1245208)) (node (lf 15906349229) (lf 100949364644900102929465414) (lf 132507192107185) (lf 125358553464916))) (node (node (lf 3422724115) (lf 12416639157) (lf 990912328639266970) (lf 3211535)) (node (lf 14832378013) (lf 106115691405471) (lf 7181459523) (lf 3473761)) (node (lf 15503515811) (lf 1026937276964864197) (lf 62129722712109) (lf 125356405981236)) (node (lf 16040452263) (lf 132506252353743) (lf 811059) (lf 139652607492186))) (node (node (lf 117108525670547) (lf 34638576115755) (lf 15101305045) (lf 3309867)) (node (lf 12819095707) (lf 9371810785588751548574) (lf 107598678076771388835266596) (lf 3441003)) (node (lf 1044931881714614408) (lf 128107132035269) (lf 69826572574827) (lf 105565599039546)) (node (lf 3691421747) (lf 14698569923) (lf 15571026104) (lf 3691421747))) (node (node (lf 1253401) (lf 35738221977645) (lf 140202833862863) (lf 3440955)) (node (lf 1008911880453062808) (lf 869299194305052832) (lf 1071984270166769830) (lf 3187075)) (node (lf 1053937981860438178) (lf 1053955576194228418) (lf 140203773485263) (lf 125357211287616)) (node (lf 12550824083) (lf 990910679573102740) (lf 115457138711704186634747966) (lf 12550824083)))) (node (node (node (lf 1417373) (lf 105015777091751) (lf 50033349713947) (lf 3449251)) (node (lf 120409073868947) (lf 35738356244527) (lf 123709622460577) (lf 3391829)) (node (lf 125905692565667) (lf 55530505183301) (lf 109412288176133265261609034) (lf 126454038577176)) (node (lf 7449468971) (lf 13893198023) (lf 1085498367919587536) (lf 139652204838996))) (node (node (lf 10403111059) (lf 1515703) (lf 51133398294605) (lf 3227927)) (node (lf 1302559) (lf 140200686117047) (lf 15369789635) (lf 3375461)) (node (lf 100617059360931) (lf 1468216364308684866) (lf 16175177963) (lf 102266795671606)) (node (lf 62126769446957) (lf 1008921229322191048) (lf 1859763) (lf 131956428636256))) (node (node (lf 117110136316053) (lf 103916399648923) (lf 14832803997) (lf 3424565)) (node (lf 14966841503) (lf 1581121) (lf 1062977070778040484) (lf 3408241)) (node (lf 1400875) (lf 8560262142083443769480) (lf 61030076833871) (lf 119859250413626)) (node (lf 3959873587) (lf 102762089264516544363790356) (lf 8523833403) (lf 3959873587))) (node (node (lf 119307817394327) (lf 12953559227) (lf 1144037465621479630) (lf 3408193)) (node (lf 3422871587) (lf 5570617411) (lf 57731273498697) (lf 3383707)) (node (lf 3288703013) (lf 13758980293) (lf 8855513644349823500462) (lf 139650862661696)) (node (lf 93091568025198314593337380) (lf 48933972287513) (lf 115457101795695841518534718) (lf 93091568025198314593337380)))) (node (node (node (lf 148439304618014) (lf 855785096552431766) (lf 122610379350219) (lf 3383707)) (node (lf 1286173) (lf 35738356211743) (lf 1013431976446263456) (lf 3539285)) (node (lf 15369412773) (lf 125907840311491) (lf 1071986469458690250) (lf 100067638165556)) (node (lf 11879702699) (lf 16040714439) (lf 974965) (lf 1884262))) (node (node (lf 7748434236364146507923) (lf 12416622745) (lf 123709890977997) (lf 3162395)) (node (lf 6375596059) (lf 105015911309471) (lf 15504007331) (lf 3506533)) (node (lf 1035927981531652258) (lf 113263121064130) (lf 16175177957) (lf 1490998)) (node (lf 12953460911) (lf 6107603027) (lf 7852564533) (lf 131956697071716))) (node (node (lf 954862087519273109) (lf 855787295844221098) (lf 69825498701915) (lf 3359031)) (node (lf 35736342732825) (lf 96718788228421268288241696) (lf 1892455) (lf 3359091)) (node (lf 10994520702001000833058) (lf 58829979607107) (lf 132507192090799) (lf 128655343566906)) (node (lf 12282405043) (lf 119311307530437) (lf 15906611389) (lf 12282405043))) (node (node (lf 6789122479188201341064) (lf 12685107373) (lf 1843297) (lf 3547567)) (node (lf 15235063971) (lf 13624713411) (lf 15638257893) (lf 3506559)) (node (lf 11611234469) (lf 14832771277) (lf 1974385) (lf 123158724870216)) (node (lf 93091568025198314593222676) (lf 14564368537) (lf 17114579134) (lf 93091568025198314593222676))))))
set_option maxRecDepth 524288 in
private def p1835083 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x129c4064071844e01c235ec5c5118d138e25284e2807b13dc35e403b807600f233ec3d10cf921562e18854913f175c44f49178496245a488c4f5122124b628688368107092c04145318b7a14c2408c4bf102123ae1bb88ea925714342e741d98b5e076408684ca9253079c487492781c608ac16f49258026054c0aa80fb027d248e1d083930b3524862cc83950b391b763fd842885fb0bf427646d18dba1b42042c0110109147628e842e8caf1bb432b46cd8de61b32051c0a305d9247e0b3825e8c5b18b400f419d830605ba0cdc19d0336084248ec5ad0991246e2cc83810b351b6e36d86dd0d5d1846057801c8c1f183c00041b9837200543088650923309dc2f149178a2a10142e849158dea160a041c011080a020a256c5c7024e12b427249138aaa17b2460c50d0b9500f601e88c0922312942e1855109c9243e09a82188faf1f5c2f7890d85361ce2485c73f0b8a1e9200bc019002e1522484c3c9088e179444e82cf8852063c053861700390b3616780210599235e46b87d6920f115c22a801c911b114444649058032006c1484903840e080c058805c92030e041db46bd894a1af247fc1d7052a084247ec51311691b8637085b2900712ac40148fb8ad223e616185fc838307042b4859a917f0fcc1df88be91ef142426e48f5859217fa479c1d1039e1cda478c5c10b7e1e3a406c319101a132430c86e491df001400388e0860f10ac216830706dd23b625284a70f851bbe053842e8c5b1bbc31648eb85fe0dba432c3fd0ef9138e2718865099123a60588844905b07440fb434589ea0c641a2882d07a91a6637686988d771bb435d463b8dda18ea344c6ed0d1119a633f866891cf174c2f748e580760262471c5610bf523860f885ba91bf1b7436d48dd87560d1246dc29b0bdd18c6318801e8d631acc358467d800a025c33e425d8b720dac3f1825d0861236611982f091af160437ac6f50dee1b5246ac1e104c1234e2a684ab09c523460e781f6919f0a4c2fe48c1918216ea45dc5d31175233629484c891970fd4464c0e3090912061f983ab0901231e30282a110ce231610886fb0cc71bb433146c58dda1b12461c61b07a923060018005098922fe18c83d481ff03fc2dd48bd846e226245dc54f0bd922e61e88098916f216c26548b58482172a459c4410bc9218607188608cfb0dbc218461d8c3a19f2458c23103be080a457c3ab0b0122b621e83c107861f7a298c4a70a620c6c264460f8de2183a3f3c7e7003d22ae0e78212808f011c0fc48a984d60b7a313c6270029229e02583d890630c64264460d90621322305c60d0c15229602581f88d7b0c6426486bd07a9228e0ac815d08361064450c08701120d7c1ad87de913f181414d85f2913b0f24215489b8bca178c22b8844913304d40a94833851620ca44bc38106fa135244ac89508a215142f04895907617842f184531065224e30b836c912317ec2ff82bb101d223e1c3888d88a60072445c383065122263bd84010f35221e2b2859a910b1e7427a879e910321f42a285471101220e43e85430a8222063fb801d10ff0a2c2f2487d8bc2178c14487f7889a1fda43dc39b0722166a43cc2b70bfd0cee19d84e88ac715942b148778382166a43ac5d510cd1a2e36e868a90e7062c00e487189460494275486f84861732436c2430b9521ae25d84e890d315742fd48678b8a0a842f848658d821ada431c4b50b7521861d584868d2f1a5c37986aa90bf025c133485d850e179242dc8250d6d2166418881a90af0c9426a48458a82211242ac551094a138a41fc2ab107d214e2b985fa90a317b4354c8250d51213e0d68026909b14042e4484b84621732424c6550ced211e11e85cc8cab1bcc32a46b98de61ae2422c5430039210e28885c88cbf197c37b86748c7f1bbc31f43dd8a2a20a21ebc3d70b4a0f72317c01f011a18bc320c6f10c8121061b5842e907f079c10d483d8b66194c37b86de9077151c00e48398a0a20de12385ca906b2094329465d8c3a1972419c28900391a761ed861b8c361a72418c3db0d7b1af436e869a905f1a74359865a905b1a1c415c6f30d2d20a612085ce904f186432c48258dee1bd2335c3fb0b911936375864c83ff08cc2e541f583ea169c0ff461f8c3e19aa411c5390bc520861fe85c8903f08f42e5481d877e0f6a360c6f70d81206e2de83190999206625284ca85070a0c00e480d8bb20efc2d9461786f22032038c1cf0dea1bec30f86170ca619d433181f905be01c4109481789b2135c1c28328901f0e7c40748158aea0e7c0134813894e14ac28c4811825e141427645638ac6009a365c6f70d95203e0d88026901b0dec2f0480b8b72095c215480982c2098a403c2c50586009a402c5670bf5200e10884e50cca1b1e36e86c69003049c09487d58faa00023ffc0970855186630c86bc8ffb11d423980268fbb000408587dc8ff70f443fcc3cf00111fde225801c8feb0a043ec47f3850209fc00e47f183da1fbe0f780088fdb02443ec47eb86ca00723f4c56f004d1f9e3178629802a184630886288fcb1534272460b8c1600023f1c4c106d614923f0c04d0fbf00043eec0150c161bbc31347db8dee197a3ecc53d0a7600723e8c5b70fa11f5e2e282a30bdd1dfe18c877e8fab007c30786f10c5d1f4e317801e8fa304d427647cf8226081a1f5c05707d5) (q (ReplayFast.packedGroup 6 0x282e2e188e684f705ac2924207840e080c0588a0a84f309e413d801c941b078c25c82070406135c26c80b1070a282e0c7801c906314ac4184a09870e02d400e495b878a256a503ca0308a622344228a0584fe178a501c5e50bc20a044224a018fb20a3c2f249ff857617fa4fec575057217f249cc5d91271270e1e489c3113900e601c86b293f7073c112821093f3038421e848493ef16e410c821d01a601a221dc0b100b507d60db87e683a7012c07181d303ea01d421d8623001d27d61c2832a93e70ddc1b649f1830e072a4f7c0a7013127b6146890693d705fc0b649e9850e02bc2f247dd815e03aa18dc0a901350c4e120820483f70c6c18987dc83a704240e981fa8a23144413749e78a2617422c6c58d093909be20085c883eb09bc08581f493cb068417849e383660b724f0c0e300e5075613781b50ded066628281d4832706640c940f781ee03c40fb419383260b720bbc26f03ee05dc16e49df83620b4a484c5c104e22422454c225052a22a24eec5050b9d276e2ec84ab0c8d276628685c892d30fdc4b442a98b8a0aa4032821285330f241f640dd853203724ebc1b50336160a4eac46b0bfd274e31480c10fa52576150821091b7175c46d464981ae0344131410d92ba192408649d182a205540d081ca939f092c2e649cd8d2e12124e5c503067d272615885fe938f14542e749c586360c4c3ef49c3873210ba4cec99d05bd03be07780e9092203242ff49c1851a0a3c00e48738bc6178426b80b510e526f613f8281137926fe33485b2937b241c00e83850bc126ee37184470bca178413f8281070a00721dac3b509410656130818104cd057e0ca80f502bd235646a8265035206724dcc11f09ad26de35c86d6869f113c2f085e5031e0d3c00e83810932128417489b5819603a21a7c0ad01620d3a4d9c2c104bd26c62de8319077e26864d084c8935f02c400e47dd82121f724b0c4bb12c126b61188218905f07e441783d8935712f44d4c4bf0011075609a823702a1010e02181d503f11f9625587e4934f0efc20d48a58c36191a1c9c22b11490d3e22783ef0942126c1c9837d0b920d3c1dc49a5831e0a424d1c6ef08a6179244ac89508a621fa498c3fb0b99107649884530839268630c86149077151441d441d92621bbc144888c811312ac3474087883a10640448087086e1f7a4cfc2ff06ee0caa4c5c29b1315267630e86b480cf00ac033499b8792111c1f442a784560a9a351c4050d45266614d85f0932f0f34004498f931e10a24cac3d103d616ea4c9c29b132309ac493452d874e14b42c0403f81a200fa4c7c0d1085d2636052803300b525ce336867684db14e42f3404783a209b402342a783a225ca152c2a7054a1f4a4a7c1d7129d262e07182de931302f4018808c930f08cc2e6498587fe1c3a4c1c3c3008a0f62363c6c70c292606253873292ff1cd42a8873092fb012403a497b8bca178c2a387f6887710ec453897987820f0c3074977896a135a4bac9670fb221f24b9c26b109125c63bb82950e9918de109819b0c6e019a4b7c7a30a9e1e824b6c5510ee125ae25387a092d30c641eb4967889a21fa4b2c405127d21260258927109207e206ec26b01ba0b7a484c04d03f10ea629983a90b010b3e2f285e1059e10aa377c7d90bc51b8e22385e50bc2063c1e489090dc614e42a2801d014e02c421783ed073223aa371c4470bca17840c783c912121bbc058801d0c2e10bc01986e28ddf063c1e4844707d20fb41fe83850656007417f86ee92c70c6439249618ab613a24afc6710e0110ee21e843b0c5125761e083c30c15229e1fa88a692b70f1c30949598bc6179422b87d8895f12bc1e2868e912714e444989070bc1255e3e483ab0f09224e2a384b50bc6062c0c084db0a421494190839b112521462a888510901255625a85390bc2178c26a838312a702d422c49518c3a1c024a7c2a30425253625585550d1e252e37c85ec92930e7c19f4947896613f42744945896613524a1c3ff128308e42e6492f87fe24ba49fc5030b9124f6498845708aa1f6441985e29277074434749398cfe1b2c4518518926f140c49ac2390b9524ce2eb85dd0f5d24c62f085e505161f6231bc6370c6124be12485cc921b1b4c342c68f0df100060008684918f175c2ea875690ab1e943cd880d88be1e62372c1d704211b8637286e086af0e4c1ce83568def0ea41d287e68de7016414282048de3032c07546ed864e136a375c13909e11ba637086e50da6170c3a346e785360a8c39c46e58be21b4c48646e381a20262370c74f10ce1cda36fc4a709911b4e2e282a30be111ee1d0857b004211f223bc47b004611da359c0d500d11a9e25e84e88d47140c2e746a183d207ac004465f8cbe0b720ecc1cf03b11a462de880c807b16f401e467389ea2152000c67300011a0e3538682803f1b4c00f46138dd6184a325c6eb0c9518de37586368c4b1bac312468d8de21a32319c6ed0c651a3e37986e08d031bcc351466d8de619b2315c6f70c55030e37b80c28cff1bdc35046718cfe19c231ec67f0c790bee35982fa8b671ba42d946478dce16ca319c6e30b6518ae36f85b28c2b1b942d9438f8d220e3a1bac68f06e90bee34082fa8187191c061401f8c66007a00ac62b0029000630a80008c27184c00041d98b4e0762451c5db11450d162de8344901b) (ReplayFast.packedGroup 6 0x1fbe3f785ba84b309642924aa583da2a9256cc2bf0bd92b5e3a482a10ee52b5604a8266922b22ec2a7891495a7073c3944a5b94b61d2a568c77105421d1a552c16b04cd044e0f084bf022604bc5524acf812a11b42164aa5954a009a566c3c9014a0fa2556c77b155a1e2a4b8c2090406090c02e48e58b7210bc4c788e48dd7175c4cc86eb0bd904de1e8813692db00dc004476392e21d8a062c46d085a031424e46eb92da1dd228fc0a711c9088614a8768826f009c09b800882f716240bd85808147029c05141378b7204dc1104235804e1bac00441118a3e06ac292410582220412098c0210af501a601381310432088411a8068948b06fc1754a4388da2912261c74f05421cda0b2c4c302ca1492027c04f0011029621480a5085d03464798a42814b03440524acb8ebe0a6c3b940a98a1a02a2564cac9057f0afc2a8854f0f852b262f786fd11be16243d142bf8f8a15543e440a98bc2111c05442bd857e0af40134ac78fe216ea562c1e70b752b0e0b3852492d725ac3ce47b78406082c0f2805c8eef1ddc56087b70c0a1db2560c6030c0e1dd23bbc7b90f9a18243bb44438886007216ac02305a92afe0d885fa845b077c1164abd8d4216ea16ac02505a92aee2f189c111c102a62f083830a2a0cba04cc0a9019e02624dbc3d1136d0ca61bb82ff06512ae63ae85510ec12ade0e8826b04a52ad601282ca956715542fb4ab1933e10a2028c051001101a601b8068955f174c3d04aad87e61e6a555caab0bae174c3af4aab8ec6176c3e540a580660292554c021004a11f254fca9f0e9a171c3e34aa7867e1baa552c16902092a8e162802694e729cc2f74aa1836206a42904a9f8b8617143a34a9d81ae033c21640a5814a026254dc7610eea1cd43db82a70e350a0e3c984ab0f2108b6141822d04052a6654887a494df09045374a9789921e7254ac24104052a4e25f85ba9523170c3cf4a8f91da1ef425587ba951b1e6c3c583f50e1d2a2e39f85c70f3d293e140801c86fb0d341be832884f309e4527406d819a00dc0364a8986fa0e0c25046c789561b1a298c3190d7220ac29887e19036260c1eb87e107a9270e14685430bc518362de860c91d70f244e188eb085d2a1e1768208950b111c1e4897b0bc214e441d80a70162270c21788eb07d92a0e1ea8a81877e1e6253fc4b309fe205e08a881694fb0a2c41d4a3b886a229a4bec5690bf91f4616480268a0f141c19c87d0861b11bc2fd4087861a021a130c2ab04c10ad61dc84a081bf037c4be42b3856a0acc013436b86d605b2308c62d0c42003a300c0b300b9072e0a98151030a072a270c56f0c0108be0ef822f147504ae0cb80f509c204aa176c1e503c60022142c24705d60bb40e2861085070a1414147eb885610a404887ea94f70f44004491f84fe247a53cc51507fa08dc2e749b5894226d424c47578bb617643ab4a7793ee04b400444d19076134405883ee90870ff442141818bc627b42f04171830205c253ac11509b129ce3d185510f3d29c629587a094df044c1014a6d8bca17842a089c0929313ac4a484ec94d7060c2f146ed8aea17f21f0c3e1051a0a3c37643e18b72082413a83e11076179a13ac5b900b20822139c27504e60072534c5e50bc20a0441d4a6786b61f9a376c5b5003a20ec3764a6584fe241a531c09b003a033c13f816304bd0c6e132825f019e0c6a530c25f04c2059c048801c8a4714dc29144458892111400e40438456010a52fc9c10bc606341044a5d8bfa283c1104a5b8f9a0a843ba4a598936127c1bf83b894af063c0c6820a843b0a0413f8255003a1fdc1b2842c81a7087427680d309d505b6292851f035605b252ac44b089a27043774a01940217824f3c24713cd00fe2db85b501aa00fa1b6c39706060db2529c50509d529462ba8600815702ac0744a4f812209924ebc2c9058e009a0ecc627002a18b432581d913ad02161258084949b0ee424c4a4b88ea009a271c31909c529261ce847c948f1a3c37c85f6948b11a401344e389ee138a521c72103ae1c7a520c37906dd237627d831907e6237251fc4f709ea1e1a3f0c3c102121f8251ec5d90d8f1b1c46949cd87ea038c4e688a6947704c410c49e1809608ac4f04a37858e28da51cc56f0bf528de2b885fc946b06c42bb40d381a6203a519c01102a5283e0d78026810f1774043432b8b7a0caa4a6c5c31299021e1df8086865713ec195494d8ba6253248ec5bd1239262e303898a854f170415347d78bae1f5a505c4a7141d26662eb899892bb17144ae49938c0e264a453c5c1114d12be2ec84ae9063129c41849eb8aaa282a4c1c5c113051bae25f86ea8da7175c369427b898609ea4d9c1e7136503f607e89ea86770cec0134a3184ee1792468c22511a10bf617e8328945f07b42dd4a2d83ce0b0410c405b8006016a515c04b044e07e2514c27d0bcd289e020820a923b20ac35c891c944b04b410c4651853e0b7a0ddc6510375247648e83d4895312a407884ca9447001402d4a21894a13924d6c1df135921d6303845f10e9287e29b85e0847308e42e741f5836a07d250ec4fd0b95286e1e785ba8fff0f443ff4a19812e099202fc40507fa017a418c5bd09f620c24dbc097085d0cae1d583190b0226dc264430186020caa50bc05707d128562898a13846e172a508c27d03c2097a507c52b0a2d))) (q (q (ReplayFast.packedGroup 6 0x5ce00685ca820b0dfc2ce400d8dc6143400640f18f46026639487550f161e6c3b48b150e1d00360788a9d001a110445985e1031e164c0628291160e029c28d400d953a03c42fd85ff03620a4c2a584f30a2a144c0e2809901a22c5c16580b7019e146c219844d0fee1bbc394879f0f462bac4788269001a088c125878b0f361da4424870e801b23c42e6840700de1e743aa826902e62a2c55684a50f161e6c3b481050b561dec39f831906560eac413853302121f844bc868700190416252877b0e7e0c6419583ab044a0f54299834516221a7c19a865d0fcd026628985fb013217842f28905031e2c042a440998bfe0b2428985fb0362112c3fb8523146a2a6c1cd8099086216d42dc81050ff5148e0d887e8838b144c0788515155a2a742ff85fb0a9613cc43c887d048e25d415d80d1151614a42e68a8f146a101c1cd8a5b0a4610cc3fb85df153605cc0e2818d01320bcc218807d077a052c092872911e214c43ae87910f761e0c3e183190bb608b2298c4e50d8614c434785db0f7a1e4c01e87848a3717ec2f0851b08592c7639186090e592c6e397852b0e652a6e01d8ae48f2b2a6c3ca4b158c120a9a572c00507a22c342184a9d81e217fc2fd89c311d628d41cd8a5b0896295c4e0807b11622c5a52dc5ff0bc2005c54e4a5788961fdc4e0818d0bc5226e05380ad060e10b41c8849c81e3143407847d795ca1ca21a8c97b025a2702078c0f10fae110445985e10b26063c06289050522152405380ad085a12741b4835107710316459844112ce20cc30b8381018a226a4a0c7770f2a296c54d42d585e60b54064884e8f6f2a7c3db48d192a2264a3ebc79d0a2a2c6c07887d70f3d206e301857f10fa25d42948a8f057e0caa3ebca990afe13cc3dbc7d70eee1e94266c4a5040e2ab42a887690f161e6c39487b70ef614d429983190eaa175c46d86fb0df21aec26647d78afe21f44ba8529162a1e943dbc78b0f6e180c3cd47b7894a1dec195879a8f2f10144a0422d914a0f52103c5bf0b7a1c9a078c4f302fa081c58e85150f3e270c0f9807b01e1081e103879e82fb110445985e113820dec1c080c50a4503c63ce877701e101ee120887d10ba1edc11687f710de01ec52b40f1953e1e943aa8551094a175c3eb86fb0d8a1e2c272877b0b7a1aec18c881b0e7e13240be80f103ae04343194207848214544e18207163a23ac3cb8441144e23441674797962a2a3c54c879d0eee1e8429587970ed21d5446d86fb0d761e2c3dcc8310ef51e5e3c4879706561ee254eca9d113500d60c68a57006a080a58ec9c30f45081e0ef823110fa21741c38207031a1fda4e1c9c30fee29b201ac03500b9197e32f89fa9637144c3d14b198f7e15443e04131804604c258bc5ff0bf62ad451a4b15857e15343e54b138bfe17ec535ca370ade1f424c1c3d1079e260a513c4031281216618c8205039a18ac35b86951036289c1ed4205863208141018041020e21622aac0fb001110862aa87a482e30f2422382ce825b151422585e0820b04b4082817114d505963fb84210a7a0592588c1b502520b7451086c10ce92c3e36586d4822f151c08b84da961b0e6c1b74b0b8f6a038c38c4b09800e12dc4704b07888217ec3f18b0907a222cc2ff89ef160e28d2584c441059d2c1e1cd842c960b1e743d18a0b16071e7c2a687a2956b008c55a4b018bc21f6428d842d014e179253bc7430e7a1c7c453870486170e7c1cd830a8fc7008c010857682ff05fc3f149838232002248ec5ff117306c43e8452380320e1c44d441f8352148c20f8a1e8eb7176c45c475183ae1a3a298c75b0e421d7c3a885310ea50e1616385fc848b091417840a5888e0f242f285e104fa27041c2837b014a0a62000c001066d07ee1fa822b0d7220ac32a891d1032229c4c181fb0b622422530c7d9089a29563fa85e4949f059c50c494b8fee0714175493b8bae252c28ec5d7127508ee096814a845b08ec143844b0fee046c0e28a61045a080c0f1813f035a0baa13cc0910a3a09e23dbc23b050e111c3fb844d02361eda475ca551401111652b844491a30f3c1e88a768fcf24243f344cd8fc213322c9c593149e2112413c4cd104e234245cc1d10c55226e21488b908590bbe223889b143e178442288e9014e23ac14c42ad84e60ab41774a618476046c0a548ad83de16ea3f0c1d102121f84456868e92270f241f346238ba6244a006c623001928963aa81d10e511a360f48a2486c31a341b047e186321ae441587e0944f041c513436b800e13041b5400d801a0d1a527c0ad093909e60f082790039247e530891f149d2bfe4e085e68fd71fdc3f54afd95fa04843fb826c95fb062c29c84b5023227041b2816c92af1f243da89570b01262636886fc80a7014c10543eb87920faa320c64113111a3634682a484c3079c130489d888a2272185c30b00112bee239880486cf096c1b3843095f309fc3fb4a1983de286257bc3cf085610a4048836300390d4624e83510935110e21f844295eb0d9c0134af3879e009c04a843095e30eac3bd4aef8dce1d8a211c5b908460652576c7a315d71e6c574c6090ed12b9e47887270b7a1cba572c5c10f15202613f8808952f2a3c54b4ae3874215e254bc6bb152d2b8654c8ad895bf14ac253854f06552b762f88adb1176296a56dc77310ce1d222aac5550f41) (ReplayFast.packedGroup 6 0xa242e6879d110a14a40a4837b080a01f4472877b0632052c4d08123077a03fa065c47508e6259c3788027057217f40d2824705e100ee217803b13dd0056006845b002a2a64545847308ea1d543c5879b0ed2009c163897d0f4618240e38554802b1d540c88aed001a06443c585c103a2116c0f984c90a9a032c556877b0f461e943cd876909f20eac2a886e70bae1bac1bf83b704d60a6c28686fb0dfa1bfc1e0816d0cae1b1446f86b10f42252c272852d02f627e424382d901ee0052065c405002214541ab847d01aa032c041437f86fe1baa2a6c1f30af9132600681910f16116c23984750c961e8c3b481c78b56009c3cd879d110a071c39f8a370f2e1e84195877a838f09ac013879b0b82092c48b8aad0ef60eac18c8827020e0cac3d085710bfa213c0d1814b00160d1c343868b0d721abc26481c709010cae2a6832a8c9706440f987a30ed2026414a85550e7d182e11587048b57092c4604555846e0b6c20fc4070b990b6e28a8a12832306443aa41c7886606ee29485e08323071c28d81fd001a07443c5847308ea0d542bf81f30f361da4013870f04d606442b4897d0456038c1c98293058e107c32986550e7e1d6c3d087db0c3e19dc2d589fb04a20b6c093815912f206ea0e3c00d08b615540fe81d103e60d5450a85310a260cb455581c70f4a179437482690e0218743db4555801a1e2c0fe847508e61da40e8826b0f36009c38788490ad2233a1aac50906aa17220fec5130aa9043e002800703e101162e08a2a802b170431380150c16192c022810f03f901362e0804d087a0f6229ac535021620620e9c5c103a5224e2f5893490931704424409d800602721b6ca85112506a62b585fb08d612ec23785fd01ae213c27880270352149c550837b06d9074e11581d292972a44564427984f200724a0c5eb15b924d654c8a72922712ac51e48498456212232fc2250cbd209e2df882691af17ac570409d94c602721a7c3fb069d23562eb88d690f7175c43d44e38b7a138a439c01b14bd177e0f088d4872717041c94137879e04da268c5df09a11e560038a7e8ebb0fd44f0462391262552299c5c30c45078e0f18a6e8a3f0efc51d44cd8b8a253a1c8c2d70eb9045e25c811685ff111c48942d5873a0cfa12bc2570a3d05f617f89f28293063c50440f18a7225da006c00d02920b540788975088205f445985e1120a1f6405380ad0b9210b424e840106d20ee2078c14905aa25d40788873072200340b688eb0eee2a643ca43b7947e13320b6c4b50a7205b21c8c39111d60b521c8c00d0a6621cc07882d512ea05243bb8391076e1d521c8c3910ec1226e25a853915fa135a3e1c7bb0f221ecc3e287c306561e0a445c32b0ef521ee14d88db12be2ada439c0f10f491ede3b4879b0e7e1c3c114898a8f2b1e8c373c79f110a13343ce45d18eda1dcc19587648afb1e941c883b78ed20a6c04c43918eea0d4e14d879485ab00340628a1305a90316220817d116617840c780c5120a226c14842d581e2052400682d50b960e44440835104960d4a1c8c00d0b9617842f2818f02921524123824112090b560788149001a112c22687f705aa22044bd83511076062c43984dd096e1724445840506a50b560a480f1001a0b5443689170f461e7c3ce8a3f0f6d0b5600688b501e200341c887f710fa06240c6844b1066091c4a582d502990ebe30187a2872303c40a48352865714ac195435392821d545778098829303c4006814906a62854196437d8c0e27321a9c4b513ed0cb650f8441065a14cc50f85370bc61fdc4e18ae701a2110419681871532062c13488830eaa2bbc2cc854b0b3a0d4c111851b0f161ca43d285d70dcd0d4e2e8835302a9052644189c30292110445985e1120a211405680a7093a0ebc183435592f614fc4fb85e1096e1fdc0c5818711ee0df42ce4149942a00342aa8148865b112c22687f7108a178c0c382cf8b3a24841db4149938603440788aab110600343aa8aef029225ec29f85e10fee17240c3818b080e16741a688f68293220c4e181490a36071e0e3878a8293178416785e5108a15041e780a70b961724196842d060e101c43d8397072205241aa41c795ce2a7c22687f7108a071c2f18599124209a40c5854b0afa06bc0a682230e521b9e3d285ef0df6195c0fc804b0e1d14c637387a48a371da43d286070f3503c600685cb0a6203c4475823d04622c5a078c51b162617fc28d800d126a21e42988293160e03c228dc00d0a62172c2fd85ff03620a4c4eb89750596033c28d8441049603c2506cb1d0e69275e00685310b96091c58b45318bfe2bec4eb8883138621a400685cb0bf617fc0d880d10596033c29885b5077a27dc12587550eb72a2c573878b0e521da4547826b0f421c3c3ad8653072527de096853f10e514c657d8869059e10c4298844b089a2a6c1b78845000e0c2455d490386f613523f4c1191419021620280848fcf075c39f4239880608e23f0c40303891d7629182290e0505b626a84d70652047408a816c8b27044407e85248aab092c2e54533880a0712298c42b08620de41b78ae51611125e11885ca82a717442018401002607240a9815501f604fc0d781ad0b36125c1784523844a089c384451d894a1e721bfc51d0df10d160ef83d1079e27dc2aa8902838b092c2e74173848e05ca082c3870209)) (q (ReplayFast.packedGroup 6 0xddc481400d800213f4259879504621ffc0048af70a8e098a000c001019611ac1da800c82f70e44305407b8a2a092c519403b8a261f82000c0cb00f600ec065817b000107ee064849e838b277c0fd82d2821b073c342403b821a032c01d8000821b00040658401038900ee20084410bca0a043f983b1136900e60f7885e8003032c01c8255000200ec0868728855f123c2e442558196281c01c41fb8346166a0decad30e7d05863ff816902c22bdc0044039819600e403dc00100f600ea01cc0cb077611a4236803903f6123421f8443004e06f415641fb946200e2034c247148900e606584410776116c0e987a5007207ec54c879d04aa1bec03482ae84ab1e2c35d87a10f721e8a09bc403139d00e61dd80cb0bca178451387f306f600e2034c7a30c0a1da201cc1e7019611b42348039085e0954034403980720af409b41fb83f617921ddc3b5019501160e78044831b13640c684d4876f092c49543b5888222cc15a8a3105021fcc1c08617093a1264567840301d10e9625c8a2e87471d643c6876d0e261cb41358392871708dc460437f886229042154371951e1f0a1b0c4290746112c1dd4357951e1d243a287470e861d2c195873a86ab1dd42e8876e86a32c6c39a431f844a22aa159c11d09b90abe1aa8ad106aa14cc56b426389aa179c18f87f2846311343fb883b023a135a0e9ca610569054e1318ac28197032c0a981d302a608c413cc513106d08c6159879d0f4a1e6c3c5815301961e8c43e82771462206c22587f70ef606241238285122e0bcc15787dc840723142f741e3914a229a0e9c2b104ee28c4225828482a7032c0e981e302a6080c475836084330b64013420386a2074a0f1c79f03c61e8425584210f4a146c54c87690f16032c0e981e1138609f41a887a30f3a221429585bd04061cfc1508a9513d6041c45b42038a5609f42e984ab03c208c4101810709961adc365835710260a4c0ab8a1083c7074c06581e30432130400483d104f10d860f0827d0bc6179400b87f714ae060c50c897086af209415f88e70f410d5615f85f484f309f413c8a4f001109e63fb8a290a7609e20f1c27d03c508660f085bb043229ea1a2c4db0152135a131c42504c5074e0e982b38566032a196c02708ea17fa0b7c19502dd0bde13886f6853b0a740da82e085d30eac0fa858885b311d416285fe856725ec0fdc12d0fe5074e3ce872901960ad4530852905661da43cd878b151e2b9c3cf87a30f4213d4304832b16061dec28a82db122e172c39f870f151a088c07181d30cf21ab436c85830b0206dc0da83a503f610cc21e85e50dee09a432841fb81c6012c0fd84850c721d7403a80c10c21074e34c863b0cae074a15ac5e115f2178a0e2c51503890ace06582899406112c22687f3108a178a10cc4c11435054e47d8afb149623ec55185fe821b00342368469021a08f44c381df0566086424889e5004d043611e851302a500ee3aa872906a21e7c394800d08d62a6422d878b138611042f08a010a522aac3d282bf007614c42fb87690f3a1e8c3d0873f0df618142de84f503ae1aec362894d122a206425681b7021900ee22085e51382185c500800d08da08c45138345007508be2eb81d7121904fe0aa8151034204fa065c001019601ee03d872881971e7c06584ab094a0004394879d0a1a226c3d040cb81961e7a042c47308ea0212065c0010f16032c576822e85071da4124c6090f4508be394879b0f4623ac1a887a10f3a0cac3bd81c7848214542e54191804e0b1c11740cb91fa1ca2042c027058e25f2000c00d00020214065875481ef110429c85e08197032c07b417b8802091c4e340f78b5e11ac54c846908b607cc22088b30bc209a40c78905052202b40e380f70f8a1e443e387710c0a1bac37d865707261c5c2018917056903de2d784a50956064407b817a838f0d5450f8a8e81ef03fc07b81c703d714e43d041c796321dbc3df889f0df6195c48b807c83230a0c29c878e81ff1f0429c87ca810b1e7c3aa800d000211ac54c846908b610240e884410bc217942948085110225d4441883311e22aac1b883810f1603fc3d2877b0f461e7444284210f4220c418c84e30d6e268417b8335104a1b2c2fb8361160903fe20084a105d21732042c4410bc217940c7826903e6241414880ad016203fc3c5808502f70ee4250840303a21e943b487a30e1e15441c98835113d02163c581d10f4a1e8c3b48551113e1bec042865707261c3a07fc4410bca07cc2f0818f052202b42948a9906aa14dc4788aab0f1603dc3d287690ef61e74210829b063213dc2fb8a970df503de20083b480fb1dbc1c9871480030034000879f00fa2aa425584a5094603dc23d879d0f42143429c80f101fa148207bc07d06aa2a3c50a85130659032e4408975151d01f623a847309561294251879d0f42009c29c8571154217f203bc59b12021662000c0010f3d005648b87828003003422d8015110601dc54c87550f4a1e2c3cd87a30bae154430185c10bda24ec37d86fd07860f0435d86c511be220443e879d110a14a440d89110ce61604254838b000101de239847500fa2a2c11982b7130e009c2fe8a0f034a086410f82f103d601dc359407d8eaa220c23984750f1617040f981d1019609243d18027057217f450781a50ae20bc417587a101ce176c440887d1066) (ReplayFast.packedGroup 6 0x10c216cc50f14e90b561cb830306fd0a661e4842b131a0a62165c013029d0ae641d801d0bce062c26b42b5802e269212ec9bd0bc9024e049837e826715d409984eb04ba13ba156c4b306420e943f7403980721b8a10cc1c30bf617f423a82cb035a086408040e181c20b7a144c5050b9109ce18186a684df2c3c50542638aea17ea12ec4bd067d025625e85ba8073025401c81390ff9086627784bd05a9025601c80950386086212dc5050b95074e01382c70dd9072e0f48a9282e304d40e5408587fe0eda02bc3ff0792285c02b8243088a0ffc12183eb0152173a034c3fd07b900e637181d3007211cc0b84039807201a42bb8a4b0bf501a601c80690fa202142ff40698072086401c80690792087447e832d046b0b2c2fc80cf08620dfc00280070612238210ec5fb0bfa11d41654039807217f416186e28073073401c41ef93760bfa0e6c3ff139d00e60d581b1007202961e48447014a17944dd843b07d900e601c86e2838b0ff40b9c5150b9101a60b98069038711cc42941bf93fa06f60cf802682e701a423989c902e5069e285882080d3067c49782471262009c12382b900d206fc2ff82f1015a1bc20cfc47513fd054e19f831c81a704d411b80d3121d04f612a83030639044e00682d9022501f603e872e8227003408984730002009c09cc57511f1044e000800d012a025e4298026812b0b0c528406d90a6201a006c001001a01b425e84bf0976025c04a80d70271025e089809702a60004280800d08fa0e741d0813509dd044e04b800102a6140403684bd001a11a41378a43067e159409e84ee812f054c13c81130002025c03641138002054c280800d033e044c521419f800200340a98501055e11a40e281a7004e00e40cf8886834f00044d5806c82a703b40a9416f8a0a000204bc9ab012e12ec25f85b7001a2aa40b741958cc60c7a0b7c2d302dd054e000850502a505a630b89b682a700340b48a49000201b425d84bf097a16dc0068153004a0e8400484ef012e05bc0e682d282d3000403684bb097e12f4006846904de0cfc0a9c153109e0654277415382a6009c2778009034e00e20a9cae3035600e4004413980420872089c5650386221c48d8493055903b641c800080db000441c8289001a00040f780ed00da001c0f68a93084e05a401080d7154a15e409c89cb02a501b607687f9000203b40f7800d046a025406b800902261414036411382262102036cac5001a07bc11a890b08da1ddc00080ed0012116c0de833106720c0c4c7823108961fcc32481570f4a2abc4a0879d0df61be434486cd0f4601b42a7881280db01b43c94235801a03b42dd800908fa110445987f304ae0d8c2174169804e05a413381010362140c553421d8fe205be0b78266834b06940d084ea83df0034000839d0742141427441cd842e172a0cec96f0f4901f63c7825900f905ae2e48401060d01ee1398284801b0ed4144807b001a16d400084bf097a002404b84310ffe0de425d80250fe628640ce82b4801b01ec000800d0a0a080c0004167894e153c0b2416382c60992006c00d00f61fec07685bb06ce00220b0c8310f41040618e884f101e13aa03dc00102ce003400080ed00f6001c0f68a9302c206540b58503067e08d42788095020209943f9844b0c2e10b20b5c00d000201ec0f68a9302c206540b584ea832b06c42bc416b80020034097807a82cb174c28b898911cd05860f6821d02ca05ac2f387ed04c901ee076850500f503b61e888ac80f700241e785bb00f6096c226843104ba0c0c0de400d85120032048c3d501070c643bd407b885210ac04a8263063901b63da87c9073e1ef2006c0011072000400685b7097a12fc00480970ffe06543fb400d86ee000403d802500460034281833b0ada152c048812504aa11343fb80ed08460f042dd843100da07340f080830f4a242c3bb87a10ba61cfc3b4839102c1003603d800d06ee0004012802308961fdc19784230b7607b40f787f106160cf457a836086ef01ec1bb802500460f3c57a842886ef000403d87ff001214141014323839e1cfa12cc72f039e1d12101c12f012106f627684e9035e15e20b3c4bb02ce112c33e89aa82cf00043ff89aa82c30a84101413989d604e40808ad5004d054e278823502022b5203dc00107620ddc000850500f61fdc21185bb02261fc419c83bb09da04cc579411388961fcc3fb844d0fb2059c0a9407b80020f041bb85050eee1ffc12c83230b720f3c004812f09d615e40108161034a044c12f807b04d21da40de878b0f361cfc3d287290e1e0a8442443238b7610a421583230fe109661e185b9123e14ec1b285e704b210b21e1c5bb0fd6202c29e85e6878308dc494437780020ddc1d8c4bb135619f422587fe86ef0004282800d06ee11343fb84230b7607b40f7800904ba0ec41ddc7f70606109427488090af10ec600085050eee2bcc09984eb0a960ec21aac7670ede1dcc253835487631e8c3ce878b0f361e84253888a873f23743c2425d8fb209721bbc5050ffe0c1c1e7842908560c8e1818095063b13b450784e8860f0cfc408800884c70c0c004400d800213f4259800d012209542598231025e1b7212ac39b072e13a2048c4eb073e13b2006c001001a074c27e84b301221fdc0c68423063a2b1a048c255012220ec26a85e706461fca12ac42d060e)))) (q (q (q (ReplayFast.packedGroup 6 0x1e72039c5c115160d9c34a869b0d3e186c36087db0c32237c32e81e1035a092c48b85ab0b961da43ce84f30c120ea41ab8371039e089418f853505e224244e9404d8b8201bc1fa804d0a2a172c111804b114e081c34f882b0c36038c31e861d0d56078403986090182249c24482e104e20752026c04d0d3e20ac30d863d0c3a1aac06f85c103c206b40bc879a835b1c443828717035a1c620bcc20702f61d7407180ff0c12030439d82e1124e122414e817905ed081e2e087710ed61ce43b985c70956073c2ec81e283c31eb43a587c50f9206b60e785c713b503fe30481e081bf1cd4381872d141a1c8c0f08724809b29dc02687310e6a1c0c396872b141a1c8c39287330b8e13e41d5846107220f7435686af0c761b1446f88d3035a037c024834307ad01362e080ff039e229c02687090e221c2c38d87170e32118430485c709f2022436b81ac83c30eac1ee40ff8b820f641ea804b05d216ac389401582261e643cd811312320e1c13b8285056221543c580ff022610cc019883912320e1c13b828505260ac41558a9f048e116405782f30392005421886fb0f4a0efc54f85d503c20afc2fb8603040e12944bf874b039e078a218c6990a3e1ca207fc78b077e044c2198033107224641c38277050a0a4c15882ab153e091c22c80af05e6072400a80ff0e361c0c382871d0aa2180c0e785c10baa117c2f9894d0df61c643198823094a1c5207fc78b022610cc019883912320e1c13b828505260ac41558a9f048e116405782f30392005448b885501fe1bec21842bf8baa17dc58c8823057d10c63d287a30c06078207fca9f0066044c39f84430e520efc48c81cf0b8218cc2ea85d9086203fa221c4a509561e7441187a0802b1ecc3d487310f8e1f1422f85d50c0617c437d86ff0d321ac428f8481002a1c5a21fc6db0b0d10f60a382f2806b005c01a85488877144c1ff8a15124910c63d78435077e1e241f9803d0a5224620cdc19b0ab218c2216c5d70bba1e9401c8798834717ac28d83670bd621543ce88f1118e23cc0f986e10df61c04319861d0ed2129419c879f072214140d144298fce1d521d2c3a50931109e22785e4884b009c2378a3888470cb441d84530502179217ec4d709aa05041f1838305f90c6e11b8748862705cc20e89a304d20cc447984210cb6186c32c8619009616fc23f8313063622242e4431392d20c4c21984fb143e1e8a210c393008a1ce218dc4f30ef60c4e18c896907ee10cc1ed85e10b5a23320b9c40102e509f655a85fd074217fa0f0c5c3084217c42ea85510f5900ce13e85e500660c4c01c80b3888e0032019c27d0bc617941c381e1000602cc377801d0bbe00cc439431384fa178c2f2838703c20c6c0c1801d016702cc18944218bea16a42f9440989021dea1f5c69709010c164a4830509d90f7607183f909110f0e22f899887831e04295878481131764044433186620cb21ddc7d90bcd0cc63fa8330876f143429c832d02d9087e15b821e876b21740b7801704690ec602483d8874b02bc074439f86ba155c28b4397822621521c0cb0b0ee50dfe354887483470ddc3aa81a3045f1e742de878a83471da4499885512161e9439f851b03ae08bc433896b0df61be42ad866303450de63d2803906cd0dde3b1853109850dae372875486cf2a043c54363863218321b0c70f0f3623243b4433d889e09720cac8670542065437d433b81a20cec37d87010cc6187419c85c512ba0844151874e8677250456d85c50e961ce439b854f113d0ce63a1871f0e0a1ce44c9873683db0eac295858082c707b40b143358b7e07e2199c95113210cc62f2853d11190cbe19983350fa90cb62f185e104fe223218ec4bb0617141406942d58b7a2162131c25506dd091623c803908f908d61c38458843b17841c084a083870e541d0849e823304640dec3cb132d05fe11e86f282df0a1c2f1416b8bc61784099c451138102ee0bf836a817302ec05c8212807305bc099846b0bf600e400081c3123a05aa0b7c13308d600e400081c304c606f20b5c16f026600e400081c302d604cc01c811308d600040d4816f13aa098c2fd81c3116a08d20b7c03902dd05ae1e783d102d5086627f89b883a71c1c0228720837f0b042ff41a38d1e21c410840e581ca0912099c0390266068c00081c303a5068e23a88f4826700e400081c3037e00e400081c305aa04cc280884d11c6158410c8475043a17f442781a3110e0d2c277413395da04ca181c2490f350b5601c8112854f141445a419f86060cfa099c039000204cc1e883cf00120b544084133826617fc18582c9033e00e400085fb0ad6214c08982a7046a071c18e840705110c76282886c861700e4000813310a60a9c01342d58072044c09988910bfe00042fd856b102a033c16a8853079e0cfc4b2829311c61e8c0e38098861319b455b42f18aa60bc2183c1b70a5e160a178c1291441080e25f820285d31e343bf87b0854f00e4000813304c506b629682e8826711cc23a8027007204cc4fe8000826711cc01c81330ad200044be8501035a068c42684ef00ee0d2c44341338f4600e4000847302260bc415381330072000428188b4854f04cc3aa82db0ed2245c153829501310a9e3a1871f122e1bb43828293054d0bc601c878a8267141409942b58bca0ad42f04093800a024c01342d585aa) (ReplayFast.packedGroup 6 0x54e53489070a8e28120a2c5d90f3104ae211800f14d100de0f382c1037e17f41d087e30aee29740d589b304ce0a0401b809a81eb070c1ca83a4815f02bc079c0c914b103a62dc85b5061502be52c80af01d1036625289b0819f1cd411f872e819712e440b40c58722148c39140b586ba299a056c01b07f60d3c2e6407d8b7e0744323406b886a1e6a02fc5e3120a078201fc77d077e1de200dc513003500ee1bb87550f361c3c28d87290ed21cfc19988668037285400d80b50bca23a45368a030a82051401d83bd007e071407a403f807e00ec1de801b108a02d42f2828b1406285402f853703fa29b40538541028a068c065842f08560e641b784bd11dd00fe01d85c9016a280c00d853707f60d9c062846d000211a4157856310ee009a01dc01b108a02d42f2828b1406285402f8537155617242e5822303fa29b40568269013e051401f851107f6242c117803b02a6194a01dcaab06ee08bc48580d10a5201f40e980d90c661854337861904a21e943c5806b020e03cc0ba803b0e3e1084382403b8c6619bc12882530b6619a429480cf04261e8409280bd006200ec2ca849d08b6271452389a103361934095403f8036211405a85e50516280c50a805f0a6e2aac2e5822303fa172453680d104d2051401f83fd0f4a242c3b4822f02a619d432983a303a6262c387415381a225ac315403f8b9207f401f840681b3085403e84a70ee61c641c9879280d7133c4168962807f006c42280b50bca0a2c5018a1500be0ddc16685371556172c11181fd14da034405680a711d215040a282ef01ea1ca442a84770b6a0f2c1e6879d001201ac2df80d902a62a3c39f803f0ea9054e1018152807f242c31980cf0df604943d287a101de00fc3cf405f8b96088c0fe80b514da280c50a801b108a179405688e9051609a42a085370a52051401c827d038204140f181f11086152c2b08a8f151603d41de873f0eaa088402f40f587da27d418088ee80bf017c06880f5057f1e742df872881eb18cc067866f0d9e094c12887a10f3203d428b8159114107060e0858d0bf507060b282af038109e60b285fe83c717ac1bc803904fa051408281f10ac22a3c545878b01a2017c11785b30cba0e8c14e81e283a71cdc0e98752816b006c2a1888f120e02d42c782790bfa17ec0f885cb05ca09140078a1504f909e605a801b0a86241c3fb8145111e003c0e48a1511fa07f40d141e381a2017c0f1421593021cba0f1c22f0e521e2c3cd870f12d6078a05ac01b0a86241c3fb8145111e172c47e81fd001e08dc13c80b50347242c39481a30f4902d600d85370a861fdc4838145111e003c02f88fd0b9608dc0688279045e10cc29485eb016a0de408281f10a9615845478a8b0b66185431986710da21a9410a845b0e5217fc14987690f421e643aa8517082a2ada10ac05f0eaa1e8428c88a30f3107c62fe80d70bf5041601382450ad217ea05ac9231009024e06b85fc80bf1d5c3af85dd0f5500fe1518ab2807700ec165401b807e17842f180b50b96172400d8223003a270441987f3030e16742cc8921092a152c167840507fa0d2c0f080cb12c21594276805f012616ec40887fa8127085408181f080bf049401c8aab132a0f4404983771216116c3d285f70df61c04331861d06d60ce201fc5e10bc602d42da85c9003600744e081870b3a16644908495059e0ff402f834b03c2032c4b085630aca26ac01f80928037172c05a801b020a114422a82e7001e23f414841458a1214fc15f85cb0bc2178c05a8187003a0e0c0a288f6857f14fc284859d0b9217842f18495020a02d4167801d069a062c47b423f8e4a20c439340af94b200640578a4c832306442fe417981c608a40bc4053847e014a11ac5e5046a178a117c2bf045d04ce500813313450afe10387d6843312cc120811f043205540c4811f13a10a7621a8798850b181446d42078a1a22d20f0c5e112a6178a0eac1ad051a0a3c41d888d0bc106b62f185e50a8e22320b2c46f02c903fe20680fe812317fc04885fc83230e84122417b81fe038c205848682f3267407f416588e2009a086c59f0b460592077c007097e252206fc60f062218a2067c1d7137e1b9203ac10d10cd00d62898241006a11bc2388190806b05ac20188790bf617fc45c856f072a005c077849d0292114401a404d939a1c3a00ac26504be033c169400f8f361e2c08984330066005402680df06ce144c50a857f035a2a343b482070e821c7c382817914ee012c0bd80e30b921a5434f882b080e19fc31e86ab0682075403a8483001e07843a442078866044c0198769151a0d9c12683910f321ca4387851f039e012c07189cd0d2a1a7c28d867f0c7a19742e4875d00ea2424203806300ca0d040ea800f0f4218842ec863f0116269a0f0c6250bb21a4c20c837306ba0eb20eac5370aba178c2cb83b30fe506b60fe80de82f31d0438f87050e9a0efc1be40df8f16013400a8113006610cc06f8917155a1ca448b879b04961dec2e088c10f3a0c64541882b0d561e8c3b486090901037e3c5804d002a044c019843306ce1e6c38780c18f461ca43b48609139902461d087e3048901ce032827103e901363c5845b002a044c0198433072e17ec0df85ff0a9606c414982c5004e0e242b988050ade1e6c1b387290b820134039870f06ce245c2d58aad0122)) (q (ReplayFast.packedGroup 6 0x1dc05640f5850e22c2079c035000e090410383b510ba05bc0e680ed920e05240c480ec81630fec42340af806a1e92055c5050089020e27e894480f3241c146807880a3014426d82010bd1014625c805080f3115c483883b024201e410485b705da0c8426d4079920e048422b883b07ca136c08b8050808b2c0c3d04035808a00d44ec4045808a00d404b404582e6011401a80790ac215d42b981e902ca009c01180f280f3011401a85c900f217fc0d880830ace16440fd8026810700d42e68173008a04dc12380af004603d203cc0350b9a05cc022847102ca15c42b48137048e01e40558729006a17342e48173046e2a3c05984f30f3a04e43c581010eaa020c058812c827304dc056412d8b7e2a2c19189a0815700e41de836707d20f9c0558a89025901e60228165026e11c401a85cd046e17e40228571016606ac2b481730f3a00e40568453111a01e4080875504fe202412f80050fe104063c5822f15162a3c12680d10f46185430c81610ef502c6294832c808b00d402280978482173203cc0390201011603c879f006a173412387290f3a025c0588039026e0114080c0ad06cd01163aa873f0ed209ac2df84a5085a1c3c02280ad0f1502c62fe85fb0586059204bc30d03e20e140134079806a0a2203bc7f307de01e410e4035806a0a9c01a818500ee0b1c1648165012d01de00d8077006a06a42f583fb06f210041f887a301621dec3c587a10e521e744b5804b0a5608c2058c4030e1d01de01a84b309fa287409c81850802006c44a8ab5020201dc06480b1093a22342a382fc8163225c1dc403582721d540c282930bd60fec1bc822f0802100c1f880390ef61e643c5870f0f3e10b401a8a8b01621ca402580d90f3a08e444a848b0ed2178404381ea81b3129418c807d8d3a01f2058c139006a10a45458755085a1e7c1fd878b00721e64200877b003607540b587a30f3a221429480d8806b0fc41fd822f0bd60de40c2829302721d54200877b00721e643c584030e1e0adc3b480b10f42021c24b81d50069021e2168729144a012c13583930ca6196c30f867f0c362adc12883d907b61034208815902ba021a11cc139030a10041fd801b0bf6225413e83b7146906663be873b0bba1d4209cc18505860b140b280270bf6159c3d18199027206141608039151610041fd877b0f321e2c3d0879f0e7e13e4019832d08461ca4294879d039e1a42118c4fb06c506be4968768830b06143d081e90f3e12ac201870f07f61e2c200877b016617ac1bc822f07e2006c2ff87a302ca122c27c81af0bca178439482690a52012c022873f06c608861c5879c83d31bb413c41af835e23f43d141af8dda06143d083fb0f1610043bd80b30bd60de4117879f095600cc0ea85fd0f3a06bc41889ad0d6e2a2c214862a827301b409c8164808b171c0e7883d0089066e11683190f39033615b89ac8007066c0668002833725b40668004805314140698029047207a40ef80130019061e1fe893e805300a418e41238a16215a058c19b0309014625b8050815325644f68a0080ab164c1a2401187fe015412580070246111c17f899b159a1f6405882910152061c07881550022267a02bc0570001046608c83e0841706f42dd4205814e0cea101c5bd040900ee2f5803a806f00e401b41fd8c0621420bcc60902f1079600d809083c7129c19541e189560e7a0e9c5bd117d03de30383c280ab0f2402a409b81ee001a014c5070d4100260148008800b001404d40038006026a0e1c6f5115d07061ef85c8834717b43758ab8833728dc16484248333061416282c3084906162ff85fd0ae205920a7cab509c1051639f82a10ed104f622b883a825b126c250846f0771015602a844907d101d62ea807482470ffc0038447133601541dd411b87fe173203bc0d702010096289824713ce07241fe843b004a01da062c77b09f61e8a006c505046e0032053c0c50e0a1c7c1158738812b0ffc12589dc801b066444c81850245001e0cd80070fee0254053800d051a046c1208a950416079430040a7800e066c00084fd014d00360a28039033600343aa805d000e110404a80390036066c006812d000202643bb829306ee2b2c14d8237121e153c350850706a904b63bb87750f9a0d4c3b040ed85e60bac06487dc81971dec3ce879b0f422b7c3d140a7896608c2003c007012b066c0ba8000803308dc4ee4007803200140cd80010bc2025427e84b3025a20ec1318006812b017400d819b000200e400682a7056901760cd80ec8033066c0008839033600044d5813d0072003400c84fd00ba20ec47282b90bce135c2dd8983120901760cd8001003226ac09e80078036066c0008039000e1fec21780a712f5001e27e800701960454101812f10220b6452983490af206940a740198036066c01c800d056a04f400d819b000200e4006801900ba23940d180948033006400b8afe812b00241e78094834709043e7413d8bc2006c0cd800100720dec09e84fd0a92063c2f2413d827a09cc4d48262827b0e6c2bc8b0d004226ac09e419b814a1b8a058c0b103160804148408f811e00220cac01b0f4505a62e28194828b00e43d240b3828a00e455787a4814b00e4059811303de17941ff87f302d202920bac24b04b501b603685fe80f728c448c82b1070e01ea0a2c175028a1eaa0bac5d90f41) (ReplayFast.packedGroup 6 0x8bc2638733042a0d44067869106c61adc0ee804901e903f62eb85170a320d741af835b02b605740ac80fd0c561a54081862908720ec2081c5d7054a1f4c2338a4681fb175c0ee824f0c1e17dc23387d281f710dc18a83a706b60dd207ac6cb0c56145c28c81db06be0d6c0ac87de81d30efc03940e58a9621ac02240558a720152062c0090219007629c801c816f01b442a40af8576039204ec455120e111c3f9809d02c5000e119883f0556000c130400d81d2072c0064091823e1434120815102aa068410c89f1116204fa00fc1bf10d2007a046c03500360adc048401f946e17ec00f85fe80b303d40a380aa803f29ac00f4009845e00240548058809f0fe403c40218a9615442fe87a4803f04c41684009803e08bc004852903020afa004c08d009e0084013801f00d20794003801b057e00cc55a884b0f4608bc0228009013f0ff41f8879b0f3226143b4877b0c1222bc36d80c4811f1b6c457408d803e01a41178119011e0afa010c01f004201a600d822f089e0fec03b84270bc202b40c7801710de24bc1484021845e00840348059803e0afa010c00710aa1e9400d8045003e0024117859f00420464294808f011a02bc02c80b70c06070c45d408f925e027a010c0070f4a006c022801f009e1ddc3ce87a314e200242d08855011e235a00fc10301f60d6400f822f021e006c4ec850d01fa044429c802082231ddc11783fd07fe0fc442a87a5009e16843d188d70dfe1ac403c879a81fb29f408c4021896a044429280f1004203f2087c44f07f619ac0d684d10bc103ee117836d02a603ec027810f004f00d40f2801b004e28d40f8410f871609f2081c22f0bc604f42f240fb845e046441d845710fd03be0de83ec818b0eac0bd40b78f0216fc39240af8e6616fc3de409f815621740c48906809f1414027408f8dfa237c2c08af10f35023639a85bf0181013e02788b5057d01e6387876910c21dea006c00d14f2004a02cc7b10b7e1cb2028c60311a9013e11780790382013c11783ff0b91013e1178079009e0f8c2e4404f845e01e419384b3057221fc1ac8051045e12cc03c83250642016405383270572027c15687550b76007c335801b12921e8c0928103009e0fa439485e10a5214e4047851b015e179413e802704d202dc062859f0b421da4304829511fe02343d3408f803601143aa87290f46029c004859f0b42023c2f2827d004e09a405b80c5071a1da439f829511fe197c33281b5036e237c316858106e6189a062c79b014e04bc3b4408f8f4a21541024079896608bc26a818d09b21514483807907da023c2f24079896606f41e580fb030e252202cc12315790146028822e80130314117800900a301e402c80508013031411781a7001102d625988bd034a05c2010c22f096a14e426a827b064206f4563401f845e0f242238007131e10bc431825704d9002611784f30cd603144968009010a2a141c5815310aa1e942d0803a801303140d7892d045e0214279866b003600e42e4836d0b960e2c0a9804504461d5413e87a3025a14a441d8027013e008405b81f10aee12cc09080ef0b76043c4a48009024a007c3cd408d8cc21054184401f8e5209ac2d3859f0b42182405a838d0e7e0a5432f8211036a198400f866d0c8a094c20a808c804f09140138abf0bfd04b611785e1120e0f8c15940b58c120fc4394826b025e02d43a487050e821cec071835d06b60eac0fa813a816b18241358295025a22a449382dd03260e0438881b7016904b611785a70b4a168c2d086770cea19ec33686b10f42094c0968411127104be097873e827710fc243412f8c1208bc2cf88ff0e520a54333865f0d6206dc0da87a1016a04b2062c2bf045e006c3ce812f07fa0312097c4f31051048e0de813b024504860de80ef825e03ba02cc22f00f220ec1478058823308bc2f085e308aa20ca02cc83b045e046402c812080a308bc57f8327045e046403c805107d9048609084d307d9048613a80590241038613880e08293143431141458a3a1e7a060c01b0f7d009601289e7048e07242af83fd087502be3a187390c12006c3a5406b80020fec060402380d61e2a00ac021004602bc00a414183ce0c7209cc52b00e5048e2da8304824301e41f683270642270454340a3854227aa001c0a30005036602580d8823b116c5588298822f0fec08ac2470b9900a625d8028820302ec5328958817729542f0408f831626ba00ec4b502460d142c9836901760cfc1b28101022a047400e808f1139040625a83450b260da401c8aa901fa14842bd84fd143a050427640d7828a17ba064c79b053a1e2a026c04d0e5103060f78000815f0af412f40ab847a0a1c17582f3019227a4075407387ee0402022c96f015e01144b780ab0a9601cc3d2879b00721e642fd85c912ca116c1fe870f06f21e2c21a8839116a0302039c1170a9602ac3d18045033a04842fd85c90bfa116c14980d70b9609141118389073a09f42778947006604940ba8072825b0fc44328711025a1daa039c2bf0f360fc43d0879d0ef61c3c39f87290ed214ac1d584fb039e182407184870d5a1abc35a86bb0cc6237c30e86df041e162c493831700e504b630488608243067402280ab0a9617ec2fe82c701ae172c0138217073a13ba08bc83900890406025836281ef234407b407787f61734227833d084e))) (q (q (ReplayFast.packedGroup 6 0x2cc39f824d0062009c1c48ad309ea1a44489863313421a3c17a86cf0db21b0c40983070fca057c3278683066d01ce3c5806d803601dc036804d098e00bc0038799008a01a400288ed00062a2c059873f0f4613d43d0879b00660afc39481cf038a1dec45786d90dae1b5431986cd00e6104c582407380061cfc0198729044a073c02684c7057e00bc3d08069000e1e8c27a806d0f32011400288ed05ae2a2c05986c10d961f6c3158a2103c22c141e283c7082e027c40089cf01720a7c06180650e1d01b63d1804d005e29c2034c0050f3d013602681530f390136095879c8063000c39f85c70052003c518802f02261e641df822f000a2a3c05987a50a3600c40e7894d0d1e117c37c80a30ed900c6014800f146200cc39680310e45001641c802f000e006c022800500ee02542828153030e17241f8879b009a01563d087a30f3a1da43bd860900f214ac27d808e809b116c05b40058f1600a4002807b00da116c0ba879b0066006c089876904921e6421a83bf00990016001873f0f4a1714017801b008a00cc0148113016620e43bb80d710aa032400240318226006c0198029005e02cc02280030e7e171415085ef0f3210d422f8004805f00a4080800f0175001608983670f3208bc001873f049a1bfc35887a30ed20014393872d00aa120448b8724800b17540e7822510ce05a403a86bd0df61be407c86570d02106c20c8031017a0be4309864300d200bc0454003800600cc039800d000601cc080800480e7054c0014005800a000a01bc0c701d5005e1fc870e801b250c00640158f461e6c3ce878b00461dec1f581d2800700a400780150226005c05d8002802f02ec01b4015846e044c0a08135145a1e9400b878a80071e643d285d50036000c00a802910aa235c02d878b0dfe1ac43cc84350f4601cc48b808680b700a43cd4017802a000c01980290f320efc1e98017126e2154387879b0ed21ca401189cc802f005c00a801b0052032a00bc1e7096613f406940158052000c28d4005806e001c0f38003002e241c22b809d04fe082c2f184c50306099400a8004802f001c014803710aa2a6400d80b30f4a000c3bb8ad900fa250c0f380330bc209742948017017e0654056829300b500de00d803680b7003411b805b0d1a03ba05fc3fd030e016c1f740ad8dfa237c02287770b0606cc37d86bb0f4a004c4ab80c5001a08dc547805b0f3a132c1f68107047606f202dc05b1446131410540a7852a22a44b98ab6805f09c40fc402b805e00aa04ec4570139028615b821f01aa025a016c26b03a219e433b86570cda07e41288ab7032e02fc01680a10c5d029613e80268137101c4234097832221e2049c255033d00ae0158212810f0f4c5468360810709f4049810480e71bfc358840880d71eec2e181fc809300042598113009101a601680a10115015622f87030e3e1c8c1bf88ca809314e402a8329010500fe2038096805305cc09b804900d200a40ca80ad006a1e943028755053611fc117806b0e4a04cc0038785007e0a9c3c185c3095627ac37c81991112212a035c7290eaa081c09980350036011403986fb00d61e2a039c7a5050a0a9c54c406b82661aec0b0879c805301a40248173005200d43d2809b0f321d540f98137021e0d9c286816d0b920fc4117829b0f161e843bd80870e1d00a60348173026e0654056879d00521e2c0038799026e0efc3bd84fb0f421dec387896b027100a611787550f1601cc01480350f4a175c09b806b15322a0411b85cd07e21dec38780d90f3d01ce09b83130e1d01a602482d702e604dc01a87a5003600cc198832d014a108c03b80b3008a01a4294879900e603d405385c50542033c3d182a10b8a18142f786fb0d3203a43de87850e321e4c18c804b07ee2072074c5c505421bec331831f039e1814380861d0cae05dc37e88df0d76209437c80e90f1e1c343bc816700e20aa427d835d06b609c40ec40e9839e12bc1df89090d1e129c25887150f02018c07d87de819f1cd439980cf0c0a216c4734073806611fc07480fd00e61ca207ec0770f1503a611b80fc80e7108c03e81370f3a02943cc83bf041a0cb4294833108461c3c03984a7151e0c6c12d407d89e6284a024c173026e006c024803306620cb4052842300ee14a43cc807d00061d943ba87090e461dcc3b784fb01d21d9a001c0a504ee000a03ec0a50f320cb42948331084601a403b8033026e006c07a807d0b62073c12c87230e061c943998727019e0c6451883f70d7e10cc46140f58e961d2438f87450e0a1cec39e84fb01d3129c074407d884601dc198878b006a1e942e280a50f320cb4294847f01ea01f43b2824701fb22242e6407d803601f427984fb0b96091c3ba40f588461e7203ec0b313621a4454788390ee501260b98769009222543ce404980ba107402480b1108e207c11e828706ce01f4058805d06ce207c279884707e20a1c11e841d03be131c3bd896b04061e2a03ec4f307e2131c01a87a50eaa175c485877b12d60b543c54049826e02b43aa878b026e1c3c01a805d0f3208bc263801b083a01143d280490f0e1c943c283c103a2129c1df85d7048e20e42e6878307e2170c04486150df21b4407e4049806a01743cc83bf045e131c00d841d008a1e942eb831907ee091c41c85cb151e13cc54c8049009601f2024c3f7077e) (ReplayFast.packedGroup 6 0x36014800f0682000404d8005800e000402e800d0f16003c1a08001000a1e9449e808d002d0016001875500221cfc002800f0002006c49e87a3008a0eac3cf84f90f420144496852b0f390046002801b075e00040ff84f3001e001400d893d008a2a443cc845f00262b6437e88df125a1e743d181ed0f4100163cd800d000a0002006c0290f360044006800100520f4c0078341151608cc15b81ff10f2107c0508097028602ba006c00d0e52000c3aa81d1028a003c1f98799086a0f4c11783bf0026066a008c799086a00043d2845f002a24b400840158f4a117c00784350036074c41586ab0f46180c2404011801e004c03580c0801f1dec28a883700010036496800080170004119821b006e2362003c83900031da400387a5000201bc005400180b6006c00a80030eaa000401480070f4a00e43d186090f320034135873f052a004c3878099124e038c33d80a70d620714013877b01fe01e2005c0010e1e002c0ba8a8a8017006c00a8003000200e43d1879901a2004c48b81cd02ea16ac007877b0f1622143ce81450a5226c2003c0010e7e0034001875504d60a5400a80d10036016c0098ac10b8a001c33786790df609444c9889311b6055c38785050a960114072824b09761a8c0498526800f003400c85bf00021cfc2e2805b00362b0411280030eaa09ac14a80130016117c23180110e1e249c0388006802300a400585eb10aa016c232846308be000439f80030eaa0a54331800d044a171400a80d1003209ac32b83350056133400d8ac100de004431b80670f1621ec31a89090c81002e00d87a300021cfc0068225002a000c068866312ba04943aa84cd00c200642df826b0cae20b4084810b020e0a542e2833500560104344805b158200a400986d300761c04038824b0c3a037407088a905ba064c03386f701b606cc48b8635010201fc0a6877b01be0fc400584f3068d00663ce805b00362b04000873f00061d5414a801d0da6006437d401d80361e8c2f580150052000c42a8033150a012448b80988033000439f800d044a005400180d10cc62574092865700b6006c560875504d60a5401480130da600ec38080190c3a278a00cc50d00061d541258085029a08bc083882c8027000c2168754800f00b446d4001800e1e2c0098007003200041b38799002a016c01484350f3e1e5c0078aad0ef614a401e822080271da40038029151a006400083670f32003411780030eaa1c3c3c580230456004a00cc17505b6001c01484070031004e0e8870f0ed2012c135882e801b00543944007802a1ca402d800715d20652003c01b0f460734001875503a200c40068a79046e005402d8013004e001c2e5838b09e600743878769057e01e43bd81450f3a08ac13580e30d5a1ad432b86c50c3a010c0fb899101ba0b8c083810905260a5c0d9814b00420cbc09284e6803b08dc2e584f30716173401c800d14f2006c22d879d003e29c40174007801a29e400d801500b600a400187550f4a2a642eb80350f32001c22383c9003a1dec08e8024806b000c3aa87a50bae2a6400d805b08be009438580f70ec9003653c809500260032018ca790062004c3cf800d846e006c00a8505016a0032018c0950f3d009e018870e802f1cfc004879e802b006c00b8917002e21b43d1805b0a1a2ba43bd82a7004e1e8c00a805b0f3e1e2c3d081e30f39009e0e680178036005401387a50066071c02d8045006a1dec00b8054806b09040e380130a1a1fa4048403380b6001c406403187f21dea013c01511fa00a40e38039004e090446088b50b9a13cc20381810a5200be02280b300b600a43bd879d0f421e8c04f826f115d009e02d88fd050500560e38029002a02a401f402583461bfc358804f0e1d0056121811b122e08bc0018755004a00e43cc85dd054e016c014801b0f4605245008367155a10cc3c58ae9002a116c3ce801f0ef6051418c8429151608b200ac025005200e40a4801b002a1e62012c207054e015c48b801b039a1e64014805b0f4a117c28d8014801f00a4001805e8013083401a8009004e00940074027801224f410680090072000c01384b50a72143407884d50b2605f41cc814e804f00242e38145039a1e8c01a879b0ed218240018755052a1dec01c87990bba075c38780e30452256405482690e520afc0bc82df014e19e4207863280131dec00d820d0012000c0524009806a24bc38781e501e60a4c3948227125a00bc3d087a30f3a14ac01a879b075613e402280030eaa00e43cc85dd0b8e075c0138129024e0024109806300ca00c419781e106ba1b341c740098f421e8c496879d0a560b5c02280030eaa00e43cc85dd0cc2199432a86cd11be2c14409858501e600241ad81590e52011c0dc4031824e04a427c84ab0b8e018c032832f1002234c1e2835f061e0bec364402f8f4613e402280350f361e84001875500721e642ee85c703ae117423081e501e60a4c39482bf044e009c09481270c62256c04486c70cc20cbc0318212804f171c401400f806a000c434855d0105000e00187690052009c0078a30804f009c1ff802900061da41238a3101da2462013c003022a1da2002c1170f15000e00d800300520c0a001c06d0052003c03481bb000600bc3d04003805e01cc00d804500da044c3d180330f320d9c1178005009a23b426380031516)) (q (ReplayFast.packedGroup 2 0x1bc26f8001000a0034058800f0682000c40f80090e7e03340ef82b7028605fc005400380de137c3d2801b0002001400680b1001e004c0018755127a207c055801109e606cc39f87a30f360a8c1d58603129500460008005001a02c402c881e801b00040028287103e01740068029047a08d4073843d00a5) (ReplayFast.packedGroup 0 0xe1e7c0008005001a000c4c288468007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835083 : (runProg 6 (evenMask 217) (s1835083,get4 s1835083 0) p1835083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h43 h60 h84 h107 h122 h123 h125 h126 h128
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u124 := (R (R (R Z4129 u43 43) u60 60) u107 107)
  have good : Claims4 f s1835083 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1312,(R u124 Z2266 124),(R (R Z3263 u123 123) u125 125)⟩,⟨Z576,(R u126 Z1517 126),Z2456,Z3629⟩,⟨(R u65 Z830 65),(R u65 Z1676 65),(R u124 Z2678 124),Z3886⟩,⟨(R u70 Z1091 70),(R u70 Z1947 70),Z2880,Z4106⟩⟩,⟨⟨(R u71 Z311 71),(R Z1374 u123 123),Z2307,Z3351⟩,⟨(R u6 Z638 6),Z1541,(R Z2487 u128 128),Z3733⟩,⟨Z889,Z1727,(R Z2748 u125 125),Z4049⟩,⟨(R u71 Z1142 71),(R u71 Z2004 71),(R u57 Z2915 57),(R (R Z4127 u43 43) u107 107)⟩⟩,⟨⟨Z421,(R u124 (R u84 Z1416 84) 124),(R u126 Z2358 126),Z3443⟩,⟨(R u7 Z704 7),Z1573,(R u121 Z2531 121),Z3784⟩,⟨(R u84 Z979 84),Z1799,(R u126 Z2793 126),Z4068⟩,⟨(R u84 Z1196 84),(R u57 Z2072 57),(R u57 Z2956 57),Z4152⟩⟩,⟨⟨Z474,(R Z1477 u125 125),Z2386,Z3574⟩,⟨Z755,Z1612,Z2601,Z3835⟩,⟨Z1032,(R Z1874 u5 5),Z2837,Z4086⟩,⟨(R u121 Z1249 121),Z2150,(R (R u126 (R (R Z3205 u122 122) u125 125) 126) u128 128),(R u121 Z1249 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z1320 u122 122),Z2276,Z3284⟩,⟨Z599,(R u126 Z1522 126),Z2461,Z3654⟩,⟨Z854,(R u65 Z1685 65),(R u124 Z2684 124),Z4019⟩,⟨(R u70 Z1099 70),Z1958,Z2884,Z4112⟩⟩,⟨⟨Z368,Z1381,(R Z2323 u125 125),Z3373⟩,⟨(R u70 Z668 70),Z1553,(R u57 Z2497 57),Z3758⟩,⟨Z916,(R Z1741 u66 66),Z2753,(R (R Z4053 u43 43) u107 107)⟩,⟨(R u71 Z1150 71),Z2025,(R u57 Z2919 57),Z4134⟩⟩,⟨⟨Z434,(R u124 Z1420 124),Z2362,Z3488⟩,⟨(R u71 Z720 71),Z1579,Z2562,Z3791⟩,⟨(R u84 Z994 84),Z1829,Z2802,Z4072⟩,⟨(R u84 Z1207 84),(R u121 Z2096 121),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z4158⟩⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z1481,Z2410,Z3579⟩,⟨(R Z786 u72 72),Z1625,(R Z2641 u123 123),Z3841⟩,⟨Z1041,Z1892,Z2841,(R (R Z4092 u43 43) u107 107)⟩,⟨(R u121 Z1257 121),(R Z2166 u122 122),(R (R u126 (R Z3210 u122 122) 126) u128 128),(R u121 Z1257 121)⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z1344,Z2285,Z3320⟩,⟨Z616,Z1528,Z2468,Z3682⟩,⟨(R u84 Z872 84),Z1699,(R u124 Z2690 124),Z4023⟩,⟨Z1110,(R u71 Z1988 71),Z2891,Z4117⟩⟩,⟨⟨(R u1 Z379 1),(R u124 Z1405 124),(R Z2328 u125 125),Z3385⟩,⟨(R u70 Z676 70),Z1564,(R u57 Z2506 57),Z3762⟩,⟨(R u84 Z929 84),Z1746,Z2759,Z4057⟩,⟨(R u71 Z1156 71),Z2048,(R u57 Z2928 57),Z4140⟩⟩,⟨⟨Z457,Z1450,(R u126 Z2369 126),Z3546⟩,⟨(R u71 Z727 71),Z1584,Z2579,Z3806⟩,⟨(R u84 Z1001 84),Z1842,Z2811,Z4078⟩,⟨(R u57 Z1223 57),(R u121 Z2109 121),(R (R u124 (R Z3104 u122 122) 124) u128 128),(R u57 Z1223 57)⟩⟩,⟨⟨Z528,Z1493,Z2418,Z3596⟩,⟨(R u1 Z795 1),(R Z1638 u128 128),(R Z2646 u123 123),Z3868⟩,⟨(R Z1054 u69 69),Z1905,Z2847,Z4096⟩,⟨Z1263,Z2223,Z3234,Z1263⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z1370 u123 123),Z2297,Z3335⟩,⟨(R Z627 u69 69),Z1537,(R Z2482 u128 128),Z3710⟩,⟨Z880,Z1707,Z2722,Z4027⟩,⟨(R u7 Z1127 7),(R u71 Z1999 71),(R Z2907 u128 128),(R (R Z4123 u43 43) u107 107)⟩⟩,⟨⟨(R u65 Z409 65),(R u124 Z1411 124),Z2336,Z3433⟩,⟨(R u7 Z691 7),Z1569,(R u121 Z2523 121),Z3776⟩,⟨Z937,Z1775,(R u126 Z2784 126),Z4064⟩,⟨(R (R Z1184 u8 8) u20 20),(R Z2060 u72 72),(R u121 Z2944 121),Z4146⟩⟩,⟨⟨Z466,Z1462,Z2377,Z3568⟩,⟨Z735,Z1604,(R Z2591 u122 122),Z3828⟩,⟨Z1013,Z1852,Z2820,Z4082⟩,⟨(R u57 Z1231 57),Z2140,(R u57 Z3122 57),(R u57 Z1231 57)⟩⟩,⟨⟨Z565,Z1512,(R Z2430 u107 107),Z3616⟩,⟨(R u1 Z808 1),(R u1 Z1659 1),Z2653,Z3882⟩,⟨(R u6 Z1071 6),(R u70 Z1940 70),Z2856,Z4102⟩,⟨Z1292,Z2241,Z3257,Z1292⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1317 u122 122),(R u124 Z2268 124),Z3272⟩,⟨Z578,Z1518,Z2457,Z3649⟩,⟨(R u65 Z832 65),(R u65 Z1679 65),(R u124 Z2681 124),Z4016⟩,⟨(R u70 Z1093 70),(R u70 Z1949 70),Z2881,Z4107⟩⟩,⟨⟨(R u71 Z312 71),Z1375,Z2309,Z3352⟩,⟨(R u70 Z661 70),Z1547,Z2488,Z3735⟩,⟨(R Z896 u66 66),Z1731,(R Z2750 u125 125),Z4050⟩,⟨(R u71 Z1144 71),Z2005,(R u57 Z2916 57),(R (R Z4128 u43 43) u107 107)⟩⟩,⟨⟨Z424,(R u124 Z1417 124),Z2359,Z3445⟩,⟨Z709,Z1575,(R u121 Z2532 121),Z3786⟩,⟨(R u84 Z984 84),Z1803,(R u126 Z2794 126),Z4069⟩,⟨Z1198,(R u57 Z2074 57),(R u57 Z3010 57),Z4153⟩⟩,⟨⟨Z477,(R Z1478 u125 125),Z2390,Z3575⟩,⟨Z758,Z1613,Z2615,Z3837⟩,⟨Z1035,Z1883,Z2838,Z4089⟩,⟨(R u121 Z1251 121),Z2154,(R (R u126 (R (R Z3206 u122 122) u125 125) 126) u128 128),(R u121 Z1251 121)⟩⟩⟩,⟨⟨⟨Z141,(R Z1321 u122 122),Z2278,Z3317⟩,⟨(R Z601 u5 5),(R u126 Z1523 126),Z2462,Z3656⟩,⟨Z863,Z1687,(R u124 Z2687 124),Z4020⟩,⟨(R u70 Z1100 70),(R u7 Z1965 7),Z2885,(R (R Z4113 u43 43) u107 107)⟩⟩,⟨⟨(R u1 Z370 1),Z1387,(R Z2325 u125 125),Z3375⟩,⟨(R u70 Z670 70),Z1561,(R u57 Z2499 57),Z3759⟩,⟨(R (R Z921 u3 3) u20 20),(R Z1742 u66 66),Z2754,Z4054⟩,⟨(R u71 Z1152 71),Z2028,(R u57 Z2924 57),Z4135⟩⟩,⟨⟨Z437,(R u124 (R u84 Z1421 84) 124),(R u126 Z2363 126),Z3491⟩,⟨(R u71 Z721 71),Z1581,Z2563,Z3801⟩,⟨(R u84 Z998 84),Z1830,Z2806,Z4073⟩,⟨(R Z1213 u72 72),(R u121 Z2098 121),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z4161⟩⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z1482,Z2411,Z3589⟩,⟨(R Z787 u72 72),(R Z1635 u128 128),(R Z2642 u123 123),Z3854⟩,⟨Z1048,Z1895,Z2843,Z4093⟩,⟨(R u121 Z1258 121),(R Z2167 u122 122),Z3211,(R u121 Z1258 121)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1345,Z2287,Z3321⟩,⟨Z619,Z1534,Z2470,Z3691⟩,⟨(R u84 Z873 84),Z1701,(R u124 (R u84 Z2691 84) 124),Z4024⟩,⟨(R u7 Z1116 7),(R u71 Z1993 71),Z2897,Z4118⟩⟩,⟨⟨(R u65 Z399 65),(R u124 Z1408 124),Z2329,Z3386⟩,⟨(R u70 Z677 70),Z1565,(R u121 Z2516 121),Z3763⟩,⟨(R u84 Z931 84),Z1749,Z2765,Z4058⟩,⟨Z1163,Z2049,(R u57 Z2929 57),Z4141⟩⟩,⟨⟨Z459,Z1451,(R u126 Z2371 126),Z3563⟩,⟨(R u71 Z729 71),Z1585,Z2586,Z3823⟩,⟨(R u84 Z1002 84),Z1843,Z2813,Z4079⟩,⟨(R u57 Z1225 57),Z2117,(R u57 Z3116 57),(R u57 Z1225 57)⟩⟩,⟨⟨Z550,Z1509,Z2422,Z3613⟩,⟨(R u1 Z798 1),(R Z1639 u128 128),Z2647,Z3875⟩,⟨Z1057,(R u6 Z1909 6),Z2849,Z4097⟩,⟨Z1269,Z2234,Z3235,Z1269⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z1371 u123 123),Z2299,Z3337⟩,⟨(R Z628 u69 69),Z1538,(R Z2484 u128 128),Z3712⟩,⟨(R u84 Z882 84),Z1710,Z2729,Z4028⟩,⟨(R u7 Z1129 7),(R u71 Z2000 71),(R Z2910 u128 128),(R (R Z4124 u43 43) u107 107)⟩⟩,⟨⟨(R u65 Z411 65),(R u84 Z1412 84),Z2340,Z3434⟩,⟨(R u7 Z694 7),Z1570,(R u121 Z2525 121),Z3778⟩,⟨Z939,Z1778,(R u126 Z2787 126),Z4065⟩,⟨(R (R Z1186 u8 8) u20 20),(R Z2063 u72 72),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4147⟩⟩,⟨⟨(R Z468 u66 66),Z1466,Z2382,Z3569⟩,⟨Z739,Z1608,(R Z2592 u122 122),Z3829⟩,⟨Z1019,Z1860,Z2833,Z4083⟩,⟨(R u57 Z1234 57),Z2141,(R u57 Z3123 57),(R u57 Z1234 57)⟩⟩,⟨⟨Z568,Z1513,(R Z2431 u107 107),Z3618⟩,⟨(R u65 Z821 65),Z1661,Z2659,Z3883⟩,⟨(R u6 Z1073 6),(R u70 Z1941 70),Z2857,(R (R Z4103 u43 43) u107 107)⟩,⟨Z1293,(R u124 Z2261 124),(R (R (R Z3258 u123 123) u125 125) u128 128),Z1293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z1318 u122 122),(R u124 Z2269 124),Z3273⟩,⟨Z579,Z1519,Z2458,Z3651⟩,⟨Z840,(R u65 Z1681 65),(R u124 (R u84 Z2682 84) 124),Z4017⟩,⟨(R u70 Z1095 70),(R u70 Z1950 70),Z2882,Z4108⟩⟩,⟨⟨(R u71 Z313 71),Z1376,Z2311,Z3353⟩,⟨(R u70 Z664 70),Z1549,(R u57 Z2490 57),Z3737⟩,⟨Z898,Z1733,(R Z2751 u125 125),Z4051⟩,⟨(R u71 Z1146 71),Z2019,(R u57 Z2917 57),(R (R Z4131 u43 43) u107 107)⟩⟩,⟨⟨Z431,(R u84 Z1418 84),Z2360,Z3446⟩,⟨(R u71 Z714 71),Z1576,Z2537,Z3787⟩,⟨(R u84 Z988 84),Z1820,(R u126 Z2796 126),Z4070⟩,⟨(R u84 Z1200 84),(R u57 Z2081 57),(R u57 Z3012 57),Z4154⟩⟩,⟨⟨Z480,(R Z1479 u125 125),Z2392,Z3577⟩,⟨Z771,Z1618,Z2616,Z3839⟩,⟨Z1037,Z1886,Z2839,Z4090⟩,⟨(R u121 Z1252 121),Z2161,(R (R u126 (R (R Z3207 u122 122) u125 125) 126) u128 128),(R u121 Z1252 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),Z1322,Z2280,Z3318⟩,⟨(R Z602 u5 5),(R u126 Z1525 126),Z2465,Z3663⟩,⟨(R (R Z866 u2 2) u20 20),Z1695,(R u124 (R u84 Z2688 84) 124),Z4021⟩,⟨(R u70 Z1102 70),(R u7 Z1973 7),Z2888,Z4115⟩⟩,⟨⟨(R u1 Z373 1),Z1402,(R Z2326 u125 125),Z3382⟩,⟨(R u70 Z673 70),Z1562,(R u57 Z2503 57),Z3760⟩,⟨(R u84 Z926 84),(R Z1744 u66 66),Z2756,Z4055⟩,⟨(R u71 Z1153 71),(R Z2034 u8 8),(R u57 Z2926 57),Z4136⟩⟩,⟨⟨Z440,Z1428,(R u126 Z2365 126),Z3501⟩,⟨(R u71 Z723 71),Z1582,Z2565,Z3803⟩,⟨(R u84 Z999 84),Z1836,Z2807,Z4076⟩,⟨Z1216,(R u121 Z2100 121),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z4164⟩⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z1487,Z2412,Z3591⟩,⟨(R Z789 u72 72),(R Z1636 u128 128),(R Z2644 u123 123),Z3861⟩,⟨(R Z1051 u69 69),(R Z1900 u69 69),Z2844,Z4094⟩,⟨(R u121 Z1260 121),(R Z2168 u122 122),Z3232,(R u121 Z1260 121)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1350,Z2291,Z3327⟩,⟨Z622,Z1535,Z2472,Z3707⟩,⟨(R u84 Z875 84),Z1704,(R u124 (R u84 Z2693 84) 124),Z4025⟩,⟨(R u7 Z1122 7),(R u71 Z1994 71),Z2901,Z4119⟩⟩,⟨⟨(R u65 Z402 65),(R u84 Z1409 84),Z2330,Z3424⟩,⟨(R u70 Z679 70),Z1566,(R u121 Z2519 121),Z3764⟩,⟨(R u84 Z933 84),Z1752,Z2766,Z4059⟩,⟨Z1172,Z2054,(R u121 Z2942 121),Z4142⟩⟩,⟨⟨Z460,Z1457,(R u126 Z2372 126),Z3564⟩,⟨(R u71 Z730 71),Z1586,(R Z2588 u122 122),Z3826⟩,⟨(R u84 Z1003 84),Z1848,Z2817,(R (R Z4080 u43 43) u107 107)⟩,⟨(R u57 Z1226 57),Z2138,(R u57 Z3117 57),(R u57 Z1226 57)⟩⟩,⟨⟨Z553,Z1510,Z2424,Z3614⟩,⟨(R u1 Z804 1),(R u1 Z1644 1),Z2648,Z3880⟩,⟨(R u6 Z1063 6),Z1926,Z2850,Z4098⟩,⟨Z1290,Z2236,Z3236,Z1290⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z1372 u123 123),Z2302,Z3339⟩,⟨(R Z631 u69 69),Z1539,(R Z2485 u128 128),Z3713⟩,⟨(R u84 Z884 84),Z1722,Z2736,Z4031⟩,⟨(R u7 Z1130 7),(R u71 Z2002 71),(R Z2911 u128 128),(R (R Z4125 u43 43) u107 107)⟩⟩,⟨⟨(R u65 Z412 65),(R u124 Z1414 124),Z2342,Z3439⟩,⟨(R u7 Z697 7),Z1571,(R u121 Z2528 121),Z3780⟩,⟨Z942,Z1784,(R u126 Z2788 126),Z4066⟩,⟨Z1191,Z2064,(R u57 Z2954 57),Z4148⟩⟩,⟨⟨(R Z469 u66 66),Z1471,Z2384,Z3570⟩,⟨Z749,Z1609,(R Z2593 u122 122),Z3830⟩,⟨Z1022,Z1866,Z2834,Z4084⟩,⟨(R u57 Z1235 57),Z2143,(R u57 Z3124 57),(R u57 Z1235 57)⟩⟩,⟨⟨Z571,(R u126 Z1514 126),(R Z2433 u107 107),Z3619⟩,⟨(R u65 Z824 65),(R u65 Z1670 65),(R u124 Z2675 124),Z3884⟩,⟨(R u6 Z1076 6),(R u70 Z1944 70),Z2858,Z4104⟩,⟨Z1294,(R u124 Z2263 124),(R (R (R Z3259 u123 123) u125 125) u128 128),Z1294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z1319 u122 122),(R Z2271 u107 107),Z3274⟩,⟨Z590,(R u126 Z1520 126),Z2460,Z3653⟩,⟨Z845,(R u65 Z1684 65),(R u84 Z2683 84),Z4018⟩,⟨(R u70 Z1097 70),(R u70 Z1951 70),Z2883,Z4109⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1378,Z2315,Z3372⟩,⟨(R u70 Z667 70),Z1550,(R u57 Z2493 57),Z3756⟩,⟨Z913,Z1736,(R Z2752 u125 125),Z4052⟩,⟨(R u71 Z1148 71),Z2023,(R u57 Z2918 57),Z4132⟩⟩,⟨⟨Z433,(R u124 (R u84 Z1419 84) 124),(R u126 Z2361 126),Z3460⟩,⟨(R u71 Z717 71),Z1578,Z2541,Z3789⟩,⟨(R u84 Z990 84),Z1825,(R u126 Z2797 126),Z4071⟩,⟨(R u84 Z1202 84),(R u57 Z2083 57),(R u57 Z3014 57),Z4157⟩⟩,⟨⟨(R (R Z496 u3 3) u43 43),(R Z1480 u125 125),Z2398,Z3578⟩,⟨Z777,Z1624,Z2617,Z3840⟩,⟨Z1039,Z1889,Z2840,Z4091⟩,⟨(R u121 Z1255 121),(R Z2164 u122 122),(R u126 (R (R Z3209 u122 122) u125 125) 126),(R u121 Z1255 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),Z1343,Z2283,Z3319⟩,⟨Z613,(R u126 Z1526 126),Z2466,Z3671⟩,⟨(R (R Z868 u2 2) u20 20),Z1696,(R u84 Z2689 84),(R (R Z4022 u43 43) u107 107)⟩,⟨(R u70 Z1103 70),Z1979,Z2889,Z4116⟩⟩,⟨⟨(R u1 Z376 1),(R u84 Z1403 84),(R Z2327 u125 125),Z3384⟩,⟨(R u70 Z674 70),Z1563,(R u57 Z2505 57),Z3761⟩,⟨(R u84 Z928 84),(R Z1745 u66 66),Z2757,Z4056⟩,⟨(R u71 Z1155 71),Z2045,(R u57 Z2927 57),Z4139⟩⟩,⟨⟨Z454,Z1439,(R u126 Z2367 126),Z3524⟩,⟨(R u71 Z726 71),Z1583,Z2566,Z3805⟩,⟨(R u84 Z1000 84),Z1837,Z2808,Z4077⟩,⟨(R u57 Z1220 57),(R u121 Z2107 121),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u57 Z1220 57)⟩⟩,⟨⟨Z527,Z1492,Z2416,Z3593⟩,⟨(R Z791 u72 72),(R Z1637 u128 128),(R Z2645 u123 123),Z3866⟩,⟨(R Z1053 u69 69),(R Z1901 u69 69),Z2846,Z4095⟩,⟨(R u121 Z1261 121),(R Z2169 u122 122),Z3233,(R u121 Z1261 121)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1353,Z2294,Z3333⟩,⟨Z625,Z1536,Z2479,Z3708⟩,⟨Z878,Z1705,Z2721,Z4026⟩,⟨(R u7 Z1126 7),(R u71 Z1997 71),(R Z2906 u128 128),Z4122⟩⟩,⟨⟨(R u65 Z405 65),(R u124 (R u84 Z1410 84) 124),Z2334,Z3425⟩,⟨Z686,Z1567,(R u121 Z2522 121),Z3775⟩,⟨Z935,(R (R Z1768 u3 3) u43 43),(R u126 Z2781 126),Z4063⟩,⟨Z1178,(R Z2059 u72 72),(R u121 Z2943 121),Z4143⟩⟩,⟨⟨Z463,Z1460,(R u126 Z2374 126),Z3566⟩,⟨(R u71 Z732 71),Z1587,(R Z2589 u122 122),Z3827⟩,⟨Z1004,Z1850,Z2818,Z4081⟩,⟨(R u57 Z1229 57),Z2139,(R u57 Z3118 57),(R u57 Z1229 57)⟩⟩,⟨⟨Z560,(R u126 Z1511 126),(R Z2429 u107 107),Z3615⟩,⟨(R u1 Z806 1),(R u1 Z1655 1),Z2650,Z3881⟩,⟨(R u6 Z1069 6),(R u70 Z1938 70),Z2855,Z4101⟩,⟨Z1291,Z2238,Z3237,Z1291⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z1373 u123 123),Z2304,Z3341⟩,⟨Z633,Z1540,(R Z2486 u128 128),Z3715⟩,⟨(R u84 Z886 84),Z1725,(R Z2747 u125 125),Z4048⟩,⟨(R u71 Z1139 71),(R u71 Z2003 71),(R u57 Z2914 57),(R (R Z4126 u43 43) u107 107)⟩⟩,⟨⟨Z417,(R u84 Z1415 84),Z2357,Z3441⟩,⟨(R u7 Z701 7),Z1572,(R u121 Z2529 121),Z3782⟩,⟨(R Z950 u67 67),(R (R Z1794 u67 67) u107 107),(R u126 Z2790 126),(R (R Z4067 u43 43) u107 107)⟩,⟨(R u84 Z1194 84),(R u57 Z2070 57),(R u57 Z2955 57),Z4149⟩⟩,⟨⟨(R Z473 u66 66),(R Z1476 u125 125),Z2385,Z3572⟩,⟨Z751,Z1610,Z2594,Z3833⟩,⟨(R Z1025 u5 5),Z1869,Z2836,Z4085⟩,⟨(R u121 Z1246 121),Z2145,(R u126 Z3204 126),(R u121 Z1246 121)⟩⟩,⟨⟨Z574,(R u126 Z1516 126),Z2435,Z3620⟩,⟨(R u65 Z828 65),(R u65 Z1673 65),(R u84 Z2677 84),Z3885⟩,⟨(R u70 Z1089 70),(R u70 Z1946 70),Z2859,Z4105⟩,⟨Z1295,(R u124 Z2265 124),(R (R (R Z3260 u123 123) u125 125) u128 128),Z1295⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835083 ok1835083)
