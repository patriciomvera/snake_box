import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2454031 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 70926889394241) (lf 286739) (lf 286739)) (node (lf 8560118005452542083208) (lf 1572928) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 96718788228420168508112928) (lf 6510338141)) (node (node (lf 100615985488019) (lf 3162407) (lf 100615985488019) (lf 100615985488019)) (lf 1450033) (lf 1035945575865442498) (lf 57731273498697)) (node (node (lf 14832345237) (lf 3318163) (lf 14832345237) (lf 14832345237)) (lf 31339638497305) (lf 7449731143) (lf 139104127639757)) (node (node (lf 55528357437477) (lf 117657945423896) (lf 55528357437477) (lf 55528357437477)) (lf 95507501207548606221221916) (lf 122610379350171) (lf 1666398938913718322))) (node (node (node (lf 630829) (lf 141303956119745) (lf 630829) (lf 630829)) (node (lf 129205167022243) (lf 128656283091016) (lf 129205167022243) (lf 129205167022243)) (lf 9445602264933595545760) (lf 1153045214564941984)) (node (node (lf 88520954929289) (lf 3309873) (lf 88520954929289) (lf 88520954929289)) (lf 3959857203) (lf 1044945627757707400) (lf 136904835915945)) (node (node (lf 14966595743) (lf 3539303) (lf 14966595743) (lf 14966595743)) (lf 136901614297241) (lf 123709085573321) (lf 13503516619794991923246)) (node (node (lf 1026919682631049378) (lf 119858042454056) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 9298023808194401697948) (lf 12839366271999406604316) (lf 8389615707))) (node (node (node (lf 5570207763) (lf 3227913) (lf 5570207763) (lf 5570207763)) (node (lf 11611234469) (lf 126458199326806) (lf 11611234469) (lf 11611234469)) (lf 1459208065542299714) (lf 59930162520101)) (node (node (lf 50031738707987) (lf 3277117) (lf 50031738707987) (lf 50031738707987)) (lf 103915996881045) (lf 129207314800843) (lf 61030076801099)) (node (node (lf 88521357631641) (lf 3539315) (lf 88521357631641) (lf 88521357631641)) (lf 34638710399019) (lf 6376054807) (lf 140203773452495)) (node (node (lf 127005338443943) (lf 125356405981236) (lf 127005338443943) (lf 127005338443943)) (lf 69823216672815) (lf 69825498701915) (lf 17249050813))) (node (node (node (lf 85772108734610) (lf 3227925) (lf 85772108734610) (lf 85772108734610)) (node (lf 4228243499) (lf 139653010145376) (lf 4228243499) (lf 4228243499)) (lf 56630687948871) (lf 61029808136231)) (node (node (lf 2214830107) (lf 3195211) (lf 2214830107) (lf 2214830107)) (lf 855785096552431766) (lf 14832738507) (lf 1941613)) (node (node (lf 6644080675) (lf 3506557) (lf 6644080675) (lf 6644080675)) (lf 104466155389082) (lf 8120967241) (lf 17248919729)) (node (node (lf 89464347826477860678582308) (lf 136351656640566) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200551866543) (lf 140202833862871) (lf 140203773386943)))) (node (node (node (node (lf 1335443) (lf 17249067257) (lf 1335443) (lf 1335443)) (node (lf 58827831894059) (lf 125357211287616) (lf 58827831894059) (lf 58827831894059)) (lf 141300197744825) (lf 106390194929471084095471648)) (node (node (lf 819742003801809042) (lf 3375401) (lf 819742003801809042) (lf 819742003801809042)) (lf 1369129474381430828) (lf 114912455614661) (lf 57731273269289)) (node (node (lf 2214846491) (lf 3195235) (lf 2214846491) (lf 2214846491)) (lf 66524816023593) (lf 14027448519) (lf 15906676909)) (node (node (lf 10773348923201055662114) (lf 126454038577176) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 106115557187741) (lf 999920078253801626) (lf 2072805))) (node (node (node (lf 1679533) (lf 3187075) (lf 1679533) (lf 1679533)) (node (lf 1417261) (lf 1753174) (lf 1417261) (lf 1417261)) (lf 4765294659) (lf 6913040483)) (node (node (lf 101715094446217) (lf 3473717) (lf 101715094446217) (lf 101715094446217)) (lf 3691405347) (lf 58829979623499) (lf 15638241449)) (node (node (lf 12819095703) (lf 3457387) (lf 12819095703) (lf 12819095703)) (lf 101716973658265) (lf 14027432137) (lf 16040943823)) (node (node (lf 56627600613411) (lf 128654135607336) (lf 56627600613411) (lf 56627600613411)) (lf 1564735) (lf 123709890977949) (lf 8523833403))) (node (node (node (lf 10134659219) (lf 3244301) (lf 10134659219) (lf 10134659219)) (node (lf 12685025453) (lf 139652339056726) (lf 12685025453) (lf 12685025453)) (lf 125907840311491) (lf 15906709733)) (node (node (lf 102815008792731) (lf 3350935) (lf 102815008792731) (lf 102815008792731)) (lf 1499191) (lf 1053962173398221003) (lf 109412288176133265261609002)) (node (node (lf 123708011454623) (lf 3424633) (lf 123708011454623) (lf 123708011454623)) (lf 94905178124558541550665770) (lf 122609976533143) (lf 17248936173)) (node (node (lf 127005875298467) (lf 138550545711156) (lf 127005875298467) (lf 127005875298467)) (lf 106115691405495) (lf 69825498701855) (lf 1153060608667254972))) (node (node (node (lf 30238247673875) (lf 3277079) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449600047) (lf 138553766936676) (lf 7449600047) (lf 7449600047)) (lf 118210990497987) (lf 13208364209916567142438)) (node (node (lf 6241394717) (lf 3211601) (lf 6241394717) (lf 6241394717)) (lf 31339772813353) (lf 15906513101) (lf 68726792478797)) (node (node (lf 6644129827) (lf 3408255) (lf 6644129827) (lf 6644129827)) (lf 33539064504365) (lf 1549291054145536024) (lf 17248690353)) (node (node (lf 97318121824421) (lf 109963645616186) (lf 97318121824421) (lf 97318121824421)) (lf 7084410014100092207262) (lf 122610245099727) (lf 1153061708313116862)))) (node (node (node (node (lf 40134926082057) (lf 17249067201) (lf 40134926082057) (lf 40134926082057)) (node (lf 102816082665643) (lf 138551351017536) (lf 102816082665643) (lf 102816082665643)) (lf 141300197728441) (lf 141302345490641)) (node (node (lf 1253401) (lf 3162411) (lf 1253401) (lf 1253401)) (lf 11879702697) (lf 128106595147913) (lf 66527500509225)) (node (node (lf 4228112411) (lf 3391845) (lf 4228112411) (lf 4228112411)) (lf 101717107974313) (lf 14966972619) (lf 1957999)) (node (node (lf 125905692565667) (lf 139648178307096) (lf 125905692565667) (lf 125905692565667)) (lf 139100906021037) (lf 1810525) (lf 2039929))) (node (node (node (lf 1433759) (lf 3260675) (lf 1433759) (lf 1433759)) (node (lf 7315234859) (lf 1884262) (lf 7315234859) (lf 7315234859)) (lf 6644392003) (lf 7181492323)) (node (node (lf 828750302635278484) (lf 3424567) (lf 828750302635278484) (lf 828750302635278484)) (lf 33538661834789) (lf 113813212455107) (lf 15638012073)) (node (node (lf 1318945) (lf 3285391) (lf 1318945) (lf 1318945)) (lf 136902151184537) (lf 6107619411) (lf 16040911023)) (node (node (lf 56628540203047) (lf 100067638165556) (lf 56628540203047) (lf 56628540203047)) (lf 35738356211759) (lf 139103322218653) (lf 2072701))) (node (node (node (lf 1220629) (lf 3162383) (lf 1220629) (lf 1220629)) (node (lf 15906349229) (lf 136354072559706) (lf 15906349229) (lf 15906349229)) (lf 125357748953282) (lf 15906676933)) (node (node (lf 120409073885339) (lf 3522881) (lf 120409073885339) (lf 120409073885339)) (lf 11437260579666835947542) (lf 6241755211) (lf 130307900137643)) (node (node (lf 123708011454617) (lf 3539321) (lf 123708011454617) (lf 123708011454617)) (lf 105016045559979) (lf 122060220711062) (lf 16040927441)) (node (node (lf 1035927981128999074) (lf 109963377180726) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 106115691372719) (lf 69825364418639) (lf 14093889002893577404510))) (node (node (node (lf 47832447049751) (lf 3277083) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040468655) (lf 138553901154406) (lf 16040468655) (lf 16040468655)) (lf 127008023060679) (lf 130857454854342)) (node (node (lf 10805813403) (lf 3178841) (lf 10805813403) (lf 10805813403)) (lf 35737953558553) (lf 8707854109071898132676) (lf 13429720636300764741676)) (node (node (lf 11476983971) (lf 3539327) (lf 11476983971) (lf 11476983971)) (lf 68723570860061) (lf 51133398278171) (lf 1153052362329948336)) (node (node (lf 128104984289447) (lf 123157785346106) (lf 128104984289447) (lf 128104984289447)) (lf 9371810785588483047582) (lf 140202699612319) (lf 70927023841401)))) (node (node (node (node (lf 13423018121) (lf 17249050817) (lf 13423018121) (lf 13423018121)) (node (lf 129205167038635) (lf 119860189937736) (lf 129205167038635) (lf 129205167038635)) (lf 106115288670369) (lf 123709890896033)) (node (node (lf 1677893641) (lf 3178801) (lf 1677893641) (lf 1677893641)) (lf 12953460909) (lf 128107132035209) (lf 16712016103)) (node (node (lf 6375858207) (lf 3359079) (lf 6375858207) (lf 6375858207)) (lf 106115288719513) (lf 16040845519) (lf 69826438324303)) (node (node (lf 125906229502117) (lf 105564391079976) (lf 125906229502117) (lf 125906229502117)) (lf 139101174472877) (lf 68725718605901) (lf 16712016057))) (node (node (node (lf 1204243) (lf 3482023) (lf 1204243) (lf 1204243)) (node (lf 4094009381) (lf 2080894) (lf 4094009381) (lf 4094009381)) (lf 111063963566275) (lf 7181459491)) (node (node (lf 1269787) (lf 3391803) (lf 1269787) (lf 1269787)) (lf 11363464594523139899412) (lf 129206375243971) (lf 61030211084363)) (node (node (lf 53330676293661) (lf 3359091) (lf 53330676293661) (lf 53330676293661)) (lf 9150418326558640242840) (lf 6107586579) (lf 131407411994831)) (node (node (lf 96218610196643) (lf 1474612) (lf 96218610196643) (lf 96218610196643)) (lf 69823350956063) (lf 1135030266232406172) (lf 14020102025499227422780))) (node (node (node (lf 86321931657363) (lf 3293455) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719399) (lf 126458870415456) (lf 3288719399) (lf 3288719399)) (lf 56629748359235) (lf 61029942616163)) (node (node (lf 120409073868947) (lf 3342661) (lf 120409073868947) (lf 120409073868947)) (lf 105015642742935) (lf 7315628109) (lf 1071986469458493610)) (node (node (lf 1008911880453079192) (lf 3391869) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 104466222637226) (lf 6510272537) (lf 17248919785)) (node (node (lf 26940786663461) (lf 123157516910646) (lf 26940786663461) (lf 26940786663461)) (lf 140200686117023) (lf 123710025195727) (lf 14093884496544365527102))) (node (node (node (lf 118207768879251) (lf 3359011) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226791) (lf 139653681234026) (lf 12819226791) (lf 12819226791)) (lf 127008023109831) (lf 1071984270166769830)) (node (node (lf 10805813397) (lf 3440987) (lf 10805813397) (lf 10805813397)) (lf 66524279136281) (lf 7449747535) (lf 15906726093)) (node (node (lf 55528088969251) (lf 102264782405656) (lf 55528088969251) (lf 55528088969251)) (lf 68723839311917) (lf 104576584825608357357961242) (lf 1007667)) (node (node (lf 101716705222793) (lf 136351925076026) (lf 101716705222793) (lf 101716705222793)) (lf 96716463925156082222497824) (lf 9371954918371161129118) (lf 70927023808577))))) (node (node (node (node (node (lf 548883) (lf 70926620958785) (lf 548883) (lf 548883)) (node (lf 8560118009301034123400) (lf 117660629778496) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691421857) (lf 6510338129)) (node (node (lf 118208171532435) (lf 3211559) (lf 118208171532435) (lf 118208171532435)) (lf 35737416622121) (lf 1646665) (lf 57731273498665)) (node (node (lf 14832607389) (lf 3342687) (lf 14832607389) (lf 14832607389)) (lf 66524279119913) (lf 7449862223) (lf 139104127639725)) (node (node (lf 55528894308389) (lf 119856968712216) (lf 55528894308389) (lf 55528894308389)) (lf 95509714830349899919622172) (lf 121510733373595) (lf 2072825))) (node (node (node (lf 147339658756124) (lf 17248821441) (lf 147339658756124) (lf 147339658756124)) (node (lf 837765199746654370) (lf 136352864600136) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602264933595480224) (lf 9445746397716005126304)) (node (node (lf 101715631349911) (lf 3375413) (lf 101715631349911) (lf 101715631349911)) (lf 3557187619) (lf 1044949476249747592) (lf 128108608430249)) (node (node (lf 10671579287) (lf 3359083) (lf 10671579287) (lf 10671579287)) (lf 106115288703145) (lf 14027448521) (lf 13503584176538449985582)) (node (node (lf 1026919682631073957) (lf 123156577386536) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 9298023808194401632412) (lf 105181121531399715726917660) (lf 8389615675))) (node (node (node (lf 1812127763) (lf 3293449) (lf 1812127763) (lf 1812127763)) (node (lf 12684992683) (lf 128657222615126) (lf 12684992683) (lf 12684992683)) (lf 1459221259681833026) (lf 13134568226422340206660)) (node (node (lf 10404224882845128286226) (lf 3162431) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12685058197) (lf 129207314768067) (lf 61030076801067)) (node (node (lf 123705863954589) (lf 3252619) (lf 123705863954589) (lf 123705863954589)) (lf 34638710399003) (lf 52232641470535) (lf 140203773452463)) (node (node (lf 127005875314855) (lf 126455917625396) (lf 127005875314855) (lf 127005875314855)) (lf 69823216672799) (lf 53332690034719) (lf 16980484317))) (node (node (node (lf 98966516703378) (lf 3277077) (lf 98966516703378) (lf 98966516703378)) (node (lf 7449468971) (lf 126459138850916) (lf 7449468971) (lf 7449468971)) (lf 12027664488512367419458) (lf 13208364209916567371846)) (node (node (lf 1946378261) (lf 3457357) (lf 1946378261) (lf 1946378261)) (lf 104465886920854) (lf 15906480331) (lf 68726792478821)) (node (node (lf 2886000675) (lf 3539325) (lf 2886000675) (lf 2886000675)) (lf 1548349) (lf 6510157849) (lf 17248886993)) (node (node (lf 89464347826474012186542088) (lf 138550679928886) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 140200551866527) (lf 123710025162911) (lf 140754603065566)))) (node (node (node (node (lf 1597587) (lf 141304358969569) (lf 1597587) (lf 1597587)) (node (lf 58827831861283) (lf 126456722931776) (lf 58827831861283) (lf 58827831861283)) (lf 106115691323553) (lf 123710025212113)) (node (node (lf 963857191877664914) (lf 3408169) (lf 963857191877664914) (lf 963857191877664914)) (lf 106114751783085) (lf 128106595147973) (lf 66527500738633)) (node (node (lf 4228128799) (lf 3309923) (lf 4228128799) (lf 4228128799)) (lf 66524816023577) (lf 14966989007) (lf 16980484301)) (node (node (lf 95119098552483) (lf 128653061865496) (lf 95119098552483) (lf 95119098552483)) (lf 139101174472891) (lf 122060556427418) (lf 2072757))) (node (node (node (lf 13691617436) (lf 3195139) (lf 13691617436) (lf 13691617436)) (node (lf 3288703019) (lf 1785946) (lf 3288703019) (lf 3288703019)) (lf 5033730115) (lf 7181475939)) (node (node (lf 101715631349897) (lf 3522869) (lf 101715631349897) (lf 101715631349897)) (lf 3691405331) (lf 58829979639883) (lf 128108474212521)) (node (node (lf 14966579351) (lf 3195245) (lf 14966579351) (lf 14966579351)) (lf 136901614280857) (lf 15101206733) (lf 16040943791)) (node (node (lf 56628003282983) (lf 136350717116456) (lf 56628003282983) (lf 56628003282983)) (lf 35738356244535) (lf 139103053766861) (lf 8255266907))) (node (node (node (lf 10403094675) (lf 3260685) (lf 10403094675) (lf 10403094675)) (node (lf 15906250925) (lf 123159932829786) (lf 15906250925) (lf 15906250925)) (lf 125907840344261) (lf 15638241477)) (node (node (lf 120407194837147) (lf 3375425) (lf 120407194837147) (lf 120407194837147)) (lf 34638307680295) (lf 1679437) (lf 109412288167125515646877738)) (node (node (lf 106113677893785) (lf 3449251) (lf 106113677893785) (lf 106113677893785)) (lf 94905178124558541550665754) (lf 14899929286) (lf 16040960209)) (node (node (lf 127005875364007) (lf 139650057355316) (lf 127005875364007) (lf 127005875364007)) (lf 106115691405487) (lf 69825364451415) (lf 2089087))) (node (node (node (lf 30238650343447) (lf 3162395) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879702699) (lf 139653278580836) (lf 11879702699) (lf 11879702699)) (lf 127007083520195) (lf 13208364209366475784230)) (node (node (lf 4093878293) (lf 3227987) (lf 4093878293) (lf 4093878293)) (lf 31339772813337) (lf 14832738501) (lf 68726792478765)) (node (node (lf 87650737709102135901454371) (lf 3441023) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 33539064504349) (lf 1794139) (lf 1153052362330144976)) (node (node (lf 101716168335525) (lf 1523770) (lf 101716168335525) (lf 101716168335525)) (lf 9371810785588751548590) (lf 140202699612375) (lf 1153061708313116862)))) (node (node (node (node (lf 145140366901257) (lf 141304358772929) (lf 145140366901257) (lf 145140366901257)) (node (lf 129204361732267) (lf 139650862661696) (lf 129204361732267) (lf 129204361732267)) (lf 106115557105825) (lf 123710025113761)) (node (node (lf 18143619768341) (lf 3195179) (lf 18143619768341) (lf 18143619768341)) (lf 12953460911) (lf 128107132035269) (lf 15638257893)) (node (node (lf 6375596059) (lf 3424613) (lf 6375596059) (lf 6375596059)) (lf 101717107974297) (lf 16040714443) (lf 69826438324327)) (node (node (lf 125906229436579) (lf 98967321215016) (lf 125906229436579) (lf 125906229436579)) (lf 139100906021021) (lf 53332555817037) (lf 1693423836756508728))) (node (node (node (lf 1695903) (lf 3350935) (lf 1695903) (lf 1695903)) (node (lf 3288703013) (lf 1917034) (lf 3288703013) (lf 3288703013)) (lf 13356277955) (lf 6913024067)) (node (node (lf 828746454143238280) (lf 3473719) (lf 828746454143238280) (lf 828746454143238280)) (lf 11363464596172608782372) (lf 120410416455883) (lf 136904835670185)) (node (node (lf 35736342749209) (lf 3309935) (lf 35736342749209) (lf 35736342749209)) (lf 136901614182553) (lf 5839151171) (lf 17114718415)) (node (node (lf 10846928735012546469922) (lf 102266661453876) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 35738356211743) (lf 1135030266232520908) (lf 68726792364093))) (node (node (node (lf 29138736029715) (lf 3211535) (lf 29138736029715) (lf 29138736029715)) (node (lf 8707709976289488486564) (lf 138553095848026) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125358017388738) (lf 130307497435301)) (node (node (lf 102815008776339) (lf 3547567) (lf 102815008776339) (lf 102815008776339)) (lf 11437233557518980268054) (lf 7315497035) (lf 131407411765419)) (node (node (lf 864779649745649816) (lf 3187075) (lf 864779649745649816) (lf 864779649745649816)) (lf 105016045559963) (lf 122060220711062) (lf 16040927409)) (node (node (lf 1035927981531660455) (lf 1490998) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 106115691372703) (lf 69825364418591) (lf 14093889002893577404478))) (node (node (node (lf 10256777031044749778962) (lf 3178785) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 11745452199) (lf 139653412798566) (lf 11745452199) (lf 11745452199)) (lf 118211393151171) (lf 130857454854310)) (node (node (lf 10537361557) (lf 3227993) (lf 10537361557) (lf 10537361557)) (lf 66524816023607) (lf 1695823) (lf 13429788191944845393964)) (node (node (lf 93469629776035) (lf 92369177608216) (lf 93469629776035) (lf 93469629776035)) (lf 35738221977645) (lf 52232909905995) (lf 1153052362061512880)) (node (node (lf 101716168335497) (lf 125356808634426) (lf 101716168335497) (lf 101716168335497)) (lf 9371806279240076607646) (lf 140202699579599) (lf 70927023841377)))) (node (node (node (node (lf 13423149193) (lf 141304224555201) (lf 13423149193) (lf 13423149193)) (node (lf 102816082649251) (lf 123158724870216) (lf 102816082649251) (lf 102816082649251)) (lf 141300197630113) (lf 141302345474209)) (node (node (lf 3825410069) (lf 3211569) (lf 3825410069) (lf 3825410069)) (lf 12953460905) (lf 1044949476249747652) (lf 15638257865)) (node (node (lf 10805829787) (lf 3408231) (lf 10805829787) (lf 10805829787)) (lf 136902151184567) (lf 8781650092566125297862) (lf 69826438324271)) (node (node (lf 810742502202319010) (lf 109962437656616) (lf 810742502202319010) (lf 810742502202319010)) (lf 139101174472861) (lf 68725718605853) (lf 140754200363192))) (node (node (node (lf 1543675923) (lf 3547567) (lf 1543675923) (lf 1543675923)) (node (lf 7315234853) (lf 119861129461846) (lf 7315234853) (lf 7315234853)) (lf 1613893) (lf 106993846205060452603936802)) (node (node (lf 50029725442067) (lf 3440955) (lf 50029725442067) (lf 50029725442067)) (lf 11363464596172608667668) (lf 129207314784459) (lf 61030211084331)) (node (node (lf 53330676293657) (lf 3391859) (lf 53330676293657) (lf 53330676293657)) (lf 9150449853405433495704) (lf 12470404365078690807826) (lf 131407411994799)) (node (node (lf 100616656707747) (lf 117659824472116) (lf 100616656707747) (lf 100616656707747)) (lf 69823216705591) (lf 1826911) (lf 14020088513050138345532))) (node (node (node (lf 99516071190675) (lf 3326223) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228259887) (lf 128657893703776) (lf 4228259887) (lf 4228259887)) (lf 56630151028807) (lf 61029942616103)) (node (node (lf 837756402579759250) (lf 3211591) (lf 837756402579759250) (lf 837756402579759250)) (lf 104465954168998) (lf 100344827939109294114947140) (lf 1071986469458493610)) (node (node (lf 1335331) (lf 3416479) (lf 1335331) (lf 1335331)) (lf 104466222637210) (lf 8120885321) (lf 15906709713)) (node (node (lf 31338833174565) (lf 125356540198966) (lf 31338833174565) (lf 31338833174565)) (lf 105015911309487) (lf 140202833862875) (lf 141304358887647))) (node (node (node (lf 100615985504407) (lf 3522851) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040452263) (lf 138555109113976) (lf 16040452263) (lf 16040452263)) (lf 963883583378350274) (lf 130857387475110)) (node (node (lf 12684894365) (lf 3277149) (lf 12684894365) (lf 12684894365)) (lf 35737953542185) (lf 5302214727) (lf 15906726061)) (node (node (lf 29140078338083) (lf 105563317338136) (lf 29140078338083) (lf 29140078338083)) (lf 68723839311901) (lf 104576584825608357357895706) (lf 811091)) (node (node (lf 6789194545579406164104) (lf 138550948364346) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 96718788228421268288241712) (lf 9371954918370892693662) (lf 70927023611969))))) (node (node (node (node (node (lf 548899) (lf 17249067261) (lf 548899) (lf 548899)) (node (lf 8560118009301034107016) (lf 119859653066816) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691389105) (lf 6510321745)) (node (node (lf 118209782145171) (lf 3227943) (lf 118209782145171) (lf 118209782145171)) (lf 35737416605737) (lf 4899512329) (lf 66527500755017)) (node (node (lf 8117414157133615939732) (lf 3490145) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279119897) (lf 100949364644900102929465414) (lf 16980484325)) (node (node (lf 55528894341157) (lf 123155503644696) (lf 55528894341157) (lf 55528894341157)) (lf 106115557187765) (lf 122610245001371) (lf 2040037))) (node (node (node (lf 1417373) (lf 9482770506747171569856) (lf 1417373) (lf 1417373)) (node (lf 1053937981860438178) (lf 138551887888456) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602264933327044768) (lf 1153045214564843680)) (node (node (lf 101715094462601) (lf 3391797) (lf 101715094462601) (lf 101715094462601)) (lf 3557187603) (lf 1044949476249731208) (lf 16712016101)) (node (node (lf 12819095707) (lf 3391851) (lf 12819095707) (lf 12819095707)) (lf 106115288703129) (lf 15101206735) (lf 16040943847)) (node (node (lf 1368103) (lf 125355600674856) (lf 1368103) (lf 1368103)) (lf 9298010295745849426076) (lf 123709890977997) (lf 8523833451))) (node (node (node (lf 5570224147) (lf 3178765) (lf 5570224147) (lf 5570224147)) (node (lf 15906218155) (lf 136353804124246) (lf 15906218155) (lf 15906218155)) (lf 112713432342723) (lf 13134568226422340206628)) (node (node (lf 10404368998033204142098) (lf 3277119) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12148056213) (lf 981897982156300482) (lf 58830516477995)) (node (node (lf 106113677910169) (lf 3375481) (lf 106113677910169) (lf 106113677910169)) (lf 34638576115755) (lf 47834326425623) (lf 9372022478413690945710)) (node (node (lf 100617059360931) (lf 128654940913716) (lf 100617059360931) (lf 100617059360931)) (lf 96111964126363120197550110) (lf 69825498701911) (lf 16980484285))) (node (node (node (lf 98966516727957) (lf 3211543) (lf 98966516727957) (lf 98966516727957)) (node (lf 4228243495) (lf 128658162139236) (lf 4228243495) (lf 4228243495)) (lf 12027736550504451858498) (lf 13208364209916567371814)) (node (node (lf 6241361947) (lf 3490127) (lf 6241361947) (lf 6241361947)) (lf 1515577) (lf 14027432133) (lf 59930565189709)) (node (node (lf 3422871587) (lf 3359103) (lf 3422871587) (lf 3422871587)) (lf 35738222026805) (lf 8120967193) (lf 17248886961)) (node (node (lf 89464347826477860678582280) (lf 139650191573046) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 140200551833775) (lf 140202833862863) (lf 140754603065534)))) (node (node (node (node (lf 1597603) (lf 141304358969537) (lf 1597603) (lf 1597603)) (node (lf 10994520702001000833058) (lf 128655746220096) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197744801) (lf 141302345490653)) (node (node (lf 963870386419859607) (lf 3457321) (lf 963870386419859607) (lf 963870386419859607)) (lf 11879702701) (lf 128107132035271) (lf 66527500738601)) (node (node (lf 6375612447) (lf 3342691) (lf 6375612447) (lf 6375612447)) (lf 66524279021593) (lf 16040730831) (lf 16980484269)) (node (node (lf 99517145063587) (lf 136349643374616) (lf 99517145063587) (lf 99517145063587)) (lf 103916399665325) (lf 120960977551514) (lf 1876149))) (node (node (node (lf 385055) (lf 3219847) (lf 385055) (lf 385055)) (node (lf 3020251173) (lf 1835104) (lf 3020251173) (lf 3020251173)) (lf 5033746499) (lf 6778806339)) (node (node (lf 6789122479188201341064) (lf 3359031) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3959840787) (lf 58829979607107) (lf 16712016073)) (node (node (lf 14966841503) (lf 3309933) (lf 14966841503) (lf 14966841503)) (lf 106115288604825) (lf 15101206729) (lf 17114718439)) (node (node (lf 56628540153895) (lf 138549740404776) (lf 56628540153895) (lf 56628540153895)) (lf 35738356244511) (lf 139103053766813) (lf 8255266875))) (node (node (node (lf 10403111059) (lf 3293453) (lf 10403111059) (lf 10403111059)) (node (lf 12684992677) (lf 125358956118106) (lf 12684992677) (lf 12684992677)) (lf 112163609419970) (lf 15638241445)) (node (node (lf 102814874558611) (lf 3408193) (lf 102814874558611) (lf 102814874558611)) (lf 30239992635415) (lf 5436448843) (lf 109412288176132714901618730)) (node (node (lf 123705863938201) (lf 3473785) (lf 123705863938201) (lf 123705863938201)) (lf 94905178115550791936065562) (lf 14899929238) (lf 16040960177)) (node (node (lf 819750800968704162) (lf 102266795671606) (lf 819750800968704162) (lf 819750800968704162)) (lf 106115691405471) (lf 69825364451407) (lf 70927023726655))) (node (node (node (lf 47832447000599) (lf 3195163) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879702695) (lf 128658296356966) (lf 11879702695) (lf 11879702695)) (lf 118211393167559) (lf 128108608413863)) (node (node (lf 6241361941) (lf 3277139) (lf 6241361941) (lf 6241361941)) (lf 66524279136309) (lf 15906480325) (lf 68726792429645)) (node (node (lf 11208532131) (lf 3473791) (lf 11208532131) (lf 11208532131)) (lf 68723570860085) (lf 52233044189267) (lf 1153052362330144944)) (node (node (lf 101716705222823) (lf 117660227125306) (lf 101716705222823) (lf 101716705222823)) (lf 9371810785588751548574) (lf 122610245099679) (lf 140203706269886)))) (node (node (node (node (lf 110512261243017) (lf 17249050873) (lf 110512261243017) (lf 110512261243017)) (node (lf 102815948431523) (lf 1638472) (lf 102815948431523) (lf 102815948431523)) (lf 141300197728433) (lf 141302345490593)) (node (node (lf 13745439023113) (lf 3260715) (lf 13745439023113) (lf 13745439023113)) (lf 106114751766697) (lf 114912455598217) (lf 128108608659657)) (node (node (lf 4228112407) (lf 3457381) (lf 4228112407) (lf 4228112407)) (lf 136901614297269) (lf 14966972615) (lf 61030076833871)) (node (node (lf 99517413531813) (lf 100066832859176) (lf 99517413531813) (lf 99517413531813)) (lf 106115557138605) (lf 68725987057755) (lf 17249018089))) (node (node (node (lf 1695919) (lf 3416479) (lf 1695919) (lf 1695919)) (node (lf 4094042157) (lf 2031736) (lf 4094042157) (lf 4094042157)) (lf 13624713411) (lf 6913024035)) (node (node (lf 828750302635278472) (lf 3522871) (lf 828750302635278472) (lf 828750302635278472)) (lf 11363464596172608782356) (lf 129206509478091) (lf 9150634525732254580904)) (node (node (lf 53330676293663) (lf 3342703) (lf 53330676293663) (lf 53330676293663)) (lf 7084382990303170461848) (lf 5839151123) (lf 17114718383)) (node (node (lf 10847144907794660253730) (lf 105565196386356) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 69823350956087) (lf 1135030266232520860) (lf 14020102025499227553884))) (node (node (node (lf 29139004497941) (lf 3244303) (lf 29139004497941) (lf 29139004497941)) (node (lf 1433647) (lf 139652607492186) (lf 1433647) (lf 1433647)) (lf 125358017413317) (lf 1062977070777794724)) (node (node (lf 120407194820755) (lf 3178821) (lf 120407194820755) (lf 120407194820755)) (lf 11437260579666835849238) (lf 6241755205) (lf 130857723322570)) (node (node (lf 1008894837821505688) (lf 3219847) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 103916399583387) (lf 6510272585) (lf 17248936145)) (node (node (lf 1035927981531652258) (lf 117659958689846) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 140200686117047) (lf 105784551419033653416149022) (lf 14093889002893577273406))) (node (node (node (lf 87421443301523) (lf 3211553) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819226795) (lf 136355146301546) (lf 12819226795) (lf 12819226795)) (lf 127007486173379) (lf 1071984270166769830)) (node (node (lf 12684861595) (lf 3359067) (lf 12684861595) (lf 12684861595)) (lf 31339772715033) (lf 5436465227) (lf 15906726117)) (node (node (lf 1351717) (lf 98966247473176) (lf 1351717) (lf 1351717)) (lf 35738221977629) (lf 52232909905947) (lf 1153051262549885104)) (node (node (lf 128105521160359) (lf 126456320278586) (lf 128105521160359) (lf 128105521160359)) (lf 1581121) (lf 140202699579551) (lf 70927023841345)))) (node (node (node (node (lf 368669) (lf 17249018081) (lf 368669) (lf 368669)) (node (lf 129204361715875) (lf 125357748158536) (lf 129204361715875) (lf 129204361715875)) (lf 7121298999747529801888) (lf 1153045214564942032)) (node (node (lf 88520954929301) (lf 3244337) (lf 88520954929301) (lf 88520954929301)) (lf 864788446912544936) (lf 936859236700815496) (lf 15638257833)) (node (node (lf 10805829783) (lf 3424615) (lf 10805829783) (lf 10805829783)) (lf 101717107875993) (lf 53331750412365) (lf 69826438291535)) (node (node (lf 1026915284316102818) (lf 1376296) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 7084401006900703232156) (lf 68725987057741) (lf 8523849851))) (node (node (node (lf 1812111379) (lf 3383707) (lf 1812111379) (lf 1812111379)) (node (lf 7315365933) (lf 123159664394326) (lf 7315365933) (lf 7315365933)) (lf 55530236715075) (lf 1876069)) (node (node (lf 50031738724379) (lf 3522875) (lf 50031738724379) (lf 50031738724379)) (lf 103916265447589) (lf 120410416439491) (lf 59930565173323)) (node (node (lf 10625612834976808796184) (lf 3424627) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 9150449853405299277976) (lf 1761367) (lf 140203773485263)) (node (node (lf 127004935774371) (lf 119858847760436) (lf 127004935774371) (lf 127004935774371)) (lf 69823216705583) (lf 53332690034775) (lf 14020102025498287898684))) (node (node (node (lf 99516339626131) (lf 3178773) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449485359) (lf 136354475212896) (lf 7449485359) (lf 7449485359)) (lf 56630687899719) (lf 61029808365639)) (node (node (lf 981871590655615122) (lf 3227975) (lf 981871590655615122) (lf 981871590655615122)) (lf 104465954168982) (lf 14027432139) (lf 129758144315562)) (node (node (lf 2617548835) (lf 3441021) (lf 2617548835) (lf 2617548835)) (lf 855787295844155546) (lf 5839069209) (lf 15906709681)) (node (node (lf 57727649128485) (lf 126456051843126) (lf 57727649128485) (lf 57727649128485)) (lf 105015911309471) (lf 123710025195679) (lf 141304358887615))) (node (node (node (lf 118208171548823) (lf 3178789) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040583343) (lf 139654620758136) (lf 16040583343) (lf 16040583343)) (lf 1035941177416278210) (lf 1908841)) (node (node (lf 14832378013) (lf 3342685) (lf 14832378013) (lf 14832378013)) (lf 35737953542169) (lf 7449731147) (lf 130307900350669)) (node (node (lf 55528894275619) (lf 109961363914776) (lf 55528894275619) (lf 55528894275619)) (lf 68723570810925) (lf 104576584825607806998102042) (lf 811059)) (node (node (lf 8560118009301034123428) (lf 139650460008506) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 96718788228421268288241696) (lf 9371950412022486253726) (lf 70926889590881))))) (node (node (node (node (node (lf 141841429446674) (lf 141304359002337) (lf 141841429446674) (lf 141841429446674)) (node (lf 1400875) (lf 123158187999296) (lf 1400875) (lf 1400875)) (lf 106115691389089) (lf 6510321697)) (node (node (lf 118209782210711) (lf 3326247) (lf 118209782210711) (lf 118209782210711)) (lf 1369121227842879528) (lf 7047028745) (lf 66527500754985)) (node (node (lf 1302559) (lf 3514795) (lf 1302559) (lf 1302559)) (lf 35737953443865) (lf 14027448523) (lf 15906676941)) (node (node (lf 10773132750418941878306) (lf 125354526933016) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 106115557187757) (lf 122060556427466) (lf 2039989))) (node (node (node (lf 1679517) (lf 3162371) (lf 1679517) (lf 1679517)) (node (lf 1053944579064430763) (lf 139651399532616) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9445602263833815416992) (lf 1153045214430625952)) (node (node (lf 88520954912905) (lf 3424565) (lf 88520954912905) (lf 88520954912905)) (lf 3959873587) (lf 1663051) (lf 15638241481)) (node (node (lf 14966579355) (lf 3441003) (lf 14966579355) (lf 14966579355)) (lf 136902151184565) (lf 123709085556937) (lf 17114718443)) (node (node (lf 30239321546787) (lf 126455112319016) (lf 30239321546787) (lf 30239321546787)) (lf 9298023808193998979228) (lf 139103322218715) (lf 8523833435))) (node (node (node (lf 5570256915) (lf 3195149) (lf 5570256915) (lf 5570256915)) (node (lf 11879686309) (lf 138552827412566) (lf 11879686309) (lf 11879686309)) (lf 125907571876035) (lf 13134550210374361710628)) (node (node (lf 87421711769747) (lf 3309887) (lf 87421711769747) (lf 87421711769747)) (lf 846777897163456660) (lf 1053955576194228418) (lf 109412288176133265261609034)) (node (node (lf 123705863954585) (lf 3408249) (lf 123705863954585) (lf 123705863954585)) (lf 34638576115739) (lf 12617996332616565440534) (lf 16040960233)) (node (node (lf 127005338427555) (lf 136351522422836) (lf 127005338427555) (lf 127005338427555)) (lf 96114251522628260181950494) (lf 69825498701903) (lf 16980353213))) (node (node (node (lf 1237015) (lf 3227927) (lf 1237015) (lf 1237015)) (node (lf 7449468967) (lf 136354743648356) (lf 7449468967) (lf 7449468967)) (lf 113812943986883) (lf 13208337187768711561254)) (node (node (lf 2214830101) (lf 3178833) (lf 2214830101) (lf 2214830101)) (lf 35737953558581) (lf 14832771277) (lf 59930565189677)) (node (node (lf 6644097059) (lf 3383707) (lf 6644097059) (lf 6644097059)) (lf 68723839311931) (lf 8120770585) (lf 15638077617)) (node (node (lf 89464347826477860678565896) (lf 105565599039546) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 140200551833759) (lf 140202833862815) (lf 140754602934462)))) (node (node (node (node (lf 13020446866) (lf 17249067233) (lf 13020446866) (lf 13020446866)) (node (lf 10994736874783114616866) (lf 136352327729216) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115557171361) (lf 123710025212065)) (node (node (lf 963870386419851410) (lf 3522857) (lf 963870386419851410) (lf 963870386419851410)) (lf 106114751783081) (lf 114912455614601) (lf 57731139051561)) (node (node (lf 2080595991) (lf 3375461) (lf 2080595991) (lf 2080595991)) (lf 106115288719541) (lf 13893198023) (lf 9298226494919463764140)) (node (node (lf 99517413499043) (lf 138548666662936) (lf 99517413499043) (lf 99517413499043)) (lf 103916399665309) (lf 122060489179290) (lf 138555109966004))) (node (node (node (lf 148439304618014) (lf 3227907) (lf 148439304618014) (lf 148439304618014)) (node (lf 4094009387) (lf 1867876) (lf 4094009387) (lf 4094009387)) (lf 5570617411) (lf 6778806307)) (node (node (lf 720660063086346376) (lf 3408183) (lf 720660063086346376) (lf 720660063086346376)) (lf 1482805) (lf 12175256455500821782594) (lf 16712016041)) (node (node (lf 8191210140627843104918) (lf 3342701) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136902151184553) (lf 1008921229322191048) (lf 16040911055)) (node (node (lf 56628540137507) (lf 139649252048936) (lf 56628540137507) (lf 56628540137507)) (lf 69823350956091) (lf 139103322218701) (lf 8255135803))) (node (node (node (lf 84672462880915) (lf 3326221) (lf 84672462880915) (lf 84672462880915)) (node (lf 15906218149) (lf 128657491050586) (lf 15906218149) (lf 15906218149)) (lf 1026932878649893058) (lf 128108474179749)) (node (node (lf 120407060603027) (lf 3440961) (lf 120407060603027) (lf 120407060603027)) (lf 11437260579666835947558) (lf 5167996997) (lf 131407546245323)) (node (node (lf 123708011454621) (lf 3506553) (lf 123708011454621) (lf 123708011454621)) (lf 94905178124557991190806554) (lf 14430027926) (lf 17248936169)) (node (node (lf 1035923583082487970) (lf 105565330604086) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 140200686117051) (lf 69825364451359) (lf 69826438225983))) (node (node (node (lf 47832446984211) (lf 3244315) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819243183) (lf 136354877866086) (lf 12819243183) (lf 12819243183)) (lf 127007486189767) (lf 131407143297191)) (node (node (lf 6241624093) (lf 3424599) (lf 6241624093) (lf 6241624093)) (lf 35737953558569) (lf 15906611405) (lf 68726792429613)) (node (node (lf 11476967587) (lf 3506559) (lf 11476967587) (lf 11476967587)) (lf 68723570860077) (lf 52233044189211) (lf 1071986469257216176)) (node (node (lf 97318121824393) (lf 119859250413626) (lf 97318121824393) (lf 97318121824393)) (lf 9371810785588751483038) (lf 140202699612367) (lf 2105473)))) (node (node (node (node (lf 11275534473) (lf 17249050849) (lf 11275534473) (lf 11275534473)) (node (lf 129204227498147) (lf 117661166649416) (lf 129204227498147) (lf 129204227498147)) (lf 141300197728417) (lf 141302345474257)) (node (node (lf 2214797333) (lf 3309867) (lf 2214797333) (lf 2214797333)) (lf 11879686313) (lf 128106595131529) (lf 128108608659625)) (node (node (lf 6375596055) (lf 3539301) (lf 6375596055) (lf 6375596055)) (lf 106115288719529) (lf 16040714439) (lf 61030076833839)) (node (node (lf 125905692598437) (lf 102265856147496) (lf 125905692598437) (lf 125905692598437)) (lf 106115557138589) (lf 53332555816989) (lf 17249018041))) (node (node (node (lf 13825851550) (lf 3449251) (lf 13825851550) (lf 13825851550)) (node (lf 7315267629) (lf 2064508) (lf 7315267629) (lf 7315267629)) (lf 13624729795) (lf 7181459523)) (node (node (lf 828750302635262088) (lf 3359035) (lf 828750302635262088) (lf 828750302635262088)) (lf 11363446580124630417428) (lf 120410282221763) (lf 1925227)) (node (node (lf 35736342732825) (lf 3482023) (lf 35736342732825) (lf 35736342732825)) (lf 9150449853405433594024) (lf 6107586627) (lf 140203773485287)) (node (node (lf 10847144912193109418018) (lf 109963242962996) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 69823350956079) (lf 1135028616763637916) (lf 14020102025499227553852))) (node (node (node (lf 1243008891927830546) (lf 3260687) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 3288719403) (lf 125359358771296) (lf 3288719403) (lf 3288719403)) (lf 1630279) (lf 1892455)) (node (node (lf 120409073901723) (lf 3195205) (lf 120409073901723) (lf 120409073901723)) (lf 105015777091735) (lf 7315497029) (lf 130857723322538)) (node (node (lf 1008911880453079196) (lf 3375485) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 105015911211163) (lf 8120967255) (lf 17248936113)) (node (node (lf 1384489) (lf 119858981978166) (lf 1384489) (lf 1384489)) (lf 140200686117039) (lf 123710025195735) (lf 14093889002892771967038))) (node (node (node (lf 100615582834835) (lf 3277089) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040452267) (lf 138554169589866) (lf 16040452267) (lf 16040452267)) (lf 127008023044291) (lf 127558852591782)) (node (node (lf 14832345243) (lf 3391835) (lf 14832345243) (lf 14832345243)) (lf 66524279136297) (lf 6376005711) (lf 16980484331)) (node (node (lf 29139809902627) (lf 100065759117336) (lf 29139809902627) (lf 29139809902627)) (lf 68723839311925) (lf 104576584825608357357961290) (lf 1007715)) (node (node (lf 101716705222821) (lf 128655343566906) (lf 101716705222821) (lf 101716705222821)) (lf 35738356260913) (lf 8265145767599913156766) (lf 70927023808609)))) (node (node (node (node (lf 630813) (lf 17249018049) (lf 630813) (lf 630813)) (node (lf 129205167055019) (lf 126457259802696) (lf 129205167055019) (lf 129205167055019)) (lf 9445602264933595545776) (lf 1013431976714698912)) (node (node (lf 84122774184073) (lf 3260721) (lf 84122774184073) (lf 84122774184073)) (lf 3691421747) (lf 8560226109437932765320) (lf 136904835915977)) (node (node (lf 12819112095) (lf 3457383) (lf 12819112095) (lf 12819112095)) (lf 136901614297257) (lf 1513254010252525640) (lf 69826438291503)) (node (node (lf 1026919682362613922) (lf 117659019165736) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 9298023808194401697964) (lf 68725987057693) (lf 8389615723))) (node (node (node (lf 3422724115) (lf 3178761) (lf 3422724115) (lf 3422724115)) (node (lf 11879686315) (lf 125358687682646) (lf 11879686315) (lf 11879686315)) (lf 55530505183301) (lf 59930430972003)) (node (node (lf 50031738740763) (lf 3178813) (lf 50031738740763) (lf 50031738740763)) (lf 12685090997) (lf 129206509461699) (lf 59930565173291)) (node (node (lf 10625756950164884652056) (lf 3473779) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 1531963) (lf 6376054855) (lf 140203773485231)) (node (node (lf 100617059377319) (lf 123157382692916) (lf 100617059377319) (lf 100617059377319)) (lf 69823216705567) (lf 53332690034767) (lf 17249050845))) (node (node (node (lf 99516339658901) (lf 3195157) (lf 99516339658901) (lf 99516339658901)) (node (lf 3154468903) (lf 138553498501216) (lf 3154468903) (lf 3154468903)) (lf 56630687883331) (lf 61029808365607)) (node (node (lf 1286173) (lf 3162443) (lf 1286173) (lf 1286173)) (lf 101167352037526) (lf 13758980293) (lf 130857655943338)) (node (node (lf 2885984291) (lf 3473789) (lf 2885984291) (lf 2885984291)) (lf 103366643761306) (lf 8120885273) (lf 17248919761)) (node (node (lf 89462576903014139050622984) (lf 128655075131446) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 140200551866551) (lf 123710025162959) (lf 141304358756543))) (node (node (node (lf 118209782161559) (lf 3227941) (lf 118209782161559) (lf 118209782161559)) (node (lf 8781505959783715651750) (lf 139654889193596) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1035945575865450695) (lf 66527500755045)) (node (node (lf 12684861589) (lf 3277151) (lf 12684861589) (lf 12684861589)) (lf 66524816023605) (lf 6375989319) (lf 130307900350637)) (node (node (lf 29140078370853) (lf 1245208) (lf 29140078370853) (lf 29140078370853)) (lf 68723570810909) (lf 122610379350219) (lf 679987)) (node (node (lf 8560081976655523119240) (lf 109964048269376) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 96718788228421268019740704) (lf 1843297) (lf 70926889590849))))))
set_option maxRecDepth 524288 in
private def p2454031 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f5262fcc5f0a9931de62187d098eb06f43394c7396aa1e4a638c9590f6931be1bb87b898db2cac3c94c6b902e1892634c3af0fa5319e353877498cb18ac322485590aa00ba3f5c3d50fd5318e3888770920b241c4824c61801603646184b0196021b2262fc06705a131763d1836d0f7122363d1888c98b70f7c3f24c5982e20892609c6291825315e5d987b898ab2ecc3e84c538c62198a628c29f0565313e1d487e49873115c61c4c4d83062c4a625c1830c8d31263708642988f06b43324835835a1e043328835127531164a588b0988725ac48ec94b1239310603f8319016930fe03f80b4987b060c15d4c3b8e221dba61cc7110cc52ebe3fd8bae986f2bac3224c35839219ea619c1c90ced30c6263858e91a325c41fe883b90762342617c4c70b1930b622e8c2b8e26198a614c5c50fa1309e15382d0984b1eec54cca991225308e389866498430c3c2134c158f3e305260fc43f0c85307637187ba983701b460cc3ab05a130563ff8c14982f1e7c60ac6e30f6d304e0d686669823169c2c34c0f800e220c415c95510552ae655c802e981b01b41694c0b853e0b42604c6cd0d92134c2574bb78f4a1c4c5db4c07826a0ecc1ff4c0586ca0ff2601c2ff05420d941594845908a008a414c5bb0fb1209e414882698030ddc3ff87b897ff00bc3908859120224ca46fc95311bd0e8621a84df08a50e7e1d08025073d20f63ce87b912ae20f44b28aa4972314ac5c84bfd862e2fee0e1820296670e6c5994bf98e62071c3394bf7862e0b6a5fac14f0b6218825dec47917792fce277802b0b621c3a5f8c4eb08992fbe23b8beb0ce2154c398872f17db021c01b4beb801a11dc5f4c6710cee1cc40e64be789d6114a5f2c7310ee52f8e5f08a1f0d1e269a5f0c6810d06266a5efc11d0252108a562c5ad1589248e28985070ee515ce3dd8957107a248c49c86c70ae61e025eec3d717b71cd43f54bd987aa1f9a5ebc32d17ab054405a4bd388de19c25e8c5df0c392f3e3988b0a979b1a6c33949039156240c3c94bcb84f6080a5e4c52d0c392f1e3d38baa978b1dd4138876a978706e41004bc18bbe2efe2368550977b1cbc3384bbb83920b7a5dcc3bb17012ede1da87d2976b1ed45d9cb2912ad2ec63938afa975f17145d54bad86ee2c8a5d5c3b50fa923be4a588ee97532c544874ba7805e0f1442b8931118913e622e866289ef13dc27c4ba588e2128a59ec3231679240e41d895090b7240c419c02f1066216a5d1c36d06952e865cb87d0973f1c743e84b9d853e0ada5cdc4570aa52e6606c83608e0f1c1c015488f9076223a5cbcb29121d2e565c687b897271c2c3ba4b918e0e1dd25b8c70b16e12e3e1ea8b44971b2a644534b8b8c52198a5c4c6290ccd2e1e1e482dc970b070c3394b8387be0d6a5c0c5c50fa92dfe2f98b7d8e821f8a5bdc4710ce12de613c803689f313e43e848bf917e0e0a5bbc95b11492dd62eb854c96e7256c4884b718e1a00aa5b7caaf11112db623885508cd71c4c33548cb915a259c4654837906e2522435c95310d52dae3ea85030fa52da62f087e696cf00bc062885310db25544364b6596561f525b1c83d12ca1f525b0c29b084922361b387b8907320e44464b5f8f02228c4b3893896bb17a45adc4c10b1d2d6639687e496af1ee45aac94716a7256c4ac4b5183860b7a5a7c5e30a992d3655788a296970f3c5534835906a246a5a4c7f70b821f525a3c5bb0a992d1618782dc968714b43124b418bc2153259fc5ed0aa52cf614d842696770d941a44b39863e0b7a59bc83b11552cd639687e296670e640154b31928e256c45282b6965f115c2a74b2d922a22a2595c9451653259c4b24b27962a2512592c5eb0aa52c8e2ca87b888b7116c331488592862212590c349116f20f445b4b1f88e2153a58ec5e30c4923764a188dc963718c43c04ae995d2229244ac8711262225258cc2a106da0aca58bc7f10f252c564b38918962718a43224b11853e25944b5883d106e228c46588b1056a0ff404982d0961f145c57e4b0d84421b7a585c72f006d2c2639286de960f1fc43e94b058c561b8c3634b038c561b8c57c86c71603255c57fc96712452bf613e803695f720243f14af986ee1fd43db4af78c561b3257ac8050fcd2bce108835c95e30f8c1f0803695df2014576c7330fc52bae4888ae992b6251a573c8b315cb24dc48f4ae3835e06c454eca9d000d2b86064835a95bf0f8c2fa87ec95bb014415b4adb900a1f8a56cc8050fc92b5e06c858a95ab0f341ad491590722452569c06d05a12b460d682ce959f13bc36a4acd8a962a0a3f0c7e106b52b2e2f885ef006d2b264028ac78e4e1f92562c5ab00552b0e1f0836095831b5c36f825109c600aa55fc7270dad2af60ba8172957712ec0154ab990a620b6011882d108d209e4138006956f130c36e4ab5800e008c413895310892ace1678ab1928a2abe4b388ac955b21444a988e68e031c0c380802a95571304554c5ef0b0d2a9e1c2835a954b0eec3e94aa386ee1eda550c4710a952a7e1ab858a953b00bc415895510a52a6e429802e953320dc4ae4a97886a1b5254ac4570ccd2a4e03f854e9523070c33b4a8f85fe273a546c30913292a2e5458a3d0ac2285a545c5570ab6286a544c9d10ab62752543ca85139e0bfc4d84a8585da0bcc4da4a83946a2a0651485571459) (ReplayFast.packedGroup 6 0x247c4b5891906c60e2c51b8d358f3a1eda48cc4231232053c33187071a6718a4517491988ae34cc48c87d09a671e9c698ca2b0bae152a697c2cb065e28d4196897f1a3f1c4414d86b119ce31fa685c55f1a1520ae41580069a2b34542114d0b9a1628a2642c2cb065e28d41968c8495c31c443898a330dea1b5c10c876f043e14a4291802b15c200da67ccb7b146133d610f8358859733e467a897f0596157c3c28a349a3b0d8c1ac4cf59a3e33e4165853d0f0a3472679c41f19e6081246bc95511ad2f5600a8cf517a9347600a8a8319ea33fa67cc29b059634744bf8cf90abe28d267cc6b319f1347614d8d1c99eb054405b8cf50841347668f81f1059614f420f8425070a0e1c0a28d2f19fe1acc68e4d2f802a023c00481a10d620812696c04b01e6018a695c16f034134a600a80ac9a4f05c41ac4d25802a02d2691c7a10b2a1ed2690c06d12fd347e40f82cb0a7a208c5414cf5809233d268ec015040a080c3c38d1c99f333e43c3897f002a08141018d1d82da0684126824106b1344e033854e99db107c2128389179704840aa46d9834a0b4a165ca29059628c4238854f14520b2c51886a308e219dc338854b038233b220dc6a308e2005410184a30382153c2a5807d0a1600da165ca2903e2274c16586d90d561e343c289b9146a0a7c176841b179628e46718793128e256c4ac88a51a26346e14d841e9a3306bc31a86649a071aac00a814b1a061292689c36307160e241c382b3146e00ac0ba879d08961edc370865497971f943f38d130be60054655828f1795106e14d86ab0f1a26e40f889d3053e1e1451a82ed0fde1e4c4a3895b114a106c4118c8106c60e241c382b30e0e00ac0ba8d118896195220dc015016602d4028841b056e05d410246d983e2274c51486d912fe344467b8a3505f2344c51c8ce30f26251c14d86b112b6107c4ac8d1786c60e2c1c48387146e00ac3ce85290f6e1b843ba4d159a0a0d6a689c7e50fce14642fa85e119560a3c20f842507120552688c6d9103e321451a4d0f8e261f42556c51f155a00ba686c22106b132061ad8d0508392b76234854e8db30b2c00a8c81002a02d40f886570836105c3588203040a05b40ea827306b10b2e0f889d31452019c16586ab0f1a26e414f86d914721e1451a8add05da338c3c98947128a256c4b388a5115a0b4c0d2829b083e07f4679c36302ea0aca56ec785146a07c44e9806715ba32164bf882318ff15945164add8fde1e344dc86ab002a1e1451a82ed0f260a7c4a3894512b6259c45288ad05a606941018201083605d456e80b68db31aac40887e50fce17d42f085f319560a3c13d841f084a080c1c480a102a90b2e03381f113a628bc3148cf3146a343451c8ce30db232144bf82f90f26251c4ad895918fe28dc3ce829b0d620b2c20f811d06c60e243db81550dc214b43ba4c7f8716108463f811d011133961b1841e990b1b6400a8c8185361ac420f820504060e141c3816d03411b660f889d3145e33cc51a8d0d147218a403386d912fe0be440c8a370f3a3204165c6b10536338c0f889d30f2625144b388ad1292252c4b5894d126e247c4a3895b114a2564672841d0e220d8c1c28665190a26e40d282cb056605d40fe4c81823a105c64049198b76152a36cca2f1a1a28e40f886290cae28a400a807905361ac4102820302ea06940b6800f03aa11a4139827b0942128c21d83a10ebe191c36c890f1466259c38989190cc9343651488111a171f943f385f30e6a32aa684c5eb0fd9341e296814f19c1341608d80f102a9340e225802a9a03052406b812e97ab00545ea4cff946a28a4541855f12fe00545eb41f1862e07c451a8cfd903e33ee357879a99e71acc6794cf98ab215745168a15104233de359879a99e7207c3cd41f1862e0b6c0dd81bf170e1e446798a291506156c2af8a1512fe01dc00a8cc502a2003c05b803708ce148425181f1083a33d61c2838900c533ce03f8087010a25fc01b800f0aca11cc51685df0a9533c6239854a99df12fc21c4ced8a3233ae095803699d314c45154ce7904614b43b94ce5884a107440c836307120e1c51b87b700561b84294876e99c71fbc3f88a3705360e2c20f4ce18e0e1dd266fc36106b203d456047078e121c1a66ec2ff05da28041e489d299b7070c16d4cd9854e0eec1a54cd7954a1f4c66ac3af139d0fb60e482e287d70fb401883ea99a7174c3ea4cd188f6142428b876e999f0f745874ccd84ee0892574cae90565332e2d785b100550e7601380290739332609683ee998f19fc3c98b270ccd33161e9807b05b9330e4fb836714193306274852e997f20046374cbd85de32ee1538cb987560b3a65bc93b0f0132d639a83e10fc932ce1488cb18e6a1dca657c2a1053e2732655c03715e232aa656c3e7195717d43f34ca78306329c6264ca98c5218ac536485192a62142653cb2d0565329621a84c69947198c5d486429943169c5414c9f85420aca64ecae7059d326e4ae87ba99331e7c37187b4992f1e746144c958f3a1ed2649c7370fc5244e4a5891299230ed4646c29f18de0b9c6464c8f8c621c4c6234c8d92ba311416848b591a622d2645c45700ce154a644c4570a9530c6005804d1861321e3d287d298e3256c6384c8585a2320e3bc87d29903022463fc04d06b531f64028b3498f72cac3e84c7998da)) (q (ReplayFast.packedGroup 6 0x130439c86d49157023440f8a3507960f3401b8823145a12566ab8a2d146a1ac42918a830aca11b44bf841b802a128a165c2eb15a5023614d841b011a1fbc1658a2f0f0a28d45ac88aa8597106c04687ef059619f424a8a350d1628545ac8b0b1471125604687ef1ae60b2a20dca31011a106c3c28a35092a22ae51c87f110a71e2451b4495811a1fbc3c28a350fca1cd439987e7006e179c5168d5f0ffa0e2c51b441b8836285404687ef059628bc33f8d511469023614d808d142a22ac51a8d5b092a023450a841b146222ac5e78853084a0524090811d0a9a2a0a455c853011a285420d8a31092a0b2c33e832f083e10943c28787070e2f3c08d81451231214e0468a15103e353c51a441b85961a143408a3508231e14517408d853602320f8c937125102365b6838b146e0e1c1c4802b0822214c165867d1aa228d46408a390f3a345c29489570eea259c27684ef12ca02343e8840f0b7618846b48a2c811b10446a8842508362db40f88387071200ac20888ab059619f45ea81490a4e2b84046441b882210944558d5116da0e24541847108360554676811d0aa53206455872d09292db614d82cb0cfa22ac2088d0b092a108c5e78bdf02422db467f4411990222ac2088415103e28d44118a2d1506106c6b34c81903e28d44118a2d1ad222ac24a8bcf053610740a28c80811b023467f4ce1802a02da455c2cb0cfa28c44558d0307120e1c0158d51146a19fc14d852919c228ba681c8ab14620b2c33e8d03146a19fc14d8a2f0846341c6af4d03865e346a455c1f113a628c424a8853059619f440f8a350cfe204440c88230e9228bc51c8a37145a34bc3ce8d0306c60e141c48387137200ac14f844b0caa05d415988ab11a6258c4b887b90c021f42681c2cb103e28d44118a310cfe28bc24a8755053628b4165867d1ad2107464080151a06065c1024495859619f424a8d15142a35bc5188d73146a1a2c517829b0eda1dcc38383890846053c5418bbd198135ce33e8d0a9adf0b2c33e86850d0228d4517829b0eda0cbc3838389083d345614d8d15070e0e240158495059619f42744d51865e33da68ac29b092a0b2c33e8d14892b0a6c40f8a35092a3542697c2ed1a5d35b606b835a892b207c51a82cb0cfa12541c48387005635bc6b64d718566229e4a588a69adf208c294876f09da2b845414d6d8cfa28c433f8529145e2296383876e892b1254165867d0ce607044524d638b9628aa24ac81f146a208c5168d69059628c433f8a2f083a28b433e8d630ede14a424a4d638e0e052c6b3492592b6249224ac41d0ede12540cb8d630055125610284950ca9214e14d88529acb03c4210485390a61c44165867d1aca0e241c384e9005535964298711059619f420f8423065e28d46b28a150d0a1a2c5188a2f09d21db43b98707029e14bc6b5c5090ce13596165867d0e22214c68ac41f065a339c68a4d478e2219f451887130cfe1db451986f5145d214e165867d0536204440f8823147228d4516885307120e1c0158d570e2214a43b78cf309da28cc3898a8314622b86238849a90a7207c51a8823145a158457048478f3a352c38c802f10a625544238d470dd61ba40114ae1942a208c516881f146a204451c829b0e220b2c33e8ae114661c4c5188d691aca1dbc6b58d27038235741ac4d6b840600546404d65853635926b4c32d1acf15944bf4d65914a070433a848f04053566108827e95c31c44165867d15c235645184d63829632026acc359043e2292570c8111472207c51a829b059619f433f8ae1145d338e2238438914b19cc3388d2708de11ac69e46d9824e0d6a165c2cb142a321451a86d9114a356c6714d538a6228a2452cc85146a0b2c50a8d5b114933ce37c86fb0055247e10c8358914b1b646a981f113a6321451a82cb1ab228b414d841f084a0d8c1c2838b07120e1c0a889b9146e00ac00c829f05da1e7458b852b128e25344ad893712b2229448f87b7056633cc37081750d521a743b881fb145e28c438881a50c821992428c851005d1b666a98c85146a0b2c50a8a390db228b45b48d618ab628a236cc6d91aa6321451a85ff0ffa28dc14d838b1abf107c1968d149abb091411246d99472321451a82cb142a1b646adc32d0ace25fa6aac5db0fcd1b666a981f113a6321451a82cb1aaa26e41768793128e25144ad8967114a22b46ac8a2d16d228a414d829f083e10941b18151056625fc00c817500da1b640fd4d59990a28d41658d578ac22852629c45d18a535566a983851a35354e6428a350596354650a8d4f904635362b08a2c9a97167c6a4c37f0f71351e3db87b506fe0df42ce80229a8b09a413382ce9a8717243ea4d4180aa0dfc15a4d3f81da0ad269ec0371a77034c1ad484d804624044264d398202187a069c0d3001d34de2ca8a2a89d31db427487729a5f1e344dc4d0b865e1e6a67ec121084932161978cfc923300641b08d2b04090b2e165832f065a28d44bf855f05960b941978a35065a25fc6428d0b1472246451886a3053634bc585c7f10fee28dc516838b1616108a697c793128e256c4ac8d1708463454585c52d19ce05245f28b0a923328a469782cb05ca0cbc51a832d190a0a6c358897f1a1628e42b28a2d0a5a1dd469b8a370fe2246269bc38b16e2053c21149198dc21e4c4a3894d1292256c49b894b12b2) (ReplayFast.packedGroup 6 0xd0c5198db58dee1b546da87c89b8b1e4c3468dc38f1228ba6e0c783146936fe03f80b09b7b14e44174c79875e0c2463c4db5894e36d26ddc6471536135c4164db98de6008c4974db780fe2c7a6c7c1830c560c0c3c98947128a2dcc5bb8b290c8a363c64f4db58b2215ea6d9c07f0a9936c631b8daf8a6e23b26d6c1ab03522a726d5c71318f731ec3c94da98632369e03f82dc9b4b0da46d1c17f0565368629c8537017e2a726cfc8df108936765168d9b8aaa28526ccc83b12e1365e15a834b12520ff4070803d0212031402b886110dd36561dd82d09b27145c23d4d918c8a2a6c372882c9b1f1f543e887190dca1b9c1b58d8d877e0ef455c4d8b80ae001c4314d8981822ad26c3c8611091361645a82ce9b070a844764d799af2030a6c0c7a90f5e2952433c86710a935fe47689689afb18a447649bd937a16f44dd4d7b90ea04f26bcc86d153535de6bb830905fe264a6bbc999060626d26bacd7505ee0c0c4d84d7593260bb44ca490b86ca242a51dcd751476292c2e58a3c947717042e28a3a9aeb298452485bd14a935ce15382ce9adf29742ca8a509ad717cc6b4c5f5006d359e28585150945357e1d5836707f5356e1108cde9aaf355c4ca830d12ed355e17c82f712e5353e21a858c9a8f277c37189da9a5f268c2b0899a9a5709dc13d81729a3f071c33d4d1b99e61b5268bc0350a221b7c48482229a2b1a6c3384d0b8f461e7c4fb4d0782761822681c515090133563d0879f149d308e3188c22992f335464b4cff875e0eec4e74cd58faa293466a4cc7998e33b653c86e314d5337609380da998f29e46098a6a996f32a4653c6e30c85325e4f38bab1399304e3158642949b0eec3ea4a1b94d626bc5398c1313c9259e01885fa92b71d3c3ac86d492ab1e8c3ce89fc927324e44aa85610ace26124aaca1b0aca25f249cca5d131a158c5114937927224da4a9c953132a0bc44b94953860e0bbc4bb494b94ae15944c3494394ae16545264939927228f42af89849283021416e493f8f421e8c4f7493d847e1b5a49cc5570aca260249bca5d148a15644c64931937e26ec2ab89c69257009c06d45458a8a0b4a483c16f120d24360c18b1892170a8417d81830565242636a82450dbd241e120819a9203060458948f78d06329a464c7f3192d008e4648022910f2324443402f920200ba421c9011085212e498884a906324c441840079262001a44fc931113d215e4a18856905f250c41748f3928623ca43fc94310fd219e4a1886690c3250c43048419286210231dc9550c7523d64aa892a91c32554470489392aa224a42fc95510bd230e4a988c29123254c448488192a62202472c94b11c923b64ad8cb691d7256c47b48b992b622e2471c96711c5213e4b3884e91a7259c47a416b91a605aa45ec8d311791416483850489b724dc26d478192821e02472c93d0f01238e49c878090f724fc3c0463b921218ea43cc90d0c752166485863a8a7723b429d485791d614ea282c8e50a09136e47184da82d721ec0b5484f90f205aa017c859005d212e42b802e8047213c01148499092008a418c84b0045001e4188006905f20bc00345738f3e15ca588c2eb1621328e3148ca296071e7c5814cc58c52331a5dbc7f9176d2ee63d48bb88cd718c43354ca5866633da640c3331a49313618c8cc498231a0c6264bf590222f7258dc81b17e92a963d48aa495f31e7457c4b078f3a2c1a582c79f160925961208d2a92b3137c652492982760bf41fe48b1820616e4455c029074d101e2608586811b02341e583cd006e22ac203829b179e1a746b58772905311e433d449582a2189a203c8ab011a0f244e983cf14720f2c1e68037075228c414d849512520b94197832d080e0c8c51a897f13721fc43fb829f146e28b42928829129622c4168806d1452177c63548298fe228dc4ac87f7145a25ac4b28b710dee16c451986230f4a20a24b2c7750d62252249dc95b12762c6a4acc7110e261dc437b8a329253125414d88ab011a0f3c51c83cb079a00dc4948a2d0a4a25644b28a350fe228dc1c58b71084e1dd40a886b117ab25fc4a4c567142924a63fb87f3122328d4456c783146d125651888ab011a0f244e983cf14720f2c1e6803709e60ea424a8a2d0a4a256451a8c1117aa0cb4203832312fe26e414f88ad125222c4168806d1452177c31248ad853e0a6c51887111a8e1c4c68f87730ee21e4c5198a150d521b844a38949128a1bdc517895b1296259c51b8629122225ac456879d0c861f5416782d1087a045c034c06915c52f56608808d07960f3401b852505360f3c51c83a912ca2f546408793129224a64a5896b12521f4a640c67d0cfe2b843838a2e982302341e489d319ba0be44dc897f070a054459e4bd58e221c4c3b88cf3146525961c4814f084d25661978cfa892b1254197832d1ace28d224ac495146e1e0c4b24495811a0f2c1e6803712b212525b6c14b084d125651a85ff0929259651a85ff011a0f2c1e68495006d256604683cf14721e7414d88ab07960f3401b83a90f0a1abc491878712ca1f4c4b4895b12b22b8437087b50b221654515858716171464285877295c31db4286877492cb0a6c04683cb079a00dc4918a31079e28e41e487110e261db451986fb161a06840ea81fc92531e7451b87d30fae321c3d385bb146628ac2608c109233))) (q (q (ReplayFast.packedGroup 6 0x2ca458b87d10ac22a0c33e86870e2233e450a4003800628e2301c6290d06191a001c003145913de2d0883111f5000e368800309ee267229dc2e51aee35d418289730aae37944cf44f7867e255427b451d85420db429d44f78a3a180c17282e905f60c0427b460385420db430189d304c614ee6a5895d12ae229c45b8dce84c715ac150836d04c61f544b58969114e31145a988b905a231741a5810f0b3a14ea131c56b054217141318a290cb32d4c5a346038ad60a8432c8b810faa180c31f863a8cb311944b5463f9a962e346a0463b8b8e1724150836d04c625744ab88a7116e2ca415a834b06921f4c0298b6684c7171c2e482a106da31743db859d0c7620b44268a9b125a098c3e9896b12d2229c45c853b0695098e150836d0e36098c1a486f11176229c486463b85422c82302cd8700ad180e4bf82c90ad606dc51485bb1bce1f546cb8a008a3b15ac282ca350606141458b85650ac22a0c33e868712fe28546fa8a308a0b0a841b68947128a2d4c5bb88b9165231746a5834b0faa16742e4853a8007000c4ce44878aae37ba001c33f0da22554243800306020b941d783bb09ef274c500897f1bce28a46f88d9a89b71bbc20844878da20cfc4aa8003060628d209ec2990ee9000e00f84650ad622ec4ae896b027a317445488a30c0220e41dd83af00061f42232c8a7121a1042001c56b0006274c500831b08c9000e1de83bf10962a6c438800288cb2e7c51881df8d321e6a001cc5d0b3a0db43db8d4b077a0efc150882d108e05fc11886ef046e0d3406280470002000c471863b0cb2197c0f041b793a625fc0b4cdb3145104f64ae81b6803f0db4150816912ba229c15a8961120a255c59483bd07760efc2b58a35027a007c2cf80e70ac2077c304844389ee2ab20efc5650b76274c5418db312fd04f61b6895d114e327c0bb890d05420ad46d28961120a255c59488b712be0ef41df813d0b3a180429d882d108a1f441a68a9b11221c64107413d8aca0ebc1de83bf03be20b443a8a9b027a171c27b860883bf15941d783bd077e0a841b681df0fa2110c28e87190c12363c6bd444390962a6c4318d8f00ae010401e88e50d860d320efc5610aca0ef41df82a106da171c301884b10662a6c43188d91b1e015c3748003008200f422188e5069a1b1426d4169877a0efc150836d18ba352c3db859d02d2229c41b8c9f1b4a0ad44868177105a213441888db10c618043028a350aca015c001804111ca2a6c58b85570ac21a1c2328859108e1af43e8850512dd05a60b48565146906de4b588bb18ba16746a583bd077e0a841b68c9f1b4a14ec0bb882d109a0d3454d88970b8e083c42387d082d305a429e8a8282d325ac45d8c5d0b3a0db43db8d4b077a0efc2b582a1090e18043e88847036e0d34118884d112e24b410786f102d22d7c48641b78fa20ebc1de83bb077e0a841b6853b1152228c41c88e30c7e05fc377823710ae0314000800311062e7c42c88791086221c0db81de910700bc42a88591082197c0ef485790de21c4420888510962e7c0ef8167036d18fe416884d1062220c44d8a9b125a21c45cf80c505121bc400081830c7e06dc0f0453b8542369415a8831007a21c4062448792d622ec62e859d06da1edc6a583bd077e0a8430087d1108e121c1a68231109a20c444b820f0002001429d4487877a0eec1df8047018a21bc4388841110a215c4258831000a2e7c0bf8da5046e06dc454883903bf07840ef848700252c866d282311642228a6facb1f177a2dec03e8731006d37ce361820e9be31ab43cd4def9b4e267a368c6d1137137b634d8b7a9bd718bc316882a8da31b445164de982e2088a5a3c8af12d20b443ea8067168d379e1988de5989a01fc2a682dd0bd2378e1e880369bc3284c1d589e49bbf238c48786449bbb11e401b4ddb8172162a6ecc25d04ce07826ebc36301720d2a433c2d11a8a219c0394895818a22541074dd58c56290a6e9c2170dad24461b2813507f9227e01e80c510e2227c14346d18da21ea451c46d1922222b43688a369ba304842114dcf856a038c1a54d918d92134c3664d8f90da224c107834d007a0312381c94712a22ddc45c883b1b9d1b4651c82a1133a28d41818789145e060c34689030f260d8c1b2836b06d2251c4a6894514022dcc5bb892510722ca415b80511b1e16ec2e485c70da21f4c55283a9077a0d044e98a9b10a220b444c870314661bdc3e485ad158a0a641448423083e078418c81a502aa2f7c17147038c561b9436446d1933a1e2451781830e2236445198dbb146237443e4858b0b0e1c0c38080cb019e130436884c30346003c0b981c7006d36ee0c1862918221c7c6dd4d918c561c6c6c84d8f86061e24517818305421a343c9894716ee0adc02889451652240c1b28a0106c6363c3e88a330e22374437b87c89ba31f0c56286d50dae160c26084c3047e084c10b800f006e2f7c0274dcf85420ebc1b28dce9207060c3468903193d365e4b8883b12d222e44b588a705420ebc1b28d9696cf098c5b34dcf856a0d2c1fd892907fa00f4070828300ae218442a4dcd8a222562488c9b9122228b26e5c4710d36371e3928670922328e46c089111b8e17045154dc9860636961508da49b8f26741818a2b146e37144a3894516ee23ac59487d50fa21c443c48a2f03061a3464f8d8f06c6) (ReplayFast.packedGroup 6 0x24ea1b9c3731b45395e1b982b3046708cc1fd4679838219e270ec0af1c3a153272ac21f06c1394e27f86629ca3019c0574d85835a3612727c2730dad393613e83f09587087c5614e4b86ee1fd41fd43b3853e0b9c1d9807105a139262f28e47901e1f8a602c2e707563012722c7d516d6216a6f8c81f1be1390e4d087b69c8307343394e3f8e32214208bc3c305a2045c3ea4e3d86b209cc1124e3b878601ac16848c18b821e9c3ea8579075202e41ad4383870620c44604c9b91ca326a71cc4fd1c6f10ac2574381906223041c04e3581ae163c36983609c671e4c47189449c630e2c1ac4e2f870a0d62488c3ad1221350e3d483bf1a8538b60df83d105c135161e08d450fa538ae10f86d69c530ed41674c698f5231a2713c79d18dd30de3468183186e1e4a712c5e515dd18be316862f104d388e05b80b3023a055a710c3cf101a1f9a70fc8e312ad387609081568f7b1bbc1bc87bc98cb06146324e1b8dfe1bf40154e19804e00943874e178d5a129254ec45f08c22a7270ac8b50f01384e29684a29c2310cc2404e0f8a5a189a12fc35b04860d82106c25f02c60832706c37705f6060c705c913114e1914704c77d0565381e09081529bd70f7c1ac4dc59b8a190a6e1c58b0b1e040c270802a9b6b0df437787b69b3720b46c74d97824602226c7c4ff02322a6a5e8c2d104ca0b4a5d2c1c3063e08024a4c053054a0ad202ac37705fa229c48982bb05660154029877d0546191432386ed0dde10f455a49358d560054250477b8d1a1e4a390c5bb0c391946390836d0ca2240c51a4651945e194431d833f0e421ec43bd839f10460eec1d489350036252258dc151016d25261cf89d312fe0c640a88425016e092407f83a4926b18ec19f87b1073e208c29689d312fe0c640a884250c4e092408183a48ca3194451a49278b9a2e7a328c33f0e421ec43bd839f1292024400b86510c75240e181890291f31c94339477b875e280439087b10c761e3c41183bb0752274c47c8d97002e1dec328c8230f5214b435384a50ca2112c3b587750e220a64015814f0c4e18942c885bb18aa317247ccd9b13a5214e2928bd09067159c2ae8a448ef7252451a4721915a0d021b4c5cd0fa10d0e2958626868328d41d7863b06060d042dd8a3714022c6c5b883431206370a1a1ca37102e0c0c1d783bb07520a841b1836b06d20d0c3c48a2f03061a343c9894716e62ddc15b80530f92169c51585cd10b236346f5864509ae191a348c9470f250d06181863b0682240c42944d185321dc21a0c303075e0eec1d48363068220dc3c9867d0d221a1c1a18a15146202442af852d002e2e94514434186c60ebc1dd83a906820d0e51b897f13a6280440b8d9686830c0c1a087930d1a214a1a0c7a912d61f4449388f906820d0c1b4836b077a0efc15089451b1e36d442c8d8d106624d4268877b0a7214dc4158177109e36b439084a90d9613642bd4db58f5225ac3e8871111f20d0c1b18719146e28cc40b8db49b1f0ebc19f855f146e28045158a29102e175c6c7485390a628ba702c15f045a083a701c5d71b6538060b081889bff039427b46bb8f5222ec4b583490d761f4a6dfc1511b7d37f64ab88d30aed37ee45e89629b7f0c646df4df9906e2c5a6fbc1510c4137be2458433089d216e42d85d49bcf10dc287847a9bc7178c6e7c5df006d371648a887a9b4b060c0f14d9b92fe365e0a88319084136560a88c409b1f2c6c2d38d8f0b16052406d804d16e9079e0f381e304b20a226c7c5a70bae18826bdc30305f6283a69fc59f06e21ee267cc561136d2c8611d87b68c7718ec4dc4aad87a6378a423c6350352199240ac43509be113a31dca390007000c516451d955a04fa131c8a70569000e001899c803f2d4c4574003902a007c0018b21103e18ec3d48847140228ac17d8d970a3a1f545c082630b7606da31dc3010f52211c500863b1b2e1f5231fcb8d18b918ee18087a9054218fc423863a96430ebc40f8a0093432e3415a4815803e000c40a8a368e070ebc3ea453b9b66263a282c50f098d121e5908586803f28d4516801f060a0c0c4b98d7505ca1c0c3d485051342121c4234505860614ea243c3a9090d007e4ce87030f52007c42385048d872d5462e401f8f52007c36147038e0628d451b896b106e26741818dc496cf0ebc1b2892889a315e4268857c9643049c2c64aad909621da4b7c1cb0cf524060e282da91df1a1c0d68793156235ca443c2a1110d1c0e3818a2c91371a545bd488786d634fa441c4d910591c0e4ce87a900061c0c3ea83af110628da381c7a9000617242e38a37146a0c0c6e28703110720645004003800626e243cc36f0f6e08c41a44859877e0ef454d48578dde2402421c2a71b291b46033854c8cbb1374297454786ce04ec1fe4003800628e2232c5571491000e4ce846500061b4417483010a8e28b419f8955108e275c4c188571a6e210a2a3ca2d08ca0c0418182e905ca000c36883a905420cfc4aa8a351a6e31744ae895711de2ca451585c10fa2274c4bf879b05ba019c03f8a290a62366c2a388e50d3e197451848578b7636cc51d4465933a1194516456f928e251445c8b29069615bc3ea446580060cfc368895508c9211e2ca85c110873174362cbb30fa911963618a2b0b2a3174232895c8d8728ac51a85950b8231744ae8957106e)) (q (ReplayFast.packedGroup 6 0x29527efc79d0f4e294a7eec6dd0daa09dc1114fdb90be21927ecc27504453f5e7518a7a9fab1ea43ce83c90f1627ea7e9c1ad0d12199a7e8c50f086e13127e7c5a90b153f3600684bf04493f2e25d802b0b52032c2c54fc98d4219ca7e3c08505c53d860918f608ebf18843af861e9f8b11e42a54fc38d2619ca7e0c0d106bd3efe10c86d69f7b04a42a64fbb84fa04b401b4fb98d62359a7dbc1510bbe152c28488230c493ed62ef8f429f671c4c4e24f2f8d623cba7d8c12d1f5f04942c5488190463af243ec88110f93eb61f38fab87ca00da7d4c1510c493e9e35887749f4b0a343b84fa387b23e861eb80369f3f0a6421347c38f8613446654f9d8106003a7cdc129009d38467088f9983f2005a32ec5070cb93e5e4b48aa49f2b01d40074f9386363e46095812d05b93e3e11f829c9f1b184c0a78cf30ee12fde0df8bf69f1710143cd4f898d323e027c3cc6917663b8a7c2c1bd04013e0e0e5867298ab1e7c62a8c989f0304b433986710a2a2de27bfc24d06b13df622e871319453dee7718f7997661c0a7bbcb531dc50bbe38982ee9eeb2ca446987d50fa215dc13484fd17fd3dce18d82da994f18ac6534f718f0e26e27b7c6ad0a5a37c430e8331065e005c7b6ce17094610cc5f34f6b8d5a126a7b4c9b3054e26c27b3c4e1098d30661738c189c3f387c3da4f6593e6060c4cb4f63804a16e27b0c04d01b53d7e3f38f330fc534de69b8a2c9ebb0e842c7858701ee13ac2dc4f5b80fa15327acc1bf05b53d5e0ab815901f200540594cdf843e337a7aac0ff074d3d4e18f836102e2073a7a8c12b1e593d3e1f28f469e9b0f641f18a1106ca27ea7a5c5f31e931cf43f14f478e7e1f927a2c5f31e8711b42a54f418e6600da79fc5e50bce3cf639a80369e77120479cc4a1094613942294f3790163cd65b485e10a9a1f8c2a58f3382522c3a798c01504093cbe00a82029e5b09ec01b4edf810e15321a0c2af0681230e1bb88c28ca30abc3284003855e000a65bc2f11dbd319635b8cb68b6b1b9c63245b38b66009c2da43418f960d02461c37f118519460eb86508adf1ea42b74e878ff23a1a43cc7a310f1000e3e58002986f0c0c61b45479002151a66bc7a919ad1c0e3d487029cf70bec73d437385f60dca69fc7a31a7d2d9e3fd8b669b631eac6d84d178a32345a615c63118553c663d18f1890af1a0c42b4eaf8e623aba493c7a7124d389e3fa8e26949b1ea45264cd98f523362795c7370cf538b618b8e2c9bd309cc6f44ef18a1e3bc2748c16f1d21365e0268d9697a72f4c01b4e85809a3a12794c30f07aa0b6a793c3bb1ae531461738c509e4b0acc15d82a500ad3c8e1ef82da9e4301fc18982de9e3f002c06d4f1d96222eaa78dc5c7173d3c661b687b69e2f0ed474d4f15847208d40f04f1382de0672788c83f00260792787c2210dad3c360dd82da9e1700240314c278756309a12dc3fd0802096c1434f098e4e2044783c3cf0fc93c1635984a49e0700342294f01853e0b4a607cc0f03652f363968bcc9dff1c7c58382651de92dbe1698b6f03c50b2e14f82ca9dfb315c3e94efb81163992708ce171c22128a77cc237047a100277bc235050d3bd631486649907068c0b948b586121dea177c2ef076a18a434181ad0cca248457288b512da320c7144ef38ff616545e38bb319292f1e3fd85c1178d3bc621b847c9ddf03a41fe4eed85e60b52728c0511ca13bae37086d49dd305c41b04ee78e3e2c1a772c96b0fa13b8e3d183670f6d3b860ba8b129dbf0ed45694edd8986161a548c69715213b6e25385869db32cac6434ed7846e0fea0fac2e303ea0b7276ac0d906bd3b4e37186449da315dc35c87d09d9f398c1fe4ecd81b21632765cc430fa53b2617488f69d8f23b44578ad29aff14c46bf8e6e9d8b02dc05a8049011d3b0e370876e9d83128c70884a49d7f0d9c4e64ebd85361db22a2c77f0a893aee4e689fd191e27da732c2df1cca0b7275cc2210db90e3e1c6838f00553ade1f0873f0fd93ad62778103005536f629b8dbc9d672c7c550812b0bbe00dc3988dec9af315f42bb811101ca35e2758c913114e38243234eaf8d3a3ab60e08672983f1bb460f48c386da0df41e288c310893aae1ec87e69d531d0c753c3d70fc93a963e98b6b0216097454d4ea39d4228443fc8a7e9d431fc43ff8a12997328444fd8cb913c53a7e29688230c4d24be011892f0de13a763208e089d370a7c17382ce9d331ebc4764e978f4e172c3e84e9589be1312749c0f501b53a4612082229d1f03e42114ae985da0a7c57487929bb306ac6ec866482f306040bc8ab49d1b05f415182b69d17021c16e4cfb863e33ea31fc63f163138ae39d8e2a9d131cdc3f24e878f5e172c63c4e858246022a741c74b0c453a0634e8b849cff17b42a64e7d8bb6391a73dc365054223da73cc5cf0fa939de04382e28ba317445cf4e4f9c9e073a73ac1490849393e13d8e4e9ce710843b2841c9ce31c4c643462d85021dba21ec43d0c5a191a3b4c769040939be3d385cb0fa92e9626087290da904363508ba48217042c08687d49cdb0b642a94e6b8fda1d3c3f34e69863201fc5c34e6787be1fb2732c279039d398e5a988cc9cc30c640a8841c9cbf1e8c3db4e5d90220f543f2425984ca09620b2c16502ba0aca12cc25907f5396e01d8ab49cb3161436d4da38f3e) (q (ReplayFast.packedGroup 6 0x42ac8775099934a298c53289db1ce2310c6474409a1321022879cfd7215a426c5178647121e24545948b15129a43bc3ea90f10a7e28cc6158a30a1e3267c45a8a02a1df26bc45a8a12a183192c86050ed92aa1ea44fd50eb84fa09d436b50e9935e29f44e58303135e29cc53e8ab313c9430600684530742009c86050e792aa10262048a7ea1cb208c3b850e38b76191c48790e19652437e3ea8a38a15b42b453e50dda13616ec33e87710fde28bc323890f122a2ca44a687d5135e284c45a8a7ca1b7243c48a8b29129a1f543c98a7ca183430486cc12d024a1622860c009218142be00189fb132e27cc85789f6a1af03cc06d50d58c7627ea869ca8b144629142aa8a5ca187428c53e90c314fd434631d89f8a19f2ca473850cd998e42ec3f98a56a19729fc53b901714e143261508ba2a18f18c433250c5946618c45184f339e66268a861c7fd14c1430606d858ca17f0e842c64fe1944e26bc53c8a7f14d6292453989e51322117463281ad00da0bd47f0890ea17b244c48e90bb217130b64b58913123a42e485d8a25148e29dc6168a70a177426c85b50b994ca28fc5318a1d08ba30aa85bc64718ca27140c189a8a16b35d43c950b394ea299c6538a7a88131e743d28a76880b10242028770a14742cc8518a7aa1671fc43fb8a5ea16329f44d78a7914fe29ac4e590af8dc630da7ebcea11fad42b653a8a6714de29ec7388b9718c942ae5758cc6a15329943898a62a14f203c30e5095801a4254852c6ad0d4a1142851c7f314b9428653a8c6514cd427e14e88250ee142765348a71135a278c4e48115853e045284dcca914ca18c453150998f3a1e7c53c50958c96425284bca450b8a2972232ca6108ca29f284ac3a10b0e424e2f485d915051566514897f0ab228b2848c2ff211f0a7c559508d95462802845c3a10b0d42263258452a10f0e4c015508589ca1132841c0d101fe0d7a840c4eb087141fe015907d8976346a83dc6d70df233cc83cc38f1f8141de094812306c141d613c83f0a0e7048c026808ea0e3009c01483a4a0df060c17d81e2a0db208c7d44b278cfe3bd45938792a0d706ac38b86648687208c1a1506989ca13ac313506787a21092832c29b0d3a080a831c363072e1ee4750cea1141e1fd453e5061888a127c82fc4dd08713e160c68f84a0bb1cdc3f646978ce219ec34b81cca0b7065416350438a96153423c903180fa00da1e3c8c7078d409634b86729b1302f46c4467588e219d2811c27903993f1e2f08c7c9f5720443f24d6980ee0cf23eec12706c208d412182248fb717cc3ee87df0fb635a40e582e32086152468f47dd8fba17cc2fa872d1f561f923eecfc70fba2cd27e3d03d1f8e0f941f38ddc9f8f40f43f6866f1f8d1f763ee87ed204a0fb482585528fbb0f941f387dd20623774007902320b30b6433d505786da3c646fdcdfb06952b6639a8ad8a0ab06fc171505387ce00da828c1bf05c1413e14781faa04700dc23990229fdb1d047f6504d80f60b82825c477001d40960439024a087412c7e390252086003a825c3e71ced41261bb83fca08f3cb433b504587a60f446ee504388ee19ea820c3c906b540fe13787709f7714647dd503d810a154a81dc73b0e7200da81cc7730ed6092c14e503790fe212281ac4c31fb940ce1888cdaa063072401b8741105140be07d8152a05b1ffc53844b18962146c27284389bb722341a585911bb540561b38547202a233260aca1d144a288460a89fea0572d4c69150298ce6072c5e946758d4619d2813c50908f52d565aa888ca04b1d043a18036a04735ac2a94fcb8bba3f2a810c72b1d4b0a443b74e3f8e3638fa72dc3d90fc92aee3fb8002919f32d47a087e490fb1d943ac8252872f0e5c1ca802a84b3162c2c380d1157506d61bb825907f60acc72b81d9036a21f40c448838fea1e741da865f0c66396a11bc3770fea1e74467895d12d6392c1fe8af918de08dc75280e91105407e4848de8a03b0c8418f8016923f0e4448f501ba03625ec1798976a0370c2c17c89ce9c0f189c703861c93df1eb43d589ee9cb70ddc173829f0fa625ac4b48971114e31145a9883b059e0b446378aa31cae0ad40b280ed09b2396a596cb2d121940661218226a02f1c4c63b8c22a02b2d4c5914b5f921618a45af4d938ce6364c33b5013906e1e4a10ec21d006d40463a187e4a01f1d8c310500d87120e1c015500b8d2a2f4a804c393072200aa254c4a915712c063158c170dc62c02803c3c905b540163e98b6b17fd3b5e11e8ed6846708e411950038e52400639580369fff1b5436e82771ffb1ca401b4b238ad624fc5914ffb9ff626943438a629ff719fc34689a69ff329a434689ac9fef3dc44e3878d14cd2ace34381ad15661e4a7fac35906b63fce10c8ff181a200aa589c67f030a2c4c11e82b29fdf1a6c3978fed88de19d27f5c6290cfe190a61fc31d187d3b4e3158ed29fd30c746d3494985fa25227f3c80f16d13f962f880369fc71f9479682e29fc32c545578fd30efa0b4a799c9d9035a2962741c251049e0b1a6ecce631dc521d642f8874917f1c0436b47498e923a0a36cc2df0cee3ccc33943f781ee3d8211ac12d0db1045617481ad0d0618a40c18647121e245c58a8aaf111e2cdc77a8667059e0b4c6ec81e105660adc2808115046a0fdc0758851117d3f7e7ef8a7f0f42) (ReplayFast.packedGroup 6 0xfc4006800b07ba055c3c5806305ae0cf477d50f3875209d413783db207e094c3f78175213628e484c8647121e3ff6594913a86a7101427584550d360fbc8a88435086643ec8ae86b1075210ec33e8ffd1eba163c2d480d706ae0d4c0158ab70812426c2a5915f02ea43cc1e4906d226e458c5338a7d14ea26ac53789e10c8e45965d48c8ea2c728e48b0c7f1146d44de84d90ad226e25ac89d515f90fa094c81f8753227b146c01b4ffd87de454421a843321f6457420284eb08aa125c21d812d227a43ac7fe8a96a27b04b4849913d006d45761f083e3006e17bc399851aa2b71aa4358844e8f7f04b43df4dd59baa28fa8acca6d1352423c4ef50e993ca272c14f90e8a1cf439c1f88129025a1542873c3dd21ce152a8abc5eb22a62c3c3f15155a2aa297c53d8803142145568aa8a0f100229728aac7fd0ffe281a8a9c5eb0a954546202914f8c962f9a8a6c129006d0fbe32583eea29723244f6514993f231744e3514785ee2aca8a2c5a9005544ee5198a391ce228c286cc03321b13ea64098fa887df0fbc202913b0afe44d40968be7001a345c01b5143809e003a8a0c36d06ce26d2477c9fb13c629c453d88ef135944e64f9888d141140fe13e903ea203440452f87fb142144063fa87f3140d436601a83f28f7f00cc09289590b1d0fbe20283a121f62f9c00590d92202163c89c812d158a1efc01b83ef0a3244fe14c90fc8f7f09f413787bf0ee144e62d385eb0f062a0a880c40509d6115424b8be721f643d41d0843b227244ec096913f220200da89fc6ad227b09bc13e8035025a44f42fd860d0ee144f6137827904fa16ec1d4867d0bae19ec2dc90c3020203f485690b305ca1ac43b880b7104a0f446ab513b880a0e845f3800b21b2163a89cc00b21b2163c09685eb0bde176c7d685b9011e040407e80af0ab1436607b812501b510163258404957b0bcc3c94405957a10141d086dd06ae163255ec64b1579101e2038036957b101455e90d8a26f244c41b86470f26276c17c8986a1b30e8486c9135006e345c2c3513584fa1b52202c64b080944ce6218e70a21f2b5c8878586a26300dc2888ecca25f05940da512d94fa441c3c9512b9ce227d4150836d0d763c62894ca7713c629c464789aca24f0a8482b4ebb93ea3aec4cb5125a186176401b4d619ac22852891c55b1429113626f8435089944867b08588a23f35dc3c9511d93f2271c150834aa23729f453a8a23148a29bc738845d2233310c615511785420d941a542d7815e0b5c05b51158c7627f2889ca0d1ce2282a888c03507d1443e21a800e9ecb3d944d94fb39f66270a886d10b14ce29d453d8a23148a29bc7bec6e31ef9442e3f89109948e156c512510793ca0bb44e551059492289c2ad8a7ca1df29ac53f8a49144e33b4539845d1945439e2f48036a1b7280c2ad89fe8117013404550a18fe2428285fc71314e142f624984e50a5d10161d090bf080a42f43ca90bf074210142c390bd21b6436440b803721c717a454150bda1de1f227f0c58d081703640074405a17e436c87190e708120cfc1d090d921f60ea421d867d0d5a1abc34c8455003600dc014858d0b0e17a42ec85190b761e543b8829d08160f243c3840520e634b484e80ad1fc242f44b587d522071fcc51650e38742436484590dda12600da86dd0bf0742436455e83a9006a09f41e583e104ea09bc1ed858d0b0e03641a980d1001e436c3c587c90f0626e45478d138fde16ec87a867d102e17ec68990dc951f2a3c4f082e7141d2a3e5428a8ea1bb28e486e896b0faa1e9451950dd988a20dc3c98c0b13c1436e87d843b12a61114015825302ea1024356869b0d6243724a9c5bb0cfa1dc43f78795104a175c30a90b312a61a748568b6394020bcc4e9495385ca006c762895316c6283a859c40921b6331c3ea896b106e1e4c85950bfa1c642fa873c3a121b2439a85fc3a121b242fc49580370b0e44063569092a1cf2aa401b50e3a1f609f413790e721c643f640c8770a1c700c41d08abd0b1a439c2c390fd07d624ac137827d006a43ec87a843b21c543fe87f87a90f4a27da87fc9fd0f5a29e2871d0d7075219f43b8869b0d621fbc40b909b0bf6153c16b8f61004a03d40ce82c7137218ec4fe89f713e63d943d290e2a1fb00c41eb87df1e3f1f243c5839d01ea3c7c22950e7874216348738586a1af012c86b4d0b9a1627ec3d68a76a1cf00c4495849704de09e413e803521f643d421d87710fbe1a6c35886ad21ce0f448728405081a17ec2a7804d21fa365a873c67d07521f7c3f790ad21ce16ec1f590ab104a1f542eb861512d620dc3c982e505be013404590fda1ae02da663ccc714fd24ae2288455001624aa87dc49309ca115287cc4e50ee10e8e0138029074543d6245843308a1406e504837713812d9653589cb13ca26bc5398a1319da0a7c174837711ed2d8e7eb840916c62d9453f4b63a03643d486d894516c6331a5b2cb6521e943062b28990a12b289c2ad8a48957b425400690c1157a193c87c803701ae04b42c4895909761a9c22650f984f243de10d81729a3f0f8c01b4abda1824254006843b08a60e84228802909ca122c2c3812d1f7600dc68f86ad025a00dc13783e10796086c5bc8abd0f1605cc35881a2a1eb406c3c950ef86a6163255ec6b107523ae42048fbb157a4372855ca7f14d6))))) (q (q (q (ReplayFast.packedGroup 6 0x3b3433e8fd7145e42ac2c385d9001e00dc87b81c505df28c44ce8a0114660bbc4e950ab9fae42ac53e51c99d72003a2c4c0d70bba162287bd0f7006d471e50f855b148147164f08a0f076a446a8e1c30918f5429e2ed90a6a3831c9c83f51bf8c960e824b3c03512cd46f60e582daa24344842a651bb94c6269c505890b138546e650583ab13b90b8685282e09aab202c6aa42e18c960b827bccf79111946de4aa87b8a36b25543dc914113fa26cc71389e696ab2d548d9c79323630c244ce4cbd835a32f28d7c7b9228227c44d98cbf13cd46568a09195136546b603d8036a02725746bb9012a30b267417b8309139d45c62eb85869e3f44a4621917091ff27dc4d48f1f13bd23163b384248bab1c4c3188c2b18461f4413284ff0232212c47f88c50baa0f1427c899b0ca226da419d1851066157c50b51ab93d20ebc4ff51a981d210028b3c7d522ce1c4c8d151a785ca0b1a8d2c04d001d37866f089fca34727d41d78a0aa2970ed44f35097a12e29f2614cc2918d227ec8a589f0a3430db455289b0a33f0a2c1294f1f854e0bdc78f421d843a05ca8cec4c10bb2161a8cdc58b0b1a17bc4ac5199946a465e514855f12fd083e1a6834b04c2083a7b4c7a31ed146561bb89e69acb03d46b25193838a0b8a6cecd9d14513a3e07f8e8ea323033c0074187a06e061a8c6d18d13a5463e15389e080930124007518d875628028c5c5eb1505462636a82770db94606139867aa2ff0bb41828976a2df27cc55289daa2d727d452689dca2cb084c36b513981aa003a87ec1bf05b60b8c18e808aa17f1fb484f8586a14342fc856509f8a262562845c6b108a135a64f383b513990b865f38d6905c12e860a48e9e95d73d9457542e185c2400c5d082e09ecb430c31d4aeb93f227cc4cb8f6513f626cc4fa89fd06062baa7b4c36d06993c7e1dd8ab29b8b087436b4aeb95d62c5a6b4c3a1090d216624384bb006233942c5812b0bba013c42c909e99cb032c06a88590055331e17182db1ad2003a651c1ad164d30a65098a03140e43b46144aeb95d6180a232c58708ca16325d0c3a10da921666e9800e892f32bc7b4448b9486296c8b38b80881f0b6c00781c5006d0b8689c82d7087619f41708be7211616ec22884930d361ac422983a1004e16347b080b9024e122c40b86270f923c7c209878b06c6103c87e82dd0e2228e44dc8a3521fe35d424b891b12d23aec3ec85458776274a24bcb7316ee22e48b68c9f19b2276c0c1899489172f9c228845307421634013848b15063d842a74465824e435a230c78b0c750b8689c82d7087619f48b785bb08ca17742eb8451092e124c34d86b105c211842a28a6714ea26ac53d89e114de4594632454588c2458423090ff194e45fc1728ec502a2325c8a8896b122646045174461a13643fc53589fd14fa292453f8cc719da29cc4d789e5054e243c0d682f71b8a2c5455785450ccd0b8684d85d70bb217745f385bb21fe10ec67282e122c227e45338a75135629ec5378a4521421b8c389890f19462ca458a8aff08be11843ec88470d9221641a2882b0a6a37121d1c55f131d0b8621d8be70bba17642eb8ce50b7643fc1708a6714ea29ec5378c650e262e82170c43b17ce17742ec85d719ca2564229858d0052009c2dd90ff19ba3d8486b8037001206741d1882305261dc43888f2d0fa245ac17043a38746461e85f82e5058e35da8b5c96b05ca404a85fd0ff21661e4c8b3916b128e25145b98b2918ca42fc3e84ce5a13629f4524803719ca1fbc7eb862702a2157c4c84ce5998e24544af8a7f14f229f453590b12156305c1878823052633928c2c9810ab625f28bec731052643928b1c9f914ce29d453d89e10dc629345cb8c12994f42cc3c99177128e2dcc653493183960b8a232d16f22720b5c33e8451092e122c249869b0d62119421d85bb2182430c87f8be708a60e8451c80270b1a458c8be8cdd1ec21e4c02582e50165119684d8be708a60e842c68027005233747b081270012153c2fd80350a32073c84f82e1061e24c4232518388fa153a8c0cd4718ca0bdc4d450c1a18645fc53e90c114c145fe87f916322fa355c3c94a85950a2a3c4d8517d928e25145b98b2922e2329c3ea517ba18618ec4fc917993d215844f8517793f60eec4f14ca79a8e0eec653517594d629e453f8cc715323262498d0c3126145ce249861ca2e327ec5388a7713c61c4c55250af944e29f42b08a60994f329c4f94d479a8e276a653cca713ed351e4ef8d47182524c6498863b215e27e28b7cbe7211545b64f989f71eca18ac323516b93e60ebc504444f902a113c2758586a2d327ec1d78a10a15b3f5c4fc8a0f075e42b28b3c9f7075e28328b1c9f913c20eec856515d8306272289cd1390926457424583eea2bf0a4c3b8515d8bb6203c5f3861ca2a327ec53d89ad13c6284417b83ab11dd44fe2ed8a82a273205422784eb0b0e44de2ed85eb21a5330e1d58a08880b44e43dc8c9919850b5e32582d7080a13ac879c6ad08a9439e2ec851a85af192c16b4efb84ea09bc12943efa2a62a0a1a9c9db05da270216bd151086a0fbc2028353158a0b5c3dfc2190db90b5e1a983ef080a2b141c885ad0b4e13ac22a86b10d36125c87d9151086610d4006843b0f7e0b5c1e5913f006e1e2c28c819f0b1e0d5c8af42d78722457433e90f321ce) (ReplayFast.packedGroup 6 0x1e2c243800d05ae1f241ac8225006a28d440b85fb0d6a1b4c5cbcfe912711b4e40c85bb0cfa2a143698a390ecb1e4c4a28b290f4a31ec3ea871323851b4e40c89c514f228344ef83b51a25193e17084350b1a0344224864b0f16320c2dd843b0cfa00ac1c887c9103211543588a3914ca29d45378a671356271c3d2871303061f445cb860288930b8421a8c830b1a034424382d70eca1fbc85990c31fae4494149844922fa1394309900d0845112622490b32186175c8928fd705261fbc21d867d21f61dc4388864f088a312a327d1250fde3f5c14986d305ae40341ac4449a166193c2248ee5005542ce2f785db006e455485e915e9dcb3f5c892900d18291d963b28dcd8bd644fa6a3c26d04a53056108919e92a73b941ac476585c210d464184870b1a16ec16b843b0cfa351c3b1874f0eca3734349869b0d3a432c1b18355219a0e1441290ab0bb2175c01b827f0396254c60a90b2a19b1a4c3c750cb9b9a1a6c349874f0866003416b835908aa00a48c08224a16727841da8a0e9b9b1d943a780d10b760b5c21d867d1b9a0d8c1aa864b221e1e3c1c78385088a20948ec85d7006e28cc13f90b3034a473420c50a5837e09fa6e6c2d714720d641038dcd2136102421d867d214a29ec53a8a6f14ce31943718713121e2bfc36450a586b2373421d867d214a111435a808d104a175c51990b31efb28dc5148a151efa28c2859ca1d0ab628fa852cee500553f867d9871314e20ddc5054ee5842243726e6c64f088e11248ec802b006e084443e4d4785c210d4641858d01a2121c21982d71fc21a746e68ee5071e0e341c284e5213e1cc43b8826d0cf530568559185081242cc3c98947128a2d4c5948c151a8e28445d589e29a8f1e4c4a38b731a8e0ed42ad8a02a13f00dc14e88589dcb0d64772908b84d61b4a772c00d044a3b9401b4fe185c210d42c684871906192c06882d71b9a3f84222802b071e0d64108823f2113216401b4fe185ae10ec33e86b523b200dc14886d306b20d8c5198a2f239a28da772c859047e0d626e6c64b0f1d2ea6108835890b3142c28c8770902b28345d589de8da7084413b90f9005516168ef87d114ea288c5378a4512d618c448e84f8892742742498ba92199124e3f98a5b1e66308c52c44518bde00dc227c8091969106620490ca85c3429417084191b9a113c8ad84df1029113e6e682d705c2106422785850c96476c35a849308a1161675c85852131114640a84df20121b4c228800e8da720542c283610432087c369802b071203fc00788592261373620c82e105ae320c26f8ff49907121c7ff48158b1a0d5436e44518be203645619130889f106417082590432162c06b858709820b5c1ac8ad7049a003c6ad8d2b006d106617084190c963f8422787ef2112373424388150f920e441c5845121f61ac40d191c9006a146414e8770902b0b848448dcd0b1a0344243844f0fde476c40a8fe10c96106416b843b0cfa430c7eb85d90bae00dc10d829306b20e1c01584e50ee21c447968c830d62312e88690ee889f192c845909f05c2113c6e6848723b620547f0864b08320b5c33e8c4b0f920d646938817120e438c87b4c4b8b7610ec1b1838b147229944e38a751356299c7728a6e94cb426c88f894716e642fc3d28a65138a312c4d450bfa23e251c5b9909b23be472c7d986470306269c38989a8a16329ac53c91cd14fd427e32584190f1d113e8ed881505c23f84325909b067e106416b843b0cfa113c2c3858b1fe2124c35884a7213e035c068821506b20d8c1c8824d04920e1c20490b10ee2209430f8153217e475c88f915d1b66466c0d291d0a2bb447c4a38b732136472c85b915d0c8d475e4e38a7514f6283c5338a6f0e262c0a8cdd09b2162251c4a68b7315ca466c61186670a7e290a8cdca712176298a85fcecd213a47348eb48159fc2192c17082d72336035c85f86b1102a2aa401b8735043606e4148827ea17f0b848cd80d71fc2192c8ed841905ae1ad424990bf0bde47848f1cad9006d47868cd80d11596086c1ac915f074e00a4229515f8e6a20448af50bf85ae42fa887ca7514f647345334fe185c2443c6e68fe09fe3161c2c584df1fe1477e6bb8c7aa3bb035c1b050898b0e137c84451db8c961a6c22851d98bd2176486951d794ea29944e289a913be060c57451d585d200440368b6ea3a7145428c867aa3a308540b94ee5830635ec38987a51d623b928aed15d1359473e411861ca37f314c8df51c394160ed44ee51bf943e27fc5db89d0a13308841b04ecd93b628241da90988b131c4463d4419a29e1e1c32584510d36192c170878b08a20b5c8df8ecd087619f420c86b1001e3ae42c490c308122a0c2c384870b7617a401b821b06b20d8c1c290ab239628cc8e191cd98ca2a6460b51c394f626b45388a110e26470a8e5ca67134a282485491c2a39300dc87b8d2b04da1dc28b9c037038a43da2c4c64b083243d41f744198c96114c01482e10f1643ec22882d7237e3b3421d867d0d62429c8e484190812426c0ba819d02de0d641b183851fae28bc8558647121e2454594894d12be161c2dd87d10b121c4c60b8a708b1329d450688b51351106621d82e105ae46fc3c58ecd0c96114c22886b121f6429c8e480270b123a7c411838502a245cc1ac80610bb20b1c20c90e504ee1d122c4d0a70b12)) (q (ReplayFast.packedGroup 6 0x192c17084eb0892036c2d38def1599036e17084eb0da6192c17084eb08a6002c87d83a108923d742c785a916aa0b5c06d811b101e189216bc2d705c213ac32584491eba37bc5aa83a10b1e035c28d880f17b600da5aac2e109d6192c22984491eba16a41d0858f0016115487d85910876312c06d811b0c4a256c33e87ef22ea1ac44118b552159312e84e864b08923d7487d8c4b20da4662625c2e109d6192c22a86b10742114c2248f5d0b5200ac3df858f01ae003487d8def0b220b5c21d867d1fae42ac84f838f06b209043068c4b0e9e18940a98ecd06260b6a766c2ef1d99427e51b909f221e42865078377138d427e500911f128e2dcc5a990bb1c4e270284ec2e109d6192c2248def0a95183630681ce99ff33fc6f05093933e290452189d5035a431a845c7b9146d2d5651b89eb16aa28027d2c61908453dce48d8ae516a6253488f912d138e3b967138a0e9ab326740d689d29a8f29e44e28e271419312e2c780d71896351c6ac80369c1b208c14c900d0846107c0a883389a9b431c334845d1441351e29290e698971d9c146913c979718a427c4af3948e289427c8a7095d71c9c54b451b8e661fa43b1851a902b18c433347658eca2052532c299201a094a224c2e109d61b4c2244795a01a0d72369c6a521e518361398d4688930b8430685a70b5a2b14224843309d60b5c3698aeb19ba0a343ca8bcb0f811e566a686d305ae0b842c0860d158a11245758cdd15e643fc14685a70b5a10cc2dd84eb087619f432584550d361ac45e58a6514fa1e2c3ca4a658b7610ec51c878b14c92f2e40c8b330846107c5e580a30a9d2bce1c88af295d70b84650860c8da70b8430685a7158a17bc2f88805217a00dc39a8fa48c1b0b84275860d0b72040c07e8101004a3534224800d0b0216ec2c882d7087619f462585eb0bda430c325845522ea1a6c358819d06b61b4c57591a72141312e541860d8bb60b8427585a90056183c305860d190617746a6859105ae10ec33e828d0ee21c443258e0d1dca3f5c62583970f1d3b962ed84090bba16ec51b91750fa225a45a98405236e0d8c6254e0d85c213ac2d4802b0b020b5c12f4dcd9c1a25726a6c2e10afe46246418cdd150511268a782e185c210d4224858699bb17a42f680369907176460ac5dd006d24ae1ac826b083d124e8068c1500551146149842288930b8421a845108921ab4352800b09251e56327863b12d6244c8b6449388aa009c66e858c88a311243c182e1089210d4243845112561e542498c2da20229fc53088011425124e22482e1086a121c2288a3908921abc35282e1001a1e1c3ca87ef21f610d4243845119060cfc495869905ae10ec33e8c2d0bd200dc14987990ee23cb416d8492985b0cfc2fd8035039e440c616479588921a94356845500520b8421a848708a21634068892b05ae353477285e9006e1e543c3908b1b993b9635785fb006a1e5484f4d4d9256112434c86ad0d4a0b8421a8c83090e114451c86af21f6102484d833f0b760b5c21d867d103e1e1c6ce85e9006e0a4c3cc87710e223cb416d909d0fa225ac48990b7145d30b67b9909c925711243c182e1089230b421a85dd0d5a1a94495858c985b0b8421a85dd0bb200dc8c485d705ae11246aa86990d5a1a9421d867d185a3534772900f94723df671e8a369dcb184c40e829302a21dc438890ef1dca287451f855d130d3b967be8a329d270ba414f88f69c7b1fd45004c2d85c217742ec80370892207421a858d01a2422c16b8d5523121a6435285d70d5e1ab42dd843b0cfa35343098455005230b43c38dcd874e0d62616c4092136207414987870ee228e43888c2d0fa1353640e86a521f6189a689c7d10e262052224c2e1086a11242c34465a01e187a224c2e1086a002c22484650b1a121c6418e930f92192c3c5843b090e163449587ef0b7619f44028819102e1a6c35890ff147242fc8684cc3a21628d2232c46508920b8421a800b05ae16342438cdd1d2642cc07890c318963f5a653c2f713a5304e6a68a14981b274c606897e88cb37342324b2d998627ca232c2d705c2112421a8c830c9616340058cdd01e200942438e9308ca16ec006843b0cfa1b4c609869b0d622cb40ce91872159304e1708449086a16340058cdd0c96009c22a4b2d93fa29fc858836714251b4e2dd867d189639cc369869b0d622bac187832521811b4e73982e50cfa1b4c34e90af194e27e453d8a7514ce26ac8b186e3061e304c59689c6994f42bc1728ca7061e45ea625c8230bb2108c4a9c293006d1b4e33e86b50536108c20e882305ca0c5c8578ca722c5193e8b387d088930b8421a82d70b1a121c06884490c9e1fbc3e48391071600ac22286d30bde478a369c6d30f831f0453e8a0f0ff629723e0c7c10ff21fdc50347c194c2200c50946d38bae28d484a87f921b5193e6e682e10da600a421a84490c9643ec64184870866003416b864f0d3a254c62587310cf609b43e0877098970e2c3e0909e972f26e4542c1831339254e3e4874f1c7a19ea369c2e1086a16340688449090e0b5c015839112a5193e17084350b1a1124325878b1906121c16b867d0c9e111435a86d30716424c01b8c4b0bf628d45cb85bb14722a143b28a32989716ec2eb90fd1896471453e4c4b950a28cc3b290948da70b843278445005210d464184490c96) (q (ReplayFast.packedGroup 6 0x153a2eac06718f619a42dd8b9a8a371e3428d4137826e2ae228dc67d01161aa435385d50c92289c53e867d0baa3f5c861851b220a175c6258567132117562b585d514fa27f488a8a7f135e272c2ff83030f26251c5a98b7718ba3c646e4888709b213da2eacd0b0ad620f45388a7b13f629dc4d689c921aa3c7c38983030bfe0b242ea8792907b146c685883d14de29d44d589c713f219447b2836d223639c42eb89690b1622e405c911c907b342c2b588c3059220f44d989c513863ecc4db89931eca17fc2ea8b17061a156c4ba8e03137517564a6894515ca2ca42ea483d918620f458b8303060a266c69789730ab6380c4cf483d91860b24685856b128e25344a2883716a62ddc5728b2911fe3d9462e8f190bfe136441e8c7113521c4c2eacc690ba931c66e48303110e13da47fc94d15ca27a44fa899713ee0c0c3898c2b18f6314c22b85bb0a9627b2461d0b5128e25344a2883716a62b945948ebb118627144e189b1191e264a461c8c3107b269c41e8a6c918723fc389912b154a19444ca451b8a3628e4324ca370fe228d228dc5910a3629f44fe8a7f135e272c62e830318e5146e28d8a7114f627ec53b89ad13920d041818c6d1ce1146e2c8851b14de29d48a489ab138e27e44ab8651219d146e28d82c90b22342c2b588c3128e192463848c3962e26e4361c3031339192632483f5128e25344a2883716a62b9459491b70d86269c53689c313ea20f6328912a8d87342c36189b3138a3d942ff85d48d870db44cb89f706061c4c2ea86310dd241ac7388c7b0b92230a324d0132369146e2c886491472125c3618d750a361fc44908a71135a278c8bb8d848d87125c5378a751356271c4f089f905d2323c0d683bb1939192632489fd14fe272c361912c8c933c7c32490b514de29d44e389e113f21c4c1b6883c8c93251c4a6894516a62b9459491b71d7646841b68fb2811719240454aa9a01a410254fc79f1919193635386a901163d0432690c707c20f7c1f181d3217e00dc55485ef153e05ca863d1371cd542fe8988ad695532aa401b4def8e6a0a4c13f4aa99bde2aa27a0c6a9011619f42c8878d1e82424c86387ef102222c485f83a907be26e43258a8f211e29bc53a89ab141e27843cf8c6f035a25746228e9aa11f45643c9879f128e2d4c6008a0b1332423c4e750c7a12632d486090c711620f3c7f28e6aa18f430457890bea18317bc57650bf86b616047354f4197b6176c4078e6b0fc632d41f18f40a17b1ccc3b850bb8e661fa2045c789011542de1ee83db006d2ed65da87d2a167162c2c380d1096e00aa858d09318253b6e2c88edaa15f036456b825f06b6163c849810309c216e2856c0d71c6b097c71a50aba126188284fc3871a4e4742848c46d150538d66e1835a81171aa4353808b174a3dcc848803721561e345d28f73006e035c84f8e350b160d6c12f810320fd427e1d483dd079a3f5c8745091a122022c353909f215717742f690d2a13f2e947b98036a12328d43c6916101163dcc5d286a70d5219f48488a8b1fc200dc06b858b2126086412f86d707521c443bb4af3a12609623bbc9451652253457287d3160e1ddc57950918d4e424284ec47d0a95424e2d29144a1232e947b9803701ae3fde532858e9ee743ac7ae419b9efe066a7aec72b19bd022e51c878d0115330e1e5845081173d7404585bb08121a9c354867d198628d47f089451ee6471a7f0c99d0f260c0c4dc4f7396523d8e3e8871314653d76353808b0bae3b966098a349cc31c7c4284e0d90a22264144484f82ee0a8c0d4884e811728d404586a7182537be25e800e9a9b12f401b4bdb80523d8a3b2ca650b0d18361ad835f04ea0892045c6a701162f6c306451b8fe244a2045c51b08121a9c354867d0eca2f6c8e7852b0b160344045802a8bab17547384c4b82a211924efc4d100551d9628d86a70d522f6c3c6867d13be0ea43b249df8812446c6bb911f128a20dc5948c4b14711d962049105146a19f488f894d15ca1d944ef81a5238e308c51949df85b60b8c19e80a308c91d9688f8945165235dc41b8c4b129a2b94894876523861f3c8498d4d237e28844ef8a0d138a220c27c4d1d8dd62ae2625d1130fa63ecc6258e71046e29c2625c23714ed2f6e28d86a716ab45c4532cef10a95192e53889ad14f628444f190911391161612683a68a371a9c28d8fd70b0a183666191048a3716942d4802b08121a9c354867d0a361614045c78d1046022c1d483cb079a0f2488d90e91aea1e4c4a28b290fa61c442688525006d022e14c8823201a38342118e610292097c1ac808b042a090430682e28b0b16942d4802b0d4e152c77886d30c9a299228dca370cfa1aa435385910c7a2d543c68a290c9625746a38bdb059225ac2048a390f6a1ba43dc851b1fc216142e98c4b1dca3fda625d11f129a26748628a3113722b9483588c297b7192c4ae8d4708121ee44b591051ee647147f0851b237e470a325c8370c96447c537845d14452d563c6867d0d521a9c2d285a900561644204854b08ae3bc4325895d12d61ee46a38b550752146c53e89cb1802284a5aac6d30812115c325895d1a3a1ee2369c58f01b20854108800f08e60b82325c91d106e447c2248a7c8a373f84643444994de30ac53a42e1806e035c2c742d785c2036c275864b0d36115206dc0db0f06) (ReplayFast.packedGroup 6 0x3a7c2138299212508a61a2808b0d6a14b40f280db0cfa1e4c4a3894d128a2dcc5728b29035608a42eb85dd0bb20b542c48c7b173e1f543888a371402312442b88230de6037c6c6882d13d62a6c06883c31552274a379ccf313bd0a261cb8289154d1626876879d142200dc411900d0e560a4c1e58f8d08450b563c9894516521c0c4a68ae50356251c5b98a37145227ac3ce8c4910ae174463d87d50e220ea41dc8a9b105a037c679802b0432396412f4229811619f41a286b50a5a079406d8229146e28043ce858905a90a267f98358845319f43c9894516521c0c4a68ae50356251c5b9852d03ca28dc4f5879d1892215c63d8b9f0faa1c441d483b9153620b406f8cf30056374c12f821901b22adc00740db81160d1435a85bb1fae036c78f822915fe11844fa42298b763c7c1148aff08c2265a114c67d051208a43c9428986061e2c4dc42298cfa253457281ab0c52251c5b985bb1e3e1ec435b8a2d0b8e172454d88f50f1618ec4dc8b9713d630dc30188dd09ae08a437940db81b628c20f2c6f905ae076a06dc0db133905a637783791a69036e33e80db03ca05a43c941e581b63f5c04586b503ca05a617b830d0b7628b44e9897f0b8a05a20f2c7cf146e251c5b988570cfa253457281ab107216ec2418a2d0b8a171c2e48a2910a220fc44c82890aca004c4bf81e51b663562423c30f08da11a45568941081d1f3e51b894716e6215c624867d129a2b940d58b53145a190e3ce85c70b922a6c416859f06f61ee206dcfd70b76022c1a286b50a5a036c45a8a011046190c2d2861c8c8714b441182d50c4a1ca439581d9829200da06dc08b0d6a3f5c3148345128e2dcc06d81d9146d06ae0d5871f1de9150e1c78ff4878b136432141d98cfa076216ac52d10460b5437d84d085ab00ac0a790aa83b71be425d85a509e107664a38c49128a2ca44a68ae51dfe2dcc42b852d0bfe18a42dd84830ad607640ed8309061a2804836897e83b71e744a28b290fa61c445b5852d03b628a42e98a9b105a037c67982ad1402208c268909311b50ab64a8883b128e2d4c1bd8eef0f71076e3ce894516521f4c3888b6b12a220ec2ff85bb0ad614f443d885b05aa2804083810b13a60ff42a5836306ce2dd4236846913d60214007803707b634320ecc79d0c522534572894716e61f3c08c8ef5188e211c33184ff1b1e216c01788d708be2a742a188c7088223b430182ad03b607641e24c4996a62dcc3768feb09aa32520ecc94716e6215c4a8883b16a6366c220837b0c06422c0ec91a895ff1bdc46e821907222adc76a800f1a1a2e947b9835f024a00da46ecac504b1236e01584bb09e121ee411852d1b76187437d909281b719f421d8c4901b51b36416851f0b3e04e4304453b84823c4a1a2c34514650b564a28aaf129a2b940d6866719160b521a2ca310f4a327404586b50cfa15ac3898fd7068a14ec3e8896b123a30ac27d878b135913ee3d287d112d224945a9896b122631547698c65182e2c1426a823901de13ec6cf8e368a771e2c2dd8713135a323448d8c2b08ae14fc2a5899e895f251c4a6894516e62d4c5728b291da6319464c8c1718563bfc738823909aa03bc6cd4345a136120c76d878b068a1c4c3d287d1202e25ac0ed891308c73b4c51b434585ee0c2438987a52136120c2b58463123625a46158e710a76243c48a8aff0689118e2b58b7316a628dc63288571932305c26a8601085f03bc27b434589fe14fc1a2826115ee36442168463095e238446d434589fe04640178855118e23741e2842f08c621ec21683450d9914ee2dd830d184630ac0ed853f1da6291c29d91289db71e2c3898b2703563b6a217c4ff0a8610bc2314fe1861e0b6a76dc793128e2d4c5b987130f4a28dc6328c9909aa3b6a7ebc08b145d3ece0a88b42993b32745194f6587161f2264ecc9d14613d0608d80f102a53c7e2d3881717913276045909b0cfa26e4517856b133a1c4c3d283030f2631ec5938947129a25145b9892515ca2ca46158e710b6a099427f87a50ca230dc0c18c9c9db72c5c4a28b29129a2b9463d8663160e363c21488d7088136ee411852d0bae1344849861c9b0b1c746dd4d758a5a41b2697c1831da532766c786470dca224c4708429041a12bc57b4c8d924a2d4c64c8edb160931c60428c4b88d2003a5cdcaad05b92b8e41190b10c4218740a78a658a5600aa4c9c309061625ca47fc9eb18d22802087c2a7222e3064087804315c523be2ee858a81171e24045477780ee003a324c5d70a37152c6d9854d1de224e42c3858f0b523d821a0c9b905da274a045ca390f1a022a067c0cf0b15022e51a808b0a361bd45d286a70d5219f48b090ed0682159c324899b0ab6267a324cfe1128e22e43bb87110dae081c32489b9221220f61b682a106911dde3bb86498ca217564db855b1375159e4f4855b13d90d062ea89fb135a28944e490d506820c0c4778e030ace263a2eac5d521da19247b285d71c06267441e87110daa130c778903d0aa6021c6e2800e907b230c58b894516521f4c328883d136d230e181830d12e920f6328856712e919264f491791c06159c4bc45d5a1da42d44a28b290c9217544fa46499eca175c324871114ca1b52324c7d3154a265432889b08bab125c6ba90b5128a2abc4a68ae5132e27340d682d300ce175438886d51de2)))) (q (q (ReplayFast.packedGroup 6 0x2bfa041c08b145e28c408d885721fe19f404580db0d62020c84d81d7188628842b581630f26156c5ea8a290f1636cc1a041638e26251459481630315288608d8a3290af020c06d86b114421ac4609881710ae2dc43e4900903cb14ac30e418b8f4a343a08dca350316020c06d811b0d6231dc0f283958f5227aa0f2c6b118261ac463b867d14421bdc40b878b03ca175c2ec85dd0f922ccc1ca896b106e1e4c01b82e5068243ac7ac4395872a156c4f68703140531de5108c130dee205c0f28b55a0121f2208dc08301b61ac408d8c129443169c609418b946a020c0c580da91270c5c7868941001d11261b282ff07f5062e2dd86b103161122419c9ed054226ea27dc9f1054226fa08dc6f70b4e205c0f287c9174a162c07a802b04862b043a8872b0c46046c01b44499066434c2d3881703ca119430e814d028e1d44292802b006e084c45f418b8b76304c2d3919d1dba4272041c08b0cfa15ac041818b09f6299c2248a7a89f719f406d86b10106062c045856b1126102488484fb215231dc85c44fba38e1024510855b09f52b8e074825a89f713ec5214a21944213ee38987d109f64462449ca2f081228dc5188f6312d2304c51985d70e26323228dc9b30e0626d21cac6b113d21f443ea8a4d0e220ea48d5839513a1062e0c58a34872b0c5c14d86b103ca208c212841f029e05240a8802b0de60064126852503f606fc01b418b81161e3c0458a2f1462036c3588c13112643b4041808b01b61ac433e81e508aa062c57187d5075230e463c418b8c52009437d829716aa25ac48e88371ac22f542eb851b12b6274c41f8abd03160e545004b55a1da1f541d48b5518f327ac62ac70314012d5614b8b549887036c3588a1495c725ac41b8d610bae2b8a61cc29b0646208c1cb841e83cb14ac0f24b5586460e54411841e9127036c358889315ff304c2eb8d609127036c22c8b5490f716743768c948107020c51a47639dea09943e944598df621ea116c79d0b8e172469f8763108a39843e94163928e25344a28b73124a2b945948c23185639c413284ff1b1e116408c8855112623844428c0902c606cc1dd820d0dce08b432244af8dde0dbc69a416582ca06ca041c08b145e020c04585bb01b61ac433e8c390eb21d743ad8a3718261874849824504a2310c2dd84af1ac2304c5ea861d0c92380c2c889d315fe2af41ac89690752444a61cc08b010616ec06d86b10cfa30e457184af146d2b8e6b08c1317aa2b8c70189d3157a28025aac6b11ac2304c8588b5498730a5c61c8a371887304c3c78297005216ec2578d6113d62f546d989d3157a0eec62189692226208c1cb8648988728cc6468713146112be51884af146530e63c785bb071a06541298d610a963bc43694aff96a632645194083810633cc37d875b0eb2036c35885bb18262ade849862301e2162a559cdb5108924265d280cf956600da041c0db0d62020c0678c1283b7003481a40cf85ae16ec0ed90930056033c2dd90931dba0b5c0ed802b001e24245d28edd05ae076c6e28ce51f9d2ace3958dc49553208c59e495b898610e461c8d1a8107020c06d88c78d62304a041c083118d062e0c5821704a5231e2dd8edd118e003c6e989098e9e1d4430e48c78b16467406a803720064592041c08b0b22020c3c74649865a05442134083918e16ec06d86b10106255c5948d6113d62f5432489d3154a1c446e9883f0986242241fc00f00f21532041c0db0d62231c8768a37032a0a5c01280290b76418c04182530986084c5d2895b0b1e346c01b875102361892041c195052e00a487685bb20c6094c10b8213001e20fc2c784c11de200dc6b080830aa12a664fa888d141520fe06a883e918f16ec06d86b1118e1bec5798c1293bf040401548c781b61ac44638c1291d342bc7cd803691cf130c5d28f7305c1237608082c691b703442c748d7a0f200aa463c5bb0116036c3c7887b15e5076e29581da90f70e3414b8219032a094a42bc0d10b150d164748344907f2e9401b444994de29d4389879d09f61f4462184488f9f03648578b5d06c217b43bcc21f006d1826453823681b7036c51a451f87960f3401b43459536147c09a860885ab215c54c8168851326cc61b8996845340347fa40db9462036c04583450d6a08a4517899d05121bdc16b87cf0f621adc33e82d50ef21ea44f5878b13722e5c41f830314022ccc7fa83a907922acc4e9483f8c5230dc18488b5128e2dcc5bb82b306e6180c1ba84d71b710b563e786f705aa280440c8b330f161f2431d8ac513d608643df858306bd0b5645a8c79128a27ac59487d507520b523e7c6f7097614a42d584f08b1318ec4f843c3897614a427842d59fea247c84342898dee169c40b852d1e3e1f240f285dd0bb22ccc80087710dae09ac124829c8453022c517899d05aa08a406d8345146e280414482e505ee0c344e9897f1bca2a0a144c79d0cfa31ec3888589145a1e7463d871d0f26251c5a98c4916e6215c4a28b290faa1d8c4f583a9051226e46a58d8507862a0c2b289d31b5225fa3b1cd3f1b191b363b1849c8b13009c83e42d58452036c04586b5090619f445a8947129a25144a78b5315ca2ca448281ab146e28b43ce816918922e7c3ea83b91536214447386cc8453022c1a286b50a5a079411482e506120c0c1868a01137225fc411839702a2) (ReplayFast.packedGroup 6 0x3b8c1d58dfa9f3700cc888489587ca1fb226ac3fb07fa095c0848894878b13541e24f8d938218a44e14f638a2e144c78fc439001d3c4e4098eaa9ddf424c2c34c31a1263f2c2c3404d809a30c42c784e10b153b6e236915291af235c3f34ec9823e04a405a4eb79b762a0c753d0310a9939f6191818d058d2b3e25d8ace99430f6401b48df852a10723d6c7a3224d1d1e2778586833f067c51a464d8f5a29ba0edc45d197a2b9c7e9419f833e1a9c041878903b617ac2ed8a8a83b7067c0ed808311be328432687470fc532863ac864c91bf1c9c37a8eb711ce1b5c5d28221006e0f8c857800e83b7020c0ed85db033e1a9c2f58a8a83b7067c3c480831cd628dc041819f03b632843c688df0cfa1aa41d48d7713721f8c39383ef211e16443a887350c46047c1f44ca18106076c650819e9cc313842c74ca1918e1a9c54541db833e1a9c0ed483d8f4620f2645c58104bd1b265b98b53124a1b2243ec38d1915090e0418805118e090c650887c8487201412148df87b20f5c46f4e5f854e0db47644e3999e62e920cfc19f146937be39a87e48f5b32f44f040db8f5a036a0cfc083033e20446f785db118e35842968fa92331380e15388ec9bdf020c0cf881112b537962ad8a1c9ba70ea43f44dd190222b0639a8ea6919f0c0c486440587be233a0cfc083080a067c2ed895a833f067c20280831cd60f841f188dfa18200da365c8c71ac11b263cf8c9918ca305c3718ed309aa0d8c077823906b2211410388df0d9238e43654405810610142f5880f15051016041874f101e067c0ed8a8315be34241f08f43006d0b3633382cd11c5076e041880f1825067e0cf808303b6101456085db0b4e21f26a6c90b13392d6e5188a2917962852562c033006a1ccc1f487e890fb43043f18e6b0e8e1cd43e4878b073a161c7d88d4d098d10160ed819f010619f46858ac10bb621f43588ac50b2210148a88909a1822422202c40512ba20dc8d98a00958b14b4853487d8106076c5608d6110fa2da2560c1db12b6020a555c735154f0f943f2495b9506454c2f58f5f0a9924263f18e6b11af1cd482948c78bd639ac43ed1570bd63ef20edc083101e462c0cf8083100a076c4a386f396a61b362bf8a3683b7203c33e87931b76076c609457f93d628bc51986e30a873b8c5004213934a282465e89da83b72a0c3588db32309067e0418727033e1d6410981da880f053c31142138426020a144c32d0849076e0cf86fb0106076c14485db15e50a26041819f0eb21c9c2a141db880e067c04187270eb20f0c37b86e103b619f455587e30be2176c86986b1223e251c5a982890afe0e7c8a8428993e627d431482888aff450472f440781061c9c0cf875907861bec8498a82873f3d3c01b42438e4e1f8a0cfc19f0d62020c121880518260b5e39385db0fc5067e041819f0e4e2044109c2d721823e843f2419f83b6020c393819f0426090c5628ac90dae3ec44848fd88487076c3c7421383b6067c04187272382034410985ef0486020c407918b0425090e57887e48427020c7358b5b15e1067e0418727004a067c40290c10fc61f942f882130afe1f241218ac0842744d401b419f81061b343938dd3033e0e7c10990c10fc61f942f88efb006d084e0418dd117b61b341cf87271ba6067c43e8213159639ac7d784068d9b020c3938fbe83b7020c3938de503b61d642a1c3c3150512361eb8dee87df43047d643c38bd61f8a0edcde501061c9c2a1881105ae242446381da85af0f642f887e883b7020c2a182d7154e1ad41e1839707de123400b8f09004a076c39386cd0dad1236012832500be052c73043ef8a860b5c55386b50786020c4088de50e4e1bcc24683ee8d9b3f64366454391ae009404187270a86076c0138aa71bca256c48485f119ca162a4add1912316162a46bcde511ae36ea366c0831cd61f946848d030d99235e6f288c70a862a9c16b80830e4e19f435a83c30056374c5178a31140227ac4ce8629116a25344a28ae5155e32f44e983131cca01dc4ad800e8a872a9c04187271c06009c01280d10a86235c56183e30daa088485f8e598986003a701c0830e4e470410c907a954f3794041878b0e4e380c5ed8811154e1b5c36a857f0fd239647ec4e6190222cf41638421033a39661ec8908954f0f3c3f48581154d380e6f28c13140228dc5178de50b22020c358899d116a251c5a9888d13d6380c01380f702063fd45618ba51a3d38de03c800e9c072f6c8e04de5810637463938e7c91a323447384dbb98fe25fa6c1c7a91b05367e194805f029a33826cdca590aae29026c8ca5f0aca263a6c7ca590aca26226a5c2db07523f543e948fd8372413a2d1c02311fa168a687c2ff12e9343602080568107020c51c4c9d88ae2e22645c215031e21f263cc1a5164d31de10c835e988709ac3b84ab7825a37423adcfc101a2046e13a835a81b70a84471408b85261cac7c64083946a020c3fb8a2d01b6022c08d85d718861d6c599919902a20d0a3adc0830fde046c06d8c430f921d6c5b8814f0c4d022e04187f7145a036c08d80830fde310c63b8ab70f92022c5994c778e1a0e643e44c4381062bfe3fc8a00956f1d6c55b8b709443400c36b4857a01a0f2c2114163864606540fd411b81061fdc06d85a71459036e8b08083810628d2045c52b239d020e06d80830d62)) (q (ReplayFast.packedGroup 6 0x1db43b986e11982329472f410f8f461ec40878243185a1e142bf410f8bde17c43c2810f02bb28044008a2c821f1e8c150857f12ba255c4b18913114e311448e88e5107622dc40482af22821e8c5008a29145a28cc517890b0a6614d44ce8f31194a285422e86810cf62e24769871504ce043c0ae8c0e9e632804404897f12520ea479e87e49d6b051c310441b8a5a106a6c2c06114690eb61d69116972714a45c94d7f8d063612614d1011851312619f8eb497971e9c6bf4b7f8fe2312255dc5ff15751f7609687dc82d31fd40b4467b8d022f2a1e1c73707863a245bf87e30bea2de433d803704ea1b7c87584e31fa13c4e3d38f748c871fec3214eff8d023f5a474c0d911d130a63e58c289d6b200480a46518f961942462c8c511650b563fa82d49d2b11dc2a5492b879624aa735c7f51ef11f7601887dc8f87208c3e14e63903e3dba708c7f51ef5185633f8efe8117185404541ab8d0606aa6ffc63120d52c063cf8b0096931e9c5a44d558bce3c4a0b1c29502c5213e31a884e9a430a847b44d0b8f46432267fc52d1ed531c60e58ddc983b0cfc67f49a587ea2692547c2af151d306e01a8fcc886b10d474a4c1984a23ad25f0c32d1e612e8e01e820e969b28a4500897f01e6274a5a3c54d18e2152a030c78300c12c166908a2880c31e140304ad3945a1fcc51c432b86561e6a530c3330f35269617582f112e9090e4ab8b29048628e2465ca2d1452280451c89b912fe0ebc5b38d991701182607e812e8a8f46344e98a0112fe0bc45168a291402274c4bf8547119603ca030c061146d0fbe40e852d0c121e6a193c81d0f360fbc19348b390420c56198879a81e70a9c1788c1a80c303cc18a80608c130fbc312861d01fa04740a943ef903a14b45a1861d01563db2193c81d0a5a189430e80fd2126054c01980311c221dd43b986fb0e890c5640e8a31145e0c5418d8f6f064e0cbc1988497142a2f847eb8fa114510c5651789eb05ca280418a854d00ce1e1c7b88f37054228e41d78609046e0c7c6228c1913a50c564f58a2f11660c5418f860907de28e2459ca31145227ac50083670f460b9440e85ff13a646341538a61116614b4312861d01fa16444d24a61945e27ac19583330c12231c5d88a38934b28044bf815315a6047c4578d5516a628e43fa87b8916728c4517856b11662692030c0f3103a0182459ca0112fe46344e98a1514521fd417882a70d0228e45698bb115f622cc519871115ca314a1f7c81d07de3552175c2e705d625ea4d2c7a3146228bc500897f231a274c50a8a290c520d9c15382f10d022b4c4578b7316a622e460f888d117b21e46ff834a8f2f0a9c70a8cbc81e703cc57d87350e222ec4685880921821f9c3c38f71115a00dc09283d90b1e162c25385910f2e15fc45e880106ee295c60e8a5a917b279c5048a0d228230723cbc95f03e228bc5828a328917239411b40f381e628b2131c263046d03ce0798a30845b0b9c5a340f3946e28e43c380f3185a1e5c4aa89eb145e28044dc82a1075e162c05c8ba320ae22e445e86ed0dde25a44b1822d0e05090e616848a81e71e1c07982e5065e0c6c3448a5f14ae27c453089bf13462764799890d07762d346b940f3903e0186121879a8097012c07980608f2f28b47ea881f0fde16444d287870f2e39ac2a683f709c216e408080fd13d618ec6708e629feb1a0c7694ff3935e210c4ca49a59faa207c3f7859113493f567ea878704861e6c2c88a2d185a27ac34483331cc526964d289ea9fab1e1c121879b065e3f3e3448a2c9cc728dc51c897f140226e48da8e6316cd269651b8a39145228042e28f7883b727ac5178a290c52076a352c4ef09ce1dd2344ca3713d61a9451c44f98d122692121c2430f0613e2087c3ab021d397e4f589b9133a397c4e94fcba2de29aa352c7f30c7513e612184f9176228e43528a368d973f3c50a46a584861a943658a2e9a973f2c46246cb8486352c7ea86cb13d61abc304c99d1372280448582fb075e18227eac2430d5a3e843c38a151faa23147e74fd7933a274c6ac89b9172e47544bf48c5903a1ab4357801b0662054405a86251d8a04a44624fd59f963f3e7df8a289f970c6c35686af0036054405a80b708ca01dc2d480629f7f15744bf4f8782da003a6a5d1031a9539ae735854c9a97090c27c8bb10d5e1e1c646c63b13d51b2e3c382428917122c3898c2889f328c427c82430d4a3e1a27cca370cfa090c35286af0d9613e451689eb146628bc4ce8a390ea21fcc31d8327191a246c4b48c8f1846274c0d28d4a9f0f1b2c7c34fb192ba34d27c3ca37140227ac5198a2f14721d4437187f51f0d3ebe3fa8a08918f27ac51989d3145e26744dc86e31cbd13e636582430d5e1a94356867d1f4228a45188a37142a426c3a884f912362dcc5198a2f118e26722a2c54513d53e865ba8e6b8a963bc41fb4bdd85423dc24b6cc8d12d1242684d84f915ca25b489d48c78dc630447b8475194661c4c51c46cb8d96090c40488c70d5a3672365c24310121f8c86087e71f4624243a8873510120fa408f862483b7280450a89d303b62672121c6cb033e1fbc0418e6b04862f741ec8aef006d1b2e041819f146a1fbc46386cb146e1ffc3f78a8323323ecc50046cb8106067c51a87ef0d950fde2c383f70b1d01b603682f505a537ee15387a306ce) (q (ReplayFast.packedGroup 6 0x13bc75c8e4e8b1319ec0ab831b170e021c1e4894120fa3d647868037001e12f42c7858701a21e0c2dc84e709de207c14d86af0ee9055e33d815700c216ec3c18589185a1e147b885ed0d121b3487f8c2d12ae2ca43624689946e30b44aa868912d21b1664b8a388d1325546168b531172423437089eb183a20f41038a208b131e0c616878702ae1b14344858885df01fc19082ee8d8b1e0c61687851ee219ec0ab80610bda17a42dd831f006e06fc16d86c5147228dc831857e8d8b0ea401b8c2d147228dc36290ea9a270a4453cc1bf04050bbe7e68da682af19ec0ab87831ee21e1c3c28c2d14f20bba5a3cf7514fd29e63c18c2d0f0a1e1c7b88d130d5a19ec0ab8fd5002e3de42048b470b7633741ed90311efe11a4250843b20f229cc50989af14fe29e4535837720ad41e651b9063215242341bb87b3141a3264504506392ae2ca4518818b14653dfe79c800f0a92464a5a3c7850f0e1e0c5a38f431ede42dc8b989651efe068a7bccbed19ba3de282bc683239940065d990a88237046c1af4d1382ae19ec3c18f710f0e1e146168d1305df400451c82ef0821400651b8c2d20f616ec2f485ed21163dd67ba80369a271e0c61681570cf63f546898a3914021e143c18a371ee20ddc854895d122628c482b8a579346296c52b86e318213f4e3c38f71082225fc5f18b9700a9344e3c387830cf641ec66e8bed87b63d720dcc7750ed609c414e4157947219ec7e9878720f21e0c5f68c2d081206e42dd85e90bda344c3c38333002a00dc14881571e5e320405b827300f2420c03141b98f061e1c8008f430a9615341998f6f08d201e401b800f052206e47974d13946228044e98d13076a418a83cc67b1fa61e1c3c18f71185a2fb48478f799ef23d0c83c4bed863e41f48438f591e862fb256ec00f01122b727e9ca390f0e3f4a854cd35214f28cc3718a2e9fa73f4c3c28783185a19ec85384091ee228045178a3313a628dc1bb8c17076a0a7c1738658a14f1e0c33d8f7120f6423e2dd85e90bda422e50089d3146e00dc1da8f730d8b1b84362507b9ef241ea7e9c67b1fa6415c51650878a9a41f618f8f5919b941ee46d90799ede00da7e9c31f1fa541ae68991c30fa9418e4bf8a3713720ddc588504f8a96153480b846d209d415e50a856312fd40562a5854d1de24052828c2d11086452a178ca0112fe0bc44e94c0b9402302c4dc504f9b2e3d9e2c78f670b1540062a68f43009a400267bc31f19ed3d661ed8f58a07b44cc6154c0b85ce302a81ac1970ca940c606c8fd5010a0f6c027835b01fe019280bc54b0a9a10dc80acd970b1d404e12681a2a00315347a18f6f01113f961ac8fd784a20e9a7e9cfd31b653f566d983211fa7369c2f490b69f9b2de416f49a1884a107c07d8154919326843dc467b8cf623227d0c5470ab123263c388c89ed70aac417460d871e00ac068860c9ea7097c1124883853e0b9c441848a91931e144644e29933a0bec4e98d59053e38a271cc83b07fd361626182e09ab70f8439f8cde974b08d412f8f55009d25b616e8f5305c5259e3ea87d107521c446ad448b8f3a0a7c1da82e70915232651487831ee23dac4b68967147214442dd8c2d0f2236144648e39174a0344370858d11620d6c1d48a370d8b1e74362908c919328dc6168a31145e28b4500875114660ddc4648bb3182d25b651487831ed6259c3c88d8511b628e451b878312d9236e26088db1c713db614f8e1e92cf3dac3c187911b0a3e842fd8967046a049c095812d11620d8412f858d074e009c07f804f1ed93e863c18f6b0f2236147b78a39006e3de451b8a2912db30b44b64f7b890636724b6ca31145a28bc3a88a3312da2322484ca291462280451789d30ea228541da868112113de67b986fb19e60964458875a82af055c07d875a9eeb284c4f282e7053e0ddc5358a73135e2d9447b86e11ee53dbe01880d70b16163c27088b117b616e41af810111d23db67b684c7001a08927b6c4c30442003a7b5c7911b0a3da6227880921823f94404844f1e8f347c3f34f338f461ea453f4d859b0a2a0a798c205040209b40ea4d859b0a3dc272fc91b1fa537c61f285349b0b043c51a48c7863a4142441c8831c51043e0878a30917b1abc530410f93d61e0c6c2810f0bb617642ee85bb055e231c45e4cfd80ee1ab42968c8518a3005c7604077904222cc0a883310a8e1abc00d8ec5016e02d403b803700c60a4c1e88e8e918f00dc51b84110526208431e88c70d9622cc0a883310d5e109400d83d11d89231e14988210d5a339c3cd8c850e560c6c46348bd8bfe15ac45e4bc5903a1ab42968bc484870a4412148bd8542280451c8a3706ca1fd43d48e6b075e384438184d912d22d4c45c88bc821f043c6288a309983207c197829b161617ec0968cfc98a318a42084c0f8ee633043b6410f946219ec08748b787ae3d1a33dc5591b3a151e1988df08a6b20246f74533802a1acc6b385fb02560484640439f85ce314415a817d1b15099e3c18c2c83b71bd4875410f9b0a22b44f5810f0f6230b43d182a10b7615ac5008a39145228b473587031c220ebc2c884d90b3e25ac4b488e516a622e429a8d0b10f202e4422858d10d6144406281070bf5043e08782af0bde17c40ed42438d5e1db20edc8090e4e1f941cf854707d209bc3c28a2f04861abc35681da8487) (ReplayFast.packedGroup 6 0x33f43c28787190a01dc67841ff82ae013c3c28e6302ae07e43c28787009e07fc00d88c519e107fe642815683f3013c41083c906362e1c16d81ff190607e20ffc27304da0d8421281511d0907e618d83c9009e1e1c6cb8d4b1165055e3c287870f06013c40e81570bb2177412281ff0d5a14b43cd8ec104de07e419a80ab1c1e322c84941f98d5a09bc39581f883ff091402781570bba17642dd87850f0e3dc43c181ff190628dc5a38e3d12123d747b983a90dc233cc64883630eb507fe122804f02ae17742ec85bb103a1e143c186af1862006401b829108fe0c9c13790751c9a14ac0ff8243049e1c3a193c2910d5e1e143c3878311ce0c9c70c824288ff3d747b9821f07521b846798a3714723f041b18e3d1921091602781570bb2207412286ad0a5a1e6c80e8ec0848b013c0ab85d90bba07142b58c8317da0f6c51c87830f0a13e484d8a371c7a28c42088a330ea212cc5ad41c59b0a00da0abc7850f0e1e0c02788db038a055c1228a3712122d92122c157009e1e140e2878311b620743c38f710d5e30c400c8a3708fe0ea451c88e90b2216a48498297153e1c443b6824f1fae09140ff835f01ae41d2474cc31103a162c7a0862088ff30c4357881d0f0a1e1c3c18e3501ae03447a08327006e103e2928624864f0a44473876d09d223a438741579472013c3c281c502ae248c3c1878711b613e4292881d0c3a164451b84091ee228041bb8ba8838b1ab419341578f061e140278157006e0f6c8578e35103a11fc2078f411d0a189431082e30a56160c0e284551e3d103e23f87850f06236c0278157006e0f6c857881d06421e6c20782db1e5a2b7487d8439094e28e43c18f71146e28c4500841114661d445814923809e055c40e87850d5e36146188327006e149449180d91e823a143118b390b4a424c0dd8455052e3d8c3b949238b16163c84982971245365e71a8e8505b9236e3c1804f15e61bec7b988da9863207445e48db91b600dc06b847d1862162c1d482190df6164451b835f0dae28e41b1871114ad361618f8f589a8f400c67986da98a320846a888b318a107e635681f9006e1dcc3ba82771a5738647f2426f9c9a09bc1f8472b8d5a07e401b872b0ee513e65f184f914393416103827e99e3274c4dc829f145228c450a8eff145d231646285dd0d9913e627c8a6299db28c45008e29137132463ce87d5176634d25dace8506c12ea65ae895d123a42e4518875116b52d766a387bb0f721b8c7d74add903a18748498211051a1dc460c8358953f295c54ac3771401242650087f51211295e71e8a218f3a3bf24d0c29d047e09241ac48efa12642ca474cfd71751239e018803504ee3cb41b0835903fe03442c247998fea3242137c26f0ee51b3619881511d891b2610c8e1b0db91b163ce8bb48cf7042c1fe45eb853e0b9c464447d88fa035c8579099001d11f601880331b09055e06b83dd04be424c477404f8cf6013c2f580611c421e0c3c381571012455c3f34357940228cc51b8a9f1371055e0198f6e809f1e1c3c1804f02ae32147e7422985260f444d0408984f61b7a027c1570cf608a43628357011217a42f687870f0a207c2a386ad002e013c56e803704360f2c1498359201a0e1c47384e8809f17b42f4800b01b200dc79c811b0a92013a044c67b06ae022411481570a8e413a1abc0890f061b1411481570cf6006c1ab85bb0bd217b440f8f710f0e1e1451b8a2d11d2074423e800b19ba0f2c14986c904fe303c3cc892b084a40341c4835502aa12dc03180b30b1a152484046c98e2209dc1ac836314421b2223ec47d0d9a003a474ca2d146e00dc1e5821b06b20d8c4748a218fe629cc4d789e514d633b474948e98d921f3e3a88a308d9b207c06c803702360f2c149838906c209dc60787990a9e109403c81548d93102451c8663a0021f421abc7830d8a08a40ab867b0eca2f6c3c387850346198c36483cb03a605cc1ab8ff68d93198c00680890f0a426c3c18a3702ae207c33d87650ad638d4068854b0b72115c23e85170a1213bc3b5867d1462104451c8ad314661b2448d8c2a8cc71e0c33d876517b602240ab8663079a0f2c01b82250d9a33c400746cd81b2370c76a466381121e1484d8783146e055c40f867b0eca2f6c2b590af0d1238d400780d10a9616e422b847309de139c01b82930d4a1dc433e8711146210445698a330cc612ce364891a81131e0c11481570cf612cc2a386cd0a9a3d0c80b8d970f9e38d400483cd0111239e0d18d2a8f9f003c02487cf079623a2259c78302ae19ec25986cd8bd217b401b858987963d72259c67b0b1212cc00688db213912ce25986f911ce003a259c67b09661d92362cc8502ad013e027838900c91a26019803101ae0b8411284e10f2916263e780d9079a0f2c5ae8036896716e412cc0d11cb2163a114c157079219ec18d8b87010e0b6c6d382290bd200dc136827306c2341440f84248453055c1e485890f061e147b8831b05b6069433d8b87010e369c71a8d050452102484d8a370d121fbc212842105260d8c80680370966161c2c8825914b21fcc53942598fde1b1448d82588d8b2dcc5a987bb19da1fcc52b46898b12055c1e487830f0a0c6c33d8da7146e0b6c114909b1c6a34140d28a39103e10841b190a912ba247451882598f36152c33e8a94845308a401484bb04b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf8451a47098e121dba605c6930ce10f861f08a831db6304a592cc0b13a50f8629a83e11d6d2c0e094812516062c925aec17103992cb65f0816d03a92a7e3968b5c952b090411248ab8386409244ac07b15291cfe59689da80ef06f403b43e18a6a0f84030874315f50f8651a853511561cfc44a8bf5150634243f18a9f03b60f84565ca311402274c517867f15790f861f089eb11561cfc5658535112a2fd45418d090752251c5a988b9181a1e8c50089d3054e2fe2606c945155e1cfc68483a917ea22544f18a11054e0bcc62f4a9f953e1d6487548ab87c200d429a88ab15052fe61b38dda959714d45654bed93e227641d58a069157304c8a9854d08d222aa1f0c53507c21cd43f64a8d85e62a32565c73515b514d629a8aca874b1a843694251883e1094806839704a203ec1d245358e6a462c0308f890a692f7e50e8a1f0d16298a5edc99d17530d944814ba583823f225ccc2811a0919e63518678953f00c401a824320b91d863b08a9e96cb3fec3c94b5d90221f8a5adc1c31fd92c0e581858e833f1a6c0cf4b4787ca464a59cc31d002a344a587c2912149084e10989f2951f00547604a87951e2a1c4e34b0587ca4152581c50f086e3d9a56ec32d1a49242e48589aa95af3b742c3858b0976032c6798ce4953f09ac36b4a9586260b7252bd02d1415081614b8195040923be47789c8943b19fc3428a1c93830a5c102824f0edd231e1f288c681ab03547b3492391561532129c295083a07ac12949098e863ab2477c9fb222e2842474c52f0edd239e53a8a670dc629ea46dc68b0d1a266a462c1c1204922c6235849a91570fdc2638f67004e3d823b2c13907f91d6e3968afa8ea33a1417145eb86ee17aa3a3ca591002282a39dd1bb13e917be2f78b7c8e571a240ab858e8da71cec756466383860c7c309c6d919b511fe39d86de864f3da406c41c787c2404206cc0d908fe17740308699064e17b4660812d01ae00c47c981c70e4a426472041c780c211fc06c85dd01ae04b434c86890f0616ec20484b3038e08d4388878506c628e451b8ad30cc512ce018835c88ff018406c86990d1211fc243cbf9006d11fe19380610d32207c06c8689038a11fc2fd8477048612cc369800e88ff1a2460a873105262f94274861310ad11563ce8c570fa10fbe2758454864f036403086990f061a24193800d17f200dc2ee80d7025a08d484c878711620fbc617432780c2036434c86890f061e1c23f872504b241fc06883270bba121a33bca11076a278a193c243064e00da23fc06101b219dc018847e8cef1a643c386890f06090c33b800f006e1b4e0fc8b988cef1a643448243001600dc33b873103f20b8440e87851a561db2344c5150a3219c233bc5fb20960712243c12d0cee003c261848711620d6a33bc12b025a2e92259c5fb1bba071223fc0d7025a0d767a98360864f1cec10f86df17323962170c27104da19ca0fcc27304ee19ca06cc1f900c2036434c881d0e5e14940ab87730ed6092c77742cb938228fc4ed82cb130d091645988210946354400b410f981a28a206cc1f900c21a6419380d9001a2fe401b80d71ecd036603081f9064e207434c80d9001e091447785a5021e403414c847f006e0f345ef8d00821f07e4030832701b2003c477835d08fe0b8421b810e88ff1a64018821104860d62087c35d00c21a640fc832701b209142c881ff0f061e1c33881c50cee1cc406b835b07520f740e68c31146e28e471e810e86bb018434c81f9064e03641228591001e23bc3c1881d06c6092460c876d0e221cc401b80d71c6a0ea451b8a5714710c9e3928af304b3086437d86d681b303641938ad683f3018434c81f906ba00345fc825900661cbc5de807717a619c40e4902707e2207c7c5877288fb19bc3b743ef804e22aa1aec0610d32096439781570ce2163c23a840a84b31e0c0fc80610d3209621abc5130a1e30d219ac21506bd0c9e7308c6084b3090c1e687871edd090e0e28b79161e19ca0fcc0610d32090c5de81f884871e0c85780610d32090c01980350e5e01dc0ab8bd30ce211d4284800f037a05c4693836101a2096440f900d0e8e1daa12cc699134233443c38fd68487018434c81f98486096440f8783215e018434c81f9001e09145ed8689038a00dc23582930e62303a121c0610d32090c12ccbf9215a00da121c783215e018434c81f9001e0914121843705c2163c39880d10ce616e413684ef09ce1dba122c5870b16035c0e28437001d07e685781f904b233ca121c78317b6018434c86770ce21cc4796822501ae1e1c458835c83ff412c2a541f988fa38ac01b41c78ce6071c0b891dd006d071633b8f2d0ce1055e289850f0ce101de33985170ced018602780770bb63da4030410f93a62c141ab4077809e1e447b88077021e175c03040778f0a013c03b85d70a96055c4108e630bae15340e287651de21694849900d0da60d641e483cb202a00dc0a885090c49055e02780770bae15343c281570d5a0fba0e2c0d7025238d20abc077009e175c2a587850f0e3dc43c187651de216442d490930b1e1b4c06b8157202a30c46a38a3708122a545b28b5d12ba31146764157809e01dc2eb854b1de2163c06b87650b5216447b887831b66054c40e86250a4a071451b8a01147228547e9895d1c4d01de3c3804f02ae07e40ff85d90bba) (ReplayFast.packedGroup 6 0x26ec4de85c505ae272a754c12d08cd3a8e14e876e80bb01740074e9389124212735c5e51cd53a3628c84669cd7179c01b4ceb8a2a33aa309c1c30d3a184a6fec31d2099364e0068d929ae737f43da4d058066341236ec2a71c2a35ca289c6d70a261b72414c7391051138e36b86df09c6131272ac317170d34b61ed8e5487e30d7c1ac812507e111f6696847c9cc308841af43bd8e3e0ef43e944079046101a6d7c6331b5d396623b854b0bbe315e2a78c570a9536ee6dd8a349c9b2f5472691990a96153c095869b1c9f1a240e24e4da33211c45eacbd514691b3e2718fd10d9d39062e08a2c9c7b0f341ac4e3593220be44f24e2d955a40ca367c6cf0ce1388639286f90ede137436a4e1b8df214ac3b54e13a01a0f342114e0b83861a7447c4ded9bc6154a6f0c1ad1989376e397881119263c2428891d3203e2c226ecc46f1a29370e34e81cc9b5b204c7544d9793da0a9c4ea4d858626369a6b4c9451652251c4758ed09aa31cb46f64d4b901e17843f44ce5802a3392573c1470c3d01e623480788cd3323c57386688c0b05f40008e8d056603ac3024b5b94260b5c50243e587ca0f9c5ad8036987f234c4ab46ff802a36cc03f8c3f02423d5a37ec2d70dfa1b5c36a8fd900523f4237ec2d70dfa1bfc7e88fd90dbd09a63e882690fa92d861968b609a8f00dc2f28f489a57279474b89d49a5320843cd4a7d8fca29f2692c2af06ca0acc5cb8a2e842731144728629042534267cd87e50a321f9a682c03507e13406298857899fb00547824cf18dd60df469a4383856e0acc075823d070533b637a86d68cd30bdc0d68f2689ff2e7c38e84ff0cd133a63be82a3054a20bc6d688550e3e199249dc7ab1275339e17f8236990f1c446434ce58a5a1ac42514cd785361ac46734cd18fa636647254b5f85422d7a660c5bb149932e61da82e7053e098a65bc6ad1c253266296849c991714b434d84a2917f009410c88be852b040c2db4079802a0ca403e8079052a003a641ccb913f60a9c4f14c6180fa01e4243800e98af152409581c4989711c434f8c2f8a961a240e2812b0a9d30766ec8d5e97d32c7c6f6807d179d2f963bf830505691f664b587d897af3b040198d6702a7187431280fd02a51c5625587150d8d2d5e4108d50965b2d5c3c949d78b8a16f44f282d713ad2b767058fb094f3170473548fd9fde00da46fc43317d11d5651c82d70bf51a5e4e78ebf13c517ee6748a288bef378460e8d688aa314ac0dc450d85c22f9224fc5e10c3911f612f8f5506b50b6666b8d690fa5025614f890f122e2abc4478b371e02078c04a82b6851f34dc51b42899b660b7c16e85e30bbe2de2131c37704c5094e0ab84c6826f0fec1fe8283026d02266f48088849b04ac23341d588d6111c24f40ad802a0cb416c829b20ca2f8401b8145015a093c120824d1d92094a056c01500920a6c196906517c206f40ea814517fa0b6401581a1051e3e1c2358447093e11f41448427025203fc056447d8eaa1a5a147c32d00b230ba0eac027005214a40d0844b0e0e11f424f408f865a0054596820280930124196801501662f5c1478add00b6051428685fb0bee154404781d50bf6012456e8145002a0cb435186b385b200da0eac1d51d82128427282050055023e0248015065a02cc02d850d15ba05142fd85f70aa22f5c0ea804915ba005419680b300b617ec0a285f7001e11ac01b8e2d011d154662585508bf714340248bbf055e3dc4024801517ae2a0a286c0151f72012456e8145002a0cb4059805b17ae119c2fb8c4b002a012456e814517ae14322fbc18d11fa00da286c54f08cf17dc16b85fa851f0cb402f814b19c1058e0b1802a83ab1acc541408385ae020a024c6b1009101d630f8a82809301d400a8049006601f43c681d5001a3cea0eac32d00920514670807500f60054047c2c51e610126196804919c2320c0a88787011e424401b408f990601d41968015051e2f84101818d037e315c03c8c4a809301d4196801500b6017c04e829500920754250846708d200dc047828f14f10a56006818d0f1a2f0c01b8c6108da3ce20eac049088a0e5c015829503a901d619680150d460b6403a803708de320c251805b0a1a2e145bd808e80eb1a8c19680151f0a01d40948145001e3384235805f09461284272839711be00aa16cc1c1051e080a0eacc8b0406107416c81d4991700d4018828f04062de420e4c83865a005467084a30942052c272839720b600aa62bc1d5006a00c462b4c61801e023c62fc18d0376080262bc4810016023a617c075028a34a2158cb731da605f42da8b530c56326460b83c505620dfc47688491b7a13da581c50d0a3218924adc78b1d4524f617e83b5196e176e62282368a6b0ed476c8abc87c31e9463d42d787c2176c16b875b00c10b5e4ad853505ae0f8228ec6fb127a1db2070c10901c214724adca350a6a430429a895b07c2176c6178b69160600da617c53512b628a41f085db006e465c2ad81471686285260ac6e90dd62122606c3df0fcd2cd64cc830d12f5256e1f085db0a6a1d0e39a87e28be30f5c20f45ef8e861f8a29ac80f07c30f843f7853500c217bc4ad80370be21d6a4adc7ef20221d0c7c48afa85130514144453587c21fbc4ad43e187c214d46068b3500c111ee21b847a8cc71a843314c0f8d3e2f4a606c80907c3)) (q (ReplayFast.packedGroup 6 0x3a9a03cc46908da005403c80b3016a016c0a3818d178600da20dc01518be14b420d84a50866016c3bb80b29e973ed401b4edf8bc63b7a33dc3b90cf53b3e76787b8889f20242278cab94a632aa7a4c0270a5613ac7034c41802a36cc6208b391ace048401b4f3b90460a6c74dc52d1f4d35262cd8d48988f149474d47cd8d060a7c0c182b31152228c5728aaf188e1f345684f33864e27aa798c80f1e3f32d4783ce6b0fc53b662f18f5a9adb0f346b64ea98e5e376274dc81121791d163b68ae10e89323616b8787064e01346464e5f863a397a727c54f0a9601f47274e7f9d5e00da630c47708f2318272fc07f16a1394e8538a369bbf1ccc7d54dcd90460e5c210841f029e369614c802a8fd339ac3f44d938bbe3f126b8c69b0a461daa6b4c8110e5a3c1a6a3c96b12d2247441b8b5322521e4c4738c949a5334a409180089a53469409180dc93df05244f74d1fa0da457c7354b9f973e1c7472946d98db20b6a673c2ed053e045a22dc71d08b5334e3928ca191f214746f44c7d8d3a0a6c75e876f1046197262bc3b519cd2cae5958e6e9893173c1dc87d4985f3eac3f185e51f451c163e2870496c305444118b6085130c641444bfb863a0a225fcc5e10a9615344078f5e97a711c46174ba58a5a208c2868bcf17a52e5618d8d2896eb14447544afd903a1e6a57dcdcd15452b260a883190849248e3588cb28e77248c39d4ab595b21c9c37b8ac921d62bec1f44a618a060974428470d9e4236cc0df8de28e0b0a6c29686b119ae1dd437b87050e1a2dc45f989d7880e053c28c8ab715fa108a4a0c71f128125de5bf8615157125561dc8cd292830edc3e9493d864207a403f8da700c2153c6d98515025a17e2491c2d721fd1bfe18e86fe91bf39ac3f3430798fa1a745ac8d09034102160429142826f0c1c09b48cb8f462fe2175c2e705d50bd63d28d68812b0bd404a47618f22194238ac00d11bd0ef63d483bc8cd31a1c33444b38c621c52138c2710ec1033606984b2818f1cdc36a400f819a003a042c0c7001d018e042800e80b30164007405b80b6003a01cc039001d002e005806281bb002c06e400980120372458c1310c3d19de33b8a7e81b303644d8473d901a22dc3f187e70e7a32823abcf4f07ce351a395ca37145627ac4bf8a01189228b2379c93f0f6919d61da8a028c37150c4f545db8da613fa2bfcf3312aa27ea299c447116113fe01b873917a511762778421083e03f4125802a885731bc7b8428980fe0a221fbc45d0a6218c449d8e5e83c31a0c0d6888b115e246c4b481e1022e06ac27f8e0c85df06b417486831b490bae2ed8e9a844f3c8c1ef880b0fce1f942f385e51e59080e2bc857701c610ac55a4201853e060c6ef41ff972a0aca0fbc23706ee35c20f4c3211b662a4c0fb894103d107de54984791b6604b417741e9a09615241f641a1825a090a086c2eb12ee26c417e89ce81b326d41da89ca81ab27644eb89d4809b0184026810d01b21c445d280d481b3018402682d70cc6321406c8783081230c40d040d58d4201dc16b8bd30ce619c40de846b001e03542ee8532821b01840868ba505ae036403086a1009a07a401b81f7177a36720fbc6a1066629842ec81570e56161c1fb90d70c3602c20f4c04d186201340e08d9c821b3214026806105ae03643c184090e2230c45e7810d0341070603e8e7e834330b451c82d90de625a2086c33300f62d4203bced916f501366428061021a07040268aa10cea17b45e7404d80c20434350804d052207a40268019034207dc14882d701b20a5c11381c102e5013600c81c10f0e018408686630d42080c026800d00ee121c2f682d701b2248a026c0610402175c5ba81ff1f8a0132100c2e505ae03642fb84970f0610246168a39146e15fc32c89d28383018408686a1037a07040f441a180c204343508291034208040de81e980c2347c5de904b18ad068603086a103d23f243ab879a821b1e1c03086a105ae03643c188cb003224f418f81c3021a2fec6c98247034124f624b8a01146e28e4514897f137224f44e948cb8f063c347be87830f0e3c3403086a105ae036420488cb103a14b43cd86631e3e1c445e782d90bba28dc4b4861d16a616448da4f1f8ce607b43b948cb919627aa786c2d71471347e68f8f05806e3774344854a9a3f17b406ac00b0066035266ac4770ce1102666a82d70f06102266ac783095517be3f38b7d0bde347a255ccd5095629da0e9c27903a53a262f087e294a717cc57649a5927e46ba255c7ab14a50bae4d282eb136912a625584a89a2f3a2439b8c93025a119c6848d170a2a30d22d7c5af16653bfe1d586dc94ab39045154a49949214c452a45458a8a28e277ed09b0e7623b26c0ca2b0f5e3bba5afc9cb14d627f450989af14e636045af4eef945e27ac4ce8a3113722d7c5004edd806600c43a24ad99c4a2b64555905295b32b647358af495f71f9409687e2949f00dc233873515f527be1ec842281030204007473b93de27dc3d78a4e8427125c45382130e753b6e13d826d0ed93b6634f84711542146462b4ed5901a3c1a768c1511046109a114c03104512f665558bd89d8b0a4c1eb8424882b1dbc20a876a9d7f3a343f24eb98e66399a1cccccb07323e7a756c29320cd2f665ec8d551d593ade40d87c89d5b179401b4cad9e963d3c6568036937b) (q (ReplayFast.packedGroup 6 0x1eec0a1880f05ae2f7453e890d0bce1f8a53eca6f1c0629d447686f50c52299a486c209101e24342f28b7c921b08244078c5d006e3abc4d58f470412203c3e58c5d16ee1a4c533890d1af63e8c53e4bdd901e3a220a1c591101e0b5c393872d0e661cd43a58e6b006e188c0a187071df9237e10482d718ba0a846278d090e5a237c701873316822f747f348df9a121ccc39a80370e5a313c10482d718ba0a843ff88df17ba0f645058da316823b2a46fcd0904121cd440788de9d97377c2988a029c073b2c5284ddf94a21ffc5024db18ffe2912684cc4f0412203c62e87a305420cfc7448e03185e0b5c6d887ff140a280c2988da311da282c3158b591a1228226d8c2d714a229142988da311da29bc3158b5914ce34263f18d09025a2de47e14c4f841231741b682a11942347440787270f4622e436b8207189e0d2268eca750ffe283245bc80f116d3286104880f116e28ca104ca2d16a60db43d18c5d05ae36c47a485950f761ff43d891550fde22e41508ca114ea1ba47aa84f31bbe0ea441e8d0b041202f405f8d1c9d9729147658a6e9eab3e8c3f38b5914de1f9439a8d6b1d962912650cb5306da1e8c62e82d71b623d242ca87bb0dc21ec48aa87ef19413d2652887fd149536c616b8b530f460db43d8828f0f71362645c8db10d7e3622690c5711b7a057c6904ca18e4e1f9445c87271f46294c6504d899b120d32765c5311b45380611d90371c01328676587e298bb02ac51c8ca10f0a2ddc5a987a306da1ec4113828f0f763174853822702ba28bc3938c851cba26744e982e912193b2e3f283a9025a20f423382070a221b6a650c0ab1e191a2634481a081573d2476580ab00c21f2c5a9836d067e2b4c78c86e1082218f48548725103e1a6465086d69e93104476580ab00c22ddc34c88b3190a2a164bf8a8506022672765cecb140102ae7658a010f962d4c3d880ab051e2b4c62e40ab96ee02ac172832f08222a165428b18815702ac41081de815710445188ecb0f961e8c150862911da280451585fb16ee2d4c1b682a1055e02ac62e8ad3190a2e5c4ce8c9f05720ba4180805113a636fc4bf40ab903e22e45bb87a306da1ec415082af067e0a3c2b8834b190a0ea45cb899d0156327c180897e9d9722e45a987a305422be41d78e270dc220f468582071e9218f48538e09146201843148ecb14553d265a98e2711720ebc68580e515f2136415087f510f2213449686f10d6e1e1485345a196a6389c45c83af1a16039457c84d90fea1e8c150800311da17fc2b885a09d9715c447648b79aaa400c45b8f069c1f1ff45914e018c823802427c20b109d358e2cd8b2c99ff0a4c41181511da2109460c903e996f00a401285b698e70b1c5d2c78d03392d7e63987b493cb0d9c596406580ca002c3bb82dc935f279417b89ae8fb31a4c04147158d3a020a24cc49d094a11c40414453a37a46b416e432b83561c7c1db8eca852b3f7c193857e843b149c22584a48427358c51440859f3a02120dccc9b0dad068e4f5857f06da2322081c69f011214b42a38785048a005c5d2846b094a2f9c5d040ab91660cc40a88425084241c4124802b020603fc3138b1b0932006a054d0b706b1029625284a308663d52044c6ad103a14b404480a5005213b40dc40a581123d24356881d0f3614b40528e0f0c3a02ac0a3814d1ace32dc01b8433178a1c1c22940a581121ab440e879b1e920c84195852d0f06089c3c28be70e2a10cc0308cb71fbe0a5405280ab0a9e18941098035160640e2044cf490d5a20743cd852d0f0633fc70b80ab0c4e189428a87850fb202242869039006e1c942ee85b7004a38640dc40898d5a2074296879b1e92385c05586270fb21e1467f86250a2a0294054832106561e0c11380611fbe3f4414a85b7004a03dc0dc81a31c32084c23485e3228600dc137909901120872109c5bb0bf617f4018823520722d7c38882128fb300a427781b8842717dc10987d89e9314b440e86ad002e32dc25284331e923d563c284529ea70f948194f478fca3cfe7c087e29e6f024c8244f1f80fe369c7328221216e2efc7dd85110dbd2b5e35083a50e4a2ef466e8ad7006d382639286d696430df45908e0899a32a4c6d98515155a369a141c2fb05060edc38d8cd086d331244288e3f06d12d6e2de85c516b52e8e02b80011745326e0fc8f8f0edd322e58f847111361a5403e854b0a32411a0e3c807038d2da67358f46901711c46454659853e1e741da865915450f9e2cd8848844f1e143c382270e5a089c79f87cb1e6e1d54456880b0fce089c13e880b0e662ec45b480370812426c853811f07ce0f8c3108497232a164464d4d8186c60db41ac89ea97bb09f48a642278f0e089a5dac5311d8d089e4058f1f08222ed41138bdd1e6e22b43f287e31cd60f5c7a98d810c5228c26c0c3d705ae24fc4f587cb0eaa23b44578d81101632945a64f5385ae1f2c3aa8a15145227ac7df8c311b012f764058e02844f202c78f8497044e2f744f54e038fc62a9c7354bb5976a202c7c487e2976b202c3f24b6987ae0f6401b8e6b10162bb2113c80b07be089c60687e516d20c842f38e6b0bca09dc5da4a19943227443d78e02976b2ed47f14eff835a3bfa2f7d01111bd071e2f781c71cd5317e5b98d2e97af1ab429687750f363e645eb4bc385021dc20c6cd6b1e86) (ReplayFast.packedGroup 6 0x334a08ec1490c32400c87240c5864a3b42041c0830b36166442640838f721ed41bd86ed1099011e08e8a39005b011c0168b530f460db462e811d01063a843dc8b77055e2aec6bb800307ce179a023c02d16a61e8c1b68c5d023a020c75087b916ee075c023888700a70bfc500404796a6317408e80831d423c643d1836d0f721364029823b11720a844188e0110e2011a016cb5318ba04740418ea11e321e8c1b687b909b2014c11d88b90542283c1d7883d1a16057c072884d106224b447d80c511da15c401681d70b41031611d86410d7e1bc2041cc5d146a020c1fa805302ea317445c8b7716a61e8c1b682a10fe21ee4062859f0b36039444383e706960b944ce83a905360bb41a98a4b0e2a369c5f08a8a818b2d4c3f88f190f460db43dc84d900a608ec45c82a1106221c415c800303ae3804023c8ed028600b4000815f06920d341df80c4805b014c5a98f1904761e8c1b687b909b2213444b884910fe20c443888b90542062460b820f008e031401681110c6d0ae63f885ff07ce13ca041cc5d0f62020c851849f0006075c15c81431306159452542b98ad6127c62e87b10106428c4bf8b531e321e8c1b687b909b2014c11d8b7705420c146a0856509ed020e24f82b9010617fc5bb8b530f460db43d8833f0fe21ee41f3856f0bcf221c279456f90460abc172917f0bce2672279c7a300a62d4c1b687b91e32136411d85ff028613da1f3c05316a61fc478c823b0f460db43dc84d911722ddc46787610606342c443892f0c5e18ca15cc5ff00a62ddc5a987a306da0a8433e849f0fe23c643dc84d904760ae446787610606221c58b892f106e1aea15cc7f118ba0ae44b981430e2a260a0a1c05316a63c6411d87a306da1ee426c814307cd0ae60298b530fe23c6411d87a306da1ee426c8b7705420c146a084f702862122041c2b9093e19f42798c5d16a61fc478c808300a62d4c3f88f1904761e8c1b687b909b22ddc150897f060a350458b8a2b1b1a15ba041c6e10fb2020c48c90a6857314944118b530f460db424f87f11e321ee437085910ed6146430e42318e4a33b204dc15101363b42029c11d18ba0a843d1836d16ee327c15c805100a608c451a462f8ae213da2f3c29b155a10942f381491e7600dc00c8d1284631ec48618ea10fde0b941578303060a1fc44ce910713220a6c6df862f02a23b44556809b0e2a1aa434e8a4914d635f4539409b8a4a2b843b98b0b18321d22029cb7705420db415c8c9f11722d4c3d18f190f72136407680530c7a026c1188831125e218c24f830511da1afc1a6803d00ad18ce5a98f1918ba22e43d182a111da194435f883c85db0c0c4ce82ed0c7108c65bb82a106da0ae43d188b916a63c64118834d007a21e408883a90f7203b464f87b1067e127c1818c0305da0c144ce805710ba21ac062856b164618cc31cc9d9139e2d848bf463392fe2804147862f85360d4e4118ac881372ddc150836d05722d4c3d187b901da3c6464f8c5d117201041a9823110f20d340888571018a21bc430809a86a7010407684d91062218c04dc057060a28d2029cb7705420db415c8b530f461ee40768c9f00a601041a9809b00ad0d4e5a987a306da1ee478c84d9023a22e4150885d10c621ac4188db5046221e4535834d077e15c4062405396ee0a841b682b916a61e8c3dc80ed1e32136464f8c5d11da0d4c182805314ce18bc55943538f460a844768b531e32429c35b8b7706da0ae43dc80ed09b2327c62e88b9055e18e4533892f06060d4c118899d1c160d34531803d0c6a18cc6c5463996a61e8c1b687b901da3c6426c88b9054236d4418884d10c6225c5d1414396a61e8c1b687b90b363c6426c88b9054234840a146379c0a20f20a1ce0111d9047610482d716ee2d4c3d1836d02863c643dc86e1023a328435b90a7093e18e458c8887182a18dc5154639901e0b94181899d05361aa4623876d0e6a00dc1ec8e748c6f136445c87a306da0a8431c8d2111d9127e62e8a3483433b14735411d98ba28d40d0811d16a61e8c1b681430f723c6426c88b916ee0a8417f8c0311da0ad44438b211d3a0584424892f0c6e1afc1a6803d105d068608e8b530f460db40a187b91e3213643708209101e0b5c45c82a1140a23b40d08639141a1b5c103849f1ba60d2224fc2a10f4622e4104880f16a6050c78c811d034223b4735849f0fc918e63d186390dd6362224fc6e1075220f487586bf14190686393872d141a368c505411d96a61e8c1b681430f721644104880f05ae22e415081a1140a14c42b88a03069617845a083a9093e18846a58525023a3cf20d0cb530f460db40a187b91e32136410485ff18ba22e45bb8a3505fe300c443823b09ee3484424414384120b5c62e8b530f460db446f86e10f7616440a181a11bbe14c44868db11d9524364078bdd0e96127a0d0c2090342374473545e7883e41c412841a196a60db43d188df0dc21eec2c88209101e1f8c5fa873303b21d220a1c7a30542237c2f388ed0ffe0cfc62e820916a60db437087bb0286203c0d08c2f121929f63148a3e921b282c31886291a3a1bd450441a191be179c3ff820916ee24342f28e6b034208244078b5883433abc0d083d70d2626644678a08921b082419f82a111be2d4c1b687a30dc21eec0a18e468bcf0cfc1508c5d04122d4c1b687a30dc2)))) (q (q (ReplayFast.packedGroup 6 0x27471b818f058d0a2e3c890c30a7a0c94048878d008a153403e8749006d093e19285f90a92051409680b1083a017c6d241d1864a07446b583d7091e052c015828b049d123e6b583d7064a2044210440d8f1a0676781819c83a3152c7ad848e833f06840cf814b028a00ac0e8840d0a96123e2368640881b052c01583251ad60a2c1eb824f9022107a0e8c78b0f22430c0a28199034214f44e986bf00920c94048869b0d4e0a640e8841f049e17e401b854b079609fe22b8044849f11b42a58211049e21620e8c2990d361afc0d0867d0f161e448618793128a2ca44a68ae5033205144e98049064a02443ac840d0e9e07442a585bb0bf2144410882410db609fc1ac8eba84ff293451c42118c1a0b1a0e8c74f0d4e1a6c29e845708da011401b887d0422074413f419f83420c940cf846908da124411780b5016e01f402f803700560a2c0c7841d084e1d6477d419f8f1606841928791033e1fbc861854b1d8a35aa0cfc67d03321e2c0d086bf0f262514594854b064a16ec0cf8d6b07ae39ca0cfcfdf1ce60ea486f4199864a06640cf839703421e2c3c882d72186123c2508527006e1d2435f80490a9616ec5f48293083a0ea416b857f0f22430c3c68ffb0f2643844a245278bd2152a250c07d167d12662bf879121863fec3c98945155e2ca44a68ae5128e3aec0218a38891f0b5c0d0853d13a61afc024809108ae11c43c680451ada149a022c57f0089067e0cc878b0f220b5c861819e845f016c71b80b0833f00a40d083250f22067c294822f070a35b43a4852719ba126c2758ff0845f06845f482d70afe14a43c8819f05ae068429e89d30d7e01241928091045e02c4247849b08ae1e34022448f804e3d8426f84eb0b1908be2948791033e0b5c29e80910f1a011422b84a3013e153a022cffb0f26251c4a6894515ca2ca45578a1b008a0a9c5528a4d0776010c08b850304370004433404593ea27cc6f08996808722e41538aa5149a0eec4218d45022e140c433802f008a010c44b88ed19b20d3c1178df283331e2c3c882d7218606844e986bf0092067c10d84a108ae11c40cc809d0f1a3fec3c9894d128a2b945948a1b0a9a33044f54199828a06842368037052611a423884570f22067c10d814b05ae274c35f8049064a12641cb802b058e3a0c0c7819913d638dc7fd80b30f26123c4a689450ede2b945948711154a286a24cc1a108e2115c3c8819f0436052c4e986bf009214a433785bb0a9a028424c84df09d64482337c2d70f1a27ac7fd8793129a25145728b29149a286a250c2d72186067c10d84a10a52128c2dcc0a10a9d12860a58325072e16e4015860d058e063c2a780a11ec238dc6a784a08c1b02742a7421b828a149c10d8cdd0a95086e1c28049064a0f2c08d83590422087c10d860d18e6102c05390608a4f0e14234846d006e0f2c08d83590436102a160c93f0f71068619282c103422a02160c2c1150110564b58969106e2d4c3c991b71ff10b0641183250ec21e2c3b485270fb21c1438a849509c213bc0a890690c4a00a43a9841509362c0c67585fd01620b043928d03001a3f72160c2c120323b74235866f02e6016a3a9c3250ec21e2c3b48527092a054431285bb09c213bc7ef86bf0cfa1a6c3dd86d520061d4c09684248fb30c9438a878b0ed2149c0a886250b76125427084ef0ec23f7c35f838508420f3401b85191ae21dac33e86d50f7728dc51c8a3114661fc46d54769872e1d840a88049064a14b474f87050b6e1e3402f82c7016214ec839835e8ec335d419285d90bba1c5401b474987960d64135841c8e2b05442968cff1d3d1afe65386be8343204c0a881a11f651c160a888231d3e41b467f84210d7639ac86c812d0bf91afe024899c8d7714b48368cff1bc51a860a88e9e8c832fd401b4639a14e348a31bc5e3179d18ce626862f979e40a230ccdb71825179e48485e68c131a8c6fa44ff90262f6225cc7e50fc643ac6b5447786320f546d343eb8be642ea1d2c2a91ed50cce34d850c844326f44df40d38442086406980c9097200aa14ac031006602a41f841c18d623af20d1cc850219050655280d50fa104363508dc70f06186414a86630f0e3dc43c28a390d4205040d188f9034a07041938a370bf6274c500829f021a1fd41bb8f17115e2d4c5bb88ed1a6a3a7451741c193d628dc62e88af1699068e0a0847708f20e9401b86630f061864350872511f206f47ce8b4f03460c9c2f68ad722720fac56786090b71068e3c18f9d169e30b43928787021a0a3c51b854d0f0e3dc43c18f81024e450c028847d195e068a0a0c3a50d420ccc0a087250ce606f46188d9d19aa37740e0807d0a9a049c0909143016a01640f78d1b1c423f420a0c46b0e4a005419986a1074a13fc7648ca50f0e1e0c3c28673037a3e5464080b3028211f468d8cf307421b5c67e8e910ed11866350873710123d1a2f3cd6b208516863f782270fce1f8c1f18733149d15c6404820e8adf1ac42968cb31cd6335c79d829b0e6600dc0a489ef1832188a279c80f1e6232d43998b6887cf0a6c1f3449f8e0a3cea1f3c32d1e5d003e007802a86a71e943ea434d9ad63a32176c59109de318c51042b98d522e4211dc6870f25083e3968f468313359469441438e4a1bdc36b86d50eda1dac28e826b0a0e137414e8037166600ac3e480f715aa) (ReplayFast.packedGroup 6 0x74e0a3807b016905ce40e88b302a20cc405a817303a63b2409584250ece41b20e9c33102a220742ed86cc82e7054419880b51636207401985250d9a41b431385110a2a0fbc08084391e161dda07fcfb7006d002e0a8807f05263b44212901301fe074c13a8173001638da026c04d00c10296356852d04fe2d5c7318245002e177c052469f96ae20845ca83870d3e1d4a122c6ad0a5a040c73182450a2a3142052c5e31c2e029401b84ed17891d5e356881d0f3633dc18d8088845b0a7c1da822c8ea70c6c1e4818905ba0b6c1c48d29213234b40e7438786360f240c482dd05b60e1c1c48d2906c209cc62c45c3900222322dfc8650b7e170c54d807317a11d4665a8caa8e9f20245ac4749a0b2154a3a3c7e71f223afa202c809080a3032088cb2911a61f543e882690aee15e408884fd174d1cf601e80e3018516f676a880d063630348038b870a323d422b9c3711b19040e5ab8102834731241348a9a809b068c02644fb8a2a0b7c27ac12d16f10a2e1398b5c8443202434c820e809f16ec06a873d147613ec027832713d61e1c0d1863a828303d469440d581aa28ec40484f481ab0a2c27d82d714721e7419389eb0ae603542de86af00c21e1c1108c5d115e25a478b8141034a1c4447c9025009915ce2b985bd85ae28e419389eb09f61e1c00182208ae7198c02744f58b7613d42de8bb114763ccc27a85bd0b762ec451d8a39051613ec3d8833f075e1d1c06a8573054e1c44614896916a622e446547478b762ec451d84fb0f0e18ec70580608ae70a2c2dd84f50b7a2ec451c8a3b0ae603543c3822105ce018419f84fb11f214740d28de91e4e382445786e11eed13d627a86b709f61e1464644f58b7628ec3a384f513d51d1e2dd8a3b0e8e1e1c27d833f092e1e7c35b87850eb617ec69b90a72136387a3a3caed1f5a1f9a2deca5b148617142de87439472168616b8a2a8ae71d3c51682d7145616f451444f58fce1f8c1f1873309e913ee3d885bb0fde1d0c3a4828b185a20045d885a114b627ac1b387510e8e18c452d82d7149616ec3c387850fc634dc27d90a70e2215ca3a8c7b10eb630b23a4c74915a51d3e51d869900c11d263f785bb0fce1f8c3998fa28e872a0420e471588e633ba181c30303062cc43bd45298d6214a425240f1815e03c48a14523909a2282237c46f0a46128a382ca6107fd106e358841a8dd71a6c396833320711ba63148183053e0ba415988f70f9a2ddc37781e08d7f1a64392876c83130c6c5c383c90312410235dc7831fbd19be3f9887a8c830f34801419b920e066a202c3df1be21014095812712d918363f28b750da917e601a803108cd06ce42a8885036517d60a38f95015d17c65998eb68bb73ab401b45b98e161f222cbc0631cc915fe1ed89008a9300d43998ea28a4f0f7c3a88b8289eb119c3a18036899b341c26684f50ac620b41a2451b9c6e02ba255cbbd179e3e0c01b44a18a36272a24ec17f06fa2ba224dc9890abe290224cc9870abe28fa1c7c38f023512467fd8b5e83e702c405781f3066d123e03f88c71ad5123640887ea88631bac3748844883b297452290970b7a0b5c52844178afa15ec6de8597109110561ec91951e991036218800710e1100e1ba876487af34cc51842c594fa2902161c2e7046e311444142c1a01a107a145ca0716b6280a13fcc310a8e0222127d0a716be090646d8a2e845f2d4c51b8211a14e1ed20e8ca8d13c906863b8903f0539067e4d58a6714f629d44738a6f184a3fd20b6c16d14dd06663938f4f0eae1fa20b6c9f9141e26ac3cb89e08297463c4fc4145a2d629ca053c6b10935028636f851109c5027e35185da808b0c940d08045013b054435d8e9e808b01141c2839706c606843c58199051e274c35f8049064a1e443c682c313d607441538be9013a3fec05b80b3013e105c2018067006e02846f790c281431e4c4a3894516a62abc16082d3135a06b4538409d86c602442948be91ff6027c01b809d0526028420b854f0a9a124465885f8813f27ac3c88f451e86430c7ef84150b762cb45268a7e813b14f43c88037033e064c2a590c304fd01160cc878b034214f44e986bf00920c940488791013a052c163816d08ae11c4236878d028a029c04f854d033e08d42fa8044833f00dc2fc819390223b120a2c0270326153405a81450bf200dc40882930be1064e22b853d01221e4403e85491a5200dc5fa811b008905b6192814b058e02740d0878b03320a3c35f80490f2208442a5854f0b76027c0b6822f0f1a3ce433e8529093a10ec27684df0d3639cc1d481d31f7605cc36a8275095635ac86191751a8e1f520b6c44520be12720a5c09d005201245d2819302de05b40cf82c5013a009c0cc878b034214f44e986bf00920c9404881d1029612346b541d1828a01f4058419f82de064c04e802703321e2c0d0853d13a61afc02480910f22152c7ad8aa108ae00241af818f008b430c022418f9022294c320414b82b600241af85f90a2214648e986df093102760cc81a1033e074404e814b031e05142fc85b91acd063e04e81a10a9e052c04e81a10332067c0e88049064a01f42fc8d670a16027c24d82c7081a0c941638199004a091c1208d29083a0d7c86c414b813a152c0d0409d834206640e8878b13a61afc024832508ae11c4234846d049e0a2c0a5802b0a9a)) (q (ReplayFast.packedGroup 6 0x208400d8a1503120e240328b1b1f7d01de1938783146e000450085bd14721e147b88021133a10443c38b97009a0c6c5c383c9237a401c0d281c900aa084c2fd8a2b0f420b2419f828f15a604444ab87b906c6207c0c44055946e28ac3d081e91896021c031897f142a00dc18080110d1e364c0f1828f145a2b4c4458b53045e348c81d84bf1dd50006026878700421e0c51b8411172e26741938a2b0f423dc43c2833f01f61a6451c87f502ee25fc000807709562854043868f00aa2d3c4ae828f18dd000651b8a390fea0c9c4ce82fb06ee0fd432b833f0bf6084c000881d01122854347805515ba08dc37090a7075238ac4d086be82ef28e451b86990cae07a419085fb04262bf4000c7f514561e841478a2d197e00044ab8b2918923c4a026c78700421e0c51b8411172e26741938a2b0f423dc451886830346280405b8377051e28b40ae8cbf15f625744ab86ed0dde229c469804d05f607fc2028eb1187a24f43bf82a5054628ec101404d8f0628dc0d18a01064e28ac3d08f71016e28b41478cbf12ae234c5948021133a10440ae8787172e25fc1808177089e28e452a804c83470084193881f0ea60e1a0bbc7831ee228dc1fa80b70ab103ee1ef874f080900063d08e2706ee0bec4ab84551652234c38c80010af215dc02681a3017612b40bb882a80431e0c18f8613064e28dc0468551080a28e452a8a2d02ba0a3c5008a2b0f420c7c3c38f7106ee31bc010845512ae24f438887cf1652234c2fd8d9d04b21f5446083a9074e03ec23e8ce08aa31e1c4dc86630aa1086e56f8d5b006d00fe40187d30bb6288201dc03f0075010e5b582a70436010a3cccd851f5a01fc2f98bbe8ecb0a9441740cd87da03323a6c81907160f3c57a87e51d1a049c3f0474b831e2a021e0c3c11dcd063e408818f158235aa0c7c8111d56063a114c2291ad51d0607a80088e17351480246fda14e3b8a0a9c52d02a51bae296880f0dd51a264a8883b128a2abc4a388b907561a22308c76d0c221dba344c2a706ce32ec6af8349034a2e62054c0a9028305041b042eb86ee0bac14f912e8c6b0c6422945b18e961d34411870b16e22ccc2d889d688970d0c2f842b985360ae2034c8431c7601a2203c52d0d4e1daa08cc6871bfe18c43f88b9f191e39c40c58119174d003e00786d481a7208c3e187c9080e2dc2007c21f0432034c01b84b51836003a20ac813185d0f8e14d8323083d0f664098dad1aaa30bc3a0803684af18a45cf8976849b378c6d941f385363b420eec06f153904260a0835881cf0d9415082ff12d625a44b888a7106e22e441d8c03056a1e4c1a4911707fa395c1fd81dd01ce095c084889e83d735ac540412995ea2bbc7d6412587be1ccc746824d024e1d9204fc635105d01d6396878d118a402c1ec811f02521a54338846b204a06f45bd868905ae1bf43c28789013e112c74981f300b216dc03a409fa04a1a5433888c5201604a408f83d916f6027c1f1873b0dfa1e243c28a87002a049423581a50f32014420a81eb016910561f1849707b219544dc8f470dc2105415a87ef1c86228c5578c828f3306f48a146fd8ab2089c8cc409f8d2a1cdc04f90250ce20f8c0de86fc8f2f2f3c7e147919cde26ea3b4c7250edd0f1e01783c68ecf16ec3f144fd8d0a314a026c7a718de2e341bb81ff0c7e0aec3bf82a30af215dc22a80e309fa01323b2c7dd1dd20b8a3b0c99316690ec60d883b1059d058e292852b104630e41cb8b3d023e053c5bc81628eb708c43928c9a8eaf0c2434381ad0f262ac477646cd82a20c4c1c283c910461082357c4710d3630cc72c80630a9d192617983b50bb618045d545db92e220ec30383fc8adb29642b28d9b0ac2262437f8a1e8aa302dc4564511865a2db2266c30f0a5614945568dcc88f71f2c3e744658a5a1f0c74f4443853619220bdc9a7031626a2000c79d0346217c4368e2712c224144ab88d312ba229c3ea83b904d20ddc02680010546030c15a82b30af6015c0bd84cc809b389c4ab88d30f3a1f541dc826906ee068c42a886d1b7a15e439e88c9054a030a010c1d70f3a0ddc3c2804d145a28c44bf8d3714aa04ec17e8e2708aa3b3c4ab896112c61c7c38e83b90ac62ca4482883b005e341c20088a108860084143413382660ee4468443986ee1fd43ce895d12d6389c3db81730b3610c205bc785016d0cc64e98d5904ff0ed417540b7816e089c51c8a3100c228ac50083770fea1e74517862904fe30c44bf833113a6122c1da856d1e390cc640e8cfa84ff089c5178061145602dc2cc859b147228c450083770fea1e74157899d172e02245f182fb06560b5450a8831108a218c0b9896b114e015479241739892249c42840b7844e28e45188061145628041bb87f50f3a0abc713895d12ae2d4c489891d1652312449380b70dc2104440e8173142a1a0413f8cfb133a2e5c17d81ff087a33a213fc2271472389c4b1883b12ba31143fa879d13a638a43cc85eb076a0b9c6188f3712fd05ce40e8a01044e28e413f8bd70eae08b44e940b7844e28e4713841112ba31144898b53044e28e43fa8a3100c21e74608899d103a1abc3cd831f13a6220c11685fa8017018400d8331163622cc0a880b5016e04ac0b9800b1b9d0fbe0ab847a807700ec168424580521542080c6d71f1e1dc205bc0b708ca189465b810114c9) (q (ReplayFast.packedGroup 6 0x361ef80fb05c600340b8827306aa0d7206ec001233100361ef836101f60434006810301f6043407a870709e60f7c16e82e305ae00d40188b4704f609b40e580dd02220504353918282831dbc32a84e50a5e12242a74111857a066a006c4f307be0b8c006810f04f617e4733400d800213cc1ef836105ae00341f680a50066049c2408acc821f073c3968c0b1cce14543ee8036821b000427983df05ba2c1418e8937020735ac2a640fd86ba08940128d2881f713cc055807f01ab00046dd40ab80022a0a052c3590e820d82049c0010e2229ec46b82dd05c61fbc1728c78801f003c36b407780b2450a032c06514561e8451b4065946e1e747864061843e0f6c58740238f4e15f2008c0150d620b5c2968e6b0c4a187425280fd09d616da005c001141e157c4bd4003854e385461340018f0e002c011881f0d320004107800280031e143c18a370046002c34c88b312fe024c030899d002226e4180800113d6011c4458a2f172e2a1434781e31152069448a88f908c628ca030cc850045000e3c18a370016008c40f89b9147228b40ef8023000227ac19780028017018400585ff00ca008c3c1818f000227ac4dc8a37001617fc0118a39190a000a032cf7b0125002e5168a31115a1ec401188210126120c3c28c85001613e44bf800113d622b44dc804711160db415080231456024c1fa80770f0a32141eb8a2f133a2a145cb80110602228c0f188f711c606a426d8dbd00c9024e0498a14807b0f543a387e7007a0b6c13d8d6a8127024c3568023101a02ac0c780a481570c5401140a5844e1562049c785004600044f58783190a1e1c0528a3715a618ea001c7f3000501de00089eb0f5e1ea43a1403d8fc62a9c6b5402380ee0884011826714721e0c51b800113d61e8c3c3803d1372280402383af119a25a45b38703170216ec06a822d036d01de3c18a370f0e00f4011800113d626e4030828f02ba280444682a1145625744538a7914722024049807712fe0bf43c28cfb1a49024e404800113d61e1445e8d4d145d01de17880768113105c2c9857a80ef008c00089eb231a1caa027c3c31a2d00f651680238046022450040239ee222b400089eb044e28e405588cd115e008c50085511862274c178897f108632e40498c04804700044f58227147222b450083af133a1e1c4dc82a105f610445cb81f68003013c51480fb133a00f45188f710002274c1748077053e00f40278023081206b419385fb145628cc86288ed07ee22bc50a8547021d01de03b8a0081f701dc0468a00816f05bc54a407780ee0fd40448783012b057451b4089844e22b43fa8a3880ef1e0c01184110c7a28dc853803d14620c9c02785fb195200044e9807714720ed41618f7080ef28dc02783270bf60004011840913a6089c3c3828f1eda26e2027c04f0f0a00f4518899d145e1a0c3c18a37089e28e4027803d004600044e98a331462267464787871236317c4dc404f807a023403b804f115901de0468a01064e28ac5168785004600044e98783089e28dc51c90a71de501ae44b820c807b22b411087b1007a280401183271456102400089d3147201ac516828f178e25a45a98787197e26e2035c00113a600f45008a39076a1fd4035802314660c9c3c387851372429c1bb80770426324203bc5ff0fea00044e9802308121044158822c80d700f4500802314660c9c00089d30f0e26e417384110c561b8c0358a390fea122c32c85fa80d719f42b8403d800200f46258a15011a267440f8699062a25fc00889d30f0e26e4174829f0f0628dc1fa802314660c9c51584090f0a1044853862b0d1e2e5c1008d2f122e02544478b37034e0acc6de837d00cb22740f3403d807a040c7d0403d8f0e285400089d3064e17ec046899d004628cc20489b90f0a28bc315868f0402429c45640238f0a008c456803d011a013c01e808d021900f60118327000200f45188725103a1a6470d867100ca19ca01ec023115a195c01e804f816e3dc201ec023115a1e0c1138a39103a28bc4ce86830002356432b89d3064e1aec1fa8787014a26e40058b97142a0a7c17486e912fe0dfc1be8011012a0bbc5b7888900d62c546bf8ef480470c9c515800113a61e0c51b87a1145a00f41fa808d133a013c3c28a2f0f0e18a44dc8b97053e0ba47848a3915a61ba41bf837d03c22dcc5a98b771b5e23b4301866f0a722114011882711b218142b18440809f1e14027406585163f4436f404f864e1e0c51b803d1462019451c8a5515a628b451587a10e4a013c78789670dc240ac4b4404f8002274c1938a2b0f0628dc518803d00ca28bc392828f0f421e1c4dc829f011a26741748b9715a607fc0278d8105161a6433940658e6e3b5202ac21f1c561b3c23f404f807a023400083cb0a3e0f348118739181e20a46ce403d80aa113c01e403b940226e41738b25080600ec49480571fb601ca01ec783146e0574500832714561e84147800113a60cfc2fd804f14521e1c4dc829f18de0ddc17385eb12ba255c0ff8c4511ca234c1d981610af215dc01e840d0e7901563c18a3702ba28041938a2b0f420a3c00089d3147229545d5896916a610aa026c1710282349a010cd230f6e26fc1bb8a0680030c9c01087830f0e1e147b8899d08222e5c026800114020c6c1e485bd200e2e1c8de81a50392015451480770d3e) (ReplayFast.packedGroup 6 0x50451a40a1814227e20a0c2d7028201fc2a78fd10dbe37a4609846d1f5a0b8a0a0c00107ea4554093894716a6186c51b412787ea2b2a092c00301a9048e000805d0f1d04867718d2313e103e6001872705ae03e456f87510eb2015409080010be63d0c2a5854d12723bc42398b0d1c6d0486393821a821f0bcc33f8793128e2dcc7f586290c8a254441d8945155e23ac14f8c3702fa06144768daf076214e46de882b10de227442482870b2615942678c070b7e030c2bd40fd80062a0202ac0551e0903ee6b587df19e903e60008003150501be000800300de283c0c780aa81e71bdc40280030e4e2b6c25c860c80df000c3a58a00809b063c40880030e4e2a7c6ed8e5b08cd002e2b089fe80071c9c407800b00061f92005c8b7101e13cc55a400389e6000c393880f1d1222dc0268f9b001601bc7358037023e00045378b43238d01be393880f0ece1c9c40788b7009a3e6c005800104ea0b5c51580030e4e203c7448a410a6222dc5378a5714e2019487586df0dc2129c6b9849b238e1644091400b85ae324c0968e6b16f209d4795847f086e138a001c001075222dc393880f1d12013405282d71456195c07e8af1156a0194001852d001627840a58a45141e27e453385310c5223b40b688af01e604244c6400b8e4e0294026880f116e0ea407e8af1156a000c296800b0cfa19fc3b5877314d227cc4ed8a090dc20a043ff82f31839002e39380a5009a203c45b83a901fa2bc455a80030a5a019474482d71456002c4fd89ed139a279c4f987ff0a620bcc3148abd055a251c4a6894516a623b457282a9055601bc37987bd0dc21bb4422876b104e1ac422f8997059a1d5a037c3a901fa2bc445b800b13ce1c9c4078e8913da2ad4052804d0006164407c400b8e4e0294026880f116e0ea407e8af1156a000c2968e890016291c50189d51b2e1ffc03791470b22267c5e489231cd5002e39380a5009a203c45b83a901fa2bc455a80031d120b5c5158531021e164400580f98246000417882d7145614c429683a9101e189c30e8e07024240bc73580f9124640fc19d86e109320194092894701f62dcc77082c6824b195c5b287ff0745048e296880f0c4e18740a68e6b19e640fa005c5910e4e0294026880f116e0ea407e8af1156a000c2968bc90c4e39ac81f800b029a33ca087c52d00ca195c08782a70246282431488ed115e002c084918515a22662091c2a70a5a019432b82f3022229a43148eff1d8e26b4084898e82231ffc4f2410f8a5a01944f189cf0d2e1ffc59681d105e204263588a8e80073a2435b800280df01945238a030ffe0bcc4f2400380020b5c51586cb012201942ff87cb02120434087814b148a288c50789f914f6299c298868106ce18a436e800311da238c47281b1035e01c403788cd121e22ec60f8349069602f40888873108a04fc11583f8822322444138e050879043e86d8a1d02221d5408741118cae0b143148de4821f043c2ad8a2513d21ffc50c8690821f01945238d970ffe38ca086c001021904260008109021b2a244f0410981260bcc86d40fd8e4e392207dc945155e251c24b8d7d05950296052880f0e4e03ec0ed8f0681f702944078ac6814b024c54080930e4e1bd436a80a501aa03ec60940a995be3c3c10f80371ad602a207dc6a705ae063c07d84dd0a0e3f4421a89350caa1e3448340fb8ede09ac11f829d002a128c252846d086903d600082d714562914298841d00ca29ec6b78576815312fc2878e370aa5029637a8abe814300043938e5d141e013405090d3195a01fc2a78db31ad61f6c3ef848f14de3bc46c289ab2312271c37086f51cf6299a050c72705ae029403f854f08da11a47d687ed05c635ac13980a0814b00040268a828127000451a404d901e0662006c093001a1fbc62d8c0d021a0422006c001012600341ef82d709e6029407a828f009a00d439a80a91cce09cc2fc8f2300fe043c51a404d87be0b5c07e804d1e460c4c15f8b830a4e048c6b58eb9006d03d6000800d0f1d029627983df05ae1cb4733812b0fb617e423380fd009a474a049c3df05c6024c0e580f5014a13cc39681eb1ccd03d61ef87ef16b1029600083df05c6024c00688e714f6072c1f6835d0172019400082d7145613cc3968a5d1ade399c69185bb1ad6255c52288d31a01024e00083df05ba0b9417181a5001a0b5c515806501ea05c469381bb06c202941b182bf0066049c7338c0d09e61c4404987ef01f6299c6b789ab138e060c0cf40f582220f7c17180f5039d0446000800d07be0b74171827306b20afc3c7410f85ca01941888b65128e2d4c1088d90821b00c401a83df05ae316c7f18277015104260958e6b069903f61ae80fd021103d61ef800d05ba0c4472a82e30376043c0f681f509e604343ee8d6b024a03d4233410f9c3235747f2410d80023954279915507be0b7418e831105c6070c172800d067e0b2416b8a2b00ca399c3888733006e041c04990a70042257441b810f21420432087c793129619fc2b6409394d2024c538410d8002455416b8a2b0f96019453d8a7514ce239c5378a0f14ba35bc4c687b7160204ec4af8ecf03e2098425983c6820735a44d0876e81f7426c5b28ffb128e25345a98ae50cca29c431c8a5881eb142c3b7400d800200346f583df01f60b8c1398d2705ba13cc087831d1b75))))) (q (q (q (ReplayFast.packedGroup 6 0x28aa161c801057f0ddc15ec7b100ca1ee2158c7b100ca3002154c4e705d900fe3ce803e852b0ed41614079865201e2147cb1505990a2e37a875a850f1fec32441d18f46074213ac7a506d109ce407830684cf1e846b942618e76193a0eec36f0ae505ce3d3817280e301c40ee409b9046026a117c69b0c6508b6565809284571fe429a422780ca23ba112c15d2119031e06380aa82231e8c08842219c7a0a5210dc7a71891084e3fc8940841f0c4c20d420d8d623102104c81b073102b635180ac840743c403741df87a22fda03ac1df00e907de279874c83eb2ab431a41f18d3611ba0f7c6a31ea507b6408856e83d70c3c5cd41e9983211720f1c6950a65078640d849e83bf1a8c1f241d58d2a07520edc6b11671008624c8020839f126c02741cd900a2b620ddc003147106de52b804e833f0d04049400b802a074c0054187979e3a02005c1c3002a067a000c18705fe281c000800a830b3fa427a818483632aac6b541a38e221b520ccc587145500060c382ff060a25ec00081991aed067e3518d1311f9066e2c78a2a83331bfc540418d87ba0b720c4caf31455061e4df89b5061625d46bb8001030e1bfc67c4187937e155c4dd40118d622ce44078010830b01fc18e82de82ef1ea43ea40779c6e01da016ca4d005a25a2000c001150d05c60008acc82df0004726416d80022f520b0c0010c95056600087c08297000486141418002331a093c0011af504860008650821f000419e4105800226aa07ec00114b903ee0008a0e81eb000453a40f380020cda054c0010671029600089e081430004412408980021e3a041c001144501be0008a4480c300044e3405580022632027c00114dd00860008a66803f021c5dd40038002000c5418727009e03d43a8806f01e6000c010801f15d61c52010c00105ae0a3c1fa915500ca2bc43f685bb014228da00fc727000601bc1fa804f01ea008400f845905ae03cc2d985f30fda2b7c78786d70daa003c1a884b5015200ac0ac805d020900860008727009e03d40308751067e024c00f81d70a7a0154079800300de0fd48aa80a500ca0b5c51586b7150e022401089470f2603ec33f8a1d0106252a07dc00300aa024c07a804f14b2363c2b08a1f01073dcc0c6402180020fd454382d714562d4c041802114b22eb44e1408393622eb44ec402187ea0b5c5158b5300422ddc3e586b701f61ee42ca859b0b32250c4df86ef1d3a0a7c0418849126603f207dcb5316e60fd416b8a2b0f961adc1b1837720360dec1bc8f8d0dda19fc0418849126603f415483a501f6061c3f6843d15e23d144db40fd8cfe1e4c4a28aaf129a2b9447683b11b7a06bc68c8cc50a021c8a044c00107ea2a1c8aa806514be29a453889e3139219fc314829f0f26251c4a2895116e62ddc47588ed1b5e2abc41d8b130a720ec407e8375021e36e42b284d309ae191c0be8dbd105621bc44e85bf050e022460380c281fb14e414f8ae902fa36f444e825b027204ec1cf40f58002029400180f300de015400f809301ea075c1fa915500ca0b5c51580fd024e251c4a2895116a62abc41d814102c204840a586ef13e22fb44ec808306ce0a9c17988a107f60ec4143416181e628da0a5c00100060294079806f07ea455402a801f012603d416b8a2b024e251c5a985950b8627aa0a0c00122aa29645388595153103f600083f522aa29a44f98943111a257441b812681eb0fd4063c0011b761bfc6094061803e1c9c73380611ad5028616b8a2b1ad603ec10f8ac306c61b6c05c87b9094e30fc2bd401f8e4e02840638cdf00021c9c06387ed0b76028402a806f01e6019400180a505ae28ac00f80f501fa36140a0898514ba297c4f8830b1ff604420a0c0c705ae28ac39380a5000603cc037805501421fb42dd801f01ea03f46c2809300ca3fec2b28993131e04444bc40fd80020fd403280fd138e27244d98ffb1aee044207ec00107ea455407e89a512ba229c41b810314ce242c4fc41039ff6447a07ec00114f627ec5348ba9135903d600180f305ae0a3a00fc00104aa0fd48aa806522a2007c6b78595230a2d944f8868913b1007e07a800114ba27e44d5864d003e170a07ac3f51ff607448c28b65092245e44f889f313ea265c4e68b2d129e1bbc3768483035a0dec482882d198a2c9c2808344818f028402790ea81431c9c6b587ed0142031c7de8036818f000402a804f00de0fd4052872708da143c28486b50db61dbc11f8548814335ac2a54055809e1c9c16b80a11e1e38ac0638adf1ad6377402a8e671b863caa063c001009e1c9c0508f0f001e38ac06384a701e6000c03783f522aa019416b810301f2379c34e8f2b039a2e0c1b180fd14f635bc07a8c3f0f71040e02780a11c561c9c06382d71bb22f3434d8d1515e210d47e88e2109ba040c0f7852881f30fbc33840a18002013c06387270dae000c16b80a11bd209cc0b880291fa2371c68a869d039a03e4869412596a60b5c51591951c1e27c410489be81f335ac73687ec814300040018bcd1dc9013e03783f500060b5c37d80f90142013c3ac86cf11f237a458440a18002000c092893700020b5c51580a5000603cc03786e101f204940a08a810141050600083f522aa2a04000806514f6299c5378d6f148a052c31485311c3d049600080f90df61be437080f3000601bc0528727024a) (ReplayFast.packedGroup 6 0x2ca43ea85bb128a2abc3688b24821b205c17382ed06723a54068832f03ca085206cc789046a03643c5819f0dee205c0a183b3021a28e43c58947092e17dc4a28b2911720e543ea85bb03761bdc40b82e70f920f1c4f5410d947203641ac87a702190d6637b881705ce0cd45aa410d81b21bdc7b988170f16067c0a183b3128a2ca41ac83a9123e332c3e49009066a043416d87111a563a5c33a410d821a0ed486d43b396ca1e4c06e8d610cfa14b400a841d0ed50d6606c87d50fa616ec388825906b206ee7378a28828703643c5819f0dee1c9436b8207052217dc0a181bb072a0eca0a1c8170f26358425f867d02850ece4a388b91402125c4f58b3b13710a4639286f7102e38ac12c8ccb0f9240242958e1b0d3a040206cc78901b208d657f8a3881b328e46b0852d102e0364116894505222ca417382350e42098211ac0d9045a0a446b082351ff63b32148c7a7128a2ca4835826f8b9628a211ac6b10a5a205c17380db04de1874177803705222e4c3b99009076503663c58d61046a0e542fb84970982130c06c82031796132651984c58c5628ba101c203147d130e34d852d102e0b9c754850d006e0bc475a86231e820ce206cc947128a22e459480d9192d08d66b0869b0a5a205c754850d006e205c06e814718d6189c3e382348983358425fc52d102e1a6c2868ea9006e1a6c29680dd002a33940a384a508d62f9c31340db85ce101206ccb2901b6036225ec7c906c640241fd852b178512ee1768db28973005428d44b79fd20f6c12644b581f60bf4093805517f60412259c22117f635da256c3ff1dee0ff2250c2ef006d11c623886791bc62a8221bc7a5108a168c2e58436893f34b401b447d85e200da22ec99b17f627421d6c5ff10b61c0c4f543ab8e0211f21acc2e708ba0b1416590090056113c0688e6085ff23fc4e9896b106e1e4c0b6830905fe267438689b882bf0bb422e40078756001a05fc2a30ec902f63d780bf0759001e1b282a10f5e2ddc45c8daf11da300c15a9117069214e405e815f0aca001c4318d0c869702440874335858a070419d40db8e76172c5018a4313da37541b283af01b615d41a543219376172c250422194020c2c68742158056402410a822106b20bb468284c70331036606c87908443085419a8221001102b619080ac89371e9c2e08c7a868f1dfc1a38578869720cc1a589ec89330b5c0cc41fd85ba10ac1cb82990df6047421341fb83f607f43588018892b082c1a7441f8eba1d6420f449385961b52247c0471f2d0c6e10c87bf0a3e0c6c3ca448d9c5611da244cde31cb220fa231c2d706a2118a240ce2b1e1e1b5416b82cb058a147c01b900d1a75119e39c846688fb11f436a447f8daa096423ec2c5005511de6f18ea68383035c801800e811f023c0e0439b85362dc440c839a88e73184727446f802a1aac2908ce11ace34e21cdc39b0a21119e16b86d488c710ac1f3c2d7015b0bbc0cc408f87ce1ac414d827b011e1cbc056445f81a20cea22ec2e70331106e8de841a889f0cbc19c42db8a5a1dc43b582490d620a72136c8170a5a40fc1368e9b0ee209ec16d426d902e14b481f829104da0b6e29688170f160b8c16d810f0146189a123c037179e25ba01ac0350a4a1cbc3b8876b04921a7414e4029806a00cc39786932016302c455876f08ea0a741238bf10ca900960148025068910de1348274886b36cc0b6442d8d2612aa207c40f155910ae16e82e90055107625185171d81106e7458036882f05245e7441190461f24665860f0c161f0c14c8519155a108a206c4950d95102e29285190ed50ae641182b884ef0a4c13b877088130b741748da510462b843ba851f1f49101606b82f10671100e29282ef0c450fc6176854c847f08fc14683f087f3330c01b43ef8a5a319a1f6c6a910460a6c0a48b911c250f967ad816c87bf0e5c295906c87a3152c1e5c4370a090f1e6eb833886c3123c6d9425383360ce4270825283f300dc24381f906c10e1e5f5838717dd0f0e35487450eda09f41d9c27706b10e9e14b870880db06b40364361865e0d821d2c29f13d6003405243a3894e066218acdb3015502de01880b70441055640c878b07160e64718835b063e0c1c4b280d7062a00ac249909f053200dc197841f084611cc0aa80a30aa506ce0338b2e800b2a6c47087a50c562bdc6048005085a30ac335868303650e7e6d9807f12620bea0e5ceaf07b6072c08782da873320647b2438785f61cc47c142fb85f60b3401b437f8c56082c0be81af02d504e61808054826b04e409a8ab8845311dc246830f102213fc11441b1901e1fa2094c805036204a21bec30513d6011c4c7437996f21e5a1b4c69b0db10d760e486d886ab16844ad42799e4209e46c2428b829a0ba430f42738d260a2a0e8c7ff03a105760ae861a839b0734139400f9e1e003a0fbc18f03ed0d4601286c8869b15ac2fe43458ad616da004c56b00110d062b584c8867b15ac262433b8b1a28aa19cc58b14550cde89c8a2a865f102c5154327a32228aa190c4bd14550c7e2d68a2a8637160c51540cb819628aa18ac581145503460688a2a81af035c5154311896e28aa183c5ab14550bee2f68a2a85e3177451542ef8bb228aa176c5d714550ba62d48a2a85cf169c51542dd8b4a28aa16bc4c114550b362f48a2a8597130c51542c58976)) (q (ReplayFast.packedGroup 6 0x47fd8103129a251441c8b29043628b42e08b49093609a41d489b9145e2674518871d10aa0b8c42081a5002641ba039c78900720014011809302b228e43d38e41182602ac4e98a011b962eac4b58837045900e63c48093000a00e4039802302b227ac063846080e71bdc0e08073060e0cd2039cd2d20120d6c1af83dd043200dc01582d7063e117a01cc0050046056460980ab1472372c50080d913a628e41da8023000a1e2c00086f70382304c0558dcb147203540ac8a2d145e274c518822d1372251c4a2829f16e62ddc5948aaf07620b445688b1300721f5c38884931e1e01dc23f403992a220ec2dd85c70b8a172409a884b09961594434900900e6066c73082cb007104d62e385c9026903665168a0113a628c411683b505e6251c4a2895116522abc41d89eb11fe1ea45268cbd17720ef46a185030086214406c4141945a26743e78a310d0e126a09dca2d14022f1c4e941138d0e267206cc13b113212b2002c7890126001451c40bb834209e417d40418c561b9c05d4005940228bc0898023000a01043d38159116a28b406c899d0aca15840a0897f142a274c18e814282272804020800514662514594802302b21e9c0c58bab1462274c0358a80808328040208005004603660ac8a33145e28c43e7867f07c208ac18480d913a501060208a00817706043224041822600140118159146628bc3d2814113a6010405d896b106e159445a897f1cbe267205dca330f4a008c0ac87030faa27ac1d4878b017605f20a0cbab12d620dc2b28561116a25fc50a899d0c1202aa05dc39f03960bea002c0231c820012035c61901a9001650081710082044c2e485c70b76008c3c5800102b228cc5178a310f9e02ec4dc8b270cfe0cfc115879313a6251c4a6814116e6249457283b70b6a00bc0358004828305042b28db3131104d60178135114212b20d0cf2100fe069464e855282fb36cc2a681cb010e3f1401b41718082044c2b2856112fe2fa450a414383860da20a0c67f207a115c0b84113804628b2086c8bf07560c7c1c980d10672046c17d40d9818e2672020ca810047024c51c802300820362071c7f9234627d44e190050fa6097422440418f121e2c35b8a0113721fe40298a2f01c628c41eb867f0f26251c4a2895116ee22e4594883b021a0e544f583af05420d946018d830e06445c1198040821b28043fc878b1372014c3c48a2f01c628c433f87930dee205c1ac8f730f4e081c1d4891f19961f2480483930a56381c313861d028e378c80182db1ac1038e3c48a2f0f1626e450082911c162f6c4f5404186920ad40be80410aea038c26a402394721e2401140e7861208ea06dc1db049902ee5178a3113721f3c33f805318da23fa011ca0101761fe43c58023146628bc51889b90f9e19fc02983e10f2616ec4a68ae5191230aa05dc7f90f1602ec0118a33145e28c44dc87cf145219fc02985cb07c102ee06c881705ce02ec1768bc9086902ee50080bb0f16008c3fc873b13d626e43e783af01ce23fa05dc0d91ac20b9c40b810d0f92402429580db0c3a0bbc13680368047036401180bb02261e2c50086af05921fe439d8a33145e27ac4dc8a150c560ebc029868b0f260bfc4a387190e362ddc45c8d831806445c0be8da08227036450080bb004627ac1d78112817f28bc4f58a29133a1a3474340bb9402008c39d87f90f1628bc4f589b9075e0d94073890311fe26743888e80806b0b941108d7716a201ec0c34023806a1e2c19f85ff0f6228cc5178a01137218ac3fc805302820ea41dc83b700461abc0dd8a15128e25143458b7316ee2ca42da8275017626745cb8c37087a1b944228375056630f43bf80bf01da21542e682f481771a740e18e770955008e1db83a90ff218ac3d38a290a62172c0a1899d0d1a1dec61b83e1128e251437386e505ea1ae438c88eb165210dc6bc80bb0045050e74081c3179e37f406e41418ff2044c35781bb128a2ca41a985bb0869044e3fc8a2f145239bc4b58837116a13044ce40358f16205c17380db179e3a0408687c90722402401a90130a5609148b98247034219b487a8141062213c2086c0db05ce2dc43e280d10236128419c40d981261e2451c8a0101b2044c0a1810d0f16067c35b82150bee125c11a81e513a508d63fc8945045907963fc87a716522abc0f282d916d6086c1099051059e21540d786610cbe196c6de828e842b274c3fc81430f4e1e2c0cf83b5045a081e3fc86f7102e25144a88b2910761f4c3888259199612f2089c10d0f161bdc35b80d90e4a0a4436b85f7040e1e2451c8a01072a27ac24b8657033e1fe40dd8947128a22e45948aaf06920d3c16c8c9716d60d940898bff1a8a26c20f2c7f916522abc10d870a821b28e43c48215021a28043fc822d0bee079210ac10d0bee036451c8789042a1e2c4e98aff033e08d45008793065f28bc45a868b133a2854550863708e108d650082f30ff2195c39d8947128a2ca455782d9192e2dac10d82350efa35142629004846b22e439d8a3313d61c6c153885511da36f42ba8494842b205c3c582e705da057c1e8839d0b71043651c8789021a2bfc50089d3076a08b40f2cffd1289050e40b82e705da057c5e48ef11a6104363c5878901b2043457f819f0376274c50083b5028506ee3c9867d17a62ef40b682411d5e11da0a1c7a7128a) (q (ReplayFast.packedGroup 6 0x1fc44a28951165220ec2e8895504262a6c42888f510e61bc400e8ef90abe04fa104c263012e41220c9c0390dda16745af413d82a20cb45b081931f4639ac2928fa8821700e433f8793128a2ca44a68ae5027a251c5bf862916e62d4c10389511076082408583b9055a148c2564209807219fc3148b9f027a061c017837b11422b8c596420780721bbc3db82390c89080601c867f162e2514594894d15ca251c3f8820106e2358a100c03916a61fc4257867f0c522e7c5bf89771b1a39e20fdc82320061dac3b6852512a507de01c8b17128a2ca43f88173108a0dec6b141e788e60fc20f2c0f908bd07861da82ea82031b8485387250dae1b540f0869b0cba310c08041e18dae14743b6826b0539076e002910883971a7472c87251b8e1b4c63a8ddd1bc6071e7ce854c82ff1a7437090a70e4a220202bc01d02fe0a141b982bb08020a9409f887500ad070610d82751c7e0edc58341b98e4a14b434d81b8837f03bc32283c5047213da0d4c52d0d361daa0d3c0390cf5061e01c82568307035410680aa8303208c0a88ead049905ae14d8cd710460c5c0e181fb037e3cb46f18f4282b3001415083a4827b00e438f8762823b30ac6118e7104ca2a72068c0d119e60702075c2ed0a5a2f2430f833910463d02045c52d1792189c0458de281b31c9434e86d318ea1222005c31d0015034e3458a148133203c3968e8901b902260028088811f0bb4550407387120602038c82305360c5c0e1818680cb035c202825f0855010614d869d17f900e603280058f121e2c02080051b8203ac01c86f7116e206c04780708073001437b803880e301c42d78ccb05320474213842321d601cc86c83f3015211dc55b8d751ac101ce002881b0822103a038c6f7000a206c3e485f10a560d0c30e81490116104c8444041812603ac02082e7000a01cc06e86a11ac101060478a2f133a01044dc809914660a7c346808f0d8603ac00287ab0c5628e40e381f707b21d5451489eb146203643c081ad06fe20d4457891b1e02199c38b8070813303ac0028a3909fe274a020c08f133a28bc04c82c9033e1e9c00280eb103605640a88041067e0e2c66189b901a6354c519829f03061a3400283f50f6218ac10088e30dca228c1c140d3800a054440d84771bc6149458180d28083026451982c9092e03ac002815902a20244346819f0f4e023c1fa862b1372060c4f58669146204f400d8a1502d606a444588af1e4e210c0d380671b7a02bc44e8051173a22a448a80410c8e12140f341a9830618ac5b98b770082191c64f82b7087e0dac6c38d0c82d723b447188af1146210c72882b6827b00140a8881b0d4214b434d8465199616c409e415985921f2c00280eb1036023c0548a3302b20e2c495816d0a5a03747da8de3006e034c5508edc82b30b2424b808f002e067c3d387cb01d618ac4f5854512fe19a45da816d1462202c5144099813203ac00281511036274c18c8ead04121a843108de31ac104a618c809c8133023c4ce8a3312fe03ac0948a2f011e027c00b80eb000a0fd4346816d01ba3acc4dc89eb172e28c415081590a7214dc0b5890f122e213c4478b371b7a372415b889d0132079a0b5c2a1090618ac323864508761b9464c844108ae235461588271242082c0d4816a82b327ac1508a310c561e9c06c88e31236243c615864708ae10ec64c412993a60564002838b103605b42968129198609dc0a78b7081d71e2c075415581aa04360228c1281d7024c3c48a8101d616840e5819f011e28e406a8c1313a62fa40aa810d13d618ec3fb8a2c82ab023c23d8a2d0fee28bc4ce8ca314610436002810d0c8200141c5815506b603445b841cd8fee171c38c8c7a81d72a04075814181aa04565f48c1281d728b40e381cb033e023c3d88ffb02821adc51c89d30fee26e4517899d07ae28c414f863b16ca30dc5cb81ad022a0c0c4a68ae909ae20e478a80eb1b7105060478a390fee05020e5c005015606ee06a8315152601fc18c84fb1b5106866b08092807300e41cc85250e521f0a047c093011e00140d081e11ac10686055808f800a20640e5839b011e06840dd408f841a023a0e5c0d503430684002815107360cb4104844a838f063c0024143828627120e1c14907a610920ddcc130125068600281e102d9060628f842282fb2ab420d417186360b5c1a8415f955a114a0acc005079238c20a1c305131504d6165819a825303740b680c99dbe3d2a04fc8c3133900e6002881b0a3e247c7188ccb007101ce002881b05ce057c1768d310c3a13741e540398ef200141c583cd0f920d6c06487008047172c50b40058f120012003c4df067900160498073000a001c09480aa800f00140018006802736bc04f88ec800f1e2c0398001000a26e42d08023213602ac50089d3145a28c40098039128e001c4f54013802608b2011c9d300e602ac06a8c13000a2804011803913d501ce0398092820714b40844073800a000c00288071e6a01cc081873b0f1600143e58d610eaa0374296813502123bba09ace250009040e279800481b30f5c74c89ea80e700147e38005038e35840e686ea807320143a840238c120bcc5178013133a22d44a28aaf184e019c58f4013945a200c500400581261e2c0398039000a008c0ac8c13015628e46e587890f4e0354055807f1826120c0638a0118fe) (ReplayFast.packedGroup 6 0x7407482bb0112465406e8d6101221a4c2ff852d01c21bd423381b90ed23abc14b803708560bc457340e193d6011c4668969140228cc1d7844907fa31a438d8291050203843888ec30f5901ce01f8073003903a611d807301121fc41ba81451ac101ce0448693011e01b60f3816c803b00740494067853e01b2017cb53124a08ac11085910745007651c89b9007e022403982bb003a019c518823b0bfe28045148a33005e039c06e899d224614b4353810319ca00541778517043a0a2c1d3802a805f0ddc4a3894d128a25445a98b7715ca2ca441d829d057e33c415982130622136401784f7114203b407482b504b60a8c15286870239019e518823b007e00740398067011214f415d85ff14021f3c8628a3306ee046450a8685162e0b644a6894512a22b94594883b08b6084c0d3885a82330bb42968119076a274c6d98edf1a620fc40758fb508d210ac031819122e5046608c8a20803b28c401f808900ce01cc0b882bb047618f435b84630bfe2804514801d01ce037489181031339007600e894682e31bd406882ed06720ba4215847f0432400c83b854c80e728c4044803f00ce05c403983f5067e087e11d899d14661a1c1b98b1682e31bd4231851f043e400c20282dd02e210aa039c2b90d5201cc80682e90e0e1022033ca3900ce024a112c8230d520a6c0e181fa80cf019c6b08067007e022429686a7044a0aec11d89b9232a02244f58047119a25a406e8a01075e1c0c63483fb0b761c44140828b1149089611d80890fe205141ba89b8828b208c296896901ba35d435085bb05d210ac13687070e221342033c0671371038e76b8e71125d019e01f80670476038c8ca82bb028a27ac02389470f26044c5184145857614f42ff89eb008e251c4b4879302da2fec2fb828705ae0512071c0e31371046646885911161038e0339195057600fc29e85ff01c6089408c87930596011c08988cd12d229b44d38a0b23460a0c118422581c6019c8ca803f057614f42ff81190f2627ac023896904c2089416bc04712d222bc15082bb0bee0a1c4ee8291067a0cd442d422585da036c0758d310a9a0b7417483cb1ec2066a071c067232a0aec35b81190f2608941658047119a25a40898a0b034e038a165c9e713ea039c4cb422580ce0aec08c879301121adc8ca803f0a7a17fc4f58047115e23344b482250bee0a1c4ee8a0b066a038a143c04712d223341a383bd139e08c60d3831e844b14b435386f52042032208cc37d128d019e4dc823b011200fc112823110460fd417687f1050e006c08c87930cfa05b44f58a331b660544150804706da188445789690b220ba421582eb0532014405780671fe604843838c870ed904664a3894d128a011c5728b2913ea265c08c89f6850f00fc04482870e0e0ba40a7875e850f0a6c04486a9007e208c75e874504fa2d840b6422590460bb45e4822505d21c1a118c2311371033e17683e703323bc41658553010e033c03142318476022401f86f5044a0bb4118867d162e0dd44a3423187ca07ea112c82305da2f241f78299085501ce14d82b9104640341e18707029e100c03941fb8dea07ea01fc03f0125055e21888450b3208aa0a0c1410155001e349872504621bd424086d5120e055c32a8a97000d00fe044803f0156304c64580d4807f024c51c8287029600fc044863d044905861838160844b26e411d8a2d146228044ce837701ce1a1c4a3894512a20bfc5a98b291076167c2ce86010c0e08940c58ef9125d0a1e51c814b007e18ec4dc8a3113d626743438793129a251441c8b29155e28b418b899d0d0e08ec1fa80ab01aa15942b08e6913a635641e08335093a21447068f10807f024c51c8a2d05ae052c50080c7137208ec518837713a60ed413f8287007e196c17f437d84760dd602389ea85af02341ba421f81a2426436b86d508fe124c10f82d7071234f21bac14b137227ac11d80471462251c3c983471826060c4e94373929a25145728b2902310dae1a389d086d3101406883e7093d0d962e78176868f011c457848f0cb63c9a0e6ccf318f900e601c81cc802700e400940e38072038a012c039068d00160028024802300140084359807235221a2c00506890d46002837c82470014091400d800a0032021c03900850a1e01c8286823300e408c434f80721242108c03904210d2601c8b5e849f00e4127433d8072351219ac03919cd0cae0028e52863f00e4722431b80722e7a18bc0391e350c5601c832a850700e414142138072084a0ffc03903fd0c4601c8954860f001433b4303807236ba17fc03916590bd6002869684a3001412842eb80722322173c005083106de00281b6844f001411342db800a1612156c039055905860028160829700140a542d9807231ea04ac00501290b460029168859f00e480242258072089215dc005201d0ade01c8e1e822f00e408b42b38072174214ec03915450a4601c8b6a851f00e44724285807223b213bc039175509d601c8bae84db00e43e8426b80721f4a134c0390aed099601c857c84c7001453b425980721f52050c0050141095e00289e2849b00145084247800a2722122c005131d08ee0028a36847300145384235800a29fa119c005144908b6002870e845700e43da422180721b1a10ac0390f6d083600289ac841700144fd401d80722d4c1588af909b2)))) (q (q (ReplayFast.packedGroup 6 0x28c411d89b9007e022402380230576004c00e8a0100e63b64087809d011f021c0c640738d4e14b40398edf011e0ddc4bf89d304fe0ed432d8b11160d023e0478b1680e7178c0a3807d002a187c002821d13be02ba023ca39137228c405b80470046007401f823b00e605b205bca31008e008c009803f0476025e0b684b700cb285401486851bf1011e4dc803f01121a9c29680230576004c00e8047146201940878017094611b42348037012e058404ec3311401025e2bf859680cb08ec0328a0112fe28cc1bb809713a60ed45888bb6812f28041bb897f00ca28cc09981d7067e0b2406482550872229c48e8949013a25a44b88b5311d620ec1ac82b1053a33c42cc84310952213443588511142030c2e6825b04ca025c5f2409d924e062c42a85bb110a152c22b81650cd5023e4a3894512a22d4c594883b06b20ac414e821302e616442cc86e1086221145198ef9204204c46f1861e808f28c401f801d0046011c15d8013011e08340b0868700fe2f0401b83db05c636cc0d2827b0b76337c173408f807e0074011804700e7024415d85ff00af28044ce83770d0e039c17f8947128a25442cc8b77165220ec109821b00ae07da023c091090614f42ff80db146208ec50089d30ad20a5413f88f10a7214dc0d788268053280462b89d2804728e40118d610046004c00e803f00520f340b685e30292208c03e906d0c4204bc29580f7068900a611d8023002600fc04487f102da208c0a880ff0526330c42b836317220d0c33e859105fd008e11d803f0112004c00e8023146200fc056808907da1fc419f882307ea28a410f899d0b961bd434384070e220b62011ca310d4e07ec1fa833f011a087a009c093147208ec4dc89eb00520aec0098107003a00fc044863d008e251c4b48b1700e6023c76f80231461023e02388cd057617dc0478a0b13ba08dc45381e0811f011c4a3808f162d01ce02389690bfe120c0398a31013a172c62a409d808e25a41de8927013900a651c8029137102b60a488230a5a2c72014c013007e27ac11d87f1005205b40568d6080530db41508149104614b45d08b1d0c4a164406e85bb02560bac016805113a60c640584013812608ec4dc8a39005235843f880290026164401f80bd232a0bfc05b89f50d0a27a205ec7f10b2227ac150836d05d60bfc028816d146236fc047c68506d500a611d89b9147200a401f80890d4e14b40098591003a17fc3f880bd13d601cc04740bd8fe21a9c41181fb01ba35d42dd834d1466102c28c86e119ae32544ab8b2903160d4c0bd812113e900a651c823b007e004c2c8801d13721fc429e8089090617fc4f5804706da18fc4b482ff02ea00a403282610b9e01cc2e68a31008e25a43f883bd013b027442a40738fe20244039409d91e615a2032c6a70a5a1bd480184070ede3ed41388036805328c43f88687068e00a44e9816b133900a6094809d065a2652009c01d007e00a400985d5212a076c3f88567008e28c44a38969162e0194011d0db0e061a1401140658d96208c2068525069a37da009c029003a022431e80650576004c4e58247138626cc4db89b50d0a0ebc58b8111128e25144a882ad0b322d4c594883b01c63b8a009c065057600a40098a73046a27f451380470d0a1a42009c065057600a400e80d70472093410582d104660a843428793128e251445c8b29044e02f449383bd0e0615d4060801310a9035e03282bb005200fc4f580b782da02b65188047128e2c5c3428687068e1172032c9b9147208ec01f8823005202243f889eb008e05b44a3896902a22c5c310867d0b7607ec3e7826c805326e403282bb005200fc51c80dd01220224353852d0bfe08ec047c08906ea27ac8ca8a01119a03841d78e4b0dea400c3164065805200fc35080dc805326e4044803f00520aec0328a3913d608ec039c047119a0a84500897f075e0822032ca39047600fc0448029057627ac8ca8047128e25a458b80650b763152032c0290a5a187c0988db3008e233415d85f707fa282c1a389ce805314b44118e9f0c3a053c6f1870705260fba00ec0930112007401f8073011e02dc01486cb01ae0bc4019808900ca14b420282dd05d210ac383819b015a005c0dc81d5098d02b63498297032e1da44ac8654805302dc3498bcf015a03a4174842b0e0e00a40b8803681d302b45e78145011e1a4c17780f8815b2f3c03286930a5a02b42158709051a0a5c4d08ea906f102b629680ad002e075407440ad9cfe3fbc17780ad037a113a05bc065011e1a4c08c82f101ae0474202819b05d2379c22687070caa0b6c6e380b6823b051c06b82f100661a4c29681e30516187c38382dd0856097c1ee811d0ed2131c0cd41198d262f3c08c8029006e0514174842b0e0e05c6146876d0c2e1dba0a2cbcf0d2600dc04780f903ca1a4c38382e10c2100a6032808f0d26149417780f905d210ac383870900520476124823e81f303e40cc41198a5a078c074cea901d1019608c83cd00c904664118693179e04640a7811c8233208c3498bcf02320476383876b0eda14ac6d2411990460ba41c4840307f103b641182b9201a110a047c69305da2ef4047838701d2035c202825305d21c9437a847e81d31a4c1bc81f8811f1a4c5de82ed011e3abc01b80d7080a066c174842b089a1c1c81a4073947226e411d8073007e) (ReplayFast.packedGroup 6 0x1bc5178a391462014c11d89eb0a7a19fc58b8947129a25145a98ae516522abc257861500a2004c039405587760a9c5948aaf149a0cf4148805480e7274c2a282a7022e0c7a038c00105da208c0a8832503fa188202ac11710b5014e11d8a2f147228c402a82bb00a627ac10084bb0c5219fc3c9894d15ca2514594831b128e2dcc5a9820712a220ec5bf8a0112fe0d9c1d7810b034e04da02aca2f14620154037c7f1147101a60568f4a80ab015451c406780021334411830f03861b8485390030ee1015633f8793128e014c2ff8b7f13d6080402a806080cb000476f88471a61015600090a7061e208c02a81fd0115018633f8793128e2dcc3148b53040e0d24217821480ab0004411830f0dc2429c0fe80ce80a708ec0a580531ff62d945188a2f147200044a68ae513d6080405d80d480a7031c029818317bd014e51c8a2f13d628c40a58793128e2d4c25789451652253457280131459014601d8201124e276c7e582a707763c9c021830300d1013e0728cd8808f0abc000403f950236cc5498515030900f6176818880770efc1b240359a4628b2019c009005308642154009880a0f9c01b40078ba60efc0bb40018126001c004819f006a0002004c0290002001c0cf8071133a0024461813900c10026003819f000200a401980888003001c4dc800100a6024a000c0010012001c27f819e8003001c0cf8009137200ec000812701f603f408282fd00aa00f4041855506c201ba01ec6ff015500ee003819f00122044172803c8013024c4dc80290012001c18286c300a600ec4c48991000e0c143618053007609144c088230536067c17287f10112089415c81430e2600fc1a8891b12d213f4738897d0752094479d403f87920b0201dc8230536001c0cf8b610886054455685251606189c60c90e4805302ac004c007033e002401d8061096a0184003819f05ca060402a83010052041201dc00705ca002401d819f0302027c014c08902da14b479d802902d6194c053403b8966067a004c09300120352014c46908da2ab4449401396a634fc6a181868013001c000819f05ca3342003c0930012004c003880f0e5a02243498f3f0bdd0076396880f0dd614b403a83330fd1004e11d801d01ba00746b08007001213cc004852d00760074003880f002600a408485e5158900ee00e80090026001c0018089001a00a40238d60805300a4016c7ff140100a65008065128e28c4073899c804f14b40a98b1d023e3f9a011cedf02a500760038bf900132a0400480071aa2304a004ca8100120352005c595145900260038013012a26e4001801d0012002c126825704c608e4106829f0d0e06b4073894d128a2b9455780231029002e0048013012a001c4dc85a114020ddc5188a2d133a165434382fe801308ec518801d0a7a004c00389b9000628cc31889d3005228046098015000e26e414f80890d52004c04a80030b420ddc516859505860bac0ff895d00a205d41478f4515e2002c3838e1d1c4600b432a807d0146097c22380090971002e29b853900a2024401380df06823434005885d104e056c07891a500ed00b63838d11005500a64e9829f012a16848ca812513d622bc466918d140228b4488859500760baa00ec0130476031c0038003001a02544dc85a1024a251c165879314621a1c01489a28027001c4dc801d002600b403780a501560f642d08531000603d40ac804f127622bc01f80550aba019c04181ed020900fe027800301ea168401f808307ee04f4082402d805a004c003805981ba358401fc151102214b43508d751a3e30642f28e6b1f461142016c013150100a61b685950ffa044c17f402383660b4a00ec093000e004c27f8a808027063c003400b88d2338a003ca390126001c15d800b0046004c00e823b0cae022431e8d53137228a450089d300520a7c2e5827f09160ed4453827702ce36640da40079472008c06e802d001600740118013007e02240768007012608ec3f88151104635844e98a331d3e35d42c885bb1aa626e4514829f00b225a474b871103521b8413386c1056d01665a988eb050a325435e8268805b002c011801d1472024c11d826f0fe2274c4dc802d13d5002e01180dd001601640098023011200fc0d0869300e614b413981e30c5e01ec1ee80cc80e72e14548831d199e336a005c02301ba008c0d0809100b228e4009803f011214b4005827300e60aec011808900261a4c00e803f0bfe0c8411d919501c2024a039c96900cb0df44dc4059807e0224009803300460372019c82302a20c647568059006607d202cc693179e00dc3398c0b0a4a072423a876b0eee1c1c02c80b080af34ac74b8aa513d9008e0448013007e008c03285e300ae2a840b6406581121a4c5de8bcf006e10b40e2848711363abc170801b01e605b43498cd518c202cc2a680590e0e1842011c03f0026022401180ad0bc60f9202bc0310d262ef423b402390461a4c5de8bcf006e10b40e28243090e226c66a86730a1a0a4c7578edb0a56006c38382511d1e02a463080f08027024c0098d610026008c00e803f011226e415d8a39047628c450085ff00ca28a42af805680cb354c14a89d301ba011e353852d0206339400a831d0a2e08744e0802b029a11ba009ca39137228c4039804700460aec009801d007e08ec2ff809700ca015c1a5808e80e7)) (q (ReplayFast.packedGroup 6 0x14ac67f8342805b00041ef81f2803f0a6c00e8823000e0b9414481c303be3d2c0b6401d950206ec0aa8000800f08ec000878d008e00740038241005a007a003c031003a001c34e8c130132179c6b0401f808e007c3c98039128d011e018801d000e0f646094043831e358201bc001061e0b7c5a2855307a631c2018c01f003a001c01882bb0072251c3c980371ac20cbc6094039a14e2d4c30d403793fe1a2c504403180de00746b0801f07ea007401b82410f26251c5a98b730062001c01c816e808341143a44039849e090400d8039182636540218a388073429c3c9894716a608541b7837116e625145948a39145e28cc31581bf078a00e46a1884503ba38fc13540378002007400383230d3a0a6c6098037008238b404d8018806f0004411829b000e1a74191801d006e00041cb815502da208c0a8852b0d4a189a01dc69d00da050201bc1f315520f8c00c814921b21aca018d0a70422085407789f713e618ac1e28046803f00746b08003147200c400f80030576007401b82410f26251c5a989eb0a86254441d894516521adc003865700762234500403b807628043d988ff075e1c0c1fd850304ba2ffa01bc0070396016200fc01f003a358200fc007009a1adc00e801f00a600dc120806f00e100de0008cf30e4a1a747578bbd18ea335401b805d0109014e000801f0df20e5c6798007061e0164411814f1b9a30841e9875d0955007e003804d00de001c026801d00a6090400f86b700e31e4c4a28b29155e01d4003401f8002001c392830f00b2208c26684d122fa1b5436b8223003e0d5c6e24059803a304a029c7250d3a0a6c5de88811c4223a2018c01d1ac20004003803100b20d5400e82410f26251c5a98071128a2abc59487250b421adc32b82ed00f601dc3708cf3042a0ba417a8339017227ac6fd805280ef00041aa8793128a2abc594894716a6168400386b70cae119c36a86d7058a27ac03b83390b2246dc0e882f500a7014c509407b8002001c018805906aa00741208793128e2d4c03884bb02dd01de24980770056459410b8337006d01de24980cb1b8a0c9a038c5a1014204040ae4059800e00746b0869d0e4a19c466a8eaf18ea377417d81c6806300746b085a1000e00c40a5807102dd00c600e800700b209043c9894516522abc01880070b421adc03ac65713d628e44e98053854e0eec19e8117059d00c60008793128a2ca42d0830f00621b8437c8349072e164451c8053083e2ef420d403180020c3c018846702bd0166392869d1d5e31d46e38cd505f637747ce83372286066c09181cc80430084540403180020c3c2338aad03d63f848de841b1d0a072401b8081025604d2011c2cd1b65007600080070d36008c29680590062000c396880f0dd6007419981a90ee607bc73581b104960fa408f8bf30c4100c6003816f000201640188077000e01d45f486e10f1a0aec50089d313d601ec771895d188a20dc6138541040501ee50089eb1c2228e203ac00702de001c011805900ee06e4018852d0d362fa400980750bee0aec8538a0113a601ec4f58591183a28e41408c3b0d8901ee0038a0113a6021c30f814700f5021e178807b979e1dbc1408c1d13d501de01180070d3601dc03d816f01070004296878d0652005410284a509da08b203dc00100ee008c0038cf31b3e05ba03bc023000e05bc02dc0010a5a1a6c194801519ca3e140f8846b00ee016c2fa4077979e3a9401b4031800e00c40b74075940202fc51c40318002001c02c82bb004614b434d83130c5e0d740188147112a01ec1d48cc90162187c02d859108d6078c6e38671214e1c443628a3880b300040038059008a05ba039c82302920bc431040618002335c20b8aa880b3008c00386af045e0372011c141000d00863cc8000800f08ec0098001000e000c853805900c2203c039867d1ff62f7c2968cb31cd6008433f81b713ea282c771836712c620ec312813107fa46e41078023039d0086000852d101e000c85389f314121ffc771836712c620ec312813107fa1cfc10780230041009e06e816d0bc2203c013407380b201cc4a3802d0f2501ce003800300b22d4c85389eb005a150a030c0070b420184033ca2f0cfe28c2030c095214e1e4c1a489470b2a2d4c50386fd13e101660038061031e0162030c001000e2a0460980d5008a0146000881107aa3ca45c78229010e0fac7964047808e27cc1038380809f00040a883250169010e3f88b17128a2ca401d853d0122274c4a28aaf1652251c1dd80431549001e00380138f1a0002003c23b147228bc518804f05760144314867f162e251c4a6894512a22dcc5a98ae5165220ec1038615063627ac100801300c2001c0c38a01075e0ab2030ca03147a0d9c0d383ac809f08ec037800100a201840278a3f0abe261c02ac0451ac1013e51c8a31009e08044f5404f9462018402886290cfe1e4c4a3894d128a2dcc5a988b915ca2ca4103831b00ce17fc4f58055000e25dc1b882bd009e274a033c0510155015602a89d480c328bc5188a3913d6014433f8793128e2d4c5b98629040e253457289451652004c0558b7f0402018485380670532080433f8793128e2dfc4a28b2916e618a45a98207129a2b9400980610dc20c6c514800712ee037c01582c50daa1c445c5853f05b1014e1d48aad04b216ec24c40518476) (q (ReplayFast.packedGroup 6 0x2514594894d15ca251c5a980150bfe0014004801905fe0d2410883630dc208f400f8725001e0d6c682848d1ac1007e5178007140228c410d801e8033001c048859b1402166451789d302d2086c4188845076a09dc43b826b027e1c12004c241000e46143c9894716a60014004802505fd00261208007230a1e4c4a38b5316e617fc00285910012006200dc017002a00440108a39000e0aec00d802700020c4c6b081d31e4201fc13c8c711bd9008600b80150976358200bc011000e0aec01080171472001c0138be9230a28044ce8a2f13a628a43bd83b51655005e0108011000e0aec00280171472009e00380231ff600e45008a3116ca0d2417f837b128e25344a2823d15ca2ca410d8187145d008e7fd8a010b322674517803914620b5418a81f6801300240004021802a004400382bb004228e4003918500461a6c4e98029004e0d2437081b9214d00a64ce868d145d009e2c8800714020ed429685ff162e251c4a2895116e62ca441d827704d616ec388861f051604c41fe83ff0f660a043b78cf3005d008e8c280051ff62d944a38b5300460af4012c21106c6034408d803306bd008e00085911d9a002606880088043001400a8011000e0aec01c8021002f005c0004021800a3fec5b2894716e62d4c01082bd04220d8c068836900520d7a010c5ff000a16441b48019a14e00bc10a4015982628e400380110576005400c802117d22a02010c007230a0aec5b28945165204ea00fc37b030d006600080050032005e34d80168033002c0008313000e00145408da71e3e0ea48538a330d8a0d3c3898046802b001c008801502820aec8c28b65128a2ca450089d304ee3fec5b28947129a2b945a9899d145e28b451882d5032606ac32140178c5e0f7444a401580020c4c0028a811b4e008c85b40118476006400382bb0022005451c8031002e075c0038d6116c6280458b8947128a2d4c5948a2f02d2007c06c82111466166c0e08156803f28bc0858a30802f009400040158022001c15d801f14721ac42968015094a33942198be700021ac41948015040a367c015852d094a13b46728433002e083c003805516c6280468189d3083a2c5c30f83b50ede254409882811c71006611d80070576004400c80211472009c0168bde8063034c5174027805a009a017ca2f099206fa016c03b1ac1009e0028027214e001c84d8d6105da2d8c5188a33162e1c4c0178946804f000422c80d10856002619d8009058a0e3a010c00100220ca400a86b1002e14b46728205094a10cc21583a10042340c0cc402185da066200fc01700cd00660008011097600b2008cc13147200440a08066802300fc00382bb000e075c5008a2f145a274c1798abd021625145188b290c1209d45144007800e004400d8001000a0e146098d6102a2208c0278cc300fa03fa008c001000a011473486cd1501001e0008005064a0e1402481f3182500160028019000e009c06a40078032001c01c800700322d8c000801f0e1a35840028011003f304c01080048033001400f80070032355c27f8007003e00640028d5700a22a0200cc007003e001401884ff003100c6000810d000200145c7807f1501007e002801f03da010a00fc0d500020124002813d182500764ce830d12fd0066653899c802f000434e8d9f00b633cc0414005803a014c0008017003a001c0268001002e0074002800705ca1a7414d80591046010471a80370fe2007c00c81630ee61dd45e7803109de05241a1401f8002004c0bf80611e76335c1b1839709de1c445e78215003e01ca020c00110460a6c34e8b6103e60e5c29584e90d4a2f3c09691ce803f2ecc02b40178002007400382e5003e355c4d780450036010402c87f11046054400b4059800200740aa4041841a0bdc12b403784ae0be4122401d800e007417280050c2600e200ec00502de001400382e5003a00dc1178d60806f00040be872f08f2177c61a80370082018c2588dcc803b2a040358005800a0074029405580023394358807880a72d8c003401d800a001c00e8038808f269c1848a0a807346c450040258e1a358200ec02501ba0004012801d005b083c6b040258002001400e870d000e2804185897e803b001400e8a810002001c3b082791b0a33246d9401d818e001611d8001000e0014016804d008e00146b08039000a00740168a390d421644009815110462d0c2dd800705ca354c3f88053192a099c4f5895d12ae129c59488d304b20ea4012842103d20a3c02a909a80a7164441182e502a21b84195805309c2015421083d31ffd01561b181a308a9014e00083971b9a0d14556805f0a2614ec1634039800200b400280070072013602a8d568073001c172801d0072011e00280dc80730004266882302a23ab401c862305ba10ac1cb8299018900e6177847c806300041cb8c391552436413e81d8805b001406e8001000a01246b0400580020074411800705ca007c0028d57135e01140a887f10036005e05a807d01fe0a4c213842506c60e5c1d482a90685001600f801d000e0b94144802d002605b40008289002e02b44238c99006200142758397068a067446e4031800202b44238289002e32644118bc910a6378c55689011b9a11142cb402d851201940b6401f803a001c172801f005a274c17c897e805b00040a88b6103e600b409683f3072e) (ReplayFast.packedGroup 4 0x126000c0098067002608ec0008003800e05ba000c007000a003c00087ef0ea20372000c00f0b42000400380050006429c0068d57069e002c004880f0ea2354a007c0150022000400783f5002d005600890a70002005200bc007000a0cfc00e8a39043e28c200ac00701aa05b406e80eb0b2228e43f8834f0ec201946ab4011800e037400a8011001f0aec00080070ec2005c17f834f047a2d944a38945165225345728a0106f628bc518800f1471005e15d80231471004600280d1002200f400c8c76802b0014008858900d2001c0b64011800e0352007c21b030d00060128001000a004400685a109e6003a008c003004900060028007002e004401083cf0096000400f801b002a009c666841501a9009e00388b701a9009601381d7000e25fc15d8a01147228bc0128a30804f023400240258616042a000ce2f000100865a58000803f39f4000401b858e000200cc38d0001005e1c28000802b0654000401186460002003c0010f1a001a004cffb214e426c5b2834f128e25342cc859b16e60a14572899d145e274c5188a331ab23b4c63282ab171210a40bc400780120014279823b150204540048003000e001400685a1001f429c04a803512ba20dc5654009802608ec51c80070576004400b8241003646143c989511076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2454031 : (runProg 6 (evenMask 217) (s2454031,get4 s2454031 0) p2454031).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h42 h44 h56 h58 h59 h106 h122
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have u120 := (R (R (R Z4119 u42 42) u56 56) u106 106)
  have good : Claims4 f s2454031 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3280,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1001,(R (R Z4091 u42 42) u106 106),Z1001,Z1001⟩,Z1613,(R u44 Z2436 44)⟩,⟨⟨Z512,Z3498,Z512,Z512⟩,Z1163,(R Z1798 u67 67),Z2650⟩,⟨⟨(R u70 Z677 70),Z3756,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1389,(R u7 Z1977 7),Z2787⟩,⟨⟨Z858,Z4022,Z858,Z858⟩,Z1502,Z2306,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3309,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1048,Z4108,Z1048,Z1048⟩,Z1636,(R Z2484 u108 108)⟩,⟨⟨Z558,Z3550,Z558,Z558⟩,(R u57 Z1223 57),(R Z1849 u108 108),Z2682⟩,⟨⟨(R u71 Z721 71),Z3792,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1411,Z2042,(R Z2829 u56 56)⟩,⟨⟨(R Z896 u66 66),Z4039,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1530,(R Z2351 u42 42),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3353,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1089 70),Z4126,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R Z1715 u2 2) u42 42),Z2548⟩,⟨⟨Z599,Z3602,Z599,Z599⟩,Z1312,Z1892,Z2712⟩,⟨⟨Z766,Z3841,Z766,Z766⟩,Z1430,(R u44 Z2177 44),Z2849⟩,⟨⟨Z931,Z4056,Z931,Z931⟩,Z1552,Z2385,(R u122 Z3197 122)⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u106 106),Z3415,(R (R Z469 u66 66) u106 106),(R (R Z469 u66 66) u106 106)⟩,⟨(R u7 Z1124 7),Z4146,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1763,Z2613⟩,⟨⟨(R u6 Z635 6),Z3663,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1373 u123 123),(R u70 Z1940 70),Z2753⟩,⟨⟨(R u1 Z802 1),Z3878,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1480 u89 89) u125 125),(R u44 Z2240 44),(R u120 Z2900 120)⟩,⟨⟨Z973,Z4074,Z973,Z973⟩,Z1575,Z2414,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z3295 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1019,Z4095,Z1019,Z1019⟩,Z1620,Z2459⟩,⟨⟨(R Z521 u67 67),Z3508,(R Z521 u67 67),(R Z521 u67 67)⟩,(R (R Z1187 u8 8) u56 56),Z1826,Z2657⟩,⟨⟨(R u7 Z688 7),Z3767,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1393,(R u71 Z1991 71),(R u120 Z2792 120)⟩,⟨⟨(R Z868 u2 2),Z4026,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1510,(R Z2324 u105 105),(R u122 (R u121 Z2977 121) 122)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3318,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1057,(R (R Z4113 u42 42) u106 106),Z1057,Z1057⟩,(R u1 Z1644 1),(R u57 Z2490 57)⟩,⟨⟨Z567,Z3568,Z567,Z567⟩,(R u57 Z1231 57),Z1860,(R u120 Z2686 120)⟩,⟨⟨(R u71 Z729 71),Z3806,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1415,(R u120 Z2049 120),(R u120 Z2835 120)⟩,⟨⟨Z902,Z4043,Z902,Z902⟩,Z1534,Z2359,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3375,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1097 70),Z4131,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1725,(R u122 Z2578 122)⟩,⟨⟨Z609,Z3613,Z609,Z609⟩,Z1322,(R Z1902 u69 69),Z2722⟩,⟨⟨Z775,Z3860,Z775,Z775⟩,Z1450,Z2214,(R u120 Z2887 120)⟩,⟨⟨Z939,Z4061,Z939,Z939⟩,Z1561,Z2392,(R Z3208 u125 125)⟩⟩,⟨⟨⟨Z477,Z3427,Z477,Z477⟩,⟨(R u7 Z1130 7),Z4151,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1774,(R Z2619 u59 59)⟩,⟨⟨(R u6 Z648 6),Z3690,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1377,(R u70 Z1947 70),Z2761⟩,⟨⟨(R u1 Z811 1),Z3882,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1486,(R u44 (R Z2245 u42 42) 44),(R u120 Z2905 120)⟩,⟨⟨Z978,Z4078,Z978,Z978⟩,Z1581,Z2419,(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨Z161,(R u120 Z3299 120),Z161,Z161⟩,⟨Z1032,Z4100,Z1032,Z1032⟩,Z1626,Z2469⟩,⟨⟨Z527,Z3517,Z527,Z527⟩,(R u120 Z1196 120),Z1835,Z2667⟩,⟨⟨(R u7 Z700 7),Z3776,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1403,(R u71 Z1999 71),Z2806⟩,⟨⟨Z878,Z4031,Z878,Z878⟩,Z1516,Z2329,Z3052⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3323,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1067 6),(R (R Z4117 u42 42) u106 106),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1659 1),(R u57 Z2499 57)⟩,⟨⟨(R Z576 u108 108),Z3575,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1274,Z1879,(R u120 Z2692 120)⟩,⟨⟨Z739,Z3823,Z739,Z739⟩,Z1420,(R u57 Z2076 57),(R u120 Z2839 120)⟩,⟨⟨Z916,Z4048,Z916,Z916⟩,Z1539,Z2371,Z3158⟩⟩,⟨⟨⟨Z421,Z3382,Z421,Z421⟩,⟨(R u70 Z1103 70),Z4137,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1743 u66 66) u106 106),(R u122 Z2584 122)⟩,⟨⟨Z616,Z3619,Z616,Z616⟩,(R Z1345 u59 59),(R u6 Z1914 6),Z2736⟩,⟨⟨Z784,Z3864,Z784,Z784⟩,Z1456,(R (R Z2221 u108 108) u123 123),(R u120 Z2891 120)⟩,⟨⟨(R Z948 u67 67),Z4065,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1565,Z2399,(R Z3232 u59 59)⟩⟩,⟨⟨⟨Z493,Z3446,Z493,Z493⟩,⟨(R u71 Z1146 71),Z4156,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1780,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u70 Z661 70),Z3725,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1381,Z1952,(R Z2776 u56 56)⟩,⟨⟨(R u65 Z830 65),Z3886,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1491,Z2283,(R u120 Z2909 120)⟩,⟨⟨Z984,Z4082,Z984,Z984⟩,Z1585,Z2424,Z3265⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u120 Z3305 120),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1039,Z4104,Z1039,Z1039⟩,Z1630,Z2476⟩,⟨⟨(R u44 Z542 44),Z3545,(R u44 Z542 44),(R u44 Z542 44)⟩,(R u120 Z1204 120),Z1844,(R u120 Z2678 120)⟩,⟨⟨(R u7 Z706 7),Z3784,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1407,(R u71 Z2004 71),Z2820⟩,⟨⟨Z889,Z4035,Z889,Z889⟩,Z1522,Z2337,(R u122 Z3093 122)⟩⟩,⟨⟨⟨Z368,Z3335,Z368,Z368⟩,⟨(R u6 Z1074 6),(R (R Z4122 u42 42) u106 106),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1687 u105 105) u113 113),(R u57 Z2506 57)⟩,⟨⟨Z580,Z3591,Z580,Z580⟩,(R Z1294 u58 58),Z1884,Z2703⟩,⟨⟨Z755,Z3833,Z755,Z755⟩,Z1425,(R u57 Z2083 57),Z2844⟩,⟨⟨Z925,(R (R Z4052 u42 42) u106 106),Z925,Z925⟩,Z1544,(R Z2381 u106 106),(R Z3181 u58 58)⟩⟩,⟨⟨⟨Z448,Z3388,Z448,Z448⟩,⟨(R u7 Z1116 7),Z4141,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1749,Z2595⟩,⟨⟨Z625,Z3641,Z625,Z625⟩,Z1365,(R u6 Z1925 6),(R Z2749 u113 113)⟩,⟨⟨(R Z790 u72 72),Z3874,(R Z790 u72 72),(R Z790 u72 72)⟩,(R (R Z1476 u89 89) u125 125),(R u44 Z2230 44),(R u120 Z2896 120)⟩,⟨⟨Z952,Z4069,Z952,Z952⟩,Z1570,Z2410,(R Z3237 u59 59)⟩⟩,⟨⟨⟨Z504,Z3477,Z504,Z504⟩,⟨(R u71 Z1153 71),Z4161,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1789,(R Z2645 u123 123)⟩,⟨⟨(R u70 Z670 70),Z3737,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1385,(R u7 Z1968 7),(R u120 Z2782 120)⟩,⟨⟨Z849,Z4018,Z849,Z849⟩,Z1496,Z2299,(R u57 Z2925 57)⟩,⟨⟨Z994,Z4087,Z994,Z994⟩,Z1608,Z2432,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3283,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1002,Z4092,Z1002,Z1002⟩,Z1616,(R u44 Z2440 44)⟩,⟨⟨Z513,Z3500,Z513,Z513⟩,Z1168,Z1799,Z2651⟩,⟨⟨(R u70 Z679 70),Z3757,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1390,(R u7 Z1978 7),Z2788⟩,⟨⟨Z860,Z4023,Z860,Z860⟩,Z1505,Z2311,(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u120 Z3310 120),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R Z1051 u69 69),Z4110,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1637,Z2485⟩,⟨⟨Z559,Z3563,Z559,Z559⟩,(R u57 Z1225 57),(R Z1850 u108 108),Z2683⟩,⟨⟨(R u71 Z723 71),Z3801,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1412,(R u120 Z2043 120),(R Z2830 u56 56)⟩,⟨⟨(R Z897 u66 66),Z4040,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1531,Z2353,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3357,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1091 70),Z4127,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R Z1717 u2 2) u42 42),(R Z2562 u58 58)⟩,⟨⟨(R Z601 u5 5),Z3606,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u122 Z1314 122),Z1895,Z2713⟩,⟨⟨Z769,Z3854,Z769,Z769⟩,Z1431,Z2181,Z2850⟩,⟨⟨Z933,Z4057,Z933,Z933⟩,Z1553,Z2386,(R u122 Z3201 122)⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u106 106),Z3417,(R (R Z472 u66 66) u106 106),(R (R Z472 u66 66) u106 106)⟩,⟨(R u7 Z1126 7),Z4147,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1768 u3 3),(R Z2615 u59 59)⟩,⟨⟨(R u6 Z638 6),Z3675,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1374 u89 89) u123 123),(R u70 Z1941 70),Z2758⟩,⟨⟨(R u1 Z804 1),Z3879,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1481,(R u44 Z2241 44),(R u120 Z2902 120)⟩,⟨⟨Z975,Z4075,Z975,Z975⟩,Z1576,Z2415,(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3296,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1022,Z4096,Z1022,Z1022⟩,Z1621,Z2463⟩,⟨⟨(R Z522 u67 67),Z3509,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1191,Z1828,Z2661⟩,⟨⟨(R u7 Z694 7),Z3773,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1394,(R u71 Z1993 71),(R u120 Z2793 120)⟩,⟨⟨Z872,Z4027,Z872,Z872⟩,Z1511,(R (R Z2325 u105 105) u125 125),(R u122 (R u121 Z2979 121) 122)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3319,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u6 Z1060 6),(R (R Z4114 u42 42) u106 106),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1647 1),(R u57 Z2493 57)⟩,⟨⟨Z570,Z3570,Z570,Z570⟩,(R u57 Z1232 57),Z1866,Z2689⟩,⟨⟨(R u71 Z730 71),Z3811,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1417,(R u120 Z2051 120),(R u120 Z2836 120)⟩,⟨⟨Z905,Z4045,Z905,Z905⟩,Z1535,Z2363,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3376,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1099 70),Z4132,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1731,(R u122 Z2581 122)⟩,⟨⟨Z610,Z3614,Z610,Z610⟩,Z1333,Z1905,Z2725⟩,⟨⟨Z777,Z3861,Z777,Z777⟩,Z1451,(R (R (R Z2217 u105 105) u108 108) u123 123),(R u120 Z2888 120)⟩,⟨⟨Z942,Z4062,Z942,Z942⟩,Z1562,Z2394,Z3211⟩⟩,⟨⟨⟨Z480,Z3441,Z480,Z480⟩,⟨(R u71 Z1139 71),Z4152,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1775,(R Z2620 u59 59)⟩,⟨⟨(R u6 Z650 6),Z3701,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1378,(R u70 Z1949 70),Z2762⟩,⟨⟨Z814,Z3883,Z814,Z814⟩,Z1487,Z2276,(R u120 Z2906 120)⟩,⟨⟨Z979,(R (R Z4079 u42 42) u106 106),Z979,Z979⟩,Z1582,Z2420,(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3300,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z1034,Z4101,Z1034,Z1034⟩,Z1627,Z2470⟩,⟨⟨Z528,Z3519,Z528,Z528⟩,(R u120 Z1198 120),Z1837,(R u120 Z2674 120)⟩,⟨⟨(R u7 Z701 7),Z3778,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1404,(R u71 Z2000 71),Z2817⟩,⟨⟨Z880,Z4032,Z880,Z880⟩,Z1517,Z2331,(R (R Z3074 u58 58) u59 59)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3328,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1069 6),(R (R Z4118 u42 42) u106 106),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1670 65),(R u57 Z2502 57)⟩,⟨⟨(R Z577 u108 108),Z3577,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1291 u58 58),Z1880,Z2693⟩,⟨⟨Z745,Z3824,Z745,Z745⟩,Z1421,(R u57 Z2078 57),(R u120 Z2840 120)⟩,⟨⟨(R Z919 u3 3),Z4049,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1540,(R Z2376 u106 106),Z3178⟩⟩,⟨⟨⟨Z424,Z3384,Z424,Z424⟩,⟨Z1105,Z4138,Z1105,Z1105⟩,(R (R Z1744 u66 66) u106 106),Z2586⟩,⟨⟨Z618,Z3620,Z618,Z618⟩,(R Z1346 u59 59),(R u6 Z1915 6),Z2742⟩,⟨⟨(R Z786 u72 72),Z3866,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1457,(R (R Z2222 u105 105) u123 123),(R u120 Z2892 120)⟩,⟨⟨(R Z949 u67 67),(R (R Z4066 u42 42) u106 106),(R Z949 u67 67),(R Z949 u67 67)⟩,Z1566,Z2401,(R Z3233 u59 59)⟩⟩,⟨⟨⟨(R Z496 u3 3),Z3469,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u71 Z1148 71),Z4157,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1783,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u70 Z664 70),Z3727,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1382,Z1958,(R Z2777 u56 56)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4015,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1492,Z2287,(R u120 Z2910 120)⟩,⟨⟨Z985,Z4083,Z985,Z985⟩,Z1586,Z2425,Z3267⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3306,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1041,Z4105,Z1041,Z1041⟩,Z1633,Z2477⟩,⟨⟨(R u44 Z543 44),Z3546,(R u44 Z543 44),(R u44 Z543 44)⟩,(R u120 Z1207 120),(R Z1846 u108 108),(R u120 Z2679 120)⟩,⟨⟨(R u71 Z714 71),Z3786,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1408,Z2005,Z2821⟩,⟨⟨(R Z892 u66 66),Z4036,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1523,Z2339,(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3339,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1076 6),Z4123,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1693,Z2511⟩,⟨⟨Z587,Z3593,Z587,Z587⟩,(R Z1295 u58 58),Z1886,Z2704⟩,⟨⟨Z758,Z3835,Z758,Z758⟩,Z1426,(R Z2086 u42 42),Z2845⟩,⟨⟨Z926,Z4053,Z926,Z926⟩,Z1547,Z2382,(R Z3183 u58 58)⟩⟩,⟨⟨⟨Z450,Z3390,Z450,Z450⟩,⟨(R u7 Z1118 7),Z4142,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1752,Z2601⟩,⟨⟨(R Z627 u69 69),Z3644,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1370 u89 89) u123 123),Z1926,(R Z2750 u125 125)⟩,⟨⟨Z792,Z3875,Z792,Z792⟩,(R (R Z1477 u89 89) u125 125),(R u44 Z2231 44),(R u120 Z2897 120)⟩,⟨⟨Z953,Z4070,Z953,Z953⟩,Z1571,Z2411,Z3245⟩⟩,⟨⟨⟨Z506,Z3486,Z506,Z506⟩,⟨(R u71 Z1155 71),Z4165,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1794 u67 67),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z673 70),Z3746,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1386,(R u7 Z1971 7),(R u120 Z2783 120)⟩,⟨⟨Z850,Z4019,Z850,Z850⟩,Z1497,Z2300,(R u57 Z2926 57)⟩,⟨⟨Z998,Z4088,Z998,Z998⟩,Z1609,Z2433,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z3292 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1003,Z4093,Z1003,Z1003⟩,Z1618,(R u44 Z2446 44)⟩,⟨⟨Z516,Z3501,Z516,Z516⟩,Z1174,(R u44 Z1814 44),Z2655⟩,⟨⟨Z682,Z3762,Z682,Z682⟩,Z1391,Z1979,(R u120 Z2790 120)⟩,⟨⟨Z863,Z4024,Z863,Z863⟩,Z1508,Z2317,(R u122 (R u121 Z2974 121) 122)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3313,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1053 u69 69),Z4111,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1638,(R Z2486 u108 108)⟩,⟨⟨Z561,Z3564,Z561,Z561⟩,(R u57 Z1226 57),(R Z1851 u108 108),(R u120 Z2684 120)⟩,⟨⟨(R u71 Z726 71),Z3803,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1413,(R u120 Z2045 120),(R u120 Z2833 120)⟩,⟨⟨Z898,Z4041,Z898,Z898⟩,Z1532,Z2357,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3372,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1093 70),Z4129,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1720,(R Z2563 u58 58)⟩,⟨⟨(R Z602 u5 5),Z3610,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u122 Z1315 122),(R Z1900 u69 69),Z2719⟩,⟨⟨Z771,Z3858,Z771,Z771⟩,Z1439,Z2185,Z2858⟩,⟨⟨Z935,Z4058,Z935,Z935⟩,Z1555,Z2388,(R u122 Z3202 122)⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u106 106),Z3424,(R (R Z473 u66 66) u106 106),(R (R Z473 u66 66) u106 106)⟩,⟨(R u7 Z1127 7),Z4148,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1770 u3 3),(R Z2616 u59 59)⟩,⟨⟨(R u6 Z642 6),Z3686,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1375,(R u70 Z1944 70),Z2759⟩,⟨⟨(R u1 Z806 1),Z3880,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1482,(R u44 Z2242 44),(R u120 Z2903 120)⟩,⟨⟨Z976,Z4076,Z976,Z976⟩,Z1578,Z2416,(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3297,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1025 u5 5),Z4097,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1623,Z2464⟩,⟨⟨(R Z525 u67 67),Z3512,(R Z525 u67 67),(R Z525 u67 67)⟩,(R u120 Z1193 120),Z1831,Z2662⟩,⟨⟨(R u7 Z695 7),Z3774,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1395,(R u71 Z1994 71),(R u120 Z2794 120)⟩,⟨⟨Z873,Z4029,Z873,Z873⟩,Z1512,(R (R Z2327 u105 105) u125 125),(R u122 (R u121 Z2981 121) 122)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3320,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1063 6),(R (R Z4115 u42 42) u106 106),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1653 1),(R u57 Z2496 57)⟩,⟨⟨Z574,Z3572,Z574,Z574⟩,(R u57 Z1235 57),Z1869,(R u120 Z2690 120)⟩,⟨⟨(R u71 Z732 71),Z3816,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1418,(R u120 Z2054 120),(R u120 Z2837 120)⟩,⟨⟨Z907,Z4046,Z907,Z907⟩,Z1537,Z2365,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3378,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1100 70),Z4133,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1741 u66 66) u106 106),(R u122 Z2582 122)⟩,⟨⟨Z612,Z3615,Z612,Z612⟩,Z1336,(R u6 Z1909 6),Z2726⟩,⟨⟨Z778,Z3862,Z778,Z778⟩,Z1453,(R (R (R Z2219 u105 105) u108 108) u123 123),(R u120 Z2889 120)⟩,⟨⟨(R Z945 u67 67),Z4063,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1563,Z2396,Z3220⟩⟩,⟨⟨⟨Z484,Z3443,Z484,Z484⟩,⟨(R u71 Z1142 71),Z4153,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1777,Z2630⟩,⟨⟨(R u6 Z651 6),Z3703,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1379,(R u70 Z1950 70),Z2770⟩,⟨⟨(R u65 Z821 65),Z3884,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1488,Z2277,(R u120 Z2907 120)⟩,⟨⟨Z982,Z4080,Z982,Z982⟩,Z1583,Z2421,(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z187,(R u120 Z3301 120),Z187,Z187⟩,⟨Z1035,(R (R Z4102 u42 42) u106 106),Z1035,Z1035⟩,Z1628,Z2471⟩,⟨⟨Z529,Z3522,Z529,Z529⟩,Z1200,Z1838,Z2676⟩,⟨⟨(R u7 Z703 7),Z3780,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1405,(R u71 Z2002 71),Z2818⟩,⟨⟨Z882,Z4033,Z882,Z882⟩,Z1518,Z2332,(R u122 Z3089 122)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3331,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1071 6),(R (R Z4120 u42 42) u106 106),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1673 65),(R u57 Z2503 57)⟩,⟨⟨(R Z578 u108 108),Z3579,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1292 u58 58),Z1881,Z2697⟩,⟨⟨Z749,Z3825,Z749,Z749⟩,Z1422,(R u57 Z2080 57),(R u120 Z2841 120)⟩,⟨⟨(R Z921 u3 3),Z4050,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1541,(R Z2378 u106 106),(R Z3179 u58 58)⟩⟩,⟨⟨⟨Z433,Z3385,Z433,Z433⟩,⟨Z1110,Z4139,Z1110,Z1110⟩,(R (R Z1745 u66 66) u106 106),(R Z2590 u113 113)⟩,⟨⟨Z619,Z3632,Z619,Z619⟩,(R Z1347 u59 59),(R u6 Z1923 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z787 u72 72),Z3868,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1462,(R u44 Z2228 44),(R u120 Z2893 120)⟩,⟨⟨(R Z950 u67 67),Z4067,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1567,Z2404,(R Z3234 u59 59)⟩⟩,⟨⟨⟨Z501,Z3470,Z501,Z501⟩,⟨(R u71 Z1150 71),Z4159,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1784,(R Z2643 u113 113)⟩,⟨⟨(R u70 Z667 70),Z3733,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1383,(R u7 Z1962 7),(R u120 Z2780 120)⟩,⟨⟨Z845,Z4016,Z845,Z845⟩,Z1493,Z2289,(R u120 Z2911 120)⟩,⟨⟨Z986,Z4084,Z986,Z986⟩,Z1587,Z2427,Z3268⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),(R u120 Z3307 120),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1043,Z4106,Z1043,Z1043⟩,Z1634,(R Z2482 u108 108)⟩,⟨⟨Z554,Z3547,Z554,Z554⟩,(R Z1210 u72 72),(R Z1847 u108 108),(R u120 Z2680 120)⟩,⟨⟨(R u71 Z717 71),Z3787,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1409,Z2013,Z2823⟩,⟨⟨(R Z894 u66 66),(R (R Z4037 u42 42) u106 106),(R Z894 u66 66),(R Z894 u66 66)⟩,Z1528,Z2343,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3341,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1077 6),Z4124,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1696,Z2541⟩,⟨⟨Z590,Z3596,Z590,Z590⟩,Z1306,Z1889,Z2706⟩,⟨⟨(R Z760 u8 8),Z3837,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1427,Z2170,Z2846⟩,⟨⟨Z928,Z4054,Z928,Z928⟩,Z1549,Z2383,(R Z3184 u58 58)⟩⟩,⟨⟨⟨Z453,Z3412,Z453,Z453⟩,⟨(R u7 Z1120 7),Z4144,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1754,Z2606⟩,⟨⟨(R Z628 u69 69),Z3645,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1371 u89 89) u123 123),(R u70 Z1935 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u1 Z795 1),Z3876,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1478 u125 125),(R u44 Z2232 44),(R u120 Z2898 120)⟩,⟨⟨Z964,Z4071,Z964,Z964⟩,Z1572,Z2412,Z3246⟩⟩,⟨⟨⟨Z507,Z3488,Z507,Z507⟩,⟨(R u71 Z1156 71),Z4166,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1795 u67 67),Z2647⟩,⟨⟨(R u70 Z674 70),Z3749,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1387,(R u7 Z1974 7),Z2785⟩,⟨⟨Z854,Z4020,Z854,Z854⟩,Z1499,Z2302,(R u57 Z2927 57)⟩,⟨⟨Z999,Z4089,Z999,Z999⟩,Z1610,Z2434,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3293,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1004,Z4094,Z1004,Z1004⟩,Z1619,(R u44 Z2448 44)⟩,⟨⟨Z519,Z3506,Z519,Z519⟩,(R (R Z1186 u8 8) u56 56),(R u44 Z1819 44),Z2656⟩,⟨⟨Z686,Z3763,Z686,Z686⟩,Z1392,(R u71 Z1988 71),(R u120 Z2791 120)⟩,⟨⟨(R Z866 u2 2),Z4025,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1509,(R (R Z2323 u105 105) u125 125),(R u122 (R u121 Z2976 121) 122)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3317,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1054 u69 69),Z4112,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1639,(R Z2487 u108 108)⟩,⟨⟨Z564,Z3566,Z564,Z564⟩,(R u57 Z1229 57),Z1852,(R u120 Z2685 120)⟩,⟨⟨(R u71 Z727 71),Z3805,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1414,Z2048,(R u120 Z2834 120)⟩,⟨⟨Z900,Z4042,Z900,Z900⟩,Z1533,Z2358,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3373,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1095 70),Z4130,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1722,(R Z2565 u58 58)⟩,⟨⟨Z607,Z3611,Z607,Z607⟩,(R Z1316 u89 89),(R Z1901 u69 69),Z2721⟩,⟨⟨Z772,Z3859,Z772,Z772⟩,Z1440,(R Z2196 u59 59),(R u120 Z2886 120)⟩,⟨⟨Z937,Z4060,Z937,Z937⟩,Z1560,Z2390,(R u122 Z3203 122)⟩⟩,⟨⟨⟨Z474,Z3425,Z474,Z474⟩,⟨(R u7 Z1129 7),Z4150,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1773,(R Z2618 u59 59)⟩,⟨⟨(R u6 Z644 6),Z3689,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1376,(R u70 Z1946 70),Z2760⟩,⟨⟨(R u1 Z808 1),Z3881,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1485,(R u44 Z2243 44),(R u120 Z2904 120)⟩,⟨⟨Z977,Z4077,Z977,Z977⟩,Z1579,Z2418,(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u120 Z3298 120),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z1027 u5 5),Z4099,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1625,Z2465⟩,⟨⟨(R Z526 u67 67),Z3515,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1194,Z1832,Z2663⟩,⟨⟨(R u7 Z697 7),Z3775,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1402,(R u71 Z1997 71),Z2804⟩,⟨⟨Z876,Z4030,Z876,Z876⟩,Z1513,(R (R Z2328 u105 105) u125 125),(R u122 (R Z2998 u106 106) 122)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3321,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u6 Z1065 6),(R (R Z4116 u42 42) u106 106),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1655 1),(R u57 Z2497 57)⟩,⟨⟨(R Z575 u108 108),Z3574,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1269,(R Z1874 u5 5),(R u120 Z2691 120)⟩,⟨⟨Z735,Z3817,Z735,Z735⟩,Z1419,(R Z2059 u72 72),(R u120 Z2838 120)⟩,⟨⟨Z913,Z4047,Z913,Z913⟩,Z1538,Z2369,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3380,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1102 70),Z4135,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1742 u66 66),Z2583⟩,⟨⟨Z613,Z3616,Z613,Z613⟩,(R Z1344 u59 59),(R u6 Z1912 6),Z2729⟩,⟨⟨Z781,Z3863,Z781,Z781⟩,Z1454,(R (R (R Z2220 u105 105) u108 108) u123 123),(R u120 Z2890 120)⟩,⟨⟨(R Z947 u67 67),Z4064,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1564,Z2398,Z3231⟩⟩,⟨⟨⟨Z490,Z3445,Z490,Z490⟩,⟨(R u71 Z1144 71),Z4155,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1778,Z2639⟩,⟨⟨(R u6 Z653 6),Z3719,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1380,(R u70 Z1951 70),Z2771⟩,⟨⟨(R u65 Z824 65),Z3885,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1490,Z2280,(R u120 Z2908 120)⟩,⟨⟨Z983,Z4081,Z983,Z983⟩,Z1584,Z2422,Z3264⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u120 Z3304 120),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1037,Z4103,Z1037,Z1037⟩,Z1629,Z2475⟩,⟨⟨(R u44 Z540 44),Z3524,(R u44 Z540 44),(R u44 Z540 44)⟩,(R u120 Z1202 120),Z1841,Z2677⟩,⟨⟨(R u7 Z704 7),Z3783,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1406,(R u71 Z2003 71),Z2819⟩,⟨⟨Z884,Z4034,Z884,Z884⟩,Z1519,Z2333,(R u122 Z3091 122)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3333,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u6 Z1073 6),(R (R Z4121 u42 42) u106 106),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1679 65),(R u57 Z2505 57)⟩,⟨⟨(R Z579 u108 108),Z3589,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1293 u58 58),Z1883,Z2700⟩,⟨⟨Z751,Z3830,Z751,Z751⟩,Z1423,(R u57 Z2081 57),Z2843⟩,⟨⟨(R Z924 u3 3),Z4051,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1543,(R Z2380 u106 106),(R Z3180 u58 58)⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u42 42),Z3386,(R (R Z443 u2 2) u42 42),(R (R Z443 u2 2) u42 42)⟩,⟨(R u7 Z1113 7),Z4140,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1746,Z2594⟩,⟨⟨Z622,Z3633,Z622,Z622⟩,Z1354,(R u6 Z1924 6),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z789 u72 72),Z3873,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1468,(R u44 Z2229 44),(R u120 Z2894 120)⟩,⟨⟨Z951,Z4068,Z951,Z951⟩,Z1569,Z2409,(R Z3236 u59 59)⟩⟩,⟨⟨⟨Z503,Z3472,Z503,Z503⟩,⟨(R u71 Z1152 71),Z4160,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1786,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u70 Z668 70),Z3735,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1384,(R u7 Z1967 7),(R u120 Z2781 120)⟩,⟨⟨Z847,Z4017,Z847,Z847⟩,Z1494,Z2297,(R u57 Z2923 57)⟩,⟨⟨Z988,Z4085,Z988,Z988⟩,Z1589,Z2430,Z3270⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),(R u120 Z3308 120),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1045,Z4107,Z1045,Z1045⟩,Z1635,(R Z2483 u108 108)⟩,⟨⟨Z555,Z3548,Z555,Z555⟩,(R u57 Z1220 57),Z1848,Z2681⟩,⟨⟨(R u71 Z720 71),Z3789,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1410,(R (R Z2034 u8 8) u56 56),Z2824⟩,⟨⟨(R Z895 u66 66),Z4038,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1529,Z2345,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3351,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1086 70),Z4125,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1705,Z2542⟩,⟨⟨Z596,Z3598,Z596,Z596⟩,(R u122 Z1308 122),Z1890,Z2707⟩,⟨⟨(R Z761 u8 8),Z3839,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1428,(R u44 Z2175 44),Z2847⟩,⟨⟨Z929,Z4055,Z929,Z929⟩,Z1550,Z2384,(R u122 Z3196 122)⟩⟩,⟨⟨⟨Z459,Z3413,Z459,Z459⟩,⟨(R u7 Z1122 7),Z4145,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1760,Z2607⟩,⟨⟨Z633,Z3661,Z633,Z633⟩,(R (R Z1372 u89 89) u123 123),(R u70 Z1938 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u1 Z798 1),Z3877,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1479 u89 89) u125 125),(R u44 Z2233 44),(R u120 Z2899 120)⟩,⟨⟨Z972,Z4072,Z972,Z972⟩,Z1573,Z2413,Z3247⟩⟩,⟨⟨⟨Z510,Z3491,Z510,Z510⟩,⟨Z1158,Z4167,Z1158,Z1158⟩,(R Z1797 u67 67),Z2649⟩,⟨⟨(R u70 Z676 70),Z3754,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1388,(R u7 Z1976 7),Z2786⟩,⟨⟨Z856,(R (R Z4021 u42 42) u106 106),Z856,Z856⟩,Z1500,Z2304,(R u57 Z2928 57)⟩,⟨⟨Z1000,Z4090,Z1000,Z1000⟩,Z1612,Z2435,Z3277⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2454031 ok2454031)
