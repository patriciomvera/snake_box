import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2476674 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 140203773452495) (lf 548869) (lf 548869)) (node (lf 125905424130211) (lf 3375473) (lf 125905424130211) (lf 125905424130211)) (lf 140200551866527) (lf 122610245001371)) (node (node (lf 1433759) (lf 1711436585126035516) (lf 1433759) (lf 1433759)) (node (lf 4094042157) (lf 16107044869) (lf 4094042157) (lf 4094042157)) (lf 14430036163) (lf 123710025195735)) (node (node (lf 18143619768341) (lf 3178765) (lf 18143619768341) (lf 18143619768341)) (node (lf 417827) (lf 16107315312) (lf 417827) (lf 417827)) (lf 8707854109071898132676) (lf 57731139018789)) (node (node (lf 2214846487) (lf 3277117) (lf 2214846487) (lf 2214846487)) (node (lf 104466222637226) (lf 136352327729216) (lf 104466222637226) (lf 104466222637226)) (lf 121510330671253) (lf 7449976907))) (node (node (node (lf 172037) (lf 132507192107241) (lf 172037) (lf 172037)) (node (lf 6912598055) (lf 3473785) (lf 6912598055) (lf 6912598055)) (lf 141300197744829) (lf 68725718605853)) (node (node (lf 5570207763) (lf 141304358887615) (lf 5570207763) (lf 5570207763)) (node (lf 8707709976289488486564) (lf 12080701492) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14564253833) (lf 8265145767599913156766)) (node (node (lf 972865490711117960) (lf 3178773) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12685058197) (lf 126454038577176) (lf 12685058197) (lf 12685058197)) (lf 13893198023) (lf 13208364209916567371846)) (node (node (lf 12819095703) (lf 3293515) (lf 12819095703) (lf 12819095703)) (node (lf 68723839311917) (lf 131955757547606) (lf 68723839311917) (lf 68723839311917)) (lf 122060287959238) (lf 7584194605))) (node (node (node (lf 11342651529) (lf 9445818464107209818288) (lf 11342651529) (lf 11342651529)) (node (lf 128104447402149) (lf 3473791) (lf 128104447402149) (lf 128104447402149)) (lf 5033730115) (lf 139103053766861)) (node (node (lf 46732801187861) (lf 141304358904001) (lf 46732801187861) (lf 46732801187861)) (node (lf 11745452199) (lf 15436144742) (lf 11745452199) (lf 11745452199)) (lf 1663051) (lf 123710025212113)) (node (node (lf 120409073885339) (lf 3277089) (lf 120409073885339) (lf 120409073885339)) (node (lf 434201) (lf 138549740404776) (lf 434201) (lf 434201)) (lf 132506252353743) (lf 66527500755045)) (node (node (lf 106113677893785) (lf 3359067) (lf 106113677893785) (lf 106113677893785)) (node (lf 139100906021021) (lf 139653010145376) (lf 139100906021021) (lf 139100906021021)) (lf 123709622509781) (lf 139104396091597))) (node (node (node (lf 1417373) (lf 1745077) (lf 1417373) (lf 1417373)) (node (lf 3959808043) (lf 12482723845) (lf 3959808043) (lf 3959808043)) (lf 11953868503918561476612) (lf 69825498701915)) (node (node (lf 47830836387863) (lf 9482770504547611443392) (lf 47830836387863) (lf 47830836387863)) (node (lf 132503030849709) (lf 12483436602) (lf 132503030849709) (lf 132503030849709)) (lf 5436448837) (lf 9445746396616225063072)) (node (node (lf 6241361941) (lf 3211569) (lf 6241361941) (lf 6241361941)) (node (lf 8120508441) (lf 117660227125306) (lf 8120508441) (lf 8120508441)) (lf 48933972369477) (lf 16175145191)) (node (node (lf 87650737709102135901454371) (lf 3424613) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 8523358271) (lf 16711950553) (lf 62129856897103)))) (node (node (node (node (lf 9518817198302440767492) (lf 1080995317645164718) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229469349) (lf 3482023) (lf 125906229469349) (lf 125906229469349)) (lf 1144019871287591070) (lf 999920078253801626)) (node (node (lf 1187857) (lf 16980484317) (lf 1187857) (lf 1187857)) (node (lf 7315365933) (lf 16912449541) (lf 7315365933) (lf 7315365933)) (lf 15503909063) (lf 123710025162959)) (node (node (lf 84628054144109948558278664) (lf 3293453) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1482805) (lf 16912621692) (lf 1482805) (lf 1482805)) (lf 6376005711) (lf 13134550210374361710628)) (node (node (lf 4228112411) (lf 3195205) (lf 4228112411) (lf 4228112411)) (node (lf 104466155389082) (lf 119860995244116) (lf 104466155389082) (lf 104466155389082)) (lf 1761367) (lf 7315480619))) (node (node (node (lf 1220741) (lf 132507192074417) (lf 1220741) (lf 1220741)) (node (lf 127005338443943) (lf 3219847) (lf 127005338443943) (lf 127005338443943)) (lf 106115557105825) (lf 68725987057741)) (node (node (lf 5570256915) (lf 140754603065534) (lf 5570256915) (lf 5570256915)) (node (lf 4228259887) (lf 12886007872) (lf 4228259887) (lf 4228259887)) (lf 14027366537) (lf 1843297)) (node (node (lf 32437539397651) (lf 3211543) (lf 32437539397651) (lf 32437539397651)) (node (lf 417831) (lf 139648178307096) (lf 417831) (lf 417831)) (lf 16040714439) (lf 13208364209916567142438)) (node (node (lf 1318945) (lf 3244369) (lf 1318945) (lf 1318945)) (node (lf 95507501207548606221221916) (lf 123159932829786) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 122060220711062) (lf 8389501005))) (node (node (node (lf 630801) (lf 811059) (lf 630801) (lf 630801)) (node (lf 128104447385737) (lf 1105925) (lf 128104447385737) (lf 128104447385737)) (lf 5570617411) (lf 139103322218701)) (node (node (lf 99516071190675) (lf 141304224751809) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452263) (lf 16644104312) (lf 16040452263) (lf 16040452263)) (lf 12175256455500821782594) (lf 123710025113761)) (node (node (lf 120409073868947) (lf 3195173) (lf 120409073868947) (lf 120409073868947)) (node (lf 991297) (lf 116560312827956) (lf 991297) (lf 991297)) (lf 16175079633) (lf 66527500754985)) (node (node (lf 7084274890716363292816) (lf 3178845) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 139101174472877) (lf 138553766936676) (lf 139101174472877) (lf 139101174472877)) (lf 15101272279) (lf 1135039063399366860))) (node (node (node (lf 253969) (lf 206716307046488) (lf 253969) (lf 253969)) (node (lf 102816082665643) (lf 14227767301) (lf 102816082665643) (lf 102816082665643)) (lf 15369543875) (lf 53332690001951)) (node (node (lf 5838659603) (lf 3195139) (lf 5838659603) (lf 5838659603)) (node (lf 106114751766697) (lf 14228267092) (lf 106114751766697) (lf 106114751766697)) (lf 7315497029) (lf 6778806307)) (node (node (lf 10537361557) (lf 3375413) (lf 10537361557) (lf 10537361557)) (node (lf 33539064487979) (lf 126456320278586) (lf 33539064487979) (lf 33539064487979)) (lf 51133264076869) (lf 15638257833)) (node (node (lf 93469629776035) (lf 3408231) (lf 93469629776035) (lf 93469629776035)) (lf 4228341791) (lf 1794139) (lf 8523735143)))) (node (node (node (node (lf 1204359) (lf 62129856946281) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 3473779) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738356260913) (lf 53332555817045)) (node (node (lf 1187977) (lf 1153060608667254972) (lf 1187977) (lf 1187977)) (node (lf 12684992683) (lf 1187847) (lf 12684992683) (lf 12684992683)) (lf 8486466157489704943750) (lf 140202833862815)) (node (node (lf 119307280507017) (lf 3244303) (lf 119307280507017) (lf 119307280507017)) (node (lf 33538661834773) (lf 98966247473176) (lf 33538661834773) (lf 33538661834773)) (lf 7449731147) (lf 15638241477)) (node (node (lf 6375858207) (lf 3162439) (lf 6375858207) (lf 6375858207)) (node (lf 35738222026781) (lf 131955623329876) (lf 35738222026781) (lf 35738222026781)) (lf 12617996333166656897094) (lf 1630363545496207402))) (node (node (node (lf 188423) (lf 132507057856721) (lf 188423) (lf 188423)) (node (lf 1035923583015338118) (lf 3441021) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 869299194305052832) (lf 105180088500219139439820828)) (node (node (lf 10403111059) (lf 141304359002361) (lf 10403111059) (lf 10403111059)) (node (lf 7449468971) (lf 14362402902) (lf 7449468971) (lf 7449468971)) (lf 15638077577) (lf 53332690018337)) (node (node (lf 50031738740763) (lf 3162395) (lf 50031738740763) (lf 50031738740763)) (node (lf 319511) (lf 116559507521576) (lf 319511) (lf 319511)) (lf 62128917192783) (lf 131407143297191)) (node (node (lf 53330676293661) (lf 3424597) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557187765) (lf 136354072559706) (lf 106115557187765) (lf 106115557187765)) (lf 48934106603545) (lf 62129722662957))) (node (node (node (lf 630829) (lf 2040037) (lf 630829) (lf 630829)) (node (lf 8560081976655523119240) (lf 1089553) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13356277955) (lf 8265136760400524181660)) (node (node (lf 117110136316053) (lf 141303956250849) (lf 117110136316053) (lf 117110136316053)) (node (lf 62125695688745) (lf 17046757502) (lf 62125695688745) (lf 62125695688745)) (lf 113263389532354) (lf 123709890896033)) (node (node (lf 1286173) (lf 3211559) (lf 1286173) (lf 1286173)) (node (lf 4362510377) (lf 125356405981236) (lf 4362510377) (lf 4362510377)) (lf 5704933443) (lf 66528037642281)) (node (node (lf 1335331) (lf 3342687) (lf 1335331) (lf 1335331)) (node (lf 9298023808194401697964) (lf 138553901154406) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 14564384921) (lf 1135037413527748780))) (node (node (node (lf 647215) (lf 141303956185305) (lf 647215) (lf 647215)) (node (lf 102266259734699) (lf 14630469637) (lf 102266259734699) (lf 102266259734699)) (lf 15369674949) (lf 69825364451415)) (node (node (lf 118207768879251) (lf 3293443) (lf 118207768879251) (lf 118207768879251)) (node (lf 8855234388183685070992) (lf 14630920282) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14832738507) (lf 811075)) (node (node (lf 12684894365) (lf 3424567) (lf 12684894365) (lf 12684894365)) (node (lf 11584834534455804051498) (lf 139650460008506) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 12544182333624451366932) (lf 136904835899561)) (node (node (lf 55528894275619) (lf 3228009) (lf 55528894275619) (lf 55528894275619)) (lf 8523341871) (lf 51133398212635) (lf 8523735087)))) (node (node (node (node (lf 1597587) (lf 13577312605488510992432) (lf 1597587) (lf 1597587)) (node (lf 56628003282983) (lf 3375481) (lf 56628003282983) (lf 56628003282983)) (lf 4362575921) (lf 51133398294605)) (node (node (lf 1204243) (lf 210015244501054) (lf 1204243) (lf 1204243)) (node (lf 15906250925) (lf 10201653272) (lf 15906250925) (lf 15906250925)) (lf 14564335815) (lf 140202699612367)) (node (node (lf 7969714099905612644488) (lf 3358995) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3557072917) (lf 117657945423896) (lf 3557072917) (lf 3557072917)) (lf 14027448523) (lf 1892455)) (node (node (lf 14966595743) (lf 3342663) (lf 14966595743) (lf 14966595743)) (node (lf 68723570860085) (lf 119861129461846) (lf 68723570860085) (lf 68723570860085)) (lf 12617996333166656798742) (lf 1630363544824922154))) (node (node (node (lf 1237127) (lf 141303419117745) (lf 1237127) (lf 1237127)) (node (lf 3288670247) (lf 3359103) (lf 3288670247) (lf 3288670247)) (lf 1153027620231053472) (lf 123709890977949)) (node (node (lf 46731190509587) (lf 141304358969585) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879702699) (lf 15033491552) (lf 11879702699) (lf 11879702699)) (lf 1044949476048404616) (lf 12986944728738600517664)) (node (node (lf 102815008792731) (lf 3375389) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228177943) (lf 125355600674856) (lf 4228177943) (lf 4228177943)) (lf 14027448525) (lf 127558852591782)) (node (node (lf 88521357631641) (lf 3408215) (lf 88521357631641) (lf 88521357631641)) (node (lf 103916399665325) (lf 126458870415456) (lf 103916399665325) (lf 103916399665325)) (lf 66526963769429) (lf 68726792429613))) (node (node (node (lf 1679505) (lf 2072789) (lf 1679505) (lf 1679505)) (node (lf 1400875) (lf 11274616837) (lf 1400875) (lf 1400875)) (lf 1613893) (lf 9298167940976408625308)) (node (node (lf 7822230220957885309060) (lf 9482770506747171700960) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 62126769446953) (lf 11275477032) (lf 62126769446953) (lf 62126769446953)) (lf 5436448843) (lf 8302034753247350751392)) (node (node (lf 6241361947) (lf 3309867) (lf 6241361947) (lf 6241361947)) (node (lf 8120606761) (lf 138550545711156) (lf 8120606761) (lf 8120606761)) (lf 5839151123) (lf 136904835916005)) (node (node (lf 6644080675) (lf 3490145) (lf 6644080675) (lf 6644080675)) (node (lf 1564735) (lf 139654083887216) (lf 1564735) (lf 1564735)) (lf 123709622493337) (lf 8523751535))) (node (node (node (lf 1695889) (lf 208915598770236) (lf 1695889) (lf 1695889)) (node (lf 3020251173) (lf 15301640197) (lf 3020251173) (lf 3020251173)) (lf 56630687948871) (lf 69825364418639)) (node (node (lf 963853893275631750) (lf 3449251) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3959857203) (lf 15302008932) (lf 3959857203) (lf 3959857203)) (lf 15906513101) (lf 59930162520101)) (node (node (lf 14832607389) (lf 3440955) (lf 14832607389) (lf 14832607389)) (node (lf 105016045559963) (lf 123158187999296) (lf 105016045559963) (lf 105016045559963)) (lf 14832836821) (lf 16175145129)) (node (node (lf 88253503491431971867082756) (lf 3457387) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200686117051) (lf 12765561280206010400794) (lf 132507192058063))))) (node (node (node (node (node (lf 286739) (lf 140203773452463) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 3408241) (lf 99517413499043) (lf 99517413499043)) (lf 864796144299262110) (lf 122060556427466)) (node (node (lf 1695903) (lf 17249050861) (lf 1695903) (lf 1695903)) (node (lf 7315267629) (lf 16107217008) (lf 7315267629) (lf 7315267629)) (lf 15503777987) (lf 123710025195727)) (node (node (lf 1677910037) (lf 3195149) (lf 1677910037) (lf 1677910037)) (node (lf 417811) (lf 16643981329) (lf 417811) (lf 417811)) (lf 1695823) (lf 59930162274341)) (node (node (lf 4228128799) (lf 3350935) (lf 4228128799) (lf 4228128799)) (node (lf 104466222637210) (lf 138551351017536) (lf 104466222637210) (lf 104466222637210)) (lf 14832803989) (lf 7449976875))) (node (node (node (lf 303109) (lf 141303419363565) (lf 303109) (lf 303109)) (node (lf 88859811084653856798556166) (lf 3506553) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691323553) (lf 53332555767885)) (node (node (lf 1812127763) (lf 141304358756543) (lf 1812127763) (lf 1812127763)) (node (lf 1433647) (lf 12482723847) (lf 1433647) (lf 1433647)) (lf 15637995657) (lf 9371954918371161129118)) (node (node (lf 1269787) (lf 3195157) (lf 1269787) (lf 1269787)) (node (lf 12148056213) (lf 131951596797976) (lf 12148056213) (lf 12148056213)) (lf 14966972619) (lf 13208364209916567371814)) (node (node (lf 14966579351) (lf 3342667) (lf 14966579351) (lf 14966579351)) (node (lf 68723839311901) (lf 136353804124246) (lf 68723839311901) (lf 68723839311901)) (lf 122060287959190) (lf 8389501029))) (node (node (node (lf 6198790635083801870468) (lf 9445818464106941382832) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318121824393) (lf 3506559) (lf 97318121824393) (lf 97318121824393)) (lf 5570601027) (lf 139103053766813)) (node (node (lf 83417800140907063963435012) (lf 141304358772929) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819226795) (lf 16107044871) (lf 12819226795) (lf 12819226795)) (lf 6107537483) (lf 141302345490653)) (node (node (lf 102815008776339) (lf 3326241) (lf 102815008776339) (lf 102815008776339)) (node (lf 991285) (lf 139649252048936) (lf 991285) (lf 991285)) (lf 15101206733) (lf 57731273498665)) (node (node (lf 123705863938201) (lf 3391835) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115557138605) (lf 126459138850916) (lf 106115557138605) (lf 106115557138605)) (lf 14564384981) (lf 139104396091565))) (node (node (node (lf 1679517) (lf 1135043460841767092) (lf 1679517) (lf 1679517)) (node (lf 3959775267) (lf 12483338298) (lf 3959775267) (lf 3959775267)) (lf 11953940561512599404548) (lf 53332690034719)) (node (node (lf 5838675991) (lf 9482761497348356702400) (lf 5838675991) (lf 5838675991)) (node (lf 106114751783081) (lf 12885426193) (lf 106114751783081) (lf 106114751783081)) (lf 6241787981) (lf 6913040483)) (node (node (lf 6241624093) (lf 3244337) (lf 6241624093) (lf 6241624093)) (node (lf 1531963) (lf 119859250413626) (lf 1531963) (lf 1531963)) (lf 51132995625029) (lf 132506789404841)) (node (node (lf 11208532131) (lf 3457381) (lf 11208532131) (lf 11208532131)) (lf 69823350956079) (lf 15101272217) (lf 62129856897071)))) (node (node (node (node (lf 1204357) (lf 1144046262788145326) (lf 1204357) (lf 1204357)) (node (lf 6641602578041397330052) (lf 3359091) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1144019321196232862) (lf 120960977551514)) (node (node (lf 270353) (lf 16980484285) (lf 270353) (lf 270353)) (node (lf 90673421238059478307651620) (lf 16912523388) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 127007486173379) (lf 140202833862871)) (node (node (lf 88520954929301) (lf 3326221) (lf 88520954929301) (lf 88520954929301)) (node (lf 4094074931) (lf 17046683665) (lf 4094074931) (lf 4094074931)) (lf 7449747535) (lf 13134568224772871192612)) (node (node (lf 6375596059) (lf 3227973) (lf 6375596059) (lf 6375596059)) (node (lf 1548349) (lf 123159530176596) (lf 1548349) (lf 1548349)) (lf 52232775721031) (lf 7449894987))) (node (node (node (lf 1351813) (lf 141303419363537) (lf 1351813) (lf 1351813)) (node (lf 127005338427555) (lf 3375485) (lf 127005338427555) (lf 127005338427555)) (lf 141300197728433) (lf 68725987057693)) (node (node (lf 82814444134824463330082835) (lf 140754602934462) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449485359) (lf 14227767303) (lf 7449485359) (lf 7449485359)) (lf 15638143173) (lf 53332690051153)) (node (node (lf 50029725442067) (lf 3227927) (lf 50029725442067) (lf 50029725442067)) (node (lf 417815) (lf 98967321215016) (lf 417815) (lf 417815)) (lf 16040845519) (lf 13208364209366475784230)) (node (node (lf 53328528793625) (lf 3342673) (lf 53328528793625) (lf 53328528793625)) (node (lf 95509714830349899919687724) (lf 125358956118106) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 1777753) (lf 8389500973))) (node (node (node (lf 368645) (lf 679987) (lf 368645) (lf 368645)) (node (lf 128104984289417) (lf 1089543) (lf 128104984289417) (lf 128104984289417)) (lf 6644359235) (lf 139103322218653)) (node (node (lf 117108257235091) (lf 141304224686305) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040583343) (lf 16912449543) (lf 16040583343) (lf 16040583343)) (lf 120410416455883) (lf 123709890961617)) (node (node (lf 837756402579759250) (lf 3227941) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 335897) (lf 117659824472116) (lf 335897) (lf 335897)) (lf 8855446076609906966672) (lf 66528037642341)) (node (node (lf 8264866511433774596240) (lf 3277149) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 139101174472861) (lf 139653278580836) (lf 139101174472861) (lf 139101174472861)) (lf 136904298930391) (lf 1135039063399366828))) (node (node (node (lf 385041) (lf 17249018089) (lf 385041) (lf 385041)) (node (lf 102815948431523) (lf 14228168788) (lf 102815948431523) (lf 102815948431523)) (lf 125907840311491) (lf 69825498701903)) (node (node (lf 5838725143) (lf 3219847) (lf 5838725143) (lf 5838725143)) (node (lf 132503030833321) (lf 14362001425) (lf 132503030833321) (lf 132503030833321)) (lf 7315628109) (lf 843875)) (node (node (lf 12684861595) (lf 3391797) (lf 12684861595) (lf 12684861595)) (node (lf 33539064487963) (lf 131953878499386) (lf 33539064487963) (lf 33539064487963)) (lf 51132995510293) (lf 16175145189)) (node (node (lf 1351717) (lf 3424615) (lf 1351717) (lf 1351717)) (lf 8523341883) (lf 52233044189259) (lf 7449927759)))) (node (node (node (node (lf 1335431) (lf 62129856913489) (lf 1335431) (lf 1335431)) (node (lf 8412526040113757855876) (lf 3506547) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 35738356260897) (lf 53332555817037)) (node (node (lf 1319057) (lf 2089087) (lf 1319057) (lf 1319057)) (node (lf 15906218155) (lf 1105937) (lf 15906218155) (lf 15906218155)) (lf 14564253893) (lf 122610245099727)) (node (node (lf 88520954912905) (lf 3260687) (lf 88520954912905) (lf 88520954912905)) (node (lf 29140480991253) (lf 102264782405656) (lf 29140480991253) (lf 29140480991253)) (lf 6375989319) (lf 128108474179749)) (node (node (lf 10805829787) (lf 3211591) (lf 10805829787) (lf 10805829787)) (node (lf 68723839311931) (lf 136353669906516) (lf 68723839311931) (lf 68723839311931)) (lf 103366625961301253300994070) (lf 13355938164704931299370))) (node (node (node (lf 319495) (lf 132507057660081) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 3473789) (lf 1384489) (lf 1384489)) (lf 1153027620231151792) (lf 123709890978005)) (node (node (lf 84672462880915) (lf 141304359002353) (lf 84672462880915) (lf 84672462880915)) (node (lf 4228243495) (lf 14630469639) (lf 4228243495) (lf 4228243495)) (lf 15638143113) (lf 53332689952801)) (node (node (lf 50031738707987) (lf 3195163) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228276263) (lf 117659019165736) (lf 4228276263) (lf 4228276263)) (lf 62128917192781) (lf 130857454854342)) (node (node (lf 53330676293657) (lf 3473749) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557187757) (lf 138553095848026) (lf 106115557187757) (lf 106115557187757)) (lf 66526963769431) (lf 68727060930637))) (node (node (node (lf 9887797121271134814212) (lf 2040021) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1044928033423917192) (lf 1187973) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 13624713411) (lf 9298167940976811344028)) (node (node (lf 6641530511650192507012) (lf 141303956250817) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62126769446959) (lf 10200743953) (lf 62126769446959) (lf 62126769446959)) (lf 119860593524939) (lf 141302345474209)) (node (node (lf 2214830107) (lf 3162411) (lf 2214830107) (lf 2214830107)) (node (lf 4362510361) (lf 126455917625396) (lf 4362510361) (lf 4362510361)) (lf 5704933395) (lf 13282160193960349040680)) (node (node (lf 2617548835) (lf 3375457) (lf 2617548835) (lf 2617548835)) (node (lf 9298023808194401697948) (lf 139653412798566) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 136903762043033) (lf 9298240007367613317292))) (node (node (node (lf 9961593105864873607174) (lf 140754200363224) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102266259726498) (lf 14630821978) (lf 102266259726498) (lf 102266259726498)) (lf 8412670172895966150788) (lf 52232909938719)) (node (node (lf 118208171548823) (lf 3326211) (lf 118208171548823) (lf 118208171548823)) (node (lf 8855301943827497320592) (lf 15033171985) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15906480331) (lf 811043)) (node (node (lf 14832378013) (lf 3522871) (lf 14832378013) (lf 14832378013)) (node (lf 11584834534455804051482) (lf 116561118134336) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 12544200348022960848916) (lf 15638241449)) (node (node (lf 55528357437477) (lf 3359083) (lf 55528357437477) (lf 55528357437477)) (lf 8523341855) (lf 12765570287955625001034) (lf 69826438291535)))) (node (node (node (node (lf 1597603) (lf 13577312605488510795824) (lf 1597603) (lf 1597603)) (node (lf 6912548903) (lf 3408249) (lf 6912548903) (lf 6912548903)) (lf 4362575905) (lf 68725718605909)) (node (node (lf 1543675923) (lf 1720444884026638398) (lf 1543675923) (lf 1543675923)) (node (lf 12684992677) (lf 11274616839) (lf 12684992677) (lf 12684992677)) (lf 15638077639) (lf 140202699612319)) (node (node (lf 972865490711134356) (lf 3424531) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 11363464594523139899412) (lf 119856968712216) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14027448519) (lf 61029942616163)) (node (node (lf 10671579287) (lf 3162443) (lf 10671579287) (lf 10671579287)) (node (lf 68723570860077) (lf 123159664394326) (lf 68723570860077) (lf 68723570860077)) (lf 12617996332616565440534) (lf 1941613))) (node (node (node (lf 1368199) (lf 9445818464107210014928) (lf 1368199) (lf 1368199)) (node (lf 3288670245) (lf 3383707) (lf 3288670245) (lf 3288670245)) (lf 1153027620096835744) (lf 121510733455565)) (node (node (lf 46732801122323) (lf 141304358969569) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702695) (lf 15301640199) (lf 11879702695) (lf 11879702695)) (lf 1044953874094915720) (lf 12986944728738600452128)) (node (node (lf 120407194837147) (lf 3490077) (lf 120407194837147) (lf 120407194837147)) (node (lf 1396149972701069334) (lf 126455112319016) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 123709085573325) (lf 130857387475110)) (node (node (lf 106113677910169) (lf 3424599) (lf 106113677910169) (lf 106113677910169)) (node (lf 103916399665309) (lf 131956428636256) (lf 103916399665309) (lf 103916399665309)) (lf 53332287332377) (lf 139104396091621))) (node (node (node (lf 1286277) (lf 2072757) (lf 1286277) (lf 1286277)) (node (lf 3959791659) (lf 11275378728) (lf 3959791659) (lf 3959791659)) (lf 46734412128323) (lf 1826911)) (node (node (lf 1237015) (lf 9482770506747171700928) (lf 1237015) (lf 1237015)) (node (lf 91880723694654925561987088) (lf 12080021521) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 5167996997) (lf 9445746397716005191840)) (node (node (lf 2214830101) (lf 3326251) (lf 2214830101) (lf 2214830101)) (node (lf 8120606745) (lf 139650057355316) (lf 8120606745) (lf 8120606745)) (lf 6107586627) (lf 15638257893)) (node (node (lf 2886000675) (lf 3514795) (lf 2886000675) (lf 2886000675)) (node (lf 4362592315) (lf 138555109113976) (lf 4362592315) (lf 4362592315)) (lf 16711885013) (lf 7584211023))) (node (node (node (lf 1302663) (lf 208915598639164) (lf 1302663) (lf 1302663)) (node (lf 4094009387) (lf 15301910628) (lf 4094009387) (lf 4094009387)) (lf 12027664488512300269574) (lf 69825364418591)) (node (node (lf 963857191877664902) (lf 3482023) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 3557187619) (lf 15435874321) (lf 3557187619) (lf 3557187619)) (lf 14832738501) (lf 55531981545509)) (node (node (lf 8117414157133615939732) (lf 3473723) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 103916399583387) (lf 125357211287616) (lf 103916399583387) (lf 103916399583387)) (lf 14564368581) (lf 16712016041)) (node (node (lf 88255274378863047984037892) (lf 3506539) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200686117039) (lf 12765570287405265141786) (lf 132507192058031))))) (node (node (node (node (node (lf 548883) (lf 1144046262788341966) (lf 548883) (lf 548883)) (node (lf 99517413531813) (lf 3441009) (lf 99517413531813) (lf 99517413531813)) (lf 1144019871287689390) (lf 999920078253801626)) (node (node (lf 1695919) (lf 17249050845) (lf 1695919) (lf 1695919)) (node (lf 4094009381) (lf 16643981317) (lf 4094009381) (lf 4094009381)) (lf 14430101703) (lf 140202833862875)) (node (node (lf 2214797335) (lf 3244301) (lf 2214797335) (lf 2214797335)) (node (lf 3959840803) (lf 16644186232) (lf 3959840803) (lf 3959840803)) (lf 5436465227) (lf 13134568226422340206660)) (node (node (lf 6375612447) (lf 3547567) (lf 6375612447) (lf 6375612447)) (node (lf 855787295844155546) (lf 139650862661696) (lf 855787295844155546) (lf 855787295844155546)) (lf 14295802005) (lf 7315677259))) (node (node (node (lf 565253) (lf 132507192107217) (lf 565253) (lf 565253)) (node (lf 96218610196643) (lf 3539321) (lf 96218610196643) (lf 96218610196643)) (lf 141300197744817) (lf 68725987057749)) (node (node (lf 3422740499) (lf 140203773386943) (lf 3422740499) (lf 3422740499)) (node (lf 3288719403) (lf 12483354682) (lf 3288719403) (lf 3288719403)) (lf 14564335813) (lf 9371954918370892693662)) (node (node (lf 32437673631771) (lf 3227925) (lf 32437673631771) (lf 32437673631771)) (node (lf 103366241058964) (lf 136349643374616) (lf 103366241058964) (lf 103366241058964)) (lf 16040714443) (lf 108202919607636519910162470)) (node (node (lf 14966841503) (lf 3178833) (lf 14966841503) (lf 14966841503)) (node (lf 68723570810925) (lf 138552827412566) (lf 68723570810925) (lf 68723570810925)) (lf 118761685827734) (lf 7315693645))) (node (node (node (lf 237585) (lf 9445818463007429755056) (lf 237585) (lf 237585)) (node (lf 128104984289447) (lf 3539327) (lf 128104984289447) (lf 128104984289447)) (lf 6644342851) (lf 123709890928845)) (node (node (lf 83418980732527781374738436) (lf 141304224751857) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040452267) (lf 16107233392) (lf 16040452267) (lf 16040452267)) (lf 6107553867) (lf 123710025212065)) (node (node (lf 120407194820755) (lf 3522851) (lf 120407194820755) (lf 120407194820755)) (node (lf 532521) (lf 102266661453876) (lf 532521) (lf 532521)) (lf 16174948557) (lf 66528037642343)) (node (node (lf 123708011454621) (lf 3440987) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557138589) (lf 131956697071716) (lf 106115557138589) (lf 106115557138589)) (lf 136903762043093) (lf 139104127590605))) (node (node (node (lf 1679533) (lf 2039929) (lf 1679533) (lf 1679533)) (node (lf 10994520702001000833058) (lf 12885426181) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13758931139) (lf 53332690001999)) (node (node (lf 2080563219) (lf 3162371) (lf 2080563219) (lf 2080563219)) (node (lf 132503030849705) (lf 12886089792) (lf 132503030849705) (lf 132503030849705)) (lf 7315529805) (lf 827491)) (node (node (lf 85837127663781805736280084) (lf 3309873) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 34638710399027) (lf 123157785346106) (lf 34638710399027) (lf 34638710399027)) (lf 51132995624981) (lf 16712016103)) (node (node (lf 11476967587) (lf 3506533) (lf 11476967587) (lf 11476967587)) (lf 69823350956063) (lf 136904298930329) (lf 69826572574799)))) (node (node (node (node (lf 1335429) (lf 1144045712428351662) (lf 1335429) (lf 1335429)) (node (lf 8412490009117514285188) (lf 3391859) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1581121) (lf 122060489179290)) (node (node (lf 401425) (lf 16980353213) (lf 401425) (lf 401425)) (node (lf 11879686315) (lf 17046683653) (lf 11879686315) (lf 11879686315)) (lf 127008023044291) (lf 123710025162911)) (node (node (lf 119307280507029) (lf 3162383) (lf 119307280507029) (lf 119307280507029)) (node (lf 3557187621) (lf 17046839422) (lf 3557187621) (lf 3557187621)) (lf 5302214727) (lf 13134568226422339960868)) (node (node (lf 4228112407) (lf 3293509) (lf 4228112407) (lf 4228112407)) (node (lf 35738222026805) (lf 125358553464916) (lf 35738222026805) (lf 35738222026805)) (lf 52232641470535) (lf 7449894955))) (node (node (node (lf 1613957) (lf 141303419363505) (lf 1613957) (lf 1613957)) (node (lf 783718705347707014) (lf 3391869) (lf 783718705347707014) (lf 783718705347707014)) (lf 141300197728417) (lf 68725718556749)) (node (node (lf 10134659219) (lf 1153061708313116862) (lf 10134659219) (lf 10134659219)) (node (lf 3154468903) (lf 14228185172) (lf 3154468903) (lf 3154468903)) (lf 15637979273) (lf 53332690051105)) (node (node (lf 50031738724379) (lf 3375385) (lf 50031738724379) (lf 50031738724379)) (node (lf 516135) (lf 102265856147496) (lf 516135) (lf 516135)) (lf 8781650092566125297862) (lf 131407277777095)) (node (node (lf 53330676293663) (lf 3375445) (lf 53330676293663) (lf 53330676293663)) (node (lf 95509714830349899919687708) (lf 126458467762266) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 53332287348821) (lf 68727060930661))) (node (node (node (lf 368669) (lf 203416228479026) (lf 368669) (lf 368669)) (node (lf 792726454291169416) (lf 1106053) (lf 792726454291169416) (lf 792726454291169416)) (lf 5570650179) (lf 139103053717709)) (node (node (lf 99516339658901) (lf 141304224686273) (lf 99516339658901) (lf 99516339658901)) (node (lf 8781505959783715651750) (lf 16912539772) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410282221763) (lf 141302345474265)) (node (node (lf 981871590655615122) (lf 3309861) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 991273) (lf 119858847760436) (lf 991273) (lf 991273)) (lf 5839167571) (lf 62129454227497)) (node (node (lf 8265006124671624773776) (lf 3277151) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 139100905971885) (lf 131956831289446) (lf 139100905971885) (lf 139100905971885)) (lf 123709622509721) (lf 1080994217999302828))) (node (node (node (lf 647185) (lf 17249018073) (lf 647185) (lf 647185)) (node (lf 102816082649251) (lf 14362001413) (lf 102816082649251) (lf 102816082649251)) (lf 14295867589) (lf 69825498701855)) (node (node (lf 84023517438318590189256710) (lf 3227907) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132504104607917) (lf 14362484822) (lf 132504104607917) (lf 132504104607917)) (lf 14027432139) (lf 6913024067)) (node (node (lf 14832345243) (lf 3424565) (lf 14832345243) (lf 14832345243)) (node (lf 34638576115755) (lf 136351925076026) (lf 34638576115755) (lf 34638576115755)) (lf 12544200349672429731908) (lf 132506789388457)) (node (node (lf 55528088969251) (lf 3457383) (lf 55528088969251) (lf 55528088969251)) (lf 69823216705583) (lf 51133398278219) (lf 7449927727)))) (node (node (node (node (lf 1597575) (lf 62129722695761) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 3539315) (lf 1368103) (lf 1368103)) (lf 4362592305) (lf 68725987057755)) (node (node (lf 1450129) (lf 210015244632158) (lf 1450129) (lf 1450129)) (node (lf 11879686309) (lf 1187975) (lf 11879686309) (lf 11879686309)) (lf 15637995717) (lf 140202699612375)) (node (node (lf 119307817394325) (lf 3293455) (lf 119307817394325) (lf 119307817394325)) (node (lf 4094074917) (lf 105563317338136) (lf 4094074917) (lf 4094074917)) (lf 7449731143) (lf 15906676933)) (node (node (lf 10805829783) (lf 3227975) (lf 10805829783) (lf 10805829783)) (node (lf 33539064504365) (lf 138552693194836) (lf 33539064504365) (lf 33539064504365)) (lf 12617996333166656897046) (lf 1630363545496010794))) (node (node (node (lf 581639) (lf 141303419314385) (lf 581639) (lf 581639)) (node (lf 26940786663461) (lf 3506557) (lf 26940786663461) (lf 26940786663461)) (lf 1153027620231151776) (lf 123709890977997)) (node (node (lf 1220629) (lf 141304359002337) (lf 1220629) (lf 1220629)) (node (lf 7449468967) (lf 14630838362) (lf 7449468967) (lf 7449468967)) (lf 1044953874766020804) (lf 53332555800657)) (node (node (lf 10404224882845128286226) (lf 3244315) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4228276247) (lf 119858042454056) (lf 4228276247) (lf 4228276247)) (lf 12396644407632502292496) (lf 130857454854310)) (node (node (lf 87045020344130017658339344) (lf 3490133) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115557187741) (lf 139652607492186) (lf 106115557187741) (lf 106115557187741)) (lf 53332287348761) (lf 68727060930605))) (node (node (node (lf 1286289) (lf 2039989) (lf 1286289) (lf 1286289)) (node (lf 1044931881915957384) (lf 10200743941) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 13624729795) (lf 9298167940976811278492)) (node (node (lf 7822122132367603810436) (lf 141303956119745) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62125695672361) (lf 10201735192) (lf 62125695672361) (lf 62125695672361)) (lf 119860593516738) (lf 141302345375905)) (node (node (lf 1946378261) (lf 3195179) (lf 1946378261) (lf 1946378261)) (node (lf 8120705077) (lf 131953475846196) (lf 8120705077) (lf 8120705077)) (lf 6107619411) (lf 13282196226605860028456)) (node (node (lf 2885984291) (lf 3408225) (lf 2885984291) (lf 2885984291)) (node (lf 9298010295745849426076) (lf 136355548954736) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 15101272277) (lf 1957999))) (node (node (node (lf 1302673) (lf 2072701) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 15033171973) (lf 1417261) (lf 1417261)) (lf 1630279) (lf 69825364451407)) (node (node (lf 118208171532435) (lf 3350935) (lf 118208171532435) (lf 118208171532435)) (node (lf 8855301943827497287824) (lf 15033573472) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 14027432133) (lf 1876069)) (node (node (lf 12684861589) (lf 3359035) (lf 12684861589) (lf 12684861589)) (node (lf 11584825526706189451290) (lf 117660629778496) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 12544200349672429617172) (lf 16712081641)) (node (node (lf 55528894308389) (lf 3391851) (lf 55528894308389) (lf 55528894308389)) (lf 106115691405487) (lf 12765570287955625000986) (lf 69826438291503)))) (node (node (node (node (lf 873787397950718084) (lf 13577312605488242360368) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628003266595) (lf 3424633) (lf 56628003266595) (lf 56628003266595)) (lf 106115691421873) (lf 51133398294557)) (node (node (lf 1812111379) (lf 1720444884026638398) (lf 1812111379) (lf 1812111379)) (node (lf 15906218149) (lf 11275395112) (lf 15906218149) (lf 15906218149)) (lf 14027382921) (lf 140202699579599)) (node (node (lf 972861642219094152) (lf 3490067) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 103915996881045) (lf 123155503644696) (lf 103915996881045) (lf 103915996881045)) (lf 14966989007) (lf 61029942616135)) (node (node (lf 12819095707) (lf 3195211) (lf 12819095707) (lf 12819095707)) (node (lf 68723570860061) (lf 125358687682646) (lf 68723570860061) (lf 68723570860061)) (lf 122610110881991) (lf 7584194661))) (node (node (node (lf 1630343) (lf 9445818464107210014896) (lf 1630343) (lf 1630343)) (node (lf 97318121824421) (lf 3408255) (lf 97318121824421) (lf 97318121824421)) (lf 1597507) (lf 139103053766869)) (node (node (lf 46731190542357) (lf 141304358969537) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819243183) (lf 15301927012) (lf 12819243183) (lf 12819243183)) (lf 1044953874766020744) (lf 12986944728738332016672)) (node (node (lf 102814874558611) (lf 3178785) (lf 102814874558611) (lf 102814874558611)) (node (lf 532533) (lf 131952670539816) (lf 532533) (lf 532533)) (lf 15101206735) (lf 1908841)) (node (node (lf 123705863954585) (lf 3473751) (lf 123705863954585) (lf 123705863954585)) (node (lf 139100906021045) (lf 136354475212896) (lf 139100906021045) (lf 139100906021045)) (lf 66526426865689) (lf 132507057823949))) (node (node (node (lf 1417349) (lf 1876181) (lf 1417349) (lf 1417349)) (node (lf 32438747488291) (lf 12080021509) (lf 32438747488291) (lf 32438747488291)) (lf 55531042021443) (lf 53332690034775)) (node (node (lf 47830433718291) (lf 9482770506747171569856) (lf 47830433718291) (lf 47830433718291)) (node (lf 97318524526761) (lf 12080783412) (lf 97318524526761) (lf 97318524526761)) (lf 6241755211) (lf 9445746397716005126304)) (node (node (lf 4093911069) (lf 3375405) (lf 4093911069) (lf 4093911069)) (node (lf 8120705065) (lf 105565599039546) (lf 8120705065) (lf 8120705065)) (lf 6107586579) (lf 128108608659625)) (node (node (lf 3422904355) (lf 3375461) (lf 3422904355) (lf 3422904355)) (node (lf 35738356244511) (lf 139654620758136) (lf 35738356244511) (lf 35738356244511)) (lf 14564368537) (lf 7584210991))) (node (node (node (lf 1433735) (lf 1711436585126035516) (lf 1433735) (lf 1433735)) (node (lf 7315234859) (lf 15435874309) (lf 7315234859) (lf 7315234859)) (lf 12027736546106338197510) (lf 105784551419033653416149022)) (node (node (lf 963857191810515078) (lf 3514795) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3557187603) (lf 15436226662) (lf 3557187603) (lf 3557187603)) (lf 15906480325) (lf 59930430971973)) (node (node (lf 1302559) (lf 3506491) (lf 1302559) (lf 1302559)) (node (lf 105015911211163) (lf 126456722931776) (lf 105015911211163) (lf 105015911211163)) (lf 14564368533) (lf 9150666052579048063144)) (node (node (lf 95119098552483) (lf 3539307) (lf 95119098552483) (lf 95119098552483)) (lf 140200686117023) (lf 122610379350171) (lf 140203907735759))))) (node (node (node (node (node (lf 548899) (lf 1144046262788341934) (lf 548899) (lf 548899)) (node (lf 125905692598437) (lf 3457393) (lf 125905692598437) (lf 125905692598437)) (lf 1144019871287689374) (lf 122060556427418)) (node (node (lf 927837191354318982) (lf 141304224653533) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315234853) (lf 16644087928) (lf 7315234853) (lf 7315234853)) (lf 15503843527) (lf 123710025195679)) (node (node (lf 2214797333) (lf 3260685) (lf 2214797333) (lf 2214797333)) (node (lf 3959840787) (lf 16912449553) (lf 3959840787) (lf 3959840787)) (lf 5436465223) (lf 13134568226422340206628)) (node (node (lf 2080595991) (lf 3178821) (lf 2080595991) (lf 2080595991)) (node (lf 103366643761306) (lf 117661971955796) (lf 103366643761306) (lf 103366643761306)) (lf 990910679573102740) (lf 7315677227))) (node (node (node (lf 1122437) (lf 141303419363561) (lf 1122437) (lf 1122437)) (node (lf 127004935774371) (lf 3187075) (lf 127004935774371) (lf 127004935774371)) (lf 141300197744801) (lf 53332555767837)) (node (node (lf 3422773267) (lf 140754603065566) (lf 3422773267) (lf 3422773267)) (node (lf 3288719399) (lf 12885426183) (lf 3288719399) (lf 3288719399)) (lf 15638077637) (lf 9371950412022486253726)) (node (node (lf 50029859676187) (lf 3277077) (lf 50029859676187) (lf 50029859676187)) (node (lf 516147) (lf 138548666662936) (lf 516147) (lf 516147)) (lf 14966972615) (lf 13208337187768711561254)) (node (node (lf 8191210140627843104918) (lf 3211601) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570810909) (lf 139652339056726) (lf 68723570810909) (lf 68723570810909)) (lf 999917878962077846) (lf 7315693613))) (node (node (node (lf 368657) (lf 811091) (lf 368657) (lf 368657)) (node (lf 128104447402121) (lf 57349) (lf 128104447402121) (lf 128104447402121)) (lf 5033746499) (lf 123709890928797)) (node (node (lf 86321931657363) (lf 141304224751841) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226791) (lf 16643981319) (lf 12819226791) (lf 12819226791)) (lf 6107521091) (lf 141302345490649)) (node (node (lf 120409073901723) (lf 3178789) (lf 120409073901723) (lf 120409073901723)) (node (lf 532505) (lf 105565196386356) (lf 532505) (lf 532505)) (lf 132506252353741) (lf 62129454243881)) (node (node (lf 123708011454617) (lf 3490139) (lf 123708011454617) (lf 123708011454617)) (node (lf 139101174472885) (lf 136354743648356) (lf 139101174472885) (lf 139101174472885)) (lf 119311441764505) (lf 139104127590573))) (node (node (node (lf 918828892453732484) (lf 8121032793) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 96218878664867) (lf 12885991488) (lf 96218878664867) (lf 96218878664867)) (lf 14295802051) (lf 69825498701911)) (node (node (lf 47830836371475) (lf 3187075) (lf 47830836371475) (lf 47830836371475)) (node (lf 132504104607919) (lf 14227767313) (lf 132504104607919) (lf 132504104607919)) (lf 6241755205) (lf 6778806339)) (node (node (lf 10805813403) (lf 3326257) (lf 10805813403) (lf 10805813403)) (node (lf 34638710399019) (lf 125356808634426) (lf 34638710399019) (lf 34638710399019)) (lf 46734814781461) (lf 136904835915945)) (node (node (lf 11476983971) (lf 3359079) (lf 11476983971) (lf 11476983971)) (lf 4228341807) (lf 16711884953) (lf 69826572574767)))) (node (node (node (node (lf 1597573) (lf 1974385) (lf 1597573) (lf 1597573)) (node (lf 8412526037914533249156) (lf 3424627) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 4362592317) (lf 1810525)) (node (node (lf 663569) (lf 139104127525053) (lf 663569) (lf 663569)) (node (lf 11611234469) (lf 17046741118) (lf 11611234469) (lf 11611234469)) (lf 127008023109831) (lf 140202833862863)) (node (node (lf 119307817394327) (lf 3211535) (lf 119307817394327) (lf 119307817394327)) (node (lf 33538661834789) (lf 92369177608216) (lf 33538661834789) (lf 33538661834789)) (lf 6375989323) (lf 15906709733)) (node (node (lf 6375596055) (lf 3342661) (lf 6375596055) (lf 6375596055)) (node (lf 35738222026797) (lf 126458065109076) (lf 35738222026797) (lf 35738222026797)) (lf 52232641372183) (lf 1630363545496207434))) (node (node (node (lf 1105927) (lf 141303419347177) (lf 1105927) (lf 1105927)) (node (lf 1035923583082487942) (lf 3416479) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 141300197630113) (lf 68725718556701)) (node (node (lf 10403094675) (lf 140203706269886) (lf 10403094675) (lf 10403094675)) (node (lf 4228243499) (lf 14362001415) (lf 4228243499) (lf 4228243499)) (lf 15638143185) (lf 53332690018385)) (node (node (lf 32437673615379) (lf 3408153) (lf 32437673615379) (lf 32437673615379)) (node (lf 516119) (lf 105564391079976) (lf 516119) (lf 516119)) (lf 1712209) (lf 131407277777063)) (node (node (lf 53328528777241) (lf 3391829) (lf 53328528777241) (lf 53328528777241)) (node (lf 95509714830349899516968988) (lf 131956025983066) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 66526426882133) (lf 62129722662989))) (node (node (node (lf 630813) (lf 2072825) (lf 630813) (lf 630813)) (node (lf 1044931881915957412) (lf 1187845) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 6644392003) (lf 9298167940976811344076)) (node (node (lf 117108525703317) (lf 141304224555201) (lf 117108525703317) (lf 117108525703317)) (node (lf 1450033) (lf 17046683655) (lf 1450033) (lf 1450033)) (lf 120410416439491) (lf 123709890961569)) (node (node (lf 981886983952629915) (lf 3326245) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 991257) (lf 123157382692916) (lf 991257) (lf 991257)) (lf 6107603027) (lf 66527500738601)) (node (node (lf 8265006124671624741008) (lf 3318163) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 7084401006900703232156) (lf 136354877866086) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 16711885015) (lf 1135039063399170220))) (node (node (node (lf 253959) (lf 16712016089) (lf 253959) (lf 253959)) (node (lf 95669055742114) (lf 14362386518) (lf 95669055742114) (lf 95669055742114)) (lf 15369609413) (lf 52232909938767)) (node (node (lf 87421443301523) (lf 3260675) (lf 87421443301523) (lf 87421443301523)) (node (lf 132504104607913) (lf 14630469649) (lf 132504104607913) (lf 132504104607913)) (lf 13758980293) (lf 6913024035)) (node (node (lf 10805813397) (lf 3359031) (lf 10805813397) (lf 10805813397)) (node (lf 34638576115739) (lf 138550948364346) (lf 34638576115739) (lf 34638576115739)) (lf 12544200349672429731860) (lf 16712016101)) (node (node (lf 55528357404707) (lf 3506535) (lf 55528357404707) (lf 55528357404707)) (lf 69823216705567) (lf 51133398278171) (lf 8523735119)))) (node (node (node (node (lf 1335443) (lf 13577312605488510992464) (lf 1335443) (lf 1335443)) (node (lf 56627600613411) (lf 3252619) (lf 56627600613411) (lf 56627600613411)) (lf 4362592289) (lf 53332555816989)) (node (node (lf 1712273) (lf 210015244632126) (lf 1712273) (lf 1712273)) (node (lf 12685025453) (lf 10200743943) (lf 12685025453) (lf 12685025453)) (lf 13356277897) (lf 122610245099679)) (node (node (lf 720660063086346376) (lf 3326223) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4094074901) (lf 116558433779736) (lf 4094074901) (lf 4094074901)) (lf 7449862223) (lf 1062977070777794724)) (node (node (lf 12819112095) (lf 3293511) (lf 12819112095) (lf 12819112095)) (node (lf 33539064504349) (lf 139652204838996) (lf 33539064504349) (lf 33539064504349)) (lf 12617969311018801217558) (lf 1630362445313294378))) (node (node (node (lf 1122439) (lf 141303419314353) (lf 1122439) (lf 1122439)) (node (lf 2751782949) (lf 3539325) (lf 2751782949) (lf 2751782949)) (lf 9445602264933595480224) (lf 139103322218715)) (node (node (lf 46730922074131) (lf 141304359002305) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449600047) (lf 15033171975) (lf 7449600047) (lf 7449600047)) (lf 972891882010476680) (lf 12986944728738600517712)) (node (node (lf 10404368998033204142098) (lf 3277083) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3422871575) (lf 123156577386536) (lf 3422871575) (lf 3422871575)) (lf 12396716465226540220432) (lf 1071984270166769830)) (node (node (lf 87046201075363972919820304) (lf 3359063) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 139101174472891) (lf 125359358771296) (lf 139101174472891) (lf 139101174472891)) (lf 66526426882073) (lf 68726792429645))) (node (node (node (lf 1417361) (lf 2072805) (lf 1417361) (lf 1417361)) (node (lf 1044931881915941000) (lf 10201636888) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 111063963566275) (lf 9298154428528259072156)) (node (node (lf 7822230220957683957892) (lf 141303419248833) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62126769446957) (lf 11274616849) (lf 62126769446957) (lf 62126769446957)) (lf 1679437) (lf 9445746397716005191888)) (node (node (lf 4093878299) (lf 3244331) (lf 4093878299) (lf 4093878299)) (node (lf 3557105689) (lf 136351522422836) (lf 3557105689) (lf 3557105689)) (lf 5839151171) (lf 132506789404901)) (node (node (lf 3422855203) (lf 3440993) (lf 3422855203) (lf 3422855203)) (node (lf 9298023808193998979228) (lf 138554572243056) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 136904298930389) (lf 7584211047))) (node (node (node (lf 1433745) (lf 208915598770268) (lf 1433745) (lf 1433745)) (node (lf 3288703019) (lf 15033475168) (lf 3288703019) (lf 3288703019)) (lf 56630687883331) (lf 69825364451359)) (node (node (lf 711652314142883974) (lf 3416479) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 434227) (lf 15301640209) (lf 434227) (lf 434227)) (lf 14832771277) (lf 59930162520133)) (node (node (lf 14832345237) (lf 3391803) (lf 14832345237) (lf 14832345237)) (node (lf 11584834533905444192282) (lf 119859653066816) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 121510599237829) (lf 136905372803241)) (node (node (lf 55528894341157) (lf 3441003) (lf 55528894341157) (lf 55528894341157)) (lf 106115691405471) (lf 12765570287955624935450) (lf 140203907735783)))) (node (node (node (node (lf 1089541) (lf 13577312604388730732592) (lf 1089541) (lf 1089541)) (node (lf 6912532515) (lf 3449251) (lf 6912532515) (lf 6912532515)) (lf 106115691421857) (lf 68725718605901)) (node (node (lf 3422724115) (lf 141304358887647) (lf 3422724115) (lf 3422724115)) (node (lf 15906349229) (lf 12080021511) (lf 15906349229) (lf 15906349229)) (lf 15638143175) (lf 140202699579551)) (node (node (lf 972865490711134344) (lf 3522835) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12685058213) (lf 125354526933016) (lf 12685058213) (lf 12685058213)) (lf 16040730831) (lf 61029942616103)) (node (node (lf 14966579355) (lf 3244363) (lf 14966579355) (lf 14966579355)) (node (lf 68723839311925) (lf 126458199326806) (lf 68723839311925) (lf 68723839311925)) (lf 122609976533143) (lf 8389533805))) (node (node (node (lf 1122313) (lf 8892402629997261095088) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 3441023) (lf 92919941079177) (lf 92919941079177)) (lf 4765294659) (lf 121510733455517)) (node (node (lf 46732801155093) (lf 141304358904033) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040468655) (lf 15435874311) (lf 16040468655) (lf 16040468655)) (lf 1044953874766004360) (lf 12986944727638820388896)) (node (node (lf 120407060603027) (lf 3211553) (lf 120407060603027) (lf 120407060603027)) (node (lf 434217) (lf 136350717116456) (lf 434217) (lf 434217)) (lf 16174948559) (lf 62129454243941)) (node (node (lf 123708011454623) (lf 3490135) (lf 123708011454623) (lf 123708011454623)) (node (lf 139100906021037) (lf 138553498501216) (lf 139100906021037) (lf 139100906021037)) (lf 66526963769369) (lf 132507057823917))) (node (node (node (lf 1679493) (lf 1876149) (lf 1679493) (lf 1679493)) (node (lf 3154468899) (lf 12080685108) (lf 3154468899) (lf 3154468899)) (lf 55531042086981) (lf 53332690034767)) (node (node (lf 2080579607) (lf 9482770506746634698944) (lf 2080579607) (lf 2080579607)) (node (lf 106114751783085) (lf 12482723857) (lf 106114751783085) (lf 106114751783085)) (lf 7315497035) (lf 9445746397715736690848)) (node (node (lf 4093878293) (lf 3178801) (lf 4093878293) (lf 4093878293)) (node (lf 8120705049) (lf 116560715481146) (lf 8120705049) (lf 8120705049)) (lf 1744981) (lf 136905372803303)) (node (node (lf 6644129827) (lf 3391845) (lf 6644129827) (lf 6644129827)) (node (lf 69823350956091) (lf 139654889193596) (lf 69823350956091) (lf 69823350956091)) (lf 136903762026649) (lf 69826572574823))) (node (node (node (lf 1695879) (lf 1711436585126035516) (lf 1695879) (lf 1695879)) (node (lf 3288703013) (lf 15436128358) (lf 3288703013) (lf 3288703013)) (lf 13893165251) (lf 105785658228184424395685918)) (node (node (lf 1253401) (lf 3383707) (lf 1253401) (lf 1253401)) (node (lf 483379) (lf 16107044881) (lf 483379) (lf 483379)) (lf 15906611405) (lf 59930430971941)) (node (node (lf 2214846491) (lf 3522875) (lf 2214846491) (lf 2214846491)) (node (lf 855787295844155546) (lf 131954281152576) (lf 855787295844155546) (lf 855787295844155546)) (lf 14832804037) (lf 7449976931)) (node (node (lf 99517145063587) (lf 3285391) (lf 99517145063587) (lf 99517145063587)) (lf 140200551866543) (lf 121510733373595) (lf 140203907735727))))))
set_option maxRecDepth 524288 in
private def p2476674 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x369622c84b89b4715e442785e10cb1368612d82630bea17cc0968133098e130c60d499b944e266a1e9c45309de11ca1e8c3d300c20f426cfc87b145623fc51c8c0a9b3b0c6c1c5843a9a2b151c68a4ca9879632a26cdc7fb1b3308ac39a4d97914e22ac1fe8c509ab3123c6ac4d9589fe019c32587d09b27173c2f08b9a9b2313ec2394d8f8ff6210a6c6cb9d0e7e2e7a6c5c05700b2025c3e888449b13183430185a90162190c0a54d87832a068421b4c258c8630926c2c5250a32210a6c1c7fd1b0314fc4214d7f838e047a6bec5e30dbd35ee24387329af3171c2d24c5b8ff6316a6bbc7610e6935d617784329ae730ec4344d7184aa0afc39a4d6f8b5e336a6b6c2c904a935ae42282bf107535a647b89d50d71359e47b8d65943621a26b1c1ff1ac308941294d5f947e357667688689ab7121c6acc7f90e65355e020811e9aa3197435c4d4f87d6341a6a5cca31435348e020811c99a70f8444b45df950a352c2ef48fd93ba1f7c47f8a391139177e2ef885514ba1dec19f8a588bbf348c52a887310a6215442785ab0bca29a452e8a8914ea177c6698a808bbf348c52a85d314da16ac2f28a7511fa29946a8838b07322984197833f0bbe296454682ef07f210ca6a5ca851a9e0cf453288d5119222f44698a7515122a345408d5714da352c6694d579a46295406d85d310a2214c19785a314f229a432d87ad0c4a22646aacd5310ed23f61cf88fc9aa732745154d518b5a23f26a7ca8510aa29726a6c73d0ede1d9469c4cd390a2214c6698a7914d226c43d6862517f5352e2d6885314d135263338d4787c222626a2cd071a87322c2c84d41943e26ea69fc20904a530b661685909a7b28ec4db45df8bbe17945348a7519b6309c6834d3b98da277269cca7d192229e269bc3931a6b1e7c43c4d3387b23202285c5090a1534c624485a89a47348c1a78a8499a300940108cd09a5f0bbc21849d193a223d603988f5122d34b61ec8d069a570e641b94d298aaa19742fa4d2791fe28e4692c7d91129348e42a834114b934864d78a2f13a9347e0a483889a3b1ef40334d1b858a0e0268cc7f31129345e64e89dc992300940118c908f831f044224d158f7a211267ac7c119e923f631288fd19b5344e5fc89b09a231f7c687c6e30e41343637187269a171bac3914d098dc61f7c39f87229a0f199c44c4d058d3a340e40088a69a0312243994cff912a33f664e89d2936b0b1c04348fd936a21ec47e8a34984f309c51c4cfb8cd61af4285c50b112925ae517896a99f31a042d14cf7945e277a67ac7c300cd33ce644889699e31f7c44b4cef8fd21caa676c8f9143924c6513893099d712242d24ce98d3a021a673c7ef112d24ce514893299cb1eb439f8c6a99c7199c670c7e9112914562c885151129337e177843899bb0ef41c14cdb804a008466cc54d0ae1335e1c9887a8f8f1f1c0334cd589021692669c0250042214c4278a69151233463128574999f23fc51c8894999b1dec6564ccb8cb62252664c52109a1331e43d8cc59436330e5178a2c98f700940108c7a9983196c44c4cbf87f2303265ec8f713d132ee2a486de9973170434585a2996f17242d14cb58d2e16a2659c2ef087532c647f8a39112d32be3198606995b173c4394cab85de0952634ca3f18d223e45074ca98792019a653c8fd136932962b889e393c628244d94ca3945e26ba650c209049d327e50c8c9d947628e264dc7ad14f132663908c9798da286264aca1d143e2812649c6950b513246371870892eb23fc4ba4c8f891231e2646c4790b22145c3904c8b9376322650f8a3e990f122439c4995942e2652642c8ff1416320e375884c99031fa444b4c7f8aaa19bc23c859098fb11d43904c7b8a9e15c263cc5c30b4931de3ad873898eb1fdc4214c739186172434586de98e30f1c21d4c6f8eca1ce2636ca3b13cd31ae371870698d3153c4264c67854a0992632c44109b613242318c639336289c4c34c518a523142630c8030a52021a62fc6e50f3a1e4262ec2270ece1ce262dc7f9010d316637287a30f1d315e5158c55947627ca629c52518a30b2c0434c4f9172229a626c1410292051c626801d04d609b403384cb010d31360a08147099a133c0338269010d312e3728798989313cc1498066988f08540f44c458fae2ee2621c2690709310620083ff010d30fe3fe8c3d9166229a61dc9df145e286a61cc0eb01d230d261bca0913d930d610f822117ff2ffc0044c3388021a7c4574c318292181a617c4750a5923ee47d89e2985b309c4db4c2b8a56180a614c69b0d32021a613c8ff1359306600481f7183130963208066984717442d24c21921e307e02988eb91d6240a60ec7d70e45239647280089837002460cc05311ca289c480496f947625ba60bc74b0e0d3046608890c982b26dc47f8a1910d1304e4cd8c11944e2692607c8f5135530361d8838298170fac44b4c098f5a301e1cf8878980b12242d04c0388fe3006267845697ff01cc4748a29121d2ff6487807297f721dc5fcc8f914612fde434874517eb0d245bf4bf38e8a21a25f8cb530e8a2d525f7cb8f0e8a2e425f6c34317d70d245a34be997d22f1c5e7873f17a92fa65f48bc30e8a2f125f4c7410e962f325f3cb9d0b662eda5f1cbe317ca2e1c2d98b8a97cb16e42d78b9a97c72e4c5d185ad17792f860a5800b00cd) (ReplayFast.packedGroup 6 0x28fc50f89bb0b2239241ac8adc9d171dbc73e4e899cfa1d6c3b58afd0fbe2c02743c0b5024138ce04b80910e7a1d1471984bc9d0b11d42c84e8394822074740ca09140d39fe46386de9cfb11c404b8091097d39ee4348d4b0ad9388e46586de9b6f0f7c44b4da99b52388c6db4e798f3a39de3728706922324440394e758d8e21a26d5c34f1b55388e6d4805500b2388c32b85d91c31388e36683431c462b726d4c05500b236a43284e1b812e025439e8e1a9ce733f435c49d993b6276247bc8f7145a38f2738cc570f2139be24184569cdb1eb43824e6b803205246f34e698f3e206205ece69160a214c05e4e699c3223e405e80930122399e06885dd0241392604980910b5616dc7248ad49ccb0e6443d4e639182398670f8b049cbf0d245824e5d91ee28b443b4e5b9a7a274a72cc7751085395e4298b049cab1eb43634e5398da28aa728c8171c9f28e4726ca3b1401349e43b8d271455392e049809106860d3c56e8ad50b8e392606881209c8f354c43d4e4590ee390e6a988949c83349447fca3911fe38fe5158e3d8f3e21da71dc6b910f638be66189d49c4b1f5c37587209beb11d46fa4e05943223fc4f38db88827104c35c4dc983ea31aa05ec05900aa02f46e4868b0d2a19426e4ce05017a2ba432d8e2515ea38bc6e48b009c7307d43844e2b8b7221a26e4cb0d1b9222543ea87e915fa1d8404b80951086221c41f4dc9947223fc50c8e2b0b7221a439e8e3915f21d0457e84891b9138e604b80950f7621144668e1e9c5f389405e8af51c0a2c34574865b1c5d38de3cd87049c67122457e4e2f9c5e2bf47198b050b7212246e48e359a4e28626e4c097012221a439e834f1b9212f2719ce2f15fa38c604b809109121d942e784bc9c5f1f7c44a8a3911fe28647158e2d8b722fca708c5bb1c2138967028e251c57213c5824cbd843621343918cbd141925c650f89709c5328fc713ca1f13d5389647c86c31c0a388e04a8093069231c45724e05817a016402a86590d02195a05ec0bd1c0938861c68372941723fc505884c9ad326e45178a0c935f35a44d74e1f86922b9270ec459096d386e42188450fee1eec57e874115f138167028b051c1b383470bce171c330d3c56a4dff9bfe286270bc0930122047a702caed15d202447068093023e2b542d8854d0cb6183c42a8e04985b30b46f64e1581c606cc2ca8e13936e23fc4e986b89c0716b42a68e029c2306cc35c4e0f81fa02b40904e0d8126024403a8a951c1a048407d4e0d80ea2a5405680fc9c1734f450c4e0988ea12da703c5b10a9a37ba702cadd1c0702fc6f68e01935a37fe07188ff136e16526fec2d9103137ee3ea8dde9bf31f5441f4df78a9a15b26fac7d50e4137ce68b87069be31f544534def81c616526f6c54d0add240602984c91336240202bc73d0e961d0402b4deb9ae61c1a6f4c34f1609379e268860c9bcb13443054de38fd21c826f0c7d91bbf199c44a4ddd8a9a18942b78d1310fd376e5fc8dc49bb308d440c4bf997f227826ebc74110d1375639e88689ba71fa43914dd18aae23926e7c65b0c0537363d1887e9b97189443b4dc98ba22b526e3c6e50f4a117c382405795fa015c5804dc58f4621e26e1c2ff10993706372879d0e961c12474ca2911d131d624484b8984330840394057812e025402c80570fee31d43e8883e9b7f08541264dbd8f321e4426f84c89b771de44224cd9817e33626dcc21b0e4531d604b8095116631d26dac7690e6536ce4808052817b02f442d8add109e36c61a18b049b5f1f6458040bd817a2ba46d4c86115ba214c58285dd1b6502f605e8a4f90a22c1442f88f986862b72363cbfb143902f605e8af51612189457c87a30d8e2c1442a8add10ee28c447c89b10b56173c2f38aed15aa27ce2a688e7817e15ba363cb0915f21e8c02c80570fa202f457a86250abe025c04a8093012221944318877145628b447f88f71472286c363873d1b5e1d3c3a0874b15b22bf4580883f0faa1fdc58688dd112e0f6412b831f1a5d1b1e2d58868817b36c405e885f15ba36a44368db5160902f605e8da910da2c1457c874b1602178c46b8ad506be2b9205ecda910da2c1436380bd161216ac527808910d2286450d88ff11ee27cc50589df145a17542f18ae915aa15346dc8add10be2be437287a30e0a1c1c426887710f2117c14281d70c3618bc57880530c06240426088e718b21e5c4a98369056209926dcc35b160936a66d48db78bc22c12652cca50e0936a66d48daf10be2b746dac5e31b670d6c56a4da588ea36926d4cda90baa2ba2472c8e711c936a605e809701261b7432d8b090b56025402c80571b52186c5788685161a21a450c88ff147222543ea87d916022104421870f0fa136a66d48db18b922bb26d4c5ab1b5236ae2f18ad49b5315346d4886915ba286c42f88f715f2368e5168d678f4621da05ecb090b562a44527808900b20154307857915d219643668da3160a17242f18aed15aa15346d58da915ba217c57c86e50f46359c2b6856f08be117405e80b710d2286450d88ff11ee282c4ef8a2d109a1c1c43f81d7050a306a6b3cd67135d36a643480bf1b52288a6d5cb09012e025439e8daf10be2b746d5879b0f3e21145804daf8e7a025457c8d8b1b5b1d2c5804dab90ee02fc51a8da9994e15ba6d1c05900aa368a6d3c39f10f5)) (q (ReplayFast.packedGroup 6 0x26446654c41971a279c5c38a6b0ba2010408f81bb1e2e3bcc5ca8ef117263c045c38aad15d231045cb88ab0d3a3afc1a182e316920ec42194f178ba2010408f8719155a10bc2168f170ef2095412b81e304623c9e16083809e2f29ac2e88041023a047c0b7842d1e4e2e4c7868f1711b23ca61a1885b16913c5e08f81bb023a0d0c5a48c0d01923c5c2d14f2790aa035c057838293cf279c792c85f16922144791c34317253c86167821504a93c7e2a488449e2b0e2c2194f0197220bbc3bc843304ae09541d883b303c60842779c0410ba22ab45748a6b076e10cc21a82e305d207040438067090a14e425b84651b2213f44484c4194d22aac3d68ef317160d0c0e38b49076210d24f3cb8d1e2a2e4c78e8b8d18822e5c3718b87155a29ac2e8804101e23c045c882ef0ef2095c12a81eb042a078c00e84810976116438489dd14761fa44f387229de71f7c4c88dbf112e2254434832d0d5e3bca780cb8d18822e5c5c38b8d0ba22ab45748a6b0f3a3c02620cb871e2a2e4c5568ae9188222a4455869d1d7e0afc21983b11e31310678a8b93170e310478ec34f162d31064608719155a2ba407985d101e20d0c5a483b1181a3c5c2d088af090a310278bc6951e2e07040a64dbf8dc6286c5108a2f1412277c50389ed0e0e206439181eb1b7d3c6e34a88ae9e330d0c5a44dbf859e36fa78bcaad15d21a7404382e31a353c565c38aad15d229ac3bd85cf10e6215446988bd11922d245c88b97172a1eb47808f1386822c5a4c8c7df0dc628fc5208f11143e28244c389e113d6281c51387051a22205c4c8843f0a0e11ea780c7df0dc603cc02080f11e26225432d85a108ea12142408d11010e00741128f009e271f7c3718a3f1482287c50489e113d6281c3828d11102e1164781c4751e053c463ef86e3147e290450f8a0913c227ac50387051a22205c270843f08c13c3e0c9816703953c3602081c70bc6047a785cb93170e16ac5f185b7162e01046bf4f09992e21a2783c6e30fbe2e4c5c385ab17c616dc4678b17172a01043d68f011a2211d42c58895147e290450f8a0913c2281c38288171e0b1164781c52f096d3c064f489e7145e28ec4ef8a010e0e3bfe40c81eb1dfb0b3c1264efb871621e277cc38b076e2e5477bc7ad10f13bd63d68edc9de73b4c40b8e4d9c9a279a778c77b10e53bbe1d883b501ad3bb645488ab1dd714ac0d180869dd32ab457480871dd222bc3ea8d0a9dd3196c34c85951dcf15545c44ee591ae3b8e2a488429dc32ba45358439086223341c583b507662e5443c80670f36151441f4edf8f96211276ec8191db721e476cccc31405347651f88949a370d0c5a483b1086131064048c411a351f2e3df8d1c8f931f2403287ca9daf289c4c84ed58e0e1c3437384609da71b8c3ef87229da31d346fe4ecf85fe0fac1b94407890e1ce2202c40701021012766ca3113ae18ac43d815d0d713b2e1f98ec98cf62262728ce51181533ce67989ea9d8f0b14137464b8c92192c03343cf80c601941e74ec58b5a37da506ca0d109926d601d89b49d871ffc1ff88a89d830b943ff88429d7f021c620869f1155370e56480869ad3370c6b48dee921b289c4864ebd88a6134275dc7211a761c1275cc84d1ad2164275bc8af114e0fe447149e38ada278c3844e0f9c1e047a75ac1011bd93ace45888a69d630b6440f4eaf8e0a2fee5fd89e09d5b28c443b4eab8e7e1c12745c5db1d153aa643b8d130ad926c650f89b09d4f214c5744ea597f21c1a54aca1f13c1016654a8b05109e01626d7c4550c1901666d78a95160a2bb402a80590b8a172c32c4daf952a2c144298dae9d470d1c5724daf817a2a545828b09012e024c02a80590c1e196436f88d1117623545808b0d15ca0f846d788ff112d38e637187431c7131c63d68d111ca621da54acaed18e22a52750c5c318093a7e57a863315d12a5654a80bd012e024c02a80591c960d3c32c8ad50b9a1b7a72ec6eb0fd236e254aca951602015402c8e4b0692196446b8ae498e32bb454a8b01012a024c1a4834315ca2b744668c7092e726144b94e338b921b7a70bc20904992a5654a85d11c312b6600c848d01ee16a254ac0bd152a301457e4a959c2e3a6c5848e33017a183c2d08a95161a02f404b809300aa016472583490cb22b9446186de952b1f7c23a80950122294c54a834d069e0d0c56c8ad515ba03c4240801d03fe093412b82150ee61ca457c89e90f5a397274ec3d9112d3a6e1a1885b15b939fe05883829b5300640588de68cab02f404b809300aa01646d486550ca2195c36f8e7f1d33233c7304e9791661fdc4534e958b221c84749cc3713793a464348e8f993e225232ac8590ca9395e37187df1913213444a8c89141d392639f8d111c5222624ddce291129195672b86551c962bb232ace4915f236a402a80590caa02f404b80930dbe3a3c580874b1612183c57887ad10ee28c450f8a1d137602442aa88690b6e2b5408f812101b6160406884b715ba11d41aa859b15ca19c44618b0c9d1f235c4688e609b4728bc6d14e499b52215c02a80590cae39247458e4b16093a363ea88969d131f6444b4e49817a025c6d4809300aa016442b86550dbe39245868e7d9176230c7304e499b52215c02c80550cae2bc457685550ce2025c04884711cfa3a2425b876f0ee6225423a8b0515b2) (ReplayFast.packedGroup 6 0x243c51489031e961eac3d480529eb73d5c5c888d711822e5c17787d501f21cf45568ae914d61fa45c78f599eb220fc7ad8e9104520a4c1c04f5b84aa01046654f5985de3cdc1148737093a09527abc7d51eb210ac7ab4f378e6a1ccc748848709063cda7accf59085a3c1c45e89de9eb31f547abcf07101e03e439e8aad15d222f45c98bef115e1cd43998229090e021c7aac19f07053d4e2aa8b869ea3151c36e490d921a01ca149c29304dd3d3e34588aa9e9b18ac1d3887a9e9721e443b83a7074a18a40294f4987e63d1e33688989e6f3cdc0434f45940a280450f8a3b13d628e444b8343065a2d247698f4390be2e3279bcf370705242602989cf12113d063388f3f8aaa164279ec1770db13cde0a1801c9e6718545c44f2b907a13e44214f25833210e2785ccc313713b6e76d88169e0f1f645cb4f01887e3c02474c8e900113c0640c881705b613844b28461131b273c4c64eef8fd22e5a475c2db00a623ac4b04eed80a611844828e7f942e262a07ccf2501f1279e3ef8dde931328a44c440f981f22c5c79b8f2a93232c5c21983b11e6503e65c680f91322162478382cf05de0b8c5c88f3b1726279c7868f0b171621a45108a1d1412287c5038a3f1cfe22a43ea8f0093cf03e479d804113222ab45748a6b1dda2e5c4f385e3038e048477784349e771dec793c5e710e53c1e07c8a6b08660ec45a48f231df71dec7834ef9815e05a406b4ee983ca0842770c041022d383e5c68c2990be3c6248bc28f04dd03e607c891718522e3442f8b491c1e3c8a748c1e70701383e42f8b49085e33ec7894c29922e26447078b9318523c724f3c7d913cd30a64c880f9122e383c5c985891e1621a450e8a1f147e0bbc5c882e3059e3c345c58c291cff37845cb4e4f88ea1cca707c2ef17220b3c45e88c911aa2e5c5ca8b8b0f5a1f646dfcddf1c9e206267dc0410bce047a614ca211412281c50d8a2f145a2ab457488b7172a1eb440c87d5115e30a45c48c0f8c2a21da48bcf25122d27b62f38f12922f2e344f68917076210b45a489b713bf346c5c949b794d63c1c7894917971a27b407c89910b122b9c5558431035236fc5c98f0b10d2287450f89d7147e26dc12b81eb13be2e5c7078b91119a235c5ca8b8b1bbe199c67d8ecb1a0e0adc35e86b900e618a448b8c0f0a6d383e4348a1d143e28fc78e8f0d1bc22e2a4efca1b145e277c46088b717222e543d68e769b7f2e344f68ae914d623547838cca93db03e44c885890ef61de45c98f0b172221a450d8a2f145a3be44c8877b1726162407c8f0b10d2288450489ed0ef22e443b48b8f136e36fc5cb8ed3042a3ba26dfc431035222dc4618b951716286c51789df0f5a31ac0f58a1d143e275c5568ae9049a36fc3ea88af0cb61ae430a8b891e4e30a21bfc041097d03e679280f88497354c43c40f984960b8c174842b155a26442c4837f01fa066c6068b4901f210bc7078f2286ff005c058826f06fd383e02085e71df6383a125cb8d04963a4479d8b97155a26442c4824b17263cf45c888d717c6279c43487d5143628bc5168ee1032a10b473f80fc9e7b2e4c55689910b123cf45ca8a6b101e1eb446c8f3f162e03ec2db819510d210c450d838b145e28b443c4f3f8082178c0e3812108623bbe0568eee9e7b0edc2188e7f032a03f279dca6b1e0e3ce658b8f3790aa3cce1a08b489e0f010412b825510aa078c108829b051e0e02748cb8d049626442c488bd118222dc4618b9317222e545f187ad10d2286c51789df0dca1c1c0f58257136f010478e424b932216243b4877b0ef22e3c5c889b7085609141258ee91d222e5a77dc19b07053ba65c985890fbe3c1c4f38869119e36fc3d68b949d232e4c55688b7118639fc5ca8be301fa1eb443481a31b7e33a63ea88ae936f33a44db8b9699d31dec5c9877917221da45c789910fbe279c78e877b1726071c68d49e7972616245c58be30cce3a424dbc77b17261de45c88769171e26442c48aad116e230c5ca8be30f5a21a450d8a2f145a26dc02080f91df639fa4dbc6e3143628bc4ef870703d6286451d89b7144228244f680db0b122ab46df824d0faa085445781a301fa3ba405882c1071126465568b8713222e3c244876915d233a466689e717262e5c79b85a50b5216ac2e885c90cb621a450e8a1f147e3ccc1778d2517213cce2198439076a06640e54ce9955a2e1c4c88b8f09122ba479982ef05c62e4479b8f35172616942d485ab0cb621a450e8a1f147e33a46928b9699d3227c6744f379e660b8c5c38991171e1da42448aad15d23bac5c98f1d155a2ba42e8804101e612f4043851d0b413cce5c38991171e12245568ae91e622c5c7998f2b1e6b173c2d24f3395d22ab45c38991171e3cc458b8f2b1dd71da424485cf0e721ccc2d082291dd53cc63b484890ba2010412a84bd045216942d080f30a3a021a4c8cf2513213afe7918b489adb087c377872293cf22a445589e70d3a010475f82e31ad93cbe32d8d249883150c36c4991970e310458b8991199a3caa796cf0f0705279e45488ab0a561a7c3458ebf05c610cc21c83b5039526466208b17171a279c4c88f2b869e2e4a608c537182201ca674cc3319d222ba78bc6611d213c063ce88189de714ac0434ccb87063c3c2184991970e29a455585cf117a234c4648b9717222e543ef87ad0b46))) (q (q (ReplayFast.packedGroup 6 0x261448a4945930a25fa48cc9db1231244e4ed89129277276c4e3493993b626fa426ca151099247e509884c923b283c426491b94222132145c95d051507864a281e082cb24e40b2491992760592055c91b0155245648f80aa92272474055490b923202aa039c91500e5241e489807280a7242c0294905920a014a479c90700a50026479800891e323c400448ef91de0022476c8ed001131c639f8c709b031b8c75d4c39806230e261ac03318692b6600a8ad899df00f46cb4c67812a362a632c6eb19dd31863a18dc898b722cc70d4c53807a3182076c03101d906d604581b4836f022c0db40c58042031216dc08d05b507e601181f883f7008c0fd42238066088a23dc03508f511f601a847c88c700942314c51804a3192230c02508c114d604785348a6f023c29b40c38042030a626c28f1dd130ae0168d90892300f4248454b812e152a069c02901a5035601480d481af00a406b42f1812a0bc217ac09505e9072604981c8839f024c0e74043806e010a614c27718cd072e04981ca947300f462840f7807203da07dc03901f508be01d822e845b00ec11640fd807203f206cc02901b10bce04a82f2842700ac10941cd81260732118c03b046111ce0168472842300ac108420d80560832107c02b041d082e015820a943b024c78749e180523be24efc4ef1d790f4e01683d29323212418081f90e0d262e0bc8659121f01941eb40f981f22ab457483f507ee021c4c8890f13160bbc62d87631b0126de3ec8e9c931726dc5c98b9113be2e4c07c83f9172e0f6420683631316383a487c90f132227845c58a1d17260d0c1a78b49162e0ec4516c1c7196528763bb89ed8bc221ca4f0c9e1172a213c42d8ebe93c3243c5c780f907f22e5c5568ae907ea0fdc04383d913c22e4c70786a913d9278607c83f9172e243c1778991155a2ba41fa83f7010e0f643bb8d8513c2225c51e8a2f145a27ac3cd88770c1e18545c48603141314ac28e884293d720f428f884493c303e45c783f91ddd243e5c78b91136e2e4c5f789df01f20fe45cb87df07b210341198ae714d2225c7a28a3f147a287c51789e113d628b44878e0e936f264479d8f38932303e44db89910ec62ba455683f718b60fd46bd8086940f0d6c58b49b7936e2e4c6148b9101f226dc5c983f9172e0f642068363171a28745c588cf172a262e3d6874b15ce29a43ec8897147e28f45208a1f145e28244f08a2d140e21dc4c584e3102d28764db8b9101f2264421283f9172e0f643548b930e962ab457487d9112e28fc50f8a1d10d20d3c5f18f31162d26de42888d5171603e41fc8b9711a62e444648b9513222ab457483f507ee021c5c687ad0ece0f645568ae91dd6121c5c38d07147a28bc51688770c1e18545c4873318a630aa4c5c7ad10ee21e40b188190502014c483890513fe285c4c0898b07520c5476a499193222e4c70780f913222e3c1fc8b97155a2ba41fa83f7010e0f644db88d713db2e2c5c987790a7e320451f8a1f143a375c2d58be30b7e121458b8041097926de5c78991172626dc4efcf29172926de07c83f9172e2e443ef86e317261d045568ae907ea0fdc043850307b22b9c53488750f5a236444b8f45102e3c443548a3f147a262c50f8a2f142e278451689a90e0a21dc273853493232e3c07c83f9172e0f64206823315ce29a446988c917222e543ef8897147e28f45208a1f145e28244f089eb145a281c783890f8fbe1cfc76986e30f5a31ac68882210e0a21e41428f0081f303e45c6885113bd03e64c882ef172226dc1d88b49121e03e439e874b172627b443949f9941227e24c8c9b707622d24487899093bf26dc1d88ebe936f2ba407c873d121e26dc5c9843305de3d6a4dbc43510e63cec2f08f2c921f243c216842b13be243c1d88b49085603e439e8851136d243e6268edf17262ba45568a39121e316c177843103763c7276fcc4d1eb9346e2e485a099070fc444b4c4d917a234c46488d5172a21445cb8d1b17162ba45568a391dd62e1c6ef8a3d145e28b45c8890f14d62e343d68c8305c621dc307861517120e0c1c08c4d028e3bcc3014ccb80820482641cefb199528e64878d1b01f21cf45748a6b171e3cd479b838b07620edc1da83b316922e540338a3917262fbc3a082ef0a8a3b7c5c64a3985ee1cf45568ae9199a2e1c7918b9105de151421c88450f7a13cc27f8b8d1b8a28c45158a1f1476283c51c8c830aaa2e24301865b0a56066444a80870ffe2e5a79bcf351eb210ca79acb8f01f23cdc79a8b929e6f2e3c07c88d317223c8e39f8f06921f243c79b83b116923c8c79d8f12932326447914f3781f21cf45568ae914d63d7c1778f371e953d7e219890f94d62ab407c873d1ebe243c2158ae91e6d3d7e4878f5985de3d2e5c880f9171e2fbc39f8b931e0f21445c6490f9e0e2e4c4878f4a92db287c4b64f4b9e963d7c46b80f90e7a2ab45748a6b1eb13cde39a82291e6d3d7e7838f5d972603e47adcb910e96383a7a5cf07172603e45c78f358e82383a4faca2f13e93c1e46a80f90e7a2ba453588511df6332c1d889b716913bae77584891e69346e3ea8d1b1e960bbc7834f5782ce10d27a5c0f91a361f5439e8f4b076a2ba453583b300ce3cac783cb9111523c1a4c8cf3b13213d2e2198d1b9eae2e4417788d317263d6c487c42d1a35240e7a687ef00e6) (ReplayFast.packedGroup 6 0x37140fd504380262842820c5370d7940fe51a89d90d7140f65fc8878a077026c2ac8594a06f307c81b8bfca0731fbc48650378cd6401428586291eca1af2051c559014616527c6cf8d1ee540ce0c186b89f1b3f9c1f590331f1940d64988db2a06718947328a2b193a225c44c8d070cb63ea481985ab067e2ccc2d08489167621cc3ef8775167940ce3128e651456327444c866b0cda225c1cc82f912ea0dc41588373146225b44d885e919a240bc19f8ad71536241c5fe8937026e030418d856f03aa4062818c0c1063540be2a980bb0add40b661b891a8a2b19e428a4d438cf2350c68c50058cd640127f3d0111fcd08ee11d8818a057086c3b28b52a0532d543ef8b52a04f1d84680502589121cea811c6e90dce23a2810c6671fe9407e1a88b78a03b1f645dd5011a0223dba80dcfe111ce40662a8855311d1405e2e785a288b724345fe891111da36cc7f0845aa02b15345d35013941627743835011909e3ea2675c5d119d5403e3f48bcea01b1f645ea500b8246181a804c90d17fa36cc7f0845f0ae9116e2a8845b0ad9401e2e885a2a00b142c35b50038b5a37b2800c7df16f93ffe3ec8bc49ffb1f645bf4ffb8aa21bc448e4ff98a4211542684ff78fb22cf27fac54d0b293fce2a6891c9fe30054008803a9fdf1ebc29988169fdb07d43864feb8a46277a7f4cd071fc60dca7f3cb59109e3eea7f2c7d918153f8e4a28a449fc3189c3118c1e9fbf211c2b387089fbb11d45174fdb8aa2154c47248e78b76239a7ecc85916b13f5e2ae88ec9fab0fbc44c4fd38fb2205a7e8cafb157e30827e7c6f10ab626127e6c219042e2ffa7e5c52f0d6d3f267d48fba9f8f0cfc59f4fc59dae261a7e1c55d0ab604c45ff4fc1933636ca7dfc8951a4a3ef63f48bcc9f1316b42a68a3f148626c46a08f8912393eee595834d16ad3ee64bc89c51b420dc27dbc345168d3ed619f8b2e9f67086c6324fb1867a2cba644c6eb0fd232227d7ca3d11293eb65ac8bdb1f570d645a04fa9867e3c4459f4fa787de0fb46104fa586b22d0a7d1cb33067e2d2a7d0c8ef124d3e7e7cc8ac89f3b0d445c24f9b9bde2ca27ccca3f1f2f0bfc48e4f958266306a7c9c08f01161af27c8cbb71f1f2e7432e8baa9f1b0cfc59b4af195e20054008801313853e2e5e38b3906b22d427c4c9d90b223da435b4f8797462ccc1ac8b4a9f0b2cdc5de8359169d3e0e3758bc29f03118c004898e9ed3112c283856f0ada02ec2708f689eff213c5ca4f7d85fe26127bdcb37067e2d3a7bcc2f913093dde4278ba49eeb1b9448e4f73867e2d0a7b8cb591edf0cfc5a04f6d92ba31546d087909ed71b8c3748f609ed3118c4c38ed711ca1bbc23e4f67930a28f27b2c1b51ec723cc4a04f61806a143423e8f5f801226627aec6231eb7117c2b64f59965a0d645a24f4b8dd626127a2c8ed133d3ce65a6865d16953cde5c4865d170d3cd63088dec9e632f745a1835916b53cb649e81b49e5315542ca4f239e460d741aa8b2a9e472cbc1ac8b469e230d341a18b2a9e1f3c3c7888ba90ce22e6a788c6610cce2e62787cbc1174e19745da4f01977a18545d84efb8a3a149c25e4ef98b662cca779c5330a623082252c4a5095620fa775c349142d3ba66628dc49dbf038c2cc4ed5869e0d345874ed3833e053275fc2c5059207a275ec22b0e753aee3b087329d3b00f401c85a481f7068c07d4e1b95922c4a707c5270921374e3758dd29a232b246884d919b2237763d18bca9b931f5c3c74d97833e052a6c8cad11795362e37287a30e0934466a38b5c989b276c568c6e50e092b363cf87a317892b261f58898958b02043524ac180fe01ec3524abd88da12da55cc467096d2a665548a98956b068c07e4ab18e9a1d445e34aad868a0d1c5874aa995522e6c2db8b1c955316cc2df8b18954b284c2d98a269543270c30a8a12953b399443b87ad16a12a665de8ba30b6a2c92549cb4f169616cc5ab4a8b80c6052a539c03d00761cea526c1e5051e082a524c1f318d5264617b8990947716b46ee4a2f8e7e344200eca830039289e5378a26943f29ac50f4a1794ce285a50aca8b1429284e53b8a1294232a1c5084a0f951e283a506ca5f141927fe52b89fe93e329fc4f849db94f6276a4e7ca5b139d271e53189c6938729cc4e1408794a6021a4e0ca51138100de0138036805f292c0174983803e260a514c02b1899010e0138042810f29340434015802a021a009c013010d00460088086803b2b1400e4a279562007250fcaad0039285e554801c942b2b3400e4a1395720072508cac90039283e568801c941b2a8400e49ff953200724f8cac10039276e55e801c939f2a7400e49c7954a00724e1cab500392706549801c80fb01f400e407b80f6007201ec03d003900ee01d801c806f00dc00e402f805e00724c1ca49003901fe03f801c807300e400e40539306014a004c9830011259e4c189669287260c4a1495b9306256a4a7c983129d01ce4e7807291e3273c47849a1939e26824cbc9cf132d241e4ff890691e727fc47948ef93fe23ba476ca1711d926fe50b89f09297285c4a5492b942e24aa492ca1712492676514899c92ab28a44aa494994522522491ca291245254e5138952923b287c48e40ab943e02aa4c2ca2f141925fe51789c292ef28bc4bb490b9476242a4aeca3b138107864c281e0922b)) (q (ReplayFast.packedGroup 6 0x285a8acc3f9117a22aa8abc7ad0039455681781f703e203048a9c45f08ba306a8a8ca0b1455453e70189fea29b148c305514b822e45260cc81cc9cef07dc73b514780c601843e851458b2e3a4c39351438eea12fa8a0c47708f22ffa89fc54f227b18444734fbb8a9a16c47dd513b8a9212f289cc451092144de4f48722a26b16c44f95133970a0f6c5b8429187060a441c45131970a0d145a1512f855a076c132429387060e1c1618292a25b1d3437287d90e0a43a67688cf7140539e637290e91cf1436e43c887707460e8427190daa257136c2305129a1d21c12893caf50026004450951238c0e18340bc84f100cd376637482fb123930660f88c1898e30e943dc887893131eb4371873f0fbe376444a89890e42360463889e91c4e00942738cf719862814635887921ca205c0b1828500a6142c35589ab0a6926263ef8dd9112e225439f86e30f5a00d42899123140a280c54a8e27198631ac3828c911a1221dc21f8989132611ec2c691269313139c0e9898911d211842a9912786662472892c0352249448e3ef8dd9112a144c01a88972246064439f86e30f5a439440b890d11ea26944cc91270e0a23ec519887709c61aac29a51278a2610fc270847b0cce14d26ecc7df0e7e1b8c3d68a3f147a290454a8e2719863a046358705192234246ec887710f2439440c828503a6139c1538163183e24244b0894d05b6301c0fc5125983e446a891c7df0e7e1eb415982a91a12393440c512199de168288fc8c31e9d44760cd80f6a237144c88cc19117f9445e3b99115808212ea60ec6eb1839444e0098015007144460e38120a21f1d8441d510d8ce22e72885c5470dc144262a785f4a12b0bb4420506b90b241aa808d011067e425459e51078b5e3fd2882c74b1671440e3cf8b3c83b307640fd510182b2411a87fc8531e0d43f62f18b24a1f728ac4ae85f2a1f3251451b50f7994e247a87ac1c70db543ce2a68b30a1e343c45fe49d18e9a39e233ec9d10cf943c68118a0aa1df269429a50ed9b8243ae68b8d24a1d323ec48d50e79d02205a872c08f011a2072871c3ed0f8f1f9c44b47c58f8a1f1a870d023130902f68708093012e02f437050e18126025c36f4e7983ea39e286fc0350062165a86ec6370d021b6a86dc53521b3014c4d5503185f20e5c81847af88be1ebc7f650d7947a3492864c6e5217f1e743825093993a3f927ddc0bf0ae13e362e48c049ee73e347b98b5b169e42fc7dd909321ae196c3338b4b11a62d1c1ef90c90b9e225c2d084892171435e4698b4707be2d3c8648898a1ab1c844238590a193234c5a38a3d1986335c3128b49072621746e28b50a1273eec7b98b5b169e2cac5aa90c90cb6199c8498b4aa1a743348688db30c521ecc43b50d18c56433e1ce887aa127173c2d0847509122d4c3a387df07d6424a864d0bf1ee62d547dd8b5b21922d3a866c39b21971ed443c50c987d6226451e8cc321913ad66a089b11d6a3fd26eccd090f5a376463550c990a62d2431288511539431e22c8ec4a18b1adc861ce2f10ed43061cd8878a17f3dcc7c68b591f76232485e5093912e28fc7139092a17b3edc5954fbb9ee63eea10bc6ef042e1c8a3d0c7a1103142ee44b90b98fd22d4a85bc66116993dce7d48f72a16b38bc35d50b3a07e3992858c53309d2205a857c54f0ad942b637888eca1571b8c5e950a987d22ff284ac3eb214d3a162a68e849f530cfc84a8fa91f1a0fac8538b3d11a63ec2853ce890732428a852c2db103d428e51e90a1998634d284fc3991cca427643c86250f3e2e4284dc5570b2142661cc8d349de7023c7795097823a047c0b781cca12b0cfc7c68fa9168223247d8509384361ca2848c2151a11423e06d8ff4a11b15342c8508b8eca3402844c99308f5112e225847ca10f173c602508587be2262841c51b0a9542061a98ffc9993018c6645071a0e2180a83fc90d127a26940da804f0a6d41f62a78c88a0f7153464450758c2e41d283cc6e5178d3d8e35c86b7030206d42998f62a0ef1bc44c25075825a17d2839c7e917a141c60cf860a928306d44838940a0df277c305506d82d202bc069506b90ba2f22834c817103a0a0c16d506782d202bc0a5845309de020c26850658eb63402831c215144230dc3945061964e2c544668b22a0b70e6c43c827d06e140ae3f98d6c9fcf0fbc1f68bfc9f1b3e347f38b5b20b640ac4298b48a0bb1ee4524505b9f1a3eea82bc89907da0fbc43d88770d6e40141cd84e5184140ae595834b1e222d5c5a7862515b629745958b11068a40ac51f8a3d148626c46a08cc313b221ec43b839b073a415c5a586670b5a153482e50578c4a416a815cb2b169e3c441f582ff16222d5c3128d07112e22645a5865b0ba6168c43980db20ae28c44b8902b0675415e43d887707360e7482b505f95ba004400a80131419415e5a7866b0cda2b6c54f8a5d20ad417676285950d7213a44798941030206d282dc5d310a221cc54e877516a9415e3f89056a0b31e8c5a8505797fa1ea460f4f8d9f1a3dca82ac5b3174d3e367c68fe7067e4152799c6251e65415659b8b3507d64142829c78712393cb6486815b1e59414630a86611cca413e6a98898a09b1e2c48e504b8dc61d0c38450478c6223cc4e54f8d9f1a0cfc8238b30961f0d0458750498026273a823cf1110a62cfa822c9051296) (ReplayFast.packedGroup 6 0x459a705c8d31bab1dd4439402d801a002c0078029150e215477e402b91aa27b2014c02d005200ac1a18a5f07620c92541c7d918bd29de160873494df08b439d4a6b89ce21da531c3a52195296e27190a494a7382c2cb4a5182ba14dc35f4a4b8cc222642fa83d902460e0a043c8cd1ae900b60168087001e00340058a11142a216c8bd408780160034007802d109e285202ec6e31d7100b6016805d14be021c4e1c855150d021e1a78a570bc6009a02fc62d10ed009e014802722210176014802706820d0c52b8a8700b71794888402d803e2a3c531800f001a002c53b802d141a002c007800d07d629dc82889c3073221d402d8e650c4a287c42e8dc514f5016e1f582ff00b6003c006805f001628ac64e897515920dcc32d81230c0e1964429916e805b21d4014800f001a002c015885510c2284453586250b7246a4541832510be29ec007800d00162154508838b10f628c467688690e7a1d3c8b58a5a803f003c006800b005a294c8af8a151da60f6445183f907f60ff4043869d0d321a3c4e18aa114de155428e800b001a003c50a8a6305fe196c5288a4b003e0174543885510a2283453d83990dca24747dc405d94ee002c006800f142a298c17f805d00be2a948d48a83235a29ac1a18a5f10be29ec3e891731baa20ea769c00b001a003c8af8a1514a6196c01688a9118622f44608a7714220074769869514de2ad48d4800f001a002c8a791ab143d46be288919d888213228a7c029004e003c006800b0c4a467421683b1022e453c50651a9801600340078a15235a29ac31291a9233946b6007800d001646ae430917aa33b003c006800b23553b4e53b800b001a003c50a805b1da62a848ce91a9235745ec014802b064946a6005800d001e285402e805b07160f5443d886110be28c45358a7b19da1d2c715519d801e00340058c0d22f5457e007800d0016216c4278f08a06715547a54a53805a294a5f0c669206529fe075859494a70034005800f14a6283445388bd22dd294e014802b115e229c2108324805b294c1fe8be114fe00b44618691115500b652f800f001a002c8af8a1107fa29dc0168a6f154a4674455869b033e303453182ff10b6218442f8a1514d63ccc53d86e522e6282c50d89ad145621a46fb86fd10ed467652f800f001a002c45b88c1142a0074430885f14d629ec72ac62518eb1d2c63a402d94ee297c1fe8083001e003402f800b0d3e22ac45b88c1142a00742a5802d10c2217c5358a7b0b72189463ace5510d10ea64798981075129fe007800d0016294c8af916e805b00b4013873d0e8a31d453f519b8c4a38f28c4c5dd0231457e1fe800f001a002c45e88ab0cb61a4434d869f0346066453b8a6f22be27fc427885510a628545068a6b1542380a73cc74d1cf1457e0148027022d3bf61a08a0c97c3294c77e83fd0102020c007800d00be002c45588c3116e22f44608a15142200742a5915f101229dc0168027001e017c268879f17c221dc5188ced09123a8425c8a6b0e7a38aa8afc00f001a002c52983fd1dfa22ac45e8a11010600a4013805f14de15544e184d10c1a064c0cd834f23114576040915c9dfb003c006800b0d361a7c77e4a53a2be294a8ccc7472331461e5058a18a2bf003c005800d10be2144784d16f1419294e52987ff058a0fec40182bf05923c248af87d514f6003c005800d13e2467400e4f09801e002c006919b230e287c4298f091421461e007800d0016153c2a691869e13009c0158f08a337009c007800d001600ac45588bd14223c261a6919a94a7021c3fe85290a3e2004529800f001a002c4f887d500ba017c78491a790ae1f3a8d2c3f923470edc1c04f09805a00ac38b86eb1e1246864288a86a2bf003c006800b05fe46841fc89c69e131cf4016802722be12dc39185ab1e1144861fc88aa9dfb270c2aa8a6e94a7021c00688010462003c00589f10ffa007429285290a56016c53d8a53150e22f477e88ab22420fe40a54efd917a22ac1fc8a6305fe1cfc013802b2332296c3bd825294a7021c007800d00161ff400e8a7b0f3a20044f8873f0462149429587d514a63bf28d0c00f001a002c17f82f7138e297c8cfc3b107013bf6013800f001a002c01588ab118622dc50a8be110ee0d345198a5b1d023bf25f0c00f001a002c30786031541294e04387fd00be0174400800f001a29ec118800b13e2007429285290a561f54529805b07f222845318be105fe4674890ca53001e0034005860d138615542a78a27143e44842d485c701ed46763ce873f0dd6009c015891d2332281452d8efd9dfa20628cdc24d14b546663eb86eb1979465e15f82f09e8f0fbc7a351958cce1ae28c9c5af1bd9464645a88a6a31f13842718df6a31b058c0af8deca3171f943358894a313045c52b5187944e1a544e151858452460e17182cca3030b3c297881ea2ff1a14455517d9aba28c28afc00f001a002c3ad877322be27c26eaca1b1ba945ee1a18a0ca2f31fdc8135177993a334a8b9ccc322e621da8bac563130945ce65189850dee15b20d7c1af0d7d45c60e38438a2d7009c015916aa2df0d0c508516d8d1e30fa8b5c2ef04ad45a637386e911c945968b2801ca2cf1d9453f5165931227c28b1c6711a8d420e016802700be12ec84184bea2c316b40d989af13e5457e10d89cea2bb020c404515b917a)))) (q (q (q (ReplayFast.packedGroup 6 0x2c1457085b90c4a31d4580865515ca224c04a809300ee01d46058d4f08161f545768431071621ec548ca3119da375c8138afc931b26344b2408981123a9a04bce291135022632a805915ea2a44044809715fa213c58487a30c4a21dc5188a2b146a26c464e89d91c622bb433385ad1a0e377c6f686b9200a2f8415b8eb51e59025e04b884f1611025e04b865515ca016457a89890c4a2c044698095012610e421d83d90716391e7238896812f19545728097012a1f543ef8b0111a6396277ec6670a9a18942c88f0b10ed3a7e1d08c1e9d331b946f54e8b8dc61c8a743c21303d1397e30886b89c9716b48104e1987c21b8c3a1821b19e61c8a706ca3f1a823fd26f4c6151aaa1a9a6d5c25704aa078c10846a78cc2351a32ace5f067a1a9a05ecd411df9016604b80931d322c2402c8ae9017a36ac2ea86d90cb6195458288bb11aa23447458b0d15ca2c0457c8d47147a330c60486a790aa2b7232ac093017a025c02c8ae90baa1b6403a80790caa383472586a68cab38646d542b5856a2ff205ec05915d218cc32a4059817a37a404b809300ee01d403c854d0a9e2bb402c8af10b9a1a0436c40bd9bd2178c05e4e7d913238760c68594817b387491c8ae51cfa2c346f48e991612025c049809100ee01d403c80bd11aa235c5828b012412016436c8e0d0cb62bc430d88111d0e15ba408c9ad194626c464e8a1b14622254434881110ed387691c8ae51d322c2473e8b0d1bd2025c049807700ea01e42d580bd11aa235c5828b0124123a7c57686d91c1a196c578861b0a9e38744d689b1193a28c444a92310faa1f7c57c906515f9387604b80930122048408f80b50b3e38742b9523f8a9a39ea91ccde90bc648e291ec3a3247718bc43d52399d322c246f48e7d161a48e45828093012e482402c86d900ea01dc03c8e0d15e2186c2a7865b24122bb404b80930122048408f80b50b3e351c51f84b7136211642b952399bd217942af885500ab024c04880550242047c05680d6a46f178c36c512385a6448a915c7b505ae206273ece7d1b5538664618e1e9bd32b5470c8de89d4745cc2314e8d87b23a3270cd22b15aa386458288d51d45320e3f38c82a46b0a0440f523381c219ec2ca45159a7a327428a52319d322c2402c8aed012601dc03a80790b9247747068b0115e21eb490a5217a42e286a917c39310f114262848517102d3a666d588c71d3148b60f58c6a9b5702f49158dab160948ae2f080bc9c1b025c04986d90d023832914cbfd03a623a2913c79d1bd548960d586b8a44721a461d8708a44305241c34e9f8caa01642d985af1d3d487e3d18706a43b436429b521b8f5a3aba90cc6251d531e7c75452179986485630d8876a427389c39052118292182a47bc8f71405483e2aa8f6722dd4836748822ca4171e6c41f52098b123832903c11f024202b407e520580a6307c4d58bfd03064102901c4bd227212fa900c2ef107947fe1de8380a3fb1e743c751fb9cba2dc21ddc3b90776019a3e3c74b10d10aa615487c6a3f321dc43d87b3073a36ca86acc6d1a7a43528fbc2fd183547d602184b8a3e7325440c51f189fe05e40334fd78ab63f5a8f7c7f90d1214b28f6c97f0be6442444c8511031202740aa82b7120e24445fe893711da408c09a8305130947ae2a485d50dad47a63b1904d84521cd21b7ca2b12ba28c42fa85f306de41328f3c4830e7147961fe88aaa3c722dc8f0c80323bf0fec45451dd8a92235c37051db804a008c38651d9890600f28ebcfb9060223b28a6d14d0c0d34862d680c11b5a34846f649ff95aa004c00a801113fd017617b805c9b5b06c431386b898b7316c6d6512385ae308284dc43f2135002e0059122a227002c88947c580161f127f8c00b1fe101f6005807c9583002c560407b801601ea01cc00b007101fe005807e8077002c01d4e9d80163a7201ec00b007929ce0058a728f97002c3e5464b8016192a6cac00b1b2933d60058cf49953002c6544c2580163092624c00b1891019e0058066a2ab45546f651d59986261443b8f4d088618a43128eeca1cf439c51051d38ce222528c3d18710d147460b5814aa39f1bac48e51cd89ee12e288cc5092231472e33386b69833117c22e8c18a3930acc00751c783e607b460d51c59a9615c28e1c5e11c1547063bb8872a37f22cc45451bd8f720e8443c51bb8ce23492412c8250db946e607086731fe946de33c8d18a36b262400e51b3837e10e28d8c435086220dc46c51a98aaa46a28d6c4750a5e12e28d5c485097146a63388594a343150441d516f8ce222628b5c8b31155459e6618dc4a2cb155432e8594a2bf18946fb514f8c4a21ea0c2c54d0b2d060e0c18185113144de29284d0a2230af417950cb915e209c45550a585b20e7c76e4fb98606154c4c24cbb8d7e142429b4a6791a232ea52fc45d0ad9270e2d88dee80173ee452f800b14ce0d244e150838c3621ea828c54f0c3615ba7dcc00b067a299a77eca3f1a913b4e64e8d489c030ffc1c04a8f8fae0072543c0bb122929ee3128e6493e71d8c39a40298596102200fc45d11d9003e474911a801b153c2d889f30ce23802005c00b001a003c00f8a150052213c5434a5790a6287a016c76522c9009e10d9136803f007c53d80292341007e0148a87003e2a3c0168a57001e003400585e7004e382c00e90831312) (ReplayFast.packedGroup 6 0x44b6371926b225a4a0a942ce27117a215493c928525131cfc712511190a6348c427864f0b4611d492e849d222202040d09281901222ba935c6e324d5444602a806310aa213c45e806510a60174930864f0b4621440e6925901ee005c0088211222214bc280845910ee28c49408a9524f24a14943c6e31d554a165a98b7d24ff0d4c590527996aa2dfc1a98b22a223214c02e9261117a215493f9111136a093443b8a31146628ac54a8e271d024a043729279250644b4796cf2d16e54a0e5aa87d716a544b617b8a0b0a9e44b45d6528190a2215493e527f90a6017493088bd10a2215445787d5057e0b241268877146228cc7138e8124f249f65a88b7b24f70d4c58f52798dca49ac5e68b3b0e9a205a935c7210e861cfc59e52619e662e2c30d8ba8a4b303c406b8120893b125c24e85009a4701542d1886b117a214c428884f10aa49b4939860d0c06066c058816d1316052c25f8485090249ec889405d909e214c92c926111722f4402e8bbf10d621b445e8b8317ae348c5d9927310a249b45e48855096a12fc935852108aa12442d192750c0e066c0589257006e1344031806502960f5c93c527589e21342935c47517a21cfc5c18bbf16b22e5430686030c1e262c0b6927524ba49aa93ad2750b4612040cd80b124ae052c93dc03724f30ffc93bc26d070149d623a8bd10e7e49ae5d2926b135a31b4712526b8a9a239c9358b26a4e749bc306860302da49c627b8658a4df1464276854aa4db0f4c306860302da13ec32c4d2390a2213c5e4885516b2214c5ca86111a4616845d285ad0cba4584593926d135a26cc6518d3d11f627548b286b90d6e036c0d4852f19f612d45a084591c7149b68b08b271d8a116425d926b808249a61a88b409a4711d42a7873f0dc649a202ec851109e2f2445c8bd70e7e22f45c1886d10d61b8c42a8b5910a62e5402e86951766153c69185a508ea49a617b9267a05a3892691c59f24a2153c39f86e305ee1e748cc91291682116488a405d909e2e9442788511792214c5ca8bbf17ae196c5838a8910aa01745ac41cf839a073c0b78d22a4cb05d41eb405d85ee16b42a6873f0dc6017448d898508f211dc61b89b91fea30e43eb8e8aa4c3213c42a8b5906822c9c79d8f6ea4bf0b2c404525d8d3a493a92cc84f10aa2d6445d925924ba229c165925f24ae147c93052638ef612d2930c341164e179436f81c724b5497e427885516b20ff492d525d909e21545ac868f034a495c1fd925b867a2e0a92cc853109e2e549248ba50a9a22ec5e8885117921b8c5838a8910aa2d6445488ab0faa196c347869105ee495c3ff8bd70e7e1e74894891b130a117447d8c3713721c846308e8b168211e461c8f3b0b2a16c4593525780aa004c00a8011142949562489253897612f427a8472a49322ec9248f4ea4a30d4c593524f890a1682926c5d31641492e15e8254a49301542e5868b0b46229c2d09247834228e2922c4590975490e5ba8351166549060208256a473010412a523185922be2913c35316312be602a8af8a4133ccc43b512d98c22cd27d4c12307113da64238f689cef1e74896480786123ea2402c7a71ced194e4028085100d193e32780630ca53d8e7c98f62a3af21248eb51c78046471a60cc0231831450601a9140a0230c248084fa991263ea27e6c0331f99250604589409fa329f47e851fd8dca47f28dcc5b123711ebe3a687ae94931d0c5244f61888e3d827b5c44f1ed5378e3758de2a0bb1d0c82e51e98ff647a288cc08f2231446e01a911aa2571104895511d816244728bec4590969408625d851b097d3fc602a8013002200544f84e9b8a4e3a6a796c85306a22cc274dc7650e65398e02a80130022005450b4e619af636c270fc0551002314c4da87389b6301540088015002629ca4dac05513692be60098ff0949f2e545ef8e4b1749015602a8a4f15f1333e332859098fb1f848444c6794321f7c6674c5b85fe3d2a586c6eb0e4d2c263128ec4960b1fa444d4b018cc2185435b4af58032052a56ec5d1097d2b5660f9118812b19ac68c40938c1e21da044c39910f101e63ad873480af23ec5198d6680ab015c429807901122b7402a8ad48113215402b407995ba2b542f3805680ef16cc8b2407583ca083202bc089161a024c02b88b71cc1016663e84b680af01e403b807500ae36c482f4057812a2c243d68057160a01644348a1b19863cb204ac095160123e62ee8586812b02245868e630125015e5828089161a1bd402b4093960a022458680930e7a1d2c62d8c6681272c1404a80931d362c243d188f900b2387c21d838b15d345f443c405980b22bd42dc8ae89e5b016457a88770c4a2ba64308ae89d373a6c5824e6790b6399a75ac01701ad3a9e2ee80d11995399e1a1905e98cf319c5804e318b7e375a6d1c3f91151319e37a8c6697c31dec25f4afd916e100a374c6e903a61c1a56ec341069e2b7442a8b0495db26144dc4ae58e961b949134ae18fee35da32ac7e9181502463fa889705663a2a044c07900ee01d4048905f011236c2048c089160a024c048865515d20d3c7338ad48cab216c584805915ea189432a8a919b4628f232ac089160a016457a85b910b62c24312865515ca02540498ae1076210c40448b0500b22bd463a8b0107b2225c68387d515da2a446b34ae190b62c2402c8af50112)) (q (ReplayFast.packedGroup 6 0x312644b81dd06da0992548c855109e2d644288b510f462d3c95488a716b629dc33c8adb153e0a8c33d890d134a2ff452e8853169213045248b550fb231644fc89f51466280c43b8dc50c5a18bc29a8c1f0502206a524c77500aa130442a884f16b221445a887a30dca0a8c95488a716b629dc33c8a9f15b619ec5fe8671169a214c5a4854d14ba4aec39a8b530fd2320462c89f713f22a5448e8a3310ee3714307862d0c5e0e2c1b28607183e2d1452483a1070205045958b471892480253bc08510aa4aa44538b5b10a62d242a6836f169a29dc307860309822a4495788951a4a1fa45aa8b530ebe1ccc39a845505763cac26852af90aa213c5ac885116a21e8c3728a3f147a247466189f51b8a1e5c1c5825925652a4642a884f16b221445a883d9136a226451e89f518b21f643f48b5516a61d7c39a4a7790aa213c5ac8853169215344288b510dca1e8c6b39293146228ac6a08c9d1132225469287e916aa2d4c3af873308ea0cd42cd436f90aa213c5ac88531692186c54892af145632744ae8899112a17d409187d90fd20dbc5aa8b53168a1d7c53b8388a55f214c42a8b49109e2d6430d88511ace2d42548c855109e2d644288b5107b22a4444c52a990a621545a4854d109e2d644288b5125524abc5ad88bb0d1e1a4434288a920be2d341ff83fb0c362d145a38cd725630bfc7ba8a30a55f21544278b5910a22d449588b5313122d543ba92aea5871a0c82f52af90aa4ac45a9884f16b221445a88989255d4b063a18b2aa57f48bc95ecd5321094ae63f48e18a5634aa442a92b111a21d7c39a873308ea149c95c868720be4aee15d8ee2a57321544278b590cb6214c5a4854d10a22d445a6861b0dca1e8c6b39293146228ac6a08c9d0b360cd444c52b190aa4aa44298b490a9a4ac45aa52b78b62030a95ac22b03d14ac642a884f16b221445a887ad0cb6214c5a486e51a4a28fc51e891d198627d443c887715060e2c30d825906d21d945a68b450e6a1a0c34389b507014aa632d885310aa2d242a6884f16b221445a887d50a564aa49588b5b112a28fc51e8cc313ea359c30d8b4d0d0e417c16282cb0ff62d545668a8310f21b941c5891d25670e041b48b44a56314ac348880320bd4aa629587d50cb6214c42a8b490a9a213c5ac8adb14ba21445a88a9f16a61b8c95892b316b61a4434288a52552417c5a68b55058a186c3d68e3d145625747b685f51f533ea45a252b390aa2d4c4288b510dc61f544278b5913122d5444a8a3f152a389c39084750bc21dd42a484b508b2362a958c73d0e7e4abe5aa92ad8bc24aae4688872a55314ac34887ff20bd4a9e3ba85e109694a8e16587d507b221544278b5910a22d443fe86e520be1e8c1fe8401033a2d1c5a282ff0726246c505891d13f228ac4bc8c5910fe0dcc26085f10c1a2d32889c85310aa2d244278b590c4a4a8c717911310d621b425a511390aa213c5ac885116a2214c5a4862525462d543d6854d1156229c16591131002417c20086e525414a9617f9292a2271f5442a884f16b221445a88b550f5a214c5a485ad0c4a153456d8a5d16a61b8c39f8e3d252628c45198a951362389c7408ce50ade3a2c889881903ae027c1539140a547214c42a8b490a9a213c5ac885116a222e462788ab0ffe1ff4372905f0f461004950d2931f6f0bfc5a24daf80aa21544298b49169616b42a6893908ea164432d86670cba3edc5ad8b4d16aa22e462788ab0fee1ff451c8491033a36ba7dbc85510a62d242d68475194e24e42a6859701b621544298b490b5a11d44278b5910a22d443d68efd16b618942a6856f016a038c58885e7023a128c0208873165622f47db4e2f90aa213c5ac8b5510a62d2431286a910a22d443d6852f24e62d346078e2f25114a7e60284d4a51316b432e86b6a227214442a8b5125122d4a51dc85310aa2d244278b59081a1cd42438489058e2be45a581a1032e10045a28393147602d408d9112a45321544278b5910a22d444c48b5b0e7e1eb43718adb14ba214c5a48a9f146228cc54a89b11a82389c7408ce50e0a15bc646845d253e12d423a85970e421644393818f01361f8c914529f90aa213c5ac885116a21eb4435877b114e2cac3ea8ed0a53b214c42a8b490a9a153c5a58b4d0b9e1a5426a529b96fa2de45bf8b7b16e62dd494cc6e3252f18943d692958a9a4a4e8a88876a5230cfc596528596ce07d45964f2d90a63cb2691c60d0c0605b40a544d590a6214442788550b42168c642886b09aa49b49398d230a42115425f9285115e06844da911105860af494880f100823a740f4821300ca1342948c0550b42168c642886b10a62144427885501ee010c88e8017049e181c10884f1251f018432c5285909e16842d18c8509aa348c22a8521117a21544509285251b0204404528b96d61eb45b35285a2220b14268806300ca13c41eb8607070244b6058814a990b01544559247114d135602e85a110a213545668c8489ab1684290845509a9444e5a3834716213216428884f0f923212888c0550022444a642c85500ba348c429926110ee28ac4289111178643fc5a88bab0a9e0bdc6425111a2220174691885324c221dc5188e2710d611d442884850902152c23984bf225a2e3c9448b90a25b2154429805d117a498454a8e27250a010443b8a2b225a2d4c935c33d16f9) (ReplayFast.packedGroup 6 0x3a7e42a884f16b2214c5a48625258d38be7218d6688232154954868d16950db642a880f08220db42958e2f0ca6202c3b2808105921ce42448b4b25521a92717c41106da14ac32d87d510aa213c5ac8adb14ba214c5a4885116a22a7c4528a3b169e18947178d67100628cc515905f13f2257434f869b033e317c5a58b4d04b215346d0838916890db620887d510aa213c5ac885116a21e8c37288531692431c1b6924911762d2c455854d1d3e359c9498a3114662a547138e810bc2444c294851f10022d4c39f8ce51d16486c40c823508b2498c59551138596215482f84011f6d3a7e1658855109e2d644298b490c1e186c9598b4d14931494303819d20bd0db642a884f16b22d6c208880f0ca6431c3ea8adb14ba214c5a4885116a22a7c2f08c051696153488984750a52120c40582a3058a0b2c1b6860f0c5a18bc95984c109a2316495784ed13f2225c44a86d71466064433c88d51b8a2ff474f8b4686db01544298855169215344278b59218e10443ea885116a21e8c3728adb153e359c9498a31146628ac6a089f9193a316462f8897112a4aec26081dd06da19c433c8b45169a2ff41c083890c0625540b5863514920992889c85310aa2d24208880f0ca6431c2f08c05169615343b2884f16b221445a886e50e720b2440585250a3e4acc25a84bd08b2486c754874d0b622cac0208b10a18f1044407885110aa2d444278b5910a62d245a786251ace28ac64e90c716b6194c6f090871695431e42a884f16b22d3c4288b5110a62d243128d67146a28c44d88411101e38bc401880120be05f448c8b4b1b5e431c88949198b9e4a7a359c6251ace28cc4fc8c5f18b228ac4ae8e8114622a5451a87a30dca486c6e38707102e206422e81d504f214c41528ef317fa25544ce901911d230a42648133017241d41ce86b3123138be42a884f16b221445a884110faa214c5a486251ace28cc7408a311c4e2a543d18b530e7e3394745881903d60854167823516561dec1274411901e214442a8b510dca213c5ac8853169210445a989890e7e2d6c94e88a7117622f44368b4f168e13543128b4b1ace486c2a685ad1c5e1164914529d882221544278b5910a22d445a9898916b61cfc40792830f461b9452e885316922a7c51d8b4f253a18946b3921b252628c4519845908ba2a547138e8113f2339474587211032316462f81eb03ae09e410a8475046a130412c81e908ae07e450689470132239251dc85524924aa45a5441190aa104451d8b5a8823104442a884f16b221445a887a310a62d243b2873308ea422c5a592a9169e4b262d68efca58f2d3c30d92a9169a1a045a54a3b882228ec45492c58eca4b060d287350e664ade29389b49477214442a8b51109e2d644298b49117621ac5a787330c4a359c51a908b1b5d104642a884f16b221445a887a308222d6c45388af117622f4435886d169e2d1c51d8732882321544278b5910a22d443ec841118b213049598d67145628d464e876521161ccc5a592b71b5e0d945a752b790d61ccc42a87d9112e0f846d78b4711aa2d3a959c855109e2d644298b490c1e186c8c1c6031699104642a884f16b21f644288b510f462b6c52e8853169227e44fa8a331482280c71e8dc50c4a422c5a78b4b06ca225c69288d50cf22d1c86d841110352a4642a8a9116a61ccc435875f114e31265aa87d916b52a4638c87e92506313c5ad4a7784da214442a8b51109e22bc1c08b5b07ae248c0f492b5042a08945a992c11ba5248e0f1918304250d9642a884f16b24aa44298b490a9a2b6c52e885116a21b943d18365147e28f448e8cc313ea21dc6e2860f0c5a186c3178b4d0c0613043cb8c59056207741b4827b1b66254c132436580aa21544278b5910a22d443d186e52552229c5ad88531692153456d8a9f06ca359c9498a3313f2248c44a889718b21e4433c86710cf613041578b4d17fa180c4aa86390c6a3124524c27500cd248e1b288552552229c5ad87d90fd2248c5aa8b5301021d7c39a82c7149229da1b2c8552552229c5ad86a9109e2d644298b490c1e186c5a6860306ca1f643f492b316aa2d4c04280810ebe2a444da873486cb015430792a910aa214c5a4884f16b2186c5a686030982181c4288b510dca229c5ad86a90a9a225c62c83d913ee27e448e8a331b8a0e2c1b28b45028e05040a483811522417c26784cb00fe09ac03352b390aa4aa44538b5b109e2d644298b490fb21fa45aa8b530ebe1ccc491860f0c362d34301852108aa13442a285e10dad248e42a92a9114e2d6c3f48b530fb22d543af873308ea1fbc3f8884f16b221445a887a30dca214c5a4854d15b6297454f8d67252628c44d88d4125762ff449192b306060c0402688e908ba15b495b8572a57719ec44c818d0b354ace02a8855109e2d644288b511ace28cc4fc8a31152a1b943d188531692153494992a9114e2d6c3f48b530fb22d543af87350e661fc452e8a9f1292255417f8b4506060c04474826508ba1e5c38584c1098e07e45a682330c1a08b42438147002529de02a92a910aa22a45ad884f16b221445a887a30dca214c5a4854d15b62a7c1518a770cf219c433d8b4d17fa180c4aa860f0c7218d46b3929300ce28cc515827513f232749598b5505c231243f48b530ebe1cd441e82c1053e0e047db4c4998921e42959c7d91506))) (q (q (ReplayFast.packedGroup 6 0x466c5a452a194ba2b6c5aa90d31336140c0ed8b5717e22d4c5a88a9d0dc61eb431486150e0a467494191fc848f4a7c50c896f0bda229c0ed8b5707b24a841fe83f907f6109c82f8b4505fe3c441a78b11090e1ccc123875d0b42171c43142478e661cec3ae8215048e218c19d920701b615f408b52a1a53e28847408a1b198617b445381db23722d545ac88e3168e1aa49508b4508020ffc82f921d0a062b6c52e84870e661d6c3b48b5116561eb486d8eb0a53f17b445381db16ae46e45aa92a916a62fb445381db16ae230c1fe83fb20be4a7c90e8868a553076c5ab874510d22fb446183fb253d17b60ed8b5723722d545ac87d50596228486283fd07f2417c5a2851f1002149417f8b5317e217b48c1ca1b10d24aa494f45ed8dd61e7c66189f51e9638f43c785ed0c1e460a954c869069e16ac58892a3838e1b7a950ca1b198634da8dcc1db16ae46e416587fd20be0ff45f6529f969e076c5ab85ab0b7e2a4c2d18b110b4203cc242905ea4c7076c1a48b56a43b1cf46bd51b9914e2304862c1db216f2fb45ab4fcd8ffa229a7a8c041096d222e170884091130ff41fd905e906722ac36284368d9f0154445885716a2076c5ab90b716a61d04367865b106622443cd8cf5038a1fa421d843505de0f64595889d147e2a547138c6b046e3a2a419c0550c961b14176843a8d9f222c367805519ea22240e286dd106610ea367c0551116215c5a881db16ae42dc5a987410dc621645a48adb14ba224430786370c962d34176854f08763d4421981c70d9e1b441ec8b11218a21142de87d514720b2c2d0905f1696140c338889d1d2a28fc23b877913623504713891d165615bc8dc8e8b013e3f32445c88b038e2c440ed834f16ad222e02a8ca90a8e222c44686dd243a21042959262a53b0fac44e526388723d44165905ea43b076c90e8b56a16f076c5ab90b7243b0bbc78850b7a16e1fec3fc905f037e1d842a488451116222421b81a50db93d4602a81bf087610e44468ca9034a3d4285bc761216d45de344868d20bd431602a8889212a192a85bc055216e222c67a8889038a152436e92c1086942de02a883d10760bb42a3864b1952224207ac0f500f5405e31286670b5a153451f8a3d148626c46a08cc313b237dc6f6859110ee21ec8e5845f02be11e43dc921c9f53210c41e852f0f36431274fc6071699396651e8c0a9b5f0fac17f833a952303bc03d4a3b90ee0dbe6a98d4686db26245aa4365814e04d20edc85503b60d9451d8b4f06da2d544278b5910a22d443d1836f0a561ffc82f869b169a303c42a836503b614ac1b68b550ffe417c34d8b4d114a1f544278b5910a22d443d186e5146628ac4fc8fa914cf09643c8436f90a621545a48a67169615340ed83651d3e0db45aa88b9109e2d644288b510f461b9445481a515220dbc82f4a9180aa21540ed836514762d3c4298b490b5a3a7c32d836d16aa22e44278b5910a22d44293851d1cb21dd441d8299228e019c27e84b50972179c0218b1105de2d1c0d9903f1acd299e42a81db06ca3a7c1b68b551172213c5ac885116a21e8c372885316921a5434e869f169a417c2a7836f9d864a821b2c85506da2d540ed88b910a62d2462788ab0ffa1ffc82f92a30342153480b8b4a83b721544278b5910a22d443d1885316922d6c1b781db16960d945a786250cce16b47178efd0faa11d4548436590aa2d6c0ed8b4b06da2d541b7884f16b221445a888d10a9217848e183650dae2d1c3ea860f1ace1a8e8bb8a2a83b7076c1b7885506da2d542e785a30b42121482f81950d46299c5a746a386de173c2d1885503b61684242905f03362d6c6028b530fd2213c5ac8853169221445a886251c5e1a8c85b4a779b6e354c91746a38c1a181c260860f18b2315c6b34411844e094a199c0f5028a02ca0edc1db10aa213c5ac885116a21e8c5ad8853169210445a7862510ee28ac64e8a3506da2d543518b530fd20ccc6ef85cf16951a8e8138daf1d750cce42a8b5b03b6213c5ac885116a21e8c4298b4908222d3c31288771456327451989f91462389c040836f0fd2320462c8ddf1c5e0f642608b4b0cc216842d18b4d0902180c306816d01621964691803d00ca29da0edc855109e2d644288b510f462d6c4298b4908222d3c31288771456327451989f91462389c151836f06da2d543728adb14ba2a7c3ea87fb0f22377c5a98b4b190238bc0c8866b0b9e2ff42d0847518ca076c80c83332525104620887d5057e0b1416586a2a453172c2d046a380aa21541b68b5511a20dbc5ad884f16b221445a887750a9217848e186d7108a2d1c3078d95053e359c1c08a2b168a32746db441190aa0db45aa88d106de21441b28b4b0b96152436b877500aa210c41d82e11b290dbe42a8b5b06da2d544298b490cb648a493187e916a61d7c39a87332582104404091e91b360b0435192a916961a045a6854f06dd1a8e29388550d4a1a8c2468f73141a347c5a2441190aa498c3f48b5324520db45aa875f0e663a7c4278b5910a22d443d18411169e21dc51a90271b5d104642a92a908222d2c344905ea4c73a7c32d8855109e2d644288e2f16a148a674f865b10aa213c5ac885116a21f54717511387d6431e4c28a3d11393ea642988551692153c74f865b109e2d644288b510f461b9456d8a5d153e25747b68fa92211) (ReplayFast.packedGroup 6 0x46346d987f1121943161af8a19193a0ebc5ad83d919811b3e4088b4b204a29245a785d50d9d40961af8a19193a0ebc7468b5a8d9f0d7c50c8c9d075e2d6c1ec8811169645bc5a68a1b1986076c8128b5910c6226432d90c50f361b3c387887716a61cd430790d9136943160ed83af16b60d7c50c8c9d07b2409444c865b112e218c4088b4b14922d3c8b78b4d19021f645a98b550eb6152439a883b136a1b3486c502590222d2c5248b4f06be286464e83af16b60f6481290bb9902225c5a987d916aa1d842a488cb1075409602a835f143232741d78b5b07b220445a5916f169a29245a786371106225c44c87d90cb62d54303854919ea34ce0b386dc9a5b05041c34a4986be286464e83af1a5a2d6a408ca491022417a524c35f143232741d78b5b07b20b2c163902521751b3e1d78b5b06be286464e8d3286bf0d7c3678083010a0ebc20481db16ae1b3c8628b11010a020c2d583af16b63c445248041090a16848bb8efb169e1de43b987690b722d545a88b53169226247ec50c58b5616fc2db8b4f16963a7e344924e8d9f076c5ab88150b56076c5ab86cf0342065c711c11f17d7010478846cfa0be26d415e81db16ae0ebc5ad8f1117da0fd45a286cf16031de491c4a498b562a4c492c1c70ea7010490346cf96aa48e417f81db16ae219c3b9876900822d445a9824d0fbe1b8c4c481eb18162d6451f8859152a24745a485610e110d7e02a835f05961b3c5a581db16ae204451c905f0a561d4c2d0481183b62d5c0d281a10b461d4e1a785d116210d7e1af8b4f0d9e2d2c0ed8b5710d21cf43a98b5317e21d2474f8b2b17d614fc4088815869e2c42408c5d100822fb490082ef084e095408f81a113691d4e3678b4b03b62d5c43487158e7a34021afc6cf1696076c5ab88690e7a1d4c5aa881106be2d4c6ac92c10e6a26d40d0834f0b461734588435f83b62d5c43486cf169620443a98b550e7a375c3a48b51165615242e48beb0e2a12fc0208b1106be43145a3481180aa0b2c8bb85c90b42491c2d147538e7a076c5ab880f17e234042e482cb22ee3012367c1db16ae0ebc5ad886907b220443ea8b0116a620545a786cf16b2225c51e8cc30ea61d2c5a88a491c791d4e0ed8b57075e2d6c1ec87d516a620545a786cf16b2225c51e8cc3147e26c41658adb14ba2d543fc905f034a065c7118b5110ba29245a488771bda37dc43d87ab0f52057c48289251cfe26fc2318753000a0d840614e2396b2076c37a8d6710c6183c2ea85490db11b3e16583af16b6076c5ab885716a21d2c5aa87f91196152482f86cf034a065c5a38e2306be178c58848158faa0ebc5ad83d90cce226c51f8d41102a2d6442c885716922d442a68e4b0dca0cac48e481583b62d5c1d78b5b07b21f54333889b1486276451e8cc3147e35044d882cb15b6297440a8b4910ba2d443a58d6716aa183c30a87f9169a417c8c1c1a521b3067430348158a9a18942c888770ade15b435b887b09d2205428385370512057c86c4b0190221f540ed8b57075e2d6c1ec8adb14ba375c5a8885d10ae2d245ac854d112e28fc51e8cc313ea2c043128a49169d2c0671389b110ee15bc2b6887b09d20a240af8db3120a254c73f84630de23fec21f84410f321cac1b4912e9493215c5ac885d16920b2c307861b169a2c04524860296030694961481183b62d5c434881116022d3c39e81db16ae2fb478890c585de3b92580cb010f36076c5ab83af16b621a439e83d90cce3a7c5a992c10e6a1ccc23a90c516b221645a48d458a9a3512862c3af16b60f646838a3d198621dc607860f169a181c243819d13693a7e3cd83af16b60f640ed8b571bae2d4442e885716922d643128d5519012c060ed8b57075e2d6c43488110e7a0f645f5852f0a922d3c3338b0116a6375c5a8885d10ae2d245ac86250d6e33f46834b018a5e4b0439a8733058e146c82f819d075e2d6c33381db16ae3c445f6920107ee23345a28b591592290c4ec91cb1602183c74f4beb83b62d5c434873d107620fc2128bec90231cf41d78b5b03b62d5c5aa8bf10e961d4439a8733243a2d445958227136a217442b8483141a06840ce819716922d64059854d069e02d45888041023e178c5a786670c4a20442b743af83b62d5c5f588a51146460c347869d0a3a2a4c95983af10d21cf4960883b17e10ebe5f591830d322d3434e8b4b0aaa076c3478a93169e196c1ec8a5d153e286c50c897712fe34f42ca90c5081a0fe45a2926301d20bfc83a89851f9e1bcc37287850f0e23bc5a885f306e2260442e8f3305120eba959c79b24c53e867d080c2a55f010425c526397d6460c34e8b4b0d322d342aa81db16ae1a3c5498b4f1146229486283f9168a0bfc9318a1b10d21cf478892c117e20bbc50452639986261460786e516b2215c5a8518383b6460c5ab4beb83b62d5c5f5918391122fb25f5c1db16ae2fac1238c3f16aa140c042885716a2498c5a986e303b62d5c3a088591692297454f88b707f2229c5a287d50a3e460c3ce82ff19ee27d47dc89851b8e37048fe87910a9e110c8ce92a984c63d12931c24724c62d1c45b83fd07f6229c400905ea5431da4791529f88ea38928dcc21b043e07e22f6ce3d16a9091e123929f143627d46618cf70bda229c0ed8b5723722d545ac8bed11860ff41fc83fb169e417c5a292a110ba)) (q (ReplayFast.packedGroup 6 0x236a9cbc859272b1c4423953938502411a9c8c877102e138c823538f828205d41c351b5a36a276a9c6c2c708114e2e0cd80b101f94e265e8861b17594e1e031806507a94e1646b92a2a70716e42d78bc10d022e9a854c3e721514e061048324a687004c9a1510b91ae442a933c6eb24cd4dfe3d68deaa6fb0bbc3b18254a0df4534837537b9bee15b42a78b98a6f3119425c937789da115a9bac1ff082135f62a48d7ca6e7152436e53718aaa19742d98590a6df0c1c5055349844e4d229b6c7330e761d74116536b840a0c929b4c75d0e693e560968f94a6cf0f4c25c53618d3e4d829b2cea1191e1a7c34e9110a6c71d8439b53618d3a2be29afc9d10f3a43a29aec39901124d6e87c8372a6b324c409a51bf8ffe46fa9abc5c3249d4d560f888e4a6a71da497053518ed2093a9a7c2e304994b8640092e093e71fdc4f9534d891a00f29a5d2310e714d263ae8738a68f26544825345857a21029a1c011002a283a9a0c52b034a0b2c009533f8ff21fec888533d9296241299dc7f7118222b2533ca6707014ce616c8edca66f1234247801100794cd600a80110026289a805ccd706e6183c805533384aa094c14a82f2a663330c607532f998a335a996c80110064442995c4850b4d4ca6192811702e20732993c2e5107d33fe67f86baa073153475c4e7385760bc2529c7f12071106e1fe88a8882f16bc2a68a5325b1103e2d98625082e103c43d44138826341a207c667081e106c7398d06882f18943338a2b146a32744ec8d07082e1ae2990c86925b238ac2d58b9d176e4c84992c34d16714c86990932386922dea990c0411afe071c0798ccb019a4c8417182e92222019c24286890a7a12dc27d86d8a64301046bf80f1038e332c066932301b6093410a932108620ec46d78b66a64708140ff806713b6150c2408465096d4c860208d7f01e63a7c4da531f8c3617e298ec08500ce20bc17a931b8f920a82417c837105e0a8298cc3c50786019a98bc5c50b414c561a78349162926ee3f489bb1ba5414e8298370a6271eb443b5311947e28f44fa891d261f0da43c8530d8f0a17ca985c3db06e1316e62d8a1aa613107c45286dca60f0bfc505530586862d2a981c80311514c061da83b300cd4bfe3ad8e6087830f041df8066a5fb130c61052fb87c22dd297cc6e51b8a1e8c73852f796660d745ba52f584d60e02979d2f116721d245e152f18e821d3c59d52ef97921d3c5a051f1977a18445d8405580aa47c28fac05523e9002e02a800a8f8b01543e2401380aa004a008c0550021005602a80148f9701543e5464b80aa192a6cac0551b2933d602a8cf499df01546774ca980aa32a2612c0551849314e02a8c52808701540214a3980aa28e2033c05500cd4bb614483a8a5d74ba45e4884f178d4ba642b885117b54b9e0ed8b5725cb217c5e34be58aa2154c61a49258b562f942de892516314b8e02a88b707f222a44488381070622ac162852b1eaa17f4008814ca5c3121c39b52df80aa2be40088015002600f439b52dd8dc61d0438252db80aa18fc31d8066a5b316bc434521f8dca487a96bc29b04214b5645f8f4ea087015400a90429b87015434c869b1b854b4e5ec83e116fd4b4610d8bb8877701541dd52cf853e0a7419252cd8c4a359a965c1ad0cd240fa963c0550eca12e425a85e700854b0e2d085a90ba203da412c8231049412602a801520914aee2d592b397e6498e1a48b7c9db33b6440b52478a4a48763068c930c0647be0b68810a38302b407b51b787fe0e0416288ae9eab06947aa518f859208b28bbc019002e11cc03282108c8f0154322864700cd44b632d869921762f7a86cc89b218b38a474550bb8fbe025c684502580aa004c0088015138d3f4e51f89d70cce377c3128f49236e1fd435b8ecd10f621dc5fe918f0512307a6bdc8d3238135de00d826e99831d9c39a4915983e23a405c81291229321e3b48c869493080475f4883900622ba408c19b22590d7e36788110a4214941af8a19193a076c5ab83af16b60f64640889716a61f643998b550ec63c42408c8110d9e0d7c50c8c9d075e2d6c1ec8883169a292429386030c6e32045a78b531a0e123c5a54a4986be286464e83af16b60f6464088970fb22d4c3ea8ebb16a9220e367835f143232741d78b5b07b245bc44b8899169619845a78c810fb22d4c5aa848f0a8247ba408c1db075e2d6c1af8a19193a0f6444c865b112e1b3c64087d916a62d544088b4d22de19845a58b4f1ab2123c2d087570b82218a408c3af16b60f641af8a19193a2d6444b87d916aa32045a988990cb61f543678a1b198620445a88d670c1e180c2908eba90230ebc5ad83d906be286464e88970fb22d546408b530faa1b3c3ab8d7a8d9f0d7c50c8c9d075e2d6c1ec8811169645bc5a68a49169e40943678633218a225c0ce89b519021f645a98d7716a91b3e3678811169640945248b4f06be286464e83af16b60f648b78b4d14423a040ed8b5721b243140ce89b522ee2d4443190bb110633043cd86d70a5e15245aa874b1fa542ee1af8a19193a0ebc5ad83d9217545de1af8a19193a0ebc5ad83d9190201e45a950c5a18a181a86cc05503b62d5c5a485af06be286464e83af16b60f648b78b4d1436330c6518adb14ba2a7c30786390c6e18d46fb806716b209d444b887719ce226443d84e90cf6) (q (ReplayFast.packedGroup 6 0x327444c9413a7062e5aa08d3f717b923767c1865b0e7a1df442088dd0d02503438489dd193a2264a07cb43170a0d745ee540d971a2e745e593eda7da16bc9fb540b85fe44a2117c22f281306940ce8604845f005c0a5860a8407080c117940581060214205514d900e0d645964247848e3dcc5b88b6716d226245b54fed82d2052a123cf7316dd08be1178203010a020c00b83d908b21cf434c8603229a148429285190246052c0b4816710b212ac25684710b421b644308853048e229c7f68f83280a1df417b8ccb15324e8c67b89771a562f6ca03cbc91b822f5a695cacd1a561c145b354059182100a8c4c2f91a553fb600b873d0ec21da407e918915324e8c67b8cc3280a3fb45ed8dc117913fb65668089165a3fb45b35405867e2cf2117c711045d500e59d8b7d06a22d4a8e2d1c510d105be08e811f02de035aa00c34d16614ffe5c8854d17414ff63758b8ea7ab2f6c9dcc34d16814b469688b36a63b2e445aa8cd9164544b65b0854d16bd3eb625584950b4108be10180850106006c00b847307a6018c0a5822f08153e2e38288770c134ee45c6422f8d321822101c0851f5a45341be82030e261db43ab93d484073eb43ba8fad0ef244b48a6885904061cf422c8fad1f161a4c341905506fa02141ec822f03d64c749fcc8611e2108be0f48761045d4c765e38bdb17462ef490f8d171a0d080e7d6912d229a0de442c8f8b02820df41ec84590e7a180c26585210a32019c25587610ef24fe436b88d7263a080c9fdcf311e464fda9fcc85907b211642d0905510c23c449fbcbc7179e2f6c6408d171b1541565ee8bdf20aa21a461d8d90a7eb4fcc44b53ed9f064fb49f99223201d4fce3f48bc29f1745340a0808501061cf434c93eb0a42146425584ad0ec21de42d08f83045e3e2c9f8c8bf0dad3e2e00b80fd07f20df422c81cd10c2161412381e9231207ac54c93a319ee1c247c5512d9f5a1dd47d6876b22594fbe4348bcea25b3eb400d84590e7a11cc1e980650ec21de489653e9a7d22d6a9f6c897147e2a54676870910d22f1a9f5c6990c0544b67c1808507b2182c301837d0cb61a4c341869917c608bc0f481eb0426216c9f5912d17b6488c5e453eb97ba488c5e553e997ba2d0c5e581f5244544b644c8a3f152a33b44348d8b178d3eb67d6885322594f9e3b893d4a7cb086c4dd53e397be2e943338bbea7674ecc5ce53e19772199c5cf53d996860cfc5ad539797b22e843338bbaa25b3eb43b78fad272e006c22c873d08e60f4c03284f5092a1d943bd912d27313e765a18f9d16b54ec65eb8bdf174a2f245df879d0e0a345c6f04f838dca3e0a896c6830d26196c1ec860b06fa4f840f5821310b64ec45eb8bc917a22d0410d912ca7632b349d893bb113228fc54a8e270e1a4f629f0c08527a94f765e08b970b5a2e9a9eccbc31cba2ce29eac22f03d14f465ef89bb17a14f0e69293bba7762e9a7d6c7111f59486690c8bd4a7772f045848b96a4332e4c90c8bbca75b189473d53998ca614b27d6d397229a4f44300851909563eb436b86d9084e4e627d6d397275a45341be837927a21804265814100ce12ac9ee84ad10b211649ec876910c24eec7d64fab9f562d629ddc3d90e7a2b349dd8a9920aa4f0c0f593d51e224f365d1866717794f0e042808305420bd42119206a7772b349ef83d90e7a4f3456693df07b21cf49e1835f1b224e6c33393bb166e07d45db53df967a2f541ac8b54a7bb02140418ea10efa10240fe93db85d20a829e8d3ad229a0de442c814106fa4e5c04284590c06196c3498683095612b42368067276e0f6432d873d159a4f249e893d98efa07f4150824503d14f5e50d8a1919ee32746928d90a7a32b3432d83d90e7a1da49e68a9927a207ac82a93d5913228fc54a870d27a72f9c5e35055978241545ee53d1802e0a8417a8423156a047a9e6d3cd03d64f0c6c8870d178e4f3e6af8898a79b0a8416793c31b2222649e5ca411d021f6440c53c997b22f1437293c791324f1668b8704a787277447d8c9d144221a47448bdca75b4e5c00d845908e60f4c03184ab095a12549d653c193122ee29dfcbd717b64ef65728bc8a777364438693b38cce2eda9d6c083002e1cf4301860b0cb61a4c341852b06fa0de45f193b5275a4ecc43a885b1122035c1af88e1084e10340909061a0c24e8c67b8ca319b24e6a9d9c65b276e1df439e93b303fe218a9d9d3b310c54ee63128bb6a767196c9da801707b22ad49d953ad8ed24eb40f1873aa75b196c9da801707b21cf40f4938d156a4eb4448886327664ede5eb8bdf17b643b45e453b5971a2e5c5c890ed17254ece9d88be3275e047405a85710aea15343128b9aa76326b44d98c9d11f622646c853af81aa0c929d6c40d17c62364213887510b6047c1af93a319ee328c830939b19b22e345c889d116614e6e5d18b9d1b822e82830d06116522c948768b1ea72f006c34c939727361dbc00d8699272e4e6c429869927570f4c30153a9a7524eac58b85b517154eae2d685b116394ea65cd8b870b762c629cbc60309964e5a9cdc71127354e9e1a68b2aa7374e6c9d2c6990c06149445353a3943621a49d0c34116494e7e603887716e64e763128b78a7371a641fc8083002e238c30185210a320f4c8a685d50b42161425681410db203f408e81c8a733132c00d939710d6) (ReplayFast.packedGroup 6 0x2b345b58bc516fe516c90f53ab90a641864308837a8ca42da367c3cf20de06747f6820308b21cf430189df09de149422980850a4201fc13984ab095a04fc2d0806710c2214c1af88a70d9e100c4618425084e1084150812103d6083c54c93a30ed233dc6618f83289a5182367c8370ef2230410783d105410f3e1e99409079e1b3c9d586032832228c83088c9081141861e783d32756180ca0c88a30cb6216c43a86cf2812080c22c873d28664ed4a1b840d119e109c1af860b02922784a3d80150d264e2c5f190610956046aa3dcac109563a72a1bc6032832228c32d940911c250dc341947d28c550ce1e783d32756180ca0c88a30d9e50244668408a7d32f2c37293e8a83350cc44853ab8d9e080c1ec947b28fe5204a0c93aaa90b1d9c53754198cb6116439e9418a907004400e402d942a283c01689daa903080c367877528ff51ec1e9940907b2116439e948128fe180aa40c4590e7a4eac9c1801120861de41a69048a8ff196c9c1934328fb0054008904313b643b400e547b87a6502424a84590e7a4fac00a80112222495c50f89db19261e8c99a8c4d13ba23ec6368a2125b2410c3ba87650ef600748248ff128eb086c60e46cf879e0f4c10183d905960b1c1fa83ff05860af4305860302920de40a0807d0d9e216c427835f28cb2fb446ec33d17011b3e253849508b21cf42328067054207ac46e86cf0eca5192367c65b276a1b3ca3a48dd8eea1d843bc88dca8eb4ed4a1a90bf113228fc54a8ced27364b6483c43cf879e0f4ca04840b07a64faca37c60b28d700540088a8b08e551a65e486e527614e0e32d86930d0641545f18899147e28f46768cc310d22e4c5e38bdb259a2ef21e7c4a7092a0f4c101808501020b2c16382bd0c16180c25584ad27060f3ca34946d28de1a94427946aa8df233c448841f0dc151ae39d877d28d6216c44892d7049951ae213946aa8db2334420546987a6182c3019383079e101285fd463113228fc54a8ced27364b645e390bf17a9518e5d38bdd15ea30ec96c4af597962f646e08bdc879f02041fd88a31122216c1e7816b15ea11ca9c1c3d30c16180c32d83d908b21cf4a34946f270650663b29462a7af153473c5383895a196c15e82c7059612541ec84590e7a4ed436793830efa5164a0c5383858e0b2ca364fed815e3fb2367c65b276e2b34340873b1f0650449c18899147e2a5467687050d9d4e0e32d8bcb17b24e0c9eb87c6a8df0b1c16583d90d0a1a54a3787650ef651d45b78b9517a22f5c5a08ba528f30bfca3bc54d233151d60918acd03b64a44a39c2f726b951c6382912911f644b4519922ea8df116439e8be328da3e0c90c8869143633dc6619461159a3e2a90ccbe317262f6c5d1854d243151b624a873aa8d3020425684ab057a0b2c04284a7092a21044519469282e109c352946b8b4a519e0589467223951a64518404a8cf3fb409054658cb6518e3bd943ea8c32f2485f8bd6a8bf2b3443c545d97be2e146ee93fb28b72fe4917545983d60932a2bc98917a951565ca8e2b177d514e1a18b50a8872e5496c8ba4a7f736445ef526996b249a45c146cf9c562eda117d3211719080e1018d2b00261b3c1178713288508be117885327f551465bd839f16a1513e5e58b5b17b22e146c88bf91811511654a8d8aa7f71b3c117906f06f2216410189df0c06196c0a08d2b00260ffc1fa82bd05860f6422c873d288a21849fd943f08da019c0fe82a0a7f71cf422c877927f551163678203045e34ac00983ff10b20fd44ef86030cb60f6422c873d288607ac3b08769286a2184a278f11178e2f7444c8d17243d1b3e101822f1a56004c23886ce9a5706940ce94448d9f08bc429822f0406514469583d908b21cf442c88610d9e0d0ca0854518596125475e543d959a50f45e4544f97b62f248768bd6a89b2b34386944b90f251265b3839916a1511e5ee8e8786862d6a695c203057a0b0c16382cb010208bc00b83d908b21cf44ef906f0c06048c0a58fed02ce228c342869501fa12ac2568495094e046475e884110c2214c3678a991f0607a417b93a303d633dc4bb87091a5641aa117c203045e3a1c38994430026051c0d2944593be1812a21c2c7285f09b40f4534187fe10040094e87845e080c00d83d908b21cf423983d300c6019427a84ab095a125430181a52682004c4da826d07fe3af4a17877b0eea510442d8e86a883196ca1fcf83284a50a444c8a3f152a1c14566943d8f3a2f5aa17c1a500260af41ff83f504da26d400b942f10b6035c0f482130ef250dc07e811d28774c545c09439868e2c92a1bc6810c1623841bc8890a86b50c45ee543386f2182aa17cf830cb60f6439e9411285e1de49da9431113228fc54a8ced1c564b649cd824d0d0207aca0a8bb6a8630d245c2542f87b24d0446e81eb03d150b65e38b3f1cee2e02a15cbcb17ba1b94a0a542996722f0c6408e291cb9509e5e68e7716f950965a18bdf17a62f646c8821b13ba31b460e541f8fb238629f6d4111f065034384922313ba3274636941b11324bdc9f6858b1bc62e3aa0dcb4306ba2e12117c20328361c4c4ef822ea83b3dcc7888b6c845f08bca0f81a52839508e59f9421867e2d5aa0fc6050276507600989b5058607a2a0dc01b08e60f4c031822ea8333e0ca0894152819505e46b8840a82b196c384922313ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28fc54a897119da1c3411754eb8c1a0de41be873d07fe538400a852d0faa20043be8f8310c6081415082cf29cf50f4a638b8d173a502c5e354c78e0a23ec67b8a33140620646b38bd6a94350f4796939b0e0a48fa11bc23727db0ffc34c80149053537c2338828a7072a54384945290534e0c2028203184a0efc31b87790ec2129ca6f845108a6006c22c942b27da0fd4a0a801510b614ac107860d06fa20a29f6c3bf29ce1cf420483d905860af415081eb27da50365e38bdd167e2f3c95c8b80a7db3e0c9f6942924461c244ee8c9d298e1b3c1ae85b9166d4fb65e58bc1172e16e49115383840613ec3b0840529be114c22884a729ce1de425583d908b21cf49c1926d0c1a18e40a3837d06f2019c2d0882903d64fb49c2940c9a7734ec72e540d9f065044a0694a1244628fca5e94c6905320bc1509345105253a62968014a7071014a6f845308a2129ca73820309f612b42558459046f06941ec873d270608dc00a54e787fe100400a86990ffa14b2736cbcb17b239b45ef54e58dca2e72a15c1a52855538e34a94e11472229aa6fc2030afe537aa70c6950b41537e10194dd8e2230aaa6dc1a1222153661ec8f1129372f7459f8bcf29362f52a6bcb3f179e2f545c08b570f3e1f5c85254d59bbe2d82a69cb4316b60d5c59454d19ee62dc2a67c63900cd532e0d28693136a0054165873aa78f532c9e38876a99b2e542a68ba4a98f531c5cb54cb9cca17b2a64cb9316da2e8c5e78b570a9a37dc37582f921ed531e6408b8ea98b0b2c45344058e221012a61cf7316be44b473d54c19e462cfc5c0835116ad52fe5af8b9720222d22a5ec5bd0b5e2c62951c8c3254552ee17f9198a9734e845ab54b7803a2a9463a54b587320e4c5a354b38dc6486a556cf23155a2e02a58cb6719ae2dea9a2c2cb268951fe5498f7316ce2dbc5b6947f1d331e8c74c4405840615fc20254af97060d145a054ad96f60d1459c54aba4ae370ca54c015002600444ed8aa50f4635cc56854a58e763e0aa36d43d111a51a450d886917ce1c1447d8a3310ee2efc2d98ba4a8d350f4a52542b810606744ef860c91fb0814126488d978e2f6c90d8bd4880b080c27d845907a612542538c2b0032528c47e860d109e1cf444681a5080a102aa0ac2ed28d91016612873d05960b1c15e873b282a1df432d82cb058e1cec7c182bd05860f642028ca9054207ac102942b113228fc54a8709284f514c5e35415a8da1012446c1a50c6e309430788a3114a1a5434c8015136a0b0c15e873b10823e0c44682a103d6213c5f18f2d27361c2491fcb8d247e2f1a796c9e511f6329c5108869172637dc5d148fd840613ec25684ab1856129c24a83d30c1e0f6422c873d1e5a52ac0d288fd002a4e0c34186930eea1d94a34943d27e923f632d860f07b21cf411b87750ef61d94a128f8329522f5ca3088fd17a1413e59d9427178508de32d83d90e7a413c5e48bdf17b64edc37287610ef22f445a089bb046e5052827c2bd059602140d2865b0c1e0f6439e94ad0d4a1b0c420943d276a21dc8279462a95b0b1c165860f07b21cf4340873b0cb205dc0b993f528222b343bc81211da952ae10183d318560064a51860ca95350f41ec93f59f064fd2a53cb95174a2f6ca05c54d0b5e39ea9fac877146228ac54a8c9d27f61c149fa4f2d8032528c307873d0c1a069445188a50d2a1a6434289b5002a196439d82bd07f603f40bb81731f06210408c943d294e1dec7968b6f17922e545d2854d28153cb69d4887703b628c479689b11bee490aa53d3152431529667b8cc310ee5182a51c16d033a052aa2bcbc717ba2f6ca2b8bcea9432a54384949f869e2c7a101c711040552762378066a93751d4a4cce2919014f2661893c90c05525e0088523242152565b6949397b62f5484c8b56a9232f4472e8b40a13b427443d548f96e22e5c5ec8b4316b62f4c5d382f928ed5236a47948d1695523e17b9011225a2da4596919916d552365aa8b4516922caca3c8b52a91716a42d085d3223950ce5b8943317bd47ee5b491fb165952265f18683002a004499a85af143d521e4058db0a9032db45ea8b5705f21e7c9ae543397b242645ad541996da2d5c17c8372a78f1e7c5b54f678f3e2f62710c2f91c4134ae5c98b6d17462f3c5ab82f90a9a2b063758f6719011b3e6408b7c879f0214201420384060f6422c873d079e34ac367906f029221649e4860328660fd41fc93c70cb61164a0c8ac0a78f196c34993c6a8670f3c367820320de05249e488591a561164a4094330811520639e83ff27d6005492b8e6313b61b943d1870511f628cc603944d90c2417aa1bcaa510d1506634193c7a68600549e34ac188ce2b029e4c9df08a601fa367c3cf10b20f3c69583d90d9e50dc205941910a6196ca1e84590e7a4f244309447276e226451e8cc3147e2a54a26945f062a2d5c8768b50a8ff4a145a2547d96ce2d845b68b6516d6199c876547b96b2516e1a08b26a78f495c4ed86e50f464f1aa1bd4370d9e0f3c695840b05960af4253884111a60f6422c873d0ec25044430834306bd50de3678404a867119c03e4d2b810634aaa0cc08513be180a9d5ca21146621a49178b808d9f0f3c10183d908b21cf48378123033a1b3c34c93ab002a0044812925713b61e8c372870513ba25d4430918906bd4eae1fd93aaa813) (ReplayFast.packedGroup 6 0x54565648b68a86f07f412651b5802246d2736cbcb215639b28dad2571fe2004c8da9342987700440099515187650daa8cc34316a9545600892571fe2004c4ed801d0f5a4b72a88cba5172a2d6466c8b26a9db2dac7328b54a9bf2f1c5ed8bcf29662f52a3ec7ad0111519ea1e951aa70750f4a904c7987a250f401484590e7a4e8ca7695192706196c63c868128ce21843b48f83288e537c1018895147e2a543829452a8cf11649db873d276a1da4a318f83040642fc8a6889498f31164a8c93830cb64edc9d1943d0e7a54442bd886120de12b424a87691f06545463c905528fa4f4c549870517f2022263cc19f18f220440b39466aa234e8c22c873d08e60f4c24a80630956182c40885a52a214e0ea8c93a3287a116439e8fad0c06181c25584ad094e1da426089df07a63e0c041808510c25474a7586d911b610bc0b3814b002e511c11894df04064e0aa8ed5151f0650f482a93d304061c144ee8c550f1d54669d184590e7a5474a9285850af6218483786850d2a50ac24a94ff095a4e2ca8a811d153154567c1944b178e2f6ca4a94451461512ea1e8869143633dc66194070e0a512aa7fc80329e708a439d54ed87a2125425684ab08b21cf4a9394ed10c241bca79865b29fd53ce253849509561df422c873d0b42180ca8a89df2a2e53ac36c8083010a1cec46d81c52a32052aa76c45908e60f4c03186030c1634ec408865b0b4a4ed4a3194ed29e5549ea70952310c23f22a92c8af2a2e180aa91d43d08b20f4c30186852a432f8c90c8cf110d2286c67b940715a218229c1c24d03d64e0c4fb878ea8ff26245bf514d9a2e45329e0c089169d35ce32d93b5276e35cca3f94df1c562edc9e08bbaaa3f0faca3e551da87a116439e8c2b07a6125425587690c0653847c186852a372f8c90c946d10d2286c67b94610e0a1822a7fd4ff288d546600b822caa2f14944ef4d7397ba504c6b95515a0aa3dcca3e55138332047aa88d05517c64864a3e8d5f1591543e1f08b5c9fc73f8c1b8550d87320dd2a85cf731e462db2a84ce291b6d541e5c294fb96ea377c5bc4d3b8c0634ec3054fb785ee3edaa7ac66713750f461e88779283b216c7e453d59022169269dc19f1fd92f9e301885907a50f465f384590e7a0f4432d941d0d0e1a0425584ad0ec21de4a8293d5178e2cfc5ed8bcf1a76362a9ead50528fe53fca7a8f11240e071c68894fb27a954165ee834d1685540e0e391dcaa030c9479154ffa7f253ce5b68bc717b61e8c5648d1715a150761e88be70e7a12ac25687610ef253cc430941ca9e71164a798c2b08e60f4c031860b1b2e2044057811c9bb7376c6c554fd94663712a7dca3f152a25c46c5822ea9e753d4a7954f990d2471450d854d19ee2e746c58ba4a9ef2ef459285bb172551fe50d8a1919ee327432a914d11314eae1f58b6ea29b0faca3f43d197ce0f443bc914d11ae4eaca75514d892a12ac39e914d24d953d676a94de80af2f2c5ef805727f5453643085a1229a3cc2a79cbdd29e30d3c59454eb8956129c36b465596de19545e8547f9b162d9a6b9cbdd1ae64fea8a6d47f1ee645345b643d1a9d64eac301860713be13bc28c83d309561de4041808523d61b64430816707a2019c0a58017041e09cc41754ef96ce0f7c5bd54eb97ce116439e926d0ec21de47d6905528224534430947ea8232db45c083df2821537e5b683eb28213ef67de93d4a8df07d45ac4be780522f9ca588859219646fc1e9869b0d3251baa58c63d18552f9e25584a727da1254a708779095a00a422c873d17ce2304865942b0ffe52ae1738840a8571a6434d94aaa83700440a553ed8d0a22fc36b93ab8c6630aa5f3c73d21961a6c9ea845927562f9c9f653aba7564f529f6d06f1fda4e2c430811d15594eae22c8fbc97cf183c2028a31152a33b46c58bc717ce21a27decbe31f7a2f1c5c68b9d0c12502a7dec7a31b1623ec51093ab10d22db2202cd67296100a6a6f84690051080e3ec8fbc80531014a6f942b08a600a410184fb0c1e116439e87750ef61d949f6884f07b2506aa65c6830a59506ea12943d1f064fd4a3489e929214fb600d83ff07f24fb417a860d02da0df41bc80670542215410753a389f615fc23952f79f0628c45198a9513f21c145e28dc9178500a6a6f8469005120a63418014846f0b0c15e82a08053537c2338203095a12ac253882929be114422984050c1e116439e942b046e309431b864300524bdc32990c927460fd400a86930a594e8e61283bf08120b0c2d085fd070d4bdea7090c997c633c679690c9171a2e4c6e08b9080531cf43b48cf125ee2f8c014865b276a4326796939b247e502c8648bd480534bdc67883bf0036006439e860d06fa03f4014885b06be035c10782a1084604645f18f2d27d24e8c9cd8ca31bee2e2c33393b4805300a49c6873aa5ef532c2d04cf187fe005434c88010a5908de20294df2856080c27d84ad0956129c414845108a6183c1ec84590e7a50f411b926d0c72019ca7592f71f064fd4a348bd117ae2f7c51e8cf0a5ef1cf4a75888d0c1a0de41be801b00321da42d080fd25ee218ca0d832329db047476a541b864a0a8406a8423023d4bde44683d911b650d420486df057a072415081eb25ee083a446cbc70dca223297bd43d28363ffc38688fb1e5a28cc97b88770b5e2e52a0dd41b112e)) (q (ReplayFast.packedGroup 6 0x39de5088a1f13b6007450a8a13187716e472a472d8e220c843b0885b00521cf43969522942f1c44190876108e601941e8885b0052407c908873d2b2630ec50b83b1070239dc03e826e9cef0ec41c095931d220794a1786830c05285e3b4876108b2236ca0794eb0d060c7c4e789db003a39dc50b431f802608ac136942f063e0e0261dd5572a450c86388847309ae0f4442d8029203e484422c873d275e30ec3bc93ad0642415430190710d26004c136838107160ec4aca8ddb17b62d041ae8b82a0ab216c22c8f83101e41545f1958f1bfe008c301865b22be21a49f78b0317262f6c5d18bbd26531fa480b8dde86431c4401483d1203e1cf422c885b242211cc26b93af18761de49d68f83095a12549f5953129c2004c13683810c0637fc0f583209bff563c5f1870924463cb45c98bdb0c4a2ef2190c3b12b1e196c1c58be301fa0c849948ddb17b62e545d29455164e15346ff558f97c62f245ce8609247d4eb65088a1f139e27c403e89db005e270450a807f00f6284c3718e2b0b7218949d68a1b244615442a98ca31986471c2ba815f10f530ee9d7871107a2216c24a901f2422116439e877d187607fc7c1958f28ce180c83886932b21563ea7095229877284401c807d00fe01ecac68c9318754ebe388847300ca0f4442d84a70052407c22c873d2aae563c3bc93f1275e08340f28381076256629d7c45907a2407c42d92110e2211ccac78779094e018cacd91dd0762071c9d75599ab2a5664a07559b8e7a4fc4a0795572b2a56669fb959725724b6450d8a2119ee30dc6c59490a5732e7c59992b916e9565e5c78b3125722dca9fbcb8107c24fdaacacbc716720d745bd558f87a2407cac9871110b6125425392110efa563cac681ff0ca6532cac85593828e1a1c3025591a85e08948da558f8d0a180aa7ccbc7171a2e742d794f89ca7394c69a53398fae4ce2a17d42f00254fc634293f0a03f1c441e943d187a2213c80f4ac5810a2b12ac6c07d00fe01ec8da558b97a22f245eb8b41283e2e0aac3c98916cd56168088b50aae3071cac293d8a03f407c42983d0a03f55c480f83d10eea1dec3b29587048e561c1e895710eca1dec3ba901f08b21cf4aa9948d28495616ac2957ea3f728c45158e2723f556265e58bdf17a62f645cb8bc10dc6189490d558790aa0f42ac2d0111656560e1a58b10ab0336e459550679a76419c837501f87a256043b2901eab03213c1e8501f87a2214c80f557fa5222d12abecb3d16fe0d445aa557b96760d145be5579868a2deaabac7d71da1407e01483d108b21cf4ab88473092a019425587750ef6538480f88bd10aa22a49c391970865407e8bf957513c721544f18b8d172a2e3ca598b9093c7407cabc8bc917a22d045d28b590dc607d42a689e2aaf3557c51889b11d8a2e745cf94b31741278e2d689e2aaeb45fc42a95752aef2cc45b98351169155d680f862524d1407e59b901f169d55ce5018818aae31dbc1e8556faa422e3aab6d3d5174955ae5eb862517755486a908bd0a2ff22ec8bf43d18e220f42ab4c34d1659559e6518df68e5b53843968f1aa57b4af466b556599ae354c6db55598fbe36da997d32f2ab1558e5af940b16c155661ae9558aac32dcca058b74aabf21eca5a8b451b4e2d72a97d4b52a5e2d12aaecb9528162e92aadc8770f3e2dac66b8b7eaab32ccc96c8b309eb33dcc7ac55578d02180a800d0852002225232ad4911c521952816cb6d167e2f3c5c98ba305fe3974375854d2059457e50d8a191946327444a87e917a22e7c5c7915f1771555644c87e92a95541e5649506aaa71a047d6555196da0faca4d51fb993a302c8fd554f96d640445aa53938f3e34d471e87d91032205c0b184e3272555365b78b650c4a2d7aaa5cb6907be2df2aa3c1a32a8d55269e68bdc9a6f34dc5c055478336181280ad015172d546ea8d8894aa0f34945b554d5aa0e36dca6a8b64aa8b0b7c150554396ca199c5b0554196b60d545c25001a0022dfaa9fce63204a42149a1553d852e0f52a9dcb7317062de48af8b74aa73181c305869913bd54de5cf8def16410a0e40e8283102d54d65c58b9b169e336458e54bda97a2e8c5c985b1164952f6a5e8b870b6e2c5aa99cb6127aa3992a98c69b0052432aa97c39f16b954b61a48e629eaf05ac7ab53ada086004c8939257275a287aa95c2ff1d714c7698e8b5eaa5330745dc552783820462a58cf9315e5507659f834517014f565cd8625170d4c761cc8b48a16f4cf40fc4c799f063df2539cdb11d7a29ca1e8cc7929620f4404189df20e12f9e056803887a331e4a5883d108b21cf45f3865b216e1a143408859276a4c7485fcf8328c642fc1f58b6d16ce43b45b5531d8ed2507285bcc7929622f9c32d83d10052116439e90b70efa12ac256849510b211cc1e980630c164c749ea951fa76a3e0ca31951f217d4c760a588590d32506c42d917710b620dc45b82e311520b2412650b798f2216485b8c7929622f9c23983d3092a018c25587690c16052c40880170b4a1a94042852b14dd42de63c94b117ce0f4434c869513be182c69d885908b21cf4239946b00c612ac256876923c620440e6811910b63edc85b931d178e2cfc5d18b9327ae2f5298ecbe310d2286c67b8ca327364c746e08b8d19b22c7aa90c625177154766058b66aa3754543ef8ac916d5) (ReplayFast.packedGroup 6 0x1cf4414869508d220bc431c4672a4520be01684530c16050441486950d0a41c434c80150ec211a422c873d1f06119c6ff81eb08ca019c13482e105420eec4314829805a114c305814120e220bc52b84672792119439e845908d24fb400a802900ce09a43b4940f10520eec1c053c9a2be1cf422c814108d2119c9f6801500524f0c2328066a78709a41c048298036083c41450eb978e2f548758ad09053196c7888b5717b62e4c5ea879f0fb20cf47228b810c4a0ecc97a882917794ede1d992f4a763226469292d2a5eb09a4aa24a57905e00b4229860b028241c432d802908b21cf452b846508ce3644033838b070209a49f6801494af11a4016482f805a114c838860b14ae1d84417527787c22e02506cd4716f520be0a0882f08d2283423283ba941b1cf422c838b141a457e2329300905f00a422c873d08d220bc8af8bdd27f623ec510886910c2504a8afc38104b211a47c184590e7a457c5ed8bcf178e362c3d187e913ba31543c8515f8702119432d801b08b21cf40338269002a1a4c34184672912457c434482f8ef220ba8d2c6251c893cc61349531054120be2348f830cb6006c22c873d041e3cc4232846700ce20bc13480150d261a0ca224a578ec2295a8adc349069a2cba52bc02d08a6182c83881410052295c232806707760e04134828d214a005252bc02d08a6182c83884690282116439e84a708ca119c3bc806722f6295c00d820f22b6005413482e10541456e29590951e464fda852c51d0a56210252bc38b26025372506cbed2b3516165aa8bbb17422e4482a8e0316450c7e17193b6805b16141e8831f08b21cf452b838b005a180c30393c92b2213044ef837b0eca0efc14d8775010a4f9ca1e877b2b263dc2016c585109e0f4452b8feb20e20e2c2c2831f005200b4506869900263c24388876510d655cc14d877b04253c2645c8ec2941b161452b838b0eca196c22c873d141a1dbc6c8cf831e12080c44a8a3f147a2a54661945f28c128363ba8584805b3fac90884590e7a283403f8a15005a1dd400e90a528be1e7c5fc8c4c805b3fac32d93e50059295e2c283d1063e00a44278a5727924bd4ac84a5788b23fac90890711b2245fc34c8a5724ee004a52bc73d141a28545098775003a42944ed86e52436189452b50a5803a1e7c03e873d0eb21dc44f88809139e1f5c45490a522b536467f5860b028241c432d84590e7a1dd40168e91070209ac13680670026149c29586930d061cec3b7943d1f0611b49d88d9110ee182482a8d8b13ba279464e8ca7278500b67f592110cb600b49088a0f0e7a1d643b891a4a7cb1d7c3bb92110e7a283c8d2c9f127ca273a2c2d1a50ef216129dbc225059916162c283d1234a0c7c9db8891119a53029dbc3b7298145ee5ee941327d116168d287790b093c265e58ddb17bd16162c28711063e0f449db8feb0c160504838865b1e1245ec7c1802908b21cf4798942707023a44526826b285e019c349868308da51166ff8be32b1e457ca37944510d228c45de92cd17255376aca8f231bb62f6aa13c45907163dc46ed9426a76f4694784858507a245ec388831f0052116439e95910ef209ac1c0838b077e0ecc7988a171bb63dc28d2cf090e2216141e8917b063e00a422c873d234a196c7f5860b20e205049db94dd10b20e0474893b5145250bc349868317c6518ca92886927de2d5c5d182f720f554961018e8ea9bb0f44014831f1e121c448bd8585234a3fac30581410e7a41c4a6e93b78cb611649db8d9128be0e2c1c0826b04da019c009846d27db1a4c34193829b2328c45158a95193a3efc6c851a5ab2209ac1c083b3106d16168d28779234a0f44a9c814722f61c4418f80290e7a12ac2568495094e5384a9286990b0a46fc0094585a7da54e40a0814708b250ac1368381295607341eb806508e64e2c2c28119155952ae3ff88c1295554960149524a34b0f44a9c814722f61c44784831f00521cf43be84ab095a1254a7095250d32004c136959d234a20daaced539028e549434c8013044a0504a91846d00ce07f416e824cab372f6c6ed8bc6ab274bdca2f55918c06181c277814100cd45ee1e893c91fd64844508831f22f550b60a383889e131d843ad83d1063e00a4ac8906f028e052478495930ed250b29e5d3cb1a4950b6837814108b211b4033826b07020ecca0793df1e2250b2ac9c4592792196cac94f09aa4a1a6424a8f090026200c53955918eb60f4418f802908b21cf423983d3092a01943b4921120e2180c109865b2b22564cacc86930d0614ac9c1873b29ba3a42accd42f0456004aac9ca1113b600748768a0eab231a64784942f0e5e29caabac26b03d1390e1018e429ce31e7c7388d34aae722ac45486991d7e2022a98c241059953761db8836a8df51bc5a0542985ee39e29d7c07d00fe01eca4353ad87c22df282ad56b1721407e4fa87909cef0e7c69a431f90c20c7a50bcb7b07c250a2396c7a316f50c7ea6e84ab10aa0c7a190cf83287a0b6438288fb19ee28cc5018dc516822f445eb957517050b667c1943d17862f245e28b3916f618243eb82d928d255ca18fc71108e6019424a83d10052407c908885b08b20c843b08769142e1cb446c8e7720aa0c7c1d8838104da0bc4219431f8e7a56549d685a10d260c7a9d6c6e528cd41560418081028e202c1c481e70e75))) (q (q (ReplayFast.packedGroup 6 0x12ac253860f08b21cf450b9385297a529c7968d8b247e2e7250bc835005a1c443bc8fad0c1e116439e940f27ee285cacb940b2571412e5c0839f16ad40b66d38b509f5b0c847d64f8ba6022fb278ac3eb2265310e5998b9f0436342a4f2d4a72ac64cbcab049e39e9e1b34a7046d18da210da445c21b166120d62bf802c8d8b1ff445688350a59114e13494e887a300f401c85a686430c8401685fd0cb613ec01484590e7a1b1422986810d2a1a4c34b83d1095612543b7877b0eca1694888888b109e3c52445c9e3111630924f1c65902f20e0a44fd3010709114e190884f08a5218e2a690f688a7218c014832122fe1b1401685fd09f6183c22c873d07a21964030817302f2114c3bd876522be0e0c4f148638642213c22986c5064200b432d860f08b21cf43b280571f063efca348a3c8d8b1dd419046c1977e2d9495e8b788643218c34a8029005a17f43608c2506423e2c44586c50c6e0f4432d84590e7a11a44f2865b276a227c50d8a1919ee3274a838af493cb37fc5ee489f8cb621a47159413176e43b45dd4863805a1b0431b83d117c61b1430784590e7a114c67846c590c600a401686c1184a0c843628f8b05c213ec22987610ef2227c8ad940c913f2334654843291170efc62146c590c600b43608637184a0f442fe860f00521b12431c02d0d82309419086990d3622cc25380150ffe222a362cbe308b21cf43b0877905221b148168bdc8d8b216ca6146c1805a13ec1e886c10cb205cc0bb832108a200643628697095612b42d2812101ed20a63f48e2e8d8b00b41e886c10642183c22c873d17c611a4a53958f1e5a362a360c3d10cb600b430784590e7a1a1434086c108a64ed4446805728162e848768b9c8d8300b427d863900ce1b1436086c3064221ac1e8860f0052116439e82e110821f5422988290d0a1a04343865b294e015c44a8a3d1986101443d838b21d520a601684fb0c72019c2fe80290521114e234832087a3119c190c02d00520f4427d939505b317f414892da805b00b42298829109e180c431802d08a620a400c802908b21cf4190889f22fe54e434d86951a76365c8e8806102ce11a425584ad08ce1dec3b2915f2716046442a93a91f0650f416c870513ca329c85e904b2a21457e45e8437232e22a28a6d55b1a6a415244fc32110c6196c01688290052116439e8467113e11a43bd87651e2b5624a1f8655229a3efa44fc45300321164234877b0eca1cf43058f1511aa227a7c5c6930d2e00526c8c52b101521ae341868700290c866c8802d08a6182c0a0907110c620a4014886b1f161a6400a84670ef611a422c873d08ca1d94033832104d20e2c1c0504ba73e28c454a89b115a249eca9d4f8b90d600b4431904b105121ae01684530c1605048388829005221ac34c88bd002a46c43bd87138e26006c10793c890d73644016845320e2218c414802925ea3e2c435915f22f54f2623290be9f17196c00a852b0ef6114400d84590e7a52147c5876f28493e2e22c873d1f7e28fc51e8a951c4e330ca488469287a3e0c7c552f588ce00b2950c341164546c61d8917a9b2300b422990710d060054014882922fe182c0a088631b2245fc825c65b08b21cf4234885520964ec4a278bdea09750f451f8a3d152a330c5688bc9178a2d4473b8b7a9e2b50948279441142e562c4c492d29b23196c22c873d11aa1c4c825876705c63c546c8504b8e26196c00d8855209545ee1c082b90865412e10787650e26116439e8d9108ca0e2c82547138e2611ac85fd30120974bd40334f5984d2019a470c2e7086d227e7ab8d9690c71dd4414c02d08a6180c0168453003200a441488630c1641c46cb91d102ce224442c871110b6227c45b8836913f1164838860b2096196c39e93b5217e238444f876922f63d646ff489f88b2196c39e877d113e51ac349951ea17f196c39e88cf0d02518c6ff92a10e7a42fa825c8b3119a232c3bc950a9ce70e2ca2f4d73972615345d14863805a1cf46b986951ce611a44314fbd9bde2c72739cd730d0a1a64253802d08a641c400a86951052116439e94ab08d2119c3bc8fbc9ae700b4229860b105200646cb81671a7641c432d802908b21cf423493c91ce6236c25584a708ce1b849da904b0ed235ca825d43d281e37fc82585b9166e0d745bc504b9bfe21a450d8a1919ee327444c8ad129dd39ce00c8d9702ce01848e8865b08a2116439e91b10efa12ac25684672096554c46c8437232e39cc39d504ba76a518c8258dfea36346c4341889f00294f26014802d1052114c234860b0032365c0b3806120e2474469d801b08b21cf49e487610ef24f94106950128214f96a2e8b70a79346c4875c8d70d0610dc1738014a0974e2ca938ed4913f0b8c218482faaaa2252414c02d08a6182c0a0882910b61c448388029105e1a6400a889f23c620da44fd1bf0efa119403383bf05ba224444f8f30905f00b4232882e9a2f2d240fa8b30905f00b4229860b028220a442c871120e2196c228801b0052116439e8067077e0e0413480150a561a4c3418be3105e4ed4a318dff1a2e29be3b48a6e9bff2f1c5ea879d21d5345e39e952510d1295e06d9106905f1d840168465005a114c305814110521c4442d865b08b21cf403383bf11222164466877922f63c8c5e78bc7167e2d5c3f481f5112a345c8254829805a) (ReplayFast.packedGroup 6 0x2262a37d0d11f4d51ae4d28536a06f52c457385b915e5114e5c7845f0c5a114a528c66b0cda16e4312890d206e21ec4d28a50843308643fa8e8aa8d313ac3824f2d80ce07147964a6b998633dc3db8a6b25b948ee01a80330e4d38de1d3923a80531cf422c8e37005101d61478074a8c716e46e586251d9a415c976887aa8bb19ec2d78bfd183e18bc8c6887aa89f117c3db8704a24b4494a22c34d1675509e287919ca24b3c4439e85e90fd2509c1a68a5915ae449444a8a3f1c4e378ca1f944190b62d02a1fc895147a27d46618a3f152a38bc90f8d8b1b8a3164273828502c614347e0919ca24b216c32d87e916824c444f48a3d1ba60cb4640458d9436288450c8cf7198630dc64e921f1b16359c6e28de30122320414284e702c64492224c5130b1a112423d542784164c92a12c8d72823071c6be540f876e2242a06c19302ce07229fdc5490b921b5a9fbc63323d54fd60fa921ea62327d46618d671ca63162850ca3d262242829f6c481007948fe91f8a1aa7d72dcc96c8b74a7d3302c5b553e789821e3a9f2c9f91481082e3b9820b2a094bd6317862d1b65082e3b992f50ed61cf41059550a7932e8496c8b90a76b2e3c96c8b9ea5eb217c97a53998dda1c82881c34d22054e562848513140a389c6f1532f8b52127c2d152f58ee63c4295cc39905f20dc2947c67b11391c3e44c889525a61f7c9d6420b8e1e082a93bc203112d48fe4fa878ea3f7236421d51d1a4ee2f728d8c14107ad465e7858da6a2bf115c03e49e393c64faa88dc6991f9943b61c185fd219521063fe88408417215c10550eb87120b340a380128417082c5ee90eb10be2d6a875c3590ee62d0a6aacd55112d082e42f820aa19311d4827ce2706411c4e0a487131861082e3b9820aa087394c3c74f318c0e180c0a084cd00cd3bf67128bd69ca7183c526c4c10c050b560a48c3105220e0c30692db1a2e05e4278865884171cf43b5820b0cb63efc51e89f5198653641018f11179e2f545ed86eb1a6a1e7c1c58a6684171cf43b594d904160b460a3800b8522002a105ce530e7a1dac77e820b03a22934101836307020e2c7888b03179e2cfc5ea8bdb1a6a1e7c3758a3114563b747388e27193a0b54168826506423efc44b895522353cb668b8eae9dfb293414d8f111e5a0e02729c76b005a1cf442e8f11179e2f545ed94d70f3e3cb47988fad001605040338efd285e08547488c1d0716394a77ecb930a72132c30193991a2e11d42428efc9f5b0ecc74895749e632e4c798800b029205045088067099a180c22b8d1708ea120477ecbe3177a3bf45d14f3180ca018414890bf0292300c71c4f2d87b2526a005c00b07053abe36e84af0db5300e601807e9c7300448214d178c6a533a621c5cd2709285e1fa88e093cb1eac60d49e3899e01fa41ac4cf0029209e032928e8e27183427883bb0e230e0c1c382c304dd1b1647689568cab2e0419e8b56877f0a6c1eb43219bc62f3a016c0290eca00b202bc015028e1832016c02d077e18f431b80290642183c22c873d00ae125425587610b4243221dfc835077d12b63b48f10882b4ecc50643bf80ae00b424a80290642183c22c873d09561d842d094a7111a50f443b8a31152a33b49cd8ad125b22e3202bc75b0053015c42788350e2200b419080570c6e12ac24a860f0052116439e83bf29c22f8c20a8cf088a72e3ca058b9e882b2f8c22c873d11661de4456885b08a50efe41a8711005a0c8402b86370956125430784590e7a16845f18cf1106a00b41908057077e18dc24a84ab0b42183c3bc84590e7a216c5f194c329910efe41a871107a600b427d84730642015c3068c25094e125401483bf028e10543be86530a5a005416e8f30882b20d438883d3005a13ec239832100ae18340a38c25077e18dc25584a7092a183c01484590e7a1de420a885b0b420e045f1828d1082114e3ea8f831e5a114c4348a21186e310c91f940b1a2e1c22229cbcf167e2f1c71c8b56882b209c229838080af20d438883210052105402b917f24d9015e2568835005a13ec38884150ef61dd423980190956129c1e983210c1e116439e926d0c1a18e40a581930dbe235402b8655040647ec20244ad906a00b427d8711082a1dec3ba8473094e0f4c24a83210c1e00a422c873d24da183431c814700ce194c296801504d212b446a91b10e2512b6329943d1f06015ca348203209e27a45018723042a0b3416794c710322f1220ac8350e2200b427d8473003212b425584a707a61254190860f0052116439e926d0c1a18e420a89e30d8a20440a581930dbe22fc46194a729be558cab08cd7146233b4434811f29791b16014802d09f620d43888473064249b424a841513c618e41e9860d0956129c30784590e7a051c362877d13ca4a8ca5e8cf093cb50f47c18067294e20dc1dd8205064a02d475794f88d8b1b1445f80150ffe22b220ac02d09f620d43888473064249b431c83d30c1a006425684ab094e12543078459082a20440a585a103261b7c39e8f8313ca528446d8d7f2979279639e80570ef2235c4f29410882b00b427d88350e2211cc190926d0c72019c1e9860d094e1254307802908b21cf40a38f831f5a285ca2b877d287a194caae805710ee4fd4296820314620054a738a9505ba3cc420a870526022dea50bcfad005a20d4388832124da)) (q (ReplayFast.packedGroup 6 0x18ac0d740b7881a1cf402088612b1e554405b8a3f19da5154715822f93122eea05bc6e30ba2196c39e80b71312515450d8a2119ee30dc0148a2f24e6382205bc73d179a2eecaa88e2b144202dc61b8090816f2f343718bd715862a0457f80ff0e7a286c5118cc314d6276443095510b7253e452840adab2238a410594570efa1cf42f486a9015a29e457b8bc517862f243ef822f173a02dc1228894816f02b41058e2928ae02dca294245947e28f45208ced19863a0496c9392816f02b41058e290efa515cac8822f173a2f0c5e287df0e7a09144308bc3178a515c5ce8b1f0b6e21a450c8a21186e19ec5c6854d0fbe327444b83d915ee29e4a8e80e31ada320c1d88383082e45040918303016e242a122c73d10c2071c2f18041171a048408f85af25b2153405a80db144228648e284171d02327422c8475112e12dc9f483d90a86091498c8430845f2f0c5e287df0e7a114c44a8a3f12e233b443494530e7a2184117858d1719114ea29873d10c22e342298a3f12e233b499088690b1b16f458f445397862f143ef889707b2114ca8e8681076255541c182d52aba0c92229c89703220f642e4858915762bdc35485e9038e010408f951d01e6320c1d883830cfa16342819110815b1aa4ac88e290416515c3be873d0bd202b457d8a7d179a2f443d689c914b62e7c2298b5315aa4b641018895147a29046618e8110ee21e463881632721114e056820b1c521df4a2b959117a22f343d689c914b61cf422988612769114e1058e290efa5644056945717a22f343d689c914b62e7c39e8a1b1432330c64e8d3d10ee21e444a889902c61f9c3f28a57164221845cf85b714fa2afc57d8b8f08a6441c0c680dd1fa22ff481194f894af21840e385e300822e3c52b811e94b7296cad04ad59c6a2f3252dc5c90d022f445e6873d10c22e3c71a88690b7a2c840e382031c8a22543078a410db23a04297881693932f445e686a9081a08cc39e85e92b2627249da88612b4127265cf867b0cf21eb453e8abf15f6286c5108a1919863a0464e887710f2058c56a87e7121a257c4e4945d0abe18c40288a5aa8bb2e7c33c8afb157e19ec53e87ad14423a0450c8c9d1436330c43b887915aa1f9c48689a519462e3c229945d246b14d491a559397a22f343d6873d2b2621a4acf95a186862d4aacfc5c90b12196c5e88bcd0e7a21845c785bd1642071c020811f01e6080cacf8a3d1482330c7408877102e183c29786d8ab3f2afc57d86a90bd2320c44b8c0b07b206445b4867d0762140c606858d1fe1564e5e88bcd0f5a29f455f8afb0e7a286c5108a1919863a0464e887710f2080c56ac1631032205c44b82810552138c56a458d85c6071c020812108620fd47f640adab2238a410594570efa1cf42c695932b3e21a4056959d288502b62d580ad164e16f41ad8b9510c22d62056c68117ae1f7c371873d0159567e6338bd6ab2738a42c6820b28ae564cacec8612b29564e32d8e290b1a2f5c3ef86e32b22082ca2b877d0e7a5544ac98869288616ac2de8b27015b071c0208121023e02b4079834316b2567451f8a41152a389c7408029145e342423a821527d156766058d1b16de1214240803d2aaa44449a7c225269d564e714858d17ae286c5108c37145e564c684559586862d62ac9c51308ea554432d8b0715121b8c68d95450cf611dcac953e98bc64fa2ac9cfb918694fa60e38041024212dc066852f0a86207403382cf11f91636714820b28ae4fa42c65525945209329f4c98910c254622c6c9891c52082ca2b873d0b1a54949e486810406564c44a458d9c5255444c495910416515c3be873d0cb6163443492d9279216ac2de8b23038e01046bf80f306862d5410193e92b274c4451e53e98cb62b0c57f86a90bd2225c9f483d903220fc41d884310cfa0ba417185031a2e3cc48da458d9c5226245408aff0e7a1632ac8ce290416515c99192632ac626245fa558f979a2f0c5e8958b971e2ee4a9085b918e955d62e486d70936346aab9c8110902379aaaccbd7170655645b7556386922e0aab0cb13162a335c593555d82820352aaac20503fe345c7988c312b19554e31a85430dad55465c88989172955165d08989174954161db83f5086538a63bc8e292a09530e3718cf7289e18bc6d98cf51b154dbe7ed936f11c934ce142862f075133d622e8563130a0c1c18288e49063232c41845238282182c29194c3070520c631b8891106234cc67a4d2d9a5a0504161c2c3070534ce31b8d330c0d54ee17c8a0aaa731304302553198aa2772893c015224d549e98083f5086d548e19282312a3f005c06a4e298ef238a2a88d12f1b79542e5b282f9169d5406047808b0d7d53e63dc8deb050a21e2a37d0c128dd53a617788d7263210caa73c80517f231c2a6fc6290f6e21da860c7b92181537603f84d0a9b321dc044954ca9af235c65954cf96ca39945a754a7838e10eaa1fcb6919ae2df2a10ca1f0c4a284a892c9a7294d38a68928e29167e216ca104e29a24a2cfc1058bc70e7a2f6c2f48e290cb62f3c3f4931113d23972714cbcf0fd22c0c542943f112a38a419054c98fe611e439054c7a1361182a61c3f507ee38e2a53cbfd0a6e06b435d54a1a0ba2fe48de549b9ee62d9a824c011209152462838720a9131ae435b8183121a269429b845f09ca1c1268ccd191f4e) (ReplayFast.packedGroup 6 0x190431b800f095733d45a9400f8406293452d84ab001e281a255cb4f169238ac50c8c9d0955293610183c11876373c07c8a4d001f003c1ad82ad9c562c72007ca1b1442286467b8ca313ea3a0461b8c9d1922439491d8a2f1a120d6c58e85b90f3a370462f8ce1190240bc374845d055a003a6e7c35b1b9d16fe2df85bd1715373e1aa8b14987730ec5aa4cf586b62c8252dcb55149b0d6c59144ab98162d1202ccb4f0b7e2c42014c093041638a43be873d0082296c63e84ab179e2f543ef879d19ea196caa485d1149a01646408c0b07b22db41db8dcf0c06130493791fd13ee2a5471380289b9f309444382e9086533d63ce8fbf13764f2c51f8215059e33d2526ca4d005a38a42558bd50f3a2f3c3ef820b0efa024c52d8c7d00821cf42e8805919c2196c30184c124de47f425b90c913ed293671484ab17aa1e745e7820b0efa024c52d8c7d00821cf43208c2519520ba452693cd1f7e26ec51f821519eb2a54916824c949b00b43ce80410e7a174452681eb05420934633c2c103ce08c2528cf791f5d12ae05b84ab2b41252e50d8a1913ea32748fe8d250982373a255c20b1c521df4020873d19ea319c3cd8a510b5612ac4348a211d0230dc848894a98cf33d41058e290efa010439e802d14a216ac4348a211d0230dc68482150f3a252a528ce2904161df404980b714b633d45288c7d00821cf442c8be318ce21a2528cc7d0082174473687df081a08cc39e88591dfe16e47158a1b1442288c5288cf71d0230dc4ec87b1192243946848a2f005211d429785a1103a196c15382db0d6e3f844b04eff8fbe03e45af879d00b2302a736c343169d252e3ef8eff129538d60a4807e99eb38a405b951898fb010431b88cf038e178c75790dd0d0e481a52dc0b7041638a439e8a5b158e2c0c5e78bd516ae2e043ce8cf5177a31f42d585dd0ba22e4c9e68ba31bfe3efc2a68a3f1486322454a89d905fa31ac718cdad183131f67148a5b17aa1e745e7820304161df40208c7c99eb38a452d8bd50f3a2f3c101820b0efa01042f18c7d80b2474464040598e7a0162633c79d14a130ee5a48b4f06be38ac1c08a1b04b227d462f4059947e290454a8e271d02016256ac29b052e09324a5c6e31296293252dc0b717d9295e52b835527d5295e5a492d9169529463ef873d1436288467b8e81186e016640b852f00531cf437187df00520162526c6e30fbe31ac4ee8cf718da280c3908f03102d27261a38b80929716ac6f5490b949a47f22c6c4cb099a124205bc85b012502b62a584b6812702b41058e29012602dca234453998621e418791d4816f2f045ec8bcb17be515c61d80b6812702b4a238e290416515c05684530e7a21a40498b290b7a02de4308b96812738a41059457015a114c39e8869286221845cb94130b5e2e9c04989e9174e2f645e58bdf0f5a2f4c3718acf151a1cf405b8a31152a39b4672856108ba24740eb832906061c8c68688e918f902de0e380b688a71aa471480ad17b2082c5e58bdf0f5a2f4c3718a8d16161cf42f48a1b19ee39b46728453015a2f7c1058bcb17a638a45ec8a1b19ee339439e8e6d0d521eb43718acf151a2c2c2f483090b1a1034661887910ee0a140b184e7035e411a2c6c309015a16345ef820b17962f4c7148bd9143633dc67286e30f5a2a34585877d04661cf45c28861172e4054a2788db998621e491e8985074224140eb894b03f1163610580ad17962f4c3718a1b19ee2f7c7148bd919ca1cf473686a90f5a2a3458585e90126114e5ad81f7198621e443b83a7061e139c8ba90468127082c71480ad17be2f2c5e98bd919ee3394371873d1cda1eb45678a8d16160c24049840d10c22e5ca2781af998621e443b82850c5e0ea467a8db2816f172443b860f0db2126c2d04093841638a434080ad17962f7c5ec8cc30f5a236c0499574815b082c05b8e2928ae514c056820b016e2edc71494570e7a06bc7158861171906be10580b7179238a45e28bc30fbe02b45db959128ae1cf450d8a211432328c6618c37193a22543368bb723160c243ef8abb15ee29e42068861171a18246e585b910f6320c6b68c0b0f664bb40af8bfd203215ba05bc0ad1c52082ca2b873d016e06bc229858d10d2226c4c495450b662efa44dcbb90b662e7a2c6ca1b143216346618c9d1a7a26243d68afb14fa2ee45a993e1173e225444c918b10ee3d3463885b30fce18a46d98fd11dae06342ca85990aae11f2229c0b7015a38a410594570e7a114c434886117c5114e1058e290e7a515c05680b7035e114c2c6cbd127c6319a19cc3391135114e4c488612b1d06be57f8a8115862f5c5e68bbb272e2e8437185b310d2286c5108a19144633b46618a6b186e32744ec8ecd29f253240489204816f082c714877d28ae564405680b72a3256544c495a0816f02dc43081af0e7a563c3ef89891d1e51520d7cbd717761cf42298a3f19da06ba229c40d0e7a114c0d7ce2b035d114e5e68ac315022bfc1848a1b144633b46618a6b13b2518c0d7c861172102de39e80b7035e114c5e88bb916421eb4335866d0b7e21a463a8a1b14421aac314862b19863a0440f881710f20aac1408fd088a72624122c34f164d06be57f8a8115862f5c5e68bbb16461b8c335866d0b7e38c450d8a211432288c6618a6b186e32744ec94f9012224344d28db30a6e)))) (q (q (q (ReplayFast.packedGroup 6 0x26443080250af209cc7db84b7049201041508aa9071621a450d8a21198625dc4c28c3710ee110c5838bd116de342c1b983e918694f364308343075d1d4e2d5875315514ee63198caf0baa3fb42c3539389fe180a9c8cb95174a44d45ac48218ed62082992c7ff07f622b2984cb8f2a4250fa916c19302ce506a865c3451655413e09f80110996019a6ffc4f10c1920860148821209e37fc8658dc321db0ffc8df50cb916622ac1ff840121d937fe8278821005237fc6e190cb11823b0a865c8210052413c6ff8dc307fe0a8c34a86850cb62f6c5e78bc70dc62c0c39e85e9219248b44ea89b90f462ef45d186e316062a1439e8b9317c6153431292cd1fea164435c9293146202940c08a950ef2450490f81ed167d37fe82780291bfe0fe486550c999ee330c4fa90c8a45b20844308654a427484c518504f904200a482788b3245a4c9488d8dc31c720ff4865522d9042413c8eac85b0ca9413e4108b6d179e2f1c371802917b637fc20688c1209e2e8c8ea922d2196196c6e182a305fe1a145c9854d130a26e448e89d7158e2ef47d786251d723b3423c86b91fea37bc0c08940a45b2304902c3fd07f643b28eac8210ef22cfc19f886116ad45d645f9174a1db446c71c4dff90422e043bc8831868a2cfa410d205005237fc41090ed0d0a23044188637195246448658547261143b60148dff1182208434291d5209e1cf42a490ed10d216ac95194bca1db15243bc88c11436330c9dc86851ace183c36b85e31da920860148dff118248b41fc9391076e43b4454882111214e466ff8029245a0fe48ea873d11823ebc4348a2313b2286c4fa8cc319ee3e0c2f487792196196c81b90c9277148b6916885b0ef23c42992c3fb237d48b68ea873d005237fc4608faf10d2286c6618a19209e3e0c8d7922d16de3bfc5ca53218ffe4442916c73d10d2286c66191af143234f467b87a3243e359c6e291db050a257c3bc9400a40b1de499251d58ef24fe28e4cb950b5e2e9246dc4e7050a058c1d490470ac6236a8d7cb8717364b345d251758d0a4fda88ccb3916f60d445a850dd802600544ed504f8d2a413a864cd671b1637143d1921f004a139c1c58163050a0e046d9825913361e448d78796a12319a46d6502da05a2dea19bc727066e282a827cc7d265e446c86587ff29b5408e04180850ffa100c4564de7a83600546f34faf8b562f8ca708695190a168a7afcb7b245e2d9a781c69503424cba77fc54d260d38a6202954d0c121e8c9178b73259a2de26ffc77922b5373e3428639038a1b7267ad4b510f131f634a88a698770ff434d88ac94b72e94ab68b7519ae2d82156c2ad10d1257e2a690df0c125484312954d15e6530a105c401268200540088a1e816f03c401c409396f2335c5b240298126003c39e820b1c521df41198bd3016e2f04014840d12be21645cb495f97b21f5c5e5879d17ba2b3c5468b0b1c5616e450d8a2115ca33dc6518e81186e223c57a8819183a117413f82db03a6257c4b088e512923f8481781f8911f30dc74087e31d160a9c40c43219ec63fd2186c0bb183102de105800f1c522f74049877d005231f442d8b2906b62d6a014c00f17ba024c42d9540801f082c0078bc70126216ca29400f8126082c714877d04661cf405b8029001e2f3c5ea8b57164a30ec186832114b610347d74321977a1e745e787df158e2a14119860f0c7a30941a98b9304ea2e0405f85bb1e0619ac3338dcf0aa2154c4478a3f152a389c635832103e23d7c23d488f984a0a64443888f112e0f64219430d81262164714800f17aa1e745e787df016e2d5c105877d04661cf42f48b9314b610341868dff137633849e5845f147e28f452082a7152a27d4740880523fa205c16d850512cb46744a5c9a112c90c360498029001e2c9405b8b57172602fc7148bd50f3a2f3c3ef86e3158e1cf42f4865b272a33d45d194bd0a9a329422f830d13ee281451f91fd18be206440b8897233a0a944a5430d979e1b8c54a891d061a31aa67ac63719e930ee714800f17aa00a459280b716ae2f3c049820b0efa08cc39e802d18762ef452d840d1dfe3ebe7d7885917253ebe5de879d16062b1c5428faf137633849e58a3f054e2a544d888050dd20b6c80d89609f5f2ef43ce87df16062b1c542865b0c0613048fe89f713f227d454a89b11c4e29045018c6b100a342444b881703e20acc80d91189dff10345e78ac7150a08cc307863d0c8230945c98ca904ea0ba405f85bb1e06199c77f4f038f3a26ec67093cb147e0a9c16d8a951362257c3748fdb11cd3bfe3ce8bcf0dc62c0c542866b0cda373c77f870713ba31b45f28d089dff15445e787df158e2a140f581f10542406412c899318be11ec82789f69b9f1e745e787df0dc62c0c5638a85194a15bc22e89ad193a31b450588970642342417d82fd2391296e0078029016e296c5ab4cf58c0e44749974c3b8f3a2f3c3ef86e3158e2a1431b88591726296c467889119520edc2a1850116da130417c91fd13ee27e44fa8a95123a3fec5208a0318d6154c8718895112e205c0f888e92231296e5928353170129363718c6b18321c12503c54d14a1252e4ce9118801f00a405b80931c521cf4007894a855b16fc1568b169297080c42c834316aa2d2458885bd129621a2007ce2904163e0c01480b701261df439e860f0c7a) (ReplayFast.packedGroup 6 0x6bc014885b1c12229a9dcd32f102202c403192c30902134298dcb6715ca2daa989c54d1ef94a361a48b5c9e072e745d091fd110f2e7c3eb8ba08dab30944538f1b1e06221c36a4e09916e2fb21e7c083079d36a69978e090ba236a407b4f039e063c6a8aac02516ce2a8c5b58adf16be2d145b0915515c9491e0b58066a087139ca344a5796a21b8c5a946d5846e100a0d7c1af14ae1b527d7c52510113d462e680f69d5f230c8f24dc98a52491a648c48125852b560588da90c1a13c43034a578ee606ba512d5331695236e37788e48dab217c78842ad890a5382124c6eb1b9106be014873d04920ab436a81af17a22f243718a25084a236a512cbc90dc631f446dd44303873bfc50c41af8052208412482ad0daa1df439e88db084a28940d788690b5652f4aa98041251a21a42d59231240e071c0e18a572a5a019c16282bf15aa081498d41af884a1b54119873d143206bc3a988aa9553410c43b475385960ff43a941af8d5217a40d792628ea740947f8801500264cd40088a1f13b60bfc2a68752944b1b5439e851f0a5214943e4943d005a4f344348a1b198621dc307860291b700a412488a68ea71b8c50546d58c6632bca758eaf03264ee2156c249104200a439e82ad17ae2a245658b0717a22f245b78bbf0dc61b547d78b9528aa288450c8a251d0230dc69e87530faa3fbc745872105fe35b41108425174a153423c84771872441c334931317f9109621288aa8ea71cf4a2a8a190dc631f477f46d5855a5672251c7532ac50ab612488210efa00a439e88a70faa128c7d788691436330c68d873d1f061f2401682ac894700a441082491156229c3be84a324bd170e23b8c388947109439e851f0a5214943e4943d0c0600b430788770af228c425b8ced00822aa4434442585963c0c9978a39248e4442124c249005210944619562849300a421288c30b860924410877d0e7a1f24a1e802d27f221a439e802910421df446193f90b563e0c93188db115e1f5440482bf01020b2425194e1279a52f425886d5240d128e39e847509461c8412689e903d633dc661940919ca517c5b3839316f5236e39e85ab0052230c4108c912792236c9f594bd0fae48bc02093f714661b4c4fc93e70c0532460148f0329c2168c64889b50946126c15e8f51049a2fb41028d16a7f33e0c93186a9046617a450d8cc3276a556c260860f2aae06ba648c5a32222252e0799314835f4c8c50d8a21186e330c67b86e31922252c91d81aea7ef481c9f4c1970342047a46dcb5f25b22d820d7c8db11361eb467292dd245e02242738ae3035e2dca46dccc312962dac5ae8c090dc6330c67b8b6b15be4a2c672887911b64b727a8c6070db220440e1911c929721dc43d928b0f5a0e4c5bf44258b8620843be82330e7a17a4471840d1f0650f42128bd717a22f245b78b9528aa1f5c50d8a2119ee27d4740888f280e371c3c78791102e2064282919d04b6242e4a582da884b20843e4802d1f06170c124877d0e7a10944858bcd2b162f0a485c7d5055b50f493982ad13ee28c443b860f20aa242c30442ad9c4e33b43908869055a11d42d58f50a62724543d88deb04fe20628abc0110026455c4ed528183fe0c9291fc2850751346e5e68bc32ade4c4a44dd3ff1ef91096471877d00521cf445783fb07fa1094888932e8b87092441080290f9200b42e18caf277202040ce92808b8720843e4802d1f060924014873d11c6226c5eb8bd117921d4c3eb88af101202042e186070c063fb4260858723fa16ac617cd5d13ed170e5df8bc917ae50f42af873d0bd2183c2e18ba528da16cc4348a1b144227d4740878f102e3fbc282912b18c646722e1c63b0c7e170c704489b90421f24016943d1f0609243be80290e7a30bc3ea88090102226c30386031fda13042c385ab247e21a244dc7c9005a50f47c1873d0c1e18fc31d88770a9628c47138ced10d216ac704889b1552346c3904e09a65e55cca704c2f9042238c0148c2f07fa22ba617c82111c61f2401682490efa00a439e8c2f0c0e3fb42c388af0b861092617c63f0c76379c1fd88ae92bf0d0c549475387f60ff492b44b385d210c2212c8e307f60ff42128427002a00447f88af900261d4c4ed8037003a1b8ca2c937e849320843be873d1f061f240168249096614f44af8c2f0a524f344348a191dfe092439e88210efa1f2401684b30052257c46193e8985f00a441084b312be14f446182490f9200b4a1e8f830efa1cf47048bd717a22f24a2187d7143628844fa8c3723fa38942608c2ea7d314f4a1e8f831c13382430184c10a424f344348a1b19864ed443c8b7d07262da29e6c5ab1ea252f29daccc313ea1e3c3eb8b6b245e2dfa704c60f0d9a10145188e2719da21a49e493b5297a389468dc0411c11257e2428d1a89670924410943d1f061cf42598be328ce21a40128a1b144228646618c371a7a3bfc43b887920aa5534304956d2ade139c1cd816307322b9460e895f23722b9c99e4eff96de2e5477f8ba489672084471943d010a020c3be80290e7a4cbc242921d0b4214942d585d1096622bc434842514364b0c88e8cc3002e181c118860f049a21dc0f593bda77a2f5a124c8210f9200b4a1e8f830a060214041877d00521cf49dc88e3279a4d5c45787d50a3e14a429286030c1a183c31f92db0246052ca3682e9002e)) (q (ReplayFast.packedGroup 6 0x4f5c2f393f8a7af4f5c5ef53f9a7f22c9ca3bc34717054fe69fc9477257a199ca3cc347163151de5ba8a6515c6405c6a75463972a2e5c5c38b73283f199c95e4d4994c22b7c6a48b60a8272da45e88bd327c24af45be4d4996e22dbc5b38b5d202e35229ebcb851796405466b86e326bf0bfc8a8532fa65e4d7c32c532f89fe4cba9afc17902e610ea997c4f710894b467b98b5ea4f7278408b5227a44e2dd285ecb7b1cf22cba848cb9d16962dd49af8b329f631e745a841af96a22cac7688b46804f06bc42780269f47507ca474f9da4f62d42796cf7316d13b768088bca9a9b43dc2b64027804e518c0d7877b16a60cfc59d4027835e1dbc0134965a22200440b74027835e214ca319413035e3e74013877b265e173c2d08c85117a52bca5690bd2afe55f43d68cf514622a546308fb0804f518c7db8f9d282606bc3bd802717ae2f245ca8b41174a4f5c5ac4027835e1dec7db8027178a2e3459c94771739009e0d7877b2afe3edc39e802726ba353445588a707b21f544b28edc9a9b22ec45e8d4c92cb1eb4371877b0e7a3e8c2a690912252247450589850bc2554c0128979146227744f48f2d19ca48ec13a958107324624630887f15ae18bc4b2812f183142462a6898513d21c8c94a92d09be30cfc59840278dc62dacabe8027117a37c276ed5772afa3b745968b5d06a22d1276ed2430a9a52d43d686e319ea3b745188a951c4e2474672872305f208d45954d4d8f5a1b8c3bd873d19ea28c45198a35152a27646a68ce50e0a513c22e9243111e4242921d2431695424671386e3247635042a6891d2a160c1c17c83050b5a2cac5a38adb11d232348e3909117f93e760d7877b28c6504c0d78f9d28f2178446a948d2452126cab886dea91b518ca09948c9f3b523c7b8945d29d63e72a47d54f17b15236a46948ea9d72624ac254db858e08c2a6acbd70fbe2f7aa64cbc50fbe2f2aa61cb2717060d4c5ac5391a7222c9aa41c4ff0fa5218e3718862a8f3518ca098246a8db457445740ad807a01fc0565469aa3a2f2aa33c0132905518e42a81ae9db33b6443b545da8ba2dc2013cb3d1136009a86ec01121b95176ac38b6aa8b32f145db8609173a50fe47f8de0a8271dd40d7540983c600ea9fccb7b27664af2879d0f316654fae3f494d4a7934b345fc8ad0a77307ac90f4eef972a2dcc5af8b8d172e3bbc3d18a76a6bb2cc419f8b48a3df006407b4da985fe2d9a678c7e9174d30ee85c8b5a940318d4265860292cb0bfc371854d123621348948c3708be117439087231ada11e41108c39122a2ff24a7c5af17210f7645383dd1155109661f8e38879b457461d41af879a1dcc0d743dd9b92497a0d7c821035e2f541ee8bdb0f3e2f3c39e8b3f084a4cbc44684c1049227dc7139474911b180c8f7860c884b2cfc5ea8bcf111a2e8c59f8bcf084a2db2446d47513d2330c4309494884b51e45c943dd90ae0f360d78bcf104200a439e877d07ba22340d78bc710422f543ce8b6d07ba10341e687d5179e1b8c3be823300521cf42f488b710b210945c98ba305fe1534505891d24ce246c89489dd140227dc23c888f08be31ac40c824904fe25921eec1af104217a439e8bd516da1df41198b8107ba2f1c3ce83cd22ba2f3c371894f0c0e180c42c84c10a4a2e4c12489f727720bfc169494f805220842f4873d035e2f545b6877d04662e041ee83af178e1e741e6915d0faa2f3c371860f0c7a30943208643172609d49ae83091b520bfc5d18be305a633c42a689f708be499c4c2891b049211e44f488fb233a1c8c63589a3129e46e21e6c1af10421df4014873d079a4f2445b88a6a7932f3c446cbdb081a2f1c5ea879d0fae2db411985e92622280c40c82cf111a183c3038603098231644fb89f9152a28cc67294951a6a07ac1c583251fda0ff40c98430911b2f543eb8bc70f3a206440b8bdb111a38f42708a3114662a544fc8ce50492317c13f93ea8dab0be4426891b128a27e47108249024654e2186c0c106190f3641081af16da1cf45ea8b8127922f1c3ce8bcf0fae0f3430386030246130412489fd13ea2514501881905fe10641b943cd805217a439e81af10422f545b6877d04662e041ee9191178e1e745e787d70dc6183c31e8c2526ba2e4c13a83cd0612081436a82ff17462f8c67882d30a9a117c4fb8a051416499c1248c5f102e2774283919d04c631ac4d193e7929e07e29e4c3db17014d760d786549deb0f3c78d43dd978e1e745e787d70dc62c0c5638a8517b648bc1c98ef5146228ccacd8e7104e60b5c54a8e8113f2098c6728817049213842208505233a268c4a7805311ea00240fc83dd024a0bf49ae535b87f60ff471c52958c4a4a528aac2ff072648bc1ed935a85a73fcc5d1427385a61f8c77a41af904200a40d783af10ae09ca704cb3b0dd62cc45998b2b0a9a54ea1d7d1910c6e22d41d7427390421df40d780290e7a38249f388b710b210945f18273075f180c292925f115509ce45b8859081a08cc3078c2519e20f24174885b04ea21a450d8ca3143245743ea8f830bd245549fc879b1156497c16583af0a4a348c00b8273054207aca9d93c915ca2e342a68b9ca7f321a45108e81143627d450c8f8327921e3c3c88819102e136c9f5c50504c225964b282daa7cf06bc9e6c85b17d936a66e48da8a7934ffca9d8b549c13) (ReplayFast.packedGroup 6 0x172c93e93f9245211d42e58bc917a22dbc01392ab17062f7c5eb94d52a1228ba7ccc169004e00ac6ce8b95174a15345e88bc90dc62dbc0b4802722022f7c9568f992ab1440602e8d9d82d2009c6ce85cb220249f646a8872a20305a46ce93f9220248a42e585a328d249f45e193d716f54fe62e585a327f248a2a34cb6928ba4fe645d8c84a4fb49f40b4910127f222eca0f898928c72e1442a833d16b5507e8a18b7ea7f336740b485cb27f1504e46a92d18bca21ca6cec16925a223546ce52d182d24b442f08bc316ce2dec880816927f222ec9ebcbcb29922b3453b505385fe414a968d10102d2009c96885e116d2517445d8872a5a34b4488093d7179a2df45cf854d0f5a4ac6958922ea7af1b8c0b49101282622ec9f093d6a82736740b453f9804e21ca9f0d3ff131240529ebc85503b652d417c891d1462517a994d47916e94b468808169004e2d7c5c78b8d172255445b9873f0dc61eb45cb83931176229c43c87d5146228cc54a8e271d0217843828721102e1164950c4750a5e12d2926cf83130944060b488d11b3b009c4f64cb1867a0d0458a4753a0b644041b9416982d2017401381691b3a22f443985e702d2367445e88551f6e076c6588f130ea62d9c9458b650dca0f7494a8b608ea705a46ce81db19620e643a98a2b10f621e482a87ad0c111d4e45e802703b621cc45583d9114e25d48c481230c1a14942e787529b3b367402e8168a0370d1c5934d9d90aa36727f9cb13068e2d727f4cb17068e2dca777c353162536766588169123232c46ce8bb717162ee45dd8b792a162e6c5a786e30a9a37ee8a88c089b3b32c40138d9d16fa2d4c1a98b210d82500a6ceccb1004e367442486e314ae4a6c1a98b1f0d820d4459c4d9d9962009c6fd86252abe28c44d88a951b3a212c7778b6b16c22d9c5a285ad19ca0c4c2b74eef85f2076a6fdcb73169255dc3608353162d3676312955f146224742a6924316961b04a7c4cb182d2313c3ff87d51f0622e488d88ab10aa01742dd819d03420ff430686071f6e1304278913708aa324c7148a31146624744fc8cb10a9a31645ce4cb198b22e322ddc011002a348c89b806309e2052c303416982d216ec117492f9fe628fa117cbbf176e2ee41178bc08b7732c40b48bd1171e2f0cab78bcd1a3628c44d88a2b193a28d44ec885516a62da417c839912da2f4c57d8abf14fa3cb47a390e3125e2c842dd80bf200a0c6c5fe81f703e2406a658c16910aa091c6588b59125e516a66ccbdf174a4f8c5034cb182d22154123892f19623326594834116b532c60b4945d0a2e189449f87df153a26246a99468927f4a845aa492f804e1b062f3804124da49cc25f4517aaa22e320b4c1690a2e2de442a833d169d145e36085170b9e168c2d086070c06204422a8cc88d8305a4360956f28251b0642a81690d822dbc5ca8bc917be2e949f18b8316b21b8c431c54d210a20e67bc8a3c8d8321540b486c11dde1894aaf8a2b193a4faa360cb71172e2e145e5901516b60be43128da70dc645420dbc9a90a6d05a642a88d3081a009c43985ab0d8205a45df8a75156e2bcc5db8b8b16ca2ee45e08b4f1736542c1cc86e30a9a3de448e8a0b125e26e451889ad12d2533c317862d0bce2c74a9a80bf24660d5c18d8b3703d607dc60c82ef04ae307c06e803f127e06dc08441698d82009c46988730b5621540b48b6917a22e3c5e98bc32ade2d4c7968b9f27c20be42a682ef22e63ea451e8dfa8d83009c4698cac82d3009c46988730b56145c42a886503b6181c09181692a9a55b417c85e7143a1b045658b0725d62e5459386e30c4e153405f8f79141626e44d68969149e336406e8c191b3a0d5c1778b408d83553417c862507322e5c96882ef08720f647f4416991a6076c43985ab10ca179c50e81690d822dbc9758ba527220be443146c1943a076c3608b7117962e9c80a8b2905f21b8c87b91348d83048c40786c114c22b7c5b0932916cd1b060ed88d327f20be41cc8e6505de28ac21c89750cfb0f641b94169972a2d7c5cb8b8725a20e6433382ef10f63ea421c8a2b0faa0f6465840d5815e05a406a4517a49a234c30785e924fa20e45df8ab715e62edc5c58b6517822de436080930dc60e4c1ef95650a2e28c451587f512ea0bfc1b9891d0316153433e527d96fa450e19e81da9073493441c886d0b42168c927848124ea22322b3c2f92abe52d49498a31152a25b43858567063535263a1921e9073493446988270c1e203c01394631a9221540ed926d228620e493e5143a8c6298456f8b6116e22dbc8968b6716ba16b433390172abe22546838a310fea0f944d88d411bb240bc8a0859090733dcc0209143097614fc41c849104ae006c1084d498c1e518c6a4860f27ad49f693e86e3283e52365c28b2906a62d6aa0fd41f05f25472a0fcb4b16b2507c5a3524da91e009c9268872a8c7518c5af524d83b6183ca468b7d28260d4c926548d8b9e5232928d251170552360ed88550c1e5234a758bbf176e2e2c5cd950b299e1b8c2a69150a9d754e45b08b5f16e22d743338f3b29d554e617c94631e7649f4371951da9f22e949f18b8322c22c9aa7cd55f146224742a69226a9d74584589548f804e2154439932f05de3cb4a46c5cf101e4fe45308adf16c22d7c5b88b6f16ce4ca45b253f990aa3dca9ebd4632826))) (q (q (ReplayFast.packedGroup 6 0x27e46e88249130e44ac75590fe8ad3213c32d856916c22d7c5b2954d1c0636dc58945698ad236de2f38e0a8ad30c24427865b0ad236dc7894f7fa26a2ca26dbcdb7174e2e94a998e319aa62b226dbcdb71c130d0458e4db7a8b636362a682b48ad34ea432d86990d3634ac99a89ff0ad2232a695c3fb125d232e0088015119524be45c86d58ffe22a206ec8c5007e037449683090daa3dcc49789698bce01043bd8efb0d4a068c0cc8cfa907320e4800492f8612523493c87df125d24b618495349197004c50f40dd81ba231619e8b5c8acf2dc41848fb71b6d037601f856701ba196c18486d51ee6232c43188c51e75218e5c18ba510c62f7a465c2f9244e344451f891d0a9a4ca236ac03f01ba01722b4c54d1ad1159e7bf80dd90ea15a406e865b0daa214417c887506124a6c46593ff0a9a154c575956d2a662abc5cd8b9d1b1a28d43d6856728e227642b08e3091970be415a8a0b17762edc5158c088dab037436a470189f2152a36acaab14d22e1c5c88309296a21d49eb914d146228cc3cf87d7152a27e41248e7104c637444c3912b1d563c1a06ec87501ba15a68968b5d2a9a0bdc7cc40dd81ba21d417c91cf10a238a206ec85101b904262ab84771d71037645c82f910ea0c247148a311456247406e854d2ada2dd4a7c83511e76382206ec8b906122dcc1a88e091e763fa201fc169179e1bac0b4803f178e215c0b48b6d05f22e8c5c9854d141628ac06e8108825f0ba4103924082130c24a4a40dda9121b5446b816906825044592403f8daa52240b48b6d05f22e8c5c9854d179e009c01f863701ba180c2608bd5179e1f5c8fe80e193f2246a06ec637119e1534ab8891d17ba180c4fb87e9098215243c786dd0f3622442148844807f1bd417c8ba3172615345e78ac716062a145ed83991416213448d898513ba28ac4b98945186e26e401f8bd517d21eb4a27957d0e0a21fc3178569183e293464690a901d20cec1109189025e2ff201fcb93174615344c289b9123630dc505892d12d226b446b94110a922c94a5e80bf06ae3eec89a831b167e117c307862f03d61c0407082ef0dba037412b81a9007e042236ac169179e1bac69581690daa215c5e346d5a91234ac0b48b8117462e4c2a688cb0da943f62f181bd0db51b565ea863716da2f3c3ce83af0daa0f7c5ee48cb8c6e232c2a4835321fa1b5a695c169179e1bac695471b903e1c6c40d4d2b82d22e040b48b9316da2f6c17c8ba30a9a282c5158e7702d22db45c98ba329120c249f88bdd07be34aa9f8cbd50a9a0be45058a2b19ae183c1a98b250a92178c9f8548982d22f3c375816917c62e4c5b694892a091f062a287c0ab0f2b1c5818a85100a561aac5c0c10c4e15baac3cfa7160955060dd8438a9132ef45d1854d179e2c0c54282b517b654ec4ee89ad2912203c7bc89e910ae2fa45e395732a8155fe3ef8a50aae73d74abe8c1f1fc203042b755418a9a2b1c58189b92ae63234aa08bfcaafb1ec40fb8c6aaa831f8c1108722a9132ef45d1854d056a2f6c17c8bd52ae22f74aa48a5120721c74a445505861255028f6c54f23d9114e01184529fa716b47e949038fe2240a850c79f214147e686691f8a8eb0104a8249239246084298fc74728e9415e2a7931e950f0bf45434f939f26415a8f6c02123d90c862d68320922b406448a4fd399a23f4a86dc08f21b5148e1da8522a763224c9d852f7959a4bdaa82c5dd02393da601a8f68a82b0b8ca8240ad806e02b2491ca291245350e23c8d429323476c4c842738e7e09ca447c73f111d45ee1fa917aa36b00548da4833918620ca26ad24909a924962d7892481231d040484d218c4e348210ec6ef0439455e00a915684331d0c10c50678b02419a9bfc74b26fd24669248918a5131844944521d8d2a4872971c3b725c52a1e2a98a869b9f230c6e74eaf8d223aba47ec2e911f91f0e3e19414aa1b0be4a865497a92e30c2953c549254d3c561b18f14a7f31a049fc532591824c928c8c6852321509e26d9426a8cb0c24a32519d89b6467202ac29f00a955d660f8db317fa08744725573937219a40758ff4a9132ef45d1854d056a2f6c17c8b03158e2a145ea8f7925d626e44ea89e9147a247c48d8c8d194e23ec7ae88052ae22f74aa48d07112a1fd4a4486271f4d55c6466911b26b645aa15ac2f90c4a454473240e1991a2c0c5638a8503d607c40fa81f7167e307c6d982ef11ca490423b8b250e4e1c842cb80e1056955962a688e70d6e1afc33481b4aabb42c423155598182189c8c955558cd206b435c421d8fc60874391555197aa2f3c5818ac717d22f1c3ce8a4caa9f1fb41108d0aaa8305a432a4a07a2a2557a497c2f9125e2de45ba8667140d05a64278168aa732d3c58880e31c954fae9d493ff17422c8c9cb8deea44f2ca41a38b849b6f2da45b28b61225a4faa497cdb7125e489aa9acb732a3b0cf45a4550b867a2e12913d2271695542649881369ba315646e8517d88ea45f2a75d1511a69533e7328d132269523e1a08b18a8f32d141a08b12a0a71f7c1f58897147a25dc6618a3f0732414a789cf1316914fae3338c88a0a7414c044416990a205a27cccf991b4d473e5188a2b193a4fac80a91cea8d30d4c5a753d796922dcc1c993fd229a54ec5155101879e22ba7ccd1cf1461367619e8b4482d3009c0b48d9d1f32) (ReplayFast.packedGroup 6 0x1b8c2a68e9508ee11e454a89b11a82389cabe87af2ae6562c7258219042e24145fe80e711d9318667b8ca32ae525568748c60925b2dec19e8b50882b213c20a892d16962d245a78b4716a22d645a98b550e7e18942d68a5d153e2b6c2f6928325961aca3c9c5310fae1cfc37185ad0a9a2ff47798955133a0304690958b194a509c4d6879318da44bc60e505b87fe10047315001867a2dfa105c3ff04153e9e39f86e30e423fbc23b8460925b1054432892d174a2efc5e88b9517062a245658b0700ba4baca6a8bd70a9a16b43718bdf27c61cfc6908e9508ee1cfc3718895147e2a544d88dd9123a55f47ae91f6949b3144124492d925a29345ce8b7b0c1215346d38a3105ee3e0c48e4a4d882a2934ab68b9f16ea2e846d386e30f5a1cfc5188a3324360d4454a8e8108b22ccc67283530ef607ac58c85e70082095c8c084be949b49ac496854d082a3e9c5bc8aa715c64a6c5bf85ad05fa1eb439f939f14622a544d8958b14993e9e371854d1f4e2eec6788c089f4f1b8c2a686251bb93e6619e8b789bbb369c678c82f14611a8e5cb8bc1202a2f7c6ee86250ad30bdc9494415909e15a40ed8f9924b624b420a956d173e2dd46d38cf10d4510562a682f71f06282c4c28a2b147a4e7c3d184149f3315a4a3141cd839a05c46964d778102051c303860d09e2262c41383871aee13422b4c1db10ca003c78488b900ba446c7cc869b0022005400980370ad2383c3ba85e724a53e6645c8f0911564d042008f830022232c00a933505ee276ca10854d0f464a4a7bcd5451739145e28b8b968bcb17949034edd8eea4ab2755d47f16f5003e7558bcf0dd63aac0078bdd16da55245d18b930a9a3e7a007cedd1d56003c5ab8ba316da217c5e7885b05fe2f1c3718b931f321b564608f792236370c9ad86d49f332f6c5de929717a93de6460920511553b767558bcf0dd63b727bbc25704a60aec1184edd9d56003c5c98b6d17c62e045d1854d177a2d5c5e78ac716062a1442d92e717b60e4c3b8862519ae19943348a31146a26c416989d916123d746f68307060a117447488ef134e2ff449382730a6e1afc0d981b101853aae00781da9b1b28fc6a08e4a9a3330e460e47718b5a18942a68cd7146228d44d88d41123a276466d8b091bda437c84d8307060a36b435c88e503662484061456796ea0d14599403fa45e4e7443b400f807e03745c98bcf16da1dc42b386eb0d0a2f740078ba31a322f3a6b5d1fd1b8e132268cc68517ba1a1c3418e390a9a196c68c957f17a934662a68f79147a0b9c77287d525391dc606e8bcf0dd603745f18bbd16da0be45c98ba30a9a2f3c01f865b0ace34645ee8f79123e282c81c8a3d194e27743b888750a9a562c23c92eb1eba561c38e929c8ee31dc45de4d1985f22e8c32d86991b864d6c68c8857237e2fa45ea8bc7054615345e78ac716062a1448f8a0b1d72329c49c89dd08f2562c7fa957317fa039caa84d19974615343b8c2b517b5159ea3280dd807e03742b387710dd62da23b8c6850d061dc43758bd311aa178441c8ef1202129462f0876f10e51dc642786850cb61bac5e98b7d17a2552c95f8899147a25dc3a9c7872571159e01f80dd0d0a1a0c32d8753171e2e7c5b48bd30a9a3de451e87710ace2e3c5cf854d10722da41cc8bd305f2282c5158f79147a2bec53e8abf179a0224528887b1c6e298c44c84eb0fca3e9a3b8d08516f91d4e01f80dd0d0a1a0c343865b0ea62dc48128771225a20e45b587df112a218e51f882f85ee24723b8cb71109e2d745b7877116d61f7c44a8a3d198639da3b8cb5d16de35ac3cd8c07145632744174753909e0be401f80dd0d0a1a0c343865b06121d4c3b88863174a2f7c2a68985147a20e4a6a93ab1139218e18486870d061a1432d87530ee223544318d190056363479d876f1db936363bd83092022534a68cc2f927c2282c4c28a2b147a399471b808918e218b43d68ac315022bfc68c8bd890c71d4c41ccdb70eea17842a48d7b0086480a3b8cb971072145ca5f877128263c4a41cc5e11af64d723a9c2f90d5217a43a9883915d62e9c5368aaf16ea2e9495e83df071a18b43179085147e28f44b6891d198625dc2a985510aca416c1b8831b120a075447648398a9a0be41848863141626145158a3d19ea54fc3cd8d6b10723d9a6b5c8d10eea15246b5475385f22dcc5738a69172e2e541c692bd07be4afc84284eb147a330c4bb875281bb03744288f82944b234c1778a090d4a069479245699cc60d4c4ff40dd81ba2e7c5c78b69177236342b3c84f17a1037601f865b061203742b48eab0ace2e9c5d087df112a28f46618a251eed159e75585671f323aac2b4865b20020c244b48f72a0030be42a693a9130a26e49f587d714a23e6a7ccceab0ad2196c5af8b9117162e5c3ef8895147a330c427909f17293aae45e869b0d3215a432d8f991d562d845b58b65204a16b41fd88a9057e10e40d4884f16ca2dbcaa6879f207e21da7ddd1351a2621da755c5690d321a6c7cc88bd0cb63eec99a83fb11520afc21c843303520e2c4278ba117362e94ab6879f10fe0ad48598a310ac2214454a8eab17393eee427854d05f23eec5dd8bbf073253aa7ddcd8d00b93e6645e8b5f11960fec45487d5109e0be45558a6917162e1c5c88b95073239c43cf909d04c628c45198a95123a)) (q (ReplayFast.packedGroup 6 0x28be1018cd289ab50f494d8bc48417082c0e6869502d24564427885509aa091c45c85cf29c622aa26ac6950b9e1352123c0831aed073610581cd19aa05a4349869703b621542e782471af63dcc94842478b9e214442a81db109e196c4328517236a091c3bd82e3145e2f4c68d8d532a2928be123822f145e2dc45ec8bdf1796189454e8a31152a33941a081eb24822ca2517c247045e546c51f8a3d1c4e330c78992eb17ae516c517804108ea3cb2789c62528ba2a74a76436d96a62d6c5ac836d16a1390e05f831a99ab07341058f9d109e173c984865b0d261a5c0ed885510a2390c4698db70eea010c7898cd5002609b41fa82e707024c041d9902d1e553c4e34b86930032052400892530586167c7894e439ef64b2ca1e8f6f0c4a4f647218876a613082c2e7884f1f3a07347e985a10b4636dc079885108ea12142408ad522223e0ca1e958d07ea09b41c0838b07620ecc10981db285e08547b793d910f2080c5188a951c4e1cac5e18bcd13a22cea445c88b11294a7653c8abb15ee3082928c4ff0f9d47de01e80390b5140b61098ebe9f3b215410581cd109e21447ce86930d2e173c3bd8e0b0ca646d41fa82e3205a47dc136822521d547de66a814905220e2410891f6a05b010492082551452078c96b83809f6733945e54f9d90a2082c0e6884f0b9e1dec9278e0b0b461b0488e800b07ee0fd48da4f1381660ed406c496584620952414c0830102051c03d805704de13c444f41cd839a05a432d884f10a2076c4148e2924b520a65158c9d1a22542a189d30917a107360e6884f10aa21444b2865b27b241cc7bd90cb0626354c4144965909e214442a81db0416173c0e685a120e63dec23a93d9062620a45188e27067a2df47d98b2e9117354c9d548298c4a40b2161c2c3070d0c4eacb90fe839b0c4c10588551052222ca4686930d2e0732414c85104160c4c42a884f03b6222c32d86930d2e07349cf882924a107362e788550082259417281cd160233ec09082c101e24e3c06b488b909e173c42a888b249e16842d18d77090203c48888e9d05ca089458048299e2618947ce8b7d10522dea7cec625253a3e7266ace9d01ee33529ebca2b193a432a9d5c87b10f21e8c304539da91618329aec2e504a940b6966902ca19733849d688989fa716842d18fd3090a4d727d1c2c1058e0e02796c4bd097613d42a54313a73a44c49ce831310a22154865949b1ee63cb47d18b2ca73b082c9ce8ccca73f2de4a348b1ca73b213c46f4d1b9a362f429cccaf92665432e7b98b5c8627082c2e7831321954d7688e92758c1a49d430350cb90aa432a189c84f10a2145c11788df04163cec42a81db1116196ca46943d06264942445c5a3249e2b544455279a932378a768c79d1da1432e8548fb5168d42a619e90caa10b1af467e8ce09fa716842d18455223a1832695c29b0425222e2d1924f1aee03da387c2bf04a9105614f83d68627372c5158c9d0e1d082e432800f082a082c5cf8313117a0fe493c88ab109e34844548ba10d3255b45d28809057e38f45188e27263e2ccc79d8439086605c40e5431383b6082c20a83131b6e523a189c20b10a22e745d38b9f109e551210bd0f711cd082e42a8415042e213c469880f10ca003c18983f9041634ac88d88ab210a348492b865b224e18947018db721510c4e428884f1f06222c5c78bb916a62f0c5e887a30625222e20a8217109e2144432800f1fa603e45c58b8d16622e5c445874329e93f4e7e98b4f1b6e38227e9c54d1f064ca43128fd316b60bdc50589ad1b6e3dfa7e9c54d1b6e3f4c3f4935c9fa72b6c54f8b5b2a7226e46a08ca319863f4a9aec8631bbd4ca65ac8db728b5085e42a8216a57f145c11785ad17862f345e8956f0f5a37b46898dca9f7b2f2ca648dde842f214420a8865001e085c45e83f9115622a432d869910120a8c162884f2596153495f8bb9169e0cfc17b8b371e963cec4dc93a91f794b2e07c935ca57f50f445e83f91156196c7c1840d257e076c02e8381071618942d6854d110228c451a89b11a822764ac5913521be3fd42c886b9030211e44a052bf96a62f44189c2f72529085e4288f83109e50f495f822f0a2e085c94a93290c4a21dc5188a2b152a32749658b5b17962f64189873f0e0d085e4288517045e2f445ac8bc915122f7c9f18b0715962f5ca6a8341164e085c5a0877b267325a436053298b5a18946f689ad1362327451888771ece4b2e3338fbe984f18943338899184e37b295fcbb9179a2f4c5e8956f287d38367068ce0a4f33c2445c911b1a424cd200fc9b1123a15b41818301003d475e22e91d6a0e72f7c8399278a53b1e8c51d471d8e3a377a94dcbc316f62ce45e4874726714a5e18188ec9c9b39345e94c2d8a9a30b293ccbd117062f245ef8e19168148163bd93328a2f145c5c751f78582093a8e7c06300c21f3a8c0c3bb00ce0504388441590aa1052726cb8517be2f645a18f670fae1d1c98f8e4d1bf942b63328669122223d44d1919d0f2a1e3c0ef90ac994b3c2445c911b20b63294731514d852209ba874c477273142ce23b84450e4110564288414a1532c8c78488b9223634844ff509f82820e22842cb551e1222e488d905f1a431a6c68ec40111551b16362826484173c2445c911b0416232c652c69b11551ebe19e8b7a842f347439f85ad0cce) (q (ReplayFast.packedGroup 6 0x101c0b4860d029237fc11680fd03b617848758cb08ba72e5c7bf8ba6877f03741df875f0ba6006c6cd80131d23051c93a45d3848e03741df875f06fa1b047bc85d31d22015c4ef8455254d3a463af808104d237ec1c04e6b85ee43da2e9c0dd077e1d7c123837d0ba61b047bc88d1052e015478f4d7783c6079439a8dd507010efe6bb824701ba1d9400d9275028e004c115826d2b32214442a884f06f237ec0f382bf07020efc14d88d5042609542508872877f006c48784d10c06183431c8147077d37fe9a692289aef03743b280dd06f20df48ec48399ffe2f2a1bec1491bfe30c2123c0dd048e1d7c6bb8d9b06fa020c41c4e4d8e6220fa721ce351729243e031890e9c6b2efc2d68ba49aef0374123875f06fa1fe40b487330c1a122c71a437d848e213c1be80dd0ebe35da351cb5b17961b94351446b904e196413781792441091e427846b048e0374428876524da49cc06e8407044e3292235c247010a0374235852502d228be290948488d7091c06e884f0c06183441381410292019c03f8a2f08d6122c22b4dff9bfe39aa6bbcdfb07ee21546bb424786fa037412383f707ea521a123c0dd0eca213c1be80dd1bf621541234dfb841626d451c87349bab0b2c4054d5b8fb21e7437285cb8f1e4f9444b437d86fa03743af8d5b0b9520e63fc8e608b9703743af85cb1072213c16a80dd0ebe1b042e988271052120c10545cb81ba1d7c2e588399b360b4400945cb909e0b5406e875f0d82174c2e5845500ae18343fd81410e6a196415d84ff09ee20fa360c03b007a1ce22e9c6030c0e051c10584550079172e427882701ba1d7c39c87330ff648c4137814710aa262c1c2437d81ba213c16a86c10ba603741be86c110aa21442e5800b028e521cacc826d04560e041d98c870425172e06e884f0d820b542e546c181ba0df442782d50d8220e44288a2f1baa1d942034dd5803630ac7488227260213dc652c487258d28be06e93af24da24fe2458c0090731b0406e837d145e1d9406e884f104e2144a1e860f06f2079c3ea873110160afc75f82c503d60e041c583b10426076c07c8dfb275224fca3d8877146226c44b68ca50ade20e405f8b28994b212c2a68e43163128be06e884f05aa4ebc3b2848306f121be11482e3049d1b061be80dd0d8221bc301488197922f5c5a0942916b121be042852502d2132c29087672602483439d483990722e1c5c58b952146377a41cd47b1a6a28c451589b11a8232746928839173655b458c88e7169520e63338e092a711b061be884f1862037443286030c0e13040a394871ede20e49d784d110aa0e04acc806510a20e2c10989230ece1f54360893f110221bc8fe8bca90df47f4437488193f228cca2f947a90df516497548399ede3cc41d983808ba7020c24785a10b52174c07b4835802a004c8fb45cba69a16844378378877f0efcacc437d86fa0214041885101ba1d942438e610a3e172c42782d5106a006c62e8c2b258d20d69368c028b970df406e876502d2180a26ac2f716a10df606e884f10aa0b546bb876506fa262c1c0948706f209b48ec437d81ba1d940058141109e21546bb82d5290e0de47b78483007a0e041df92b486f31ce439982c910150bd63b382290e710b7e9a58a72854340745e041e78e6a08ac0f3942d25bd083e5c68b9d17964ecc846420b8e7248c439941698a4a148439940dd84160374342816922b2076c0d7833d194906be06e805d10a221540ed884f04161a140b4917f080222ec4538a3907fe45649fc85e12aa606bc29e85250dae1b7c3e4860d0c1e345c0a4837d27160de4a0690eb05ea0a840f5820f003611cc25a873d1f6a0e7ca1e8f8311023a9426a41af88020ffc82f833d20b50376105886503b606bc06e868102d106be4288855109e082c16f86810b96168c41c81af11aa493c8e1955322220fd441a41af84160b7c2e58dd505be082c2e58681249e168c41c911124521204428885503b6213c51783d9271a0af47e981af1bf71dec91c4a2f8d02168c41c911105aa47dc329826d07023eec1c5822509aa41cc726833d259520e60a381a100150b7e428885503b6213c1058a2f11aa37ec34186870bc220e48da82df22f64c0431a86e1038e4c226fdca2f041623544288855109e178477891c32aa620d41fb83f51f5a46d241ad30100160b541c081470282194c3e48834945f28bc76e820a953b23443bb92d0945f213c428851710aa076c7c182f7145e40545ec8b85179637ec5ef4a2f9f063aac2a68a2f123a2a7451f9276a363181c30693a30a4212d2875c04102dd3eee875838107120a5c8d84fad8a7a1b5c36f860f038e50f47dd836c85bf150c364930105be34b403348359452019c7d693b72b1a20d48da530999920d04969ccd5164d3eee28b8f7127b23aac7dd8cd49bab23446ea49558dd61e420d7d3d9287a080c4aa8897147a29046618e8110f25144965839f035e2d52965d47f16f925565e88bc917ae2e0c5ac8955168128be5c18b5910c628ba41ac53d08fe20d4a65529b96ea381c58a509fa13e0efa7cec5410d06210c17684231a2e1b72125c24b11313dee9e180669ef3345c7984f6f986209b41348f3100f93c4e3cf93ca85bf0b7ca9345e5838e1792755cf79173d33565908b2313122c7a54ed3ad25a60f8454e4cd39d562df254ec98916f5) (ReplayFast.packedGroup 6 0x19426b8d970c161304266807d12463e0c5f48c4d10d2286c4fa89850ab23c0a5f5c0d30d321a5442985dd0b0e34ec93785dd20d6134422a8beb096d41ae93785dd099a01f49aa822b095a1cd2491c859287a08ac39a876927be1cf475e84751246211c4348a1b143233dc6618d3d20d64a142c88b4aa6ab383c95ac4b5096e01043be4923a87a08ac39a873d0ed221a41098a1b12464ad28afc3431ef72d543a58b50989b50f4434944b1436288c0128cc3130a276422194b108c2261c73f8c4d278e517c9d1862b120a0e6c1d28b44989b4ef45658bc926aa2d62069c69b0d321a540699277224e004400990dd003a2a943a5879d15ca21a450d8cf7189a218467b869b0d32004c00892770dca270482f880508a6216492b40d390c2034a696cbd717a22f243eb90e691f321a41c588f881a72fb41ff80d3260234b47bd492384b227d43cb40d387fe214ca468be910b21a54032846d01a6182c266858d22be0e241c5826d00fa0dec54c886911f3286c6618343093b2d5469a8b5886f7032c47c40d387fe2fb4032892308da22a4a64869b0d2a18040a480d308ae457c03e837b063e3c42069c46d0a02018c24d849d0932161c06994cb07020b0415c82511e21532e2169206a91b21641ff869b0d32214c45488e31bca532c26893012919532e47180651246566403e8d1f05820ae49a88f109bcb119c241873b08ae0b046f254c990b21f22a4dc7d7183a206413f91b8a91b4844a1f807ca9172f345a98b6928fa2f0a084c6ed021143d62ec90f4a913230c8904fafa36e3ebaa43c35316ad521647183dc85d70bac10282569bf314bc6fc547f9ace2f0aa38c8c110b2181c45687fd245a16ec09d942ea8d328646eb515f8d321a6ca1f83ff058605241c183810c02457c137545185d6095c14e883ea87f004c1369341070150be21a953d087150b634a9100a853051493a42df900224fc62982dea82344742d4540da2aa2e029fcccc5278d4fc604192caa7d72f5c3a58bc8a7c3556ca3b9560a7b3200c44193c1914e0fec4714f5fa87a330c4fa93b718b23d7a9dbcbd723fa2f22934c8c123c11016661840524d14ebe016906f228e052a942c089250a4c6a9d1d3c116c941ae8358b4113a22d62873c79d21ce21a29cfd48117b5388666189771c42301ca398b5c9c432dbc7108b82927f24fc00a42d987fe0b62134d2db0c7618f42fe8269113e238a617d0dd1c72495c6178c58a73306ec218538faa5a38e29c6d31114354da65e387a317b54d2e1149368a6132234268927500c62042965c8af033a49d430692a788aa1cca94dc081115e067493a860d00361154a42510190024402627c7f7189d44e689c8f2ca4ef1a6434d8014a4972a5467252398022005401b52298fae3b6a6e8c1f11ba148363a6921a8e1f4e64918870e879f0f3c20189b5249545fe34c8d02a2b30d2c824514d8ebe3a6a875c8bd0d364792851c16908aa082a4e1cb6116be44b44e18b12a13f4a6c5b9446b848e11ac839c69b08020b427ffc1471f5b100478f4e9b8fee4b7a235c0dd0eca091c235869901ba079c74d801107fe41ca0f3c0132682200c0f34f7987fe4c0a74dc24708d61a6406e898b002a1b024c5c80300fa222e241873288d7222c12380dd1a2e11ac3b2898a88d703741238d17002e052461880110c1a20042658eb308d5345e1ff8882931703744c5824700262004730498b848e0374360898b1bf6220c00a498b9002122c399488b81ba1d94123917f01ba1a1445d8d0307fe4d0400a8e9a8eb330944c546c98582347a123c0dd0eb2345c36482470d0e051c0d2875f10aa4074427865b1e3e079c7aa87d510a20e2c6db8cc9111651ea78fc0811e6137fe6cd80128d931d6406e8d170ebe234c123901d04161b2424486a48d93407436480131e3d1b263fd82e71b1e3cac36495269a2f091c68b81a501ba37fc040808310163ffa68bc84f01ba1d9468b4de58c02133444f4d1781ba091c80e8dfb290e329415d820b0eb2215468b959904560e241c088510bfa180498087c91a56127412a4d1781ba091c80e8d168eb3091c06e87590ebe213c80e8f790036366c0098687028e3d5442a898b121e37927bcc0dd048e1d647d680811ef13eb63af8855203a213c6fd8fad0d820044839cca51a3d3eb63af901d1bf6006400a8fad0ff6329415d88d110a220f48a3841507014076293852b0e651d6642787589fff1d940f34d7797424ffc2c847598eb2091c06e88551bfe1d946bb8081034a202c0f34d779bf6004cacc826d213e35da6ffc0dd0eca37fa7d6c6a5269a082a7bfc87b0f5a51426ffcdff0eb2091c06e83791efe02045628ca51bf6347c9a64f7f81ba1d6412394871ef3051c0d28f31a29a0e2278fc68710d63a6e00886c09bff03743ac82470d0e345e6fd820b290e329468f91d885770afc15d8734994b0b0416287348eb30374123852b1d350efe03e807b10161d9496f4247848e03741df87590ebe23443fc854102d2210c41d82991a2e180a517c341163d1d6606e876501ba091c1df875910a2006c2038169044e180c9d1853d19491d6606e8247077e02144278dff1e3e1d643e4802d127e4ebc0a4860d0a4a28ba78fc0dd02d218340a4807f09161ccc28f941311aa178425e8ef1008537fe6ff8ea58eca03726ffc24701ba0efc42a80850106))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3adc96d88f912b6237444f880892b720042a5857691f310040a3829091bb14a428f92b4913f0b7c307863f0c7618f44298be91f0650f43e495951d5a2a54a298bed0e0e07ac85f42df81a6214c3018607186213040a388591d6e50f42929517113e41b42c385ab05be2fa4404925f10d246dc4558a1b0716238c6619301099a01f475f81eb10f24ef216fc7d510a6345c16f873d185d227e0698607028e214c42c8eb70c061494a8b87d5287a49bc26085dd0aee3e0c40491b707165654363c78f18ae517a2bbcd1718a6004c91c84b681a7217406945238f3e28cc4fc8248892f0d6c4ff42dd97e6286c4fa82490f3e5652147c86906862fc2134c2cf1cd1034e430885301a62f1c5ea879d0dca370c1348459051e183c96d863d17b61f2490d8877005a48345f48a31167e200c54a82dd04521c2c39b81eb092e0942147c2691fd611b4233845910a6034c5e38b5717aa1e74372869517462ef45638a850bd241bc1478b6d05f2148c5f48bcf0e0a44a43eb8d8113ba33dc2ac855708f23154501824912aa3fbc95484c88a47214c069826908b2119c2368feb20de0a3c5b6812316ae2f1c5ea8dc3100621645ed9495273e28c451583d9152a25d498189d12a1a238c59f825923090f06a438b24851f2f1c34d8699242205045088067287e0e2c1e0829b17b656645f48dda84d3214c0698bc716ae2ef45ea8dc30d321a5432d855f04d2183c96d863d17b6359c5188a3314562a546a08e271d02274459f852316da15dc147935b11b90a3e401876904521cdc23a82dd17460b34147924115323b7c592452390a60b646e1426990a6034c5e38b5717aa2ef46e186950abe09a45b6885917b652545188a3314562a547138e8113a22cfc2bb88030a4515de1cc8bc717aa1e743728ba3158e2a145f48bcf1bb61c1c3eb90b1216611846e889868a47214c4918dc284d3214c0698b57178e2f54372869517462ef46e18b030abe17a41b183ff10b22f6c13487d510060b145f48bcf29ce43241c089e914060e2c8748e8b1fde376c97c8461225e256c4c7426990a62f1c5ea879d1b860ffc5ed857704d22fa43638853179e1f5c5e3879d1b860ffc2bb86e516061a6c34c85e90a462844864826d287e0c7c4f48d2b188e3a2a363c85311c622a2291cbcf0fae1e743728b030bd2148c86489e914063a2c3908819042a11d41678457059a13347ac426990a6370c1ff869b0d3222a41348de511c515de3728d1f2422052412c84c107061e5c1c589f929f909a65088923287e34acacc40d38d361a6434a88530abe17a406987d510b209a493b91270022004c86e801d154a1d2c8738c2f285614c4273d12b18c64672134c86110a6034c4018be91f060b1442c87c90d3222943ea86950cb6157c2f486c70c1e18ec2a5826908b215dc016913905b23e1427342698c1e216432d855f0bd2227c13484e6913f17f431d889f17d91b1e06982c51006216445287d50d2a196c429855f0bd21b1c68f84e71532032c1bd906f016251d478846c790a6034c40188590f921f5434d86990d2a196c2af85e90d8e119c236906f005a01f447c84e71b2e16ac54c80612272010481648f99f1650fa363c0d3100621643ea86950cb6214c2af85e911f2139c2d58a990b0e34ec9378c4d2569139e5f48f830d8e21a4a258a1b1442139c6618c3720d61c8421f8461130e266c4af8d2d8a1a46724afc9f5287a1e3a47cc85301a6200c5f488590d2a257c16288a511f20e02115d43d0455034e43080d2845733dc6618877280d034e069863d0f921a6431d854b25b6183c34d86950cb6214c2af822b00220b6469684590aee00b49428f1105ba08a439b849704a909a62d58269153108ae069863d0c1e1a6c34c8695045649dc00990dd296e495a115c0d30c7a1f2434c863b0a96183c34a865b10a6157c1158ef908b2119c2bb802d00fa3664942cf8317d21b1c9018f8595324f4c02093df24363eaa77cc60f0cb634b62af8d2d15321b1c4918f108d8f2fa43634d2d8abe177413446c7a87a21a450d8cc310ee2dbc5ac82f91a5909a64af8fb7287a3c4402084bf0e7a1da443486c71a5908ae42983ff04d222a2069c69b0d321a5432d855f01a608ac93b91270022004c99a902521ba00744c1802f154a1e743a586e515ca21a450d8a19144633dc69e89d90e0a426c5398461130e51346e8c6e51ba254ea115c8610455313622a8e0e94e7139c27086b692471da4826422b81a61a5432d88530abe21641158099189a419c83780b11e2251d454c8fb714e6457c7c18922989b08ac04c885901a61a5432d88530abe0dec54c8c4d1f062fa47db8922989b21642af8a73a2be3edc4348a191a7a248c42394e50b2211d45394beb8dca2f22491c8691446276450d8cc32896313427384e1278e1adc5df422b90b2034c34d86990d2a214c115845908ce15ec9d7807d1b323e0c5f4913928962a64549804106b23be47c2422b90a61a545f58a9901a62164a1e865b0abe3edc491822b1f062fa4a258869004a286c5118cc3130a276422194b11a5a4f1ca2f93a30c5231342308559131e2d2c5ce94e7074e014a696cf8310d2286c4c28bd7177e2e9469685590a663132835d48b17a108ae34d86990456134422a8a73a9fe3c42115cd3b0b0e39bc03e8a730456127c39a49239f6e216432d855f00c6) (ReplayFast.packedGroup 6 0x11746e38bb9188a32346b590e7182614d21f3c6e52a7503ee3ca8d2d15a102b6056917501f50dee1a48e3881f7218407d413f85da10ca07dc0fb015a04fc1bd83e7118211c43fe84970c7e18ec8f28de6892f02b43fe860728e206742dd4471815a105646088a6880b084c306437b81f602b41f388c122410b8620088ae82cf177488a413f815a03ec99283e681f7218409f857f01f504fe05686990d36059c00887ff095a1a6434d8167002203ec837813f10b2105405881231fd634ec4298471229215ec08d82e085b31d8441040fb90ba218405686990d36059c00887ff095a059c1bd85fd0d2a160c05980fb02ce0dec2fe85830166036c2bc86990d36004400c82d9015a216430788530ffe1a5432d8497080a519454944979042383c25d80412981101675d91e908ea10144dc85991f0d0dee05686990d36059c00887ff095a214c0b3837b2875105600c80ad10b2052490883ff070613442a284f32956243a18fc7f726c509b6173826787f610e20b3c8610d361a6434a80ad10b2214c24b845908e2059c6e192572952437439e87411d363fc20b3c49708ce214c05686950ffe01f40b3863f25b61604133826d07f60c7c7e4426da2921054a1d4167815a1ffc256849720de048c233807d08e2214c42c816704da0b8698a8b6d17b64da4a06426d90a602b43ff869910b20ffc1368fbb044a2ab20b3c49720de119c03e869505c2419c6cb8167082b177455a811a85c3177405687ff0d361a6434a8859287e050420a83d7229200b4170883f0952481a24bc69b0d3202b442985211b8649dc0099239007a417c1ac89cf0ef212ec2ee84968a4302b43ff83e7095b23048ef43e9849e28a416643e790a620da16fc74f16790b765a087ad167909c63d686e3242621da11fd3c1115d044e1a18814815b214c05686330d0a1754301811313be14f436b88c320c1044e05686850c66214c65785d50b0e21840898fed1d5e20da089c0ad0c661a1430188610982214c42e8859287a044ca448f8317da2f545ed8bcf20961f5c36341138d0a32bc0a385d50c66161c430906d0c06345c49f823f09a214f424386d9022612da11fc6851a2e132c2a185771b6104ee11f822c815b218405640d397ae09245e840ad90a604ec06980ad08e22f1c5ab845917aa1e7437282df10b252545188a950e0a2fa47508ba313a21c2c0fb8a2b12ea28cc7408bdb16da0be45de891d0ab2155c05781230afe181a09dc0ad0afe0b7c42c80ad08e250f422c80d310a6180c26089df26ae565409d8f8317d24bdca25945f27462a4c2d9839916c104ee0698603015a277c29088592a2e11c43e4802d0e6502b642e82df10a6157c2f4813b0c1e18f4a1e80ad17aa2f1c5ab8bdb16da52541cc8a3313f209c45f48bcf0fae0924914850511b909c642980ad01a63a845d18bc716ae2f5409d863d05be52545188a9513a22cfc3b48a2b12ea28cc74086e516da2f6c5de943d25b609d4a9d85590aae02bc091860d042649bc25a85dd274102be5b68b5717aa2c0c5638a85290254348aa83d907ce0fa413188af11da1f544b1891105b614c440d40ad90a604ec31e860f05be034c0568be9004e02bc93785ff042609c425a42138a42115493a40af815a04ec31e860f05be034c429860d111a0b740578be904e2168c78894751532084a16ec2df01a61834056814b1a4509c62d5821390d207a69fc9594815b04ec31d80d3015a1834937857903d2006410941e9827615e406980ad0c1a49bc31d81e90036084e26884ad236107a609d857901a602b4306926f0c76537424184ad09690516a1e8cc313ea21dc9db40ad81a6214c09d863d27b202b40a28011100212b473040ad827617fc73785790c7e0b7c40880d31d4218f4429943d0c764b6c3078d23294602b40c988af0faa3c440fe82271aae07a454c872f04b2286c66189f510ee2fac3c8413b85be034c42986030c0e13040918859287a04ec5e38b5717b62db4a4086e507320f6467486c68277034c30388590246180c26082df10a604ec7c18be902963fb42c385ab10d2286c4af87d51f062fa44348a1b12be4a0c661906b287a22bcaca83d928e60b745b5414ba2ba0674457413b81a6181c42c860305be214c9ec813b00ca0184109893f2836052c89b852102d2005c537421381a6181c16f813b033a064c45787d50c0e018440888592b2a084c2c385ab0e5e286c661945f26225122109c57d1c4641b209dc85301a6181c42c93d90c0604ec0a2904e8277034c429860710b24f6430182df0276006c10984d1095a05a2109c2df01a6180c303885310b24f6409d827124de130403184cb02962044916819d115e1f54aca82130b0e16ac3978a1b198627d4a2f8c5928911cbe8af8868842715f48368d57042607a43978731096904ee601895b00ce537409d801492b7018c266807b02950b7e43082de91f30ffc9e1489f9ede380216fc85d01a6214c2af85e905be2f545de8bc70dca1e7442c8bdb113e2fa45e787d72622280c40b853111ba183c30184c10d8e0e2c7d78eb691bb1b9471e921b146627e42738c58913f214c5ed8bd51a2e3adc3ea88011c72051c303860d0c1e130471e8c5718b10b7e42980d305be18ec2bc857f0c7a3adc96d88f912b62fa4a1e860f113e56547e98a991ce9227e06982df0c7615e42bf88530c7a)) (q (ReplayFast.packedGroup 6 0x49a434a8be307f6103434d86990cb62e4c5348ae717162e4407c8b9516621d444348a1b19da33dc6618ecd1c7a34d4314838b287e039c5c6875b194a347c4c540e795ca274491f4093815a039c3ff809301ba24bc3af92c081271a5405682cd03de003c2bf82cd0d2a02b40f7800f01ce20845f1865b05b20d742bc809325b2498c6eb874905cb0d245bd8b2f05ca082412b80412629024e50d8a19144633b452d8cc31a7a27641899107206e11dc23c8ca319b600d4661854d05461bac4c280a501263bfc3128b090d7221ec53985831d9a37b43b8c181020225022c1c6251b5a555448683a11b65024e5bc8b65177e024c01f8305247a18b44f2435d815a0b3434a81ef17da003a17ec6252abd0b661668695015a07bc9e6800e83df1a5416680e7015a2f8c40782a30cb643b40f78ac716062ef45d18b81179e2e4c5ed86eb0c4a153416c8b5710be2f1c9668a31146a26c46a089d91eba423435b955508f2304216cc625179e2e8c5818ac7150a369c5188a351a820b4c4ec82d9211907be05680e721da0ffc166869517c617a40f78b9f15d62dd45d286eb06aa2d2c42f835d173907be05680e721da0ffc34a82cd10422f8c34d865b0bd22fb4451885f0b0607bc96c92f305ca4c5407e804116020bac12b82c1044a46041c08063063a452a0f7c3ff0b0615347c182a3143628645118cf71946330c69e89d919b6423488390df206e07bc3118479206e330c65182fd16f62edc304923d161221ecaaa8a7307424a72311d52128fd07be7c182a317062f445df8bc91b5a1d046e3874108f203a40758bfd2282307c3d381ee8b072b9c9fe8b8f172a2e341aecdd714360bf63a090c885b311dc23c82fd05f645044729555035a26943119040859b039c16691e910be5302166c0ad0d2a039c32d82cd10b60b646cd898b11461dc45e38b7b06ba160a3b8cbe311ba0c244b18bbd17462e045ed8b6d0dca1dc24b1c7ff12c5296e50d8a19198634f48468a5a92c7258c23a8eba93bf4bbc0e1945492c715fc84689b9121f330c714956291bb15e45c948a38ffe0ffc0a48d1f07060ae41dd8545107e015427992108c0333148d7438980fa1cec22b82c10c020e22166c0e705b253046cd82e504524d443ff8a2904220b3414e88a31079039e0738851015a11ac06e869511ba2e445dd93ff17422dfc5b585ad10aa2f143728b5505f242a45d088030cb653cc23a8eb891bb237405680e708d6037434a8855121d24fe5b285ad16c1243e49f890e92bf15342c9490fa1522dd42a6890e927f200c2bb490f9f6e42f45a348dd815a039c06e885510062dcc5a48351166215de1148cc081cf20dc0738577102b217c5f4457781ce15dc41b885f0cb62f3c056869517c62e8c5c98bd50ab2330c5de8bc7259a216c5ed4577906e217c2bb46c7aada38f45d2463f8e8a498a31ed0d514322fca2bbc69501ce02b45f1865b17d221a450d8a21144633dc7408c3713b240dc2bb8b9f14da2e1c5cd8ba1110e2dd45ce939b1b5a38948738fef0f3a1174298881908f60b5c9a345ff88ee03ac074957522821ec40f7c1ef1bd515de0738be9015a1a545f18869106e0c242bb8a1b198617fc5dd8bc5259a216c5eb463b91362daa2ffc0e717d202b434a8be310d2286469e865b106e0c242bb9107211a286c6518cdb0a9a288c4ec9037144230dc7c185ff178618ce64684771a3117fe0738be9015a1a545f18869143234f432d8837061215dc8838a1b1946336c2a68a2313b240dc5108c3719ee3e0c6e0845d0bfe3df42fec5fd16d117fe0738f8317d21a5441b80ad17c617a41ff90c910b62f442fecc8d1a3115de4348a21186e3a0450d8cf717162dcc5c88b8f171a1e745728dc10fae30747d38dfd10321ba44c782d727cd039e41b80ad0d2a2f8c32d88030aee039c5b68bd517462e4c2a6885f178e17f4372874d167e53cc23a952b174517f605680e70d2a20dc2bb8b6d17aa2f1c3ce86e517262e8c5c08bbd10062f8c32d854d16062b1c17f891f14163ae4894893913b2277423a8a7308ba3fd46d6870729e603a48e38b3e81cf20dc2bb80ad0d2a2f8c073858717421d2c2e1c85f1739161e2c086950cb602b42c38b6b0b86217c5e245c390061b943a78b3d29e611d4846889b1371161e39e87510e96217c2c1c803209a2ce22c0c0ad17221d2c7a140e797ea1a54073857f86922dd2073c8370aee15ec056865b0d2a2f8c4348a191a7a286c34d86990a9a423423a80e716ba0bfc4c286e504161d6c5bd40e7906e15dc2bd80ad0d2a2f8c434865b1446276481b885f10d2286469e9107211a11d42a690df1436328c66d8a2313b228847408cf7100615fc6d680e729e615f41ae8b388afb21a42be8a1a81cf0a8c5b3931b0f3a37046e3845d29e62cb48e38eb103e6039c779457f976e2d942bec6e51ef915ee056857986922dca2bbc80307fe22a442d88e28ab31f5c2a686eb1d2a11dc23c8b03150a26e44f48d191fe903ee5ea8bc70f3a2f3c3eb8b03150a33dc4fa9551100a371c00180531212268c4ac826501f514862908b7c895b2ee425695288a433074256c4790b85125e76b847a861b2b940f88869143633dc3ce91db1b8e20146e08363143234f45108c3713ea328c2a690df211a441c18684712ab230646d980e712a6266c80482650fb603ea238c54d1b82) (ReplayFast.packedGroup 6 0x3ee5f48bcf0dd62f543eb83630a9a3a5407d8558877b0ef41ea40fb99462fa4ac580fa850719a447a8bfd131e5574a0586ab05063f822bec3ff0afa0b148ff840d17d916064348a191a7a288461b8a1b13ea33dc7c18bbb08e311c45db44ad95f62f0c6e384ac8afb0ffc01688ae895b2ee45e18b530cd2199440295591841056e2c4802f015a2f8c1518b9317162e3c0ad8b7307f646fc42b8bef01362e421f4d26f26cd0f5644f88f91849056e0568349172500be056858917c60a8c01688831a2e200c74b91e3058e056c2a6807907aa2dec5bc8ae3154e29945ae8b8116fe1d2c17f88691436286469e802f08ea164420b86690cca03a48708bfc87ab0d24401892310610e3e1c78c1e85830064160873a863f1b9475c42c188aa348a0add1e3015a2372017d4a5130900b6056865b0d2a1a6434d802d119649dc99a8011224e004c01b854d007a16b401780dd229a00740ad9257284238f47548a3508b227643b283d482b7213c017c69b0d3200b400992770022449c34a9335015a196c6e1831f0582495ca108ff1015a232c2d68013002200f44e08983005e00dc57c83491cc6056c00e882107d2437425688690e920d0c824905f05de3282256c5ad130600bc50d8a1919462c246f68d3d213640ec2d6854d1436288c6518f4b13b22c241808a731f010fa62d6854d0e82375c73d8a2308b227641eacfcb0971056e2d6854d1c5a1d1450d8a211432288c73d8ca3186e34f44ec909b14e637b4883908d1bde40ec35c80eb08f2056c4a083d5043a3e02160c02d05810f56074847908ee03ac61a8e2d144230dc50d8ca30e8a16b42a686e31eba17fc3f18e8a863f00b46e180ad0d321a6c4658695266a449c2d6801324ee004401e8af90582495ca1082d9063e007216cc011002600f457c8c7518ee4372160c69b0d32399c6e140e796d638b45b44093a45e2d7a016c0ad012600b406e88bd23c100b604986950cb602b42f4802d01ce2f3c00782c10daa05c65ed8b9317462ef45f18bd524321e7c8cd8a311466330c6a089f90ab24234124873f08f23142073c02d01260fec0b880ad0d2a039c5c38b9b005a2e7c5f18093081a0a8c2f48ba1110e38b43a28a1b144233dc66189f51d0230dc3638c1d10ae2e749cd879d15ca439c22e881912aa08d413c8531121635aa073c02d01260fec0738171a37e1ffc46082e710423cac41e8101886610e49809319053e05c41ea40e78d2a00b40568be301261034151865b01ce0b640808aff15862eec82a8bd7179a1bac1f48be90e922cf425689b913aa441c84686b90d6e11e40c0810520fd12b62a68ca319863d2c6f6887b016a0e2c188938117e10fa62a692d91436288450c8a2319da328c61b8d3d13b23b346f68c8d220e1dc435c410187121d143a88bb917a2548459d919b146228d44d88d4113b237b488386b9016a040406d81a91dc22c821c4d2d91436288450c8a23186e34f44ec9107211a40dc189435da3362f42189cca319b6330c2a684ad23362f44375863317a10b6604980ad0d2a2f8c016885717d23e0c4348a1b058218ec049802d0cb60a8c056869517c6039c42b8be910d2286469e91071446276481b908d0a9a286c6518cdb144230dc049802d0582215c7c18be90d2a02b45f182cd9a7a3df45b484770bf90b0645b83fb076e0e0416288a881cf103405685e914d22b9c5c593fd17222e3c5f787d70c7a11e423b809b10ae2e545f9879f143628846768cc313ea3a047668e3d1a6a1e3c73486290502240204dc7d7171a21a43ce8ae51436288467b8e81186e370440c8c1d1f4e09fc11a898d05b500b6056869517c6024c934880323c600b45d18ba10d8e55b45d28a3119da31d44348b9d0ea201e41148b32805b02b404991e324d21a545f1869b0d32196c073802d17aa2ef490c8bdb0f3e189443b8a31146a2a544d88d4113b237b453986b70d7214c40ad809b1d0a082a0f7c45d0e9a471c90f41e785c608a49a8409b96062b1c54287190e7a1da43ad8b3f178e487c22e81f3238e36cc04d8ed708fa257a016c0e7005a02b4049880324d21a545f183fb03ce4b642c381ef00f208a478841ef8e7a3dec1ac81ef220a4f7a0f7c2e304520fa20f3c093100649a434d86990d2a196c0568a1b1432330c69e908d08ea53cc105854d23c61cf43ad943d03ce21dcaa6857d0c11079e5f589de81cf024c8f1802d015a49a434a8be317262e2c5c88b5f172a039c43485811e31039e3cf80ad15ce29a432d8a1b143233b467b8cc31a7a3b348668e3d011218a45a4890510be39fc5c694c71b8100b6056809323c6200c934869517c60fec34d86990cb6039c0168bd5177a48645ed879f0c4a21dc5188a35152a26c46a089d91bda29cc35c80b502b607bc0f3898b0292423c05941ef88b22c0c563873d0ed21d6c59f8bc713a2487c22e8b5703d6471c166959901324762016c0e701260fec401869b0d3200b496c873d03ce262c68f814905820ae4606807907d23c42016c0e7015a024c8f1880324d21a545f183fb0cb628645118d3d13b2423481b84751d7a00b44c586c90e6d00b632d8a191a7a423423a94f31436328c66d8cc319ee0d8c206873d0eb61f24a1e802d059a3eac6e581ee859b3af46068149071107be5dd8bbf176e2cdc71e8d3515ca27446e38d3281cf0d8c056809323c6))) (q (q (ReplayFast.packedGroup 6 0x92440b8e25133618a422385050991039e5af8b6516de2dac0738623998a466a0e9c1d3264a15fa0e9d3d90b022e7a07bc02d0afa00b40ad81d30c460f7445b8bf5005a02140ad81d30c7a188c1ee88b72566056c0e9802d0c460f7445b863f10ae288461b8a1b13ea00b41ee88b7010a009c04086951e360b1c15e92630fae389423a8d89192616842608ad501ee47f4088825529591a5601683dd116e02145108c37143627d401380810faa498c71284751b12324c2d084c115aa03dc8fe81110e1e52b231ec5ab29c2168c24093088c47074c0ad8081010a00b44418803058e0f561608389a612122464941d382b600bc0568be317362d840e98b9f17421d140568b871c5a288461b8a1b13ea33dc3758887155e29b42f482ff1ada3ee44c2855111da267c42b8ba1173e1d144438b9d1e06439c2828d6a83a7478c2bf415b805e00b41ff815b0ffe4c9478d857e82b70ffc056802f07120f542c08f1b0faa00b468b815b03a62e445eb85b90c4618ce5f48bc50bff4e3443441d382b60e2401683ff015a00bc1ea85811156238c78d80810faa0b5468b85fd03a602b42fe8e2d1436330c8cd885f2b29074e7168a21186e1d147c181d28bfb03e4a00458197c62e845f98cc50d8d056e1ea83ff005a0e2416a8d17005e02045cd8bbb0bfa31140ad885f1cd9156631688ea82b72efc5db931113d2056c71243d587fe00b41c480ad1a2e00bc5c78b9f17722f44ab78f1b0b721ffc5e6835d18ea28c45e18ced0bfe4fba1c4c02d077a12b45f641d38e42056e23a92c2805f0a8c01680ad0bd21624017815b03a62f3c00783ff0b0205c2189cbdb0dd615343128b03158e2a145e39369259a4a5451883030602350400f830d12224504667417197b62e4c5de8b03158e16245ea81712432466c3cf86650cd228cc47a89f91346467412441d38b12056c056802f17c600b42f48313004e074c1ea854d07124c94931855918b60b9637a88690e920b945f64559a64a4a32255c34916f10e26056802d005e056c189802703a617a42c48be307aa12ac2a686f505460204042823f0faa48c415f83890c662eec5b585590dd621a415a874916aa328459e46338a9a16245f18bf3143627d466186eb23361e7c7a58d35261e2d921c4cbd7160e2a245658bbf0e8a2fcc51083891d0230dc33290e90505070e5eb86eb03862fca255c589179a2f8c040808506ba28c467693ef0ea22cec11f9231057e093c12a8209008212aa0e9c15b005a0c4c2c480ad005e2f8c0e9932501f6498c1b4cdd72645074e319815b06261624056802f17c62fa44348a1b1986346c4fa854d1f0650f44c281d328be21dcab5954d0c121f5c1b48c5e83a70a8c5df834903a518ce0ad802d06261624056802f17c62e3c5ca8b8d1bae286c6618633264a38a2319c0ad0b122f8c0ad802f172a2e2c2f482cc862700b41ff83130b031ffc4574521a4c61d0499143138a4200bc0ad80ad0bd2160418985ff8bfe1d14311c85f2a3117fe42f95a08bfb2ee43a28bba862717a4056802f02b60ffc29085810dea16245f182a310d2286c661835d0bfa161c4348a1b19860d746518cdb0a9a0d8c1898aff17ae55ac7a5887b1bda21dc8c683110f524bb2189c54d10d2286469e8a21186e1bac64687d71c4a43a4189458793ea330c5df8bbb0f3e31142c38955071609641c045fd805e00b41ff840d11c622aa189c54d10d2286469e90df1436328c66d8a21186e3a048728283062616522c3cbbf1a6a2eea1aecbb906ba2f322c0c58917c60a8c5f488691436330c2c185810b0e10340e9c8691436330c0e98bd7259a2f120e9c8691436328c66d8a21186e330c3eb8c1d2336074c5e445878b122f8c4348a1b19860d245c1919b16fd160e3118bd08a4300bc016858902b602b45f185e907ab2e2c5ca82cd264a15e2186c66914fd0b365c78ae714d22e445f78bf30f3e1f5c50d8a21198627d47408c371c7a42741248819102e43a4314862b05021414480415b815a00bc016888327b2345c40183fb058e0af403c815b177a2e4c5b68bc717b64da42a686e50c4a4a920add3151602456a07dca1b1432330c7148beb1dfd00be42b802f0b1202b4186800f005a15f45f18be910d203ec2ac8b6a81f702b42c48be3005e056c186802d0afa2fa407d8f830a9a1624056800f10d2286469e90df1436328c66d8a21186e3a04151852107aa32343eb8e25183a439487481d305060b342ca45219efa2d92186c02d005e15f407d815b0a9a16240568be3054617a41de84ad16fa2de45718aa714ca2e045bf830d1c5a1d1437587d70dea288450c8e81186e34f46468e2521d214841419106861b16245f18be9061912b61ff8471916e22aa186c30d08e221a450d8ca319b6288461b87d7183a514c0e9c86914423a048728a1b194633dc572879d1b8e074c40c823504fe0b6c47589612ab225240fc447190d2286469e8a21186e286c4fa8cf71f0611c2186c54d10d2286469e90df1436328c66d8cf71f062bec5e18b53095a0c322bec7ff187915665e686eb015a226c50d40fb805e03ec2c480ad0692003a1eacc7916d103ee0ad802f015a16245f182a3005a17a42be8bbd077a2d5c42b8bcf17aa1f5c5818ac7150a0d8c2a68be9178e1e7407d86690cca2ff46308a031fde205c40c82d722461e4cac58ca713f5) (ReplayFast.packedGroup 6 0xb40568be3013603ec5de8ba317022f6c5c986250d560f6432a830902b62db41c98cd7146228ac4d889751bda2b1c542834705fe0dcc1b88ffb02aa02741318fa082b700b404d86ab015a2f8c07d8ba3177a2e045c98bdb0c4a00bc34d89b90a9a056c2008e3908f22f1c96686e5068e0d145188a2b14162c9459f89b106561d8c6fb859708b211d429f92ae8d5722bc45587f711c5195607d86548d372f6c0568b930c4a330c6d392cd25cd19965dc8dd7176d15ee22c82090e2d0d760a38401070503ee0568be3013603ec2bd866924c60d245bc8b8316f64b346628dd681f70d74056809b17c600bc016866522022fd43fb88af08061a6c07d875725951a6e434873d259519962bf802d02b61fdc4578401013600bc2bd866525fe00bc3fb802d115e100439e92df0d3600bc3fb802d115e100439e92df06922de45bd834f259a1d3c58a8a31165e01044d884870a7e12e422c8b088d371cf401680ad25de0d3c5938041090e14fc93684b88ccb02b45f1809b0af621a450d8ca319b6330c1b1834916f22e0c571862510f6464c43b815f0f525194976463f93c6089c9a944798fee4bfa1aec6650c7e02b404d8be310d2286c66186c7015a2f8c04d88691436330c332880f0bd20b341ae83cf10d2286c6518cdb144230dc7408cc30fae38941418479177e2de43cf8699a1b6205a166cb8b059a2e52332c09b101e02b45f1815b0cca19a61a4834310be2d1a332c0fb10d215663a5932282b7026c471802d114e00bc6908110813702b45f1802f005a056c2ac88b710ae1a54007809b0952229c45583fd187e16ea254cf8317d218ec6b2409b82b602b401685590d2a003c42b8f83116e2f8c017880f079a2fa44348a1b144233dc7408c370cd2140c04d8b87173e0d0c254409b815a00bc5f1815b005a156442b8f83116e203c1e68be90d2a003c4348a21186e19a42818a191a7a286c20685e90cca21a45108c371f0648ec50d8699050621a45108c372a9e026a34cc4ad171519965c78bb90cca2da234ac8b7224119a699a8ff11196449c91d82828ccb27d467b854d157e2bec53e8bc3249a3704183830508ba23a400488ed1326268c23e8d6b211a1f743348910884b22cc69084248ab34f348ea42e190120b8471c44a188f21282141c86914423a043eb90e50a9a1bac50c8d3d186e32348748c1d1436328c66d830d044230e45fe910712920a0c3ce8ae518c2526a256cbb90dd60f52254c7451c4a203c5ce939b0f3a2b9422e949b08f6265c4a6447185ae1e820adc02f005a056c45b88ab1a060ff4733935a86d3200497f4185806a00c40c28aae82b7215c0168e9706d202b40ad802d22023a5c38c8be3005e17a42388a85158e2c0c5de8e3917262e8c5c08bc716da153417f86e50f3a0f6c426891f123a25cc653893913ee0d1c5928345167e0b7c02087690faa4ccc3c8878f042a098413184c1067603a48388f610c1e42348568df6894319948464471815a056c2bc80ad17c60d245ba8b7b16ba153417f83e78e961b948c343d597364c4c5b243cf806a00c420b8aae877b4cd481290dd20be15341f342df8ed24fc20adc15b080200bc08882de86d32fd45ea42df82b6100416f93cd28390b961a4905a85bf00bc3b48e608583089c2034251847e2f5416f8bc4847f2ac48828b3e82b700b4457802f05a20446400938e805f0214056802f01ba00b444180810eca37ea057cb8305fe4a545ba403f8ab22d92017c02d005e00fc5de8ba302b62f6c08886d517aa0fec457879f11062f3c0568b93233628cc4fc82490982183409187d512aa28ac4ba8e811462389c37582bf010a0204918931f167e084c5b6921d1a46223417f825b08ea02642d18ffb0e4212840578e1717d1084e04081d30faa02141be807d258611d45248be90e41044601f8b81015a056c5c98bbd17b61894016802f047e0ffc5b68cd7145625d41c98ba307b20bfc1b9834702462c9430683ff058e0b2c5c08081010a49d410982c119261684013834502220f3c59f423f915622bc3ff88e282b700b40ad83fb08e1056e01f815b170200b40178ba3010202140e993090b461744a1c41d3803232420adc03f005a0ef45ab84ad28c903de5af85b916c900fe05680f702b600bc042802d03a618f411f932507aa009c931836905ca08fc0ad802d07aa009c3ff80ad005e03dc0e98f1b057a4c941ec8579251a286c66182c706d2558c01f879b107e25dc17f834d0c662de459786252abe082438b84a904a118ce1c9900a86d300b4042863d24c60da4056890f14350f56056802d005e056c07b81d3047e1ffc78d82c7010a02041ea4559977e2de45db87a322a908fe056815b01ee00b49ec802f03a608fc15f8085010248c43ea80270c7a15645eb8bcd0c661bac1a18b5519422cf43a48e0510d11566056815b01ee00b49ec80e7005e074ca42840d047e0afc042808124621f54013863d054617a434a86990e8a2fcc50d8a211946330c7408c3721ca156434d809915aa324c23a8efd0e521c8466890d300661bb446d469b815a03dc016808502b600bc0e98081047e348c34d9275151644da34dc02d192115668728a75177e433469a8e3d1cd24c7c1ce85588d332f44ab795a118ea2f0c65094448d2b29a45738b8b171e2e545f78bf30f3e286c5108cc313ea3a0461b90d310ee)) (q (ReplayFast.packedGroup 6 0x3a4471c40d381a600b4005813b0c4637244538583118216042fe8c930b4216ac0f485d1223a181c307885f051e286c66193c728f507a6005802d0c46034c09d8dc920c9034e016800b0276188c6e488a70b0623040568581287a17f42d0921d0b5613040f48be910d2286c66189f51a36034c2c3824920a907a609d800b0c4600b46e488a70b0623042fe85a10b56324c78d8421015a160404185d1258644748e080170c0e183c41381e9064a36d410641e983d21cba31ecb95172231d45c646238b0204ec041800b005a17f431e86690b0204ec041800b005a17f4311863d87f20b549614623801600b42fe80ad0b0249b409d808318021806300801725851806017802d015a01fc618882704de1c4c3ac92208bfb002c242813a8b07372477a45818b0204ec005802d187e020c01785831b920f7457e8f1a8b0704ec041800b005a160c2428c930b7f4b0c88e8c310c1a22142928c7c8b0704ec00585d105591606005802d027645fc45b9315091e17442d0457b8b7e2c5c2dc8b1c8713089c4f9437d81e6401a09dc00b005a00bc16c83d51e3622ac09d880911820df4016800b005e0b641ea88ab1e3604ec40488c105a2120498485a30ba24c520a2cc9910d104ee005802d015a00bc16c83d507121aac99d92731e360b440a284ad243a32d4a8b819b2612181c00d875b104e494439c84b902761c5a256c48900150516168802d001618f401782d907aa0e2405686ab26763c6c3ea8489243a32d4260819501e6066c9848607099a183c32c814502f205dc50d872f1daa0c94218823d190d12a65b58b6716de553463a43d5834206742028c92871300bc0058f1b005a45ac40482d1071200bc0058f1b005a45ac40488ab116e0b64246837d929632d216cc01110690b46005802f005a0df441a81471ffe006c93a42cd801600b4017837d05a23c6c05686ab059a051c93a86070036209c41442d188024d0400a91f6859b44446298c92850702d47704171826e07541ba40fba19a4bd48fc407180e22d9204dc6e318ea226a038cb6f16ce39545b5400b815a2f8c016809b01f610340058bbd172601c40078b6d02b62f6c3128ba317aa466c5188a3513b228ac4ba8d410f3e15345638a850bd20bfc18692950dca4b9c4d8854d2b160b62038c00b01f6026c05685e905062f3c36a8bdb17462e4c5de8bd5243205c43cf919b00e228cc4fc888f0d8d0a0e01680fb07f2002c01788af10020b4471c400b801603ec056809b17c600bc0168283004e0b345cf858106862d2c42f8b9f173a180425442cd801600b41418027013603ec0568be3005e17a407382cd0a9a0e541ea885f069e0d0c7888b1105de2c0420ad24103c608c21eacf83082a12a41ea8a1a8953230443492f305de1d046c1834f21ba2c7c23cc3fd2a8110567c18b6926be160a1eaccc307aa26149668da8872b2f443758eff14320d0c6eb8b5910be2f22166c02d004e02b45ca8b8f059a2e3442f80ad1e310b3605688c1005e00b43d18dd714360d346618b3110ee21e4177860f0716180c3038cb31b0a48b2073cbe3059a039c2a6835d072a2f34254956b0dd60bfca8c92931a9a1e6c2bd9102872b2f8c1ae8415177212b450d8bf286bb070c5e84283801603ec04d802d015a0fe41418b9f06ba1602141c0ad005a2f8c04d80fb001617f41fc8283072a11e41ae86252a32170e42f8587a87a2fa473a447987f200b41ae8bba872b02b45f1809b01f6002c2fe828307f20e5420ac41510be203c311828e882b203c5f4862310d10e564078bb917e6161c50d428387f200b45658bbf17a20a0c5eb835d918222aa141c74505050b664d8902f2a023fec379839511ca14cc49e9564801711e420a802d01f6056c056809b17c6002c1ae82d917422eec5b582ff10be50f45e282df8dca4a5216cc0ad17c6026c07d841508f2002c1ae86550c4a31d42e180ad17c6026c07d841508f2002c1ae865510be15343128c75005a056c01780ad287a21dc7548a31069a0d3c22c89b116722c7c8c98769008202d416f937510020b6493981bb09723b842418a908cab2e6c5b2854d05fe0f9c42f8bb686bb00b40ad8e6d0c4a4f1c51889b11a8233b4434873d260a54647888625005e00b41ae82df10020b621aecf110c4a1534584919308b202d4089815b015a06ec0208ee101b6165c23a927309710b7e16f8e60801711e420a802d01f6056c056809b17c600bc1fc8eb705aa200400583b106ba449c00a80130c4a0b6400e400b805a0fe40ad802f1cda1894a8c800b028e0b6600a82d88bff1cc47964479815a2f8c04d802d01f6056c20a8ba50a9a565423c8b6f05fe217c250cbeb27d6461a23cc02d02b600bc75b83b110020d7492b439591ca23b46d9893504b60e5409b8374882b03ec056809b17c602b45ca802d02b62e440178f19082a11e4041880122fe22bc21084a125fe2e32250c6e518ea4dfc30781eb064a3fb43034479815a2e54016815b172200bc46583fd115e3d0c3ea874b0bfd1056016815b005e02b475b83b110020d74465415b8fee105207dc0ad17c6056c07d8b9301362ef45d18b810d3626e45e784a10dd62f6c31285e908f22d5c42f86548d8f1e7c52646558dd62f6c2a68625158e2a145e38313259a1fb45188a331362007c4fc8df7133e467462c44799b4e0bdc1698a3082b7) (ReplayFast.packedGroup 6 0xef436986cd262a481c020915a877b002c08888c322b601e404194970c7d0eee67b874b15a2475c1f3411180f241cc00588c32a59026603c800b0d0a02640888f4f114e0f541cac2d905cb28e429294e3192618342e6911c8223026408880ad05ca0eec8e4839487770264088800b0d0a4484ab142e580161a148bf84a31155044603c800b0d0a464431b88ab059a28e40888c932aae14948884111859a01e40058685015a044417283af22da215c42d8ff111964cd486e83bd0b5e51a2172c00b0d0a22ac34a82e500161a1431b91910a4a180a088c2cd0016464403c868522fe04442dd42cd80161a144558637230504460058685232201e469086950221070e4ab899f2a2101e6005868500f20d741e080ad03860b341dd8b9317462f3c5b6854d0dd60bfc505891d145625e41ee8bd50ffe4c944568b8107b218ca1eec2ff0f3e466469a922f167e0e2c5c082e307f610ca1e0d4c51e9d0eee056800b0d0a01e40e182cd06ba009c1dd88750d520a3c3ff88ad057a3b8a1ddc3fb11550b863a28fb71e320b8450d92d926090b866618f4b1a6a153489683991695070e005868500f20d7416682e117b6070c992956283872f440058685015a0f748e481c286bb200c45342e180161a148c8857d10060eba166c07900161a141ff88aa835714d416d8967135501e600588bf118622d403c82cd17b62f545c0879f0426048c0d582d1a2aa2db2109c00b0d0a181c20286cd0b4106ae166800b117e2f5445a8bdb00f21a141ff8d171e362f3c37581ab1462389c98f8213167d0b3603c800b116a230c45f82cd2ac60b445fa879f24c61bac3a282e113d2286c71292bb08ea5382170c00b19864ed4aad84c10c1e555a168c00b0d0a3e32166c00b117e230c5fa800b118622d4342808100f20ffc16a81ef08ea558c16687451c4a27a466181aa859b002c46186851a2e498a0f7c00b0d0a324c7a885a080f301e4056800b116a230c45f81ef17262e8c5e78bdb17aa2e042a686eb0f3e0b345b682ff22a248ba166c07903de2f3c00588bf17aa1f5c45a8bdb0f3e1bac0568b930d0a06ac8db8a3114660b4c4fc82f70f1e2d5c26083bb0c6a180a0f7c079015a002c45a88c3117e1aa40f7828f8afe15e42d7835d24c615342d78bf71436328c6b78bf7143234f45108c371d02286c66186eb1e9618ec17f879f0e8a1f5c5ae8817191a436a0f7c00b118615fc056800b117e230c45a80790af21a143348be90b5e21a450d8cc32ac639cc8db41ab80161a1471e8d350c1e0e2c44f40998016230c45a956280f302b400588b5118622fc3428d171006220c1638079287a02645c98ba316da2f6c5c08bc70a9a4ac204cc09901a715e42d7857e813315e42bf802f8a9a00bc01f82ff251900fe01f945f14620d2448e86e516f500fe01f839316f60f9c5bf403f96ce0f9c5b5402f96de0bfc250402d9dde2d12005c00b10a202b400580dd005a421c00580ad01ba11ac04c802f21d600b401f88a70fee50f48a180ae807f026400588b9287a00bc87580ad08d600b405780d30c1e181c091819b032600fc0d585e710aa278408d41ab9fd2189480d40d3801622e401680ad013249cc93680d3287a00bc875808308d603740f7930924ea048c0c980af10aa21b47db89e1023606aa057c0af16e506ae01f8fe903564554a6141ef8faa1d9445c943d0906115c25a84c10bce3fa405793e1146627e49db834718b22c7a0d5cb6116ce0b7c5b740d3801600bc01680d2815f2de45ae8b7b0dca02ba0adc2ff0dca4a4a069c083015a037494d92ca805f034c00580ad08d60374017802d1a0604ee00a80130275034e069800b015a11ac01788bd080504ee00892751a4600444ad84d081a7002c05680dd005e00b445788010022005400987650d810266427800b81a62ef40568b93051e2f6c09d800b005a0b34168921d098202645e7815b17aa1b542c1415b8a46466a04cc2cd001604ec168802d1b92034c01780990dea4db49a48fc725cd026605680d317260a3c5de8bdb005a002c166813b05a248742658083285a056c5ea919b146a276451989f9146226c454a879f1b923c6c26085a10b56324c1ec85030c4a2db45818ac7150a2f1c37291fd258617443cb87dd013202c4592826304b6181c32c815108b606ac35f86b9102614cc0c5921f279251cc0f790b685a3002c24282cd801600b401780d31c720f5478d87d5015a2e4c147813b059a324c90e80f3164a0b4440486d513910b462608bbd17b61894355815b17aa466c3cf8a31146626c44fc8c590f1e211c47392e6859b034c09d8b6d05fe002c016802f1c720f5478d8bbd015a2e4c1478bdb0c4a12b440486d51702335c1c983db145625d41b9812308090a3e09d800b005a0a3c6e488a7116e160a147c0d3005a002c0178e3907aa22ac45b8b8106fa50e209dc28f0dea034c09d86d503d35194973413b8276002c0168eb7059a020c292852903d10b360168eb7005e0b34404428f81a62f1c09d800b005a0a3c36a82d1010612140e98600851f02b40698b9302762f6c5de92cd146627e4005802f005a3adc3ea8c59098218340a381491c7214a4961413b81a6002c017802d084a04ea0f4c60d02924b0a09dc13b192616840f48e390ba216fa0f4c695170210040a380f319ba0f0209dc13b090a0b8209dc48f091a)))) (q (q (q (ReplayFast.packedGroup 6 0x2594210c08501020b8c12a89b5086110160208ccb097a12ec0e084f507cf4c649b5806687bb01041ee80f1090a120407980391ac644421eec04107ba095492081e3077b08c4042808107790f7623a80db10aa0bbc42d885f17d2515c1ea841710c2145a1eaceab174d0f365f49382877b124400c80fc86272e4c5e78ba306262ef21d7c0410ed24dd41de84870906283c1bf83af26850ef642f8bcb10c22e5c18481db17ba216c5ef80410ed24dd439c8733077a283c929837f0b56178c1058bc10ff2189463a8bd8877b010400c937926320c94102823d00ce070408b8ccb086217440d080fc875f08a46b8439597be2f643d6903d19c90dfe07781bb1dc10de62d78a1b1432288c6518d3d13b23b149b886b708b246b21a3c51f0a561b7a172c54f17690b8643981db05c22354a8542e1909e214442a86a301ba076c1a08b2905c233ac079848904150b8606e869318090b6606e82d18d023e32166cd111aa6557a147c40d0612557a109c00b0d2616741bc40ad801602b20f4c34f1641052e1808f60827734942d98d5e815b1a4c244837881332dd42d78b72805f1b943ce93c51a49002e04c802f00161a1445d80ad01ba45fc1ae846b21d604ea04cc00b005e026445d92d1022332c40ed4099805e02b475240798a7a0dfa01fc01528cd00be017803f00f2026488d8bd4813300fc03c808300161a1404c8f4f05ca229a04cc0ad005e2e4c5d1854d007e01e48bf880f02222f6c3cf8bcf0fae1bac0a58b6d05fe02620a5c02f00f2002c342814b22422e020a5c02f150a02b45c9803f00f2203c0888bdb22fe2e8c5e7814b05ee2d5c180830306c62b1c0f48815059907a6056803f00f2203c088802f17262f6c8bf836317462f3c5818ac7150a07a2088d17f00161a141d7407980f2084c00588c3007e020c3428583029204420f7c25912a901e60178a85015a2e4c01f800b117e2f5445a8bdb174601e45e7814b05ee0c0418187d70f3e140c56385e903de28c45198a951c4e27e4124828f25cd0b363cf87d7146627e44aa8e811462389c874954f24561b12147c73f250e43a47a2919c83df00bc5428b03015a2e4c00588bf17aa230c5c088b517b62e8c03c8bcf02960bdc5ab82ff06020c0c56381e99a6a017c91e83a11b66254c4728477102a1f5c3cf8e2513d2389c4fa8a0512aa30a4734414b8fae1bac2a6879f013324744fb8a3103dd01e601f8801010601e4730802f0016230c5c08769106100fe017807900161a1471c803f01320f547a74099805e02640a586d51701052e04c802f00f238e401f800b0d0a0d1c1ca8b24813300bc03c8e39007e34845b682ff059a02b45c98ba30a9a02645e786eb123a28c45ed8bd5079a34da04cc0ad005e2e4c5d1854d00f238e401f8d2116da0bfc1668bdb00161a144538eaf0fee2e045ea83930f3e21e4518891d0dca07a201fc079005e38e400588bf118622d45ea8b8117b61e7c01f82130246051c168403f805e00fc5b6802f0016230c5c088b517b622fc5ea879f015a48bc5188b9317461534a3282ff16ae247437292e4807f00bc03c90731c7100be0058685007e052c01780991b92229a04cc14b00161a1401f802f22fe009c14783bd05b20a3c01f802f22fe2e7c0568b870296020c04c8ba105c20d34599892507cd0b660a5800b0d0a00fc017917f004e0a3c16c83bd8ffa3e7445642d980f20264056803f029600bc147917f05b20ef42d7834307ba0f9e9d288750c1e170a1eec2e116a90ef6005868522fe009c50080ad1e320d3498c8b310a7a373c03382e9040a529ca91824e85b302b45c78b69179a15342d782ff2b420f9c42f8bc2851f052c0058685007e00bc8bf8099015a1aa443a9023051d00be01f807900161a140178f4f07aa0b62017c14b005e01e401f834907790f061a08b44877b002c3428027077904ee005868502750ef6453880911560ef47578af9002648e41a68cab20910ef61de8e62805f01e41a4800b005e4cd47578b74805f02b4005807907821a1401f8099114e1fdc0a5802f1d5e04ea017c5af10ea19a401743c191963abc5b943bd832e35f498a4395837a35f20a5c03f00f2002c3428d2102963d3c1ca88a682970d2403c8099007e052c0058685077a446c8908b7e877b00fc0058685069201e469091211cc50ab63d487ab120907be00586851551052e0a5800b0d0a0d8c056834922421e7c2bc8ae316ea29945be854d0b5e1f5c5f98a1b198627d47a58e3d1a6a017c4aa82f702c609ec1d4414b9a42002c342917f11560054008801307f23baa01fc03f00f207bc109800b117e1a141de814b05b2172415643bd8426002c4618685285a0b640cd8cf90b9a4c520f7c03f0426002c03c86850292051c16c8111890a07ba01fc03f0016230c2bf403f813202b408883490016230c5b985af0a9a002c45f88c316ba2fb417f885f007d017e3d9805e8223002c46183c101320ef408885030016230c45f86a9080a29b45cf888716ea2e843a28bf30f3e0f72202c099077a0444281800b118622fc05686a90bd210141a48b7f16fa2b8c532879f0dd61d143eb8bf3028a286c23b8cc313ea38f469a824912aa18bc31684c904f63f02202ca69171e2e445b98bef0f3e1f5c5f983dd943628846618e810d310f062bf800b118602b42d78578877b044400580831186) (ReplayFast.packedGroup 6 0x120425b9377021510165ea8c1d179d042e058810b199607041f3410b819a042c08643dd807207fc9a79111090a12dc28e924e877b009c07980f110c203bc087877b0ef21dcc39e80b100820ef40e3810b03820f7488883e708ca00e40ff934e87bb116404283dd0036119411888fd00cd0f7601c92810762497492795890a2e515c117865b1c56327ca8d43bd804e21840878773092a11643bd80ef01e600a43bc873d0162010466580b5019a04342328be703a207fc9a7911124ba145ca2b83bd11b208bc21a85b91c560ec48e284a91aba2864423854f0aa228c45d98ab315de29c45d7936f21a50ef634483dc80af015c5ca8be3171a2e4c2028b90804f2184077810f0ef600a43bc87730e7a02c406d8041004e481c0d481c717c6216c2118057170e2e4c5c48c1522c9015e5f1842300ae2ec45d191f10cba384c8b2405790d2286c50c8cc31a7a148c2be8057174a1eb4904405790d2288c4ec8a191a7a286c651841722ca11d45d9926116123c1435f4029801600a2013c10f0ef61dcc9c587790e7a03bc05880db0082020c04081a10376068c66580b5019a043403283bd08ea125424d849108aa11b4013864b2546145ca2b841707a9009e239802700ae3374327402797c6183c39e80270c9e10941e3856f086a26b465188b7193a286c787950710d22f72239cbe3170e2e4c5c78b9101f22e2c5f9802714322e2469e916488db0684086850110b61f221dec1a1021a02d43bd87790ee61cf406d83bd17ce119425b852f0a8613dc276954710b62f8c23643bd834204340d1877b0ee61de439e80db0036216c1ee8be3077a12dc297926f09ee551c236c42308da21a450d8a19194634f422d8b8722ca2e2222dc42508b615ba236cb9317622e8c8b28e5b25110ef600d81a30342036c1e98c2b2a8e1cf442d946d077910962a7854d1731108e5de8bbb177e2edc202d26118e90f762a184b718561b621decbe311b2145c1179457086a38ac1c58502821f03bc0588041021e020c07981bb10be3a9c1de801b24a90ef6058810f0376332c077804106470c8c7bb410f81de02c406d8041021e332c202885f038e070442a83bd2222121477d85290a3603f425f801710b63ddc11881eb040a095403382ef085e108c23688ad17c612821dec0b1080a03bc02082e3248209540ff83bd01e212042cf91f6821f03bc058804101a20324066810b079a2f9c08784bb090203f21e6c01b03fe217c6b0801301fa1214929410f97ce119498c806705d21092077c0b100821da42c080ef2222121c20284bd0192147c68080fc81df1da40209375016203bc0d081bb00f6332c24180cd097a12ec27a810da63212cc03340b180820f343b493750162020c25284ad263102c602083cd0ed216041ee810d021e17442ee85e30bce444424380b1263211cc251832488e74c643b485812222121c42f80fd0032216c239843b097214fc46c40b1879a1da402080b10925160611482e304a912b6077807b09064de2252c10d079a1da40209375021e0c94210911101de068403d84310906128e11e87388927121c20ec539097102c608683cd10be0f743b4804126ea043c2e885dd0bc6179c232849309fa13ec01c837f0162216c20e8325084244442038733047a1fe48fd441d87a61da42d5838b0762107412a8229081610e446c933f0949107606d82ef0c1610721eec3cd0ed217442ee810d0bc6179c2d580db00160f74192924107160f1c177885f083b140c2568bc917ae1f1c5ed43dd8bce17441e6876900824dd42ee85e30b5607ac104841d07160f1c98c84a305c608f41ee44a380161da406d82550452128c1fe81a326764efc256d261095a28c46a085230afa31d45d88ba322ca2ef22becbaf177645945d0452397562edc8b28b9c8947002c888932d090e14e425c845909fa20fc90c93bd24c212b431e8a3113624dea20ec3cd0ed201049ba810f08420f7411e843b086222841fe8e6087bb4b8488880ef23ce01ea1e6c3cd0b56179c2f1810d0bba1744087885f07ba10721bccbd117922f6c5ca8ba5177e2ecc6eb86110cba0de220ec41d064a07ac005830910b64efca1e92610b0e0c4c43b8bd525ce2f3c4478a32883b230465943dd879a002c42f810f0ba217742f185e70b56036c1c583c707620f740f5841d09460bbc4608d831602337c1fe89b489472fa4281886927de2f545c98bb117b62f1c6728bf921051076005873d0ef2140c43493ef17aa2e4c5ed8b6d178e2e8c5de87ad08390f761d883c707160f3400585dd0bce17442f185ab01b60c241ee873d0ef2140c43493ef17262f6c5b692e717462ef4251841c8a07286c50c8cc31a7a12b45d28bbf22ca2eca256d26110f5128e5ea8bdb0f5a4b9a20ec2ff0dc64a521eec3cd0ba20104920825305c610742158231002e2ad445543cd821a217c2e885dd0bc6179c06d83cd07ba0c941c583c717d20f5428b822f28ae4b6450d8a19198634f48a78a4e87bb036c2d585e70bc617742e883cd03d6082442d84a0879b043c02082ef0ef22c0492081e3084a4c6410481eb0ba217742f185e70b56036c020885b09421de42a283dd079912865f483d50a2e08bca2b854d25b2286c50c8cf71a7a16545278e4b272e3ecc5e943cd83fe082425c845909fa216c1e682ef107e0954164823088b749843088bb2884b)) (q (ReplayFast.packedGroup 6 0x47c432e903f181d073650a8a1113b600745508c74821f009c04d80b51dc206ec11583e70082217c02b85e70b56039c0f581ff021e095417782e317d2073450a8a1113e2276c03f91570dc637aa0e6c465039a0052087c027013602d477081bb04560f9c020803b08ca043c4da81cd88fe1072087c03b00ae179c2f18027013602d477081bb01ce08f4038810b035208ac1f3804110be17742e885ab086603bc46c82a305922b140688545107e11543cd84ff0c060c4c787837924c221dc5188a3519da276435c86648217015c2e885e301de021416482c7016222ba038c09b016a039c11e81eb004e3b840dd822b07ce217c02b85dd0bce17442f185ab07160ec420f842d01de021416480b11e5622b45f4851728ae0f541178869143628646618c9d1a3601c46a783951795039e0138ee1064a10a4920409b90be009c02080e70352045c06480570bba179c2e885e30b56042c23a809b021e2fa428b945707aa08bc2a68869257e286c5108a19194630dc64e8d3d0ade415431286ad17922f7ca6a8a4f06723422087c22b05de1de458080d12482006ca04409b81ce06a402b85d10bba178c2f385ab0016026c1778779021d026e5f4842301362f6c5ca94431a96116a04dc42317d23ccc0e688691436328c22d8b8d171e03e404d8b5e839b108c5ea8b9317622f1c3d6845b1a26303a085c0e70352015c2ee85e70ba2178c2d580410216002c11b810f05de2fa42118379039a3ccc5c98bb104622e8a11bc73d0ef2108c0e68b9317622e8c8f882318cba30b20e6c869143628646518d3d08b62e1c9b88b88821f0734077410b8ba217742f185e70b56043c10a810b022b0bbc580410b97d2145ca2b83d5045e15344348a1b1432328c69e856f0d5a4232073c0570ba217742f185e70b56039c23a849f0932217c08582ef1602085408788c11d8203ba087c10f17462e7c08a8b9c821f043c5c98bdb177a55243128c2c821f043c5c68b8f022b1d046eb8c971a19043e2a6810f022a19942a68115046226e4651856f2ade18943a08bc88463083c8468dd70cce2f4a08aca1b1432328c69e856f041e1d04ab7410f90d2286c5108a19194630dc69e856f041e3434ab7410b821e2fa4005851728ae0f541178e2b0a9a286c50c8ca31a7a15bc846862527c5039e115811501ce021402b85d10bba178c2f385ab0082217c085422b804e03340e08ee0822b217c020808100ae17442ee85e30bce16ac085c10b01de042c16782ef021e2fa4005851728ae0f541178e2b0a9a4afc50d8a21238a328c74084590ade12e482a86250a5e535440e40ef8082105412a40e780ae17442ee85e30bce16ac02080ef0192004442f83e705c6039c085c7790052043a073c0b104aa26d491880e70a8a20fc27e84b881cf043c2f4800b05aa515c07383d481df010408580570bce03bc08a800b005203440e68af91a7e46d20e6c0270082045c1718421063a490208ac0570ba217742f185e70b5604543b98779021d0456020810b00ae17442ee85e30bce16ac068885f021d034602082eb01a2019a077c0410216015c2e885dd0bc6179c2d5811510be0f9c077810f0ef20342087c42317d2043c4348a1b0456328c22d8f3681df178c2e880b10bba179c020800b005203441f4958d08ca473430140d180820bbc2a28b010972119401d4057804e010408e8d7f08ae355c05a80d1019206a40dd885b01de08c408583d1046e0f7402b800b039a00a419143dd846e08c40138d570376010408e80d10ed2217c2c0801524a5015e02b8323a40612ec79684f505d6019a02bc7730ef21dec02b4237804e010408e80c901de355c0dd823102160f4442d81a901a202d422b8d7f007a120c22a83dd06461dec11b4323804e355c020811d019208c40dd810b007a120c19143dd80160734014860324e2480a1e8c5a709020f42118c0ef004e4cac1ee80ef0082009c08e80d108ae35fc118800b039a00a423682e900ce14e426584bf09f6180a236c3dd004e01046bf811d01a2002c0e680290192115c12a924103c600ec102847f26f2019a1eec45700821da424384bd0a72019c1dec20505d24902118c85510b6009c6ab81a90082047406480d1016a35fc11b823110be015a118c04105de14fc12a9241097a078c23f803a80af2f8c2118be9021e08c402b423797c61cf43b9877900ae108c087823190d2286c50c822b194634f422d8b871712163c9b8410f97c62e4c5d88ba323e2116c32e89ae81df216c0138d570352010408e80d1016a35fc32d80ef1df6149c28e873d0ee61de43b4877b005212dc22c810f0d3a2f8c211822b10d24fbc5ea8b9317b62f1c8f894b28457286c5118ca313b2116c35c92611729043ea2b8517045e16e48e2854f176a2ecc5d68bab13122eba077c0271aae06ec020811d019235fc058810b27da01040138d57037635fc077410b83fe4d3c00940ef8b4a02c6350800b0d49009e42d810b0162043c3bd80ef004e1dcc43080f301e200a43bc873d00821f24118803907ba07fc22c84a7092a0f4c9a7911124ba3e0c28b94570ca614b4344822f1c56286c67b822b24c25182118c0b108ae009c077810f0ef600a4020801b09020ef425b84652632019c10288fd046e08c222bc0cd082f070466543bd894e115c276851909a5042e01380f301e202c402083bd07ba) (ReplayFast.packedGroup 6 0x5401b85e513fe0c448ac401d80260054008803d15f200746378ff0803b11cc99a83bf00162bc432e86a9017a004c00a8011007a00dc00e8f2d0bce176c4ff8a1f0c222154701905e803b11cc99a83bf00162bc432e85550d5202c42368015002600443b789db0dc600742f3887113fe11fc73191211ad2271a23fc3bf00162bc400980150022176c50f86110bce27fc23993350cba15542368e14803b005400980110ede276c371873d08fe1c641df800b08e61aa405880bd003a28544048eb2803b0054009801113b6007401e80371542455c76c8f05243511fe0098011002a02f454743bf8026004400a80bd003a4d0c1df8ff10fbe11cc35493430022004c00a80bd077e3fc499a866708da00f401b8495112a1cf451f8f2d1a82179c24c847e892b11cc99a93430cce1aa438c8895147e12647138494893311cc99a80bd00260054008803d006e153450f85db1e5a1dbc42c91b4892b11cc99a90e90cce004c008801508da27044c188951a8628fc6a08595092a30e439144958d5211cc99a80bd08da004c00a8011007a00dc37190dd0ede3cb42f3847f9bde27fa239c5cf002a11ca05ec0150026004405e8495093d02f6429933500260054008803d006e11fc24c8e63224e11b450f854d0936179c4ff80bd2686002c57886110941126e0098015002200f401b87750935127e3ba8013002a004401e8037093d02f607180bd1c95128632e8e14893f173c24dc85124a5126657c80150026004401b849b0932215482f449b8eee32aa24cc33f209112562e28e9c88ff178424a446d88ae214c22b85ab00260054008803d006e444457c8a1f08fe4cd42d685b1224e27fc24a811f038e48142368e62892b1dd489d447f802a16ac239c01100263a72236c3452091115e71c952d00260054008834d139e11561a7834313fe003c82f44298ce21f7c7418894884b1d6c39b43cd8c8a3102078c5d1008203cc07883cd0079108e5cb862517bd00e607980f11bfe00e220fc59f0346082a20ec5cf082b12243b283e98b42407410581a30b490f768f6889487a3463c39c43bd99d6409c079933e875f1f7c7478bf283931b5c36f817303910e4626287eb0f1d0c4646a85e11de1042e577800b161500166618ca30a9e420c43b856d0512057c2748db311e6014c493898f000a030c188907702150016002809f1d45042e651902f021623921c7c391071d0e565ef866117650dfe67e86a686f3327435343398cce3512191c67121190c7680a800b058f0b1c2128b86862744cc78a950e85ab0f845bb42c7884a3b9a15dcb830c362dca11ec2bb1b1d08de34586d6846b2f7ca6a889484630a4493283828457302ca878896841f038c2da9164840f10fc23d41cd98d62064374827f046a42da087d26117662efc3088b9482170bec073c6f31309034623a9244813705a42684071834602c202bc12f293900ee24184690971009e0208581001e0bbc9be924115f206ec01380610536081c259843b27d206842ee811701ae45dc01d87310932514201dc4b910563aea013c041001e0bbc9be9241044e009c0dd858100ce084401d9409090611a425c80572a8210ec0d08175022d015e415936c8077031c1bf402780c601942a2821108de1f2c72684b8801f0104013822b001e1da42c0937500e2019c01d82ef26fa490402b8af90376045c06480d10906502202bc54509261fe427e883e807708ac03880670082003c3b48581007603241bf8011092613ec07381eb004e3b840d480570bba178c243885f07d2179c42d85d10b56407439980b30c061f54400814f084608c41d78f0f287a03e48d293bc8077216c115807100ce003c020876926ea160402b85d10bc6179c2d5810b10be124c04d84830075042e3b4846f08ca01fc01d409b90b608ac0388067001e01043b493750b02015c2e885e30bce16ac42f8493013600ee509807b144e00ec50a8a1113b600740e692df04aa455c3a5800b0faa0b3c6df93428137015c020800f0ed217742f1885f07d239ba038c00f0ed20ef2007c85b00ae179c2e8822b0bba178c2d580270082026c01080b510be0f9c77081a90376043c11e80e703d608dc1778b01042a01c408580b3058e003c0a78fa301dd003e2a2801909ae0524007820f0cb649b425c84910b1a14a49c9883e841f0b54107874115f62afc5c78bb9173e2f4c5b483130a9a27544e98cc3193a1454a378d06841f2edc5ce8bc31796182435c89d713a6350464e871d041d0b564348a1b1442288c67b8c3713b20c4c16a8bb70c121ae2189d56f0d722ee216ace8b18d61f5490542c797a22f245ed93e30e824f4211bc09b016a009c02b85ab0bce178c2ee85d10082217c77081a9047a039c0f58be9046e2f445e48bdb172a2efc1bc94430dc6002c511922327c627642b586b8846f026c05a885f00ae179c5f485e3004e3b840d485dd0ba216ac11b800b0a2e515c1ea822f1c56189450d8a191446330c64e89d910ee346c7de86b90f5a4e5a11bc09b016a217c02b85e717d2178c01385ab0bba174477081a9084608c44348a1b1446330c4ec8236821f009c04d80b51dc206a442f80570bba179c2e885e30b56043c11ec73d0ef200a4211823110d2286c5118cc313b208dc5ca8ba5176618446a84237a4c21ae46b38f8e8463108c5ea8b9317622f6c5e38ba30f5a))) (q (q (ReplayFast.packedGroup 6 0x76c1158a3d1ebe388426081230c1a1b0c305411181ba1d9c088815b8e1e3402088c0dd0ece00b4a09884f001636dc99c402d81ba1d9c427800b005a044446982ef23d203641888a25265e181c3018a1d1b0a10e40ce803c81b3173c6bd40ad93f23162016c85501ba1d9c0058247109e00b406c815b015a1784170415ba87a05a4a3b815b21020bd20b4cb23164e2ca42c78b1314ee2c520adcb4718922d6c53b8b4481b3107406e402d805a03743b3815b062206640b480d910de00f434b908681b3005c42a80dd0ece4b5c108806101b20ccc6fd81cb0861066642a800b048e213c056416981ba1a4c843415b85c6056c46a802d10aa03743b3800b048e213c0568017033200f499b901d02d1066634b82c0815b4ea435180ad17d6209c5b7415b85c600b406e87670016091c42788730b560c44109815b071606649369273058200f42438407048612e2109c01704260b0401e933702d305a49ce42c18032020ca144199a03a1a940d28199086900b606e802d0ece0b0444542f5862619947f942c18016037401686550582133424182f4899b03743b384cd0016091c435880b0106348a32ac01b0ece4d3440a82f50f2e1ce2160c84f001600b406e88550ece091c24182c0815b4ea47db80ad02b50b069d487330faa3edc351815b015a02be5f58b9516de33645ac40ada87a5164372931d015a0e645a79295169502b65898b65168a55348968216805b0374427943d10aa1d9c005824700f60b041138c5d0e6a202c15f8dd5015a195424493a902b60e2c0168431143a49d2016c0af298652d4016465581ba1d9c03d82270e6a1f540058247062217841708313112e28f4661947b19ea3fca056c0dd0ece01ec00582270e6a1f54427943d10aa091c32d80ad0d020c4491393b1062628fc32a8d4128f633d44e140ad81ba1d9c160800b044e1cd44058081015a1a92266c00b099a204a413cb2727c620a20add43d104e2f045b88bcb063a2f7c211815a904f50f44158827272d20aea838a3f147a350466189c328be2fac5938829a99a35a45d24827a7c621e45158c9d104e199c1508c0b16c9209e5b0956d0fb2367a410c48307a120765ad8bd9179639e45a1481390264a9c04d4815891a1cca409c525101644dc04090a286bb22ac681835d080200f2404c6bd1cb637ba3f1cb4705ee46645974601a4c218046d3449f893e17d23f0ccd317051ece9698b288d3b1a747e647b196422eb45dc913d16a51e861138c868f2f1e5c405808315b11e5e9b08d9085fb2e0c5b982fd16f11e4e26292fc8ee30be448f47598c9232a23a8cbad0a9e2e3a3a7cbab0a9e2e323a6cb350a9e2cc2059c0b300f51cee8df86ab22d51cde3728b508e6322a40d288a68e5f0ff421b416d82da0e0a172c2e5172d1c761f58b048e2744345d5446d9f6e11b4a01470f8b9e1d9424490870b7f14ac2df450f8a1e09944ac89a100e619dca1346e991560ff401e46df838e235c21d46d58f462ce2369c5e32a051b360e385e30dc11b263ec8e5087a30f4439946a786ee1a9c2fc46c7919e2242362cb4b1e72199c0058b5a8d8336346f046ab8d1e1aaa356c52b01610bc621a843b057a0bc2355c69100791a9e49d897c8baf175c95546a1a1f621da34dc73f0fc2524440b4699912e391c51e861b19862ebc77b8baa8d2b2d345a38b5b16962d24338861b14751a1619e8b768ccb225c6a98cf48cab28ac64e889d199112464318d46839f214c5cb416f8bce01043bd816f19f600640e7808309223cb20e6c73f2afa1ec40e646538faa422a204c38707020674204464f96ea2d1c7018b148c8b4574058463f88020ffc01e463d8dd618ee17b82168c6719847224235846a2f42118c9e10461188e90a86019a2641421f6c7f507da225a2fec61521f6303a2f8cac916c917961fe83fb007917163cf82490be221fa2e1c5a10d1216fe2d2841f0b41169e0ca86d88b1f1f6459443e98af652f42c785ab0b421a0434583e88af715eca7b43e98b56163ca5e85a10b4a068c2d3859f0cb60fa45e38b931762216c5ee8bd517b616ee3d6861b1a4d0fa61f487691da90fa62d5858f07d252f22d3c7610b39167e3ad859da03a082a2c7c4892979163643b8bde8b07476c53c457d8346481a120c73304821cea2b5c3f70079093ea4f87c700ff0d3c591407d8ec60bbc127407b80f601fc03e803c8a5b4c041fb84368a532e4c30d8bb08a4f1fec3fc803c8a4719c45d944df9fce4a3c5fe444f890e3aea13ec00b1731077e4bc89c514620dcc1b885f310fe077c22784df04fa3e5228dc5491d81140e46191e089db1a7434f848909a753cc01e44bb971a1d2c5c8428d851a0bc2256c2ff16c1129e45f868b115900562f18041002912962a79292894745bc64591a881e3120407844a1970a002c5bb449f92ba28aa24dc69f0d3a00f215bc895056e226224cc5b30d7112565918f3b167911fe5698ad71e762c0a239cb7706a22cd2236c91d0dc652b222aca4b17b107961c382c303ca245a1dfc04117c10dee64e895d149502f63d68c0e807b00f48248011069a38e201ec03d1cc600441bd403d8022115471c4037a00a00764a086b8802b15243bc84bc80270bbc3bc8ee48023007489385e1007a076c00a8013002200dc8888309017a27fc429816e817b0d4c731403d88e6007489380130022) (ReplayFast.packedGroup 6 0x1d3c2aa886d1739239e19f958291bb22ec981880886bb22ec1ae8f790d551e2e7b0859a893328c451f8f491205120630a85550bfa1e2c94940058c360012233c49b26ae0df401e44578902121402085ab01e2047408f80c9037a07fc6b08456802322e4784869d00210dae355912082cf1204233816682bb197430a8a1b1432288c6618d3d13b221ec144897f0b6615542ca815d093254044c285f5030202946d9836b26b1232e46b82ef1195236e32391ea919715246dd489b8c8e43d2420c54110811cb6396889b10ea13349b4885506824162396c875099a4da456688cb1b6e1cb2465c8cb067a4162465c875099a21549b4437986f228aa464c8bf1d861aac45344cd899a0d2439645a58d221692266c87506864164266834f001e226a462c5550c2a465c2c848b598561b5a420c8c11081203641e89eb1019228e005885508d600b47b9828e8b3b235c29391a10b391e8e8e18acc8b4b0ff499d459d8a4e00f4173883c81cf0c04073407d83fe01f2247c5a50b4203cc2ce4039891a123c01c46d58a4e20fa266c7a3099a1b5244fc67b1cf91e8e5a084cd8f461334a1e834d1b6e4da23d1d4af0daa1e8cabc44cd899a1b541a5889b8f462c7a445c2ed00cd21ce3b0853f107521c646087f71b451cbe0df872e90df4e14a5586aa9063071c46b8cde8b7f340424485bf1809073624481cc87830f041478b6d06860d3cab48b45001e2c4a20dc8c124d21fdc20d8e60878320c4147c28f0eca2154a3c81db10e223141e0885125162d9c1479413083a214c43a8b6529b228d44ec8a311a8226c420682f701fe2d7c437828f14c22a8c5b0912d127e4a54186958b205e45a4108893d117a06d48ca8b708783222c46283c1051e1d7c46988728783179c1e0486f90de157c44d86a9109e553244dc855051e1d945b285e11b3a49f45ae488d89121a042d0428f90a20a3a443cd131b4d21b645d868b1972321498b428f90a60a3c1e0cb1310aa0f02147c28f16d2221c436488b90aa2d12147cb5f01ba2d8c2a78b6916ce1b8c0ed805d0c36222c589828f11763cec948428f83b62d9417b891d146202f41478b6b1b6e2d72445c1db11162d84924863b16c9222e0ed8e6b2269221e6db945d10e3213c5b7486f90a62d7a436d14316b9218e42980dc906b178c29e92a290632d741a48b6c90571de47604829869e2c4a048ca6b01223082413c3e51d911f9e3f383e3112d060e33681830d71204e3369224800b328c002905090131aac45545c3811243e495c41cd8b92170a0e5c0210395014602881cc8f6321d471447979312405a19cc5ad06711a6e2da880889531b8c34d439181ee12a2170c6eb0721052600582e08287050c78f413d8e7e55f203dc13d00f5050e0a1807a818f031c03d40cb819601ea064c0c900f5035e0a4807a8033006406b414d8032053200bc017029903f600b80fc8e8f2cd430d8b308e1f0aec5bb46f796962e6458c80bf0c451b0e5d98bbf0cba2e92352c1b51286263a11ac39504691a8e0c68b228ccb1ec45c746558c360032319cb770a9e2dca008c49b1a3a00422c7c67125f515de3a38eb089b34e245c744cd96820d2c593442388462f0224ac62511cd116e5348d6f1a964b6222ac54d0b5e1452203c1c7246d0f1642388770ac61c120b9c4ff086a10cc0b9829900cd0b062c486a90cba0b049cb43338b66423476284990d6e426c0da8507127a3b5c23e42f585123d920aec15d02c61262160c00b175d06be30a8632831b06341608baf10a606ba160d41f01fe06345e681db05ee0c24428884f10a62f145eb8b910dc6153c30d8985123a28f44e28a31210653b41c5833f167a125418888bd08aa2eea0e5c5f50be605542208c1a833321840d7418da83e0634108841d174223545dd85ad10a62e420c6c853083a066416093971776072c65189d5135a26c41088bd9174203fc5618b9127fe21545aa818d17ae2324800418d9a7a392c5188c9d1d9a189468382b70a2a369c35c818d12810b060e589b1042223544638bd710aa2dfc5188b55180e091e4288acc8397076c4298211200223245eb841d033223549cb8bbb06122f645d080ff172241545848ded08b202d42f38765058226e466181cb048e53b2160ce4b211a036c23a811b0e6612d40dd851f0415007633389ad194626c464e851513aa3b3476582b70039090e17b81f52025084e1fc843483330664108c5e70eca21ca0ccc00b117a22c445d8b7f03320d8c429841d175e2f5c5dd8615174219742aa80ff15fe2a045c885ad039626e44ea91651aee0c346d686b90d6e036c0748475035214bc1088df708b233ec9634211935a26c44ae8a310be617d484184d9026a0e8481a41cb97222ebc5eb8bbb0c2a2bfc5618a811946001422d4199833221445e2419980162ebc4588bd7117a2dfc45d8bbb0c2a2dac0ed8da7146226c417c8309083a2e842aa885317223b140cc86f7140d06761e284308333002c5d78c0f146221444298bc517221b942a7882e82d3261c4c78953121a23940298c290cc6157483a4111968e0f845ad40af90a600b606e802d015e1f542bb8198815f03743b3802d02b6002c2f382e110aa3cec0888247109e02bc54e816883331d9c0ad800b1cc21cd43998227090601ec160868712d102be351822b147a330c71480ae82d3002c189884f287a)) (q (ReplayFast.packedGroup 6 0x2e3c8418bac80b70cf41cc82f913121b8c4c282c70c66016c5c48baf03ea03643a641f592d633dc0fa87431fbe0c6a02dccc30a9e2e4473288d30a9e0b1c4bb839910ea0be41848363021e17bc2e783731af60f643a3805b06ae2c5a318ccc31b4e25dc1ef918902b2301c27582f9100e261435485ef0c611be637c833d15c51be61a18b030df22bfc386ccc321311be66db834115a51b9e3b1920083b31be40ec458d80162aca26dc2e711ae071c36f843900aa4d1223ec06500c2195a222c4450be6423426d8f6b0a1a118c7e2847c841b0c9442f820c88a714c432f86b685572f645ef894b0f5a258c50d8cc30556108c2c642ab90c22f64a1a894b12c628847408a1b17ba2f045ad845305563e92229cbdf17b21eb46618b5b0abe33dc5ee874b16162a3437381f708a51b9e6f5870d10ee21e4373862b0c520e94776445399ee2f7c5ec87ad17ba1d2c37a8b0b15ea487c3728452855708cc5ef87ad19862d6c67b8bdd0e9610345858a8d10ee3d3490f86290d6a0aaa4b1cbdd0e962f047158b9710c2511a4afccc31c6d252e4a58bca92b721a464a881e92972f7442f8e8692873f14230493f88f6143428985f2925f1f8c71794588b1f22542c788968e271c4c58f8e071739086610c87f507c633ca496c7b717f6513a32ac6a317222ebc32a8ba0924b354c90a458f8b1e0b5248bc54308de12fa485cec50b5a116435b92a12119240e48180bc903b20748984903a49628c240ec81d1b6e073a40ecb4306962ca2258c1bf0a590a5e76e81ce80b7504c0e38439086a4e1c14b806702f205d437084b100b51d3e3728568839f214c3a78b4310aa2d6c0e78a3110a22f2c05786e505ca20ba1dfcba727764a2422c852f077d1d3e42a8b5b17b2073c5188a9513a221445e543519e1e3e6a0e7c1cf122e2f643cf88750abe21dc30d8bb508d62154a194247848e00fc3f1835128c519be42a8b5a86a3194c3f18247007e214c46a8855063a312417b831114a22072150c7e3048e00fc48b4247848e194c3f18ba70e9e19bc3ea892f0ca6091c8a18b74848f091c3f1874f12160d447b38a8d0542194c38c8853063a4f744818bb50f472144057424790a6450c337874f0faa24bc005890b05421c643f18247124a24fa150c90b0e9e1e8c33782a100161f544978b791752155442881db176e39dc3728cf086a3242c3a7866f0faa0d44123892d054224bc5bc492d8fc624b4429800b08d62154a68492d92160d443a787e30cde1f54496893f976a2ddc497c8bd0ea124b632e848105ee076a492c55514ca24945b9435192161e8c3f1835116862cdc0058b350cba1e7c42a8b2b05ee12021a8c35103b524962d689029247021404080b11a2d245e4278bde92171f5433787e30e9e194c485490fa11a559c4dc490b90a6213c42881db0e660c747218bdf17d60bdc23a800b0d863ae2481c65d181e12042fe8a3106060c046a08f610b211d4645492c1114d194e329874f8fc61e8c3a7805d0ea21f5c3d147518f461e7c3f1874f007e002c48181db10a61d444288f830ad1240e62286150fae2eb247cc85316e5237632d86ba8f4721543d148bb8a9e3d2a3f1c7d9112621543f18c48914b26b469e91a89013209c64592328fc70d04351466f909e19ba3d1c6a306822d523a7c7d717a519be3bd866f0ce72cf419f885516a919be3b787650cde080c3bd873d0fae2f4c5e18b3b001600fc5d68c45017a28c454a93f510aa4a0a337cbd10fae2f5a2cfc7d923f9146e46191e110110aae40b881f04fe0aac47544a18cba199c25044d98cde19cc4884473998e21a21ffcceb0ba203cc2cf85a086bb229c45483ff09350d1e3558d1d007900fe428803e83bf1884482403f83be00fc35588031f060b143ff88a524921d3c2f088bb0016224c7788853109e076c02e831d287a0d1c4178a3110fe13643a3874304850d1e1c5839907020a3a01fc1df007e22ec2f08ef10016214c42788ab1d5e33bc165803d0a7a0d1c36b92a3038a010c32b84fb096d00fe92481df0bc222ec44984730596214c42a81db063a00fc1ae8401007a14f43fe81c91e76063419e87e316f900fe0ef84730596178445d803f0fee200401e81970db6183c427943d03b60a3c449924910a60c7442a88bb0f4654bc28d47a383b6213c42a945b1e76220228dc87f0a3628c201fc1db051e0be4449924910a60c74427885503be11cc165874f0bc222ec005805d1f061cb4a978a0b145621fc307870f0db61b5c60481970a7a152401f451b85f2224c924831d1eea1d3a239c8bb1155077e42a81de88db1eb491741df91762374147874f0016224c3d188f910a6213c0ed924900ba22a4453831d07320f6432d86ab07f611cc3718abf14fa2bec5d684d916fa077c93f8f3b08d911ce1fd800b051e0e64449831d0e9e24743b88a311272146cabb84730c362406396887e8a3722ec3bd8f3b213e30241a0851b0d4523e645d8fb711bb22a445383ff0d551e8e45d87a3115121b619f81da8f474b14453474f917623e445488f910da002c5d588551176219492490ff25d61d3c45588dd09aa2e7430d87a30cb61aac7c1898514160afc4dc8a2b1c0e21fc58f838b294d23f60df803c91f321b442a8b510bc222ec1fd83fd007a23e41a381c7145d23e643683fb0d5622ec453486d90aa24b23a7c00b1756) (q (ReplayFast.packedGroup 6 0x15962948351160601a4035804700da011402481d91fa200fc46388d116162c1c57f885113124a72294c351160607d46668ad681b30d4458181f515ae036458588bd19990b9694e898915fd036617c8b0703ea2b5c1a88b0305ca036457f42e586a22c0c034806b008e01b4022804903b20a5c7e841d986a22c0c17283511606214c19e8ae30a522bac17c8b0703b207d456b835116061d9c573856515de11ac56f8633147a0d046a78ad328262bca2b2c52915d60cf457182f9160e07640fa8ad706a22c0c3b3808b011e186c338800d15a6504c57985ad251233fc4eb87d51a82393c7a0452986a22c0c0fa8ad70a371d9c0ad42f986a2213c58141d986a22c0c17c8b0b06a22c0c0fa8ad70ece0764275c8b9050f1fdc3a841d995fe0d445818b0b007e2bcc0fa8ad70ece13ac11b8ae71a022bac0ec87ad050d08de1a8823689d70d44581803f15e6002c046808f0faa1e7c40d8a031986214c90443ff89120ffa253c7790a923b04355801311960bbc3fe803d037e1cbc02a86dc868f22fc4648ec30ffa0d1a211c041038e3c3490381a30342226c174954087bf1f54009407b80f6019a1dfca3d19010dd632e866702150d6e045808f0cc2185485a887a86a30d0c1a7834915b62b4c57181f5001e2b5a17ec2e9286d0be64278b0685cb215456d429793120a1e4288af683eb21b40fa423790a62c0a0fac34d160507662d68625218654020e7cee910d105c665d86b882b30564310861f1211056643d887707461edc4844149852e073c0ac881d1af6489c337885302b220743bb814905ca213c2118d7b170a2f7c6d38a3102e221445e5882f02b642aa0b8ca3513b228c44d88159103a1ddc4298149176a2e5c4278bdf077e2f020acc84f17be19bc2d588750bb6173c2f38b9708460c745d38b29299e174c5b889ad08d634f41a840a183ea02843198bdd06123a1a050ccc302e208cc0ac8e37014105c617e823706123c8a0acc2fd19860e6411b887b12ee0be41b18233014205641b9835516e6459c42e94ee8143330c11b8089073221ec27580a1050e008c37c897705f223cc49b837507de0f7c55381d906b6000c0b84375814225dc95c81d506b50bf66618633046e02241cc887b09d6028414380230df225dc17c8ac717020f7c95c918903aa05644798db313961e1c4c28fdb06b608cc318426d8bb217346b942378c660d0c56382fd014225dc6618399011221ec1ba83eb257207541ad82330f0e02840118cc301120e6443d84eb050e1be46d981f505f20c2413689851ee63f6c11b43758c661c345ea8977073221d417c830906c605443158159177a0dcc46b81c707b250ba1adc0a119860224143839910f613ac37c802320890bf631983432741077e3cd88ca83b302846618089050e0e6443d84eb00461be40ec81de82c3071c36f854113d6210c5048055104902864b582f907320c6c01086f912ee330c044887b09d6058405082fd11e624dc493851b06b626143c3837106ea062404e84a7026d146e661808905f202840fa863312ee2f744c283eb0ea50bf666187ab0111028617e896b05f20e6418d8cc310f6022431986f90f5602842b2816109d600844798927018a0d6c42e8b92894f420c06242378d52411a0ecccc3073221ec310808909d61be44bb82f90ebe07620faccc3046e129c28d839906aa07d20ecc1d91309146e661823710ea18cc1849492894f08dc403800b0c6627d44bb8cc307320be41a18bb117aa129c5e788d50b8a19f488f44a79186146c4a5880126b509b637c8cc30732022443d8621094e0ab211bc807198602243cd82370e5a09b445f83091e220bbc3b68841107a1ffc01e83fd2365129e27586f912ee0e6417c84a70ebe2612136ccc3046e0e6443d860f100e002c3198529117e0d0459281c721ea09b435542378b8208dc6618399011225dc17c89850f0e4c2a2e0c23719860e6443d808909d6002c37c82f914ca2a9c5bb8985094f1bcc3d5874c846f330c1cc887b0c1e201c45f800b12ee21d417c89690e1e2ddc2aa85ef16ea0dcc34585c119720f6411b86db094e15040ca932092d3330c1cc887b001618cc4b483550a5125a640388bf12d225ce34585c1197232142d04969801618cc1aa8bb10aaa2e8a4b2c6e3173923565d888d51745258e5638a8517fd252e45488a707f61aaa2d2c5a50b39239e3b6920091ab40cc5e74807801618cc661839910f60d0c780474d92ee3f3c3c3874c8ebf17bc7eb81d52a191d367ca83748c67214417e41d9850e4cf40ec405b8e9a016c66183990c662ed48418b968c671d346618875007e18ca3a6c85100b6002c057881c86af0c244738b0e85fb330c396808880b7214c661805b05fa0d5c53d8851176d0d5e66186f500b60e649d542fd80b6330c1cc8f070dea4eaa02dc2fd11aa016c06e8cc30e9a51f44f6875f0ece1a8c1ab8b3c8e9b0bf402d80dd10a20c24015875f0ece561217ec05b01ba0cf4661887506120d8c17e874d28fa2dfc3af92ac8e9b21445bd41f59a6a2dfa02dc33d198621d402d870f1cc9016e661874d1986016c0fa839910a2201ca3e91c319860e645c8861b1b99201e6619083171907d66618807282621443af8bab28fa2eba02dc05b03ea21445d5480786822c6a3a6c8750c67043c73241f580b643fc66183992105016e661839900b6) (ReplayFast.packedGroup 6 0x21da0cccb31136233b42b7886921e60ef4979406f801e21841d88b2d05fe217c00783c716820e2c03741858c1e18943698b3680df2ce46e286e5039e28c43a592f3123a2cf41de90f2806b4c9401e40318ed200ae24485d1091d00a60cc8031006a0824557802b1a7a00a455b8853155615342d682368053214c1048aaf00522afc3b2802b1a7a2aac0c285b1152e2154a09822b153d00ae0148abf0eca07d4553802b03ea2a9c4d68029157e2adc037800b10aa22f45598a9f10a62aac89f8211152d01be1728ab710a6213c0228aab135a0824557854d0b5a562c567866703ea274c515806f148e00d4565862516124b2424a91cb10f61ae427082f4846f164c72582f90b1a2b3a104c5cf0052105455f41f590aa0cf454f40338faa4192014c20903ea06640198029199a2aba104c1db03332b1c1aa834306920d3454f8aa7001e2a6a019c23d153e0c2c1048351047a2a7c0cc8ac7006600d46868c3714420a5c55b8e2d046d0a5e1048297119e230c5658989159d08261a88297047a2a7c0cc8ac7006600d456188d7156e082455d8d0d186e28847158236841308f41044351847a2a7c0cc8ac70e820c2e42f8aba852f2a9c0cc8349158d08f60cc8343158d08ae19e8aa6833306645678851157608ac56188d1156e1fa44278acb0dc600cc01a872b13d230dc52088950cb619849888ab284570664567885104562aea0ccc85115761b8c0148aaf006600d400588b1007e22e45598acb156e2b0c39f80bd1462389c3298724805300c401a81991566155411e8acf00520be401f859b156e26e46618297116222f45658aa70c2a369c172c855153d0a5e0cc8ab30aaa00c401a802905f2166c4dc8ca3047a2b3c01f8ab7052e0b9455d87431536213c42a88531e762b2c54f8aab092a2a5a172c851005308f4567829703322acc2aa8031006a2b1c3a2874115862aec1a88acb05ca00a43df830b21be166c9b885af0cb62adc46d8aaa86170a5c563874115760664559855513723d2c42f82f7153d0b9601a88bf11822adc55385b30cba2314104c85f153d00a61a88acb052e1d0455d874915361d14561823d159e0664559802905ca16242d781850c3626e46518cc31bee116438b8209153e369c89a80a1154e2a5c551920105de0fe408a87fd2a8248c211ec199156615540198031006a19c411e859a852f06645598555006600c401a8297158e0be42cd89bd186e2c3217cc6710cba052401f8ab6852f066455985550b120f3c555829713d2217455d86e305f221645658cc310f226141858861153d0be6266885915950a5e01980351a1a0a5a0ccc199158e0be455b85b300162b3c01a80310cce1664019823c85f3066456382f90bc60d561a78a9685f3066456382f915960d461a88589079e216455543518e82215c55d42f983322b1c0058acf0b1200cc01a82f9155616bc11e818485f3002c56787e905f22b0c0cc8ac700162b3c01a885d0a922aec3a08d0f186e28845208869112a16dc32d8a97270a21845538355153d0be60cc8ac700162b3c2c4874513120f3c55d82e590ba2aaa14bc85d157508f64de8c3718c9066638c8862805300a456381990eea2b0a0ccc23d157600a45638199156e00fc567822b9312213c5654199901e00d4019873d047a2aec6868c37148227bc49c822b153e00a4563871900620a5c2cd865d03322aca14bc5551566002c4f38ace847b00a43b78ac6845700a4563877b03eb0cfc54d40298e7a162438c8033006200d443280291566155411e8a9f045616ac2d785b30b6e2aac55b8a9703ea2aec68689ef1272166c32d8671159e0a5c2a48779270a3c8a14bc8650e321df41aa8aa71186108a0fac23d03ea2a7a11ec22b0b5e08de4308aaa84571c6443280291566155439e8033006200d4375914483eb1dcc1ac8a9a83b30c0494b416f8ec208f2085c0451a7a441c0748c9d08aa226415b833521e103663f49279088e172a068c6c5169d023e3bc9200811b40bc07488a48117043c16393a901164e4407c82f722e61c4a045c28f181628f4319947a80db148c5d2406b8856095412b822725ad01a67bf88768093163c235822a808f18b47ad4045808e0114024806900d601b40fa8ad706a22c0c0ec8fd105f22c1c0468aef02160374045877b10ba05bc172408b83b2023408580d101b22bac034806b008e01b402280491fa2022c0478af306ea16d4842408d81a20364575808b011e15541ad835116061784046416f86a2175c581408d86a22c0c01f8b0b011a05bc11b8ae6811b0d4458181f515ae1cf43bb808c82df034406c8aeb0b620d44581803f1616038c25183e124fa2b8a068c2f9160e01a4035804700da011402481d91fa20d4458181f515ae2b4c0b78b0b01a22bcc54e829715fd034606c8aeb06a22c0c0ec8ad3046e0374577816f161619c457382f9160e07d456b808f0b5a4a244eb89b11a821dec2f3804116120344846416f95a608dc57383511606076406e8aef03ea2b5c06c8aeb011e00fc57983750b5a4a244eb847f1a82215445e88b902dd023657f80d915d601a4035804700da011402481d91fa20234047842886b72bcc1ba869a82df423c0b740d986a22c0c4298ae706a22c0c0ec80dd15de159457986110a520364571808b011e213c0ed8b07073e369c1ad8a351616276445c88dd1231)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x349400089f713f227d46768a33140621a443b88170d5e073a000c745054e06ac0c8835113460d6c3ef824912aa00045188e27065a374a000c87910ee058c13d84dd0bd60bc400084c884731d1451f8a3d148233b466189f51d0221a443b8249102e137435a853481b306ac3a282a70fbe26944d580d906aa259c44a89bb27960f9451e8239198627d416d887904f625520d5c745054e1bac3ef88971aaa49e42e58a3f147a290426e850d1c4e33b466189f51d02374c434887912aa206440b86b504f6106411c81aa81b31bac76b8355032219ec93c80d908f50a9e37587df054e290474482a9055e133473442a78fbe3a0461b8819054e374a34dc24720191a266eb949e87670ecc218413d8e5a21da095c999132604f40f8805302560f1a33ec2dd113119be11f8a0a8c2f1eac3d482e48bf72ef45d195490cba002c5d844cda03e280a17ac5fb0bee133430b82f48ca754241724337866e165a319c9d9121502360be8134806f02342aa8d4305ee042401b801d19a21bbc37182dd07763b2c15b8358806f15549078985123a0fcc4dc89d5147a083c01b4631879e24da2f7c965173d176e1ba82e483b30d5417241599676262459c402980520762085c0290215011602281588baf01144b145d3808a3d9226cc029008a1362002c029008a001224cc029008a12620b4c029008a05a22e2c04500521e4a048c045005202420e5c029008a072a00ec0290039143e01480450a1d01460228050871f01141c744df808a00a426f43dd805201141ee45c1805201148a945b7808a42da07dc04501f50ab602282ac8b6b00a47c045b1808a23aa00fc029003d0ea602283a88b3700a402291248b3300a40228f948b2700a40228a528b1f01143cb458d808a00a435945658052011448a4529808a4bb2291c04517c9138e01480451ed913360148fd6894300a480c449580523f6a23fc0451fc111f60148940888f00a4779442980523e4a20dc02911e100260148008879f00a447743c7805223a21e2c029008a3f0a1ddc02911d90dd601488e486b700a40228bfc86b300a4022891086ab0114014890c86a300a402288f4866b00a4022890680e700a402280728617011447942f9808a2422029c04500a50bd6022890485e3011460f42e5808a36ca16ec0291f110b4601480451b410ae60228c38852f011461a428d96f212845ba42698bc647d211fc2ff16d908f63bc84b484272f745b68bcf178e1b8c7cf4199838e17440cc91dc806b230434e8034841b230400583b1197e0fe41098f57086606ec176814d002e0324106422b85720a32109c3b1042508264a78ba083eb212c3338d07066a16520e7c4e30a6900de01482b71d9a00da037c34d001e2184598806f0b5616bc2dc8b33166e071c42d8b4103ea477459e8237168608ac007806f0b56218459885af166616e459b81c703ea08dc5a191dd10b62d044338747039e1b642978209167a2d0416e87d91db1073e0078b3500de16ac4308b310b5e2ccc2dc8b37038e07d411b8b4310b62d0432d81cf001e218403785ab166216e459b885b1682071c0fa91dd167a16bc599823716861d1c32d823d10ce10c41678f12847b0f6447f8898846f230c34586da83eb01bc2d5800f10c22cc42dc8b3710b6071c2d78b33033207d45a1800b18e6230c23e854326320bc20fac00f00de16ac4308b310b5e2ccc2dc8b3703322cf442d8b4103ea08ae4468b3b1312082642f8b3883eb003c03785ab10c22cc42dc8b3710b62d042d78b3303322cf43078e3f001e2184598806f0b5616e459b885b168216bc5998199167a2cd40fa860f10ce327447b800f10b62d040cc8b3d038e082444b83d904d210c2104c00f03323fda0fac38b0762420c59690931455073e1c583b1210638c459641998a924e1426d81858d121a3401e406f801e51040cc800f10be2ce403788610412073c4dc8a1b147a21a439e874b167a06140fa8b34830b003c5988b390e962cf40c2822a83eb003c0158b3303ea078c5708b4323520cbc8b741f5801e21845988325016a106c8288b4303ea26b2115c00f16721d2c59e820900162d0c266887714560ef40fac0291662296459990f3113e042c32d8667284a2cda0e7c209001e330c0e78029008a03fc59c81f500162d0c661887516622964432860f0c5e18b43128b37038e178c16891dd166643cc59e82dd047e1f1c43c8a2114323a0464e8d3d08aa227c64188f517fa26ac91a8c1e8413003c59c8b3101fe2cec6eb8a1b03ea002c5a18989167a061466181ce83eb01140148b3114b2001459a4199801e217c59c806f0332216c1928b4103d607d459d92f10dc613346f541f5801e2184037885f0332216c5a08325041a0a540fa800b168607ac59c8e99001e2cc439e874b07a22cf423a84890dbe2ccc59b86670c4a4b2437e890e83eb0114014800f16722cc452c80ff166a1d1c63a8b3d000a1b7c4dc8a1b166e21a439e92f307a20ef423a93711665066642f800f00de218459880b50192216c5a08199166a41446518a1b10d21cf441092f283330114014800f10b62d0459c8b3114b221940058b43033207d459e82dd047e1f1c4c48a1b14322cec67b8cc3193a34f416883c519062ccc22a889f077624420fac5e30dbe15249c282e710d506665a08b3916622cdc3128c75167a066451881cf899a) (ReplayFast.packedGroup 6 0xb5a07ec08b0292157c06e82d51b6e2154abd91190dc619842a780fd113204440ac8cf1210505661cf8fb481fb18941bc408b829221d4428885506da0d5c0c6833f02b100de3b2815b10a20524057837f015e214401b802d047205242af862510aa36dc7b993a9051e11ac16a872d027a1bdc5188a2b1a82327444a81f5090100de428841d005a08e405787190292157c312886510aa490c88c82cd0b5a153423582d507ba0c8c8b285df0e5a04f42fe86950c4628c405d8dd91ec100b611c814910ea157c312877b10a2076c184802d08d60b542a78353006e022c12185e700823cec46f91e9027a1abc515803d193a25740c993e914960a44798823101fa0f5a045c353047205242af802d08d60b54330885101160dfe11c86250abe24ba01bc353047205242af802d08d60b54330854f03b621443bd88750c4a0dfc206808b1d560bdc2d6800d006e007466a8bc30bce0f748b989d51215022e1a982390292157c016846b05aa19840ed830910a21dec43a86251af60bbc4698db70b563ea43ea8895147e28f44d88d4101150dfe11c81490abe00b423582d50cc2214431293d702790d4e11c88510c4a0d4c1bcca3d198604f21a9c51b0b9e08e40a4855f005a11ac16a866106a50a862a78625054218ec58a43539f7e35ec865402d83b6214411c81490abe0a3c02d8a3d06a60de4330802d05a90de62e7814906f235ec688437982921074a8d435383b605242af805b147a02bc564430f9916381a16bc66116222d1c1bf8e10854318941bc8da684870c240a482390c4a02bc3278da706a628ac7698b188473214411c8bbb176e1eb42af8875054203745dc822f05aa4984371873f0a9e0b5c42a88bd169e090c1878b371e763bc458e91351b250b5e11c8bbb0e7e1b8c3d68a7516f221dc90d9293146228cc22e845f06020c0c0148a951c4e3a041ba89a90952251c29a8577103e0b5c4c8430f8dc61eb44d689b31362282c47d8a3119ca0c3c43f42a1976e157c150926105aa153c11c8bbb0f5a1b9435942a1883a08e400581490abe11ac5dd8bb70f5a02bc2f88a3d198621549d1423983b638240ed8db71f3108d62af860105a9073e26384c304b6176a087c84f00db01b476e8239046a043c0e7865b210e4f8a11cc10f10a61074a664235846a073c5ef8491170508d603688552651043e087885301ba073c5df8395172a0b542a78bd117be322417b823880db01b420e885516b20bdc0e7810f177e214c5ca885117922f4406e82350dc631a416a410f821e21545ac831124b501b603687a3021f21547b8406d839e2f7c5d28853299a2e544288bc905aa01b438787170ef60c445df810f1c6a0f747038b270542179c319889487bb26e46a08ca3147e37dc2b7845d07b918ce51f863314851c5e4298855299a2144440470f839e2f7c0368b8310a65334248c85110aa2d645f584908d8f117c30c8df68d8728f44bf8a3f136218742b781550be9142e2c982e48803142c1aa946a858f1cfc4f48a031a1e35b4254823b878e42220e7c05d039e002c16a803f047621542f38b5910a2214c0878b9517d60bdc2df8bbf00161b0c5d28555123a261448f89d71372329c485423b90aa2c9c5ac823b117a2e0c0e7803f177e002c429815b021e2e543619161174908ee01f800b10a610740878b950d862e941088b27007e2efc701823990aa2d620e7c73d0ede1dd4a1e876517a22f24371877b16822f5c98f89e919ee1c1c1238e27140a08ea057c85110aa0b1c32d81cf015e052445e9121051e08e40058f910dca214c9308e3d14560c74a9d80d0839f214c0e788930d8e3c3a0e7c14900160b1c32d88d3039d02be9d982390f5a224c787865b015e100442a80d113a2277447d8c551466167c7298876847308e45dd470d86ea251a37cc0bb0182176a163c28d10aa0cf406841cf839e0b1c14746dd86aa185a363c85111450b1e42a83631f6e214c4288c4f058e498439686b59f064a4a200cb3708022cca359d29305ee21545a744018cce19740a4800b05a9073e45588a708021ff40e741b99156229c3fe85e4819f033c20b40fd8082332c08e81b901f90f564328be306862184549427d974a2e745d083d5017a09f2357c4870a7e12f20c9c1930336047a34cc7d7049225547f7881902d244aa14ac253052a09522a0cefb00e2544c05844b1a82e15042a384b100790b5616a886d16691a165188a350c6726c46a0863285ab213c42986af021e0c4416a885516990b565bb88530d5e043c01f868502922ecc5c48851073e0b5412386988d0b214c357810f0bc221545a68d7b0d091abe357885317111abe3578b1b1e761acc5d788d30d691ace4278bb310a22eac3598bad1312052445e86b5a2862dda359c6af16361acc0188b988d67213c5d9885117561eb42a6874f03b51abe1a081da8bd7431444b4081810a02040584337950a2d5c3b8891b127627e42f9907505a217d43c881310fba17120dec84b18da34f419b4119837a2a4408c44cd92fe26e220fcca90d8d106665493da87cb409c7508c8f0ec21fe420f438f84c2096c2e242db932a0d62160c053131d0abe0d292b6854f0e3c1b9423985822e820e7c0b1007a531445541ab86aa43ba0bdc0cf02f500063a2800101b31bac3ef9395112a28fc51e8e2713ea1c84286824880031d143ef80d90472)) (q (ReplayFast.packedGroup 6 0x1ba2160c8cd076e0fe48b588a91eaa1ab215bc7230e521bb423d42b5866a2732150c2db08910a560e980b68523164c6054035918200d424d87ff23bd00d646091e5006909f62c988948123430404841ab8356256a12ec72d245d07262a485c90391091e295803c848b15243b5883a8487150c654423987ea15aa11bc8c30a063abc4a58801007903ee871835501f5084616a8bb104220d3459a421184220b545d88349069e2ddc0078b1a842308445a642358bb2071c0208769019e0f3414a806684630bbc36f415f82be0ea210bc45d0df600a4505421185aa0d0c5d8407ba60204bc03d83868403031c08b41f590be1d6c10081f51c3d080642f934b25fe07d61fe8851106d06f6652826e835b08043ae84108327068c2d3415d943625fc6618615181e4c340ae418d84920b8426386988307275c5188a3f1d9a1adc43b887b08521394294417f848a2f6a0adc69d1d8600f424d8d1c82b322ec5c940fd941200f206ec35507420b9205fc5cd038e08da045c4c30c3217ca034ca2313b2286464e818280b70eec4cf4049924a45ba00cc019016d004642880fd00d20a3c008803f02920124188901103b50126008803f00d20a3c0a481db202201a40ed80110abe012416c82d510ea00fc42a952f0292420c5158c9d01ba00fc0a48f8d0062196c1a08e1a8093004401f885500d20a3c0a4808b00922d445aa8b470f5a1f8c53b40498abe004401f806901160a3c02d8a3d0091022e008803f00d20c440ed828f20220522034c0110abe11ac05f8edd00d2076c008803f05aa186c2af81490caa022c51888770f5a2e740068b1e8117350438985bb0ce2523a034c01100d2504c3b2808a80d3157c008803f017e3b7442a846b05aa186c0ac806914563274024c149048e01220accba116aa06345918b7f110e44d207ecedd0021037619e87e0817f00442f084150117076c2af846b05aa186c2a78f830e5a15a201bc0c3079e249a016c6e30115004642a8851005a03740ed8037117a49ac01681db002200dc45e87af0dc60bdc016800b05aa153c11c8625042e4a4c3d686a2806f02fc6668036817f02fc0ed8011005a002c16a854f01fa135459c9199178903f6016800b05aa153c11c86250ce61b8c3d68568817f076c00880dd005a002c16a854f047218945e18bcd05ee1eb435a401183b600dc06e8f8305ee00b400582d50a9e08e4312891d1462004414783991201022e2a78625017a1eb439f8cc32526486c181845d0fae0b1a01bc0dd005a002c16a854f0472189443a80af01fa03fc428808b101e05642d6803716a6297452b8b51017a1eb494c873f146228cc51585fd1a82007c44781bd0a1a0c341ac40378b5a153c31280bf146228ac51a89b11a8225744ec8cd10ade2c2481791650be617d435c909b02b6060448e82b5006e0bec318415b8b5a42348178f6b014d02fe3128da7017a2f0c53c80be82b32d2c13e85ef19e1022e04580fd031a00b40ed88b91e7636dc7da408b90a20374016800b05aa153c11c862502b2076c11c85ad01ba02bc016800b05aa153c3128da7073e08d44628a31145628d471d89b11a8225744ec81ad161217cc2fa928914e614340458537056a2694498803682b32d2c2f78ddc817f16b42a78625017e328c661897f12be15b4531805f0be611041608462817f16b42a786251372275405f856f1362046e5188ecd14c60c8205fc5ad0c4a275435c89b922ca06048468477018202ec19081b5074a24f405f86ef06e903f60ed80fd0abe4ea406e80af005a002c16a854f0472189489f89ad1a7a18f4a9b40fd81ba02bc016800b05aa153c11c86250abe21d45908b1105ee03f44288b1f0dc61dec4c2891d137228c405e8da70b0a427c45c82ef1b0606e42f28f25016103f61ab8b1081bb2144016872d083a037400582d50472157c0ed9209146226c489f82f716320b7c58f40dd8eca179c2df802d02361d942f384eb01ba03f40208541115e220c40085ff2665046e45e821081fb02bc11c802d0eca179c275818d048e2154312885121221a1409e40dd90a200b400582390c4a157c3969209146226c410887650bce107445e88a10e661cd424389b5032e068408d8cfb0ace02d480140bf8a9e18948418e3b146228ac51a89b112ba2764668856f0ada17cc2fa845314e60274220817f08c616d44c3893106aa00dc3ee825d1ce1029e2d6908d19b63da4944408b8bde16b48468cdb2512028c7b58f68806f02740aa8134805b08e40a486250abe00dc06e82d50cc203f442880bf005a2b2495e8b7516fa29942c78b7a805b02fc4288239005a00dc045880f0292157c06e82d50cc2153c3128159146228ac51a8c9d12ba276444a8899056e28342f985f5275a14440c486e306b6247449980a7026a013c0a984010d75056642882390c4a04f205fc8510abe00dc06e80fd047200b4045814905aa189420688551b6e3dcc9d480bf027a198415b855f2752153c5188a35136235044ec866518f61c4c80286e31e92007c1ac40bf8cc2153c3128a3f147a1b0c4d88d41198631ec2b7871310ee420ca6f8529017e001207ec85101f90446263802881fb08e4016803701fa044459c834b163d044611c802d006e03f40888b3b06962c82088c239005a00dc07e88550dc6173c11c802d006e022c0a4855f01ba0b5470586250542) (ReplayFast.packedGroup 6 0x12e3b583fd0096044c2eb80fd05de1ffc07740fd8ed623042eb82ef11ce360c79587bb11120402025c76b11820fec3fb9179089e222407e88ac806f00dc01a8a1b19860fec1c78b550096091a01bca2313b2286469e8a1b198633b41fd8b4f081a0ff452e838f16960f54068820f22ca00dc5aa804b16b20e546078ecd10f60a247b1403796960fec5a783fd07aa0e3c50c8d3d22ca03a4107855501a2286c4bf8ca314ba05740738b5910b20b045a48b451f6e18446f690751f9e00da0aecb4f07fa29745a580d102b90fee1fe83fb0bda195e08988310bad17b61fd88c316aa195c7a785ec8caf08dc30243fb87fa044c1fd86ab0d0d17b61fe85ed0d56044c3438b4b07fa17b435585d70226230c344865725b20ba444d8b488d0f20d444445ed8bae230c1fd8686848f2d641ca85ec8097215c02588b706be3edc8d183b7070622a445582c5033e091a0c6c2150a0d012e5a8880f0c66288461b8e81143627d44bf8cf714ba0e3c3498b4f1f621cdc56889850a9e15545a5803f16a64a0caa78c1d1ada012c0c64693944230dc50d89f519ee203c52e838f0d12215c11b83f90c66295c5a88b53168a3edc7d892831f9e26143c88c1d18d635b42ae825b0e1a46e2344ca21186e203c34a88570d2608dc3198a570d122d4c94195808d2b230c34a8f4f16951a56407838f0aaa1a5434488c316b2286c6618a19071e44842f68fb70c36282c5a4885d0e6d1a569d383fc8d27230c45546898d560fec46183fd0d0f0b8c32bd171022503f61fe85db0102230408985d705de11e407e415d8aaa286c0ae87a9266119462a7915121050d161a4834509d502665ba809916e615348c340a78cba029a0b4c2a502d10146338805084e31cfc138404b809a012a1b2c84b06c900063cf8000858300d416045e98bd2195a305c5e90ca1005e2f48016829b17a40a6414f8bd2053a108c60b0421180e30182108c0f181c10840d781ae0842267c4cf0421190e3218210828305041084147828e0842320c64104211a1634b82108d071a1c10846818d060842339c681042118e631c82108c6f18dc10846358c6a0842337c6930421132e265821087bb203c1cf40a78c22029a0b4c27702d101462aa83dc8097012c028458790ea161a211c5dd0845058646b816082db05e40b646698af210421c8c391064117062d68c26896b4c8c1d2408b8a9e022a0dcc8c10371106603284188043008437c426984d212d202bc77300ad009e3b480268b6f00942e04023804616da03cc5e300f10b061a382c0819f177406746658ec21aba253c8c1094d17563fc887282e701540b9444f8ff2113a1e6c5d5079904be3b9812e80771d6c01d465590c21052327c5c91d3d18f6461894a8c772fd4248445b88b6135225dc4bb082118ce7bd83fc8c634c1420e40998132126207bc0f70641016602c83fc8c33514c1d246139e321042306ce87061918165f883fc8c0335bc26a45ff88d2445a2fdc605042117e63068210818f11a40638ee08bef365436b45f18ef21dcc1b64203840612441e783a519c24f9462f45078e8a1c8a109c30d079e1f7c26a8411042615442508961132611ec28390688bdf124418683cf074a0fac72445e797ae111c1d78bd08bc302dc61145df8d1207a21c6c38d1fc50046008900e82ff00440bf4159802205622edc011106d175e0088fc884a3004412845d3802217ea2e7c0110cdd0cde00883368b7f0044a1a42ab80220aaa11fc011047d16ee00885d684db004413642138022084a2dac01120f1115e008845687d300441f4457b802215ea202c0110809161e00885868b4f00449b442d380220b4a2c9c01126b5161600891d08aef0044825456b802251922b4c01128ad159e00894188a830044a4a4537802252f2294c0112971146e00894228a230044549450380222a62275c011167d13960088bbc89ab0044542449980222e02248c01117a911ae00888d8888f00445ed44298022238a20ec011174510560088be2882300445c943fd80222d5a1ebc01116490f3e0088bce874b00445e3439f80222fa21b7c62506de21ea1b2c5f30bf2062c1b2439596b218545a743579e52155405280a3123e24ec2fa432380225072188c55525250b5e9178c0f16c90a3e3bc80410bc6480a0edc011287505260088ba316da35a4592400b8022002c1088ba30aaa17ec5ed8f010be5043e0088bdb25f22f1a057c7ff007901b60088a8516da04cc09682fa80bb00445c28b810cd21f8201fc2d705990046429806d007e1d943bd81db00ba00446f8403f86ae22f47938cad11260c7442a803f021e4ea4191828f002202bc5c38b1716920e546f7406d90a2214c1cf83570646213c036801102920c4476e8855297d05264298011170e0524191828f1716353c51e80a103b50e7e1ab8323051e173c1cf8d7b10aa470c7b9439f883a213c03680110a2d0e5605089b8871f002c10842f585ea184c2fb43878f220e3c3c74323909e01b4008832310da214c598437f947e12646ef4357909e01b4008914311f10d4e6b6818c8647214c19180f916e62154a8e434d8aaa2bb42ca43238022043a062c0c506350c861478b6c861b05245ee42fb898e130c2ed42df92a6266c132919d0f290b6e05b8d7885b3016c264427d84fa0b9216bd1e309350b5622385d30d790b3645b91e31a06))) (q (q (ReplayFast.packedGroup 6 0x441e7832109aa086c10f84eb092a0eec17289570c4e44bc625850d0a0a378c39e8189093206c467f4189919a0bbca0a880c81bf153420e85510aa61b9409a87a709ca13540c4866d113a28f44fa80df043e0eec0e140df89ca19b444e8a3f1c4e25c419d8c6501b6037c23a8c2307ad062609a84d50a4652642a685510f4a1b946328dd30dfe11ec4c98999133a12841a884c904be312c0f089fc830f0204186809d079e1bd42d38003039603f4372879b123a28fc640830d06420f3c64485d30cb60f640c383e10931061e18683cf026a0edc09491a30706190c320814700ce09ac0e980d6826b1394330907c813b1bd400181cb010203f438c822d030e0494272854f0dca43dc308854f061a19843d387a50dca13542b7891d138a44240aa830b126e153c48e89c5147e17cc8848781013a04d40c4889c830f1394308854f061a19842af87a70dca135420e84151d720d3448e8985141621346a689c5147e26e44d687030be644241ab856f0f021e247b0818702aa22740f082b30b8908b600183210dea072c2af8081061a03f42d387a70f4a1b9427284d50f36091c20e85d3082a153475c891d141611d44eb8a3f135a08b424c88271b5a09f2116c54d119a216c09483fd0c1e562c7629135205e16dc1eb87611d7617540e887390ff6009c11642478dea169c42d86f501fa169c00183210f36057446683b7204e17542938239026f051c1c14129919a503a092c55f077a15ea001c6f50396020418680fd0b4e1e9c3d286e509ca135414d80030cb61984336866b10b60ff41f5812912da0a9c092835b04c2247437285530aa20ae4029830b134624dc6de8137048e27f215cc5510aa61b941cb903106e207c44bd800913f2268c6de412592da11fc1788125206207c425042a792da1b943f8891d1ff6154c153412987fa13544bc89f702520dc415c83970a1504a61fe836309aa0984131835b05e205441cb8567024604a430385f90b76190421e806709a244dc28c87c302b90ae61bb8799024613042fc42a789aa0d6c2dd82f103e240c2001c6f50b4e03f404081cb0536000c15342238d0a19bc01e4125818226c44b685730e0640c2001c719061a1e9c3d286e509aa1e6c1f5885b07fa000c15c82610f06431c44e85530a9a128424a8a3f147a24a44a882e512e225dc1cb8ecf06820cfc092822301da0cea15cc00307fa0fac37284d505720bf444e87d5057a175a17eca3f147a3fec4bb8fb906ea0dc41cb82e485730fac1b18499071a3442001c3fd07d61b9426a800304c607c47cf854f0572175c15e82db867a126215ec8cd0dcd0ae63ea8527113a05f451f8a3d12da25dc818865306ed0a9e37a85a701fa02040e5829b061a0f3c008885b0dca1c7451f896d07d6431c52287a70f4a13541fe833f09d60a9c24a82e520620d0437f83d721b2085408a85da854f1b9413181f1043e078214dc363047d091e4a28376843b08fc88941f590b6176a0e5c6f5013e169a0aec56b07f904ce42c85a681031bd42d38081013f216420840818dea169c07e88b30f36157c04085ab082a15ec01a809f114e22a424d82bd107a1de4191409f91661a7401a87ff093600f4191916b01e601040cb811e810313941c786110dea153c2d380fd11661e9c3d286e509aa02043ea87ff0fee1ff404f83cf007a107434f803502b645ac24c8321047e0f644c28d4d109a24744f486fd08ba25144e28d0f1ada24fc2cc82a71325020645980810cb6229a040c4e5071e18442a788b30f4e1e9437284d50f36020420e803506ba22a43988321080604cc9a289d51f950206459879b0b12229c3988081007a147441d877910b6146a04fc4e5071e18442d686f501fa1e9c3d286e50b12174c3ff87fd007a05741c7855509aa328c4bf8985026637b42b691090642027c0e5812303a23eb20aec6f501fa1ffc3fe803d09ca0e3c30885ad0aaa169c3d386e50b12174c26a89b913aa0d5c0ae86fd1bee35344d6895d0be6442409181f505823eb424c81d11b5a0bea0fac321060a01b20aec7f7079e0e3c27285ad0b12174c4dc8f3f08ee15542ca8c7f13d21f5437284d505721c8a099c97f0266131c2f9413392fe261488483050b3103f6248879d0749030e3cf849080f711ec4c98999078e08741a8405992fe039c7a5830305f60d92025c5af242e21a201bc5db07fa0fec5a780370b722d2442e83fd00960fec5a78b55006e016428885b9169201ec52b8b510c0a3c44067804116a6119c2d58a5d071e4a0c7d880c308ea03f455c8abd05b6019c11282fc81fb012c1fe83fb169e2d5401b80590a2216e45a4807b0c0a0e3c297881710b2280c9988b58818738946c089e91c4e33dc4bf89f5140a1c1c3c78c5f05c23fbc40c84c7225607540b4407b80623c4201bc3fb00960ff45a7803716aa2fcc5a988690e7a18cc08985d7008203f4449803110ba0c745a480d1169616040fa81ad025e0d3c206838f037a030c03d8b4481fb11a401d926f1cdd01ee020807b028611bc249803c818718441fe80fd0de21bcc061813301d217d42669164818718441fe8a5d06ea0f1c490899302ba328c4bf8ded20ea030a0aec9b913aa4dc4229844a81fb0bfc308898514160d3448e89b913aa26b407589c520ea0cca025c04b11820ff408985d705de01043bc8d83248236ac444829b0865) (ReplayFast.packedGroup 6 0x14e401e816b0376328c08b89d513c20606944821082af01042c0854d01fe103422c885f0dea426c7fa908d01b611d425c852f02ae275c4d8816b0106147c730416b8d5249bc01e854b037613dc08b80b513c215bc0aec6110421055e53986b70d7a118c31381810d4904c608985288213124422385d31c8103f603280610bd1020631a863900cd00360df85268007000c3cd8109001a020402c8857088e030c07e83b10ed6055c31a8639111604c20abc76b11ae04a42a48245108a0afc01e86810a4a180a0a6c239086903f604080030212016442b844701861e6c07e413191ae27ac42282390da104a646b8683037e4dca07ec3fd11ae175c1a0876d05de0f5c4f5823910610166040800d0212000c3cd85a701fa18dc094403385460992006c033001a07d422340338212003422380330822153c001879b076e233c42b885b112216d407e83fd0c96192416082ed061a01640e3826a80b30bdc50b84370a5a00f425883d9147242943ea90c7040219c420e400d8e5a091c098830d01861cb408480030eda003420e80590022217c8f48d5907fa00f419e814d09310166006841d01861cb43b68131061a00cc208861b0212000c02c885f23d2356401e81cb029b1db446b82ef037e34542964059818604c401984110c36153c084836300061e6c1e788cb061a1eac26a84990b0a391c44b83a3147a185c4988058801b030c3968131061a00cc0018671029a0c3433884110c36153c42f83fd05ee00341eb81570be61e1486383d9106216120abc97f147a474a0a6c0330822186c396854f0efe1e0442f85f307fa20bc4e241318212030c1a38002821300cc208800309aa1e6c190823f0102061c09885a7088e05341c781090c36153c1e786eb02b2247c4f4893b02ae0574177885f10820ff42c9834110620f5a0aec411071e153c46b84eb043632f4395873d08ea1524122826929561ff422c86ab007a3534a1281bf18e614da0abc7eb0fda1e040cd9056829b04c422387a90f5608fc19080330822135418683eb02ae186c0ae8a3f029a0e746058ac919ce185c3f8867706a9055e1868131088e169c0c38081047e0c84001879b02d6097c3ab859d02ae1dfc116415782fa1354426891d128a28fc0d883eb06ee0dc40ab82910c2d097e0b58321061a0fac11f8ac1079d05e698c8547188505ae0018033082204c42d3818701021e6c0b5854d083a19cc46b81790bf2181c31a863900ce3fe417685a90b42361c2e686cb23de44dc84a41798a9a107433988d7050e018c0e286390db6180c2e68ff9282105ae208854d083a19cc37a885f25ce4e1c0b5817904be17e47fc82018402168212fc8110b4608062e6826a82d719cc303816b050d04c60408003030e235c11f8321006610443cd81b9074a16d41008131071e18dc186889107160f2c12f854d083a19cc3038287902232da12fc84d128a0dc476787830246431c32d8606826308042a7813084030f641f5873b061904c648e8a3f109a25143d387a509aa1e6c100837706e2055c098838b05ca097c148830c84bf235c448864b05da21042c9883284031e6c0d8830d10b60ff41a083d70a92178c43741b990ea4ba20d8c91d147e1e0c605418781fa030c974415d8a9e3fec48e86f30f0e1e142cc86a6829b25e451f814c8103176c42f8080829b0dcc1b88131025a1e0c13082e5113a19d41aa41338246181a084c7570b4900ce42e81328007000c0c38033061a000c0a6815d0211066e09681310db904261e786eb071e0e9442f885d25d610440cd838f074a2174208854f09ca4bac30a87a925ce0f3c37584d5037200d432d841d082a06c40848a0b135a118cac58e7f055906c620a8d4c833715dc328415d80660c3400183a510be4bac0618757050e23040ae4033800600cc12f409b8bf2181c278809a8067000c019818781864baa0a1c0410b0103060e082008067000c1d280c1030e217c1fe81b10822053427284d50066050c20e85d325d61534312837f05ba24743bf8dde82870f648f4875d1ab200f41f58321190e089c0a18f31091a066c0cf85a880670e948f4885f07fa104427292eb0c4a00cc27284d5083a174c33e403389ca189417783a510be0ff43ae8d59007a00cc723838b07320c841fb939904d70d041eb41cb8aee161472340c180060e9442b8003074a05340d8826b052a10441e7885f07fa08cc00884e5088e1bac26a81cb147a320404a8f4907e20d441aa835b1346185c71b83a7018228c4519896d1ff624744fc831b094207546de41cb8f521eac3cf84d519863d2c71b8617055a0bc424a89bf0396320404a8f4907e20d6a0e5ca3f1c4e072a14ac3cf026a104213ec41d0ba641ea135c00304bf0e94123c85f0bad08b642f83fd03c3028472c41d3827e0f5a0e5c7551ad9070e12c919e8363000c42e83a48313168c1be8294830f000c16d92e6829b000c1d282f710be0ff209fc34b09d5027626086028007000c17b809d07f9037e3208066813b1bd4040c85b0b4d005e0a680170191000e37a85a700060c840e58081061a03f43cd809d079e04d406f83d90b0a23341db81290c86190409f806681bf072c0c38081061a027400883cf00060c8437a80fd0b4e1e9c3d284e50f36037c335889d147e28f471389f50362436439e874309d606240fa41b1861a139433585510aa6)) (q (ReplayFast.packedGroup 6 0x111c1fe803b0f36176c05d8a3d1986028443c83210716053205dc85700f2018423584e5088e1244306879b0bb626dc21a8e8907d60c8498084f30d3634940d7865b0181018642b844700f2124430683fd06820f5c01d879b0bae176c0e38061007a0b8c0bd8a3d017626dc21840bb8bb61e6c1fe885700f2111c1a083d7038e00ec030803d0bae0b8c0bd8a3d0922183405d832107d6050a05dc07910ae18343cd8447071621e451a8a2b146201542ed83fd06820f5c0e3803b00c200f42eb82e302f628f4151849105ee4c0427c84f31d12349419783f30cb61b642d585d90b9a09b4309841d0a2a24747fd82010de617ec2dd81230176244a0bdccc3014221e4190838b07ea10c20a1c8970fbe0f3c3ae814280c301e442b860d0f36111c030838b10f228ac64e829f00aa0ff41a083d70bb612443e78d2509f2196c20340618bb6175c01d83fd06820f5c03c860d0922215c223823b038e1e6c259806100ce494427c817b147a330c2a08137242a2174208417b9fca3494190865b026e1b648dd85cd083904e61fe834107ae176c0e38cc3014221dc190860f027204dc0bd92150c2508ee1ec8239214e0c82079c0f3034f17446ab407990ae176c01d85930bae01e417787bd1182040203cc5db0bae0ff41a083d700f204bc3e740a783764e64079829f248e069a03cc79b0bb6175c01d83fd06820f5c2c9807909ca029c38084fd02c301043b98adc814f111c1c78c0f146a27645188d41136218541fe82f70dea10742aa929310ba029c3094079838e230c21c817305c600f435590fc80771e6c2ed8161007600dc1a1834107ae215c03c868f1069031e174829f294d01e601b8343088e1244272803706860d041eb82f7071e021404186f50bae1dcc42e861306d218442a78041181e28d44ec8a331d0228c46a089b1010a0f3c0779293059e029c38d841d0a5e12142e884bc807705842eb85db0c1a01e401d83fd06820f5c42e861310ae031a084c041010a00c424285d1079e03bc66584bd1df60b3c4f0852f0a32206c2fd81591405031e3b98041025e1aa422386250f9e042427c84fd235503061ec81730c0500ee03c81130bb608ec2eb80cf0c2616e43b9804103820584a8c83430c1a1e6c8e783cb00760b3c0608b53090e00c40d68b4b0d8201dc06d80c7097108ee0b095190686044c30685d70bb61f145ac800116a61d74020812f00ae124c033407990ba01e2108c0410ee614f42f18ccb1df63cf203cc61300f20d0c2ed8b4f10ae2d64089860d02c254648e78211048a044c2eb81f5825e176a03cc60d02c2175c2ed849107fa13941a083d7038e07d43e284470d3601e41e7885d0c26084411d824580ce494429d840684771bac3cd806505d208b46aa85cb0c1e186c04e40798bb60ff41a083d70bae04bc2eb875d07fa0d041eb806709fa01e2100c6710401084632d86810403186c72041f582c201860318061234d05863cd85d70bb60bbc3b687bb0f961ef40fa820104220ff4272834102c20f5a108c5d70bb60bbc089834302c22d3a100c60d0bae1db42ed82ef010a0804089834316b208446ac80ee8423176c0e0860d010a020c5a58211147a330c43b88791b96183c1c5861302f610c42059331028108466838d4f07b22d14980843084030ff422382f706820f5c0e08201045a08443378d59079e004464086eb1aaa28f42e5860f014213042fd8141064108b61ec83eb08624c0419042118d52174c20e8899049628f41c583170732330c2e0832110ee10440a0860f02f5080633081af002212046ac841c83eb23046c140af91820bbc90089eb015d072e2658602828b1a04301411f823e15f436d407b8fbe1d142dc8e2d028a461c1d78a210aa215342a985130cda30dc03d41b18c1e180a0cfc745022617442eb80410bb61dcc02b9117204211d401e885d05c6184c12a90631c59006675a8018833717446ab80f300821084077803d05d24084242806709ea12f2060c7450fbe47cc5f9403b8bae176c08980410ee6108406786132a32183407781ad006218c403b86c10076036c0604187822a1de417782c901de1fe401341818ef20bbc042853f0daa03ba0aec23b1a1904ee467864b0dc1047608985d70bb6195ca128015055e045208bc56f0aea153c22c838f096e3f7430640b18276546203bc6130bae044c35485db0a5e49bc05880830376152c27b804100ee067c08b89d70301045e08986a90bb602c40dd85d701060104297926f0a9613dc03b81a3022e02d40cf86130b6626c40ae8dec80ef184c08985b30b12047406d938b0bf64a2472d8076823b184c08b811d016a27844eb85fb13623cd2058c0b10a3a184c29786a924de54640cd85d7022616cc020811d13ae33b471688690e9618640c395a0823b184c944838f0c1a199c8e586bd0c1e06a493d85fa8163184c29786a924de54640cd85d70226176c2d985890a9600f4058806509ee010417181b10c3236ac3a584af10d2047451189e113b24a242fd41b18d52176c2eb803d05c6044c020854b09ee1624058926f0c2654642d98773030e095416489b510ae184c45786030c1a184432e8e410bcd061ea8c85d7022601042ed85b3035a066c0c3816a83370d0c06d80370d822d6a0c3c04108d2030402b416b808206b43b985810d5249bc297812f0a9a39bc060806709ee) (ReplayFast.packedGroup 6 0x2d6c5a780d10161021650c8c9d068601ec5ac803716b600eca8c802f0bb6233c3258891076e3f945a2407b868600dc5ad803b2a32184c52e80850c5a18bc03d873d018e2d2c2a692d90b5e286c50c85151986327443c8c831d961ed40ec40c780f604c41a188750bae00dc01885f080f70d0c03d8b4f10ea00ec0438a1b19861272043c1310bb6071c2eb83430c26178c0438b4b25b218140308632810f071c2f18ccb1e1a00dc0188019011208441b640858262176c1a1807b169e071c2eb803710ea00ec309887b146226c42f18f0d199602d48c98631006200641b685f10422022203dc5d7068600eca8c86130262176c35485b90c4a31d443d8619146226c46a08ced10d21cf43028031169603440ab8b088077184c2eb8343006e2d6c017813101fe176c20682ef00761b7c5a785b900f62d64312887b146228ac51a8ced193a276443490050e7a02145a28087086206a435f852f030e20fa043c5d70bb600bc098823907ee0602042c87b145632747a48a3513b225d41f582ff1b3e3b3c1b887d5056220fc1aa852f127a1afc0a981b480f70d7c043403b8c260d0c01b8b5b0bb604745a785b900762d6465483b7168a0fac03d873d10d24f3c50d865b0cc225dc32081331d9d01ee2ed88cd0bae0bbc3e0403b8c260d0c08e8b4f0b72175c01b8b5b0bb60bbc01781310c4a21ec5188a2b146a33b464e89d910d21cf401d80d1077a061c077808f010a10b4044403b912a37e435b402f8262175c2ed803b005e0bbc03d40a186321c2a04fc311083900e624780390b4501ee02087791b560a7412b403f81d603a42dd402f80f60ff401d86190f36175c2ed802f071e028427287c90b6a031c2c4803f073e027c06cc491079e1f5c17b84d50abe153c30881591416247c426912924ce27a44ee893b08be117449f84051ada1c1c4c9833102562a1c1e340c7805e0e3c03d803b0b6a1f242ed85d7014213941fe82f7083a174c2aa891d141626144eb89ad1372031c0d488590c26105472f40c7871e027c05dc5550c2216b47fa856f01b60a0a017c5d70076176c01780a18bc6071c05087c8805f183403d849107fa135401d86190f36175c27287c901761a6c2da80c5018e153c2aa8661083a00bc69293cb006228fc51e8a41079e080c713897f13ea3a04447827706a5031e3cd809f00b713542a685530aa2107401883cf01b20b1c67b89f5250e1c1c2cf81f100b64672062c2f7130a282c48d9129140628f44ee89f9103234946058707100a1e442cf82a903e2143a05dc5d7007601ec3e4849107ba00c405d85d700760f7401885d30c1a03061fe82f721ae16d44c240bb883a02a62a6809e814f4a5467b8cc3130a31c443c94df1e9a155c0298315131e1184385407b81fe00ec30c879b0bb610342eb83432a3200dc3198b5b14ba01ec5ac836d00622d2c0538b4f07aa03443e38c75279e286c50c8a230c5618a419783f107e633dc6618d3d13b20b542ca8879050a211c60b40a7806201040e385e31e1a481c9f481a3014e01542599482814f1da436d86d900d6150c25987d280f700ec1a186330bae00dca8c85db18921cdc03d8b4f038e178c050c8cf018e1f3427c813a80f7175c1a1803716b6297401d86190f361aa40508363014e3a24692832701a200c45a9807b10b2184a053ca3f147a290454a8ced12fe27d47408dc1182e38ac2cf8c5f1032205c7f7844104fe44ac15281d50a62261c0b482de814329747db8b4507d63f943648d5b147e28f452085310a662a54676891d12fe27d47408dc11c56113462f881909ce44ac131816880f3175c01b8b5b1816353c81480310c6101860208ccb1aae06b45f384830bfd00ee03c85d700c20d0c01b8b5b022600ec2ed8c49004e42e203cc07910ba184a03cc061068629742eb803716b6044c3cd85db014e01e405095191092212c195830106060ca474485cb147e3504713850716a63d840188b4b0b5e165a053c5d70ee601841a185d7006e2d6c1f58b450abe044c01d85db015254640538631011200c40e381bb03822d4c0cf8b4e8153010417787cb004e03bc0e083b50841029e03085db0bae044c0978041068600dc5ad832f2a321b045a785e3122e469a050c5d700c20d0c01b8b5b022600ec3cd85db00f254647448a3f148226c44b88d411d0201043b980a1108e1bac5a980310b0206b45a5803d101616bc0dd80a701b62a4419d8483042a1092053c03116961dcc2af8f0d1dc22d3c06880b502ae15c2050c5d72a320d0c3b981130082389c48e854d0c620ffc5a986050a0e3c8440c40898ba201040d380f3024200f400c8175084101e601b8b5b0f360bbc3dd8b59112e355451e862519862d3c43c838b0dbd018601d86f50bae176c1fe82f706820f5c03c860d00c20bbc3dd87cb0f7a111c0e0822d02a20f5c26a879b0466029c11c832101420e6404494730b8628f41258a310316096c1318261112e339c4b6835506b61e344908947123a07ec25080a90189029e0e082ef0f3610c421c883107160ed4411887904960c84515865b0ba6170c64e80a704b2225c01e91850021018603c860d07fa0d041eb803b0f36175c2ed849110ae111c03084e508d602ec0dd803d05c61a6c0d780c11456327469289b70cb604040b984f30c05030622388790a820e2c11c84328177215c03c806108d6)))) (q (q (q (ReplayFast.packedGroup 6 0x16d43b88a0b194e27740508570806f184c01b80010bb600bc2eb81310032010401c8769006212e420e85d3082a11d42a6887500020ff417b831f25d500e601780370a02130430980010bae04c4020849107fa0bdc1e780030dd609244fb8e2705a617440b084b707ba4a7a01bc85909ea14e42ed85d7026200bc00c852f00020ff43098037079e1bac24887d7000622441db832109ca21d442b92eb07ba3944186838f0b26036445588a90b12191201bc5db0bae04c402087690b0200f430980010262175c018841d0a9a176c01780190ba622441db83210716139424883fd05ee000c01b838f10ae11e430886190b6a0b3c19b8a0b04b607dc14540378c26000409885d7006210742a684150ba6139424885db0c1a1b047cf80db02d616d200cc8cf00321d6412186cc80030d0c0268b450bae000401c838b0262176c02087690062160401b8b4f038e3c3403080b1271612cc1c28a2904a6089c13740378bb6175c098802f0002009ca8c834300622d2c01b8b5b0d8a16cc01d861310ba18646248e8f0f8d00ee1a181310bae00040188b4b0b661b142ed802f004e54643b4803716b600ec5ac8a5d01fe10342af854d0c4a31d400e81830c3237dc6a08156809b175c1a1803716b600ec5ac8001026203fc2ed840d07d60134309807900821da40188b4b0a9a16bc0438b4f0c4a01dc19c801d1b4a3b12043c3430262175c000803116961da402080792a320134309803716b600ec5ac8a5d0bb6071c2f18087240e286c50c817d1986327422a80fa8163010401885e327ed01860e385e300c101e62eb8001005e04c42ed8027804e020c0c0404d8bae000409885db01960d0c01b8b5b07d601346248896809b04c42eb8001147e00c44b88131068601345a785d90bb6071c17f85d7006e2d6c1f5800100823c3490380db03460cec10a8234809b175c1a1800102621aa40268a3f19da2174018863307aa21a2026c34300f204c201dc0390716175c1a1803716b600bc09885db081a006401d8a19193a02c4a8c804d1892302a026cb5b169e21d4026898119063d248c58334809b0eac02683ac8163175c2ed8131005e02c4000403b8bb6175c098802f00020d0c01d8b550163061c15e403b90b2203c1a185db0bae04c40178039071600645a7861301d638aa00cc8cf294e2244174864a800300e41c585d7068600dc5ad802f0262176c5a980b12a32181481480010c320db4063861300761f1c71692d90b562d3c31881c7119e3c34665889102ee006201dca21143230dc64e803b1a11031e1a180370162000442c836c8003034406f80670bae0d0c01b8b5b01625464814860516a600bc09885db0002031c5ac885910d2184c2d584171c5a05dc20f8b4e81bf175c1a1803716b602c4a8c90290c0a2d4c0988001018e2d6442c88690c2616ac02087731c5a245c5a740d18bae07d409840b186862d4c01c838b005e04c42eb85db05de02c439e87410c3201040c3812f01de108441f81c10a8a019a058c5d7068600dc5ad8039071604c42ed82ef0dbe2d3c5a98c3b018e38ac30980b110d1031e5108a19186e3274685803b865a225a01cc343006e2d6c01c90b9007200ec2eb83430262176c01b80410bba031c62440b7a40e068c0d083cd00ce108c03584b2807300ec1a180b70072217408e8632807302dc01d8343006e2d6c01c8895147e33b442e8867068604c42eb85db0c3218cc6eb8b53019701042ee80c78cca009a01cc03b0e7a0d0c098865b01a2171c42e86190c661d0401c8b52816f00ec06385db016e286464e8a1b19860d0c01b8b5b10b2225c1ec86570939031e01d83431fb20d0c05b8a19193a00dc5ad8b4f1436330c52e887910f6225c44a8f490c560fc433586dc816f00ec2eb8343006e04c442c8869016e031c1ea803110ba0db2063c0b72a3200ec42c85d7068600dc5ac88690b5604c42ed81c7018e0104786885d0c320db43d680311db6481c2978192818f00dc5ad864705d2183c3238d9f1c8e2d141ec83b2816f00ec434811d0163175c2ed82ef02620f543bc811502ce49040f180b7019651d2042c8cd00f7061c047403b8bae0d0c01781310bb6184c01d807b16b202140758e2b10d24b645a785ab0c62071c7868ccb003205dc031841e810b0d0c01d803718920d0c03d8b59007603ac06f834300f62d642ed8a19193a175c01b8b5b007654646058b450c26031c5a785b90162288461b80851e2e040407481410c863cbc30340e990ae03a40334101876e19041af83830862051c171803d0446072a074c5db0686175c09882e901d1037e1a1807b16b200ec06f80eb8686215c31940df8bb6175c098802f068600ec03d8b59018e2d3c30985b91432327401b8b5b2a32302c5a283b701be10bc0588a21186e021442b80e9808200c412a8b5314ae063206fc03716b6224442b835f0c6610d42198f1703820ba406f40c7943232741a1807b16b200dc5ad81310bb6071c46780c7068600ec01b8c488163286464e834300f62d6401b8b5b007604c42ed873d010a16240588b4f038e233c62480c7912e302c1ec8b45076e10d2058d519068600dc5ad8a19193a320c39e8a21186e462c7a48359132a02c45a99029112e0cb415b40b18ed2175a042c34300f62d6401d81310bae176c05881c7119e02141e482e9087502c61a18b4b006e) (ReplayFast.packedGroup 6 0xd6a030cea126ca200c276405b800613543c781cf0f21015e208854f0006135448d891d218e27e44e283ef0f220e1c30e82d0809b0874190403b891217243fd87610a922054a798ebd097a1784021402f86120002013c85b0001008630d84a48033375440582c5233d00062ed85d7026200bc00084d507fa0bdc00c8021083a00ec1c7860d00ae139402d8061082a2174013807b0c320f3c46684470006013467140618002008402b85d309ca00ec1c7860d0bae176c00c82ef07fa00bc0988041004e1de40c380ef00f620fc466852f0a8a111c008889503c2290c19089d926021af40d4842080b7000401080570ba600ec1c7860d00320ff417b802f0262175c2ed8847004e32241e74057803200bc2eb88cb0bb500ee2eb85db00320004017813100760214223403b8bae176c00c8001005e04c401d802700ad00ee00083fd05ee008420e8555123a176c2eb8131005e006401d860d09aa232c1bf84e480770bbc46084790ef202ba01cc29706b236bc49580ec806f0fc43fa82210bd500862eb85db00320bbc00083fd005e04c40138779030e0454047803b01de490441f8c67044a536c46088cd03021514306844700424b5c00881e107020c82010c779025e217403381c10111006600083fd05ee04c42eb8019088e0084186838f006e184c2a7861b007200c402b80032525015e37583ce807706ec07940398032176c2eb8131000200841868037007213941c784470c26186c24883fd09aa03fc206841d0ba6105401d9051062e21ec71d8cc3035226e405d403b935a328c4d88d3d13aa046a01cc38f0082071c2f188c3199600e408f920702ee17a43488543254500e62f181c7199600ec05f40378002008418681310bae176c42e8037038e230c211846705c6099a01bc00100420c341c78019088e139430a81310bae010424883fd05ee13542ed86190f5a02f45188a33152a389c74080370b1200c423383cf07ba0b8c48186e3250e12a40f581f12526110c126855d042a057201bc38f088e139430a85b5013d00860008019088e0ff417b84d50262175c2ed889300061a6c01086190ad216d4018841d006e104401c84e51bbe01360538a3c8073177406780310ed201040e380b71e1900de00081310bae006444980210ad200c420e87690b6a186434d8003088e124402083fd05ee176c02d8201252a015c48e929309ca196c518860f038e178c05886db0a82481c03581368043000434d80030032111c24881310bae01041fe82f70bb604bc3b9885d0c2600847208d250c4a186c51e84e51986071c2f18917006e1504903806726020fdc09c40218ee604bc02083fd004210742e982010a9a071c2f1891700c2332c9038067079e4fa40ba9053026e0c82010c3fd05ee135401885d1079e00e427281c71996008401dc177007500e6375919b0c4a19b43358a311aaa4a4c2918e2707e20a846324037838e0204010c1090111006642c86130bb600bc0108ca9009a224445b860d006e18642eb81310032000424883fd000616d434d805b00ae00e403185d280b712442a7854d00b61074031c031073d013642c80370042176c2eb8131005e00041fe82f700c60134306406380320e3c30581c102ee332c77085ab0ba2036c20e85d30b6a0d32026c613006e18642ed80210002175c098802f0032010424883fd05ee018c321806705d2019401885d1007601340d4841903fa01c432d818880e3175c010864300ce00bc2ed813100820ba401b80650062013420c81eb0c3200041e786e309221f7c1ee85d10c1e00642728057112a33fc51f852f152a26c471387091fbe158408b40658bb6175c01b8131005e00640008491083a174c2a6805680c7183c27286610a9e182c72b81c102ee0f3c6658ee1006216ac06d841d00a2459201bc0010371008642b81310002175c01b8031083a02a42ed802f0032174c01088b70c1a124402bc001018100e630c800109220ff400185b50d36031201bc0370bb6008445b860d0002175c098802f0032139443a804109220ff417b83cf0fbe00e432d86610ba6174442c86130c0649bc27784bf02c212dc00185b525d61cf423a805b24cd00e600085db004222dc30681310bae00e439e87730c320f3c1fe82f700ae10740548c8880af0f3c45b806300821244119840d0b12216401d8427085e01348d1832115920fac2f78a4121763a04110821f042501366339524807717440209259034d00e6000887525d2176c01088b70c1a00041e7806500c6175c098802f003201041fe82f71b5610ac217819b10b209f43094037910a008600085db0bae04c4017801909ca010401b860f0c9a13dc27d861300421da401885810972124c20e85d3082a11d401e8c2d037602d477081a100e210d416683b70c1a0c841f58338804300dc00085db0bae04c40178019092200041e7864d0c2619042a7860f09ae018c27283fd05ee00bc2ed80030fae1bac48e8a0b138a27dc124802125c604d43064021898e000c3c889ad0a9e1354190826304b60b4403680210cc615bc1c386b1072e059201bc8590bb600bc44883b700c6175c09880010922184c01b845900ae186401c83cf07ba1b8c000849107fa0bdc26a80030fae44a494385530aa2153467b82c68073186430980010642176c2eb8131005e00641fe82f70062107420a854d0006)) (q (ReplayFast.packedGroup 6 0x2c5a04cc19b01f501be037808381c23b52037c001081a00e4119806f0d52020c043800f29e203dc78e882900fe0fa4059949f049e1eb463a874b1436288450c8ae90c5e18b467b8e81193a0e6c2c190e30b620bc440c895b134e1f9429a406f8002217c000803902f601bc07b80870212093c50d8a19198627d464e80f2810700e400780b300ef0d3c0bb403980ee00e4041915b03b602463b181190191020e03b9431007200048ad806903b600c4430885f00e234440e68a3c80ef00040df80770072020c00794f101ee0004059872d001a232c009838b263213fc3ea852710f204a46a9819081070004059807700de021c0e080f71e3a1894a78813d146228ac6a08c9d01d20d3c0e54077800206fc01c803b0002003c01c94f107ca04240008f1d091203dc059949f00fa0bbc3b18077089e020c0d080f5032a20540ce8d2f0faa04341c58465275639bc51984c1015901de698865b09121d8c396807701061a1405f818c8107149c26940778e5a020c3fc853f0cde205441f862302ae02d403b407d8002089c03e40398002024418994310072021c42f834916ba2df45bd87410dc60bfc04c40398002217c1a48039010e05bc5be8b7b1bae286464e86ce82df076c8ad8151800200543bc8456807316240348087016600e2034c34902a100e6063866906920d3c5ae8a6516fa2dec5bc87411bae18949e78a1b143201a43358c9d12de00e20a6cb2f166e103c59840918122038407bc34f029902460008091037d02a634080a88123000442f82ef01ee024446b80e129e2077c2a4877902de021c29b85de82f3000498c94e929ae501416588fc82df286c50c8cc3193a21e41c5816e81ef000407b81be82df210c746843281ef0004048885f02de03dca7880871e3a05ce30d88d70026232c39687d5031a355432d83d902e64fea07bc0010b9a071c418823101ee069420593190a8e136c885416f8122000433980f711ae06d40c393fb11964704967808081ef00040bc8230801f003c0004091800205bc07b885f00de177ca788a1b1442286461b8c9d012207061a78b1c81230d3c7a38cc321a22c8452a8b1f012a02420dfc06f1da905be0008087021103de05980f716d210345b387411bae286c67b8cc302dd03de04380f683270004030803107d1024e0498876830b18840e0416f8e5a160c09e887902c62d9c3729043037d05ae64d85828283186c0c940f3827a517c0b5860902ca03cc5414119800215242f1885f00820bac25f84fd0281024e0b7861b0125032600085490ec2178c020801526ea19942418185019204620c2c527264e00f2033c7610a4e1674772815705ce0bb4033803d09fa124a006c013001a535a01dcf8d007606120e7c2d7181e2de20e6ccc30f61072e5948b1d1a9e2c6208bca81022e2e420e4c001117e15243bc85e3002a010441584bf08a20bac35588db1169060634588bf0301070e50d8cc3034507061ce887c837f00bc5b381370751032e0658a68837318bc86741b58ce632da0afc02f2106057c8284085810a2f4a0d6c7d70f3e2554aa78d6d04c906a6371915108d9069e3ad81cc8347303c90a8b8a833f0fe488f419b8cf63f520cbc61b093e21da0c0c549039206040cb92d4832718545c54055838e23042a485e30da6509443780550d1e1aac2f288e08323474c6058b60831b249444a418b91ae50940e38a170309061e0df88d70a9206063468e3282ff08a49ae409d998627d443b878f0c1e02720b6c549051d04ae0958410828747a41118d59047200f40a385f90c0e05b4278814281fb062c2f94027804e03f2005c0270015043e013810e80bb009c02e417d804e05fa0bdc027055505de01387b282eb009c3f0416f804e0aea0b5c027072105a6013851682cf009c1174165804e41520b0c0270ad10576013952082af009c8a34153804e111a0a8c0271705053e0138428829b009c5934145804e2f420a1c0270cb1050601387d08277009c5e4413999c226ec51e912f203d04de3dc8879050a1c1a09ac549002637d411e4133804e50f2098c7f711821b9a097c549221d04ae013830d09ca111c2e9836e8243009c223903d0e15047e316892c822f045c434411d8a9a40e48be8d4c823722fc3fb87610bc615240b7884310761aac14c85f6822f001450d41158ce63e32089c239007a06fc21a410b9be61c1ca9880ec821301bc2bd4057879e0044375805680c7156c2ae83c7078a0bec03182f4820319c41a6404fa00a1adc35c8401009e11f2079c3671d1100e617f86e307da461c7dc8551007103be2a7861106f503b674487d907b2070c62f40eb8a9a32747a4810a81d3550c4e140e180de000206fcd250b3e196c04e40db8a9e3d4a06cc0e10f21018e32f806281a3212c52f8028814b139426a841d0ba609f47068ce31a86029451f8a3d136235044fa8f5d211a25543c7847703ba0b62067c9a902e1032e3008a6c818f0d245b985b916f103162df8ffd29f503065ce8741173d02fe3ea902681771b945c640b7828e1a0c30340b390be0002058c585112d02be2a6810a81531a0c01e40a7aa3e0354149407996f62f2c03c8bc481430ad433f408f9a8e2dd2044cd4716f1021e4308000810b1d045e5407b899e051203cc3e11d1101de0a780b280e3174c1a4828c80d70d148ad849880cb064470e40638cc6) (ReplayFast.packedGroup 6 0x3da02ec763028500960188069004a0e3c04381570e5a017411b9314804b01a4018808702ae21a450d8cc3012604f4012861b015900960188069010e055c4348a1b198604f4307802528be0e2c0498a19193a288474089f519ee00e405d807d011e01e406380d52772042203ec039006201a4043815710d2286464e8a1b13ea0094206807d172e2e340768b9080fb00c40348025010e055c4348a1b14423a04661813d28be058c67b80a300720d8c03e408f82f60314047945902ca1f6476840c7858602a430340bb822a02be307817b02ca037c30440938062076c012803100d2021c0ab8869143633dc0518a211d02330c01c8363081a03e4a2f813d02c601f6316813105020a1490f88391cd22f1203bd19d0f1d009602f808700e200c403481570e5a2ba44348a1b198604f40b18cf70b0600e4079840d06c61d8c07c807d004a18b409882750e22051c06b85270e6606f439a848b136a05aa034c06900e300c476a40698062021c03481db00720e3c01880f302ba0fe406a816b02820424074872d1d8e18f42bd805c80d3017c04380310072103407c80710a6e3e0c396803906c621a45748a1b19ee330c4fa8d39027a18bc3168068804b21a450d8cc30c36009443b40718e5a00e404380f9006201c430d8877146233b4434857b0b7a2ca40b9817680e300c403b8f830e5a021c018949f03d201c443b8a31152a389c676870510d211642d581350af501c601c80f901e600c430786250382235ca6b8673018e04a48bd81c50c0e00f406a84cb029901a6098813704f62f0c5e593f312a900962a7861b00720d8c43484731cf6286c144802509d2024a02fd315006300c4066404b842e0d62018c0b30062038403480c88063017c0708071010e00c4025857880e31e7c02f80870195017e070806901660324043838f01c202bc06d80bb286200c422d85af25b215345748a1b1432328c6618c9d1a7a11548c6805f113e034c01885af0a9a4b6450c8d3d193a227c50d8cc300be2ba4651918d08aa01c4354803906c604c46418281035500c601880e10afd036e07080690c75034e3f380dc819700c403480ff0412045a057c0b3021500c605980e122b600c4065808701c201a408580d310ee28c4334854f073e2a540518a331d02389c31d8071015e1a2c2e68589031207441a48b7b16fa1b8c96e84a925261174181832900121c9c4cc820681a7038430d8668815f01a407080ae819701c43398f8d01c201a41c780af869205d4a184071816601c204ccd0506ba18fc401849b115501c6038808701c201a408580c9013101c605980db01c201a4085807110ee28c467680cb00620f54099407180d203841c785bf010e18240b2874b02ce0f549ea87c7143201c40708c9d1d96116c9e780af01a5059e070915b0062036a099c0c910d1042e034813281b702cc070808701b6021c034838f02d2059c31285b90b0d01a605980688003042c00040ed81da000200cc019000105be32a8000805f00bc0c1416ba33e00020afc20d0001057665f800082af0fa4000414d87ce0002078c0f10001008e017802282834a040004131805e0ea208ccc0d0001043601781f882130c9400040fb87720002079c3b1000103ae1e1800081d30814000408983fe0002034c0e122b602240e480e100d2038401c8089071e224c39680e90fee03ac491808702820c740d1809914561cf48ad807112ba0e242fa81231f5a3982075c3bd01d30224070838f010e036e39685210131034e1f08b728113000442f8088819703848ad408981c202248ad408f829a2cca044c0cd0112032c047809101c21482047c00110c2024407080ff011e21a450d8cf71a7200142bc40cb81960336070806881970004044886100821de404885e30a92005417584bf08a202041e980c71c1e180a063c6730c05023e000886101c20544069408981c250c4000877900820bac07088610072031c05d8521006205fc9ba826f08120e2c9d58a31145601c44d88c9d011e022450680cb01d5031e00080e110c202ec06388691436330c3968dcb095502ee00080e110c215e203ac6090e82057200bc00107620e3c65f83f9233e01d41158325086203340dd8016814705ac54040939946330c0af406f80020bbc1d883f9118210ca01cc06f0072076a041c57b030214da01cc00110be01bc8ad806f00d200e41c78083019218ec25a87ad010e024c5188a2b19da21a406980310cd2153c1e092630dc64c1a04cc0c700b9020e000806f00d200e41c781c90e5a21840e780c7028228c451589b11a8225740418719006201c406d80cb0bea026450580bb29ca15b40518444813300e41c7806f00e2031c256832b1e51020e0378039071e01a439686691f060d2401082ff16b901fe5c78741171901be04180b3000200e41c7800f01ee021c78e861b0a9e20a4a4f806f00fe31d43d6887707d228c47c18f9680df00e42538001001e527c01c838f01ee021c78e861b0af631d403f88c105de1cb409e805d14621cf43a089b103d2414409887f7016a055c79583e680bb070c434403980de456c03781db0002217c043806f0072017404c80c98ab218ea04cc06f01a601a4a188313007218ec25a8869279e1eb450d8a21143233dc6618e81193a05ac284834907822dd404c8b7280bb00c4037803906920172056cb3106c2))) (q (q (ReplayFast.packedGroup 6 0x17f404584c7078e264c2cd847b0fda08843954033804a00c401c83cf0c2a21dc51989f905c228ac4ae89750dd60c8411f85cf07260f6c8aa8371025a096c131826100c5005605980250012005402a84a703a50056018802500120e3c2728615002a174c20e8555074a0f3c375803309d61d0c01b815f02ba0f5c28181231bde13346944037806200941c784e50c2a10742aa8003047e247480989c503e607b4694806d001500ce01280150ba600241c7841d0aaa0f3c375806f02de003c0a44015806a0022008c025006210443128dcb1aaa28cc1ec89f914cd0026059802500620c341d28057083a005433880090822186c02f4009804a00c401c8057083a0c3400a86710aaa00cc1b1800909320f3c1d286e30abe000c008805f19c23224310861f147e28f454a8cc313ea46f402287910f1e014c4a6895903ba131c4c7813908c21d0c086870a802b00940188057083a00cc1b1800909320f3c1d286e3061a021c20880030022005427587432942086408f803700be04f433d867914620d6c71380750b16378a01bc031007218bc03c82f912b200dc09c4015804a0f3c18683a50012015c043849900060044034841d08221534371801507ae14dc4048d4300ea01c41ad4075804a00c4208854d1a86000c1d286e3133a01d403c813d146228cc4d889f900ee37da03cc031007218b431782f080eb00c4012800309320e9437191bd074228cc515810f13f2327413c878f19c2509c090407180620a8c1f180a900e1005601283cf010e000c02b83a5061a0044034816d0bc61a0400a4069804a1074208854d0dc6105405240578012076c012800909320f3c1d2830d00d200c401c802500ae03fc00483cf074a1b8c18680870822161403a8151000a0efa03ac02500620f3c3398003002201c6640809d147901a627580111c31015e012803109ca00241868585010e104431280030022355201bc67b0cf20d6a00ac5490ef2005402084bf08a20f4c615860280670094004849906420094018830d0006004453b4009804a0e9418683cf001200dc46b805700d213ac3a18087082200cc20e8671002201c41eb8e5d1d26381a038c02509d603cc0e3843507b2025c72e4033804a0024043803700ae01a41868025006200e4208854f079e0e94275874301e60d8c3718549030e062c2e480430006004472e8cbd13d20c0467b89f520ba362c3c8845908ba12dc014848512ae00cc01e4069804a03cc46b830d145a35d400883d707b208e404384110c9e1074338830f1139015e0128009061a0c84043807109d601a420e8671004a00e401883cf074a1d0c208854f0c361b8c186800300ae00442718307060a2774515905d1b1606142db4069804a01c42758069006d01c60128009010e104401b83cf061a01d420e867100e101d6012841111ae0c34038865b0026232c9fd84ff02f101c6012854f074a1b8c1ef804c80bf0094018830d002238ba004c025006200e41e783a50dc60c3401b80870822017c001801100e213ac3a18e5d13d230dc67b89f51f7229046a48d8b0f1e1e440f6845d04b200240b589a307b2509c44e407181e6235c17794d7145a35d48bd81c5047202a43bc88cb1b0a029c30186350299017e0128087082200dc1e783a50dc60c3411f805f09d61d0c038841d0a9a004465e4071804a01a61a5819907ad017e012830d06420fac11f808708220f3c1d286e30466000c008805f083a0b4c2a689f7147e173c06c90c70f1e277412d826304c219e426f8949133a04348ce870a80bf00dc33988d700264fec31a8178806f0094018830d09ca00dc04384110c4a0de4079802500620f3c0018011027a320451983d913f207bc1c04037804a00c401c84e5079e0e94371830d101e0c8411f8087082200dc2758743043601a451f8a3d0b1e389c48e8cc31b721c9c2a8805f0fe6125a01bc025006200e427284110c4a0e9400783d70af600dc0388a3f147a290c4d88cc313b206e46e594df2182014c37e89ab0aea041c0b84071804a00c431283eb074a3d1c04a88970fea1c7c1a883551356017c5188a35136225c44ec8daf020604142ba845f02e1017e0128031074a537c02f4037804a00c401c8625074a1b8c01b811f00d228fc51e8a431c4e247466189d900be204c24a902b06a901a6018802500720e94371811f006e0fac7a3809511320d541a8899900be28c4713891d0a461124686405f804a00c401c83a5037243041724039804a1352018c153004b0094018817c804b01c4059807500be021c03c80690072009439e803101e605741fc823701aa28740b58141096606f203ac0b300be01d403cc0c9004901d602f8025010e12ec018806902ae1cf401c80f3049e286c50c8cc313ea327409e860f0c3602bc05b80c701aa050406b848300f6082a02fc0b300d200c401c805f10e2076a02fc05f007201a404380f901e600c400680750c3604f451594f101de070203ac03900d2113c8f48239007a051c08c4069816601a401292f3073e00e4037802525e60e7c177803901e601e4043807f0e7a1cb403e80c100ea235c7728d750faa0f6411c852b0a4a021402481b11aa90216042802480fb0094979803901e60e7c03a88d71aea193c11c4075804a01e4043807f006201d42bd813d198a177a03cc02502761d040a240698a4200960598031004a) (ReplayFast.packedGroup 6 0xe942da80170642000424c8585016235546ad8a3f147a137454a8cc313ea46f4a2f8c5f07160e8c12c82f900a610244ac898f0546099400380e703aa1c2c2b184608003009400280310006002400b83210b6a0e94186840d010e104400784eb04a2047c00081f3002228cc51589f9193a03b2008c025000a00c401c83a51ace517c3178130801f000c0128005002e0c84079830d0d3616d4043801109ca002c00280f3001e03a404481e50102035c03d848300320902007c00b001e1da407981e7021202a406a85f90232026c2678238802f00c401c80030012009400285b5074a0c3434d8fe507d628f48508d551ab6330c4fa84dd28be430462f839d05ca098c24a80870821004e38c800b8166001401c8025006200240058499079e0e940b0839f0f5a1b8c1c7801306c6021c208861b0042486c43b8303060211745188a330836389c74089f912b21f5c23881ac802b00c430d854f01fa415a009c005004a00c4004803902c20e3c1d287ad073e002c24c83cf064208fc236839307b645540d48a31146628ac1398a951c4e3a044ba8c6b09520dc40ea83c4801702cc0188025000a0f3c061800b071e0e7c00a841d0aaa005c00984ea802f002401287d70dd646646dc823f13d20fe40b589f503dd004e012800b079e1bac00a800d118608cc00980f322f60daa009c005004a00c4004800b071e005420e8555073e0e941e787d70dd6030c190823f0b9e247406c9013145627dc131825b030a09242618022801b009420e83a5071e1394009800d001e0f5a00ac00500620024012801709d616241cf83a5079e1f5c37580c300160e3c6dc801513d2067c67b8cc313ea0c846a48185297607b42ae805a802f00240028025006208cc2c4839f074a0f3c3eb86eb0186002c1c78015033e0c8411f8017082205642a789e90b9e036480991291ada28ac12d845f030a008a00bc8c312e500560128039006200242728615005a3b64138921b0a6214cc103843f1285004e0048031004a001420e83a50f5a0e3c2728615001a027c1eb8017047d00360048031017a3c2c107400b800a00940598160801300140128490800b02cc0024003804a000a002c031004a021c20880130a9e003424c800b000a0d1c00f4005804a00c401c801b001a1264009808708220c342c28009083a458c2518a3d01c60012004c031004a00342c2830d010e1044009861b0012005405f8d548037002c043800902ae046c0128031010e00340098411061a161400d841d0e5a012200dc08700120ef40ab400b8062009401c800d0932021c20880130c36002438c84e5000616d443b8de9146228ac1868d4112ba007400d841d0ba6027c00583570296423200dc00d00350076043801d0829003601280090066003418687f70c79003601280390062004c017841d0ce200d401980870822186c2a783a5001216d401383d70292381c0718d6901e626e4080800d194625fc7dc804320a203442fa806702aa24d40464027806200942da80330a9200243b08013005e1074338803511ae021c208861b0da6178c01384db023a365411f85d501e6044a01ac0250066235c04384110026153c00485ab02ae071c8ee8761284a046c013865b061a16d46ca859d025e06943ea843501e60132019c031004a005404384110026002401988710b6a08fc0104033804a00c40178087082a174c272841d002a103420880130c36153c1d2880f061a0124028933100ca0fc470389d5147a013a017c009007600c401284e5002a021c20880130c36153c1d280350b6a0c3496680210cc206bc515830306021a843f887ef193a131c7a485ba803b00940438411024a0022009c01d0026076a00ec01d00260024048806a80570094018801f8b6a0c8411f915104b90076018802509ca021c1c7801309321044312813d1456327451a89d9003a006e00d81da803b00c4012841109ca1894186841d0ba604ac20a841280370ef40044013804a00741eb813f003600240068013119603ac2938d950251007600d8549284a1b4c26d80a8803700940188039010e10442728625071e103418683a500360f5c2bd801d083a174c7038d41005d007601283a500360f5c09f8031004a0e3c1868087082213943128009027a28ac64e84890ec201741908c0b0faa1cca00dc025007200c40048761010e10442728625071e103418680ff001e00ac20e85d3082a1534017801d1a8237b42c880b508ea006c07981090e72078c1e8401b804a00c42a68625064208fc6a79173147900560128058801302cc004801b002a01ac0e481da803702cc0188025007200241c784e50c2a0f3c3758003101e0e9443b8a31146628d44d889f913b20b8404384110a9e006c20e84150d8e4a2400f81b68037009401880390066002400183cf074a139400a808708220e3c2a7861510ee28cc4fc82e11462389c54a8a2b0932203c2c480370cc6006c27587431a92553c0258d8a8067009401880390012000c1e783a509ca00540438411071e153c30a8877146a276451889b109321bac40783d7010606cc023801f019d006e012800900060f3c2728015010e10443bc880f071e12642c480370cb600cc0ad85d10082062400d808924a6095c078882d1866425a01bc03100721bac01083030602153c30a8877146627e41708a3513b228ac4ae8a311c4e)) (q (ReplayFast.packedGroup 4 0x39409380b90155001e018800f0012000c0038039004a0e9404384110c3604f45188a95243e00545198e811cd209fc4fc8c5f054a16d490d845d1db2138451b8a2b0a9e162419084e30a12098c00b85350142269c0c7823f0ac9005e01880390012003c331858c802b00240028003006200940078039002616d41d287d50fb61f7404384110a9e186c09e8a3114562a544d88d4112ba005c39e82510036107404f823f06020c0c00c801d08ba00fc01480150b75007601880250006003c005800508220e9430d854f0b6a1c2c857857303d6055c05a80410212094c12b80fb04520bca00dc7150015005e004800300620094007803900260e9404384110b6a186c90d845d027a28c454a921f145625746a0854f0fba1f6c01081d7002e107410b8303007e0d6400ac4d90f16005200bc00f00620014000800b004a000c04384110b6a00843ea8017013200640a7868b1f190066000800f000600c42a7815d07f2048c457865b032d005e012823e802300ac24c400f871e0002003c8930003001400580250012000c018830d0d3600040d784e5010e1044100841d034e00140128009000600c401c830d00021a6c0438411031a19d430d8d5507e219dc1ac9215146627e41d285b523fa044401040018166009400280310072000c004830d0d36) (q (ReplayFast.packedGroup 3 0x3cfa005c00f006200240128039000e10742aa80150b6a0e9404384110c3604f490d8a31146628ac54a8e8113f2487c7348c5f03aa00441b18c29042e255a000c025000200340054011801e0094003841d0aaa004401280010016001c006c5b5046e0032003c005004a000400780310016002400a83a50912001c128801b00c21e840c988011006104424d803d0a9e186c2d4813d1d5203d451984591cde27e426091fc800f000c0188009004a00e400780150b6a0e9404384110a9e186c09e8ed9243628c451984e108ba2a5474089f9243e39a462f91fd054a09fc00381d5098a0d8c132895912ae00a403982f90836) (ReplayFast.packedGroup 2 0x16600140188025002600e40048003001e001c20e80150b6a0e94005873d04a2021c208861b004204f411f82ff06020c0c5188a3300022a544d88d411d0227e400e8c5f23fa117422f84c51ec200a44ab89a91852206c29a865d0b5a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476674 : (runProg 6 (evenMask 217) (s2476674,get4 s2476674 0) p2476674).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h53 h58 h59 h61 h64 h91 h100 h122
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u36 := (R u100 Z1799 100)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476674 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z2849,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z875,Z3826,Z875,Z875⟩,Z1576,Z2317⟩,⟨⟨(R u71 Z311 71),(R (R Z3184 u58 58) u64 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1071 6),Z3931,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1774 100),Z2409⟩,⟨⟨Z528,Z3372,Z528,Z528⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4008,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1952,Z2557⟩,⟨⟨(R u7 Z691 7),Z3602,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4099,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2161,(R u53 Z2703 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2886,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u27 Z916 27),Z3862,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1617,Z2339⟩,⟨⟨(R u1 Z377 1),Z3246,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1105,Z3948,Z1105,Z1105⟩,(R u100 Z1834 100),Z2430⟩,⟨⟨(R Z579 u92 92),Z3412,(R Z579 u92 92),(R Z579 u92 92)⟩,⟨(R u122 Z1314 122),Z4026,(R u122 Z1314 122),(R u122 Z1314 122)⟩,(R u71 Z1997 71),(R Z2615 u59 59)⟩,⟨⟨(R u71 Z729 71),Z3668,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1496,Z4128,Z1496,Z1496⟩,(R (R Z2217 u105 105) u123 123),(R u53 Z2757 53)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z2909,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z981,Z3884,Z981,Z981⟩,(R u1 Z1647 1),Z2363⟩,⟨⟨Z440,Z3299,Z440,Z440⟩,⟨(R u71 Z1148 71),Z3968,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1852,Z2463⟩,⟨⟨Z616,Z3472,Z616,Z616⟩,⟨(R u28 (R u27 Z1378 27) 28),Z4046,(R u28 (R u27 Z1378 27) 28),(R u28 (R u27 Z1378 27) 28)⟩,Z2045,Z2649⟩,⟨⟨Z777,Z3733,Z777,Z777⟩,⟨Z1517,Z4146,Z1517,Z1517⟩,Z2250,Z2793⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u122 (R u121 Z2982 121) 122),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u53 Z1019 53),Z3911,(R u53 Z1019 53),(R u53 Z1019 53)⟩,(R Z1715 u36 36),Z2385⟩,⟨⟨Z481,Z3315,Z481,Z481⟩,⟨Z1193,Z3988,Z1193,Z1193⟩,(R u6 Z1918 6),Z2487⟩,⟨⟨(R u6 Z651 6),Z3546,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u28 Z1395 28),Z4080,(R u28 Z1395 28),(R u28 Z1395 28)⟩,Z2119,(R u100 Z2679 100)⟩,⟨⟨Z814,Z3778,Z814,Z814⟩,(R u27 Z1541 27),(R u100 Z2266 100),Z2812⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2855 u117 117),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z886,Z3830,Z886,Z886⟩,(R Z1585 u91 91),(R Z2326 u125 125)⟩,⟨⟨Z315,(R u122 Z3201 122),Z315,Z315⟩,⟨(R u6 Z1077 6),Z3935,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1780 100),Z2413⟩,⟨⟨Z549,Z3378,Z549,Z549⟩,⟨Z1269,Z4012,Z1269,Z1269⟩,(R u7 Z1967 7),(R Z2565 u58 58)⟩,⟨⟨(R u7 Z700 7),Z3633,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4114,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2170,(R u53 Z2710 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2892,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z931,Z3868,Z931,Z931⟩,Z1627,Z2343⟩,⟨⟨(R u1 Z386 1),(R (R Z3259 u123 123) u125 125),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1118 7),Z3954,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1838 100),Z2435⟩,⟨⟨Z586,Z3424,Z586,Z586⟩,⟨(R u28 (R u27 Z1324 27) 28),Z4031,(R u28 (R u27 Z1324 27) 28),(R u28 (R u27 Z1324 27) 28)⟩,(R u71 Z2003 71),(R Z2619 u59 59)⟩,⟨⟨Z739,Z3691,Z739,Z739⟩,⟨Z1502,Z4132,Z1502,Z1502⟩,(R (R Z2222 u105 105) u123 123),(R u53 Z2761 53)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u57 Z2927 57),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z993,Z3896,Z993,Z993⟩,(R u1 Z1655 1),Z2369⟩,⟨⟨Z450,Z3303,Z450,Z450⟩,⟨(R u71 Z1155 71),Z3974,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1874 u5 5),Z2470⟩,⟨⟨Z625,Z3489,Z625,Z625⟩,⟨(R u28 (R u27 Z1382 27) 28),Z4052,(R u28 (R u27 Z1382 27) 28),(R u28 (R u27 Z1382 27) 28)⟩,(R u100 Z2054 100),Z2656⟩,⟨⟨Z786,Z3742,Z786,Z786⟩,⟨Z1522,Z4151,Z1522,Z1522⟩,(R u100 Z2254 100),(R Z2800 u117 117)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R Z3073 u58 58) u59 59) u64 64),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1032,Z3917,Z1032,Z1032⟩,(R u100 Z1722 100),Z2389⟩,⟨⟨(R u27 Z490 27),Z3319,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1200,Z3994,Z1200,Z1200⟩,(R u6 Z1924 6),(R u57 Z2497 57)⟩,⟨⟨(R u70 Z664 70),Z3563,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1433,Z4084,Z1433,Z1433⟩,Z2128,(R u100 Z2683 100)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3786,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u27 Z1546 27),Z2276,(R u53 Z2817 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2860,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z896,Z3839,Z896,Z896⟩,Z1589,Z2330⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3208 u125 125),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1091 70),Z3940,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1798,Z2418⟩,⟨⟨Z562,Z3385,Z562,Z562⟩,⟨Z1275,Z4016,Z1275,Z1275⟩,(R u7 Z1974 7),(R u122 Z2581 122)⟩,⟨⟨(R u7 Z706 7),Z3642,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1484,Z4119,Z1484,Z1484⟩,(R Z2191 u59 59),(R (R u53 Z2722 53) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2897,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z950 u91 91),Z3876,(R Z950 u91 91),(R Z950 u91 91)⟩,(R Z1634 u92 92),Z2351⟩,⟨⟨(R u65 Z405 65),Z3291,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1126 7),Z3960,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1844 100),Z2442⟩,⟨⟨Z596,Z3441,Z596,Z596⟩,⟨(R u28 (R u27 Z1330 27) 28),Z4037,(R u28 (R u27 Z1330 27) 28),(R u28 (R u27 Z1330 27) 28)⟩,Z2019,Z2639⟩,⟨⟨Z755,Z3710,Z755,Z755⟩,⟨Z1508,Z4137,Z1508,Z1508⟩,Z2227,Z2766⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u122 (R u121 Z2974 121) 122),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1000,Z3901,Z1000,Z1000⟩,(R u65 Z1670 65),Z2377⟩,⟨⟨Z463,Z3307,Z463,Z463⟩,⟨Z1170,Z3978,Z1170,Z1170⟩,(R (R Z1901 u69 69) u117 117),Z2476⟩,⟨⟨Z633,Z3500,Z633,Z633⟩,⟨(R u28 Z1386 28),Z4056,(R u28 Z1386 28),(R u28 Z1386 28)⟩,(R u57 Z2072 57),Z2665⟩,⟨⟨Z792,Z3757,Z792,Z792⟩,⟨Z1529,Z4156,Z1529,Z1529⟩,(R u100 Z2258 100),(R Z2804 u117 117)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3095,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R (R Z1054 u69 69) u117 117),Z3921,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,(R u100 Z1733 100),Z2394⟩,⟨⟨Z504,Z3325,Z504,Z504⟩,⟨Z1212,Z3998,Z1212,Z1212⟩,(R u70 Z1940 70),(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨(R u70 Z673 70),Z3575,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1450 u61 61),Z4089,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R Z2141 u58 58),Z2688⟩,⟨⟨Z854,Z3795,Z854,Z854⟩,(R u27 Z1552 27),Z2285,(R u53 Z2821 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2881 u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z905,Z3858,Z905,Z905⟩,(R u28 Z1598 28),Z2334⟩,⟨⟨Z368,(R (R (R Z3234 u59 59) u61 61) u64 64),Z368,Z368⟩,⟨(R u70 Z1099 70),Z3944,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1830 100),Z2422⟩,⟨⟨Z575,Z3401,Z575,Z575⟩,⟨(R u28 Z1283 28),Z4022,(R u28 Z1283 28),(R u28 Z1283 28)⟩,(R u71 Z1988 71),Z2594⟩,⟨⟨(R u71 Z721 71),Z3651,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1488,Z4123,Z1488,Z1488⟩,(R Z2195 u59 59),(R (R u53 Z2726 53) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2905,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z956 28),Z3880,(R u28 Z956 28),(R u28 Z956 28)⟩,(R Z1638 u92 92),Z2359⟩,⟨⟨Z428,Z3295,Z428,Z428⟩,⟨(R u71 Z1139 71),Z3964,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1848 100),(R Z2458 u64 64)⟩,⟨⟨Z609,Z3451,Z609,Z609⟩,⟨(R u27 Z1339 27),Z4041,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u100 Z2038 100),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z766,Z3718,Z766,Z766⟩,⟨Z1512,Z4141,Z1512,Z1512⟩,Z2235,Z2771⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u122 (R u121 Z2978 121) 122),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1004,Z3905,Z1004,Z1004⟩,Z1693,Z2381⟩,⟨⟨Z473,Z3311,Z473,Z473⟩,⟨Z1181,Z3982,Z1181,Z1181⟩,(R u6 Z1909 6),Z2483⟩,⟨⟨(R u6 Z642 6),Z3524,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u28 Z1390 28),Z4061,(R u28 Z1390 28),(R u28 Z1390 28)⟩,(R u57 Z2080 57),Z2675⟩,⟨⟨(R u1 Z802 1),Z3762,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1534,Z4164,Z1534,Z1534⟩,Z2262,(R u53 Z2808 53)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1063 6),Z3925,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1763,Z2399⟩,⟨⟨(R Z524 u91 91),Z3333,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u57 Z1223 57),Z4002,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1947 70),Z2548⟩,⟨⟨(R u70 Z679 70),Z3593,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1457,Z4094,Z1457,Z1457⟩,(R u122 Z2155 122),(R u100 Z2692 100)⟩,⟨⟨Z866,Z3806,Z866,Z866⟩,Z1564,(R Z2301 u61 61),Z2838⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2850,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z876,Z3827,Z876,Z876⟩,(R Z1581 u91 91),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u71 Z312 71),(R u122 Z3195 122),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1073 6),Z3932,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1775 100),Z2410⟩,⟨⟨(R u28 Z530 28),Z3373,(R u28 Z530 28),(R u28 Z530 28)⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4009,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1958,Z2560⟩,⟨⟨(R u7 Z694 7),Z3613,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4100,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R u122 Z2162 122),(R u53 Z2704 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2887,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z921,Z3863,Z921,Z921⟩,Z1621,Z2340⟩,⟨⟨(R u1 Z379 1),Z3247,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1110,Z3951,Z1110,Z1110⟩,(R u100 Z1835 100),Z2432⟩,⟨⟨Z580,Z3413,Z580,Z580⟩,⟨(R u122 Z1315 122),Z4028,(R u122 Z1315 122),(R u122 Z1315 122)⟩,(R u71 Z1999 71),(R Z2616 u59 59)⟩,⟨⟨(R u71 Z730 71),Z3670,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1497,Z4129,Z1497,Z1497⟩,(R (R Z2219 u105 105) u123 123),(R u53 Z2758 53)⟩⟩,⟨⟨⟨Z188,Z2910,Z188,Z188⟩,⟨Z983,Z3885,Z983,Z983⟩,(R u1 Z1649 1),Z2365⟩,⟨⟨Z442,Z3300,Z442,Z442⟩,⟨(R u71 Z1150 71),Z3971,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u53 Z1860 53),Z2464⟩,⟨⟨Z618,Z3475,Z618,Z618⟩,⟨(R u28 (R u27 Z1379 27) 28),Z4047,(R u28 (R u27 Z1379 27) 28),(R u28 (R u27 Z1379 27) 28)⟩,(R u100 Z2048 100),Z2651⟩,⟨⟨Z778,Z3735,Z778,Z778⟩,⟨Z1518,Z4147,Z1518,Z1518⟩,(R u100 Z2251 100),Z2794⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u122 Z2998 122),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u53 Z1022 53),Z3912,(R u53 Z1022 53),(R u53 Z1022 53)⟩,(R Z1716 u36 36),Z2386⟩,⟨⟨(R u27 Z484 27),Z3316,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1194,Z3989,Z1194,Z1194⟩,(R u6 Z1920 6),(R u57 Z2490 57)⟩,⟨⟨(R u6 Z653 6),Z3547,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1428,Z4081,Z1428,Z1428⟩,Z2122,Z2680⟩,⟨⟨(R u65 Z821 65),Z3780,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1543,(R u100 Z2267 100),Z2813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2856 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z892,Z3833,Z892,Z892⟩,(R Z1586 u91 91),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u122 Z3202 122),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1079,Z3936,Z1079,Z1079⟩,Z1784,Z2414⟩,⟨⟨Z554,Z3380,Z554,Z554⟩,⟨(R u28 Z1270 28),Z4013,(R u28 Z1270 28),(R u28 Z1270 28)⟩,(R u7 Z1968 7),(R Z2566 u58 58)⟩,⟨⟨(R u7 Z701 7),Z3635,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1481,Z4115,Z1481,Z1481⟩,Z2175,(R u53 Z2712 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2893,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z937,Z3873,Z937,Z937⟩,Z1628,Z2345⟩,⟨⟨Z391,(R (R Z3260 u123 123) u125 125),Z391,Z391⟩,⟨(R u7 Z1120 7),Z3957,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1839 100),Z2437⟩,⟨⟨Z587,Z3425,Z587,Z587⟩,⟨(R u28 (R u27 Z1325 27) 28),Z4032,(R u28 (R u27 Z1325 27) 28),(R u28 (R u27 Z1325 27) 28)⟩,(R u71 Z2004 71),(R Z2620 u59 59)⟩,⟨⟨Z746,Z3696,Z746,Z746⟩,⟨Z1503,Z4133,Z1503,Z1503⟩,Z2223,(R u53 Z2762 53)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u57 Z2928 57),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z996,Z3897,Z996,Z996⟩,(R u1 Z1656 1),Z2371⟩,⟨⟨Z451,Z3304,Z451,Z451⟩,⟨(R u71 Z1156 71),Z3975,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1880,Z2472⟩,⟨⟨(R Z627 u69 69),Z3491,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u28 (R u27 Z1383 27) 28),Z4053,(R u28 (R u27 Z1383 27) 28),(R u28 (R u27 Z1383 27) 28)⟩,Z2061,Z2658⟩,⟨⟨Z787,Z3746,Z787,Z787⟩,⟨Z1523,Z4152,Z1523,Z1523⟩,Z2255,(R Z2801 u117 117)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u122 Z3089 122),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1035,Z3918,Z1035,Z1035⟩,Z1725,Z2390⟩,⟨⟨(R u27 Z493 27),Z3320,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1202,Z3995,Z1202,Z1202⟩,(R u6 Z1925 6),(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨(R u70 Z667 70),Z3564,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1434,Z4086,Z1434,Z1434⟩,Z2135,(R u100 Z2685 100)⟩,⟨⟨Z845,Z3787,Z845,Z845⟩,(R u27 Z1547 27),Z2278,(R u53 Z2818 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2865,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z897,Z3840,Z897,Z897⟩,Z1590,Z2331⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3211,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1093 70),Z3941,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1827 100),Z2419⟩,⟨⟨Z564,Z3386,Z564,Z564⟩,⟨Z1277,Z4018,Z1277,Z1277⟩,(R u7 Z1976 7),Z2583⟩,⟨⟨(R u71 Z714 71),Z3644,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1485,Z4120,Z1485,Z1485⟩,Z2192,(R u53 Z2723 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2901,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z951,Z3877,Z951,Z951⟩,(R Z1635 u92 92),Z2356⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3292,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1127 7),Z3961,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1845 100),Z2444⟩,⟨⟨Z599,Z3443,Z599,Z599⟩,⟨(R u27 Z1333 27),Z4038,(R u27 Z1333 27),(R u27 Z1333 27)⟩,Z2025,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z758,Z3712,Z758,Z758⟩,⟨Z1509,Z4138,Z1509,Z1509⟩,Z2229,Z2767⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u122 (R u121 Z2975 121) 122),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1001 u92 92),Z3902,(R Z1001 u92 92),(R Z1001 u92 92)⟩,(R u65 Z1673 65),Z2378⟩,⟨⟨Z468,Z3308,Z468,Z468⟩,⟨Z1172,Z3979,Z1172,Z1172⟩,(R (R Z1902 u69 69) u117 117),Z2477⟩,⟨⟨(R u6 Z635 6),Z3517,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u28 Z1387 28),Z4057,(R u28 Z1387 28),(R u28 Z1387 28)⟩,(R u57 Z2074 57),(R Z2670 u36 36)⟩,⟨⟨(R u1 Z795 1),Z3758,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1530,Z4157,Z1530,Z1530⟩,Z2259,Z2805⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3103 u92 92) u123 123),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R (R Z1056 u69 69) u117 117),Z3922,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,Z1744,Z2395⟩,⟨⟨Z507,Z3327,Z507,Z507⟩,⟨Z1213,Z3999,Z1213,Z1213⟩,(R u70 Z1941 70),(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨(R u70 Z674 70),Z3579,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1451 u61 61),Z4091,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R Z2142 u58 58),(R u100 Z2689 100)⟩,⟨⟨Z858,Z3801,Z858,Z858⟩,(R u27 Z1553 27),(R Z2297 u61 61),Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z2883 u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z907 27),Z3859,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u28 Z1599 28),Z2335⟩,⟨⟨(R u1 Z370 1),(R (R Z3236 u59 59) u64 64),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1100 70),Z3945,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1831 100),Z2424⟩,⟨⟨(R Z576 u92 92),Z3405,(R Z576 u92 92),(R Z576 u92 92)⟩,⟨(R Z1294 u58 58),Z4023,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1991 71),Z2595⟩,⟨⟨(R u71 Z723 71),Z3661,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1490,Z4124,Z1490,Z1490⟩,(R Z2196 u59 59),Z2753⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2906,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z962 28),Z3881,(R u28 Z962 28),(R u28 Z962 28)⟩,(R Z1639 u92 92),Z2360⟩,⟨⟨Z431,Z3296,Z431,Z431⟩,⟨(R u71 Z1142 71),Z3965,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1849 100),(R Z2459 u64 64)⟩,⟨⟨Z610,Z3456,Z610,Z610⟩,⟨(R (R u27 Z1348 27) u59 59),Z4042,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,Z2039,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z771,Z3719,Z771,Z771⟩,⟨Z1513,Z4143,Z1513,Z1513⟩,Z2236,Z2790⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u122 (R u121 Z2979 121) 122),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u53 Z1013 53),Z3906,(R u53 Z1013 53),(R u53 Z1013 53)⟩,Z1698,Z2382⟩,⟨⟨Z474,Z3312,Z474,Z474⟩,⟨Z1184,Z3983,Z1184,Z1184⟩,(R u6 Z1912 6),Z2484⟩,⟨⟨(R u6 Z644 6),Z3525,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u28 Z1391 28),Z4062,(R u28 Z1391 28),(R u28 Z1391 28)⟩,(R u57 Z2081 57),(R u100 Z2676 100)⟩,⟨⟨(R u1 Z804 1),Z3763,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R u27 Z1535 27),Z4165,(R u27 Z1535 27),(R u27 Z1535 27)⟩,(R u100 Z2263 100),(R u53 Z2809 53)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1065 6),Z3926,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1768 u36 36),Z2401⟩,⟨⟨(R Z525 u91 91),Z3335,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u57 Z1225 57),Z4003,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1949 70),Z2551⟩,⟨⟨Z682,Z3594,Z682,Z682⟩,⟨Z1462,Z4095,Z1462,Z1462⟩,(R u122 Z2157 122),(R u100 Z2693 100)⟩,⟨⟨Z868,Z3808,Z868,Z868⟩,Z1569,(R Z2302 u61 61),Z2839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z2853 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,Z3828,Z882,Z882⟩,(R Z1582 u91 91),(R Z2324 u105 105)⟩,⟨⟨(R u71 Z313 71),(R u122 Z3196 122),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1074 6),Z3933,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1777 100),Z2411⟩,⟨⟨(R u28 Z533 28),Z3375,(R u28 Z533 28),(R u28 Z533 28)⟩,⟨(R u57 Z1234 57),Z4010,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1962 7),(R Z2562 u58 58)⟩,⟨⟨(R u7 Z695 7),Z3620,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1478 u125 125),Z4101,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u122 Z2163 122),(R u53 Z2706 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2888,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z925,Z3864,Z925,Z925⟩,Z1622,Z2341⟩,⟨⟨(R u1 Z382 1),Z3257,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1113 7),Z3952,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1836 100),Z2433⟩,⟨⟨Z583,Z3415,Z583,Z583⟩,⟨(R (R Z1316 u89 89) u92 92),Z4029,(R (R Z1316 u89 89) u92 92),(R (R Z1316 u89 89) u92 92)⟩,(R u71 Z2000 71),Z2617⟩,⟨⟨(R u71 Z732 71),Z3689,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1499,Z4130,Z1499,Z1499⟩,(R (R Z2220 u105 105) u123 123),(R u53 Z2759 53)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2911,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z984,Z3886,Z984,Z984⟩,(R u1 Z1650 1),Z2366⟩,⟨⟨Z443,Z3301,Z443,Z443⟩,⟨(R u71 Z1152 71),Z3972,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u53 Z1866 53),Z2465⟩,⟨⟨Z619,Z3486,Z619,Z619⟩,⟨(R u28 (R u27 Z1380 27) 28),Z4049,(R u28 (R u27 Z1380 27) 28),(R u28 (R u27 Z1380 27) 28)⟩,(R u100 Z2049 100),Z2652⟩,⟨⟨Z781,Z3737,Z781,Z781⟩,⟨Z1519,Z4149,Z1519,Z1519⟩,Z2252,Z2796⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3052,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1025 u5 5),Z3913,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u100 Z1720 100),Z2387⟩,⟨⟨(R u27 Z486 27),Z3317,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨Z1196,Z3990,Z1196,Z1196⟩,(R u6 Z1921 6),(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨Z656,Z3550,Z656,Z656⟩,⟨Z1429,Z4082,Z1429,Z1429⟩,Z2124,(R u100 Z2681 100)⟩,⟨⟨(R u65 Z824 65),Z3782,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1544,Z2268,Z2814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2858 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z894,Z3835,Z894,Z894⟩,Z1587,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u122 Z3203 122),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1086 70),Z3937,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1786,Z2415⟩,⟨⟨Z557,Z3382,Z557,Z557⟩,⟨(R u28 Z1271 28),Z4014,(R u28 Z1271 28),(R u28 Z1271 28)⟩,(R u7 Z1971 7),(R Z2567 u58 58)⟩,⟨⟨(R u7 Z703 7),Z3639,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1482,Z4116,Z1482,Z1482⟩,Z2181,(R u53 Z2713 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2894,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z945 u91 91),Z3874,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1629,Z2346⟩,⟨⟨(R u65 Z396 65),(R Z3261 u125 125),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1122 7),Z3958,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1841 100),Z2439⟩,⟨⟨Z590,Z3432,Z590,Z590⟩,⟨(R u28 (R u27 Z1327 27) 28),Z4034,(R u28 (R u27 Z1327 27) 28),(R u28 (R u27 Z1327 27) 28)⟩,Z2005,Z2626⟩,⟨⟨Z749,Z3707,Z749,Z749⟩,⟨Z1504,Z4134,Z1504,Z1504⟩,Z2224,Z2764⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z998 u92 92),Z3898,(R Z998 u92 92),(R Z998 u92 92)⟩,(R u1 Z1658 1),Z2372⟩,⟨⟨Z459,Z3305,Z459,Z459⟩,⟨Z1158,Z3976,Z1158,Z1158⟩,Z1883,Z2473⟩,⟨⟨(R Z628 u69 69),Z3495,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u28 (R u27 Z1384 27) 28),Z4054,(R u28 (R u27 Z1384 27) 28),(R u28 (R u27 Z1384 27) 28)⟩,(R u57 Z2067 57),Z2660⟩,⟨⟨Z789,Z3754,Z789,Z789⟩,⟨Z1525,Z4154,Z1525,Z1525⟩,Z2256,(R Z2802 u117 117)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u122 Z3090 122),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1041,Z3919,Z1041,Z1041⟩,(R u100 Z1730 100),Z2392⟩,⟨⟨Z496,Z3321,Z496,Z496⟩,⟨Z1204,Z3996,Z1204,Z1204⟩,(R u70 Z1935 70),(R u57 Z2502 57)⟩,⟨⟨(R u70 Z668 70),Z3566,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1439,Z4087,Z1439,Z1439⟩,(R Z2138 u58 58),Z2686⟩,⟨⟨Z849,Z3789,Z849,Z849⟩,Z1549,Z2281,(R u53 Z2819 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2871,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z898,Z3841,Z898,Z898⟩,(R u28 Z1592 28),Z2332⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1095 70),Z3942,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1828 100),Z2420⟩,⟨⟨Z566,Z3388,Z566,Z566⟩,⟨(R u28 Z1280 28),Z4019,(R u28 Z1280 28),(R u28 Z1280 28)⟩,(R u7 Z1977 7),(R u122 Z2584 122)⟩,⟨⟨(R u71 Z717 71),Z3645,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1486,Z4121,Z1486,Z1486⟩,(R Z2193 u59 59),(R (R u53 Z2724 53) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2902,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z952,Z3878,Z952,Z952⟩,(R Z1636 u92 92),Z2357⟩,⟨⟨Z421,Z3293,Z421,Z421⟩,⟨(R u7 Z1129 7),Z3962,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1846 100),Z2446⟩,⟨⟨(R Z601 u5 5),Z3445,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u27 Z1334 27),Z4039,(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R Z2033 u36 36),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z760,Z3713,Z760,Z760⟩,⟨Z1510,Z4139,Z1510,Z1510⟩,Z2230,Z2768⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u122 (R u121 Z2976 121) 122),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1002 u92 92),Z3903,(R Z1002 u92 92),(R Z1002 u92 92)⟩,(R u65 Z1679 65),Z2379⟩,⟨⟨Z469,Z3309,Z469,Z469⟩,⟨Z1176,Z3980,Z1176,Z1176⟩,(R (R Z1904 u69 69) u117 117),Z2481⟩,⟨⟨(R u6 Z638 6),Z3519,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u28 Z1388 28),Z4059,(R u28 Z1388 28),(R u28 Z1388 28)⟩,(R u57 Z2076 57),(R Z2673 u36 36)⟩,⟨⟨(R u1 Z798 1),Z3759,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1532,Z4162,Z1532,Z1532⟩,(R u100 Z2260 100),Z2806⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3158,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1057,Z3923,Z1057,Z1057⟩,Z1746,Z2396⟩,⟨⟨Z513,Z3328,Z513,Z513⟩,⟨Z1214,Z4000,Z1214,Z1214⟩,(R u70 Z1944 70),Z2541⟩,⟨⟨(R u70 Z676 70),Z3589,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1453 u61 61),Z4092,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R Z2143 u58 58),(R u100 Z2690 100)⟩,⟨⟨Z860,Z3803,Z860,Z860⟩,Z1562,(R Z2299 u61 61),Z2824⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2884 u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z911,Z3860,Z911,Z911⟩,Z1615,Z2336⟩,⟨⟨(R u1 Z373 1),(R (R Z3237 u59 59) u61 61),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1102 70),Z3946,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1832 100),Z2425⟩,⟨⟨(R Z577 u92 92),Z3408,(R Z577 u92 92),(R Z577 u92 92)⟩,⟨Z1312,Z4024,Z1312,Z1312⟩,(R u71 Z1993 71),Z2600⟩,⟨⟨(R u71 Z726 71),Z3663,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1491,Z4125,Z1491,Z1491⟩,Z2201,(R u53 Z2754 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2907,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z978,Z3882,Z978,Z978⟩,Z1640,Z2361⟩,⟨⟨Z434,Z3297,Z434,Z434⟩,⟨(R u71 Z1144 71),Z3966,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1850 100),(R Z2460 u64 64)⟩,⟨⟨Z612,Z3469,Z612,Z612⟩,⟨(R u28 (R u27 Z1376 27) 28),Z4044,(R u28 (R u27 Z1376 27) 28),(R u28 (R u27 Z1376 27) 28)⟩,(R u100 Z2042 100),Z2647⟩,⟨⟨Z772,Z3721,Z772,Z772⟩,⟨Z1514,Z4144,Z1514,Z1514⟩,Z2239,Z2791⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u122 (R u121 Z2980 121) 122),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1015,Z3907,Z1015,Z1015⟩,Z1701,Z2383⟩,⟨⟨Z478,Z3313,Z478,Z478⟩,⟨Z1190,Z3984,Z1190,Z1190⟩,(R u6 Z1914 6),Z2485⟩,⟨⟨(R u6 Z647 6),Z3527,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u28 Z1393 28),Z4077,(R u28 Z1393 28),(R u28 Z1393 28)⟩,(R u57 Z2083 57),Z2677⟩,⟨⟨(R u1 Z809 1),Z3775,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1537,Z4166,Z1537,Z1537⟩,(R u100 Z2264 100),(R u53 Z2810 53)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R (R Z3182 u61 61) u64 64),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1067 6),Z3927,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1769 u36 36),Z2404⟩,⟨⟨(R Z526 u91 91),Z3337,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u57 Z1226 57),Z4004,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1950 70),Z2553⟩,⟨⟨Z686,Z3595,Z686,Z686⟩,⟨Z1468,Z4096,Z1468,Z1468⟩,(R u122 Z2159 122),Z2695⟩,⟨⟨Z872,Z3809,Z872,Z872⟩,Z1570,Z2306,Z2840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z2854 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z884,Z3829,Z884,Z884⟩,(R Z1583 u91 91),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3198,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1076 6),Z3934,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1778 100),Z2412⟩,⟨⟨(R u28 Z539 28),Z3376,(R u28 Z539 28),(R u28 Z539 28)⟩,⟨(R u57 Z1235 57),Z4011,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1965 7),(R Z2563 u58 58)⟩,⟨⟨(R u7 Z697 7),Z3632,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4113,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R Z2165 u105 105),(R u53 Z2707 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2890,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z928,Z3866,Z928,Z928⟩,Z1623,Z2342⟩,⟨⟨(R u1 Z385 1),(R (R Z3258 u123 123) u125 125),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1116 7),Z3953,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1837 100),Z2434⟩,⟨⟨Z584,Z3417,Z584,Z584⟩,⟨(R u28 (R u27 Z1323 27) 28),Z4030,(R u28 (R u27 Z1323 27) 28),(R u28 (R u27 Z1323 27) 28)⟩,(R u71 Z2002 71),(R Z2618 u59 59)⟩,⟨⟨Z735,Z3690,Z735,Z735⟩,⟨Z1500,Z4131,Z1500,Z1500⟩,(R Z2221 u123 123),(R u53 Z2760 53)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u57 Z2926 57),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z987,Z3895,Z987,Z987⟩,(R u1 Z1653 1),Z2368⟩,⟨⟨Z448,Z3302,Z448,Z448⟩,⟨(R u71 Z1153 71),Z3973,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u53 Z1869 53),Z2467⟩,⟨⟨Z622,Z3488,Z622,Z622⟩,⟨(R u28 (R u27 Z1381 27) 28),Z4050,(R u28 (R u27 Z1381 27) 28),(R u28 (R u27 Z1381 27) 28)⟩,Z2051,Z2654⟩,⟨⟨Z784,Z3739,Z784,Z784⟩,⟨Z1520,Z4150,Z1520,Z1520⟩,Z2253,Z2797⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u28 Z3072 28),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1031,Z3914,Z1031,Z1031⟩,(R u100 Z1721 100),Z2388⟩,⟨⟨Z487,Z3318,Z487,Z487⟩,⟨Z1198,Z3993,Z1198,Z1198⟩,(R u6 Z1923 6),(R u57 Z2496 57)⟩,⟨⟨(R u70 Z661 70),Z3551,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1430,Z4083,Z1430,Z1430⟩,Z2126,Z2682⟩,⟨⟨(R u65 Z830 65),Z3784,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u27 Z1545 27),(R u100 Z2269 100),Z2815⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2859,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z895,Z3837,Z895,Z895⟩,(R u28 Z1588 28),Z2329⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3204,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1089 70),Z3938,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1789,Z2416⟩,⟨⟨Z560,Z3384,Z560,Z560⟩,⟨Z1274,Z4015,Z1274,Z1274⟩,(R u7 Z1973 7),(R u122 Z2578 122)⟩,⟨⟨(R u7 Z704 7),Z3641,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1483,Z4117,Z1483,Z1483⟩,Z2188,(R (R u53 Z2721 53) u61 61)⟩⟩,⟨⟨⟨Z88,Z2896,Z88,Z88⟩,⟨(R Z949 u91 91),Z3875,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1633,Z2348⟩,⟨⟨(R u65 Z399 65),(R (R Z3263 u123 123) u125 125),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1124 7),Z3959,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1842 100),Z2440⟩,⟨⟨Z592,Z3433,Z592,Z592⟩,⟨(R u28 (R u27 Z1328 27) 28),Z4035,(R u28 (R u27 Z1328 27) 28),(R u28 (R u27 Z1328 27) 28)⟩,Z2011,Z2627⟩,⟨⟨Z752,Z3708,Z752,Z752⟩,⟨Z1507,Z4136,Z1507,Z1507⟩,Z2226,Z2765⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u122 (R u121 Z2973 121) 122),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z999 u92 92),Z3900,(R Z999 u92 92),(R Z999 u92 92)⟩,(R u1 Z1659 1),Z2376⟩,⟨⟨Z460,Z3306,Z460,Z460⟩,⟨Z1163,Z3977,Z1163,Z1163⟩,Z1889,Z2474⟩,⟨⟨(R Z630 u69 69),Z3496,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u28 (R u27 Z1385 27) 28),Z4055,(R u28 (R u27 Z1385 27) 28),(R u28 (R u27 Z1385 27) 28)⟩,(R u57 Z2070 57),Z2662⟩,⟨⟨Z790,Z3756,Z790,Z790⟩,⟨Z1528,Z4155,Z1528,Z1528⟩,(R u100 Z2257 100),(R Z2803 u117 117)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u122 Z3092 122),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R (R Z1053 u69 69) u117 117),Z3920,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,(R u100 Z1731 100),Z2393⟩,⟨⟨Z501,Z3323,Z501,Z501⟩,⟨Z1207,Z3997,Z1207,Z1207⟩,(R u70 Z1938 70),(R u57 Z2503 57)⟩,⟨⟨(R u70 Z670 70),Z3572,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1440,Z4088,Z1440,Z1440⟩,(R Z2140 u58 58),(R u100 Z2687 100)⟩,⟨⟨Z852,Z3791,Z852,Z852⟩,Z1550,Z2283,(R u53 Z2820 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2880 u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z902,Z3854,Z902,Z902⟩,(R u28 Z1593 28),Z2333⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1097 70),Z3943,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1829 100),Z2421⟩,⟨⟨(R Z574 u92 92),Z3390,(R Z574 u92 92),(R Z574 u92 92)⟩,⟨(R u28 Z1281 28),Z4021,(R u28 Z1281 28),(R u28 Z1281 28)⟩,(R u7 Z1978 7),(R Z2590 u113 113)⟩,⟨⟨(R u71 Z720 71),Z3649,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1487,Z4122,Z1487,Z1487⟩,(R Z2194 u59 59),(R (R u53 Z2725 53) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2903,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z953 28),Z3879,(R u28 Z953 28),(R u28 Z953 28)⟩,Z1637,Z2358⟩,⟨⟨Z425,Z3294,Z425,Z425⟩,⟨(R u7 Z1130 7),Z3963,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1847 100),(R Z2456 u64 64)⟩,⟨⟨(R Z602 u5 5),Z3446,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u27 Z1336 27),Z4040,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R Z2034 u36 36),(R Z2643 u113 113)⟩,⟨⟨Z763,Z3716,Z763,Z763⟩,⟨Z1511,Z4140,Z1511,Z1511⟩,Z2233,Z2770⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u122 (R u121 Z2977 121) 122),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1003 u92 92),Z3904,(R Z1003 u92 92),(R Z1003 u92 92)⟩,(R (R Z1687 u105 105) u113 113),Z2380⟩,⟨⟨Z472,Z3310,Z472,Z472⟩,⟨Z1178,Z3981,Z1178,Z1178⟩,Z1905,Z2482⟩,⟨⟨(R u6 Z641 6),Z3521,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u28 Z1389 28),Z4060,(R u28 Z1389 28),(R u28 Z1389 28)⟩,(R u57 Z2078 57),Z2674⟩,⟨⟨(R u1 Z800 1),Z3760,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1533,Z4163,Z1533,Z1533⟩,Z2261,(R u53 Z2807 53)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1060 6),Z3924,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1760,Z2398⟩,⟨⟨(R Z521 u91 91),Z3331,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4001,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u70 Z1946 70),Z2547⟩,⟨⟨(R u70 Z677 70),Z3591,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1454 u61 61),Z4093,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2154,Z2691⟩,⟨⟨Z863,Z3805,Z863,Z863⟩,Z1563,(R Z2300 u61 61),Z2837⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z2885 u64 64),Z35,Z35⟩,⟨(R u27 Z913 27),Z3861,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1616,Z2337⟩,⟨⟨(R u1 Z376 1),Z3245,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1103 70),Z3947,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1833 100),Z2427⟩,⟨⟨(R Z578 u92 92),Z3410,(R Z578 u92 92),(R Z578 u92 92)⟩,⟨(R u122 Z1313 122),Z4025,(R u122 Z1313 122),(R u122 Z1313 122)⟩,(R u71 Z1994 71),Z2601⟩,⟨⟨(R u71 Z727 71),Z3665,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1494,Z4126,Z1494,Z1494⟩,Z2214,(R u53 Z2755 53)⟩⟩,⟨⟨⟨Z141,Z2908,Z141,Z141⟩,⟨Z980,Z3883,Z980,Z980⟩,(R u1 Z1644 1),Z2362⟩,⟨⟨Z437,Z3298,Z437,Z437⟩,⟨(R u71 Z1146 71),Z3967,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1851 100),(R Z2461 u64 64)⟩,⟨⟨Z613,Z3470,Z613,Z613⟩,⟨(R u28 (R u27 Z1377 27) 28),Z4045,(R u28 (R u27 Z1377 27) 28),(R u28 (R u27 Z1377 27) 28)⟩,(R u100 Z2043 100),Z2648⟩,⟨⟨Z775,Z3722,Z775,Z775⟩,⟨Z1516,Z4145,Z1516,Z1516⟩,Z2242,Z2792⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u122 (R u121 Z2981 121) 122),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u53 Z1017 53),Z3908,(R u53 Z1017 53),(R u53 Z1017 53)⟩,Z1710,Z2384⟩,⟨⟨(R u27 Z480 27),Z3314,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1191,Z3987,Z1191,Z1191⟩,(R u6 Z1915 6),Z2486⟩,⟨⟨(R u6 Z650 6),Z3545,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u28 Z1394 28),Z4079,(R u28 Z1394 28),(R u28 Z1394 28)⟩,Z2117,Z2678⟩,⟨⟨(R u1 Z811 1),Z3776,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1538,Z4167,Z1538,Z1538⟩,Z2265,Z2811⟩⟩,⟨⟨⟨(R u71 Z310 71),(R (R Z3183 u58 58) u61 61),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1069 6),Z3928,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1773 100),Z2407⟩,⟨⟨Z527,Z3341,Z527,Z527⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4007,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u70 Z1951 70),Z2554⟩,⟨⟨(R u7 Z688 7),Z3596,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1475 u89 89),Z4098,(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R u122 Z2160 122),(R u53 Z2701 53)⟩,⟨⟨Z873,Z3823,Z873,Z873⟩,Z1575,Z2311,Z2841⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476674 ok2476674)
