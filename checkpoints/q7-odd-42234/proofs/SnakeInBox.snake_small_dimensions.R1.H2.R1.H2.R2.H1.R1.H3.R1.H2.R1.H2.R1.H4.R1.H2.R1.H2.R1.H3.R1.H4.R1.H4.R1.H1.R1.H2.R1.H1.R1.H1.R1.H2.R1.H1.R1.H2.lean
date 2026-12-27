import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2444370 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 208915598770268) (lf 155653) (lf 155653)) (node (lf 29139809902627) (lf 15033171975) (lf 29139809902627) (lf 29139809902627)) (lf 9298023808194401632412) (lf 119311441666201)) (node (node (lf 1695903) (lf 3211543) (lf 1695903) (lf 1695903)) (node (lf 10994520702001000833058) (lf 116559507521576) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6644392003) (lf 69825364451415)) (node (node (lf 7895918115861830975622) (lf 3342661) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751766697) (lf 15302459464) (lf 106114751766697) (lf 106114751766697)) (lf 8560262142083443769540) (lf 13208364209366475784230)) (node (node (lf 14832345243) (lf 3375485) (lf 14832345243) (lf 14832345243)) (lf 66524279021593) (lf 16040845519) (lf 15906676909))) (node (node (node (lf 172037) (lf 140203706269886) (lf 172037) (lf 172037)) (node (lf 56628003282983) (lf 12080021521) (lf 56628003282983) (lf 56628003282983)) (lf 69823216672799) (lf 52232909905995)) (node (node (lf 1812127763) (lf 3178789) (lf 1812127763) (lf 1812127763)) (node (lf 1053944578930204834) (lf 119858847760436) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 125907840344261) (lf 122610245099679)) (node (node (lf 101715631349911) (lf 3473749) (lf 101715631349911) (lf 101715631349911)) (node (lf 33538661834789) (lf 123159664394326) (lf 33538661834789) (lf 33538661834789)) (lf 129206375243971) (lf 15638257893)) (node (node (lf 4228112407) (lf 1187845) (lf 4228112407) (lf 4228112407)) (lf 136901614280857) (lf 6107603027) (lf 16040911055))) (node (node (node (lf 79790579942186610048679940) (lf 3195139) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6715398561535624495238) (lf 1867793) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200551866527) (lf 68725987057755)) (node (node (lf 46732801187861) (lf 3277107) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906218149) (lf 126456051843126) (lf 15906218149) (lf 15906218149)) (lf 127007083520195) (lf 123710025212121)) (node (node (lf 10404224882845128286226) (lf 3408225) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11437260579666835947558) (lf 136354475212896) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 6241755205) (lf 136904835670185)) (node (node (lf 53328528793625) (lf 15033171973) (lf 53328528793625) (lf 53328528793625)) (lf 105015911211163) (lf 14832836821) (lf 1941713))) (node (node (node (lf 1417373) (lf 3195149) (lf 1417373) (lf 1417373)) (node (lf 101716705222823) (lf 109961363914776) (lf 101716705222823) (lf 101716705222823)) (lf 11806208975238779568160) (lf 139103053766861)) (node (node (lf 47832447000599) (lf 3391803) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040468655) (lf 139650460008506) (lf 16040468655) (lf 16040468655)) (lf 57729796874309) (lf 15638241477)) (node (node (lf 981886983952621714) (lf 3457387) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 31339772813337) (lf 139654620758136) (lf 31339772813337) (lf 31339772813337)) (lf 6376005711) (lf 130857723322538)) (node (node (lf 8265006124671624773776) (lf 11274616839) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 68723839311925) (lf 122610110881991) (lf 1876181)))) (node (node (node (node (lf 9518817198302440767492) (lf 1711436585126035516) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905424130211) (lf 15435874311) (lf 125905424130211) (lf 125905424130211)) (lf 35738356244535) (lf 136903762026649)) (node (node (lf 270353) (lf 3424537) (lf 270353) (lf 270353)) (node (lf 102816082665643) (lf 15302197288) (lf 102816082665643) (lf 102816082665643)) (lf 111063963566275) (lf 69825364418591)) (node (node (lf 18143619768341) (lf 3342663) (lf 18143619768341) (lf 18143619768341)) (node (lf 7084346957107568115856) (lf 138551887888456) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 8560262142083443769480) (lf 130857454854310)) (node (node (lf 12684861589) (lf 3473789) (lf 12684861589) (lf 12684861589)) (lf 101717107974297) (lf 53331750395977) (lf 61030076833871))) (node (node (node (lf 1220741) (lf 2089185) (lf 1220741) (lf 1220741)) (node (lf 88859811084653856798556166) (lf 12482723857) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691405487) (lf 12765561280206010400794)) (node (node (lf 5570256915) (lf 3227943) (lf 5570256915) (lf 5570256915)) (node (lf 3288703013) (lf 128654940913716) (lf 3288703013) (lf 3288703013)) (lf 1630279) (lf 140202699579551)) (node (node (lf 88520954912905) (lf 3424599) (lf 88520954912905) (lf 88520954912905)) (node (lf 11363464596172608782372) (lf 136353804124246) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 129207314800843) (lf 15638257865)) (node (node (lf 10805829783) (lf 11275378728) (lf 10805829783) (lf 10805829783)) (lf 9150449853405433594008) (lf 5839151171) (lf 140203773485287))) (node (node (node (lf 6198790635083801870468) (lf 3293443) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1384489) (lf 15704342545) (lf 1384489) (lf 1384489)) (lf 9371810785588751548590) (lf 68725987057749)) (node (node (lf 99516071190675) (lf 3506485) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719399) (lf 139650191573046) (lf 3288719399) (lf 3288719399)) (lf 118211393151171) (lf 15101321425)) (node (node (lf 120407194837147) (lf 3359079) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015777091751) (lf 15705342058) (lf 105015777091751) (lf 105015777091751)) (lf 13758980293) (lf 61030211084363)) (node (node (lf 53330676293661) (lf 15435874309) (lf 53330676293661) (lf 53330676293661)) (lf 103366643761306) (lf 121510330671253) (lf 1071986469257216176))) (node (node (node (lf 253969) (lf 3326221) (lf 253969) (lf 253969)) (node (lf 97318121808009) (lf 123155503644696) (lf 97318121808009) (lf 97318121808009)) (lf 12953575601) (lf 9298167940976811344076)) (node (node (lf 84023517438318590189256710) (lf 3162431) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819226791) (lf 119859653066816) (lf 12819226791) (lf 12819226791)) (lf 12101532526851584983048) (lf 130307497435301)) (node (node (lf 4093878299) (lf 3285391) (lf 4093878299) (lf 4093878299)) (lf 66524816023607) (lf 6375989319) (lf 1941613)) (node (node (lf 2885984291) (lf 12214255623) (lf 2885984291) (lf 2885984291)) (lf 68723570810909) (lf 122060287959190) (lf 2039929)))) (node (node (node (node (lf 1204359) (lf 69826438225983) (lf 1204359) (lf 1204359)) (node (lf 125906229469349) (lf 16644104312) (lf 125906229469349) (lf 125906229469349)) (lf 69823350956079) (lf 136903761928345)) (node (node (lf 1319057) (lf 3244315) (lf 1319057) (lf 1319057)) (node (lf 129205167038635) (lf 138549740404776) (lf 129205167038635) (lf 129205167038635)) (lf 46734412161093) (lf 140202833862875)) (node (node (lf 10330320810210796666888) (lf 3195211) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3557187603) (lf 123159530176596) (lf 3557187603) (lf 3557187603)) (lf 58829979639883) (lf 130857387475110)) (node (node (lf 1302559) (lf 3383707) (lf 1302559) (lf 1302559)) (lf 136902151184567) (lf 123709085573321) (lf 69826438291535))) (node (node (node (lf 188423) (lf 2072769) (lf 188423) (lf 188423)) (node (lf 127004935774371) (lf 13422960712) (lf 127004935774371) (lf 127004935774371)) (lf 106115691372703) (lf 122610245001371)) (node (node (lf 84672462880915) (lf 3522857) (lf 84672462880915) (lf 84672462880915)) (node (lf 7315365933) (lf 102266795671606) (lf 7315365933) (lf 7315365933)) (lf 56630151028807) (lf 9371954918371161129118)) (node (node (lf 7969714099905612644488) (lf 3359067) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11363464596172608667668) (lf 15302606938) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1053962173398221003) (lf 128108608430249)) (node (node (lf 12819095707) (lf 12214902838) (lf 12819095707) (lf 12819095707)) (lf 34638576115755) (lf 1744981) (lf 140203773452495))) (node (node (node (lf 368657) (lf 3449251) (lf 368657) (lf 368657)) (node (lf 57728185999399) (lf 16912621692) (lf 57728185999399) (lf 57728185999399)) (lf 9371806279240076607646) (lf 68725718556749)) (node (node (lf 117108525703317) (lf 3473719) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243499) (lf 117660227125306) (lf 4228243499) (lf 4228243499)) (lf 7896134315035445444742) (lf 15101272225)) (node (node (lf 102815008776339) (lf 3506535) (lf 102815008776339) (lf 102815008776339)) (node (lf 104465954168998) (lf 128658296356966) (lf 104465954168998) (lf 104465954168998)) (lf 14832771277) (lf 61030076801099)) (node (node (lf 88521357631641) (lf 16644087928) (lf 88521357631641) (lf 88521357631641)) (lf 68723839311931) (lf 1761367) (lf 203416228479026))) (node (node (node (lf 9961593105864873607174) (lf 3260687) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118005452542083208) (lf 136349643374616) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12953559217) (lf 1826911)) (node (node (lf 100615985504407) (lf 3375425) (lf 100615985504407) (lf 100615985504407)) (node (lf 1450033) (lf 128655746220096) (lf 1450033) (lf 1450033)) (lf 110514274869385) (lf 61029942616163)) (node (node (lf 6241394717) (lf 3391859) (lf 6241394717) (lf 6241394717)) (lf 35737953542169) (lf 14027448519) (lf 1639378441399271468)) (node (node (lf 3422904355) (lf 12885426183) (lf 3422904355) (lf 3422904355)) (lf 106115557187741) (lf 123709622509781) (lf 8121024568)))) (node (node (node (node (lf 1597587) (lf 1720444884026638398) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 10200743953) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823216705591) (lf 9150593986187708924056)) (node (node (lf 1543675923) (lf 3178785) (lf 1543675923) (lf 1543675923)) (node (lf 129205167022243) (lf 105565196386356) (lf 129205167022243) (lf 129205167022243)) (lf 117111478853827) (lf 123710025162911)) (node (node (lf 88520954929301) (lf 3342673) (lf 88520954929301) (lf 88520954929301)) (node (lf 92484965266054652776169490) (lf 136353669906516) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 113813212455107) (lf 57731273269289)) (node (node (lf 6375612447) (lf 3506559) (lf 6375612447) (lf 6375612447)) (lf 106115288703145) (lf 14027432137) (lf 17114718443))) (node (node (node (lf 1237127) (lf 1843393) (lf 1237127) (lf 1237127)) (node (lf 100617059360931) (lf 14362484822) (lf 100617059360931) (lf 100617059360931)) (lf 105015911309487) (lf 120960977551514)) (node (node (lf 46732801122323) (lf 3260715) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218155) (lf 117659958689846) (lf 15906218155) (lf 15906218155)) (lf 98530627489893313900199942) (lf 1585320401457348640)) (node (node (lf 7969822190145161560200) (lf 3277149) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1499191) (lf 139652607492186) (lf 1499191) (lf 1499191)) (lf 7315497035) (lf 128108474212521)) (node (node (lf 14966841503) (lf 14227767301) (lf 14966841503) (lf 14966841503)) (lf 11584825526706189451290) (lf 1531270608053633044) (lf 1958121))) (node (node (node (lf 630829) (lf 3383707) (lf 630829) (lf 630829)) (node (lf 89464347826477860678565896) (lf 98966247473176) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 35738356228129) (lf 123709890977997)) (node (node (lf 7822230218758660702340) (lf 3211577) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7449600047) (lf 126456320278586) (lf 7449600047) (lf 7449600047)) (lf 1646665) (lf 6913024035)) (node (node (lf 837756402579759250) (lf 3260777) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 104465886920854) (lf 136355146301546) (lf 104465886920854) (lf 104465886920854)) (lf 8707854109071898132676) (lf 13355938164155175485482)) (node (node (lf 106113677893785) (lf 1187847) (lf 106113677893785) (lf 106113677893785)) (lf 68723570860077) (lf 1540282755446358038) (lf 2039989))) (node (node (node (lf 1302663) (lf 3195157) (lf 1302663) (lf 1302663)) (node (lf 58827831877675) (lf 100066832859176) (lf 58827831877675) (lf 58827831877675)) (lf 4765294659) (lf 69825498701911)) (node (node (lf 118208171532435) (lf 3547567) (lf 118208171532435) (lf 118208171532435)) (node (lf 11879702701) (lf 116561655005256) (lf 11879702701) (lf 11879702701)) (lf 119311039013061) (lf 13208364209916567371846)) (node (node (lf 85837127663781805736280084) (lf 3252619) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66524279119897) (lf 14966972619) (lf 130307900350669)) (node (node (lf 11476967587) (lf 14228185172) (lf 11476967587) (lf 11476967587)) (lf 106115557138605) (lf 123709622509769) (lf 2040025))))) (node (node (node (node (node (lf 286727) (lf 208915598770236) (lf 286727) (lf 286727)) (node (lf 29140078370853) (lf 15033491552) (lf 29140078370853) (lf 29140078370853)) (lf 9298010295745849426076) (lf 136903762043033)) (node (node (lf 1695919) (lf 3227927) (lf 1695919) (lf 1695919)) (node (lf 10994736874783114616866) (lf 117659019165736) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13356277955) (lf 69825364451407)) (node (node (lf 7896026205551489900678) (lf 3162439) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11879686313) (lf 126457259802696) (lf 11879686313) (lf 11879686313)) (lf 7969930299079227113608) (lf 128108608413863)) (node (node (lf 10805813397) (lf 3391869) (lf 10805813397) (lf 10805813397)) (lf 94300641436780481776779288) (lf 8781650092566125297862) (lf 9298226494919463764140))) (node (node (node (lf 303109) (lf 2089213) (lf 303109) (lf 303109)) (node (lf 56628540153895) (lf 12080783412) (lf 56628540153895) (lf 56628540153895)) (lf 96111964126363120197550110) (lf 52232909840411)) (node (node (lf 3422740499) (lf 3195173) (lf 3422740499) (lf 3422740499)) (node (lf 1053944579064422562) (lf 123157382692916) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125908377215173) (lf 140202699612367)) (node (node (lf 119307817394327) (lf 3490133) (lf 119307817394327) (lf 119307817394327)) (node (lf 33538661834773) (lf 15302574166) (lf 33538661834773) (lf 33538661834773)) (lf 129207314784459) (lf 128108608659657)) (node (node (lf 6375596055) (lf 1187973) (lf 6375596055) (lf 6375596055)) (lf 106115288604825) (lf 5704933443) (lf 16040911023))) (node (node (node (lf 79791760533807327459983364) (lf 3219847) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486285992611741450374) (lf 1867921) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200551833775) (lf 68725718605909)) (node (node (lf 83417800140907063963435012) (lf 3375413) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906349229) (lf 128655075131446) (lf 15906349229) (lf 15906349229)) (lf 118211393167559) (lf 15101321437)) (node (node (lf 10404368998033204142098) (lf 3440993) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11437260579666835947542) (lf 138553498501216) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 7315497029) (lf 9150634525732254580904)) (node (node (lf 53330676293663) (lf 15033475168) (lf 53330676293663) (lf 53330676293663)) (lf 104466222637226) (lf 14564368581) (lf 1941681))) (node (node (node (lf 1679517) (lf 3244301) (lf 1679517) (lf 1679517)) (node (lf 97318121824393) (lf 116558433779736) (lf 97318121824393) (lf 97318121824393)) (lf 11806208975238779502624) (lf 139103053766813)) (node (node (lf 47832446984211) (lf 3440955) (lf 47832446984211) (lf 47832446984211)) (node (lf 11745452199) (lf 109964048269376) (lf 11745452199) (lf 11745452199)) (lf 44535120437257) (lf 15638241445)) (node (node (lf 1286173) (lf 3309933) (lf 1286173) (lf 1286173)) (node (lf 66524279136309) (lf 139654889193596) (lf 66524279136309) (lf 66524279136309)) (lf 7449747535) (lf 1071986469458493610)) (node (node (lf 8265006124671624741008) (lf 11275395112) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 68723839311917) (lf 122610110881943) (lf 1876149)))) (node (node (node (node (lf 1204357) (lf 2072797) (lf 1204357) (lf 1204357)) (node (lf 99517413499043) (lf 15436144742) (lf 99517413499043) (lf 99517413499043)) (lf 35738356244511) (lf 136904298930377)) (node (node (lf 401425) (lf 3522841) (lf 401425) (lf 401425)) (node (lf 129204361732267) (lf 126455112319016) (lf 129204361732267) (lf 129204361732267)) (lf 1613893) (lf 105784551419033653416149022)) (node (node (lf 31337759301653) (lf 3424585) (lf 31337759301653) (lf 31337759301653)) (node (lf 3691421747) (lf 139651399532616) (lf 3691421747) (lf 3691421747)) (lf 8560262142083443753096) (lf 1071984270166769830)) (node (node (lf 14832345237) (lf 3506557) (lf 14832345237) (lf 14832345237)) (lf 136901614297269) (lf 12396576851988690042896) (lf 61030076833839))) (node (node (node (lf 1351813) (lf 2089153) (lf 1351813) (lf 1351813)) (node (lf 88859811120685952419553286) (lf 12483436602) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 106115691405471) (lf 122610379350219)) (node (node (lf 10134659219) (lf 3375401) (lf 10134659219) (lf 10134659219)) (node (lf 7315267629) (lf 136351522422836) (lf 7315267629) (lf 7315267629)) (lf 47833655337027) (lf 9371954918371161194702)) (node (node (lf 119307280490633) (lf 3473751) (lf 119307280490633) (lf 119307280490633)) (node (lf 11363464596172608782356) (lf 138552827412566) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129207314768067) (lf 15638257833)) (node (node (lf 12819112095) (lf 12080021509) (lf 12819112095) (lf 12819112095)) (lf 9150449853405299277976) (lf 5839151123) (lf 131407411994799))) (node (node (node (lf 7379382255801213173892) (lf 3326211) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786663461) (lf 16643981329) (lf 26940786663461) (lf 26940786663461)) (lf 9371810785588751548574) (lf 53332555767837)) (node (node (lf 117108257235091) (lf 3359031) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228259887) (lf 105565599039546) (lf 4228259887) (lf 4228259887)) (lf 127007486173379) (lf 15101305049)) (node (node (lf 102814874558611) (lf 3408231) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015777091735) (lf 16644866168) (lf 105015777091735) (lf 105015777091735)) (lf 14832738507) (lf 61030211084331)) (node (node (lf 53330676293657) (lf 15436128358) (lf 53330676293657) (lf 53330676293657)) (lf 104466155389082) (lf 14832803989) (lf 811091))) (node (node (node (lf 385041) (lf 3162383) (lf 385041) (lf 385041)) (node (lf 6789194545579406164104) (lf 15302066200) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12953575585) (lf 9298167940976811344028)) (node (node (lf 87421443301523) (lf 3277119) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452263) (lf 123158187999296) (lf 16040452263) (lf 16040452263)) (lf 114912455614661) (lf 15369543845)) (node (node (lf 6241361947) (lf 3309935) (lf 6241361947) (lf 6241361947)) (lf 66524279136297) (lf 7449731143) (lf 68726792478797)) (node (node (lf 6644080675) (lf 12214919222) (lf 6644080675) (lf 6644080675)) (lf 95507501207548606221221916) (lf 118761685827734) (lf 991336)))) (node (node (node (node (lf 1335431) (lf 210015244632158) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 16912449543) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823350956063) (lf 9150593986187843240136)) (node (node (lf 1450129) (lf 3277083) (lf 1450129) (lf 1450129)) (node (lf 102816082649251) (lf 139649252048936) (lf 102816082649251) (lf 102816082649251)) (lf 11953832472922519257092) (lf 123710025195679)) (node (node (lf 10330428900450345598996) (lf 3342667) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3959873587) (lf 15302557780) (lf 3959873587) (lf 3959873587)) (lf 58829979607107) (lf 1908841)) (node (node (lf 2214846491) (lf 3408255) (lf 2214846491) (lf 2214846491)) (lf 101717107875993) (lf 14027448521) (lf 69826438291503))) (node (node (node (lf 319495) (lf 2040033) (lf 319495) (lf 319495)) (node (lf 100617059377319) (lf 14227767313) (lf 100617059377319) (lf 100617059377319)) (lf 140200686117047) (lf 122060556427466)) (node (node (lf 1220629) (lf 3162411) (lf 1220629) (lf 1220629)) (node (lf 11879686315) (lf 105565330604086) (lf 11879686315) (lf 11879686315)) (lf 56630687899719) (lf 9371954918370892693662)) (node (node (lf 7969822190145161576596) (lf 3391835) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103916265447589) (lf 126458467762266) (lf 103916265447589) (lf 103916265447589)) (lf 1679437) (lf 16712016101)) (node (node (lf 14966579355) (lf 12483338298) (lf 14966579355) (lf 14966579355)) (lf 34638576115739) (lf 51132995624981) (lf 140203773452463))) (node (node (node (lf 630801) (lf 3482023) (lf 630801) (lf 630801)) (node (lf 89462576903014139050622984) (lf 17046683665) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1581121) (lf 68725718556701)) (node (node (lf 117110136316053) (lf 3506487) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468971) (lf 119859250413626) (lf 7449468971) (lf 7449468971)) (lf 8486430125394151096454) (lf 8302034753247350751392)) (node (node (lf 120407194820755) (lf 3539303) (lf 120407194820755) (lf 120407194820755)) (node (lf 104465954168982) (lf 136354877866086) (lf 104465954168982) (lf 104465954168982)) (lf 14832738501) (lf 61030076801067)) (node (node (lf 123705863954589) (lf 16912449541) (lf 123705863954589) (lf 123705863954589)) (lf 33539064504365) (lf 52232641470535) (lf 2072825))) (node (node (node (lf 1302673) (lf 3293455) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123400) (lf 138548666662936) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 12953559201) (lf 53332690034775)) (node (node (lf 118208171548823) (lf 3408193) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737416622121) (lf 136352327729216) (lf 35737416622121) (lf 35737416622121)) (lf 119311039013063) (lf 57731273482311)) (node (node (lf 4093878293) (lf 3424627) (lf 4093878293) (lf 4093878293)) (lf 66524816023605) (lf 14966989007) (lf 15906726117)) (node (node (lf 6644129827) (lf 12886007872) (lf 6644129827) (lf 6644129827)) (lf 139101174472891) (lf 119311441764553) (lf 8121024568)))) (node (node (node (node (lf 1597603) (lf 17114718431) (lf 1597603) (lf 1597603)) (node (lf 8412526040113757855876) (lf 10201735192) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69823216705583) (lf 1794139)) (node (node (lf 1812111379) (lf 3277089) (lf 1812111379) (lf 1812111379)) (node (lf 837765199746654370) (lf 109963242962996) (lf 837765199746654370) (lf 837765199746654370)) (lf 125907571876035) (lf 140202833862815)) (node (node (lf 101715094462613) (lf 3375445) (lf 101715094462613) (lf 101715094462613)) (node (lf 1482805) (lf 138552693194836) (lf 1482805) (lf 1482805)) (lf 120410416455883) (lf 66527500509225)) (node (node (lf 2080595991) (lf 3539327) (lf 2080595991) (lf 2080595991)) (lf 106115288703129) (lf 15101206729) (lf 16040943823))) (node (node (node (lf 1368199) (lf 1144052860462039232) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 14630469649) (lf 127005338427555) (lf 127005338427555)) (lf 105015911309471) (lf 122060489179290)) (node (node (lf 29139004497941) (lf 3309867) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686309) (lf 119858981978166) (lf 11879686309) (lf 11879686309)) (lf 98531217785703672605851654) (lf 12986944728738600452128)) (node (node (lf 1269787) (lf 3318163) (lf 1269787) (lf 1269787)) (node (lf 34638441930791) (lf 15302656096) (lf 34638441930791) (lf 34638441930791)) (lf 5436448837) (lf 16712016073)) (node (node (lf 8191210140627843104918) (lf 14228168788) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559979) (lf 12544200348022960848916) (lf 1958097))) (node (node (node (lf 9887797121271134814212) (lf 3227913) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 97318121824421) (lf 100065759117336) (lf 97318121824421) (lf 97318121824421)) (lf 35738356162593) (lf 123709890977949)) (node (node (lf 7822230220957683957892) (lf 3227961) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702699) (lf 128655343566906) (lf 11879702699) (lf 11879702699)) (lf 44535120453701) (lf 7181459523)) (node (node (lf 981871590655615122) (lf 3359083) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1515577) (lf 138554169589866) (lf 1515577) (lf 1515577)) (lf 1695823) (lf 131407546245323)) (node (node (lf 123705863938201) (lf 1187975) (lf 123705863938201) (lf 123705863938201)) (lf 68723570860061) (lf 1540278906820018198) (lf 2072805))) (node (node (node (lf 1433735) (lf 3227925) (lf 1433735) (lf 1433735)) (node (lf 58827026554915) (lf 102265856147496) (lf 58827026554915) (lf 58827026554915)) (lf 5033730115) (lf 53332690001951)) (node (node (lf 118209782145171) (lf 3178821) (lf 118209782145171) (lf 118209782145171)) (node (lf 106114751783081) (lf 117661166649416) (lf 106114751783081) (lf 106114751783081)) (lf 114912455598217) (lf 13208364209916567371814)) (node (node (lf 10805813403) (lf 3449251) (lf 10805813403) (lf 10805813403)) (lf 35737953443865) (lf 16040714443) (lf 130307900350637)) (node (node (lf 11476983971) (lf 14362001415) (lf 11476983971) (lf 11476983971)) (lf 106115557138589) (lf 136904298930391) (lf 2039993))))) (node (node (node (node (node (lf 286739) (lf 208915598639164) (lf 286739) (lf 286739)) (node (lf 10773096719422698307588) (lf 1867783) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 9298023808193998979228) (lf 136903762026697)) (node (node (lf 927837191354318982) (lf 3277079) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994736881380318609451) (lf 119858042454056) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 13624713411) (lf 69825364451359)) (node (node (lf 7896026205551422750854) (lf 3211591) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953460909) (lf 128656283091016) (lf 12953460909) (lf 12953460909)) (lf 8560226109437932765320) (lf 131407143297191)) (node (node (lf 12684894365) (lf 3416479) (lf 12684894365) (lf 12684894365)) (lf 106115288719541) (lf 1712209) (lf 1957999))) (node (node (node (lf 565253) (lf 17114833089) (lf 565253) (lf 565253)) (node (lf 56628540137507) (lf 12214255633) (lf 56628540137507) (lf 56628540137507)) (lf 96114251522628260181950494) (lf 12765570287955625001034)) (node (node (lf 5570224147) (lf 3227941) (lf 5570224147) (lf 5570224147)) (node (lf 1417261) (lf 15302295604) (lf 1417261) (lf 1417261)) (lf 7822338331541218279556) (lf 140202699612319)) (node (node (lf 119307280507017) (lf 3359063) (lf 119307280507017) (lf 119307280507017)) (node (lf 33538930286629) (lf 126458199326806) (lf 33538930286629) (lf 33538930286629)) (lf 120410416439491) (lf 128108608659625)) (node (node (lf 6375858207) (lf 10200743941) (lf 6375858207) (lf 6375858207)) (lf 136901614182553) (lf 5704933395) (lf 17114718415))) (node (node (node (lf 79791760605864921497911300) (lf 3227907) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486322024707362447494) (lf 15435874321) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 140200551833759) (lf 68725718605853)) (node (node (lf 83418980732527781374738436) (lf 3391797) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8707709976289488486564) (lf 136351656640566) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127007486189767) (lf 123710025212065)) (node (node (lf 10404369013426501148690) (lf 3490145) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 11437233557518980268054) (lf 139653010145376) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 7315628109) (lf 1925227)) (node (node (lf 35736342732825) (lf 1867781) (lf 35736342732825) (lf 35736342732825)) (lf 104466222637210) (lf 14564368533) (lf 1908945))) (node (node (node (lf 1679533) (lf 3260685) (lf 1679533) (lf 1679533)) (node (lf 128105521160359) (lf 117657945423896) (lf 128105521160359) (lf 128105521160359)) (lf 11806208974138999439392) (lf 123709890928845)) (node (node (lf 47832447049751) (lf 3522875) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819226795) (lf 116561118134336) (lf 12819226795) (lf 12819226795)) (lf 12101532530700077023300) (lf 15906676933)) (node (node (lf 2214830107) (lf 3342701) (lf 2214830107) (lf 2214830107)) (lf 35737953558569) (lf 6375989323) (lf 129758144315562)) (node (node (lf 1335331) (lf 12080021511) (lf 1335331) (lf 1335331)) (lf 68723839311901) (lf 122609976533143) (lf 1745077)))) (node (node (node (node (lf 1335429) (lf 16980484317) (lf 1335429) (lf 1335429)) (node (lf 99517413531813) (lf 15704342535) (lf 99517413531813) (lf 99517413531813)) (lf 69823350956091) (lf 123709622395033)) (node (node (lf 663569) (lf 3162395) (lf 663569) (lf 663569)) (node (lf 102815948431523) (lf 128654135607336) (lf 102815948431523) (lf 102815948431523)) (lf 46734143692867) (lf 123710025195735)) (node (node (lf 31338296188951) (lf 3490121) (lf 31338296188951) (lf 31338296188951)) (node (lf 3959857203) (lf 117661971955796) (lf 3959857203) (lf 3959857203)) (lf 1663051) (lf 127558852591782)) (node (node (lf 14832607389) (lf 3539325) (lf 14832607389) (lf 14832607389)) (lf 106115288719529) (lf 114912858317001) (lf 69826438324303))) (node (node (node (lf 1613957) (lf 2072825) (lf 1613957) (lf 1613957)) (node (lf 96218610196643) (lf 12885426193) (lf 96218610196643) (lf 96218610196643)) (lf 140200686117051) (lf 122610379350171)) (node (node (lf 10403094675) (lf 3424553) (lf 10403094675) (lf 10403094675)) (node (lf 4094009381) (lf 138550545711156) (lf 4094009381) (lf 4094009381)) (lf 56629748359235) (lf 8265145767599913156766)) (node (node (lf 119309428007061) (lf 3490135) (lf 119309428007061) (lf 119309428007061)) (node (lf 11363446580124630417428) (lf 139652339056726) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 981897982156300482) (lf 136904835915977)) (node (node (lf 14966595743) (lf 12080685108) (lf 14966595743) (lf 14966595743)) (lf 1531963) (lf 6107586627) (lf 140203773485263))) (node (node (node (lf 7379454313395251101828) (lf 3350935) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 31338833174565) (lf 16644186232) (lf 31338833174565) (lf 31338833174565)) (lf 9371810785588751483038) (lf 68725987057741)) (node (node (lf 117108525670547) (lf 3408183) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449485359) (lf 109963645616186) (lf 7449485359) (lf 7449485359)) (lf 127008023044291) (lf 15101305041)) (node (node (lf 120407060603027) (lf 3424615) (lf 120407060603027) (lf 120407060603027)) (node (lf 101717107859607) (lf 16913301628) (lf 101717107859607) (lf 101717107859607)) (lf 15906480331) (lf 59930565173323)) (node (node (lf 87045020344130017658339344) (lf 15704342533) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1548349) (lf 14295802005) (lf 811059))) (node (node (node (lf 647185) (lf 3211535) (lf 647185) (lf 647185)) (node (lf 8560118009301034123428) (lf 126454038577176) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12953559225) (lf 9298154428528259072156)) (node (node (lf 100615582834835) (lf 3309887) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040583343) (lf 15302393920) (lf 16040583343) (lf 16040583343)) (lf 119310502125765) (lf 1062977070777794724)) (node (node (lf 2214830101) (lf 3482023) (lf 2214830101) (lf 2214830101)) (lf 66524279136281) (lf 7449862223) (lf 68726792478765)) (node (node (lf 2886000675) (lf 12482723847) (lf 2886000675) (lf 2886000675)) (lf 106115557187765) (lf 999917878962077846) (lf 8121024568)))) (node (node (node (node (lf 1597575) (lf 210015244632126) (lf 1597575) (lf 1597575)) (node (lf 8412490009117514285188) (lf 16912539772) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 34638576148527) (lf 9150593986187843240088)) (node (node (lf 1712273) (lf 3391773) (lf 1712273) (lf 1712273)) (node (lf 129204361715875) (lf 100067638165556) (lf 129204361715875) (lf 129204361715875)) (lf 11953868503918561476612) (lf 123710025162959)) (node (node (lf 10330428896601853558792) (lf 3178833) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3959840803) (lf 126458065109076) (lf 3959840803) (lf 3959840803)) (lf 12175256455500821782594) (lf 66527500755017)) (node (node (lf 2214846487) (lf 3441023) (lf 2214846487) (lf 2214846487)) (lf 136901614297257) (lf 15101206735) (lf 13503516619794991923246))) (node (node (node (lf 581639) (lf 2040001) (lf 581639) (lf 581639)) (node (lf 127005338443943) (lf 14228267092) (lf 127005338443943) (lf 127005338443943)) (lf 140200686117039) (lf 999920078253801626)) (node (node (lf 29138736029715) (lf 3195179) (lf 29138736029715) (lf 29138736029715)) (node (lf 11611234469) (lf 109963377180726) (lf 11611234469) (lf 11611234469)) (lf 56630687883331) (lf 1843297)) (node (node (lf 7969822186296669536392) (lf 3440987) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103915996881045) (lf 136354072559706) (lf 103915996881045) (lf 103915996881045)) (lf 5436448843) (lf 15638241481)) (node (node (lf 12819095703) (lf 12885426181) (lf 12819095703) (lf 12819095703)) (lf 11584834534455804051498) (lf 1531274456545771588) (lf 9372022478413690945710))) (node (node (node (lf 368669) (lf 3514795) (lf 368669) (lf 368669)) (node (lf 89464347826477860678582308) (lf 17046839422) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 35738356260921) (lf 105180088500219139439820828)) (node (node (lf 6641530511650192507012) (lf 3522871) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228243495) (lf 123157785346106) (lf 4228243495) (lf 4228243495)) (lf 8486466157489772093574) (lf 7181492323)) (node (node (lf 120409073901723) (lf 3178857) (lf 120409073901723) (lf 120409073901723)) (node (lf 101167352037526) (lf 138553901154406) (lf 101167352037526) (lf 101167352037526)) (lf 15906480325) (lf 13355938164705535475786)) (node (node (lf 106113677910169) (lf 16912523388) (lf 106113677910169) (lf 106113677910169)) (lf 33539064504349) (lf 1540282755446358086) (lf 2040037))) (node (node (node (lf 1433745) (lf 3326223) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034107016) (lf 139648178307096) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 7121298999747529801888) (lf 69825498701915)) (node (node (lf 118209782161559) (lf 3440961) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737416605737) (lf 138551351017536) (lf 35737416605737) (lf 35737416605737)) (lf 114912455614601) (lf 61029942616135)) (node (node (lf 6241361941) (lf 3506547) (lf 6241361941) (lf 6241361941)) (lf 31339638497305) (lf 16040730831) (lf 15906726093)) (node (node (lf 87650737709102135901454371) (lf 13422362631) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103916399665325) (lf 136903762043093) (lf 8121024568)))) (node (node (node (node (lf 873787397950718084) (lf 17114718399) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 11274616849) (lf 1368103) (lf 1368103)) (lf 69823216705567) (lf 52233044189259)) (node (node (lf 3422724115) (lf 3359011) (lf 3422724115) (lf 3422724115)) (node (lf 1053937981860438178) (lf 116560312827956) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125907840311491) (lf 122610245099727)) (node (node (lf 119307280507029) (lf 3391829) (lf 119307280507029) (lf 119307280507029)) (node (lf 33538930286643) (lf 139652204838996) (lf 33538930286643) (lf 33538930286643)) (lf 129206509478091) (lf 1621353597059530792)) (node (node (lf 4228112411) (lf 57349) (lf 4228112411) (lf 4228112411)) (lf 101716973658265) (lf 8265082710607389065360) (lf 16040943791))) (node (node (node (lf 1630343) (lf 3162371) (lf 1630343) (lf 1630343)) (node (lf 127005875298467) (lf 15033171985) (lf 127005875298467) (lf 127005875298467)) (lf 140200551866551) (lf 1810525)) (node (node (lf 46731190542357) (lf 3309873) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685025453) (lf 123157516910646) (lf 12685025453) (lf 12685025453)) (lf 113812943986883) (lf 1585320401457250336)) (node (node (lf 50031738724379) (lf 3342687) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638441930775) (lf 126458870415456) (lf 34638441930775) (lf 34638441930775)) (lf 6241787981) (lf 16712016041)) (node (node (lf 1318945) (lf 14362001413) (lf 1318945) (lf 1318945)) (lf 105016045559963) (lf 1531274456545656852) (lf 1958065))) (node (node (node (lf 1286289) (lf 3326217) (lf 1286289) (lf 1286289)) (node (lf 101716168335525) (lf 102264782405656) (lf 101716168335525) (lf 101716168335525)) (lf 35738222010401) (lf 121510733455565)) (node (node (lf 7822230220957885309060) (lf 3277113) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702695) (lf 136351925076026) (lf 11879702695) (lf 11879702695)) (lf 57729259987013) (lf 7181459491)) (node (node (lf 981886983952629915) (lf 3391851) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 35737953558581) (lf 139653681234026) (lf 35737953558581) (lf 35737953558581)) (lf 5436465227) (lf 131407411765419)) (node (node (lf 123708011454617) (lf 10200743943) (lf 123708011454617) (lf 123708011454617)) (lf 35738221977645) (lf 1540282755446259734) (lf 2072789))) (node (node (node (lf 1695879) (lf 3277077) (lf 1695879) (lf 1695879)) (node (lf 58827831894059) (lf 105564391079976) (lf 58827831894059) (lf 58827831894059)) (lf 5570617411) (lf 69825498701903)) (node (node (lf 118209782210711) (lf 3195205) (lf 118209782210711) (lf 118209782210711)) (node (lf 11879702697) (lf 119860189937736) (lf 11879702697) (lf 11879702697)) (lf 128107668906181) (lf 13208337187768711561254)) (node (node (lf 10537361557) (lf 3187075) (lf 10537361557) (lf 10537361557)) (lf 66524816023593) (lf 14966972615) (lf 16980484325)) (node (node (lf 93469629776035) (lf 14362402902) (lf 93469629776035) (lf 93469629776035)) (lf 9298023808194401697964) (lf 123709622509721) (lf 2072701))))) (node (node (node (node (node (lf 548883) (lf 1711436585126035516) (lf 548883) (lf 548883)) (node (lf 99517145063587) (lf 1867911) (lf 99517145063587) (lf 99517145063587)) (lf 1564735) (lf 119311307448473)) (node (node (lf 139273) (lf 3293463) (lf 139273) (lf 139273)) (node (lf 96218878664867) (lf 123156577386536) (lf 96218878664867) (lf 96218878664867)) (lf 13624729795) (lf 69825364418639)) (node (node (lf 1253401) (lf 3227975) (lf 1253401) (lf 1253401)) (node (lf 12953460905) (lf 136352864600136) (lf 12953460905) (lf 12953460905)) (lf 8560262138234951729288) (lf 130857454854342)) (node (node (lf 14832378013) (lf 3441021) (lf 14832378013) (lf 14832378013)) (lf 101717107974313) (lf 53331750412361) (lf 69826438324327))) (node (node (node (lf 1122437) (lf 2089209) (lf 1122437) (lf 1122437)) (node (lf 88858040197222780681601030) (lf 12215001142) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691405495) (lf 12765570287955625000986)) (node (node (lf 3422773267) (lf 3162407) (lf 3422773267) (lf 3422773267)) (node (lf 7315234859) (lf 126455917625396) (lf 7315234859) (lf 7315234859)) (lf 8412670172895966150788) (lf 140202699579599)) (node (node (lf 119309428007063) (lf 3408215) (lf 119309428007063) (lf 119309428007063)) (node (lf 33538930286613) (lf 128657222615126) (lf 33538930286613) (lf 33538930286613)) (lf 129206509461699) (lf 16712016103)) (node (node (lf 10805829787) (lf 10201636888) (lf 10805829787) (lf 10805829787)) (lf 9150449853405433594024) (lf 6107619411) (lf 17114718383))) (node (node (node (lf 110512261243017) (lf 3260675) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486322024707295297670) (lf 15436226662) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 7084410014100092207262) (lf 53332555767885)) (node (node (lf 86321931657363) (lf 3424565) (lf 86321931657363) (lf 86321931657363)) (node (lf 1433647) (lf 138550679928886) (lf 1433647) (lf 1433647)) (lf 127008023060679) (lf 15101321433)) (node (node (lf 102815008792731) (lf 3514795) (lf 102815008792731) (lf 102815008792731)) (node (lf 11437260579116744491030) (lf 15436906598) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14027432139) (lf 61030211084387)) (node (node (lf 53328528777241) (lf 1867909) (lf 53328528777241) (lf 53328528777241)) (lf 855787295844155546) (lf 14832804037) (lf 1908913))) (node (node (node (lf 918828892453732484) (lf 3293453) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716705222821) (lf 119856968712216) (lf 101716705222821) (lf 101716705222821)) (lf 12953575613) (lf 123709890928797)) (node (node (lf 84022336846697872777953286) (lf 3277117) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040452267) (lf 117660629778496) (lf 16040452267) (lf 16040452267)) (lf 12101424440460528091144) (lf 15906676901)) (node (node (lf 1946378261) (lf 3162479) (lf 1946378261) (lf 1946378261)) (lf 35737953558553) (lf 7449731147) (lf 130857655943338)) (node (node (lf 2617548835) (lf 12080701492) (lf 2617548835) (lf 2617548835)) (lf 68723570810925) (lf 122060287959238) (lf 1135043460841767092)))) (node (node (node (node (lf 1597573) (lf 2089087) (lf 1597573) (lf 1597573)) (node (lf 125905692598437) (lf 16643981319) (lf 125905692598437) (lf 125905692598437)) (lf 69823350956087) (lf 136904298930329)) (node (node (lf 1187977) (lf 3195163) (lf 1187977) (lf 1187977)) (node (lf 129204227498147) (lf 136350717116456) (lf 129204227498147) (lf 129204227498147)) (lf 46734412128323) (lf 123710025195727)) (node (node (lf 31338296188949) (lf 3162443) (lf 31338296188949) (lf 31338296188949)) (node (lf 3557187619) (lf 119860995244116) (lf 3557187619) (lf 3557187619)) (lf 58829979623499) (lf 1071984270166769830)) (node (node (lf 8117414157133615939732) (lf 3359103) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288719513) (lf 14027448525) (lf 69826438324271))) (node (node (node (lf 73735) (lf 2072801) (lf 73735) (lf 73735)) (node (lf 100616656707747) (lf 12886089792) (lf 100616656707747) (lf 100616656707747)) (lf 106115691372719) (lf 121510733373595)) (node (node (lf 10403111059) (lf 3457321) (lf 10403111059) (lf 10403111059)) (node (lf 7315234853) (lf 139650057355316) (lf 7315234853) (lf 7315234853)) (lf 47834058006599) (lf 9371954918371161194654)) (node (node (lf 6789122479188201341064) (lf 3539287) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363464594523139899412) (lf 123159932829786) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1053955576194228418) (lf 136904835915945)) (node (node (lf 10671579287) (lf 12214255621) (lf 10671579287) (lf 10671579287)) (lf 33539064487979) (lf 6107586579) (lf 140203773485231))) (node (node (node (lf 237585) (lf 3416479) (lf 237585) (lf 237585)) (node (lf 57727649128487) (lf 16912449553) (lf 57727649128487) (lf 57727649128487)) (lf 9371810785588483047582) (lf 68725987057693)) (node (node (lf 99516339658901) (lf 3424567) (lf 99516339658901) (lf 99516339658901)) (node (lf 3154468903) (lf 116560715481146) (lf 3154468903) (lf 3154468903)) (lf 127008023109831) (lf 15101304993)) (node (node (lf 120409073885339) (lf 3457383) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015642742935) (lf 17047519358) (lf 105015642742935) (lf 105015642742935)) (lf 14027432133) (lf 59930565173291)) (node (node (lf 87046200935750735069642768) (lf 16643981317) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738222026805) (lf 990910679573102740) (lf 679987))) (node (node (node (lf 647215) (lf 3244303) (lf 647215) (lf 647215)) (node (lf 8560081976655523119240) (lf 128653061865496) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115557105825) (lf 9298167940976408625308)) (node (node (lf 118207768879251) (lf 3350935) (lf 118207768879251) (lf 118207768879251)) (node (lf 8781505959783715651750) (lf 126456722931776) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128106595147973) (lf 1892455)) (node (node (lf 4093911069) (lf 3359091) (lf 4093911069) (lf 4093911069)) (lf 35737953542185) (lf 14027448523) (lf 1639370194860736556)) (node (node (lf 3422871587) (lf 12483354682) (lf 3422871587) (lf 3422871587)) (lf 106115557187757) (lf 122060220711062) (lf 991288)))) (node (node (node (node (lf 1335443) (lf 210015244501054) (lf 1335443) (lf 1335443)) (node (lf 8412526037914533249156) (lf 17046683655) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 34638576148511) (lf 9150593986187843141784)) (node (node (lf 1204243) (lf 3490077) (lf 1204243) (lf 1204243)) (node (lf 129205167055019) (lf 102266661453876) (lf 129205167055019) (lf 129205167055019)) (lf 112713432342723) (lf 140202833862871)) (node (node (lf 10330428900450345582600) (lf 3211601) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3959840787) (lf 128657088397396) (lf 3959840787) (lf 3959840787)) (lf 12175328513094859710530) (lf 66527500754985)) (node (node (lf 4228128799) (lf 3473791) (lf 4228128799) (lf 4228128799)) (lf 136901614297241) (lf 123709085556937) (lf 16040943847))) (node (node (node (lf 1122439) (lf 16711950529) (lf 1122439) (lf 1122439)) (node (lf 127005875314855) (lf 14362001425) (lf 127005875314855) (lf 127005875314855)) (lf 140200686117023) (lf 122060556427418)) (node (node (lf 46730922074131) (lf 3244331) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992683) (lf 116560447045686) (lf 12684992683) (lf 12684992683)) (lf 56630687948871) (lf 1585320401457348688)) (node (node (lf 7969822190145161576584) (lf 3490139) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 846777897163456660) (lf 138553095848026) (lf 846777897163456660) (lf 846777897163456660)) (lf 5167996997) (lf 15638241449)) (node (node (lf 14966579351) (lf 12885991488) (lf 14966579351) (lf 14966579351)) (lf 11584834534455804051482) (lf 1531274456545771540) (lf 1958125))) (node (node (node (lf 630813) (lf 3547567) (lf 630813) (lf 630813)) (node (lf 89464347826477860678582280) (lf 92369177608216) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 35738356260897) (lf 123709890978005)) (node (node (lf 7822122132367603810436) (lf 3178809) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449468967) (lf 15302344762) (lf 7449468967) (lf 7449468967)) (lf 8486466157489704943750) (lf 6913024067)) (node (node (lf 120409073868947) (lf 3228009) (lf 120409073868947) (lf 120409073868947)) (node (lf 855785096552431766) (lf 139653412798566) (lf 855785096552431766) (lf 855785096552431766)) (lf 15906611405) (lf 13355938164705535475754)) (node (node (lf 123705863954585) (lf 139271) (lf 123705863954585) (lf 123705863954585)) (lf 68723570860085) (lf 12617996332616565440534) (lf 2040021))) (node (node (node (lf 1695889) (lf 3178773) (lf 1695889) (lf 1695889)) (node (lf 1400875) (lf 98967321215016) (lf 1400875) (lf 1400875)) (lf 1597507) (lf 53332690001999)) (node (node (lf 100615985488019) (lf 3522881) (lf 100615985488019) (lf 100615985488019)) (node (lf 11215908654132681342992) (lf 139650862661696) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 128107668906183) (lf 61029808365607)) (node (node (lf 6241624093) (lf 3539315) (lf 6241624093) (lf 6241624093)) (lf 66524279119913) (lf 13893198023) (lf 15906726061)) (node (node (lf 11208532131) (lf 14227767303) (lf 11208532131) (lf 11208532131)) (lf 103916399665309) (lf 119311441764505) (lf 2040041)))) (node (node (node (node (lf 73733) (lf 17114587327) (lf 73733) (lf 73733)) (node (lf 56627600613411) (lf 11275477032) (lf 56627600613411) (lf 56627600613411)) (lf 69823216672815) (lf 51133398278171)) (node (node (lf 5570207763) (lf 3506467) (lf 5570207763) (lf 5570207763)) (node (lf 1053944579064430763) (lf 117659824472116) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 117111747322053) (lf 140202699612375)) (node (node (lf 88520954929289) (lf 3424597) (lf 88520954929289) (lf 88520954929289)) (node (lf 31339638579221) (lf 119861129461846) (lf 31339638579221) (lf 31339638579221)) (lf 120410282221763) (lf 1621361843598065704)) (node (node (lf 6375596059) (lf 139269) (lf 6375596059) (lf 6375596059)) (lf 136901614280873) (lf 5839167571) (lf 17114718439))) (node (node (node (lf 40134926082057) (lf 3187075) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875364007) (lf 15033573472) (lf 127005875364007) (lf 127005875364007)) (lf 140200551866543) (lf 53332555817045)) (node (node (lf 46732801155093) (lf 3162419) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992677) (lf 15302311990) (lf 12684992677) (lf 12684992677)) (lf 118210990497987) (lf 1585320401323032608)) (node (node (lf 50031738707987) (lf 3375457) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339772698647) (lf 128657893703776) (lf 31339772698647) (lf 31339772698647)) (lf 7315529805) (lf 15638012073)) (node (node (lf 35736342749209) (lf 14362386518) (lf 35736342749209) (lf 35736342749209)) (lf 103916399583387) (lf 121510599237829) (lf 1941737))) (node (node (node (lf 1679505) (lf 3178765) (lf 1679505) (lf 1679505)) (node (lf 92919941079177) (lf 105563317338136) (lf 92919941079177) (lf 92919941079177)) (lf 11806208975238779568176) (lf 121510733455517)) (node (node (lf 1237015) (lf 3359035) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 138550948364346) (lf 12819243183) (lf 12819243183)) (lf 57729796874311) (lf 15906709733)) (node (node (lf 981886983818403986) (lf 3441003) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 31339772813353) (lf 138555109113976) (lf 31339772813353) (lf 31339772813353)) (lf 5436465223) (lf 130857723322570)) (node (node (lf 8264866511433774596240) (lf 10201653272) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738221977629) (lf 12617996332616565440534) (lf 2072757))) (node (node (node (lf 1433759) (lf 3162391) (lf 1433759) (lf 1433759)) (node (lf 58827831861283) (lf 109962437656616) (lf 58827831861283) (lf 58827831861283)) (lf 6644359235) (lf 69825498701855)) (node (node (lf 6715326495144419672198) (lf 3227973) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953460911) (lf 123158724870216) (lf 12953460911) (lf 12953460911)) (lf 119311039013001) (lf 13208364209916567142438)) (node (node (lf 12684861595) (lf 3219847) (lf 12684861595) (lf 12684861595)) (lf 66524816023577) (lf 16040714439) (lf 15906676941)) (node (node (lf 1351717) (lf 14630469639) (lf 1351717) (lf 1351717)) (lf 9298023808194401697948) (lf 136903762043081) (lf 68726792364093))))))
set_option maxRecDepth 524288 in
private def p2444370 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33c61eb880499df0da43f74ced8e261faa675c7130fe133a6624880499cf200462488129017327c4054ce58d72338e4028ce197ee2502654c0f518d9115e22b86b8901732a44054cdf83961ae2196c0bf0659337611186fa97e3088c3e886fb17e225c266dc34119b32654467c97b119d335e4ca894d92f6253266ac0f5071e04da42cc0f5026d202e405805f00ba19bc346866c901701dc039880b0d661b0442c480b80be0174405866f0d2219b2668c92d128e234a5d2c927130a25c2492c091011e0d6c1bf8137143521664928a4d10b20244047807700e6017c02e86c30d6619bc4128a2f0ac6286c647813697472e8c66249258faa290a42cca350ce218f402f805d0d8619bc42c87d31499216651c80df0b3e0254048808f174a1764059892519a62164511891b017e16d46328a1b091628bc09c83a306b63342669c7e3148533463f88a1f0e261c6c2858a30974b167c5d24ccf81c21762666c91b01c2216449285d8998f331c1954ccb8f0a1f22664c59f0b69331e61e88c2998b167c2db4c998126023c1ad836d1931330e11e8710998308f43864cbf8a5e18ea47bc99b08c2215e42b88f6997b14bc31c4cbb8f0e1be265cc679102532de6108806996b1e1c37d4cb38b5220f2658c0e108120d0a657c5a30b4a2e3a656c8130f0a1c1a420c97f10812e4e5c98070855b0ab4154846499571d643ab85390a2932a63ed8a42994f0dcc18683cf06513296398870690bf217c02d4ca3993e28d2650c09301220d6c1b18475084e289a64fc7e1148532761b187ee99371f8c51187d5149a024c04787eb0e261c6c38a8a1f148e1fbc1ad8363193309cc11b8a26992f167c64ac0bf0b6d20fe41c8a2e907b20fc41e4c938fc6288a648c4b30ba9323e1ad87ee991b0f844024c8b86ee1fc2644c0bf0655321e038879510e624ec4b54c8584f209fc3138625027a04fc289850f171d243e4be890e87ff12142a484a687fb0ffc03083fc931f20144c08859131e2e12641c38d190308dc1394c7f8f4631f611d870898f70e341a84c57899e315a63cc553094931de2668c750e0e17bc3d187a101fa021263ac01b099a1c1c38687a30481256e33a8b348cc717a427985ee8cc3198c3304621900e260442c895b12de1d5431087d083bb0e8c0ee813698e713143834c718e361fc2637c37d0fe931b62fb85ea98d70df43f74c69898e17aa633c7290e11274e4e987db138931961b987ee98c7166c2844c61840e317e116827098bb1c6c3f54c5b845e0d5262cc7150fd5315e3d0870698ab1cac3844c5389521c42628c21d0681313e20c8c18989b30144de4c4b900231265ea8980988f19e4622c40f102d310e60c8c419786175261fc97b12512e8e5d185d4987b26444924c3b80e2108c438896911d530e625986f8986f0de43f74c3590fe25f444c456386fe1fba2b0c5610ac52ff6012802117f92fe61cc8bf8927b0db43f74875927a2136038884d10e930ce1eb83b6923b24744c2894098630f341e24c2f8906134a616c791102530ae25485ee9853055c1e54c278efe019a458c857116122b64bd88ac984b2dd44024c2388662faa5bacb75118d30865ba891e983f109c1a94c1d846e1c2260dc43d0789306633c8816982f131c3834c159026304e5ea893e98230ba404248559246201442a898a97372e6c4c74c0f918a23ca2b1c563102523164c288c4981b1a342f448f18f0e1c02465c8cb132223c2446c97d111917ee2fd85e89817205c2b68814981301c40a1886d111f25fc447456b8baa15ac4094c0790b2263c40b4c05804a0084601c59f0b7122be1e8880490a7214c4574c018fa2230c4c8896e97ff1a74294863a97fb19242de4bfb899a17ba5fcc30708e92fde4c28982909f1904427898310092fd65ea88c297e708dc1aa4bbb804a00845dd4bf1909e252a5f7c675102d2fb633885e897d70e141a94be98e2e1fc25f3c6a10bdd2f961ca835497c714ac31d4be18cae18da5efc38706a92f7642a892297b7248c464c94711912f664c2891c97af0e64108826c97ab26444c74bd3860e09b25e8c69f0bdd2f3e3208804979b0c1c13948a992f222a25e5c3b511bf216446f4bc988660d625e3c02300420cb25e2c4a30a15243642a890c978724a44bd89949783273c3ea89c4977f131c386490792f2241a5dec6d50fa12eee2d085b8917325a445c4949861a0f5c194485193222522084c30b131e265442c8851118623c4467832b08c204241a14bb988f614dc28a8493121e25f447d4baf8afe2eba5dbc7b30afe02125dac2990ecd2ece3cb8766976326444ad4baf85da02125d6c57b0c652346468894f92da253a5bccb7900112eae22086a910412ea60ab8636974f03841a14ba58bb216dc5d1cb9b12492e863198b9f8aae1d7a5cec84f118a0caa5cdc859123519863308066973310fc1e54b978ec21d9c161854d00cd2e563cc8760972721b4421c05b1086218241ec83d00112e462958764971f002402d883d12fa217a5c6c99111952e2e2948b898d4618ca5c3c3ed07892e1620c881497070f844014b81898e179a5bfc4bd16fb14942444b7b878218da5bcc071108225fc4364b7790da01c25bac851130d2dce242875e96e30e4c09b4b6f81ea17aa5b6c2370e192dae1b98ab296d32acc1be8a7896cf2d94559837315292d961b183691531) (ReplayFast.packedGroup 6 0xda026c02b185d012e013804c8093009c0244045804e012a00fc087003d01060438040805f021c022401f805e007a020c02f008101160178044802b0054042401380260212008c011010900764fe801c92f727e400e497993e600724bbc9eb003925d650a801c92e7280c00e496f942200724b4c9e7003925664ef801c92af282c00e4947940e007249dc9e3003924de4f7801c91df276c00e407b80f6007203cc079003900f601e801c807700ec00e4037806e007203ec07d003900e601c801c80b723bc02d400991de002242ec8ef10b901c649d8070909324ec42448879276221a432c96910c9212e4b4884a908f25a4423493392d22562422c979108924c64bc895691b725e446d48a592f22292441c979110521ee4bc887a90b725e442d491192fe244245ac97f1169228e4bf88a290f325fc43c487392fa21ca474c97d11d122ce4be88b2914f25f4453487f92fa21fa44bc97b112d24b64c28d2e82f326140bc48f9930a24ca470c98511c122564c8889490e3264443848e5932224c2460c8f911c9222e47c888a90d3251c43448bf928e24da44fc94712591f464bb87d0913b25d43e8489792e61f4244ac96f0fa10c66460831890e722fc18c41f5913e07d2438c89d03e905e644a817890d3225c0bc407190e601c2432c87100e1016e434805a90c7218c02d484b90ca016a004c84b001121264248008908f211c0044845908a0022084c361021131de00a8c7698eb005463a4d3f8fde2d0269dc03d1a7d23c636a88f09a6b00f469d4c79874a35a25dcc38f1a692ede01e8bb681d300c407442f781160bda0e6c0890399073e04481ce818b0084062420580460812073c03101cd08a60198228844f00cc113422b806608aa25cc035097112ee01a84ba892700942494495804a2ee2021c0250929007e00f80428083007c020458b811a162a022c01f0089030e01080c2985f0ad46b8459d807a30ba016c02d18f1135e01e84d689a300f426844d5807a1352269c03d09a5013601b804c81ab02542ce40298052035206cc02901b1035e01480d681b700a406d430981260c220f1c09103c5012601b8048809700dc02541df8122077a5d7c03d175d03fe01c80fe820300e408041038072040a122c03b0489090601d8240820b00e408244a5805a129206ec02901b9086e015821a83c302440f042478076091a121c03b0485129e01684a6843300ac10c42158056085210bc02b042d084e01582129ab702446ad4d73805235ca693c5491a4d0ffe01683fe9b6b081c106829c9b67072c1b884609b6306343378daf80ca10126d6c047026d2ef6267871092e326144b88bbc9b472c6c3ed8b129aa32c4c6a888351632109c6d14dab808e14226d4c361174d369e60986bc92db35f458c496192da25826d2c047027136864878514918f25ec463495d930a25726c7c5710e0d21b63f78b1890c3364c3c6807110da25fc4308da11b1d354641a8b19162635446d1cab70fc6327454e4da18eda1dac02d4d9f85120bba6cec49b0911366e0d983c49b33169c5864d978eea1ddc033486b90d601c26cac2b9053935666ac8a629b27193c6c8c3e91009363e401880107d20f9c326805a85af0b6416b83409b1b10846c5c67f102d362605d83e90655361e20f8b929b0b05d4195486780b624ec4334d838d02169c2ea4d8183161b4a6bfc641161d35f63ea8b129af72fdc4934d798952179a420c841001135de33885ee91ff25e447f4d75879a0f0a47ec91712fe23f2494c5a712f624a42ec4d73815a05f406d4d7183f208626b7c047025d35b60de84749ad707ec1e14d69808e184409b4d678c8220026b2c0470a15358e11286d90df535863c388129abf0a641e14d5d8d3e20826adc1a702f6077a6a8cd51106a2c626accc371539355e62c8af89aab169c5874d53986e298a6a8c38d06a208dc58a822f0466307c4fc8a3513761fac389871516262be43f18a9d186e298c07680471a6a007404284bd0936353e2c985049a9b12f424d8506972f0f2c1e1817f172d309e3c08c26920725f44814d4b846e0d426a4c31308320eda6a3cb85102a35162068ab2889708f41ac4449889601fc2244d1b930e250c3278d1b1009350e2108d418d12205a69fc4d10ae234f62bf87c89a7710ec5d74d3985ce0a72236c46d08ce0d4269bc1b9089934d621880f106a534ce1b283131a6310241a04d2f92e21f42608c03b182134b6186830b156134ae50880849a5306d42f7486b92fa21aa693c4850a5d2e963e88ba50ba9259e4be89669a4712a4691488580e2039c43889691109349618683289a47037c2ed4d21887a0d6268fc7970e0d347661085b4923f25ec48f488992f6222268bcd17132d34661858c8d06ba3462485c97b1215346e0b786b899bb1b543c38cdc9a33261c467834291ab23e446a4d17929e1be268ac019015e32fa689ca1b01ea289a688c7850ec1343e1d18474930726144c14d0d8966175437c894f1255342e66b88129a1320044c38d0792f624a42ea4d0584621c224c1c9831001340e4198a4c978b02540478bc49a0312a42ea49238272286a464c92311920caa67fc48b0b6933f6206881499a303841b38ccf081e33441a1486f90de01c267dcc59148d33e626f86b699ef101c23a4cf598261ae264cc3811932287a4a2c947128933ce00c8157197d)) (q (ReplayFast.packedGroup 6 0x256e624881690db1924678898117aa1fbc4ad881683372f1c43640a1833602840a14eb5911e050a759c655109624e2758c013126d3abe00989689c570c341eb8e2a9d1732744d74e2b9b26261c4c088c711be38aa5e5ca331372186c18683d71796205c4ca8993118e233c5fb88e1068633c41db819b0c9a3a2a5e5c9f7146626e430d830d0cf22f2c7568b0d17ee298c3018bec9b13364c5ba8d889d5b19f433f830d07ae2f2c4c38981118e237c5ea832b076e0ed440a80b518112f2e33e867f061a0f5c67888030c9a2f2c421886716ee258c7568815132a264c46388e11d160eda756c78f0edd2f2e1868bca9d57262c4a286b89bf319346fc4ea98fc22a22753c5dd0baa02940734ea5813216ac2ec4ea38f0e2d4a750c5870d793a7e1bb8e869d3b1f5c5194e9b8fae35f274cc74f05053a5e55b8a631ce62c3274ac4a30dd93a4e69283d31d2308045c74e8f8b5602842ec4e8d90ce258c3b74e8b861a0f4c195884b0136224c0a14e898fde3a1e58c8e858fc22d2a741c1970d713a063f78e7f96c239f63ea8b4e9cf70c344c38981118e225c46f83b7076a07cc3a9828300aa080c0a180b9065d2f2e1e982a71796230a73cc3771a7d39de7398ae69ceb03041974e738c063802738c67d0cfe19246788987118e247c30d830d07ae397c50e89e110d62ddc450888f1cce050c02a80c1065e39be0f482049cbf186c72f4e6d861a38c419580b90285397e3248cf1130e231c48f830d07ae2ff472f8377141e292c5bb888f1cce050c0608e6b865e16dc734c2011cad399e2d280b90b6d397e3248cf1130e247c5fe898b128a26045ea88c7061a0f5c3f78d251c620f4c1958a0f1496080405c8e5e9ccb1f5459d456b8d0e15aa620c687188230b2731c7d515d939866fb8a829c97101c7254bc78c9233c44c5894513022f544c388c7123e106c20e830d07ae349471883d3178e0cac10080b90fde283c5258e5f891e390633e8e40891f21ac2478b769cbb1ca460b448f90be123c4204e5b8cf238da72cc787167d395e2d185a5108139564358b7710de211442f8e1d091d394e0fd829a97db23344c98343102e037c5f64e3b879e38ea728c59f1659393e57b8409159131a63008c689c9b08f42678e2c9c9719e46fb8b289c930edc09d86369c8f1f6c5024e458fb62902721c7db1695123e2d1848f0b6937263f78b4a85af0d0c16b8dc901d139062b086b69c7f1f6c5764e3d8b461b6c44b4e3b817e36cc607832a9c730a3c3b04e378b3e176271ac3cf03861182719c59f112d38c618683d51c5f03041954e2d802a004401d4e2b8656059c1db41939336215c4c988e1132a231c186840d079e064a604c2d3181138a62bc8d269c4f2ab4712c7db1549388e48a858a9c432d0c3ed8b3a9c3f122c2dc4e1d8c96191c4214e1b86ee0f4e18683d29c33384470bcb5f1c2b1f545a64115822a222c4a94caf8402080c6574e1381ea0e3c1a94e118fb61f4c5a5455d8aba145a707c5a30b4a20f2706c6471bf1382e54887db151116be2d788449c1329145048b929c0f1c6c5804e0589b61ada701c5f71c0303d42f44dff8db616b44964dfd8442087c5bc4dfb86e61fb26fcc5890d6d37de07a835287a70f4c6fac203065137362cf89951332247c61f8dcd112d37ce4a286b69be32f0c4094def817e18fc2db4ded90ae266a6f5c31306ca0d020c9c32b076e36cc23081650136064c0a180c510f622426f4c4190685379e36a8787125a37964c988129bc715fc2684de18e421c1a6efc57101a9377620e841b1725376e06f83529bb304fc5c74dd7908222040734dd592d61e526e9c08d01121af26e8c7270e0d373e59d8b230ce62cc26e6c9450baa11fc35b44bb89260024480447f88fe157c2db85b50172136c29d84ba9b970c344964c8591ca2ec464287569207211444844bb892623ec481883d0db212ea6e4c88310dd371e4968992986b065409e813f039a30d40734dc5839a370e425889a9b832a843398a9e9b7f2c445878673161936f644c81cc9b77169c2ec4db98fde36de6db837d06e629da6dbca7d06ee2a626b8c7ef1ad335a41b58377152935a653b836314f135161bb87ee9a5f34bc6a28b2f0d022c826a2c6750cf22c7a697cb45165a19cc59c4cb586260d02617c28b0ec528565a086411669284635386a90029282e2b9857d0a1113f614c8b9689f313e427e87c8940f25a44bb8cef12e9280e5018a790702296a501c36d06d6295a4fec2e705d607f24fcc23b0e2127ce14c8d970ec127be6cb875e93d7020c2bc876712fa0a6a4f3c7290e0d278e01e80390bd5040e0db810293bf15f426b49d58daa32d24e1c9d51385276e20684191565275640b89bf1a89272e0d9815893872b2c6228ab0937f106440b46af80fe1aca355c6af01021aaa4ddc7b90f7e1d7a4dbc1b70201140e24f8502936706dc082404b811e012a4d3c9a714f20d9c52b49a786f60d9452d498596761904598480b901619744c249a381f60d4a4c8c03d00761c424bdc1f912f52616315865f12fa019a4bfc40906ca117a4bec75f05721d9a4bdc2b5042500764df801c92f326ec4bd4977936e25e24bac9b112ed25ce4ea897492df270c4b9496993a225ba4acc9ad12d1255e4d38958928f272c4ab493b938e251a49bc9a9127523be4d98936810b268c4774037804e) (ReplayFast.packedGroup 6 0x23242dc4efd8906135a5cecb9d11993bee1e582b708093be61e282b707953bde16781ed05013bd63e683289de710f41e1496f947e004c008896e9de318dc31d818d0a96019a771c03510863b8a777c3d70c862f6e1958bdb0b6d3bb635387b110413b9e0d780fe9dc715a40d28b769dab1ce4767c0470a0d3b2e009801500713b263418c2c9d871f8458c4ebd986e2d2a756c40d105a351441c8af29d571e5c3844e99907220b274bc68310253a263408b229cf7120c2524e778b42189a0f5c1eb040924be47189951ced222e445892e9cef0ed43a588149b8726044728624918323044c64bdd97ba2272644c371191121d62cf8a808d1721d43454d6d890e15dc26844e5892213925c0c0350062176a48cc05b12312dd61bb836f15e5288e2fc8b80905b2dd45578a77154620b45118835153210346e186710cf22a7c6b688af131a2fdc42b8e7514b239cc75e83651529370e41a8a99081a2a8c6e188169ceb0dec7654dc393262fdc4578d6d8c923b3a1edc64f07b62012021c04311fe218a670cce11001288e41687fd16ea2abc551883b1ada19c433c8a9f15563b4c5118d709adb35b45558a77102e264c4cc8bf7128a3b4c38d8a9b08a62aac51089ab154629dc38b8aa71cea1e8c3d08ec31d762a740c886490fde2014400838107b20f6c6e14e7594ee2aac38b8aa70e261fbc6b4838114b21c244f3823f098a2ee475d4d6d95562a8c20c8a951ada19c433c8a9f14463b4a736c2af1005288e5118a770e261c6c38b8a9b154e131c63b8cc10bde03ec4ac4d6d955629dc62e8a9b1ada3b4a735c76d100535b62038aab154639ac3c287bd10263b0c4c98999153a2fdc4a286490fde201435c835b079a35b2735c419152a29dc5558717154e1c4c20389ad0e12279c11e823f098213144c88ebb01ee38ae6478352905b2dd4556882d1c5539a62188ec89c572dd45558aad1dce2dd43f78aaa9b13088c65a4d018db2087c37d4b7580aa2dd45a74bcb99c21afa5baca931a8a1f545b04a799d5633c2255c4ab1d3d095e04c80e8810f0b2c12b405580aa021c73241f383e63a620b6c8c70655021e02a830d1cd20f5c0438a1d13c23b54540864919e2261c4c088c711be2f540b68bc7076e0ed440b8c19181620540cf82d30ce22a0c5bb888f1cda20d453e811706ba295c7398a7892ff167c680419397ee23320b6c40d106a29f2043ce6907ae01541868ed502da2f1c41a80870326192467889871302263446788df17aa215c1db88171832302c40a819f0ce239ac6c4808b145a25fc7714193810e2f1c5728b0f06de064c715881718322f2c3388e96810f0f5c1868b7506ea2f1c57280870326205a735c031006627744fd83471ce627a26c4c30d1302237c1da82d3076e261c4638e8900e221945bb88bb112639ec2d28e570286080473a4b758c923bac4dacb7519e1021e1ba8087061a36245e389b913ee3ab20b6c3d7061a107420d840d106a2b944ed89b5145a27c43248cf1130e26044c5891f118e2f544a28eeb14be39047668e6b02da19c433c8e769dd70dd46444ee3943228947398a369db32dd419540879466192405f80869dab1f5c02a4d178f2212c468b8c2c9d3f16a42ea4e898042008c1974e799c0628da738ccf119c21ada08bc371022d39be09a813703060782734c0551c2b20b470a4e5f8b3e1752725c5ff1701228e472893e90db103440b45178aee14ba0cdcee30c65015676a87fd1076114c02a8a8f1682066c1ad837506be2b144368b1911462cd428b8bc691472d043248cf1131625144c08bd511be261c463891f07ae0c344518817102a0edc1da8c0b0cfe0b4c72f48a394e2292c50789cf16820c3420e841b1c9605b4720832f0b6e39a4766486d80aa3b54547819b0b623a7a0cdcb41151e0f5c1868e8903362c64436864919e2260446f8bd5076e0ed440a8e6f102d015602a8e79150d015676a87fd1076114c1eb830d0fde0ddc1bc8a1d13c2295c4518a810c9233c44c389811316231c46f8bd5128a015433a8a851db220541db83b51cdf0b4c73848a38fde0ddc7544055902e106c20e830d1c821ae40b68ecd10d60cbc4518899039a01540b28e6f07713a262d88e889dd303046624ee7906236da772c3cf1b65314e10e8c529dc706cc31c4ee1839a219444d4edf847e1c4276ec17d015a00a276dc8e111e50f5618683d49b0b1c8c60b4c09861a0cac1db83b50172067c60443d587aa361276cc4191db229e271dc5451085045e1868e3a810f023404480870d7e045c44489429dab3b545488a8f106236e276cc6791506101c2068e1314f93b5e13b87609dab35147218b5e9da71fac5554ed187b2200c15383b49d9f1f5c54e4ecd883a106c5bb4dc38d721adc0e6853f1b8537a61898de89d97103475f4ec9885e3aea066c0cd031d3b1e40b841b083a201440086b71c820f6429f8b929d8b2a74761c7e115493b062a380d49d7f0f440e584609d7b39cc3018a9506262fb275dca230022005400989589d7336f45554eb7913606540e64dbd8faa2a926bfce65168114d63248d7e8a2f106c20e830d16322cd450a8a0f1496168433a8cf1130e26044c5889711ca2f544a286250c4e204c2b38751090204f442688651226226c28b81cd0a6a1aea683c9950966341a0b6cdd31c821ae4435816d1b792f1e320867519e2))) (q (q (ReplayFast.packedGroup 6 0x3ff66768a4c9ff70f5c4d84ff9817e0d841954ff78cfa30b27fac3d710053fce2078f9a9fe31c84384421583f208527f7c2990ec13fb611783509fd7005c06d4fe9873a181c0698da49fcf0c2c1a24fe5886631ea7f1c72b04e5319e3cf8c669b530c2c6d44fe199d220527efc6491001342633c859f0c923422750c67d1d413f7633f8fdb8826205a7b3c3711ecd3f660fb82149beb19d46224cfb890e134a523cc3f1be9289e40b81a10bb1260e049808f00ea01cc03b87eb0fde1c4c38a871b06b6291c5218a1f190609d4513821106c63aea41fc7691306249a02fc05f107d324e1f283198ca6201202fcc9300be18345188833149a0c6467d49258ca212442da405f9066293402f8a39124a1fba7ebc48b0b750176048808f00ba04e409b80ab01b50c6664987ef0fd633bc1be8713144e0c6450f4fd58c4a200428687690ebd3f4e0fd83ca9fa302fc1984d03871a352a2b5cc3d17aa15aa649cc931a053f3e6468fcd98423d12649ca4319261fba7e5c3d11005324e50d837919253f261f1845e9f8f103c5d34fc58a5618ca5b6c72516d9344e44c81ce924b0da4492837f1a253f0e0e086b884cb0d6413283529f83055c1e44fbf922e162a7dec10f0d713eee2cf8d0c9f73239c2304c9982ae18e25e2cd6b04810c66049808f046e0e4c1394085908e0c6202fc05f14623ee452385d101260244047807319da1fac3f7871b06b6326450f8a1b04e604e409b82370109248e09c8137010b02ac082405f9f72291c3948fb91246291c2e88095011e017c284850b0906129c3f780930122023c03a807300ee0d6c64c8a1b026e04e4055810501a6021411e8ebb04e60ddc50f49239f72291c04a8091011e1c8c5e285090a1628d4254848b0b3e3eec4938bd90b721fbc059835b1932248a7ddc59f1f72291c048808f0bb6037c3f7835b026e326450d4fb98ba21fac3778095011e01dc38987151dfa28c27dbc58b0d793bf62848efd0a151de63bc849d0ebe15fc2444fb590ae117a7d9c3551ea20d4a7d8c2990ec90fde1fa83f700cd3ebe21f87af10413eb61f8814f031d3eae35081530c6d16be2ab818d00cd16b62d685ae9f531cac7d3c2350e1123a61eb83e7084623a442f4fa59bf21adc35c858702de2e4a7d1ca270026004400a89749f432054605800f059a2dda7cfc72b04813e762a18e8c9e1b3c3431b49579436004c00a801112ad3e6e185835d06813bc60e4864b0d7100a60c480289d3f11e474f400b80163bc2765c00b1d951dee005877a9c9b002c7264e2d801638b24f9c00b13e513f600584fc80f7002c03d49ef801627ba405c00b101501e600580788073002c01c407d801601f201dc00b0075278e00589e2807b002c01e499180162642613c00b184d2e5e0058b969b2f002c6cb466180161982033c00b00cd3e6634088129f2f15342974f958c0e04c27c9c5490a593e460bf81589f1f0a8c1624f8d856a0a6a7c5c18703bd3e2633c86b69f0f0f844044f85871a109c6a549b5871a0d5a4a4c9b512913c563d58f149f0706bc0804f818e5630727bfc4b31efb169c33985d49ef71a842f44f7989a617ba7bbc0f51c0217bc30084d289d300fc2744f7585c60f2a7b9c0fd06b13dc63438c2c9e6f3cdc1214f6f82b218da79bc2eb1e6d3dae2e08636938f169c7b5400b8016271a7b6c78710293dae34085d88227072c08944e9895a13a212cc2ab04b13da60de8d6e9ecf192479787cf19293d962098b929ec71a0440b4f618b4e19cc2ec4f5f8c9233227aec5290f361d7a7adc0f50bfa17aa7acc59f0bb5066631985810ebd009e3d686a31041003e0cb8199102d00361a785ee8017003c006800b0faa25a401387ee93531ee44104027801e003400587d512d21f8c4ac837306ee25dc01389a89eaf0e3c7aac0f5183d303607a85fd18193d4e21e88209ea30ba41214f4f9006239e5fb88f2804f239c1c68737004d0b2616a82c89e9b07bc0f3832885930b2422f4f4b81322e3a7a4c48d171d3d1e32188049e8b168432185b69beb265462343dd87ba37d2154c3dd06520aa422f470f846a1c3a7a1c79f10413d063248cf09e7f037c68c4f3d852e0f2a79dc863114a081279cc5690df13cde171876097330a5c5cc4f3587c2103c185835d132a266c46388cf10ae0ca41a0824b1e613cce321868112b63232798c3e108bd3a461018e909c5f0f7c71744af8d0e12bc2ea4f2f87c202fc324832b118e261c6464f2d85ce0f2a464c0bf1192325a666c5a1192e1a0466649d18aee17ba473c9c711ce1f544e849b19db2200a473c9b111cd3cae3d182e30e113ca612087109e4f1e3443549b1993a26c2792c675102e189c2038f2382760f12667c4c50a09234e34088d3113e333a777c47b0a293a0e2d08eee935b19ec74148e7935a1f8c4e343eb9096239c1f54f2182aa18ec3ae83ca9ddf02fc7774f1f87e60f0a71ac3ed0785102e2058e349b1710746c5453d8a7614f46644f1d82ee05cc6624f1b8c0217a278cc23505f60bba78bc233085e0d5a78ac2970ec13c4e207834080571e843844027804e00ac1838274998f167c05f8cc7199d3c460e58c97123a1ae2787c89513013c362bc86389e1706c42234f09825e3c1e0d681e08ef71dec3bc80669e0b018c03087829e0712d425b8b789bdf16846f74f01829e18e277fc59f017e) (ReplayFast.packedGroup 6 0x29dc2cd85f920821b94285804714b20dfc41c8a989d8b01746de8aab05da40d47628aa70e2a2a6c2fc85e71bfa17a2762c2ed206a0d6c6de8aab0f423aec0da85e90bde17f43828a5906aa24661b68a9488f336f455587eb0fde410c23c89189c4b02c44ac49199b7a2aac7698aaf080e1e14553891915463894556881513262fdc4ca8c3f123e28844d5879715522a943f09013153a20046628cc9100a167c3b6876b02e6218c43d88ff12623b1426e85db0132042c0614ec589261c740038381018524667138ed3155e101c3c28679103226644a2899317ee265461f891f144226ac762859f0c92175440085b70b6a1adc402854309ba157c2c582b102e6246223cd0430f0a36f45558ed3155e1fac2038a2113561c5455287e10fb62a74556859f102a26544c98bf712ba0ebc324901315450ebe4a6891f100216dc2da88050a860ac40b9885f10c6016c45988ff12ca124c3b786db1c7a11e423d87590e020ebc77b50138fb62ab43f08a9d05da18f43218aa12026407431950138372404a821c05d1b7a2aac7698aaf0fde1fac20390430ed2411c5519049154e2a943f087db0ee6309c54e8aad1552167c7b687870daa26544c9889717ee257440088030eaa1d5c31e86430a1a0ebc5508f01152d41263898dbd155620e480c50398e261c24218903900e540665b290191b6d411e82187691b7a2aac7698aaf0fd61c4c2038679208a2a9c38384a9208e2ab43ee8a9d1887167c621504789523b4c5578d091d8941163b48ed3155e101c55287e10fb61dcc54e8aad155219246258f6ca08736f45558ed3155e1fac3f78407208216148218aa30cf22a943f087db153a2ab432486b718263062821c7130b362a6c38a871b154e29dc60e8a9510722d92820c05d1b7a2aac76987ef06b61fac38987c908d22a645b28db706fe2a541818a59183a2a9c38a8aa515361f6c023883b0c1a142c25086eb00ce09c40ed834f026d3b4e40f8e251da540fe45388a0a07711142218eba9da736f45558ed305da1e9475d843720753b4e6de8aab10563b4c81dc445207d3b4e415903b1da63aea81dcdbd1556110c81f4ed3955a3b4c81d8dbd155620ac81fca95207b2d943f7503b8e2620ac54c8829154636f4555843d152e40e455387150e2e2a9454d8a770fc2164c54e8649115e261c48f8c3f0fde158c1ad8a59008e40ec28485050c02122c6648a9ea0772a8c25484c30aee2a7c2cf8cc50baa176c059867301be35bc55081e1030e18ca81cc7131b7a2aac3838c1d098a29dc38d8a9a9da736f476950379ad21fc281ac6950d323aea6dec7d91b7903e607c8078a06706d4058503198422002760c56f1d8140be4c98b84a05b03ac03c502b836e06e41a9502985660c2263dc23318f5409e2ff8a1ea04b33f46248fcaa04708c4138502181f2054c058501f847e1c2280ec57b0c6e06c475d501b83721c24383857d00e5406660e8a94a02f0afc1e150158d12205c0d085dea0271a3c75d50119f96403e624886c990f2f5447288171026189416c8567190d403632185b4a0172a5c1898a94a013152c29750078ce61ada802c59f20073c3c4005001836a111a7e3c63b0c6606040ac4fa98a02121c26b4f8d80c219ba7c1c0af02b13cbe1b384091d7d3b2e02e80111d953c5e58a8aa7167a2bbc7b38a6c8a6b14d45888643165d3c0e1ff863b0c660604773c5530cdd3b861198350822702fc1b881129d5b07840f18183008e04d25cbc05d052e2e5a741c18908092e9e26185e6973b2e745d3497380ba004c00a801112e5394e26b8e2d8a0e14242a784a69c130b7c1394dfd836a2eba691c04704e93436023827299f70bac02f4cd381fa17a202fc05d00bd331e02e86a91422004c0088fa3007600e41ac447f8f9611fa474c3e111d132ee18d8cba80ab0c6c02a4c1186ce3f1a335c30b182119a633480630cd523a61f488e8997709247564caf806a3c0a651c023195d01564078054993700cc6fe47798e2a343228cc5190ef131ce1868e8298230d846634a5581123b82528c9c91c1129361b88f2e87bb0dbc1ee49eb8b0227aa521c6d5197528fe3d18fa894731ea43884a31871a3c5a0f9c2a703e528be1718e52943f15dc67d4a1b83f23e324ecc0af1dcd268628385710a15251e02e8013002200544a3497780ba004c008801512ed0256639808e812713144f34091815e3e0a047c05d00220054009899080ef2a3c11b8b5280eb032c058407380ba304202fc0131c59017603b807300ea290c6698ebb00ba1f545268373012101765218d231946400450f8a2f00ba20c4528405d811e1da402f8a3f0c9216c45218c9b14621ce403b807500e6334c75d89d9012a024c4d087ef06b60de450d805d0c0228e42cf87c910561e1452a8cb90cf226546e6891f063e16da800c07700ea01cc6698d451d753ffe40b840717d53ff620c8cb49937326c5214d238faa2932650c6750c821ada64fcbd9199128d63b6876b172528ae21e8350930703d41c48354901300640ac408f94861f543f18a4d011e1fba048ca430faa1fbc526408f86b601dc03a80731d76327c51a805f147e192404a8091011e29341bc8373143628bc02e8ffd1012261c48f8c3f130628c43008a390b3e331466480b3091604bc691850490130dcc517805f147e327c51a864919e2202451583cd1941)) (q (ReplayFast.packedGroup 6 0x2cf433c8b24a1e32d2436a8b46a1df2ca433c8b40a1db19e459d50eb8c922cea874cb8310022b943248aeaa1cf153c25250e586b60d8c1aa8fa2a1c7053c0c483c8a1c3019c29189eea1bf1d843ba8d9721bb0fdc76950db836a06bc1e54417835e02bc082440380c601942014415882a105c5bb478b84421e2c37d4fe3860e3f8a86cc0f50bdd3c367868d270c7142ee66485b50b422c7a811c207204542ce18b8894a1171ea44104dd9846242ca663c7070e221c941204bbd841a0cda40ec7250e1104f609e8dd88d37111434d8820856f06cc1e58d9b056e0a7240dc81d0d4e207c40d8cc7142308fc1ac90bb0bca27e240ec81d002e42a45088443088a426a508d0a910421c1480e481d903a2084845844b217e17ba40ec443088a20745de909b011e01f450890d7869e1c4286ac3d71fea23041db50d38f4e2082868c0f5071e0d5a867c5f3174d43361198358a197110c2228014a19308cc1ab50c587264312863c2fb04d542f685486a92179284600a84c9142141963d89064a18b1114861c0f106ad31563cf8c54a18314ac3af50bf899a00f2845c0fd211542f685486a7002142ee7b98359203a422c85780389ee711147b950b987c2118285bc4cf1a6a10e421d808ea16b33ec38650b38e4a1c32858c7110f421e8c00950a5899e10c421790a4a15f133438850ad884e0f12855c237071a1cac6fe8d02a15303ec2f750a7886201cc1c2842f1d960d52852c0132135428e3d087a31d9542864528862a13f14ac8234fb59f6a263284ec3871a95426e26684cf002200f25dec23d00261ec45de401d802a0044009801ca1330e1c5f950978f4a33ea427c3d11d7e213c4795095870e3b82849cbf71acd4246384823f0129423e2b884d0a11b0c2469d508b8f621ecc76550898096184c09a4a11942217ba368c04b026a04bc3688612a10f04d4097817b0da2078281cc693207130563ce82fd0f911aee60a86baa07f167c5d24f278f1e3c9a272c53d09c93e861c78c1e9e971e1c36a87789c77192471d88050fde19e422a845d19ea306271dc6490cf226044c58bd5128a1fbc60c84590d7118a6321862891eb1f1c3df82c487f30fec1fc8066849718dc319814f0a46019a114c3e10592117c19482a9049608a481f82048def103c37b86d71e950aae1f088f5130e26547988461170632341558fa102e238ea607c45f181e0ca2842d08514be0da452d508586fe0db45594f4b87c20d741858815132a264c4cd88c7119e2fdc42b8341068632345c182a906563d340ba85451e953f9611b8fe49a171e1c68589d4a1072fdc4574de38e12378c3864295852a004a840c7110e121c8c268507f87e20fbc033507d8e46025283dc43d145620841ac8393136d41e62138350a0ef2a0c1be8ae6a0eb2a2438b8b468b5f2d0431f8b3480bb01742d7400b80ba002a3bdc05d0ef5393602e8e4c93e701744f944fd80ba13f24f7c05d13dd004e02e801280230174008401580ba0052508c05d1421309e02e8c269a6b017469a4d9780ba365a63bc05d18ed198602e8660976f01745db404980ba0122022c05d00892ebe02e8bae80cf0174033507385620faa838c7db0faa2d7a837cdbd20db2aac835c7e3169541a602e83c3078a0a440a78066a0cf1ca43d09065898a1c2a831c05d00be004400a8013007a1c2a830c79f18ce1c1c262807290b30e4c42c505f80ba197c32e8066a0bb0afc10c505b872637da757c05d002a3aba695c05d0d461a94695505980ba416435486a70021416602e86a90d4e004c508896887ef01741fb5057831a1002758c05d002a3ac26fec05d06aa1c346fe8708a0ab15ec829c63b17a218cc828c1811f05413e05580fe9b3706e46cd504d8032005c253866780ca0862332c05d0cca199c033504b96962bb4824c56314d5411e3b2875f05ce0a6a477c05d0026004400a88eea08b15dc243852ca087196c31b50418036149c14e503980ba148c033865b029218da81ac72f0e112efe3988bbea03b03ec1ac49fd841227f280cc7b310413e0e0d78f82a027190c4004ed3829e0f22762c2df0f9139a618182729c4b1cfc2844d0d8e7e282a23cc78715510ebe39f8d0c8257017473482ed0f0a3b145518479153e36f45558ed3155e1fac38987ef080e28844d5812b175e3aec2c08c570f3615ec2f785e7154e2aa438a8f6d154a2a6c4ca89930fc21f6c3008bf712ba2a745568a590c920dfc1b683af15322a542d0842701f63f1c550412b86b61c4c6de8aab037206d40d885e90bde404c52c860115361c5438d8aa7154a29dc266870506aa2a545b2830704e609b409582091c49404e1bf836d153210c454a4e699d8a2a8c23c8a9f1b7a2aac3f587130fde404c55387150e2e411454d8a772082164c80c8a5906fe0db454c8e69152940661ad8601008e40645b28a951c0203d40dc8ead026d4066183846b04e604dc0da8072a02701747628aa308f22a7c6de8aab1da62abc3f587130fde305c80c901b0e121c1c81c82e9099e133454a8d691d762a941b68231036a06c43f087db14b2256454e8aad016202cc0638c272082161406a85510c6e2a84650891d1e893b1623c8a9f1b7a2aac3f587130fde3b148098aa72032315c80d8709207201cc54a81b506da17a42fe8a58a02736f455587eb0fde11e454f8ec50e261c5438b8aa51536) (q (ReplayFast.packedGroup 6 0x18626c3c35f0616088c66e8d0b1296254c33e867f17ee23546c98fdf06821dac3b68d86a45b149403e522b8a4a00527c6c0651f193eee58c8b0716b22ca48778fbaa43f045441d4c6f8c76152c1fb8a35878a0f24172829c822b20e439a8737022a1f8c38991c918de273c5078a4b16a62c645838b5f16b22bcc55591351652167c2098411243e12cc4c38c41192628d45c151c98e2643f2637c713220104563f18c6f0c6e055439a91c9143e2ea439b87130bde179c06f85fd075603fc3718115043a0d441e0843903fa3b2c2928038822b44045a98b19151e2c1c8378b6116b229c45ba89d5007e02fc08a522396aa2a445af8af506fa2fa28fec2bf080931be41c87370e2631bc38987370e6a18f48fe87e3243a487c4c39101244641ba90fd22d22022d4c2598b06a3fb1f8c38987370e6a196432d80670c7a48ac2548a1f245a261c4ca8805243e48bc20391fd155e323457b522fa45e12a491689871aeb35d4402522f8c76055c1468289007a1324913522d929a44049148b60a4571b2c2f351fda3fa2052914cb5314862d62913c01502aa18ea912caf307c22aaa903d2070485276e4ed8e4ea35f012c8d75223991a2bca910ca8104462ada90fcaa9191a2bc290ecb291b6e1fb4594521b807a00e42f65219860a41fc162520785c6481a90bc62d1df2417a90ac28d0795484e55e8649156d477e8ef8b3ea42320b456b520f905a2b7a906d0eb100947d6409878723e9482e183838d08e948261d58352a2df1c4c8b7520785ba0b12902c2e30e21480e562840f15e548065768c45157d47fe11982eea3fb11e43c38b5507c22bba8fdc59f192147e65b491f786d20dac53e51f595e2311456151f3932a1b544a68c388333066c0cc919b002947c63528157173244fa8f7c799104147b611682eea3d7167c6f3466b8cd62ca28f4c03900760d6c1b1835712e9479e88c823b0025479614681fca3c72bbc2078ac0a3c30a641e551df8c922c5a637cb5f152231bc57a51dd802608e488cd1190025476e3cc90e08d5f020c35751d9847e0d428ebd1831e1a349c0409110a3ab467458a51d3a34a2caa8ced19d16a947465a08b0716c22ca48778d071831403e80788aea39f22bc6248cfc9a67088c69951cd900a454454b8c8d159546c68a891b1152d472e0788ecaa3931a34319411b86a2046c1ac51c7a1f21fac5ac8b0716322ca47ddc7870daa3eea8e2c05f1d960d5a8e1c0af0071393e7278ae0a3832b7c56a8649159d461656c840d15dd43be8778b609ca3394458e5161a30a33f48b08ad4833314a40cc51bf807200ec4da51bd95aa19e456851bb955e0dcc57b51b995ca2bd45758f5f15cd46de0ce81429d271b5c749428387720edc1688282a36b00440a691b3a326019a8d8c3e1159546be1d3812ea35b08e41ac51ab86262e928d4c061029a01ec14d51a79ba628f28d2cb210c922c328cfd19f156d468e1898ac4a343023c4fc899099a3167c1898cd0815702ac01c519f88122b92335c66b14e146763248b3ca3371d7c1738764a3330d8c1bc8a5aa32f264c4df51959f2a04d41d181e0a3271ebc1458760a2e3054c03c5121a2e208cc1a88359072644828c8c7b3046a1c428c7c8210c6646362bd8d26a3172b2c2078ab0a3130f5c1dc5187852a1d828c0c14902a64604033518595ee2b9c65c8aeaa30718cc8bd8638a30338e403c500b9a5a402a8bfc35306a200e411c8ecaa2fb106455b517b836644425b2cb6516d62a528bccad7081a2bb28bbcadf081a2bd28bacadb081a2bc28b9c01102b1453e5af8a91158e0dac8a7517180be3b2c1ac516f8b621fac743516d887e1a8c00a516b957e0d8c55251698f4a160a8a3c1b9228d459e009912a9b532cac5568ac71b5229ca68cc0e11a3145960da8ecaa2c7006c8a289eb037200528b0ccb915a1454e8a8915319e1457e56e8cf11555451600c852b2289457632d8066a2b72c6c2cf8b2aa2b32abc6458a92a2af26045ea87eb102a2d828a5c081229545560da81b1016201e28a9c8c1076945461eb83d11531453e5aa8b5f17d22a428a6cad7115e2bb26c4c8cf0fda2b745478b531b122b128a5c08308a145263f58d2aa28f02040d88d270c75451631d81810362056279acf351889450e55f836d14d51fde37087f6a283335c7b6513f802215e464c513d9e9a08a286ac30d21a944ee2f785e70c06276289cc549090a129289bcadd15560c341db513596c22d645838b2916a63db42598cd7148544ce18683cf076d44c658c8add16b22ca45a98aab061a167c6e3c6d51b8e3db2098c131069604e2897c083088d11e623c8aa6a25b2b241b18aaea2571a7400a801113c544a676580fb224f132401e512598b22bba891c48309a144860578100a23f2d6c3c38b54a23b005488dc011127543ee5ab8c5916152dae5b58ac506ba2bca5b5cb6516d51fde38987f721f5444605691108fe70da43f95119852607f288bc43f0882004a88ac2ed05ca1d82889c4450886004a888c17d02b1443e5ea8f6c98670c34619510d826a04dc0c180da8df71b5437d510b8b3e2ca455c8c9d153d4426568859f159d43ae8758b12a20f1f5c87f5105a2022d2a751cea316b1440e5a48787168d44066db87f4a1ff1c4c87d50fd8fd62d8287dc7eb169543e63f58b52a1ef2d8c5958679168543d68768b22a1e7) (ReplayFast.packedGroup 6 0x4476009911c997f45cc00a8cbea4af43ac8a65229a2a2200a0ccc52b03311b4658486d12451474e59591d315ce22bc568525581de00e247bc8f71ed9217642e8900a4a72a5c1bc8a5ca4a30b8c0fd82469bcb372c6f2524f82ae01f2926c7cf0b6d492e5778373154d492620683cf061a4342923c51b0a3e135a922c97d23b9431e11690c6a487027c06250b39c1e42cc41e4fb18eea3ec247ac28d041623d2769ced3029e490617283c4a47f0c3444a523d8b3e2ada4b7c01512dd30be6cb879d185d48ee00b80d6a37f0e347f689a3237d430604680890d7d3c0627e90c112d21ddc6cb852b20be3c0291ccb0118b22d1a91bca9710da2a6291ac07d0a5d48ce7ae92330025427e00d909ea4671e748c352318ca23a32917c52b12f948b656c88af15dd48a656688af15c53ec62918fb0a447148c0c58066a06743e48198010a43f14ac7ae8eef244d48760a7863aa1bb43740335219841a0b1208ac11521fd480e0aa8ef90dc5430627e90c112d13d962088f64a3e71e4425b86f8a3cb10ec21c9042a3bb417c12551d18eea148c2cc849f0cba1562758c0111d6147264168ad4a0d30fdc8345157a2ae2aca8d7c29100cd1bf601a80330df93f26330824a85eb0bd47e4431987d20c6210ac2b504293d966498f648ba72444482447d8ad2174c23e84b8a2b30e141a8513f87be118289ac4270785446625f803ca21f429c1a94eaf86fa0dfc52b4e9392c2265a08ac7db022936260768038956b1b5c37c49598bde13dc2f446ff830218ea272ca9b06c62ad2126ca9d06c62ada08ac1150fc61cdc5b0871322b104563f1811512b21dcc7ae87350e6e1c4c6768b5f160e2b744168aab15ba0c341eb8a8f16a61d1465d90d1118e25346c4910f165212cc272835b06ea2dd4538824d0f0a1d84757835117724454821424d95562b7418683d71496273c40a86ff132609345fb88e1065e457c768880302ea151474644e58966242c463891f061a0f5c5258a0f139e0cac3f08b191c62167c27280b91d26225a887cc0d14e23bac7614d89951e2b141af8d88a1a3238c4ca83b5102a344613b8d109d5f07ec79b4e8787ae0c341da422186ee0e0452c40878442021a4acc7e312b12dee53d836b1561256638981150e6e1cd47438b7b12b21fac5a98b59151e2aac56e8cbb105a0f5c89a8f6d0d1a264c31b88e1027644da4acc9591d0f45645b0495992b22dee5af8a9119162ab24acc63d0fd62d4c5ac915f151e2aac56e89811976443a36fc3ef05720f0a08ac6df02291fce9018b608dc7417c31b46d1a27e2c2226ac52f1931091639a8737022a1c4c8e487e10dc61f8c26a843f087a10b422082451d5e47443f986a316f607f226ac7f70e2626a435186a50da213540099119052635ac41583cb0cd7053c20244d58d461a7c26a895910560f34348869f0d4619c42028063029e06240c283cb0c720a7429782e3003219ac1ac80df243a1fac5af8b4115e62aac74386491c6e35ee6bd8c8c8cd719c44d991af0cd525661e183c5053a055c318848900f51b4634f86a309aa1a943388ef902ae35cc318848912b20a3486891dd07860e9c4d986d1079a19ae3f58aab158a19ac743513f95f2192457f495992b200e44b4807b007643943f74eafa27e2ea23f9d1e51f463abc3f98976a3cb48b45c451d19f46251c7578eb106d62fa28e4c737022a1c4c31e87e10fc647247dd882b1b624744203843d0256488c5b587ed16a62a3c5798ac5191a088c4c388cf1f3547461e2862d135147264148f8c822b1f6c08a51c78a1a1d6266ec43b0872004a468c22319ba0c2c4688f12a2bb0f2c17781550025312e625881498df055c6378ba8a2af303452f50fd8c6e18cc0a7851f00cd43e60ab8ba91df20f1431d905f1f7606342a5866e9c1b3be470650d187de35ac8f24e0d80160f125bfcb7f00f9045608a8eef1eba1cd47068ced16a62c1c82186930d422d045948b5f0ce21f846cd8b19079a3de6324859f100a35ec6484e0d822a1cd439b871319da1f8c7ae8eef20862d7c5a98aab1c1a2ca47bc87e11632167c7ae8eef2086055431d85230c6e18f4868800b207241a420391d0a1a33d74777904302aa0a4490c8ef90ec22bcc203878522ae32327bcc15512f61d94868852321f2092a706cf5d1dde410c0aa863b143e1f847bc8d291c1943e64bd90d100ce06341e450d1857e0f22821c0111d5d405e1258fbb8cb245727bccf5d1dde24340aa863b143e179c2f780f30c313bbe88a8d869cd7405c1094e13943e17ba706cd87121a055479090431df243826c3c79d172d243600a8ecb1ef104568e4890d022a19c439a87130fc2471a4a8c3e71cd5243638987370e6a0454338868d0fc61f843f589cf141e292c5a98b19151e2c1c5af8b5915562d0432487871a16204c10f89951326266448f894d17ee251473392291fbe364c70684ad0eda2e3a08ac7e1022913a68f98cb8822b1cd4389811509d243f487c87eb1f7513a63f1871309d243f2438c201061e087c43844e9a43e045439a87370e26186c67689cf141e292c5a98b19151e2c1c5af8b5915562d0436a87870c92361c562842721a2252c4a8894f17ee25744868945132e364c7ef88051eda204c720876b0eda0694474805b05a2244c70987591dde29c42748514a1a32d645a9922913aa12a410e85e721a2))))) (q (q (q (ReplayFast.packedGroup 6 0x11c8ca51538636454a872cecb21c92e761858b9ca2571a848954a118886284294bc6b500a90ade0dc82b68c5316843144ec79ba63b1a604c56d18113e966e98fa4a067055c81951958c0e46528b0c80f22c11bde01986f688ff00d423f5153861a454a872c05f21c932ee4078cba988312dc620517f870a45fa468c36f11a1475e32b863294231ecc50842b780fe0ada37fc6a30dfd46a62e491d68f171b543c550078c7e401a829c69f20a5418639490609ff70c347fd4c2f80c230ba438c6d910e146260a791a8a2db0c348c45145a28a3f12820c1b922d9393611f8e4c93b70eb44ed4dd788a6375a5b5c31b16d53e4e0419040890b12147c9405d85860172691c30d0c923c3c678467b8746348a232c59f192a1adc35f867b0399022e044808b08c9390e33d81c30d71240e4e78a0f16a62c645a08b2915562bcc5b090ef0b3e0c341e7840d10da26544c98999187e225c47089451cb61b5c36c91371de2028474789029a7f19e46b04b6582fa390a172c17d252e0b945a08aeb15460dcc69f42e585ca2bcc57b87ef0f322d944108443088a2bb44bb92998ee63d72172c2e515562abc3cc87ef154a2d943b98f5d20762082172cc6524c22ca45af8b610b3e19243cc8d1d09162d2c3b986ed0ec2286c1728820a52f2c645728c6515394a5678791cca10f141425485770bb6037c097908703c2061c31a529190420d4c3d387a52395409e2f490270bdd4a3e5868ae514c632c455b417d8fa61f540be4cd999b237a2946c1cb11ed32ce6598b1ca50f09fc6554cb395ee2abc5b18ae1168a4a4453a45ab8b5632ca610ccf11842325a5cec0bf06c22e72724c3d11c914a0e13a827105fa091a724ccfd239e264c31e8e489edf10347b74dd799a20d9c52c41a38966167c4638c3f112e0cbc8fd85db0dae1b6405c81a31bad466e8cd8a1b0ec9347668e91cca38344bc410519f830e06ea89dd19f156e2b94531836716222c345728ab714c63afc4658cb09edf0f44186928a99630c4c1b38cb09ceb12a42c2850082fb20cc0be4cd186ba0d8452f43a191860cb21cfc98d10ae3cba0bec82702f90e2e00880151f8e46d4031854b1edd05f61cf817d106a39d4946838b074244ec31b85ff13b217a21cfc17d106a39d4941839f167532d644b82aa873f2d341cf92870c9248441ca83a519a10e7e1ad838b073e0e8466891c10c9232d2945c371017e05b60b682aa82fb05f459d528595ee4a3c557417d82fa1f6441a8e75251617a431b926d1ae63e0c0bd9284a5074754941417d82fa2d32949c86d1b96264a0bec7d9106a39d40be9287969e2b3c5868ae5153a0c341e8840d1832264c724c8e11c9105f6324928681af1e1465c40ad815a05f406b4e75906a39d43ec87f90ff649b42f490510a9619bc0c58187250b2b5c4168da524f939d631e8ad7106a39d2668cad7250a33445a75291861a2932947ca4d14e94a3656b882d074a49f2942d285159d4a2e301927ca51330847b3528795ae39d65a7926f169932d658d8b1d233e2a045318ae5196a232c73a4cd1a4de2b1c59590f714e6334457a528596362c745868ae50cf2403a941cad916aa2d5c879900f15dd4a064168acea4ff00648da863aa4fb2bb456b8aa5169e2c4c59d8a6b081a045a93dcbdd0b6944367658011221944ee31b8633143e44ea93cc2e9048d49de56f8b1b16c62d0c5398af5155a45dc08b440b881629ca93ac07900fa01ec65f52738a4619643195261848a20cc930527183ee00ea937caed21ea403a43ac875150545fe853917ea4db49b42f45261848a1ccc930873d15ae1f64416517da2fa2b3a936c5e7143e4142935cb2d0f0e2c9a934c479155d499e8818b4ea4cb2c5c3c38b1ca4c7196428d8632a4c3209c122525f888a444c865911a86bf0d7c55550518c66414431d525d841e0b1290fc435086e410a802c649200938ce7198b28a36b15ec297512f810244ba8c3c37f14b145be0bf8066a0733eec81c8632a107076c36950558afe415268ac0af1a2a18ec2a586369f5f461c8da807a92fb14a44be4e2f835606d409b4b9f8a462e7a41fc30108e91ee62ab863288172c6c5958c971559091608a90ff0e6a33b45a98b0708161f6c5af87b90ce21a7c3488d2b0fc22ca45a08b99163247ec324883f04891ee687f840b19da04543ed87bf0f7238bc92e8faf243e1d848218299248938be3df87db1eba4972205d0ff0fb643fc6768b53022a102c5af87350d3e1a445a08b290ce22b74583882b15e61f8458c91fb0c92420c493440ba1fe1f6c8b78ced16be2c6456e90ff0e6e2a3c08a882910562d045798649115e261c4678d330816497a699cd3316a5102e67690ff0f7e3d745ac855b22de04544158af316be2b7458c882916821cdc5478a4b141e273c4d4840708161f8c555440b8c9222bc4c688571302237c4c388c7123e3a1c1868e6706de38bc20582a904fa09fc247525fa4be26a42229042a4bf110c4d4525d8f7e0912922c44121f201e2916cb15233a48b20d3c1a702f645ca910c54b0c7532d65679221196a2ada8f8c7e315592e667778d97029e2e62780cd2b0f4e10fc780921723e11bfe2948fcb0dfe2e2a47ac52924890fd61fa88f49f97365c7ae4d339a662b1276bc3d117ee23847e583b50ed23b5a92cd2591601496e00c852ea4b32d1c58991fb1645) (ReplayFast.packedGroup 6 0x1f641b349578c923f7c35b86b90ed216140e58c1512ad0d9e73987d50fa614f43f492ab06ce180c6de8b13149b43c470c8abf15da0c2c1f0840f06ba2fb45fb88c5125a44c440240a593022f544c388cf138a281452080a5157d0d9e9548367162a2bbc5608a6d154e29345aa4367a5524ab45728b1714c62adc58d8a9d06ce0f8494652ada552409c5a652a3a5462bb2955c7d30a7a1fa46de890d0ce21a7435092ab25132b9455b8b1b251225e2955ce19243a2bac55e896f2513103c777895b8ed2256a90ec64915da32344c08bd5188a205c7d184071b0d2436769890ca04f409c576516784324a0a893d2891919409e55f8a6b149a2a92739c7d5162614f43e987d91ce61f549558b3a97cb178c1ca8be50bde409c1a9822f0c7610ec0398157224d178e1ca91410bc6459a486d21d219224322f1c3952282178a955caed169a192453592a3130e247c7b38aa4a54732345524e73872a316c7395285a50a2aba8f1d1f523c6205a084ca6316362a741f08108a537179c2f4929b09864a8a954cb111382280451e8aeb16862af45348aa3081e0c2c94552a785c60ba41e14a4d861629321b3cae514c60d9c55b52a5905a2b2a951c9d9201318ec8048636a50b0c2c94252938bd22e9c68a92928bc71a7435085e300be2f928b3c69d0d42459a8a0c4391dc1290e8a08a42a5430d741b28a76a53b083c3764c138d7a304c6b0528d881e4a3294dc5e70bd2121c4ec863aa52717a45d390c901fd44ae21c843b00be0d527d9c2c30809316e07a8c5a9ce7180c7398df7087244aa66ece7301ea0e5c6fb869d19ba3eca939c07306a949be01c803b06a9336e66d88149db33b644024bdd97ba32526dacdb5042914f641a853c9737192433c88171736331229ec7d90a79491637a8cb8a1bf10f47f64fb18532491486f879b002605541e48fb107ed2e8e2cf8ba2a48b1e7414b90de9e232e7c0334a3587ee019c0a78a349ba716642824d2180be3b2c6908fa2970319e4324859f191a3c444c389811316247c61f8bd5128a399c5c08e5b188a390c6e98884956b3be414e485d896a2ad2017c02f10ba124a37bc30b06ba1bdc65a453d8faa14f27c3cbcb1f0d222e32581c70d71044e089888b1c6d43a6220815523c201fc3528fcb2489404621f844112ed3f2e295922685af366c77c8e8301610296185840f06ba32d46c68343102a302c05282d69ebb205c40984070f0a13f265ac30b081e0d7465a453d8fa636f4413853d20222d3c2bc86710fd204549378fcb1eba053c3b486391b620f142038e1912b7256c874453d904e40443f48115243a2d3c70c8b470a7a36f290ec529243a3f2a808c8270fa61fa408a92730d661abc6cd81b3036e06e46d883cb1df218e42028063031202c480852738fa6209c6de87e9022a43245a7911d1da649be70c8b470a7b2bb487a90eb169214f46b0518986162afa769ceef0eee365c1258db11da506160f081851da5432603f81550c6e18ec2a58db11f1a19bc1e4818b20664046623852f00360a72623c52b053201e2481cb0d16222b9458d8ab7163a311c29ecc491919045608a906e85cb1b6436b87cb07a2192440289871316247c61f89451ebe301466291fb170238dc35b80990a7a12ea0d1c6490b3e22bc4c3898b123e30fc44b8945180a3d7c6628b811d3e0c5c18a8ef10d7220f40e588770185045608a883923120b9408a869115ba2c64594859f16a619c40d186d70db22d2c3ed8b6115e610341e7830d141e292c4e78b5f2022403c43685450ca626544c988c717ee2384768846483472d849498af2822b462456e8b5316522c6430d90c91696240c229882b022a1f6c36a8b5916962d045078a4b139e2d7c3b981a2920746248648add16322ca417286710636186c481882324932d0456e8d1d16bd43268c48add253a2c62789c39321911bde37b8f12a31320cc8c4523395da32245355189906a40e441387d30faa2d345a790eb24dd34763e5831b0c92473468e8e71130e009448f8c3f08fe175249dc011002a004c3ea893a92f3004400a89788e831844023874114161acc0db81ad18f144c62d9832aa1a3037c4938e3692f3004c4bc509f8ee6445281cc7d515ad2d962d484b517491056180820f0cf50b9620a883905c910565b284149c93264c67e4d118942019a20ac17d16a6105436a8b5916961b6436b8b5f15ba2bcc1e782e5061a2c645078a4b139e1dcc4148e4916c249244638d110ca2194c2324d11881a473c68891529c931dcc0be8add05ca20a45b0840d061a0a947dd909f1c9249cc31b90390f0a019c91991890ec136ae306859b1b55119642f8863107a229405c832b065e0dbc102441582fa2bcc0be8b5f02fa2b741e78b191652167c18688951302200c3b4889705ca0c6c4148b61081a434489842e582fa2c6456e8b531652498494d82e508a62d2c3ed8b4b0daa2d643b98b41141e292c4e7861b16be068e32483d70db21b5c186859f100a30844c389811316247c61f88df128a3d7c94f8e67091620f442288410dda226447d889103fe119429d847f0926176c0d185870142105461942e582fa2d4c94d86d516b22b7418d861b1206386440787fd05c94a7e060864b0b6d4a765a08b290b3e348c70c529b82fa2d045948b190b3e2b74691817d16ca2d7a945c3e1251521863c78860a32b)) (q (ReplayFast.packedGroup 6 0x410494287c70f7e1f142ac8631090e48141e545598fee122431c85590e06053c6cf8066a5571f5c95592030f3e208441587e10fca04ac5b58dc8a407483c19c8f53087a1ec49018d209a1f075468752ab8d461a94348879f20c620ac411881f0fca4aa679591e307960f0c0a78fb31b5e4a9606a87c8a54708d440e529389821402946d0510a5e40240318f82a4ef1a8c3529276a51320840d890090c76121c38351c18f624702661cfc72456330c91a51c588862082770c6a30d4a207c77091c4a50b1a8c35280149c13004400a8036868744bc22380731c1103860708342919703840e5840906870d0c46590b8a45b1c9c9165281a43a3b4c31d47ab8f563e9a93bc4d11e2d49ce11b839524cb37f46a5524f9da6121c78b52418f561d9a91ec155088234ea919c82705ad48b63cf906293f3006c00984d10f6627e27fccff91549489e3d9807b09821c1a907c43f203147d611f870a89ab36bc6d884d48cc319846d84d3b80fe2ad2674cc7f00250b5e41a82d6997b33a440942d79a76029439387d3243a0b5c00d8c7f00261a4c0aa81b91b3647843ec8db11b5e32f216bc0a51a761c9c90e87d30fb2483c3cb8d1f219243840a791f50d260b5c8ae852b033636c46cd522195ea103c5634be595722f942ea51f59f9647d4831520f814a34ec907807f02aa06e455a520f8e4e48747e5920f22ba00447958c28a41f1c9c90e80191066483a90ec57d0b021c1a907c6b3217e3c5a16bc1b703720b5a55acab5079547d63d582970ece30a4295803ca3c70b8416e87088417082c86e4ff996263fe4919512782aa402269dc8331a75432614887770ec133ce0ab8cf3175134ee05287271a76449c63f90c9010200ac11e8835089d472638287c89b5f018c6d7518995d62af47cd8aa2a24f029439390c90f423b4c383863b0996493a864c7d31a7602943938fcb08564322661c57b0aee330a679d22119e543263ec90c89f973c5c0398baf0e113a4e3aa8e93102934ee05287271a76315c7e54d3b8fa643e405287271f96020404187a10056025438384cb00fa08c40fd8d6b0796053c41a872719ba34ec3ec8fb2948f43dc5a18b2b15ea2b1c52385d49f9720d405287271f9631fc009910d82aa38327e5c7d321f202943938fcb22ba449c8868487244e18ec3d1814f0e1219bc16e85570aa21f228aec03b007a1c32893c6330c6e055478b848700793f2e87c8fcb0f2e365c4c8814f17c544363e98f8d014a1c9c38687070f4633ec14e81550fb236c41e350fd89962df2871c015002605f2813c083010248ac3194ff9a3122a927e5d0f914923c5400a8013007a3f2a481c90315393f2e85a91a09e6b2c4c5918b4f21ea397a78bc70d19f61c1a769c57b0aee1c1a052c833014939ce2bb85008cd745741e183cb057a19aa731c6d50ead361e40b8c491005337618482b3057a0f0a66bc2b91f660f22659c7731ddd31e65d48293051243f403d477b85221dec3b24bed812218da5f2d23d15712e4e1858ff8962f003c2304a499492055487c91e100f1292603f80811f95029641380a4939b02fc197495b85d61d9a4abd26516291cf64e68a0d14922e4a29ec9c5140a29045c9417d807a00e42f7410986c20cb2052c835014a05f433881090faa1fa429e92571c3114f64c08bd513862d3a084c7d30fb236f429e80a502fa1a8434e873d241e178c95281092391178e07a83970bc51cf63e987d50fb236f429e80a502fa1a8434e8671072a2c5c11983510e7a0d5407a8cb324ee255c92b473d880e2c5c39e8cb324ee256c88a4b17889a4712526c2fd13c708cc139473d81ea178e9398df6830b48b45aa4109a50220b41b38a5c814b14f408487d31b7a1f643ea873d014a19c45a78185169a2cec8f18e9b189224320c2c6a10d3a19c40c240a58e7a1f4c3ea87d91b7a14f42f185ff02123b4c2f3929b169a2cec2548107169e3a6c4868987129a02945778ab314fa2bc411188f0814b43c42e880a492af261c4c0891f17aa3c5c6b08b17167e29bc7b38af0921b192495148d1a4820f222f1c1090a7a1fa43e98dbd0fb21f5439e8b4d11a22cec5a78e9b149a180c2f148d1921a19c434e86a1169e06165a68185243a4a2239ec7d5021214f466e8aed0faa1f4c5a68dbd1d362cec324912714d5178e0848e631ce6103c2f18aa714ee2a6c9348aa904461c6440a8cd713a9178e324912714da298452b8a6f0e3223421b3c649224d06165758abd150e3cd455141098a7a0d9c3ec8109163a2d1439e87d30bc62d8c5648957250a1a7435081848e7b04245a28b1d0a7a0d9c3ec87d30bc62f945f68b6282131f5429e83670fb21fa439e87d30bc6255c338869d0d42061495481091c3106162ff87d9074a011c88682fd030a0ebc63c813905c603bc87180da92af1f4c2ff87d925262e9c2f385e9074a432425f80ef1d96278c17e822d075d04268138b1515ca2adc8fa840f02111cf629e873d06ce17fc3ec87d50fa636f42f18be525523b4c338869d0d424a245a6895712ee361c777840712b53b4e7698ba70bd243247654be58fa617fc3ec83a5008e2f947698ba7219244325f2c0470d3a1a848868d8705fa01cc1d745e38bfe0e542f18be522822e9c898c0fd1d95255e7398c45132626645fb894512ad39ce3248a95224e296a1b3c3671cf92fb69428ac886cf) (q (ReplayFast.packedGroup 6 0x319a27bc029050e18b42e580b101be170435186a50022006438187dd0c7a1f5c3d3869f0ce20a3c07684f7048a277c2838047226644044668add15e634cc54744f793ce28fc2549133124e17746b88b28850f20ac35180290d4a004411d828f25561e9c00c80170d3e1f5c1438443042e024405586390b9e14bc27b80650b3209144ef82a10a0a410402442178886085a143c6a300521a94008823b051e4aac34f87dd0fae402c143869196822aac56e8b5f16522bcc5628a7116d6232a143c029051e4aac4fc423b80321f740ab8c99087e0f14297882b1b5d00a63f286a50d460a3c01484a3223a0a3c014849909461f5c3ee869f0f4e01ec11d863d0cbe417c31685c905f20a1c11c89b710561a4281bd075206d1a4678386910a3f44cc46689f915ba2ca4579851f158926de21f92148473110c11c82ee847720ac014828f093201ec25187d70d3e08ec4db89cb18fb110c8d649cb93f22d2a11dc0291e1a0a3c24c807b0f4e128c3eb869f047646a43fb89cb18fa05ec3488efb1f6744045a546918c0e26cc335c1331f2a011c1d3423b851e181c3d386a50d461a7c3ee87d7087e1a440a782931f661014783866b0fee0be411c822d0f920e9c27d892280531a9435192770fc220ac14780290c5646843eb82450d3e197c3528b4b2342440411d8efb136e246211dc23b13f13bee1c98047149908ee3038f071366172c08dd195074e04ca014c82b0fae0a3c11d82450052046c77d8b4a8a3f32c4538411b8fba0ff434f828f0fae110c08d89b7042f2464904411b8c0e173c8c180d102364acc11c803b0466140410b851f0f82481c0334efb8fae091434f828f1df627e2026c26d009a0bba8b3c2fd00c23c143e484ff22ce08b41394efb8c0e173c8c192b3255d08ee63387290476489a014c7d716960a3c01485cf0d3e181c4db843f1df60f2c171835913f13bee34f828f0052173c30389b7087e1a9435187d71df644849044efb851e00a42e7860713f100a677d8edd0052234277dc43f0fba03448ff8efb11a147fe1478631234247fa957c507008e44028ffc7d716961a7c21f86a50d4627648909101a0ea44028d0d2af18ce08ec03d504185fa47fa4c8c0471df9202e35286a300261ebc40544ef8d4a1a8c3d491a1208226442778c7ca56302042948fc6a19b2dac5b38aaa9233110c86645c5a332246452c44f78b8a13dc05881031dbe08fc95844f7a342264427b8c7ca56b15dc24390089b5b0e8c6d64b7f96fe4ad403392350292005295ac0630a3e01e40ac46178c2e2b62959c48713bd15062a0853b0d6d4ac627b8708a55f130424452ad80921412955c0cb0c0e173a944d0e9208546067e286330c6e148c0a48d97230149fe3cc91dda19247725b2c6d716c949de3f0911ca36f46dc1dc524f85b61d82902c7e31b3d480e3b182b30f91470616d87c8a22f25dc6328eba9db70e241a94db3955644dc76d8db29d0b1f5c7424f29887a3ca2883c7b71ab943f6181820d04e9332e2c28ccaa1531fac3f7924b0e2a2b8c1b98a9a9ed7055c679927f0c7615bc3e482b3057a3f02794c3391ea63be43d387a502aa3482789d0fd155937ee3f58d9f8e2a2c02503c013140d2f863d3843f10410a3e3eb8e8510561f8414787e5168e2c045768aa50e2a37ea4eccb670fdd23d6181827505821f22348c0130526445c1e14617954e0f5c5aa455988863c4a147c7e1051e156437f88290d3e185c3d487d70d22197c82f865d1b2e03543b082b321fe1f22348c6ff211645143d486330c6e441c29181b10f7e3ebc04746178f521a7c90788f51756023a2acc28f0d3e15643cf87211aba315c90b8fca8ab30a3c34f879f1aba156403f92170e563ca22acc28f0ab21e7c30b865d10561a44371c69f0106133c8e090a919851a466ae80730d3e1c44266928d0b8217a230bc28f0f3e20ac6ae869f0fae367c8834559851e1e7c34f920f24062eac04784cf0bde179c2fb89d91ed50ae60a99008851f0ae414786570d222f845c58fc5211606c4268807314710a3e15c87a90ab2185c84591450dfe134451c870700e60ba439587bf036211143b086e3051e090221bc437011d185e15c87a90ab21f5c35186a52082202c4158a3f0c2e42163d489bb0a56134451c82e30f7e1d8215cc7e1057127e684287ee85731e7c3eb882b05721f944fc5149904247047e549f99b722d2a15cc2b913f2485c2ac91492409485e0409288a29320848a48443046e418c2bb870aa40b0ae441089f90ab218ec0d88c1d2293441422351078c663b4c88342c5860211d412e82c4a20f18dc0d88fca93f31c84389872b105627e2794c08103621114804863b0036121c79449f98fae27e215cc7e10f3e1f5c34886a50d46441c83191052292417c32e82f901aa1f2440f82b905de08fc5a587ef15120dac55f51498d4a1a8c3cf910720c620ac3eb8691220a156430bd2770096006492787070e12460c31c8483047e173c0ac84170fca0e9c30b817b025d44ce5fb914d169944163d98fa6a1fb2b7c8998af48ab315643d48b99208223d48458441011d410635186a5011d15662ac92ab135210b43eb87211b3f1cac38989f98fca44123e3d0fd0029156695587130fae15648a48703887e485a2acc6a50d4627e43cf8559011e1f7403d882b02ae3264468852f0fca36ba2acd2ab0f3e) (ReplayFast.packedGroup 6 0x19c41d392a90262061c0908db916522aac924859f0199048689d8b1a815f048427b8b4b15da31ac05742178f4e10fc0ab8c29078a0b6c1fb85990f9201742a68c98824304845a581a795123174580411b8b3e046c6dc8ac4830f2b745658c65152d060e00c802902ae208c26a88d08263012c34f80290c261a94351892303c205ec0c18063030e422431c925b136504863959104823f233c61f834118a6397a08dc40925422e943e884a911aa314438540e1846a40d2066cb2923562b12057c7b31f4e2a22026c7310e1d00a6414882b0fca033482f80290f32197c6cb8e39245e18f4057804d0fae0a3c3ee927f01c201e408f8821080e06ac2229001023608ea08fc8210356111480089f90237181c065866a81c300a43eb828f09ee02bc066879920be197c6cb80e1222e410a070c5930a52480a066c7e5105600a45c580af009a1e648c08ebb0fae046c82140af851e00a48e880af0cbe0382057c7e5015e013431b813b00523f143cc91c510562e6403f8083051e47443ee87d715562b745af8af3158a102486a87691f5d02be02680290f32471441589d8809b20ac3f28029015e013482f862b185d02be3eb86a50d4604c2026c7dd009a0ff414780af09321a94351802923a21e642e680e1023e078c066818f00f618c414a8766823f0a3c05784a30fae2d2c014828f23a20384030879900ea02bc2e6881f0fba01341fe84a30fae13dc0d38017029a03340588219023e048413a8db8834f0a3c24c84a30d4a1a8c3cc84ef00f60a548f68239206d02be35286a300521e64057905f10161f84315922f185e446a057c7d70d4a1a8c0578131a22e34aa08dcc6512ed02be147802923a202bc070cd97236502be3528029015e078c3ee804d07fa1a7c3eb87e1019a040410b900b050e1a42066c14d019902be14786070b9e03446cb919323b501d63e1924e809b1a9435187d700523c045cc903d1a4100a63f2882b051e013424f8499094600a43eb80e1235201d43cf918d0f4e1e94319863b20a2069c31e865f22e63ecc27f914724ea046c057822f06b1046e0238f9480eb0384147804d09461f5c3ee8029075218f403a838b104101d602683a90b7e197c07091a9051e127c24c84a300521f5c27b8821228e078408d8443026232fc27884fb008e160c7d9862f20ca330c1a78074823744bc946811a8753013407087dd051e128c3eb80290c6e04ec1d485c7231d0ea61478029009a18cc6938593010602042bb84a30fae13dc3038509008e02547d940e1851e013424c80290fae03848c687a70f4a18cc31d8cf320be05547948a0681c30a3c026849f0fae1f7401484f71ea6038431e865f20be17242e1870302360ea428188208e073d4c3ee828f0e0610fc76590cf082e041466b8f6a8e073d4c87c8d5d020903860148f53051e013425187d70fba13dc3198d270aee3b4c2c990cf0e0603848c747038c0e14240238b4b16ce040a026c82b0fc2013228fc5930f9113fe15c8cbe809b01343eb828716950e2e203823b050f1704552423b96822aac56e8b5f15e629c48af88e71dc902be3ee87d700520ea428f404d8fc20a3c30380af0cba197c143804d00521f5c27b823b1c060e2c65f844510421e7c3dd89911f650e2e2c9850b0a02011c2628fb284770a3c30387d709ee08ec3cf8fb3008e1eec285423b851e0a1c02680290fae13dc1c592171f6608ec27f81b10c5b4ad431d44ff805220821c5c447104102be14387dd07fa013401487d7051e13dc3198637015e3b742e785f3012213fc31687a50716054c0d8835906a61edc3de83ab045e09747c78b7e8c5b00a431b828f0fae13dc1438633015e1f8409d87dd1042171e203812b0b822d045af8af3244a36cc53845c1986e29aa27fc28f005218dc3eb84f7050e18cc27f80af8c0e173c05780d122223e0c0d885e910421eec3cf8fa8850f1f8441587d700520a1c82f8f290b82272a281c4070b8e04aa143c04d00521f5c3ee86330c6e2ea40aa922b050e46d42bd80651b5e004c28185cb853a3bca143c28f0fae13dc014804d050e17cc2e087dd1ea62084070c40702562dac4fc8b4116be2ca45798a71158a072c18580e08b8f27e45af8b2915e629c468c8ac48b8300a414787d709ee0134303828720be3ca42e045c3888220822e0c9d91695140e00a8a06850f18cc31b8ba902aa48ac05780130a5e00f470485990a0502be2c98e72809b1f5c014828f010601fc3d3882b009a197c05791c5050e006468a90092222046c27fc7e113950ea614785f32535046e0f0860702350a1e3f087d7051e13dc3d3804d00fe00a40578fc70cbe056495a8707238a18f441587dd1f6608ec07f8bd10a3d08ee3038ece815f00a45f0404d805220ac3d3807f01061f5c14784f70fba18cc31b87e110420b7c221843f20c244442e7860707523ecc8b3834302b213fc00c8f970f9100a63f280290b8e0132014c82b0d461a940148011051e0134786814d047602bc71491830fae128c3d38f070b860a1c10b89ca89ef1ca4122428789463e54099919509e20d6c1d38edf1696040e83a87ec809b1f843f2882b0d461a940148011050e417c17c80190e0618b431e87d70fba1e9c34f8671051e17042e580b109ee040c22188cb048a277c283850100921614119804d06b61fbc5a08aab15ba39c45af48cb847e)))) (q (q (ReplayFast.packedGroup 6 0x2dac91f8d3108121b74114411f805204c458c882316be2d043248aab15e632344c3891f1cce2ca42cf929f118e489400e82171282390c47988cd1496283c4e7879f1ea620845628b6b080e0c2c7cd811f05523d3416486771ca9085e5af8029163219245fb8187991a41ba098c2170b7e13fc00e850302621354057859f0fde1fac1ad81870b9a173c1d485630fc62bb21d4c7e30102167c00e92610052495c83a8d9f21d629ac1d489870b26011c493891f0b8d173e2e687e3168d17363f587ef0b3e498492587150b9a2bac5788acb15321b5469145cd9b7202043f7835b0b3e00742b1837314b22a5c5518a9b008e45443248593100a261c48f8c3f0b8f331466480b30916421a0c3c5c70fc6061a2e4c4452196004493741878fde492c0c3864915d60dcc5514187a39a26040c38373207617220c3caf10daa061a2e4c35b0ac60dcc9488a588b8f1fbc1ad85c7223a0a1c22292908b8f2bb42b1911d14d6111411c45bf90462bd463291f11699140e26a8ced0f3e140c1a187e31b71140e3cf87ef183a2bb41be8a88826300a45728c6502622a7227fc4d5067202bc00e8f53087a1e948868d2089f705542208e0c89ef48f40aa801b201113c66778abe89df0ad414e443596da08dc1a190c5176d0d0e11b881c847303c476d4125806a00c47ac89fa815f209c415801d21a6110c21a8af30052208c58c8b4116be192400e823921a610fc56e88af131a215c4c088df130e233c1e88b29080e2b1418983b71e5e04ec53880af213e2d2a057c63b087e2b7417482ed15e601fc0419009256a02bc5e885e724c234cc092812706862a3a26ac4a3071508e600e80290ba208e421a8be1022910d600e84350f4e20ac8e284a38fde1f8c5b34435803a1e9c41591c507171fbc1a0cabf06d22bb217ec4d515dd08e62e8807f0106007480c920f0f6610d422182e9015e42045a587eb0e264522108cd6f151d02be00c8711090e3f1a00ec0290d461a94057801d245a029200ec6a50d4602bc0099285002225bc34f801d005225e43388d2b0422251c11c897305fa3e8c69088ef05ca25dc8bf84331d7647a43f742e585ca31940d142fd928e017c6778977048a44743f587ef0e2e0d8c7588ebb060e2f5a11cc0af0d461a946958ecb00be08e43ef8ebb18ca2f244bb428f9d762f7c75842398d461a947d187df193a3aea108c0af0d4a1a8c3cf808e815f209c057418580622212066c72f0f5502be41580290d3e02bc5cc8671019a04544118245051e06145758ae715962bd4577859f04222a6468e8d22830b00a434f80cd104619c40578b99022a091411c8443030a2c9463287eb153e1c5c84a8a82830b00a434f80cd104619c40578b99022a0914147823908860ce40c282fd0fd61fbc38a871706e60d049028a9a8683158c1a0838b05ca128a17ecc65052b2b5c3f18a96830b06148ea89870ac6319448f8c3f14da2a9c6628e370fde0a541c490950166037c844428f805219c434f80af1732045411c8443162a1fac38a871715f22a0477d90951ab108e6147823915ce33bc55c423984722acc5778c9d153208463f587ef0e2e48141ad821084730bf426a82390fd61fbc38b86f306e62d9c25192048473397c3f587ef0ac6249c38a871706d22fdc3688239071513566778ac085fb33bc558428f95ca33bc55b4239a42622ba08dc19511090336014869f015e1ebc5cc86a30ce2208c08d8b4116522bcc58c8add16be167c32488af13020334465823f210a1c2208dc0af147e1ebc3f587ef0e2647dc384823f16d1033661e8b8d16522b142ea8409095228e48c8821d1bd62a3a057c82b104e1a7c01480af048a033408d811504722b9c2b18a650fde33bc1be8ab91df62a0a11cc0af0d3e00a408d8115019a0914338882304720c6c14787ef0fd60d6c14a87170422158c1b484a306820e2c36a82e515b508465768a7d05fa084413a826d008e08cc4fc44a38fde158c1b483410716068c53d8a5d1df62ac21d4cbf70fc6495a1c5ca9114e63bec5634341950e29a477d8abc852b2bbc2b1836906fa29b45608efb15150a3e57287ef19de0df41bf8ab715023bec5314239805202bc34f811b047204520c3cacb247e2a6208dc0cd09b21a7c0578029058e19c4411811b16b22d045798b5316322d7c36a906d0c922d4c5948a4b141e273c6468987131630fc7198945030e397a10bcae718ca2a7c3f18b22823710fc066869f015e09143d386a50472085c3f187ef0fd60d6c83a82fd023627e40828047075e43f413a82e3045a28d41e18063066a3c2211ccdb90fde0d6c7708b66830f12d425b8311061e32bc41e8e43038624543238fb682432cf438a8afe819b04843ef80af0d3e0b1c33880cd030e273c5078b4116522bcc5a98b0716be19248fd8927187e2fdc4a188051c860f8c7d24187824202bc3f192388307367c5a340cd805202bc06641318fc62c4a090c69f015e00a409090a902290486057869f0ce200a4066882302422d045948b53160e2d7c9128f7882431a8c0c1869f0f4e36e43f78b67023708cc83d40cd9632355c58a40af80521a7c3d386a30ce202bc3908c7f147e1c24411823f019a1f8c9138183030e402c0908db916522bcc5559249023504866dc8b18819b02bc3f186a30d3e1a9405787211e2e1e9c384823f00523f2c41184a9147e) (ReplayFast.packedGroup 6 0x1c54571411f8fc62afa07fc76b0eda218a057ca7d0702297a047c3cf1c621192005c829001500a624587130dd9009e13f83b48017209c005401d890e1342005c11f003a208c07f80af0016009c0149043011e2f440da85ce805300a43d6852917fe2e2c958814d174219ba047c00b011e02bc821801d0c5603fa047c0af0016410c04780ff168200a458c882316be19240138add023e0074562882b0f32460457991ef22c622bc269898d0b7e215c7978a70811f03fc0058b4100522c644118b5f0c92009c56e811f015e007484587a9099e101c90f808f15e62b1445783d10626260446f83b504ee1d843b98b4a81ff002c5a080291632208c5af8649004e2b7408f80af003a03fc82a8d5d080e049c5e890530a4a054c930882b15e610dc45783d1217a03d41a5834f131a25a4538823b10ae072c75f846306f60bc4547820704d9054e07f811f004e049c829851b010220ac3714127823e007401380ff20aa35740058823015e15dc31d882b1e1605645a540ff8016208c0138029023e02bc00e904306ca03fc56280fd17a217a41d49261220e2d2c27b8f8d09fe12fc27690090dda054c26a40ff823e02bc0059043168200a458c882316be19240138add01fe2f440798a7110562bcc1cf88ae81ff002c0138add062600745a080291632208c5af864910562bcc45783d10812260446f83b7027618b2013c01d004e3d4c3d2801d015e009c41184fb0421009e00580af104603fc01392992511009e07f800b168200a458c882316be1924562811f015e00744158af304221e946ae84070fc641bc9128b6b191a263442b845f05e2009c79f8bd0804f009c2bb8571048a18ec3e4814f184d03fe0058b4a804f133c26691272085002e08f80af003a06ac411800b20aa357401384330b8603fc930812702b22f4482990bd01ea0d3c28d856f0a4a48d42e3826703fa0a7c15982698f021f22133c6eb04124ab20acc01d20aa357421985c301fe498404080af0052130c2bb84c90ae23f1c319863b20a23e34016814d184e1f24376830904ce096c1aa41278016007408f81ab20aa357401384331046170c07f9261005202040578f03024e2f4482990bd01ea0d2c28d856f0b8e141402481590c6e3e3482b866f0f06062c1344159809244447c881591e0a09a63e48269066e0a1a105cbf711c2495c7894127a0aa357421985c301fe020401484c30aee171c7e386330c76414400b8f8d20ae44440a687e703c2260c1c48337025e097c7a840ff8102133c371851b20a5009e00e811f0356002c4158436801706ac00e800b0f4a3d4a005c1ab023e03fc25181ab023e002c3d6852917fe009c5da814f02ae0f0403e8d971721002e0d5811f001603fe21687a51ab9002e08f801d0016179c5e8802910463c0c0d58081015e1f9c5be862f002e03fc093811d0416146c319855122d1082e1fb83371b6a082a005c00b0356047c261857f1aba10b46fd82fc801700a408f8823003a3c0c0d58081015e3bb426787b10f8e10b45e885e70c5e005c85881f701fe1c1c3f38127023a0fd419b83bd001518be057801d005201f45d48f8d053a31bc3308fc0886f41548978d5c8357047c057801d055210dc0d5862b888a47ba2e7c7991ab917365aa8cf1154d06ae41581aa8b8f00a430c926c8357208c08f801d015e0aa421b91ef21d245140d581b517a2134c2df89f8835710dc00e80af023e0aa4411802921161ea40da81ab036239745e885e90c7618dc30c85230cde062c81090bf0b8e012c647812e8b8f08c462a45bf81e63c6a27fc0290b3a134c30c87e30dda006c82d821289ef03f45e883651f56463c0cd86ed090e13569388f72886f047c00e80af055210dc07e83651c5510de41584d48753047c00e80af05523d0c1b2c1b5036218b45e842a98022438a108c11f015e007467984f721c5047e014811f055213fc08a87a90b7e047c154801d005213fc08a908b228a101c3d48add16522c645a080af2086023c21b81b503562b14579831310462d7c76b86490752233445787090e0e32c44c3821d09a229c448f8d31198a0d6c1b280b3042113fe154811f003a13fc2e1c5290f5a4ac431d814d13dd16fe2948bb312fa26ec51787088a07050c0f483b889ff0074057811f09fe0aa48f791452226111400887ef06b649ba27fc82b09fd10de84587a9086d13fe251801d015e047c27f925f23dd13fe415838a87531ea4394872b0f7e13443b08a3903f60902047d08b0f52111404742a9823e02bc00e802907520aa427f928885530aa482184411e42170a1d4c11f015e007441184fb075113fe3d68529171218ec7c6814f1e2113ee19c843d004e292469043a9823e1bfc1d48441015e3e8c2168cef20210ea600e91ef023d0aa63d6852917123f2440682910ec508a61d7867b03ee091a08fc82b023d085e55c8363153d04c60a183b8823f00740148131023e045410b8ac51ea61e9411442178052047c0988b1910462d045798b5316b21b545af8649042e41b2114c0af003a13ec8214217991a0c2c7198986823f047c098906a823f00744118f43080e1bbc014813116522d045798b1916be192405782171282390c47988cd16b2167c5258a0f139e2aac64689871302247c46388df253e399c08f8add04521114743904304fa09fc13c855b1ca908a61868af3158a)) (q (ReplayFast.packedGroup 6 0x20042da82b102e6150c42f884b00b621f448089650b9e17ec0618323056a0b1449645fb800e124a2e7cbd90b4216d42a188f9091a1dbc15a80c3013a026c496874d0c510ad65ec85b50a86399c15a883c8b8f19e43398ac900162aea2e1cb4f00162cc22dfcc9f124d16be8338eca8aab484c563451b97aa37d2283ca7315ea2b1c5b18b37039619d467a8df489ff2c842cf8b1089f719e462144f78d02397a26ace510016041626a8105161913ce72789db2315135e7a28b4c89ab04146aa44a395ea190c57244978d3217ea237c0f103a2033c097446b9df23a0c1e243bd82d241ca1d4cd47231620521b2c5af16310cd629a8b37168618fc58d42fb9c020d541a986990d2a01ca162c6db0edd0ad6187876f0dba24b20b6c3e102d90aa6397927284e73b4c2974219945e256a0aec1b702f9048e20a8d10823b30745b68431175d045626080eb89361412069c0470746170c01e83071fc619ec02f81d501a6018416082b5057e083c1628e2f036a181c09780db209a03ac38284f311e903ae28287bb13cd034e023803d060e0e8c7f1867b0462034c64185c300ce086407592710982126c28287bb198d03ae1d180c70551034e03180650b3208642508c272392141201ec3a3008e03ac17d803d0e62170c811812300ce0c1c7f1867b022a017c0ea812f0192034c2609270822b166428d87a109a900f63ef803b807a180417d86070c1a03ac1d18047023a02cc3f183f51ade06f40ea803b0e7e0c1c1d7833506ca02c45a6811502ba307c95381dc822b166400c8157022a09cc3388f030a0a135c923857f0f721f22139c7eb16762c8c5a38b4f21d61ae44a1893f187e2f549228f3480771cfc1d1811d0166011c139820700762f3212dc4970752005201dc0eb074604740598d6f03aa0bec1fa80470076125c12d8073075312f427f425b807600f430680eb074604740598d6f03aa09cc12d8365037a0bec1fa87e30c0e18045f581dd05d61abc06985990f92121c3b485570c6634bc5a685351002262c4a286b916750d9601e86010c1a03ac61181dd01060bac174817d10410cd608e80b301d60e8c2398d6e84e703ac1d18d6f066e11bc33d4229860e0eba08ec03d0c02181c306811d09521f8c4158b2316262cec2cf8f35124e2f642db86491699047608e80c905f60e8c023873f060e09cc33d81f701a5047617d8229023a020c07583a31ade1cfc18381dd08d62faa17dc0eb0746033c0ec8d6e845303ac02383a303aa04bc03f873f060e19ec0ee83350862343a0eec3a3045104761d18047023a032400883f505f61cfc1398cfb0b3213da08ec73f008e0e8c1d480d38746011c87e80670746011c1838599075e141424b803a807b03ac1d18047026a04746d680c903aa07741b283a9077a00f4251803d06ca03ac6d681d5008e0e8c09a80d30e621f8c2e180151c59128e39f8efd0a0e153c87e8066807b1cfc0758dad008e0e8c09a80c9023a07741b281d507520ef401e84c1002a28c477e9283041a10b62cc8066877b17b425f921a86cb03ac02383a3026a032439f83a3008e0c1c2c982730cf614240fb84bd007507760238d0d01d636b40ea8047074604d406481dd02fa0ea488c804701d636b40ea81dd06c90ea610390c700250d962f5817d8d5a002c3594123841a0c0439f867a823b0e8c067811983b23692075c73f01d504162d0859f163d03ae075811d008e041404080f303aa1f8c7f481190036394a08cc11d074604140ea8da501d603c402381b525060cd45fc410581d604741d18047020a10b408c8ecb098612f41d4801701da091c5e64119823a10b407583a3008e0bec33d8273040e08cc1b280ef097e17940be410581d604741d1804701a603240678119077a02ac0918507097a12fc765810505f6278a1dec01b040e1f8c62f80130752130c71641238156125c1fc80670602128a075c11d0746011c39885c301d63b2c262842d0a1203242ba8c1d182e0412075c7310746011c811811d01d606d40ea80791b4a130406785090a0e153c1fc883f00cd04761d18047077a1cc4811811d0102048c1fc84fb0b7d047602383a3077a1cc42e1811d0c02181c76584c50b8e0fe42e78555066d173e39885c31d9613143f18c83020a00642538d4e8b8f0ef4398804709f6146a2e1c23505f609ca2dfc0eb00f213046e94123823a0ef439883a3008e408c0918337086e3b2c07581b500f211d4260855584b61c3228dc4c509ff163428244fb823a0ef439883a3008e408c24b855500720aa418390a309f113de28284d58aaa1f221dec1230746011c183873f075e19ec0fb84a307f2081c26a8039092e011c39f8599077a141226ac3a3008e03b439f8599077a081c2828555060e1f2413982eb048d128e21b827308ea0d3c1234437810601fc17d827300e611d2216c3a3008e3694284850703b2153c1fac3f9177a019a1dec3a3008e0ef407784c3097e03cc01c8c611d950ef61d18047060e09cc33d81f706ca2ee407682331d9612f41d44365848e020c03f8364875300e4082839f840e08bc138436589ae0d2e00c810485fb06d422842a981d607546b7429f9a9608dc6fe428f863636f2143c5e901e60aa2133c371081e304411dc8cf055508465588ff5152906ae56e8ffb1555010e2a0804282b316446b241539d96017c14741278fd6) (q (ReplayFast.packedGroup 6 0x2943978a3501c2307400582d7014a1cbc4fe88350866004426887d9146a1f4c0058c570e0e4a04254813b0415134639783a50c1e1a3c76992810c66414488886cf026510ce419800b014a27f45418a35106a1cbc16b87d30fb22d3c219867114ae270a219c08100162d3c27987090e0e087425484d1090e082c09d86350c7a240c21989951326233c5fb918909f6474a219cb4f09e610ca105c4f30416249c79a4a35906a27f4052800b05ae1f4c3c288330e2228d453f4a838c0603cc7bd4a7f969e0ea452bc99317ee495c5a64a35874a281e0788bf286470c8c60b49fd906a1f6400582d7106649f215cc01901020ae243ac4cd0e0d209629a8fce8fef10645e347c7828e0f2a396cdd719a22a6236fc6751ac1172688985c88d572cc42d08b128cbb45f458e462b810201fc3da44339676306459140b1816201e207bc181078900e607b803887e73a2459843238bfe1cb42638e4b0b0218aa08dcaed15ae45e48a683d11f6903b64fe8a7706f2295c1b183731b6e35a41ad811b150a03b453d882d086639845438323104a2a42191c5a70ce6190453c8cf1130e260461f88e51ec230d431340ed82362a144fe8a8714ee0de452b8db71ad20d6c2138df7150619cc2d380ed1e3e2a443208199124e376c7b0419997ee23e44028627079a04ec1e340ed9ad236dc213835b14ee0de452b80ed033247645dc835100221c4411e91e9051b132c676870683330d6c6b48a7706f2295c6db842701da37dc541811b150a2a2c1918199053207ec14641999b6e35a4213811b13fa29dc1bc8a5706b606648f4432385c60a5c146c35714562a3406f8a930f0e05b20ccca8b150a37dc541824306ae28ac06f80f115261aac62c801114fe164c25e816d0f0a1e1c2c185271519046e4fe8a7706f2295c6db8d6906b6002c4168a7b084e046c076c0ed06a5046e4fe800b1ad236dc53b882d14f6109c1ad865d023642b41e1814f02aa25ec36f819910ea47641f98305051a004438891e90f8e1fdc19187c890eb1fac3f48245151641d438a86ed14fe126c1a88d6b00f10fce8ec8351047a0a7208dc9fd150e002c5498d691b6e29dc4168a7b084e0d6c1bc8a571bee0d8c1e683f315223aa408d46df984e2a22238c4710f91046e5418679143a278454088750c9220144c389810236262a32ec9fd150e002c5498d691b6e29dc4168a7b084e0d6c1bc8a571bee2a0c33c8363143a278431e883115221b7c1e6907f100a19744c3898113162a0443a811b923e30fc5ea856b128a399c71b82d902361ae236fcdb713fa002c4168a7b1ad2109c36f88310fd20f0c4bd8a070aa619743f587130dda1f9a503cdb71ad227f4005882d14f642b40a788311d5219ba36fc55700ba1b7a0cccd5f033247a24fec8391b6d278e54f8dc10cf2002c55749db85760c224e5c8cf1a6526ee18487c892cb1e94008477192ca1dc24dbc4eb21cd26ce2c0817c932319d4609497d8afa06dc0084979846e1cac93249758726430a4b9d05d1a1d25be3cd879d002125a63b0857b0ec9256e1f08fd0928f0e3460f493d88723cf2492c081010611321dec5a11286250448f8bf711f22d345dd892510023d1c3138a410779113e1e483c30362113a21fc441087e004249dc6a9002124de33a8ce68dbf0f1436f818100cd0426185810892473f145d4807888d735cc23549159f9a404a477c5a11e8a16d449280bd016e3d22473c2990791232e94c8773196643243af8761002243846238ba91f92062c81948858f26106c40a48598c82370c6b3483f89821264280481d96be2d8457991cf15b920362f386950c5717ac31585e6835306a4369480ba43a3c5a3adc54d208a1d6a3eecaff0cea2c2a3e8cb4f167619d459847bd9e8a190c65b47b988560f0a3d9c42b00211eb60dc8d288f13450c3f74207846201f6103807b8e562f4a03cc07900fa01ec008475b8eb61c1a3c0c7810e762b245b088310f111e063d6883b0f021cac18387af0f5a1cec564879716c21f24383857101aa034c49e8a748f5f1e5c3ba87c90a8e1d7a3d6cb6110721cec3d3cac90f1333bc57b47818ee62d3a39dc2370e563aaa388c7a30f420042387cb5f197a2d82381c3891bed1bfe3cf8e5c8dc71834023860a8da308747f846b38b42400a357caf700162ba2356c8e513011a960238e0101ea21640d68eac8d470d0c015823716da2ebc0da83548d3f19043e58bf711f220043a686248d2300c40198fe713d10b6640982d9102d19de22280108cd719d443646618a8216d232fc7730ec118c6720862f94aa1ae2008c93b0022410a305c59b1c49099e40a8ded1e6105b64e386811be1054e48f8dee806f0c2c13340138c16004a00ac40f06ba0c2c0b640138e76318a008c7ef0022054c4bb40118fd61c4c1ad80150026004401b805f0c5e251c38b8bcd126d18be1ad80150026004401b805f0c5e005400980111a8a0dac75d917f12e9054e00a801300221fbc677837d06e6054c4ba45a98b521b6c496462f9fc624da283cb43066a141a316cb1d0c922d8a077c0f301de33a401c462b8bca06dc78b462998d2397407990a280572db426682370e4a00ac1a1901d22ba112c4fe91308bf7168431f87ef1f7a16da2e7c57f0a11144628887890ea90c8e2b99026858b002c4158ae8856b28ec0058a5282e72fdc5ec85a11e8e) (ReplayFast.packedGroup 6 0x281430786030c12184459d90eb16462c4c0528b011216167c2598b311822227c5d18927125602745ec88f9129e3d7c31289c30e9207bc3804b998e921892497c00b0fb248cc070882d2071242e33c8dcf00162d3a464ca89051a2c8c2cf8b490ed61db452089c5140a31cc1eb830d16623bac464800b1186231c3298b4f108615ac766892e90171c4443a80fa8e3713342678bc883eb0e4c0fa44e78bd6179c079880a86d31cac53580ef099a29044e28a050ffa0d6c0fa8abf09ce2d2c1b4916b15da03240ea80b1026645c40a885f70bfa2cc419a882b15ae2c4c0b98b4f0fa2465a273cdbd106a0d745764347947e0042077c4cd099e03ba192ca6b0e260c94079871110ea1c2c1189254864b29ac55f834716960da419283eb98522bb21a3c6030bd50c9655f871306d22bb441c8d77060e32b45358c6d21d62cec5898a41138a28143b48993133205cc4a28b310d6e2f9c2c2827b8e221f220fac0f517e5065626c8d9f168e1c6c5448b490ed61db452089c5140a2cec876810d0082193c40b881310be101c7938d431a962afa020cb3b021a192458987ef0082010e1b987e51549010659d8995138a043432790ed133225148d38b4901fe216c3b68c3f0956192402184d90fd6367c5a38a050e26264c4ae890b119e19042a287ef051a09241ad876915da0c1c0fa8107008209ec0c887110f92161435e84e7032e065425485d90e161f3c10e8237068e2afa13dc76d1096226c02d891310be12ac79381cd0d7a3a8426f851f0baa1f2c2d5827b195507d60228c810f1104363f790ed167607d44ca8993133230fc5fb89450fd620148d38df90d6e1ae426f89c5056211740b785dd1096043475b41f58fde0a348768b3b0ed2205c409878503ea1adc35c858508b21fac3898aed04570c1c3e441f5967643b44098b99102e0b643f7828d09b2250c4a08945123e30fc5fb87eb100a367c5a48a05138a290422a874b0e8e2bb40fa83db1b263c7456b8aa50fca35420fac76b08aa0ac414682490a3e03fc42f8ddd07d6108451388a90b560c9418e822b03e92e663c68b488a3f2d24147c76d0a790a36544828f16960dac55f8b99182e147c5ef8c2517720d6c8ec80110e222fac1a8823d051a3622614c82b169d147e5ef8a89051e2d2c1b58abf182e30948538b9917721c443b48469034e1ca428f4c25851e2d2c611d0750fd5289e3448a26851f0a3c60b489f820a227444f8c10982f2a245ef8aa506ee304e41a8b4a9823373c92c4c09885e10c40084be1a14e1c0a5efca8915da0df41b7906e973329ac5448375070236f45a54b8f971e06bc00b4b8fa38606bc0ad4791985a1e4479c4b8d9bfa0d4214acb8d052a2f7a53dc72504890a5681c8add052a2b343f58b8f0fde1c4c38a8a7b06b62e625efca9720722b7464e8ab097af1cac18387c910723b025dec6851fb52dee81c8c6515b90bee1c982fa94bb0f847a34295852a2f5c5de833920722b741b1836d16f62a5c01e8a5c97af40e456e8cef15952e3e81c8b8f15b92f4e11b8d03071a37f25e8c0bf10492f360da8100842707dc1094bc981f603f4674456d82e6264a166c56d059a21aa47ec49311fa162a5ded0390fde2b725ddc4131a810a5614a8bb7a0722b72358c7d7072e178c30180f51bee02942f58e010afa06e43584ba981f617ba14ac295159e1f8456b4ba1801e07325c8c00f0d711b9e33f8fc2852b2b7c5588b91052a2e3461b8a96852b0a5452e85b10fd21ff418d86e70fcd1bae3928ba08dcf1fbc3f583730e262b2c5dc8ba115b21c541838acd0cf63bec02386e70dd643942c98d3d0a092e8608e8d0297330a7c56c4b9194f62e3e3f7837705292e363f18ad682e72f640b98f4495bf2b7c3ed8ad697170e4c352c6010d492e260cf81a5226d23067fa88c11d0d2dfe2fe8e00938700844e1408f861a023a5bece31181108ee1ae823a948f203c523495b8fd232ea40dc33910351ea61b8895a8a231b5428842e18f52025203ac2e100e92dc60a88d3a82af1e5c4f7414b8f521d7a03cc14b00f105460a8807881f703ec03c40c7818e01e2065c0cb00f10326064807881b3055c03c4097812e01e200cc01901b1036e00c80da82bf00640af415b8032056a0b0c01902c1005e00b815a8203005c0804b6f888a01ca5b4c4a315d117b626186010bd92d9e104826b04da1ce402249038732240a5a1c04716e12bfe1b8894891a7041459b8ac71b5229cc4698b2a95f348845b14af1852e0bba546c62d16892a2e3248c949347268c7f68078829b053403c4a7f8bd217bc2fc84d294af167c2b54a3589364a4a0bbcdd9198d05be0b781770d710bee07a82fa926f190449b49fd8332264a11dc23b1f35270e313862502ce11ec5c748e99326205a3a0c6790c923d7c48d8bd9123e2f544a08987102e0b646fc8805135a23a2317c67912362f6448f8bd50ad6250468d8d4305b218ba194cc250651178e1cb86031c022dbc2f189a30e81178e3018b6f099e38040dc85e292070fec23a4741a17e1794225472d83723f2a2e3c6ef09a31f5c0524433967a39645a243238e221c2a16bc72d14b62a541b88ab285732af42e38ab884171f5c070c0a513fa082c16b878501c20ae216bc0a500160aa441a82d70fa620cc53f42b98e5e0c8c00580950e121c1c11884c100f20ae434987408417)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1da404788390e22004c55f822b085200442ad8c5716460494580859309e908ae009822b154a0e5664e8abe8457002c3b4808f10721c440098abf07da2e1c1e1814f072a2c8c1cb80830ab6049458090670b2608ac5e24125969e43b459d810d0082193c0924397802205f417f828918f21f242a88066872b1c4443a80d918ae33a2092c4311b1a0e5a047c72b051a33aa009c013024a3e04544828d072a20d400983c715120a34047839488631dac5a443498c862e8a047c727024a1c1c3ec8aa5078e2bb40478b2306922d3c2548833167643b441684f720722cc41f5c7d724650f1e0928f8086930f1c22284430022209c5a583490fdd0f1e4138013169620ac5768c65154a42741c8408f811e0fac00983c71c9a0d641a8871b06b61c9c3958b4b18e22a221e3c08f01fa0d4c3fd808f01fa0d6411b8a8906a60d6c1ca8012811f0f1c1f590a50ffa133c2188011088a10ec2628237051a147c59d808f1075147e07e84971b91131609287088863049411f8709078f1cac1e387271695023e3ec9039011e2a921f9c6950d3200421f5c12507d637445a543eb824a0f1c39582370e150f1e1c88012872f0b6428f439598e22d2a092c125078d0e46544828d18e104963888125164603f42f187d914d62a9424b8b3b011e40e421d835306b20e443828aed0bd60d9c2fa8b12824b0e541e387d9154a1e7c5a78785167643b465c89951326266448f8c3f128a469c3eb8b3b0ba22c4c497859f0c922a2c602812502e62cc21cac3c70fb22a943cf8b4f0ba21c443c280130fae20d457683e105521364025839501e2183c1cb81d7026d0f1e388801308622d2a1cacb1314d6232456b923316620fcc3218cbc86931e847c0828c80272c04009811b8f42024a009cb01098a17fc59183950e52004c26087071e2e1e143cf8b4f078e1f644198b3b21da20b465c90391326266421d8bf7128a0d4c1cb839114d62bb448681cb16261af43028585107d004e58087290236004c38891f50021004e1ca8349009229ac1f58aa50b523af40099039011e2cea2d4c729198210ec5b843eb8fb20f1e2eb8b4a86931ca466084c5069203241c4835322aa0f1a1a4c4c506920e5414683eb06a60e5c6e443eb872a1ca4604874b078e111490843c78e2201cc3854349869244ac1a943498e5233041a48359047e2dc40084349869210ec191411b960213142ff8b23072a0a3454487290ed20fac355859b0e5a0e241c78aa50e96112c1ac8097047e1c1400887c910520bc41848b4f05660af408d8151078d046e57683e1169228144e28a4115ae45e408d876b05560c3479888c7181e23cc1ea85a91d211d2e306859b0e521da4405843b0e95202e3888ec500211d2e2038aed154a0f840eb81b9088a1b4c5a7863d239a3f844c088df16922b5c3a58e868e5b1aac306859b098a0e5414687290ed20d4c1aa8c090e0a01cc5b787c90e5a075c21d8b4f05e21b4c31e811a8d5713141ca828d0e522cec6e487d9072e2a941a9808f1f9610ec81c43eb89522c041ca828d14d61aac6e485ff16462cec3ec8aa50fae0faa27bc5a70c8235ec2ea43eb811e40e458992330b3e19245458b311236247c61e898709ee32341f546ab872a0a344198dc88baf0e5414687ee898b17fc1ca828d0e521aac25484c50982202c57689c301221fbc5a587d9154a20cc06f8b23167605748048b310ce6169c3208d7b0bad270e0788ce91b11202e1ca828d106a3722355c5ff072a0a3439486ab01e2012438387850f3e037c591880b00263722405cb4f02da1fbc5988b4b0fae24ba355c71113cd17fe39484c7198217fc07e880a8bff0e54263828d0bd617fc6e444f588d21f221cac769009a0e5416fcc8f1695013611b90670e52352c5f981b500221c4416f8a4d009a13d43e4443189b21fbc14682370d5603c44ba9099086225ce552837315d91aae146835b14d601141bf8fe315d9065655f87ef19de0d6c57688390329199e18387690cc733b43e4420b94620e34183800b0ed2082c5a582450f9220e435589730fa2198c2f780450ae2134c13a80d5221e006c333497394d60e344e18b010b2630dc8878aa48d571da4183800b1462082c12288390f922d2c1c686ab13862c0433d83af0b2608bc6048011007a25ca4e1cb2316762d3c020910319711aae60f86ab0fa31a8434e80108d57303459d876924c2380c2f787c9162615c456b8be1154a43c40478b4b0ed2192464e8c371a4633c4632889f157e29ac2cf85a113162bb45918b31128a0c1c07a82450fd628c430487c90b0a1adc33886630305182600587b50afe1a742f7408f8c12270c1468a8907ae0c3435a8bc9166219045e78329130e260401182af0402231c4728b49140a29043b587d716261aac04785130c4a209c3e84bc993860c6c35a800b1059270e4138b4f17be2c8c41a8aed1386082c59849c393862f241b88a6a97bf1ad48768bdf0c9218425efd00f0c112f264e18a6b18e618424e1c6b1157e209c3fb8b4e913f0a3408146ab925e1aaa304c83515d915b60838a41138a28143048abf106a20cc5768b3b0fae209c58980a521d62d3c598856d1be9182630487e90fae2c4c0528b310c86209c41a8aed113e242e1f0906e913f2d3c9338cbd0ce238041f946b19066209c35846118fae2c4a304cb4721e22d243b5876d1482) (ReplayFast.packedGroup 6 0x32ec1958e87186602e42d98143125a224c45c81f28beb260c7a88df68bc70e4c04845d798ca2bda2e9c20f184e1bb206ec0dd01b636241a945c99cfa2a4c1bb8b608b871c8412245bfa53232cc008842b1b3629222d5c72b048916a65fb83188b2f33fc376458b862a22522c0c23704d915b68ec91cb06a5147e62490128a37165c250850a89eb332424586b71cea397a268d03907ae3b62263c7610eca15ec29644c5878610ec21c801088d316fc72f44318952360a1e3cae90c822bd21dec72f019a1e5c62b87d1230200421d7c7970ec10e563ce876085e70f9c7368ef484cf0dbc17984110f1e099a1b4cbbd10d63c9c74b43258ce619e435742ed89662b8a115cf2b20521f220e0cc690c02131c6c2872301e6179c2c090b4834736f44fc8aaa83371914431417385da4592088c3cf1739010e32188ee8083261c4ca8d8d10c1009e32085a710b21d44801401380862d2c009811114d5004e0098b1300860102009c02715da010c5a580130b62029459888330381010e0098043113d01f632181728087068c0cd802715da010c5a7800b166208ac59d864118ca2a941928a6b073a01f458080470e7e0da477d843d0b9245342c989870a1230fc25484c307233df45914369804e0e2a0d1c19b004e2bb46328aa5064a29ac03e8b0109e20e74023873f1df60e7c11c801106a6164c6c484bd0a11066e0138aed00862d3c0058b3104562cec3208c65154a0c94535839d00fa2c044e286070c02066c5898b230ce233bc40f8abf140a29041a9817321a1066e0138aed00862d3c1158b3b18ca2a9403e8b01002643c41ce86070c022c4c591819b19de068c55f8ad7087a4a42192c0270ac62bb2115c04310522d3a021c02715da010c589856314d601f458080130fd61fbc677871320ea0d6c1b98abf154a082c59d8e3b0d4a2c8a105c047073e166c3068dab0a16120c0648d890269010e0138aed00861fba0efc30f0409043634c8cd2811f104c58b407d89b2004c03e9239169501f60868b31011e04443ec807d0b42184203ecabf154a009c57683e114d6004c878807d0c21071e7dc880483832f446de408f811e2c8c35887d9154a0434598802715da29ac3eb8b13017e190c7e7408f811e2cc4086c01309a1023e04788331675023e08684b3004e2bb40cd84f7011d066e33c86730b850446009856c804f304c08680271bf500ee65585d30971009e00987eb20ea1ff4013803b0fdd00be0658134804f004c3f590750e26009c591838d0fde05bc2e08aa5005e30248879095226100be5528a6b021a1fac5a4876d1482004c83a83070e2e1c4c0138b2310562d3c26c88391676271421887690102020c2ad85930f9216042bd90cf162643ac0cd81c1038e02f40ef891f11123d1492685bd166238f4017860901be04420efc10d130e26549068f6d079a101c5fc41c1907204348758b1316921db45208a0510562d3c26c8b3b08a6271421880ff10be23fc105810f038221ac1158987132a077a115c91f249a16f471e84928417136421889c5021a2d243b68a411086245c2c5885f107243ac415801324ce28145a78b3b08a61aec35f867f128224fc4358bf717aa077e906888520e5066e0de8d5b1f16077c31a81631662210c7df899082df18040238efb19aa07547008a0b0021009e3f588390ffa20ac5a790ed167613640868013138a10c483a8307169229043b68d610fde26641ad89450076009c1e687ff02de3e2435c8843037a245c23a858b0ab63022013c7fd002620e483a810d10562d3c59d87ef21da2d246b0803b13262fdc18387130ba21da4402863d0c822cc401387c90c5626cc0cd8bad0f69066e77d8bed1461009e4e2810d16921db42188a4110722cec41587fd169e43b46b0899317ee2014327884310be1904598801320ea1fbc4ca803b133225144708c3f140a16142c985990d7a06f43dd820b1812482c06f907f0bb2177456b87cf0b5612dc766802680771e2401d916a832b1a9c49d41258c8a3642086c013168d01f61858c01172501063eb8b4a802701045a587d700822d2c4198b3b106a2bb40098abf00fa2d3c58987d9125e2434598851b1301023e3ec8aa480fb01044138b4a80830104576801309e101060208081011e004c55f87ef00fa0a341b68b0101a629aa03ec10d0f3e2d3c0208013157e1fbc3f5916b032a0d6c146836d16460c941b4870500f90436086883916750436614810d16621ad43f780410102023c0098abf0ed20a341b6830714d61f240698ec101aa15440cd410d811e004c55f87690c821fbc146836d06c60c1c55287c90b0a32844a08a05138a29043f281731625010604780130ed21c4441c8b3b00822cc4320882b169e049456b822b00220e445918395021a2a9458083ed0b26419c3e4866708d22f121c8c22b0022023c62b422b8e221da4047883916761ff44158b4f024a010459886750c82114c0098abf05fe1f242c28ca10fde0d6c146836d06c608d45358aa5075e1f9458083bd162504960098abf011e20e459d804116621c4433a89bf133225143f78b3b0ed20a3418387c90b0a3282020c08f1072004c005812515ae0104591822b16020e441cbc7110e0e133c1a3422b802620e4005812515ae010459187111cb901065a78b3b157e313c1ca80410fde2a94580828d06da00f453541258016)) (q (ReplayFast.packedGroup 6 0x2b943f0917883372fdc0508ff507ae20142a2804d055e008c15a88e1061a212c44983b9083a10344f8819b0b86001428143b9809a238474381e90b8507ce5fb860f01423fd41eb88050a8a01341578023056a23841868a0f15e610347438c3303d205ac433884b10be258c49c81f3125a383c2e182490c2107ce157874f0edd02863078003141e013401182b511c22fdc1eb8ff5100a0abc2a283b901423a1c0f485c304923a343a781eb809a008c5fb8ff507ae20142a282af056a217c357830d06361a64496882d1c1e07ca050c04d00462fdc7fa83d7100a151415782b50142000c1dc884b11ba21f4307810708a623141868419197607ac1c1832b125a16cc92143b98c1e193c41c8b4080070284229804d03fe183c4628bf707ae0c6c40280030c9e19141ea809f01da0c1c3968839165e16ac33d8581028704843f5400397ee3fd41eb88050a8a01341578023056a2384186884b10c6224c452883900aa0924001819b0b8600140f483b5077210740a145c3809a2fdc7fa82af07ae20142a282b500463cea001c0030409028641c80a117ee0f5c40285c30c3e1f846a9461f8c9230dc53445c38b8202865fb860f10723fd41eb88050a8a01343b4802303fe1abc15a830d14e228545a0861b0b863d046c98b190c3e2a3c0f58307125a0284562838d04ea011474a8b4a814301340118bf71fea0f5c4028545055e0ad442588930c1e238418d83ad1a9202a40a180a11712199a2c0c38d0b01187e18d8249105916b61ea8283861a0ad4026802317ee0f5c4028ff50a8a07ac49682af10ce22ec35a88e1118a0cac2d98eb30336187c00189f70dd60a0a04fc04d17ee3fd415783d7100a151401182b511c22314186895b06ee30cc19583d51d1a1d2c2d9809e833701345fb8ff5055e0f5c402854500460ad42d6819a8b87170c5a541318f2e197a04fc61f1d650136462830d07ae0cbc0108d25056a23845fb8ff5100a15140ba809f0dae212c746889310fa01341bc892d0e9e0ed41dc819d01361c2c0a1404d856a2fdc1eb88051fea1514462830d065e00840ba86d71d1a027c357860f11c22d840268ac5125a106438d404d861a183c1eb88c5065e04c402687b514e202fc761404d8d5e183c5b08a0f056a2fdc1eb88051fea1514462830d065e008409881750dae3a3442f809f0ed234941ad88e1081a0dbc7438c331b8e2a3c13f809b16a601dc39b883d009a1a8c23b8de28f6b041c19c86af0c1e2d845fb83d7100a3fd42a288c5061a0cbc0108175056a1b5c42188d91d1a027c69283830e972fdc7fa860f11c20c344968cbb0e371d3c74346d7918a0c341eb832f17ee20140ba8ff51a4a1abc30788e1054e3b441dc819d01361b5c32189cd0286224446d874b16c21064206871a8e97231418683d7065e2fdc402817511c23fd415383b901363b440ce86d70c86050c44789cd0c921db404f8d250d5e0ad418d8377194e0d8c076872d0e9629a441c8a5e8e9716c43fe83ad0e9620e457b8b6922ea27c48ab873b1d9a2b9c62091848e9719242d884070ffa2d1459f8a010e763b348ce905b18824692396c3630e951b5e462830d07ae0cbc4708bf71fea0a9c1dc809b1da20674098880502ea34943fe86d7194e0de40628877111a050c30d872c8e972af441c8ab28e5b1f84572883906691b5e30786d716311c6e65d83828daf1f8409840398072004204fc131118a0c341eb832f17ee20140ba8ff51a4a183c15a88e10b66027c38d82a71da20ee40ce861f0286224443d86d68e37027c2d981750a8a0084425887d0daf03141bc8ec28263231418683d7065e2fdc40281750042349430781310b66027c38d86d701891c6e5fb83d7100a3fd42a286af056a2384186887710fa223442582a71da22d3c1dc841d0c3e050a098c8c507ae349430781310daf0de45a54131861a24b45fb8ff500261d1446283d7065e20140ba854500423494357860f056a238418d8b4b140a2d3c746837722d60a9c76880ed0e760ee45a3809b0db21b5c4238849112621f445d81310e173d1c06241f38d6a3aca098c41b083a07cc09845ad97ee0f5c40286451fea151415a88e1061a16b40f5892c8d330ad45fb83d71fea2014322869901fd1bae5fb8ff50e8a1baa34cc545056a23841eb830d0d3216b449646eb8fc2004a34cc6dd0eda1a62358ca0f139e2de2357c8290d491aae39b8307071a09d2352c00b17ee0f5c3fe8805066a1f844c2469991c237fc3a786988b5b187c2d681e922d91a6609e83b883d70abc85081ea8ccf0d8466c89be8c571f54598461197ee3234470840d186605ac5c18545061a015449686b50c3e1952307ce9b17ee3d044198e64856b014c027806b00da014403482b50a7918266d38cb8856b0ad43f08a32856b2fdc67882b50c0b292c2ffc06d00d601a4029804f00a21f5429e42b58c8628ec3248a3d118a0f5c1868c3714320ad42cf85b3146e0cac606836314490ad615a8a1d061a0f5c3218bf71fea1da43f48a3b118a2f642ff80b9065e07fc5208a7b1c3e1bb22ffc30d125a2fdc7fa806b00d2013c47085ff112222dc0a181f322d917fe186892d143a275c4cf8051118a0f5c45281eb1a4a329c1b18a2d144a181442286d90bfd181636b85ff94821bac52242b597ee190c15a8ff50fd201ac034804f11c223141eb830d06ee) (q (ReplayFast.packedGroup 6 0xc16001884285f7000c42f42f38062373216bc00319350b06001803110c10ad6575832515cd0abe2598ba2851f1c6461c408580620212141ce07151108ae30692ac83e70d545e683508337468c56e41758e7e140201ac0350fdd047e01882d91a3618c201ac03506d6047a0a3c9c7067a3d8a01ac03d0fc62a22018ca0503e6283c01889dd186e066a018c14713c207cc50787ef140a05d40188a0903e6283c01a82298e5608dc7c0811d12ea1c420a3c1f3141e28140a387ee84372ee40b5c7112121051e0f98a0f06ee066a01ac9e906c6066a019c39318b500c6018814713c900c60f98a0f0062285c4158c6513e100c60f98a0f0fd600cc4a988d5101e07cc507803113f61c4c38a871713ea278450287db186e05ac4ee88390bf227c41b982fb0d2100ce40781f3141e00c44fd8033133a00d44788a0d04362fdc462822b0e261c5438b89f513c228143ed87e1142627dc00289ed050627c441d83e104523d1c38089ff0f0a1a344654283901e20e40b5422b8006086c4628bf717b207cc5078035006623c44ce86fd140a1f2c3ed87e1142627dc18c822913e220e450086491fbe20142da82b11f3908a6001831906e632345c182f32461086e0f98a0f0fd623340f98a0f006a00cc4788a0d101e00c44fd87130e2a1c5c4fa89e1140a1dcc3ed8c3713ba18040b588391b56166c4f884c3182a0dcc008810d0d2105ae5078c3713ba20ec3f7816f06c627a2018ca0502d627fc0188a171c8e284c01a8829105628044f8867309ee066e3f189e4806305ac4ff85a7006200d434085df124e2f645fb81f3141e28143f187e113ca27dc0cd86430fde3d14193880483e71f5450241eb800619046b388050c4a189c158853902d23a320cdc7db142505ae2e38a0f0fd6171c507819b1402002c50b8035006219e42ee8a05006624ac4a788f1141a4a640b587150e2e27d44f087e10fc627943f78c3718ca0d6c1b189dd13e227a4023830700d630243558efb03ee00440ea80f11a1e35bc0c480dc8337171c50787ef140a20e40bac7e313e20dcc4f2416b940a05ac3998a0e82d7051c4f287130fe20ddc502873713c1051e3f18a048223278c55140f985320a440a881470a42019a066c07f01021314227409f86b20d4c1c98f3680db20d4036408d970a0ae4409408999e20f5c4c388c7139901b63978d1f0fa6209c3eb82a90fb236f43ea8e7d0e5e12a403682d701123aac10e808d07d6027c57c88d2813f027c0668a5f15ce2b945748b69199903361f08ff3119a23147fc409f9572296c55b8abb017e1a041a4408da07213cc696808d15ea2b1c5398b1b02222caa046c0030c1e23349478ffd0d222acc4d7928b14b5022603684cd099e033400882a90fae1f4c413872f0f2e3aac11880f9092e022491986a1077a45c42248b9f233e19ba044c7d301f2125c3cb87d905ae1f5c19a850701121fe42f440898fae1f646de87d3203606cc05880b308d634b4268406d89520aa441380cd0e5e0e943cb8709043a08c4419806d10ea426c3018a8301e617a40d981ad016204dc063826313de1ebc822406d8fa61f5c3ea8e7d00da2bb43eb8dbd011223344938ff301170ae45f240898fae36f45fb860f191a40e41f5853480db456c523400380061812035c3a3045101a603c806680a70d442f1835880a315f4604400380061fba027c695174d013611b8c548007000c51683730115000e0018e45149d000e04f8a2106c628941bc8a1902d628f41ad882b14a6000c33c819b146e28cc7aa864914520f5c0ba400382d628f404f8a211056294c044808d0d7a0d8c51283791432114c1ad804d143a01b4035806900a6013c0288943128224fc61f800317aa28a440b88131f0a3d542118a51146e23b444387eb0dea3a9a0cdc6710cf239e20bac089011a2f2c402416b813e28841b9883914590286254860a809b17fc525804d06ee022e04f8a20809b17fc525806900d60144036804f00a601345f48a50809b027c510804d1a8a292a026c04d0fa6293a026c09f1442022c51e804d00a201b4029806b009e01a439e80a102d5022e028806d00a601ac0278069009a1cf4050808b106e28b20b5ce9d0c923384860408b87c20dbc7a7808a814301b4035806900a6013c3ea828e809b013404fc7e31481013604f8e45009a09243cb80a102d629043b986ed0fc23fc468f8f2b0ebe2dcc0fd8549136e41143e4822b0b7e0c1414d416b8142027c026824900da01ac0348053009e014429e87970ee61bb43f08d1f16e626dc238822a814301b4035806900a6013c02881310a79027e124897b013e086c16083ae813f09244bd8130809b1c9c6768a4a800b1abc002804d06363a62026c60f06361abc04f8b61000a20b435a88c507ae0c342e4832b009a2a4c1008e1b142e008c15a8bf715ee3fd4402854502ea212c74689390d3207ac32a86db08c90016357860f013e2d8418d82490142001441c91bb0505001605082490d5e027c0268023056a23845fb83d7061a2d145e78ff5100a0abc2a2884b11260ee42e1800503d246da050c6af013e183c5b088c517ee0f5c18d880507b60f545a288392375027e5fb809f049205ac18c819a813f07cc5fb83d701422014462831b252e36dc02a809f0b5905ae0f98bf707ae028440288e1118a0c341d68249033605ac1ea83b706e6) (ReplayFast.packedGroup 6 0xf866b3880315460f845754677810201fc34c45678ace3d8a22dcec90ced0316062832e869b144c287864484070c147df415188223f7435c8e4108b60dac1018254825b03d470085ef099a42dc6fb8359089604b41a681511c9917b6381844301ea1a9c2f6482586220ee206bc0d716611f563af8ec10f91079e0f382048f673bcc7a982970329005e0bf80168e831f9419a41a58342069471b46c98d921f22385c4c50b1b16341e5423b87c208ec185913c8c570e3c2b644c7a35e131a06bc62b166a1f6c06b8b3681f31d7c034c297052203e4008851d1f2601a2214c4290f65126600288e881af1fbc3a080d6820b356c90540d78c562cd4550837306ee0d8c1bc8a8514ce035c55d8ae9020a046630381190932181c39f87d48933075424c410595762ba4385810516651c2e3158b3518b22bf2114c2d50e1504161148b3081af18ac59a837914ce0d8c55d8377150a0dcc574810501ad0b161f98b7e820b18ac59a87eb0e2607d4599871502de2bf206bc62b166a0d8c55d8377150a0dcc5748b1f058a2cbc0828b331f0a2b4c00289930fd61c4c7f28c1d01ae2ce2162c62b166a0dcc41c8ae8820b041458787fd066a18ac5978b35163e0dcc57482c5187e202c3f586f30baa20ac69742c58c562cd41b98987132a2014193831d198a246c44a87eb0de20b1465c8b389017247c44b831f19891fee2c683c28ff30e8c063812e8fe31b741de47d99632319457247d78e223fc23c4c7970f9106a60db81a881a31da461388011ace084406881d90c7a3eb455d45ab8fc61e221eac943130e265468d86b7100220141ea853f0b5505065fb88f91fa902be58c85a112e1001e75780ae8003001c0008140856320044028c930562150c30f406d80da38523eac02f1df600423e9cfb112451f0e3e184748bf724d447c891f128217ea375c1c919c9183e326876b100116c616c861080db1f5c03645679786360a0dfc1bf082623da29cc40f047501b60368d7c8903352455f401d9da60072154c1d701e204da06dc0db24a905a618685c706e2009477f89bc80db20cc036416791ca39da0a0c6eb092504fe50881948187133c86b85ee80db209c0364085827a0212052c649132a264c4cc891f128a2ff43e9409b8b42261c4c0898b123e23944a285b70c4e337c778809b018501b67328e7d0b621f546de806d207248cc315883515da19d42d086490b6232341f08981197a2f5447282d9177a18943138567075e223c052882481c319d45ea88e5102e0b647fb8627033a1842036cdbd00da399432485b10c1e3d044c98981028223946de830d0faa1f6473e882d1b16225415480e121e218ac3a286750c4a189c29e82d9090204fc7fb86d9074a27141dc41418faa1f642d885a1105a0384315406d8faa01b2052c09b02ce0502036c8351cca16c40b4862b246640e405287d900da24ba0b4c1691cfa19d490041698c92264c5fb853902d218aa29cc5b1100a48cc3ec91b082d3192473e899317ee1a2c3a2880510020ac447c85a10cea1894313853902d2271430f47e9817e00c23e9c6b9039600c23e8cbd511ca3c922e7c9950b9e26623ddc151078919de5de82d9075d0386052873b01c1073e3dd81ce8ac3158433b47bb8692226a3dac1b900e501b6036882c8edf22d41d7458d82fe2e3a24fc0b90182191208cc0d102310e5639f839482330e8c08c43958b32142a123c24724a20e5224cc0f1168500be0238393093e019c4d084991cd208bc6c4802e893f127c2c6850a8e9f282c0ae817d035a04da3a5c3931b491d063f18b3084171cfc105473d82fe24f22e7c91f187e173a399d02b13651cbe4bd8e6a8e4f072c672420384060bea38dc08300fe05f2385c3a51152089a37ec8f9124d1bde33886351a5d1bae02d89008daf020c3d289ba8cef0dac711434d869a02c2221c4430ced1ac606f8de88d5f315c388901f00211aae91b8aae8d4703440c74699802210ec55a469196b22aa41b18ac28d17004c400455981ea156482c4667a3321fba32fc2f3102d19563b6876b05f5193e5a08b2921de19cc0058b3486bf35a4547835f1589173e4a284f48aeb15d42e7411f9286047a2e4ca9f0b4e2a821aec35d0556233c2e44645876e0bea318c94b129e2fdc4cb8c93177a18be1b582fa8007000c358461f80063a3203ec0031b8900c6018800300f90da6018800306d10106018800300810b360018031059918460188003187508ee01880030475182e018862e8c0b000c3a04603800600c474840438062000c02140158062000c00a4037800600c401b40ff800603fa0c2c00303091196018800308c912ee01884ba8bff00c4001928a8bc7000c0188cb48b9300c400186f68b8f00c40018f6e8b8700c485945bf800600c434545b38062000c7b2413d8062000c09e42ab800600c415545ad8062000c79345ab800641ca29ec0310006321a290c03100063212283c0031dc5140e0188e5689e700c470744d18006387224bc00300622df2247c03100063b32238c0310006328a224c00300623772211c03114a90fae0188003091d0f560188ec6801300c400443bd806221021dcc03110890ede018883c875f00c40018b76874b00c4001886e86d7000c018886a86a300c4001884c869300c4001886480e300c40018070867b000c433405b8006016a192c00310c5)))) (q (q (ReplayFast.packedGroup 6 0x20ac49a88bf15e6247c4c582b12175066e39a800b105618040cd85470ade41142428ed50dda1f8c4bd419b8c021f2416d82b30612011c284850b09861212080c7990ee61d7c708810100da2c1c286800b01ae2ca432785a703362d4c64886fd04cb01b400580d71652169c3278b5f142a18920cdcde10e420072080c06d0f321dcc3af8ec1048609dc005810110562b14579882316be28541328195052e01d41718add03361f247f8840907a20ed439b88e313962a3a132c7990ee61d7c4108265213e2edc2208fef00220a4e293857724aa17ba132c06d0f322084415882316be2bcc1e88ac50626101c402898111be0ed413b8b4b04871dcc5ca410180da1e640058b07168203d44118b5f142a0404410844316961dcc4e8875e820301b44118b5f067220ac579880f139e19c40ca881f0ab20b1c3818a8f155648944028ce506de04044c381c9038623cc4a088c71bf21adc2c3836b06920bec47583d3084a0bd2080c06d00162fdc4148a151009005e036800b087a090c00b82930202209c132429380da10f400580830e160b8c132c2df1455097600983e082032ad408087fa848710f41a9835b002e059e3f7815b80da2d2a053c82b19ba1f2200bc06d002e3bcc21e80a706b20b8c0fc8d6b1b2a306c09d835306b60d3c3f087e31052090c11b8265128e1bb42458293089a1fbc9124017887a029c1ac801703f60b8c1df8ab4802f10f41e5817f079a029c1ac834f0016309c12e82b702b6090c0ca801b089607dc00b89a90dda02042f785e909da134a0adc06d10560d3c053825d02fe309c414813b079a10f41a983590016020c03f8c7d05d60b7411f815b1ea619c4199846d0e261cd426985eb02ce0e243f2861882cf01b400580d7075632a429a88050fd626040b38b1888db1f24376854f08da035427585ea86670ccc397446d8a9e13e406a42b7905210f41ac82b704860bac38d8f52856f20a421e83cb02760d6400581f7002e06cc4d486ed091611b2121c2430f3e37843908f530afa0adc831425d82fe309c414813b079a10f41a98359123208dc132825d0dda122c149846d8fc2113600580d7101e14d426a8805130e260448f88e50b6a36fc3134293832a17a47a985ef09da1e942ce40a7887a002c053858d0785029e03680a7087a002c080808305ce0b8c16d8f5314560a4c1e2846d10521c6c07d87e30bca03d46d783ab0a621cdc244849b0dca4a92149c00b087a029c08082e71ea60b6c04191c3171e018c29888290e361794244849b0dca1b849524101956a0a740308b8e814f10f400581010526029a080d0db002d029e414834f02023d4c05380fd12c9029e1a7800b087a209c515835b03ca037c3f7806d0016035c4e78b59165228543278b410b4e36ec4938c3f11f2424c31386250eda1d344968d1b014e0d32080c06d001610f44138a2b06b6037c06b8671036e0654080838f07121fbc5948a1515e62aac6468929130d0d3e036843d00162d7c1a786991ea6113400b829303f606541ac8a2b02020e3c1c483931b71113621e85cb06b211347ba8ab4889b172c226806d16be2464548843d06b208fc5aa871700da10f41a9835b0fea2d7a226c43d0b961a647a9834f002215f42b98819078605fc6f08c270899206634c8f53069e00442b9857d087a172c6ca8de10899172e21e800b0b96002c21e80830e160b8c515835b00da1fbc5af4699869e10f434c881910863cb455a484380162e3c030817f1a723bca40cc43d212e0d6234cc34f087a002c34c80178786005c1e54699869e0b9c4b2450f86220d321a7c43d0016020403f850f035e03c434c83c5104e11b41a7450f887a0d642878f53056e06cc7e9450f80da10f41a9835b06b22d7c2878b71045e112c5488be916a9143e3cf850e8fb31bb43f1872e8a1f006c21e835306b201fc121882b07260d3a07cc0f90ec111361a983590486099413087c8886b031c05843c7a45e3c421abc1b9036a18ec91180b0869f01b45af8a730ac62bd2042c0a70a26143c04241d180da1c4c579871714fa3bec02384070c1a1804303897703a22b2c21e8af70b262bac15a8ae715ca1c4c1a784a90dea141440c848b132a247c3ed91b8869f13ec57b41d180da1f8c54c87131df6183457983ad089a0f1c3f741378c022b9c3038ae50b3e183457582b50e260e4c14f8aef0fc62a640408137080e110c21d8af7159613ec37a86f31bc904de1c9835281bb011c3f08efb0fc60d3c1ab822f086a39bc09b813503a2037221ac0f108690d5e023827106ae25d4104843592ee35346c4434f9df6011c71789771cde164c4d0834f0a12120c13882091b110f1e036837316d636dc21a924b15da002c57587db15ea0f1c3ec4435886a2bb23ecc06d16d6002c06b871306e62bac6db835b0e2a2bb45718b8b008e3bec57382b50fb20f348d8843d1836437c94881b306a605f44be857301d636223ecc06d0b4e0dcc38a8ae306b620146728987037a30fc7be8f610de6037c40581370c0e1f62420c84101ae210c3f78845908a461c54c484586e630dc52f484380da2d045798a7115562d7c1b8884e90832b2c5bd8a96907f002c06b483d8cfa345a277c995008232e20fcc1f909dd1dbe3b78280906f424c4c94835852e3c543ad92408b972ad45c7806102fe172a419c18d0809209e0fd858d1ad5) (ReplayFast.packedGroup 6 0x2aac38c821d02a10066720894117ee200440287690031026e0368b190c92027c4e78745132626645fb89451002201435b83e30a7e187a03ac06d16822d7c58c8649001a39fc4e787451652193c2cf809f201e2edc03a80d7014a0f8c04d80630a66148c17d815716a6310408189951326247c5fb82b11ebd040e7ee82d906d502962cf8649100a33944c389810396070c48f8c3f17aa15ac2db85d91d4a311416c8184813701b432489cf08a648941f19069080e205c27d89951332247c4a28f5f0a821adc26d855f040501d62cf8649001a39fc3a280a51fba205c03a853d130224fc22b880480eb01b4324800d1cfe403c5db80a5102e101c7cc87851eba0b642cf8c4108b62e0443c8b4b01361dcc402801981f230c2006c06d0e8a0064414882300ea00340818b4b101e1354005833501ae27145a68b131676373c63285630062250435c86b70fde117440289871302026c48f88e510ee42ec312890f0a8211ec2ae410380da00645a587e50032029c03a4101955a190455140a78fde0dcc552409f87ca1baa049cdbb0b4e028c747889d117e189a006c019105201d4006809302c213c42298b470fd6367c2b18b8b14d5024e3cc8093013e2e5c036809f001a01d441188290032002c053814b0e0604045348b4106fe040a080c06d013e002c3cc80191052208c03a800d104219c4053810102961c0c0c78b5f15ba090c538418fa0ea3abc3f6414b80da114c7d941018016035c00c882910460034080814b0c822d320a5c06d16822a1c551907519150406414882300161d02053c06d08a6453c05381011429029e22980a7020347e408140a780da2b745478d33032622ba04fc093013e4452049c06d001a00643cc81951042024c0538011036a04044ac874282031e64049809f00ea114c0058101208a01942a389ba82031e6404f875e814f01b4006809f00ea114c00c8799098615dc2b887430ec61f2415986d681271e640ca88210126029c21f809f00ea114c3cc875f2192052a053c799032a208403a8453014e1e64410800d104620a403a80190016035c08085ee829715bc36b4101880e03d4611814a812701b43cc81951042101c006809f104620a403a84530032002c06b87130f8a1d0c0498fef0202256407a87eb029701b45478a7106f6066a080c1951042029e3d68446812701b43a18713032a20842038453001625642f387ad0c0217cc0f18011066a19a42c1852701f6470c05584470fd601b44d385270a3a2d045af8a710396071c1e6818e801b027c3cc800b001a3fbc78a80931756065484d81011ea63e7c51c409380da027c3cc800d1fde03e478a814b0a1a208c414800b012600746b6872b1472090460d83cd014e2d7c50a82650d5a2012053c799013e052c0498ced0039024e036809f001a3c543cc8fef029601d422988231052002c0498c670e52279c17084c1087e121482287bb10421ebc6d78547014e25f40d6826304c21f941ca8615019235ba00ec01d0e0d003604f814b0a1a1e643b08823105201d40058219145e0b8c0fd8065208a347c389872b048200343f5828a85272fdc00580d723622f3c56a86a515450a2e036800b16be2b7450a82650d5a22ba006c195001a208210cc06d003243fc755409f80161ddc04f82190f7e1d6c7558a2f1765090e1e88726843301b400580191052208c03a809f04322d2c5a687ef16460dcc5a38ad71b9e2cec55282e50fca2c4a10cc06d013e1ddc3ba882300ea00643cc8243169613c4145806d01ea002c3f38e0318da065440f904504320d62145c0f500161c0c4c1881f145e1d9c82285ee848701b400c807520922d2a0cdc06d16822d7c56e884f14e1027e6cb807500321e640b0819b013e13c20cdc16100ea0064278816110521da4411807508a600643cc800b01ae3d4c21e86710486066c4c38c3f0fde0d6c1a980df1b762c8a121c82300322d320cdc8010e820f820b0c06d00322d2a080c83518ae004204fcf530f661cf40ca40759056006457640698e7e011c3068efc803320a43cc87730ebe090c0058101003201d44118fef00d220ac0b087e3033620841e2857902ba36bc8228de1013e27620cdc43d13b105863cc877300ea208c00c810102c21d7a0c7c18f098d0586286800b01ae203c3f087e309aa0cd40b086710af205f46cd8625079a24d445f891f1316201420541619ea627e203ac7e100ea040412182770f32002c3f187db052a208419a8407025620ac8a98c6515e901d600c81010f321dcc3af8243001615e438d8485143633b4376401982021e643b9875f048600640cd8ec102c201d433141618f321dcc121875f02c2066c005819514362084145848500221bb40da87211c250a2e3cc88210ee6090c3af8161105615dc86c912e82c32eac7f782970022065414940198ee61e64411882b0ebe090c00580191042427c0b0843d08820f041dd801103c61f8429385770a3a17bc33484c7209e063a0b0c7990032208420388231056002c3f1884080331dcc3cc8823105604043af824300161aa40ca86a703c60a5c03a828b056e1cd43f087c90cd2151c3f1852d00ce0ff400c8161031d0ade7608662820301b44158af3020201b44118b5f14e2002c06b87e116322f44837410180da273c3cc87730ebe1434121800b0e8a04043f083651632066c7088b5f04ca)) (q (ReplayFast.packedGroup 6 0xd5e3918a34869f1ce420a434987320fd208ac72302290476392811c85eb1cfc77d404f8bf2013a15ac79f1fe10aa67458bc0851700341454121824235fa10bc21702950a4e925807484e3494c5db424d89ca055a122d16b02b50746126896c82b344b473f4137890626da076c0ed03c5032e6db82df00be0d6c16f8db715320de45038a5e80bf1c447c0400b85be36dc005837300be2bbc11b837914be3e040fa879f0e220ad48dd8975019605641994127a0b61ed417a405f80160dcc02f812681d718cc06b40dd8c6a035a02fcdb70e7e36dc16f800b06e60de452f80eb046608bc02f80f11d96362425e80470b26141424d8aec80bf017c0058db705be0dcc1bc8a5f06b602040238e6f0fd62bb40e8835280bf03ac6db82df0466017c6db82df00160dcc1bc8a5f06b61fac576813701b90566203843b09322b2a075c00b06e60de452f835b05be36dc1aa8efb008e09c40788ecb0b262bb402382091b1212f4075400b9b6e0b7c1ad8a9906fe2964122815905262a6c023800b0e622fcc52685ae85272a646db82df02b231645538aa50e220d0a122cdb705be08dc92583351b6e0b7c11b8245153105660ac924b06e60cd41b9824586fe002c52c415985be0dcc1bf8a5901e236dc1ad8bf2827b18ec06b40cb86e638fa050c73f105e0374576400b9532028400540a788760d4a050c7db014d002e54c8333014200348dd800b0c1a18043038aa302b22a7a005c0cb014200348dd8a9905be04f454b800b0d56103406b86711ec619ac54f8b7f1545032e050800d23762a6419982df1b6e1cfc77d80cb15462e2c0538a9f0fc2056671d8a9c827b028400691bb15320ccc6db80470e7e0b7c1ad813d15462e2c54f874f13c638ec65c8c19153a1e1422a845919ca04048ee80d6827b028400691bb05be36dc39f8efb008e0d6c0bd82a90b3636ac09e8a9f1d7623d425e857d0526101c7b1901701ad002e050800b05be36dc39f8efb008e0d6c0ac86ab0ce2380408882a90b3636ac75d850b097a15dc931929923ae129a0acc3331532264c0658bf7154647343248356819704f416f8db715320dfc52c80a124960d6c4ca89931336247c5fb885718b22a6c023860d05523aec006859115320dfc52c860d1b6e011c16f80a102f62a7c199835b23761cfc50581590a12122c25e8577048a2ed46c481350166032c6018a9c85270b7c1ad84fd1b1204d4065846a848b2a6454b91b1239a1034914863d0ed21b4c0de87c905e2118a09ec2df1b6e2a641bf8a5924960d6c62c8a9b008e183439f82a90aea3aea050ca9906fe29646db82df027a02840bdcb7f07e608cc17a413d82f6035c54c833306fe29649258db705be04f462c8a9b1716091454f413d82f6035c0808aa315522a64199837f14b2492c6db82df027a46ec36f8675133232f44a2845d0d7104f606b81011552005c1498927069247344c088e5152e2a8c06b86d513562a7c2e481111efa4a542908627096a0c543b5876d027909165519269002e0a4c49387eb0dea3df2050c17b014220a493440a1953e2a649258db701ae17241bf8a59014220a455740a195521b547cc8681132a1de461f8a9b008e18340508d8282f72a64199837f14b2492c6db82df06b6002c8dd834f06be0cd412280471b56166c3068efd0a161a3c2bb857f11ea3eec31a86d302f6019c2508aa486bf2a7c5518e3b06af2a743f080a6869f30341a4cb8b066b316454d4333955a385c1b98af485eb03d41c9835485cb2b1c909880085c7495421a406d80da3a8a057c06d015d0b86036869085bf01b486642dd80da0d7a15bc06d0c9d0ac60368558800701b4001429980da2072145c06d0f010a16036870e835701b40d5426f80da4792132c06d1c650916036824484c701b43f9426180da4892125c06d16d5090e036915e848301b4885407780da01da10cc06d16e9080e036861283f701b41d541e380da2a3a0e3c06d15e506b60368614833701b45ac419580da0e9a0c9c06d1589063e036883a82c301b43f3415780da2c1a0a5c06d1651040e0368618813701b4538407580da2d4a02ec26f0746011202cca31085e2fac416401980da01d45a08b5f163219240068e7f08a60064338867501ae01643c2896f103a29240aa84070c7618dc7f085230eba3e3486e922480b301b4006845316822d7c58c8075003239fc33a80d70ce2192402c89871302247c46388df00ba207404d809f80da41aa04dc06d16be2b741e8800d1cfe10345a0867501ae19c42298aab105a44dc7b38497027629c4866863b17c600cc39d80fb1716384a02ec10300ba248c04f809b1f1a20cc1e2405d9fde27cc14c90c9029e0f2402e824a8137248c04f8f8d1066026a081c7d31f623e3404f863b0a4641a41fb809a813f053c1e380d881372ffc4688be306ae004202cc06d1682003473f867501ae19c45af8b190c9222bc5db88cb169500660368b190c92003473f84530e8a403c5db809b188a3f74409881705b23d745628785080e00640388103075e22ec4b58795013e0164142814b244a1c0c3f1904a829701b432489cf100a33944c389811316072c48f894514e2150482d87030b6a2a3c55588710a05027e0368c45158a205c20382d91fba027c4e782fb07c6201467289871316072c22c88ad128a29c435b80f520b61c0c2b08359151e) (q (ReplayFast.packedGroup 6 0x244c943403b833601d44b68d7f0b4219d46f340099d0a25b40cd80931afe078c004801f82b61f8c70c906f04c21db43b58649100a086419489871db2080471e80208013114c22e8bb703c6066c03a86d500da3a144b6809302b635fc00f8339084e03a42e88f570136088c2d085a3001235844ca8993133225344ae89451116021c68588f10e3200fc03782530075021e5e0821f09e6195470c403f833601d46b08999128a264c4ae8995129a1b540368bc111e200fc2af86b70c9220c470b403f89722414484891106a232ac37382a709a100264b685a30b4a0ce42298bb71afe2f0433f867d05ae002430883a51eda241c4ca894d13aa23c438c847c801325b42d28bc11afe19f42d1867f05ae19c40748f570136109c16382530012136438c803f020627542f38953095222c43f18a431d72110c043425384ee0b4478f83c31c2e0f343248fe08013055c33885a10b46169436a8bc104a623c44a5895d0eb232ac2868913027a00240aa81e5002203642618d9c84a7168c2d28bc108fa24143f183bd1d7221c422182010741088e36a8de7112e24b433886750cfe19f44af899512963db4308878b05a21c643ac850d092a03ac31e927a81d3052c15b91ea803f11745db81e3033601d436a806d1d0a25b4049815b1afe064c1118469080e108420f801f17e2342c4ea85a10b4a168c2cf867d1296254c1d783a5000623144ae88d51222220c655827703d238d475c82dd1fce0424074401f8326056c0498469083e10840f180750446114c742896d033635fc5e0871908c638648378649065a007c06083e91db1007e3b5876d0caa03fc19e836b10b622f433e8ff7003e0bdc6f3899508e222b4129432d817e1b543b586491db22f741f485a50b461954011836b065a2fd47fb446983c601d40c9822300da336c231c7e305b91176407815b0fc620b21f5c993000a41ba1efc2d10edd0d362d98f6c828b0364058409382b60c840498e18824b03641e54093869a39fc04981c70f9e35fc0cd8bc10eda1dac3248125075a41bc1878311191a261c4c0898b123e2f544a2929f1fba0514720841107d50d366bf834d20de1ff43e787cd1a460e3e1858bb7002e064a1a6c8231c2d0b5629f85450a863e2448e8cc880b7016c3b84093812604965db830d20dd024e16a8e8512da049408384531afe3d5c1c78427056e024c41f8e7f1c22385c3248353049630fc4a189951722047a049c15b0fb635fc742896d0c7e04947ab82b702960ce408387cf0f9a2f0470b80171cfe00c449389411326024c71b82d91c82289c0c24125824a0b560c9830b20dd04960ad87e31c22385c0ad8d7f024a070e3248320824b070c7088eb9061a2edc00b8e7f084e385c19c809b08a61f3c0ad8d7f0336049416a8c9506431f844b642d5861a2edc3e68d7f1782246c5ec891f17aa2ec44a089870dce201416083cd10260f0c338827705971d6412ac50d01d5070e7088eb9061a2edc00b8e7f084e385c04d87cf02b635fc0cd8bc10ed218f43f0896d1516246c4908bd9123e2f544298941130e3904373880506320b041e6831d0642195440a90ad07860dac0c08d5b058e0b54165866f241607e42a981e30dda1c4c12a41259cfe0c44187830d1c2e1db43e78bc10cea04941a6862511f225044c986e71c8216c440b41259c2e1f3c09283e913020a140bcc8e51731051618d81c717823db440a8fdd1816205c22e846900ea1e3c0e1867505f6223c268846301820f7c0a2817911e511a640a878f1fba302c1d740cd80fe07e40664463838e3ae45e08815181611743c2878f03860bec09f913e88bb3f7422dc5ad102904b6096845988ae1e8c80f4173a13a42643958237124a03f40b98ce9215e03ea22bc409077e0042221c35b06ea37dc04d424b81be03d472d814a839303ac8bd80d6838707240e1862e827f3ae412582191f02078a061c4430f6204fc061445589963782226c44b10522a8a225c82b1d721ad400587ef1d71050632185a1028111060d9801085db16847878f4685d301cc3eb40cb847a2e32027c04f002102864c182e90e0500be54c800b05be36dc1bc8a5f005e05ec573402f80160b7c6db80cb15de2a641bc8a5f05da0d6c2e8844115c61cfc02386e30c1a166c2858efd0afe12f44ef80a111ea122c4148af7089a112c22a802f0cca420a22acae5094611a2225c60d008e112c285444d94be166c30680470e7e142c340844b888e019c2508aec888f076c1e986d28883032c89242ed89523d6c37182ed15cd10fe33984f681f33fbc07c4177a54605da1c4c38908dd10f6030877a886b186c336415f8c36057a217c61b0a59035e31c80d6884b18dc06b4415a2e2035a06cc0d901ad05360a680d68817149406b41498292035a0a7c14f01ad05560aa80d688131a8406b43f58d26035a1f1c68f01ad0f8634680d687a7196c06b43cf8cb2035a1e4c65701ad0f1e29480d6877f1a7406b43bb8a56035a1aec52301ad086e207835c82d30f3c0b4402f8c0e00ba044c30d01110636394821a81ef063407b43ab8a7623f2010c021093d0e9e1b9872c873f0e242fa40cd8f720332115c22b0a01082e1c4820a82df1cfc0b74177868605da1ccc6750d3d008e011860282471ce409140d38e62034a012c02509750e562178c7a870f30243154365870a443a1afc387073d) (ReplayFast.packedGroup 6 0x247c0618bb705321d1c91f906e81872f041378ef902aa0044163828906d6131432a83f71dd23ae2030ce17101e403c5db826f1df20554008828905f213141e682850f0a01b411f82ee8077167c5e08681201e2edc137803b079a0f9432a8061132623e4791862680c30b641b4403b8d020a9c4028179130100a60ad87db002a3a1431e81e9038e00240cd87691c2e00a412c803b00220aac41480751cfe01b414c826f00c203d404d86cb0bce12a436686d5058e1dac3b6896d17821da406181c505ce47020e2d1cf0daa16843b5876d03a623c40e289fd102507163b686830d0a01c41b588bb0caa3bdc1f28c93017a07144c4898b10d22584311875883a716844a586310d060662061cbc10e261cd437c81570c621a0c68b40618d9617a201dc009002a07a431e80fd00c220a403a8e17033639fc036829904de0d6410e803b100a261c4a681e680c3005407e819100fe3a14004876903d2385c31e81c703362f04030816303a6060432a81bb080e09bc0618bb71cfe0f442d68fe080c31c8401482591c2e18f40e384350aa61bb43f1906f03fe07e48fe8b7f098a026c57f8bb6805318f435a806500c210d45bf809b00521b2c0864029907e39fc0328e170ba225b40e3819b00220b1c155807500da1b5414c826f05120f0c1e682bf07ee32f47f088051d72104c4c380bf06e216fc48f88c7129a0cac3e785690df200a42dd42ab8e421aba153c681197909ce0a481ba84b30f3c1e9806684a73a144b6401583d200520f3cc2b11e1027e0aa83f5084900560ad8193013e0b7c0f3883f04c6066c73f8e8512da41c475c830b038e2f043b6876b04c20aac29c8015118e38f47a680c108c9089615982f9089d079e0f38e188447010c0ab420181822f6a0f4c8390011079e0cb8e7f00263a144b685a1032600240cd8bc103ce1d1c3f18eb90bc607020f3c013032e39fc742896d0c8600243f1883904c609847f041c19072071a0cbc829001105461b0809a8127121c28b40419c2e071c0c98bc11cfe0aac7b688c70475007e1588e028013002473f819b0126007c020411d8c4a228c35c405b9afe25b431f85a100ea052c15b826524f62d944a18ba5200e12cc25b83aa808301d436a883f02b61f8c3f08e1912da20ac13082ec803f002473f883f0126056c6bf87690fc61f8470c906f12da19042d087210f3e20ac0e38261027e3234194898703fe247c2cb4009a0de00240ad87210336024c742804103c604745db81e718ae25b46bf805b0b42044c00f8429024a0554204812d827a10942a58272824b00446748f2b0249044e63a845918ed016e0ad872103c6079c62b8769063625b46bf805b0ce219d463b8e19003e1db43b586490852044c48f8987100a0f341e283c301b205544bd91e68227192454585b50b6e026c24581c10fb2055c0f2848d0041016e0f181e712da35fc0d9891b127e22ac4618151132a264c71e889711f21b743a681130a8a192c02d411382b61c8418d81e312da35fc64a8625013604b40e082dd02ae044c94f85b51cce16dc35b84e300460084270825882a306cc46188ab127e246c0ad87210636078c4b68bc11026205c16c87850e8e1d243c68d850e1222740ab8113043a22fc94f805b24f6325435c86b70c4a026c0cb84e1025a108c16e815083cf25b46bf8bc102960adc2cf82d50366246c49f88c3253e016c664808705e61adc4d6881305b2158426d87471749016e5e086491c2e016c41883dd038d06ce5ea88950e8e204a08ec04100a9044e3b58e1880fb31cc04d407b83b21fe2020c15b001201f43f18eb90e4a3a144b680931afe066c5e0804100f6052c15b8e1917a6064c2cf864909de0bcc44b8747197101ee2038a3f0e4a315c0158011032610645db807b046204265b88ab5099a06bc0d985ee80f71c945df870d099a01741048b7080bb0c1c02e807a8083056c51f87e31d721c944b68d7f1c3219240438c57008200440c9811d046e03f44da40879afe2f040a582b70cbd01066bf8649060e056c3b487e31d721c945e08c570022021c3c2874700821f246c288750e12225c06a82310b42154420a84570849021e3b68249178220547f08995079a0f5c1f488c7176e03fc21588a51a1e026c1b0810903ce336a03ec00902b61f8c75c87251d0a2f040e3807d1f02064c384821d0a7241c203ec1c702b61f8c75c86ef12da203c5e087850e221e8403e819304c60b7c40a89951336231c42b823b1c3101f60e38d7f046e2db4254807d176e09bc015897506b2052c15b809b01be044a03ec40d022e13ec04d81f502950026407815b00121f6c0c7403b9216071a004c15b0fb6056c0498e85001200ec0cd896d00ea03a404387e31d72114c124806d1afe385c03e8193084e0e341a991411fda03f407d8457156a0044205814f099203ac773848880fb1b545e0807d13263db47fb8d8d083e0d441b583af1226195418c83e90182261c4c488c71c7a225c4b0832f0a0607a4655407d8c921dac3b68bc117b22fdc4b883190caa03fc18284f3126201f47b68ff71b1a107c1d7407d844a2f044ca8999129a25146b188f10e3e137c26e85bd0d6e1afc05f867f00f9021e5db815b01263a1401d819b00ea1b54036896d1afe1f6c70b86490fc63ae41218d2307ae26242d285a3197a3f844b0867f0cfa00fe20d83510006))))) (q (q (q (ReplayFast.packedGroup 6 0x14c08685e704ce0044261822280a7190c5e085f902f2055a011ce171cfe071c3b5876d17820b1c01186850d06061c1b5891f0caa02f47a240239c2e190c0e3890b050900863ed8e1700ea071c19c819b178219c434b83f307c239fc0368d61132a264c4a68bf711f21f844b680af0b42190c52e82991cee189421c8085033207bc16d82e70df61c4c364400182b60c840cb8e7f0296167c004801503d200ec0ad87db1c2e014c338819b0ed61db403a81c706722f040368de703a635844ca8993187e2fdc4ae91fb1926195407f88a7121e00843638000804324c40a586d517821c7c4ea91f310ba07bc11383b9059e028c0b68caa8003052c03a8d61132a30fc8fd81570e6a166c0e381a912fe09246b08995187e47ec0ab81c713262fdc64988c70b3e379c3b5876d06722f042848049020e000425a87e31d72098410c830f00420c440118330800335844c98bf71926195443f8995187e47ec2cf8de70bbe0004051841301cd014e01d819b001200540f4802902b61f6c0e38339105239fc03680530fc225b40f18e7f0296385c3b5876d00ea1b545e081d3013a0a3c0ab409d9c2e39fc0f181a9176e052c3b5876d00ea1b545e084d90b361cd40d784a9096a12dc11581870916126c48f8265013a3db44c98bf7192603fc0f283b9062241ba0f2c59f03ca403404a409d976e39fc70b876b0eda2f0420884130b660dac4c0865517aa02747cc81e5012906be5e080751c2e1db43b5814b1cfe074c2cf86d511e2087c0f38187035e09920f3ce7f1782385c3b6876b03a623c410f859f0d0e379c0d7c1af0001074e4a7894d132e3dc40c341af9cfe104c208859f1c2e1db436a8bc1013a1954620836a813b39fc2098e170ca60f9464982a7050a2624343896101d60f7c8e340018ed61db47b68a43132a264c4cd891f129a2fdc42b88f11926093c128821f0caa3cc422f88730ffe027400085ba8353052c03a86d517820f442068cfd132a264c4cd894d17ee215c3f0896d04ca324c18b83150caa0edc42e84b511e2093c128845e80a739fc70b81c70fc225b40298109176d014e0a587e304c2030c212815501d6014c04a840b04de4482029c22f041207f41e0805282130fac67e40c38c860a9a04ac0d9084900ee0f48e1102b600ec084820f03c61c843f18eb904320aec03287690012005404a807f03f202040ff81a91c2e00a40d7809301861f8426280eb12da2edc321894881871c8470b81c701861b220d7ce1102b600ec3908769001200540f4809500fe07e40d48e17038e030c6f0410980761da4004801503d238440ad8721012a01fc0fc81a91c2e071c0f380c38f3e39fc3c2808120de13140e940958e223e0480f80110b2a276c3e4403b82b61c840f480150ed21bb43f0803b0556025403280c2807738440ad87690fc2385c0f487e304c23ae439086ed002a071c00480811a4e042434d8ff11bc204fc73f823d026e00ec3e48bb705e2103400288f308bd0426708815b0fc63ae40d48e17002a07a40e387850f3e084c3828109176e10ec1e281af06b104260848e7e842738440f4879f1cfe1e143b4815b0e421bb40408d270fc63ae470b8015038e330401d81d3976e04260028e48807701fc0408e1102b61f844b681a91c2e00a400a8d9b08760424075803b029506a6708815b0e42385c01481e9002a00243b487e112da074c3f186ed07fa36bc00b8e7f012a020403f843b042606a46608109156a052c01d81548353120c09b8705094a0d6427681a884271c847c08de119ba04dc3e440958e421c446f0901f012a39ea0e9c15b002a0afc0e9871103cf3e047f887e30425074e00a81e91c22056c15f807f03f21f8c0e9403b8c8600ea0e9c08107fa101413787c681871c843888f811bc2407c04a912309964232014ce110051010e1e18bb68053065c73f8009005216540f480150ed2056c016807500da010c36286c107c61a540e980c2805b020c04087a10e4241f46f083430f92132c18482bb0dda1f84016404382b61f84004819b002a07a4014819700ea39fc36586cf03a6055c36a8e170ed61db42ad8083038e2f044b68187123e30fc4a681e70b42225c11f814b04ce010c162809a84cf07bc6bc88f0847f1a048fd41e79782066c0f481c70052156c0cb8e7f1c2e1db43b5807512da061c48f863d00da056c00486b50fc6385c73f81c717823ae413082851fc2104420985bf06d63ba432a41d3833601d436a81971cfe01b470b876b0eda07a40ad8009005216542ad863d038e005435a8bc10fc21cd44b68299030e247c0e987e31d7209841428fe1080e104c23581e7082216fc3a58c970135079e2ad8083038e2f043b481e304ce33742df836b0f92167c32a857f01823f5c28041d38c7a25b42ad85a1112e1f8c70b8e7f038e473c75c8261191a0c4418782851fc22624342841112c20f7c00185130eb107162e88e171cfe071c3f1906f04c20dc41428fe1037e10442df4187930e26541a641798b421b5448f894d112e010c2da81ef13aa137447840c382ae052c2d38f990d02341a014c0090d8600a201dc19b12da07a40e380150076385a014c009005220a473f40618b16170a014ce850052056c3ed8e17029625b431e81e9038e0054004819b00760f3c12c8187002a07a40e3819b1c2e00ec03086870d12203c2cf89871302) (ReplayFast.packedGroup 6 0x11d441c80c5079a062454b81330832361c08880ef09cd039e0ec82e9036a06c40dc81330166062c48a842481a30b7c16e8085004e00ec2e28363089a02a455784790efa2ab43f08c2703b2058c069877f05c21e3c3c6836d08a603440088191084604ac0e882dd010a0d8c16f83070b8a0d6c23a8839079a2a8c1018649029219c467240d180760b740428363089a02a455784790f0a4a8a054c0a90fc20742054c08500760d8c16f80a9007602141b1844d155e0d6c16f85c5080e106454b80c5984e07641f887c2813b1804023817702f204e4008809d031210da054c44d155e1da43be8aad18961924073403b804e021416e82df06b63ae41858361013600ec0ac83070efa309c3bf87731c2e076406882e102c6026c5e08769049205fc2148bb7000a0f5c7fa90d51182264c6c38987033e09e413f827d102a302c463836b075e1d4c43b88a1112e081428180a9018905fe0ec83070ed211d441c83cd07e21edc4018d87176e260433882b711822f540a48277102a004478c806c82f303cc0bbc6011b5905260ea8d0f01e60b0c8b781ba8213011c39c85910c1a36945058d80804f1da416f877d184e1dfc3b9882b004e0424091c8391afd042616f808506c6039e41c8aa2804f056417082dd0e6e0b7c1838083010a009c2e28363155a039c62b81dd0117022c12640e785be07640ac8083010202141ad8a9f01ce264c5fb880110063f7c31e83cd03a21a8c23a84512126053a073cc19189e101c54b907f08e9022e62c8aa6804f0d6c75c8e1706160d8404d81d9004e034404583bf18ae01d40368f6d0daa312c4c98e930c7a001428680dd029e2eda068c407083211d483f8bb681171ad415b814b102e361c4c983cd064e0f5c5fb8b9b176e20044b6814f0c7a1a8a013c675126e01b40138c570295021616f808510562b22042c2dd048a1cdc16f8307010a26bc54a80db158e039c35a80d102121e143e485851d8205245608123068e035403f81910f5e15443f082e11bc20b042548987131630fc4a2808b1942115c075412381a20b74122873705be0c1c084878502ed04260688085049a064c07380db158e0b74122873705be0c1c54a85c506b6048c0848407102a264c0028c5915622b04214842b0e2205de3e4857102ed048e0c985c505be07540de8085049a0b740bc8347024505e606880e70d6a0b74122873705be0c1c0a48ac10f42315c3e48217057216143044149810a093462c819282131ad40c98ac70e6e0c1c23a81090572052462b812282130f3435a81091979052635a81930ce20ae433a80ff0247316456041098fc2484a07fc737147e004407981bb0bd217bc0aa81490bee13342018067094a4a72068c0e70326036c56382dd048a1cdc042824d0b8a0b7c3b48c2703b203444c08bd518b22b04091821718ae28fc00880f301fe205449b840708ae09ca07fc2450326036c5638085049a039c16f85c518b22b0416e87370246085c62b877305c2309c0ec81630ed20c1c1ad80ff08ea101c214810882470b7c0c985c5048a036c07380d113022f5461381d905ba0c1c1ad8cb9183203fc67b40d18ed21ad456380d105c904263c7878d152a402c558821107ae2f1c46090d51302361c3a9819f112a0ebc0548eb481ff0d6c16f82dd03261714122873701b6039c61387850ee60b843c38ac10f1e1e340ec81630ed22b1c54a837908a60f34233818902fe0fc44018ab1130e26044c58c3f17aa25143f58d8b08460e9444180ff18ae05dc95180ef002204cc2f081ba81ff0214126819301ce1ad454a8379042e0ae435e84df1d4d039e0c983a71529036e3ed8244817b09641e380af87c603aa051c63d01d502767f580da810b064c2e2802905ba011c54a82df06b60c1c39f806b04ea07dc1228085184e1ba40ec809d0f8649e43e08ccf01a502760c985c500520b7412287e1152a0d6c16f80850efa1da41728987187e309c0ec81d1031236946b7860101be090410b82b90bb102163f0834f00de1cfc0358047060e09d40fb8abd0f9220c42c285930b322b1c2aa80d300ce49e40ec847503120fc46d28ab10c020ae4738406f80d61cfc18382eb03ba1e8406940538e7e0c1c041859304f6077201dc82b05bd00a641c82de8047053c06b4021808e126c03d8122802b0c6c1bb80ec801310a41e240018012056c3f0896d105200ec73f806d0ed2002400a81e90052056c3ed80010336385c3b6802116fe026c3b58075038e1ad45e0802300a6231c4a6806f010a23c437d84a90bce07142fc87ff0ca6055c07f8719114a1f8c75c87a903be3222042cbc1013a258419c8109010902764c489970b662052042c0eb0a1a1b545e080850eb222ec45b82cf03da0cf44548071044e0f941bd81be80df066c00a81e9038e00a401d807502b61da400487db1c2e00043b6802116fe026c73f806d0046014c4a688c70daa2f04037899317ee257464986551166027447881090109027625484b10bce17e40ab40859dee0b2a037c55b03361b543c8871301d6349c37681ff0f5241ba029c76b0eda1b545e0895f130e26540c38c9319fa2054409855b00de159432a8bb70a0e1d6445982771dee0a0426288f103e20f344a588c5191241ba011ce7f16fe026c70b876b0eda071c5e0802300a62654764818680a716845bf809b0daa2f0448f894d112e)) (q (ReplayFast.packedGroup 6 0x88407641a9953a167c54f419f8b4236620ccc549085d065e8fd8e9f0049062e0988a3f143505de3238660822f3ae473f8d7f081a20b408b817683130aa44d541879c221f6c3ef89730fdd017e1ad88451b6e2fcc078805e82db3e0411b878506b2037c0b6417b838e0dc410c809b02f6078a0bfc84502f636da0bcc30f104901c60388dd482ef07d404d416386ba034406b4159953e1a04355402f86e600ba097c35306aa11147ec81e104be04ba0a8cf99102619d459041238d6e047e3398675165902be20580ae81c72fbc7b18b2081a72bdc1be8a92815308bc0f9409d97820e9400182d7120e340438087190971022e3e783b30c4d01467018df700a232a2042c3c701d501be00d80830a320a7202dc6432062135a021c26b04da1cfc022403b86ba1d92014c6430d65009e045804300520adc6bf805b107e056416e82df060e3ae401380a9010a0d6c01d804701a61cfc037806b03ba1f2411688310b0a166470b809d048e01b204ec81302c626645db894520fe1af40de8436807700ec045804300520adc02d883f02b2052c042815701c61e1404e879700ea204c259811f1329027607187850116010c01482b700b620fc0ac82dd05be0c1c75c80a9010a07a404e80750e22204c4c98bf71062385c0b18803176e0f3409c409d80b620fc0ac82e10116038c3c281570076010c01482b71afe052c75c8bc1013a0212071c08b0076010c014808505be038c091409d8966047c277809c823f30fc4a6811f0bb9048e0f48d7f02963ae418588311c2e401412940e380520b7c013815105b900ee045804300520adc02d883f02b2021475c830b004e02a416e82df00761f2c069806f00d601d49288de70ec2066a01dc2dd048a038c39b803a81c700a402d883f0116055c3e58043056e35fc0ac814b1d722f040428785102626544c98c3f17ee32442ec84ab00ea038c3cb82e11c321b744a8860f1b26191201dc08b05be009c16e88311c2e00a418387c91d82091409181570f96010c15b8d7f00b620fc0ac814b1d722f04042875f05c21b7436d84ef187e1764257803b01d6035c16385730881051e5eb875e824718f4013802900b620fc16f87cb0116010c15b8d7f02b2052c16e8307010a3ae41858bc10152041c2298e190fc2182c0e88cc505e60c9c67180e6823f0cfc380405b8116386402182df010a022c054810708a620ac0ac811f005235fc0a586810b4e2f0402d8c3f028e264c5fb88f9073207aa08fc08b05be02a40428eb90616010c41581590296169c0838453112e20e402dc99502961a046bf86411b1a047a029c7e100b5010e16f882b05be20e4045835b05be0b7405480270086014c0ac83071d720214091815182a21cdc122416587761d7a0a8c3070fa904e62158d0e824738446bf8e170f0a25bc3cd816303aa03cc5db842908ea0f3409181bb02aa190433a8284824735fc70b86710812190414240ff9a3e1ebc6ef878880a7056404580a905ba0b7c0f48053107235fc09188311c2e03fc0a887850e221e8c49b80f30856115c09c415185be0b7402981230e5621d40a88429068e34145b84151899e1c1a07fc1d501fd048e16f82dd004e014c41c808b03d205640218085176e10646bf872b060e3ae44188e1702c60f5c86a87f71b0e1e1409d86710f922f5c38380dd0aa2377a04ec08b1c31014e0458e1902b2022c036807505be07a4170804302ae02a4083808508a6048c0ad805313262fdc0e1880080a724dc36a8d8d1fee205419d841f075e0dac4888899038620044c489610eaa2fdc7fb894112961bec47884df095a1afc5d080570a29010e16e82df060e022c75c8027015202141ad80d30e7e01bc035815103ba19ec3e49251045a49e4415883100a616640ac8e17013a41743b0806d0086058e002902e813b1cfc1a787e100ce076404e415183aa05e206dc5fd01b5052618083ef0522497205ec3c7087a02f209cc155037504ae78a8fef0ebe0f1c1dd835d0852004483f87ba82231c4438340ff8e560e5a045c0ff05be0214054836305ba022c1e68307004e1cac08883470256343a088c7a11b1e1f22069c0d30102014a07fc08506c62a9c04583cd004e02a416e82df06b60c1c3f587130e2a0934122804700de0d3c0ee84370f92076421640f98ebe43241ae806681b70fcc143408b81161f8412240d182aa25bc07c408b83a20b740428363089a2abc01380a9020e0b7c229835b060e034441c8aa310622ab432488051302262c5ea89450fd6390438980db152e03fc23a8d0f037a1afc2c287c900de1c4404540ff85ba02141b1844d155e0b7c18380270152101c214842b1fc2014c3c2824d0f9231642b88707154d036e402898117aa36344c5894511be1064189898f1a920ed43c282d30f920dac2c288990d7e05940e640d1810a0d8c06880db155903460e8808506c600a455182dd089a2abc16f8307004e02a41ad8649100a26044c58bd5128a1fac38980e702220344126862903ba020c239809c81a30b740428363089a2abc3f587130ffa009c05482df09b231641228aa708e6119c62b80d081cf204c66586b681a319c433a80fe804f009c12240a9810a17140a88eb8807703940718002804f1dcc05482dd010a00ec1b1844d155e1714013876905be0d6c23c83070e6e1df46138aad03b21f840e880d101ce) (q (ReplayFast.packedGroup 6 0x18f412a40698b3601a2042c773017a03441f08425027a0f4c12c83bb01f20a444b790db14fd00c6740828900061ad43f78eb900ea25b45db8839006100fe2b285be80633864002899311e60f5c1868bc1038e07742e3840d19fa023c2308c0b0f26073a004c21718b20842001c18f007e1fbc144896d0b4235fc73f86751c32190475c800902ce00c44168bb7013a066c0f480f71fbe24dc8498859061e0c444c0878d0f1e264c289800311ca205c0ce8e7680631fbc144896d007e35fc73f8eb9178238640b380090e420c1c0428f8503260c2c07b8773006103de2d086751c32066c0f48937005202963a88858810b168473f86751c32190475c86ef176e090c00283d7178e348c4c088cd04d609f43a3812a807f1fbc6bf8e7f1d722f0470c80090dde059c144896d0c9200fc0e38261191a261c4c688c710ae07ac0c98087022e02145db4087814a25b201fc7ef1c3235fc144896d0c9239fc75c816700121c84229803f105a2edc04e80f703d2052c15b8fdf0b3e34244c389811316247c61f8bd5128a3d7c64b8a2705b2381402b403f9c3235fc4b686491d722f040b38721007e07a47ef89871316247c467894502563e14043819302960c2c8028d0908fe3e22095c3071d7238640b38721176e06ac4a480bf03fe026c33d8581030d021639080850556102408ec1550cee006c0964087947e115c04340f798ae044c214812500fe1024043409d8e421e5c098877302561d7c4bd8ed30dda2dcc0cc408798ae10a40088155027a109407b854b041100fe18387210f2e1dcc3c4803f0256062c37684eb194900fe3908797050d00260b38289007e20b43f78e191d7239fc6bf807512da2edc3248009038e098400c8c8d0336000403689890daa312c49b8cbd12c2101c3388e630eaa09dc28683c3044e03aa004c96d1afe386432481e300ea114c004819b03d201b436a8fdf1896261c4c48981123e25344b08bd51cce398c7fb8d3f1ac20b4433f8611013a0c2c71e40099afe38643248bb7178200244ca89931332247c5fb85a9128a3f7c40283cd07ce0a9a004cbb70ee6114c6bf8e190c9201d47fb80e103260c2c6c681dd023a00240a58087028232e208ec5a10cea204c16c87850ebe143408e862502a6108a004c0d100120fc483f80f906ba1e740f840098012079a070cff708a60ce414085a10cea038440b82d9127e2e44308400980120bfc22b41638bae2aba042c0d1127a07cc042403f85121fbc70c8eb91cfe35fc4b68649007e071c130801906ce0004036809b189632f4203826320b60ada01fc96d1afe386432480751d72059c229803f075a058c0cd81e900da1b547ef8c4b126e261c4c4898112c22f543ab87551fee3584168850d0ce219fc30883af027a03ac1858911029e091471e80670a6614520b1c3071afe3864324807517821cdc3b9819703260c2c018816302960adc04382f3102605062038785029100c60a089951326247c6f78030828319d4324881301ce1e140a0894082c71dcc0f383cd20fe0ca40b181ff0aa61bb20f3c0d10012239c1df8457048e10a43ce8af0832f1dcc1838d7f1c3219245e0873700de052c15b859f017226544cc82f3123e30fc4a2830f06223d7c0bb819681730ce41d6845303ce039c0fc893e807f0c1c6bf8e190c9201d475c81670e6e2edc121830d07ae00144a4898713123b6446689271282264c0ff8961017202fc6c58ff701360e8c33d826d043a3ff40c9824b0552066c03686d50dbe3db471e803e855335fc3b980e70ce20adc2f7835317722ebc3ea42a78e8a187c29f85430d6e16d433885a10011021649e80850022089c21d83c4852f368c0028ace85031dcc0f341f797b2190c64b803083cf109c068814907961e143ae81f71025052606891e10ec21d7c07c8165052e0f1c1f881e680df1dcc0a48427050204148df896900de41fa14cc281020a46fc83f840b099212742444105884e3d5c082400981a204f41e38008850b364c3078284851f085c1208d6104450a263f08166850f1dcc3ea428592a20bea0c3c18700b90a064a38395226109f6472853d033a189a0c3c193043a3ff202dc18700b501060c3804084f7061c1994019830e0062080c1870201005e0c3801684f3061c5464273830e0a62135c1870509099e0c3915a84a7061c3164251830e185a127c1870b9909360c391fc848b061c7c64241830e43da11dc187223d08de0c3919c845b061c8bb422b830e3c12113c1871b61088e0c38b5a831f061c0c74221830e2bd210fc18714e5085e0c38b548427061c5b14211830e2c22107c187165508260c3866e840b061c2024201830e10020fec1870f0507e632080e083ef19c409e41f388ae0f1c09e41f188ae04f20f7c4b502f107b60c38b4c8047007401141eb881e08ea0f0c76903c2004a07fc76901fe004a0f3c7bb002102960c38e7f1afe385c15b80a50295041608290ac83cb192418f831d10aa49320f0c7970255077e0c3830d071d07761f4865301823b620e9c3e90ca60802068c14f1b2e03420e8c3e10bd105860c38160839b0f8451141c5813e3be412c41c3905a2a5a0a9c153126906fe0df8aa8830f20c40c3404f8bf2013a02bce410d6e1ae42b08057084505c60b88422837f0de453741bb94c60de454e408588ae021421281550021013e086804e835f) (ReplayFast.packedGroup 6 0x17ba028c4270531012625f84c3181246fa016c0030016009c7ab802d154e070c0b78334805b000c013800b1eae03d40188049020e012c1ad801502de00cc0a180090006002c2298641005a2d5c56c8251162a093c5e38675197a0c342d082ed130209f40d980a4805b190401680051326316458588850fba013e0028993128229e4007c00f00ad00ce01983070e6e03d422b85ef1bee30242bf84c90ae21f24613814d05c5012e55281610b820126001800b004e0d6c02840318016009c5188059002a2a5a001c003089a20fc0b380310fde071c025879f1bc212a402488290296386421f8d7e8093059c0258003001a1fbc000819b089a077c018883f0dfe013c414809b02ae386413081c7178235fc0248b83136219040e586dd0db6263405d80b506523e1c1db88570b120ab417d404f820e059c02580030ba20ad410e87ef1c3200c413081c7001a00040cd844d03be2f0441f8b831362261c467881b03260a247cd834512da068404c8257005238f43f888808093386413080488097000c00687ef033601d436a8e190062098422681df107e059c024c2ed064100fe3208b10806320ac0014023897e3672001c03101ee000c3d38e7e800703dc01882890006008c3f78e191d72071c4b6814b04c63cca018c289000600c4011816701ee00fc02580490e4230745b68d3502da3a02025c7ef0295012602481631cfd01260b38db91c323ae40e3826112da052c52e80c3130e1e1461f84311bc100fe1448023007e000c14480f71d0200c40118167009e01240ac829500f21fbc0254079845a3d8c107404f8e4230741c98a070e21012e0e3896d02961034799404993262fdc01580491b723862024c643239900ae14b8a9c8007059c0188023000603dc3f0804b009e01e401581fb009201fa015c07902ce000c018802301ee1f84025804f005601fe3f781890326098c70c8eb91cfe071c04d896d061617fa015c43b005501e60b380030062008c07b87e10096013c01fc7ef1d7200fc5db404b82ce1c8462b871100220aac78b8fcb19d2361443a8a3f23c63cac025819500fe023c04a8c2700f20f2a04ac7210f9204dc3ec408f83460a54333803e80ff1c8443a85fd01de04d42f480c7184e1b22027c07f0e42315c06d40318046000c0b380310fde386475c8e7f01ee071c13080810ee6013c0a586810b4e1f844b68643018629743c289810ebe23942868624809f1dcc7778075178238641f987e112da168452e821b130e064c48f804f011e04342fe8f45017e026a047ceef12de00447f7875f143e149c5d4404f8ee63bbc027408180ea2f0470c819b000201b436a8b83131226044b08bd51cc614443aa8bbd1ac23db416885130c3a0e940bc862080fb147c40940719c323d1448d8bb10b4201d45e0819b000201b436a87bd112a1d541f383e9061e143a034c7350b36183403486e3008e0e4c2bf851b11ea019c0ed8108809303f4053404197b21fa47a2403f92da01f470c403795b21c54566402d98b22b32011c00302ce00fc39087ef1c322f0475c8e7f005a034441c80810046052c0e3809b07ea00dc0c98085023900b6001802d0fde2edc73f8eb91c32012404d8071051201044b640719c323ae45db8005119a2f0403885f112da171c0e04071821a0744358819280931fbc0b38003007e3ae401681911c322edc002899311e60c3473f87210d6a041c04e87e1029625b42cf81d31072071c2068f3110da012467e404182d20702016c7ef1c323ae45db8005132623cc1eb830d1cfe2f040b3803f00061ad401680410c7a0f244b68839038e09cc0ee840d011e3cc443685c7009342e41668d12808300fc38887ef1c323ae400288cd1cfe059c39080030082064c80f801102ce1c8462b809480831b447fe402d8e2238645db8005132623cc46683d71cfe1c843778d85029642440c984191bd23ff40728839038e0ea40208c0b059201c2011c0810e421c44024802307a60964613802d02560042011c0490e22008c0688721012b0f8c08b40498e2220e4390859b0092096413482f90606337408d82e88093166c04a8049022a03e204ac34720ce0f8c05782310129020641c80d10e421f8408983f502aa020404f813d07a635b489c8c270dda093468f80cc8103075c0aa83f501021c842cd860d06ae111c3698c27079e096477c843b024a1e24297813c82271c843888113005a004401183d304b2309c095c2f90d9a1f22011c7110e420044068811700461c8461391e30d9100b641c80d10e4216541f1811707a609646138269005a049615e8224822f007407541138b3618341ab80f98236045a068c72107c2315c0688113022e055404f812d07a61e5c3b980f8822f1c84174812481a31c843f08c5707c2073451f801102aa027c09e83d304b244e42e940bd8ca21dac403409d8bfa203407781d0807f000c0b3828900620eb43f78e1917823ae473f807512da03dc0e3803f0296167c10d8193010a066c000806d0daa2e0c4c38989130209944b08bd5061e398c5dd8f71102a0f7c13b8407054a0f0c1e5814f040902163b980d1017a3bbc13781c5002100fe3f78e1901ee09840e380751cfe3ae401880030d6a059c2e883e1010a066c000806d0daa2e0c04e898911e6264c4b0808f102a204c3aa8411007d03de41c8002813b2fdc4ae88010eaa)))) (q (q (ReplayFast.packedGroup 6 0x6401081c704c21f8404340218032003c00482b7029635fc03a8e7f1d72000c013802102ae008c076882d0e3200940cd806d09d100965db8e190006009c3f0896d0c9247ec5e180e0804701d42598d7f1c32008c0008d090641008e2598453020e35fc70c87e112da167c32482af032e13ec620832701822edc20e841b08463392010c019001e002415b8d7f00ea39fc75c8e190006009c010882d176e1f844b686490046066c03680e9063a32f2011c649008603840208992804313642298107056e35fc73f8e19067209243f0806b070625b410e88dd0c9224cc38f8d0b0336065c5db83d7009e1e4c135401982b600260048aa7066a000c0078009154e00645578aa5035e1cdc3f08a9f1546278c71389ab0016114c0d481ad037619243f583d50b9e30fc65c86f50ba9006619a8aaf154a2a8c001800b08a61f8426c8a9f13c6389c4d5800306b606a454e8c410c921fac1ea8717123e30fc53b8f5f198a17642ea8e9f075602cc06f86f51ed21aea004c00f0006002c1bc8019001229945348a7514da008c33c800306f2269410f8021037e34fc4ca8993187e2fdc6c989510c1e0c9401287e10b3e06ea012cde703de1752010c4d90cf2000c1bc89a5043e005439b830708a6009c3b987e10376167c0f2864905e60b6405c804f04e1002600c8003001e002c01387e10042009487d801506f2114c19c8009084e35440a1802b0482083c10b82110446099c7a5402b83ca192401589c9164a2c0c8798b510fd6181417984dd197234243a3903e805700ac4c9802d0fd500ae3248bd917ee25740208031189a201413b8327198a16dc2de8b2715f649ac3e585a309220a143ac8715107a3682012c0190ee6008400180270016005439b830700761f52010c003004e003c00580190fc20084012821316ae2d1458e827909aa2d740f286d5112e22544c3891b100a0c9c2db40258006009c007800b0032008400a806b043a13643f0802b0482083c71082171b460a3c11d822304ce26544cc86d51bce247c4a689450e020c3c18f831102ee12d401285b88057000c00a802705ea002c035822f00320d3c0078021053a087402384d90fc21cdc183835b0056109c6a880c5006e01044a08993006610cc0a8403787862ad483f815504b60362018cbf71ae900ae00183790016114c007802b13922cf45928b1521e62b6411b81e505e60b64027402b80060de400584530056252c4c9803113822c8456a8b3f09fe2c4462083d70daa3db491f89810632254405e844880633fdc01888851b160e9448380370cf234fc8ef804e806f2c9c58686d511e2358423e8d2280632b4469f8ada805700ac0028ad5237a2b6c88481e51bcd008600a806b045e1cdc183867b008e0d3c3f08773006e084c5ab8b45163a09e459684d50062010c020811f124e250471b8e5f0246037c254858500421412018cb2d042608bc5178ae10062001469187eb023e249c3798e5e806f1dcc00a8737060e19ec023806b069e1f8401b89d30482083c71082171b46099c02283ad008618fc070899505e61f3440540459b46274c1178307145e2b7c018830d0c7e1fac1798f9901ce1bc46e58940806f1dcc3a284d9002a1f8439b830706ee00dc4e48b3d164a2c5487981e50c921fac179871d1972039c16c8955127e259c52b8794806f00542298339006e0eb46a880430c860104493899301c23b240a880e316421e4c0d2861080832f6462680408087109c3b9814900772ee44b740378ee60054035822f0e6e0c1c33d8047069e28bc3f58295061a00144a089930062054401980e30de21bd45908b11102240fa019c11f0c82039a018c03b2336019c1dd8d8900f5002600487eb024200dc00289271282264c6c5802d164a2c0c8798b5119720b643c683a511063a9c26f8f8902e21af2016c71515f634fc582401980060054005802702c248e408c85c0801f000c013800f00323ae441c817a8033000c00788390031008e62c8a60803305fc013400f8006009c0078eb91cfe016400c809b06ea0dc40f181c7004600b43f08d5100de02fc038402d801e35fc02c8019004638643208eb90136090c4c3891f1bde0c82011c00306b6009c75c809b06ea078c1b881c7060e015c39b8d7f1c32014413887e112da192404481ff008609d4119804508ae01242f780fd01f6004420580228033016400780751cfe3ae470c8003004e00b401881c704c202043f080188063041c6bf8e190672114c7ab8bb700aa2f1c0028249083610744c983831fee0dac46b402d9afe39fc70c835b006225b4324802d038e0064000806d1896101c6fb402d9cfe3d5c0168bb70066015202cc00f02b5012e02485f30bce0e5422b40319c0632a42be8457005a086409381e2805b03d47ab8059176d003e00180270672002c229804b005a00c400789ab155e389c5518aa714b2040433a83d518b2247c3f081bb0bf616847a286250b6a043c05b853708f6009435c84930db224fc47d806103f1003e0188003001600b4025845306f229d4534821f14da269433a86410fc206ec0208c591282264c35c82d9001d00c6001835b004e012c01681af00160c1c02b87370fc200c40228103149a115c2f385e901fa44a2018c003004e002c0d7805106b60c1c02b8049006203f407d802308160e540084057845e2d9a018c03108ae) (ReplayFast.packedGroup 6 0x83487e80b300ba04a411a87070f86114400e84a9080e06e40d880dd00b62c342b38b4e805f00041fc83070f920354041914b05462fe40ec921900cd00b600083070e5600846cb80cf03b2240c09987ab05f900ae0008015001200d43f780092285003e00087e300021fbc004800f140600d40d340238f42163c3e4400f801200a40018015001220e40058b4f0e56003c00dc0f301de0442007c7ef06b6006400a800f03d900661038000801f000400a8307007a1cac07f800f068e006426688750bde1e143388409126e01f4588401980020324058813b036210546878005079a260446f848115ad003e3958c56801300043f187ef00120d6c0018979001e001c01680d3034e00041ad87290b36183408d816b019615b40eb80f10372101c09986d3019218f426087070f0a0a34625400f80021f8c000800f0fde00241ad800312f200b483b80d30fca00ac1be8aec801f000400480030fde0d6c00780071bee02844928d3701ea2fec011400f82e60002004c0010fc6000c85587ef001e000c855818d034d000e000800300121f8c1c540098012000400187ef00321f8c01340198002006410580152471006600187ef0032006c016c22106fa382a00dc7ef00060064069801b20ee002c3f5802b06fa1c5c577402b94fa2a1c71d8a80803700043f78007073e0284381801b124a34dc7bb4019800200ac0008003005a002c00c402d8002000c3f187ef0fd6060c5c5802795da0dfc53540198fd61f8c92b8987130230fc5ea8b4f22c2006459e8b15164a38ec57740198dea3cd2001c0030031003e544838114d5000e41c800100061f8c00780288007000c004c0151845000e00087e3169e00040048003005a1f8c01384530fde2cec08f8641001627141ea8b2314d6247c61f89c702163d14589402d80021f8c61180010fc62cec00087e3169e00043f192390002000c3f180270fde0d6c00581ad0e7e00b4591803106ba00ba018c6790066261c4c0898b123e30fc5ea89451972255c32484f4805f01943ba80a9208d00b6000873f00061f8c01387ef06b6002c0d6830707f200bc019898113162f544a2803101260ffc0ba85850b26302401684748063002c18380310c7a0914104818103fa04f433880e6806743ac34540318002035c07580910ce23ffa017c00b005e0eec1e38001072a02a401c8364805f0004054802f01ae03ac04889eb06c900be1ca82450412060414d813d0e661d9a016c1bd0d7a1afc33c91a4804f000401e92388007000c01380298b560002013c0010fc6000c007c0352471000e00080030fc6308a001c001052a1fbc3f1923900020e5401687e3060e0d6c39f80030016009459d800f21e2004c345898117aa23945a78bef126e19d4045802912ad003e0138769106e003a016c00122620d92013c5930f361f22007c0010ed2365c6b383fb131625145a78bef0cea101c35c81bd0f85000e000816f00921cfc26c87e3072a0d6c02584570bde03f4008855b0b26003c01687850af6000c4c080a30d15000e59d8bd521e2009c4c3891f169e000c0008bb110a22f542e88d8b102a101c20d848f134645641d2891108ee087448384b90e022d4458a8cab076209fc2818894805b000400783070f92160c115854d08160d2491d80aa804f004c1ed868b1006094c32491df0c9a0f646c589b9004d003e3cd800e80571f8c0f6402785f6112422d40258c8600fa011c0010e06260c11e807301924552010c797028d007e2f68000803307b400ac7e30001003e1e3858280171f94000400986360002002cd671002190c588400397fa26e2000c003004e0014377800904f6002c75c81c7027e08641b887850f2e1e7c38881e300ee026c0008e7f12ea10ec8128bb68017000c004802700be0012004c839000a1bbc00180270012002c13d81c704c204fc75c836f06e21e5c3cf871103c601dc04d80011cfe25d40fa8407056e361a004c82b0012000c0028027215603b475c837501360d6c0078721002a2edc1c38fa101961e8422a8d88802b00240018005004e42ac75c80551cfd003e0ad8009800a000c01390ab002a2a8c2258003000a009c8558015035e0d6c4168a97070e41e47d087a1047a36242658de11549001600488290006009c004800d002e113441f8019001e002c13d82930432071c13081df1afe066c5db81e306e21b54002809b124e00840ab8f7f0296007c176896c80432e2c029401980121134006883f0006009c0b090f1001e002c13d8219038e09740ef81e306e2261c04d801f0296169c44b400f90560026001800900323ae4007809b06e20702007c00f0032052c03a8e7f1d7238640048003004e0ce41ad8107004208640e381e3004601a40ab84b30fc225b42cf8c41004a066c00086d51706261c4c08c3f129a09945ea901511e20c3c1148f6c804b25b42cf8157188212cc19c8773004a249c4c99015047e176c04280df176e33f43c2879306aa05940c2822f012d00965e08e19000a07dc0428bb68047056c00cc0090006006441c8844803300640078aa70012000c01380211b6e008c03483348047006455240219072002200cc009000620e40174009801e000c01380091c323ae473f80751afe052c00c809b06ea0dc40f181c702b61f844b680bf0c923314610891b176e2f540cb8d3f0335006600780091c32)) (q (ReplayFast.packedGroup 5 0xa40018009000a109c85680910001004600280030fd641d441c8009020a00a2007c005004d00360028003215a44d400780ad042a0032000cbeb0001003e1c28000801b0cdc000400987da0002002c015000a00340018017001d001600a8009034e0014004801123f21fba008c00100061fac389907502d610ec11c4009801e0004004820b0fd600041ce8713053e060a007c005071500260c7800580021f8c00281a70002001401a818d184500160f6800100060fb441c882b0fca00f46a887eb21d62cec0c180050b4200243458b4f0fa22602004c0010b42000c1f6828b00421f443b4898120250016000800307da0c1c09c803d0fca0e6c41c882b0fd6060c3888019167643ac38981e11002261c4c58c3f128a2d3c00290f5160233e479a4005800221d400d80c90289000e00087e30fde001401380010fc600240d387ef000a002400191f906b61fac389907502d6046c222856c80131fbc0048005068100260048829000500260048003009a48e2004c1ed0002011c3f7835b0e7e43f41af800305ea1f94002883f24ae261c48f8b131e8a02cc00780091675003e000820100ce0cdc09780f104b63622004c0010006007c41f87e5033e00940029257130e247c58985b5091630fc023873f05ea0e2400885930a0a12a41c840059056000e00087ef0012000c3f183408007000400180090fde280c01a87eb0fc60a0a001c839002a1fbc00491430012003c0018015005607b418387ef06b6002c101802d00262d3c00287850e2200742038d0f079a48344c08bd5011a2b5a00ed0eb1895001600180150056002c3f7835b0012003c101802d03da004c5a78019060e007403180230a9a155c01781d5006200cc09980df082e06d40db86f71a1e03741e680051b0e261c59d8ad70cba106461f8e5b157100be00e8003002a00ac00587ef06b600240078203005a2d3c01185570a9a1cac0318037069600cc01740378002007400180150056002c3f7835b0012003c101802d03da004c5a780230aae15343958019019200bc06f84170dee035c002898713022cec56b8c3f17aa3d844df8ab8805f0004099813508e60cdc12f87088047007418380030e561f242a88585004600ac5eb87ef06b60064004800f0016080c01680650542018c00a81ed002600bc0ea8031006604cc20b815d0dee03740128005131637cc59d403383da004c05981c9000a057c02d89810dee19746034031800203248168132805f1cac008817d046a3c641918407211e202437b80dd102e3124002401d8002000c00a8009001e00ac0f687ef06b6002c101802d0026006439583f9005e08ac0fe83490412) (q (ReplayFast.packedGroup 1 0x1c000800b000a003c00180090019001e00387ee801f280c3f74001802a003c00080031f0a1fbc002914280030054000800f801e1fba000c0050022) (ReplayFast.packedGroup 0 0x2a056c00a8001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2444370 : (runProg 6 (evenMask 217) (s2444370,get4 s2444370 0) p2444370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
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
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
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
  intro h44 h50 h58 h59 h61 h120 h122 h128 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2444370 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z847,Z3963,Z847,Z847⟩,Z1531,Z2258⟩,⟨⟨(R u71 Z312 71),Z3424,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1025 u5 5),Z4037,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1659 1),Z2394⟩,⟨⟨Z522,Z3641,Z522,Z522⟩,⟨Z1200,(R Z4106 u50 50),Z1200,Z1200⟩,Z1846,(R Z2620 u59 59)⟩,⟨⟨(R u70 Z668 70),Z3873,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1395,(R u71 Z2004 71),(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3263 u123 123) u125 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z905,Z3983,Z905,Z905⟩,Z1553,Z2287⟩,⟨⟨(R u1 Z379 1),Z3488,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1055 u69 69),Z4054,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1731,Z2421⟩,⟨⟨Z559,Z3712,Z559,Z559⟩,⟨Z1274,Z4124,Z1274,Z1274⟩,Z1884,(R u120 Z2674 120)⟩,⟨⟨(R u7 Z703 7),Z3900,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1417,(R u57 Z2070 57),(R u120 Z2838 120)⟩⟩,⟨⟨⟨Z162,Z3319,Z162,Z162⟩,⟨Z945,(R Z4001 u50 50),Z945,Z945⟩,Z1576,Z2332⟩,⟨⟨Z440,Z3559,Z440,Z440⟩,⟨(R u70 Z1102 70),Z4071,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1775,Z2462⟩,⟨⟨(R Z601 u5 5),Z3759,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1344 u59 59),Z4144,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u6 Z1923 6),Z2693⟩,⟨⟨Z746,Z3923,Z746,Z746⟩,Z1468,(R u122 Z2155 122),(R u128 (R u120 Z2899 120) 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3373,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z982,Z4020,Z982,Z982⟩,(R Z1610 u64 64),Z2363⟩,⟨⟨Z484,Z3591,Z484,Z484⟩,⟨(R u71 Z1146 71),Z4089,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1811,(R u122 Z2581 122)⟩,⟨⟨(R Z632 u69 69),Z3806,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1378,Z4166,Z1378,Z1378⟩,(R u7 Z1967 7),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z789,Z3945,Z789,Z789⟩,Z1494,Z2201,(R u122 (R u121 Z2980 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3184 u58 58) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z875,Z3967,Z875,Z875⟩,Z1535,Z2265⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3434,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1032,(R Z4041 u50 50),Z1032,Z1032⟩,(R (R Z1687 u105 105) u113 113),Z2401⟩,⟨⟨Z528,Z3651,Z528,Z528⟩,⟨Z1210,Z4111,Z1210,Z1210⟩,Z1850,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u70 Z676 70),Z3877,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1404,Z2022,Z2818⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u128 (R u120 Z3298 120) 128),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z921,Z3987,Z921,Z921⟩,Z1562,(R Z2301 u61 61)⟩,⟨⟨(R u1 Z386 1),Z3501,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1069 6),Z4058,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1746,Z2427⟩,⟨⟨Z564,Z3719,Z564,Z564⟩,⟨(R Z1291 u58 58),Z4129,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1892,(R u120 Z2679 120)⟩,⟨⟨(R u71 Z717 71),Z3906,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1424,(R u57 Z2078 57),Z2843⟩⟩,⟨⟨⟨Z188,Z3325,Z188,Z188⟩,⟨Z951,Z4005,Z951,Z951⟩,Z1582,Z2341⟩,⟨⟨Z450,Z3569,Z450,Z450⟩,⟨(R u7 Z1116 7),Z4076,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1783,(R u128 Z2469 128)⟩,⟨⟨Z610,Z3784,Z610,Z610⟩,⟨Z1353,(R Z4148 u50 50),Z1353,Z1353⟩,(R u70 Z1938 70),Z2703⟩,⟨⟨Z755,Z3927,Z755,Z755⟩,(R (R Z1479 u89 89) u125 125),Z2161,(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3380,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z989,Z4024,Z989,Z989⟩,(R u128 Z1622 128),Z2376⟩,⟨⟨Z496,Z3606,Z496,Z496⟩,⟨(R u71 Z1153 71),Z4093,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1823 u44 44),Z2586⟩,⟨⟨(R u6 Z641 6),Z3823,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1382,(R u7 Z1976 7),Z2753⟩,⟨⟨(R u1 Z798 1),Z3949,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1500,(R (R Z2219 u105 105) u123 123),Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3231,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z886,Z3974,Z886,Z886⟩,Z1543,Z2269⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3445,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1039,Z4046,Z1039,Z1039⟩,Z1704,Z2411⟩,⟨⟨(R Z549 u44 44),Z3663,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u57 Z1226 57),Z4115,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1866,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z686,Z3881,Z686,Z686⟩,Z1408,Z2042,Z2823⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u128 (R u120 Z3305 120) 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z928,Z3992,Z928,Z928⟩,Z1566,Z2317⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3515,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1077 6),Z4063,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1752,Z2432⟩,⟨⟨Z575,Z3733,Z575,Z575⟩,⟨(R Z1295 u58 58),(R Z4133 u50 50),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1902 u69 69),Z2683⟩,⟨⟨(R u71 Z726 71),Z3910,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1439,Z2117,Z2849⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3333,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z960,Z4012,Z960,Z960⟩,Z1586,Z2346⟩,⟨⟨Z460,Z3577,Z460,Z460⟩,⟨(R u7 Z1124 7),Z4080,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1794,(R u128 Z2480 128)⟩,⟨⟨Z618,Z3791,Z618,Z618⟩,⟨(R (R Z1370 u89 89) u123 123),Z4153,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1946 70),Z2712⟩,⟨⟨Z766,Z3934,Z766,Z766⟩,Z1485,Z2170,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3386,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1001,Z4029,Z1001,Z1001⟩,(R u128 Z1628 128),Z2382⟩,⟨⟨Z506,Z3614,Z506,Z506⟩,⟨Z1163,Z4097,Z1163,Z1163⟩,Z1829,Z2595⟩,⟨⟨(R u6 Z648 6),Z3835,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1387,(R u71 Z1991 71),(R (R Z2779 u50 50) u56 56)⟩,⟨⟨(R u1 Z809 1),Z3953,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1510,Z2250,(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3236 u59 59) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z896,Z3979,Z896,Z896⟩,Z1547,Z2275⟩,⟨⟨(R u1 Z370 1),Z3469,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1048,Z4050,Z1048,Z1048⟩,Z1721,Z2415⟩,⟨⟨Z554,Z3696,Z554,Z554⟩,⟨Z1237,Z4120,Z1237,Z1237⟩,Z1879,Z2657⟩,⟨⟨(R u7 Z695 7),Z3885,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1412,(R u120 Z2049 120),(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u128 (R u120 Z3310 120) 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z935,Z3996,Z935,Z935⟩,Z1571,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z431,Z3522,Z431,Z431⟩,⟨(R u70 Z1093 70),Z4067,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1768,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z579,Z3746,Z579,Z579⟩,⟨Z1322,Z4139,Z1322,Z1322⟩,(R u6 Z1915 6),Z2689⟩,⟨⟨(R u71 Z732 71),Z3917,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1453 u61 61),(R (R Z2141 u44 44) u58 58),(R u128 (R u120 Z2890 120) 128)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3341,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z977,Z4016,Z977,Z977⟩,Z1593,Z2357⟩,⟨⟨Z471,Z3582,Z471,Z471⟩,⟨(R u7 Z1130 7),Z4084,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1799,(R u57 Z2503 57)⟩,⟨⟨(R Z627 u69 69),Z3797,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4159,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z1952,(R Z2726 u61 61)⟩,⟨⟨Z777,Z3940,Z777,Z777⟩,Z1490,(R (R Z2193 u44 44) u59 59),(R u122 (R u121 Z2976 121) 122)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3413,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1013,Z4033,Z1013,Z1013⟩,(R u1 Z1644 1),Z2388⟩,⟨⟨Z513,Z3620,Z513,Z513⟩,⟨(R u120 Z1193 120),Z4102,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1836,(R Z2615 u59 59)⟩,⟨⟨Z656,Z3854,Z656,Z656⟩,Z1391,(R u71 Z1999 71),Z2785⟩,⟨⟨(R u65 Z824 65),Z3958,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1518,Z2254,(R u128 (R u122 Z3090 122) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z856,Z3964,Z856,Z856⟩,Z1532,Z2259⟩,⟨⟨(R u71 Z313 71),Z3425,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1027 u5 5),Z4038,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1670 65),Z2396⟩,⟨⟨Z525,Z3642,Z525,Z525⟩,⟨(R u120 Z1202 120),Z4107,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1847,Z2630⟩,⟨⟨(R u70 Z670 70),Z3874,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1400,Z2005,Z2804⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u128 (R u120 Z3292 120) 128),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z907,Z3984,Z907,Z907⟩,Z1555,Z2291⟩,⟨⟨(R u1 Z382 1),Z3489,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1056 u69 69),Z4055,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1733,Z2422⟩,⟨⟨Z560,Z3713,Z560,Z560⟩,⟨Z1275,(R Z4125 u50 50),Z1275,Z1275⟩,Z1886,Z2676⟩,⟨⟨(R u7 Z704 7),Z3902,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1418,(R u57 Z2072 57),(R u120 Z2839 120)⟩⟩,⟨⟨⟨Z163,Z3320,Z163,Z163⟩,⟨Z947,(R Z4002 u50 50),Z947,Z947⟩,Z1578,Z2335⟩,⟨⟨Z442,Z3563,Z442,Z442⟩,⟨(R u70 Z1103 70),Z4072,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1777,(R u128 Z2464 128)⟩,⟨⟨(R Z602 u5 5),Z3760,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1345 u59 59),Z4145,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u6 Z1924 6),Z2697⟩,⟨⟨Z749,Z3924,Z749,Z749⟩,(R (R Z1476 u89 89) u125 125),(R u122 Z2157 122),(R u128 (R u120 Z2900 120) 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3375,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z983,Z4021,Z983,Z983⟩,(R Z1611 u64 64),Z2365⟩,⟨⟨Z490,Z3593,Z490,Z490⟩,⟨(R u71 Z1148 71),Z4090,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1812,(R u122 Z2582 122)⟩,⟨⟨Z633,Z3816,Z633,Z633⟩,⟨Z1379,Z4167,Z1379,Z1379⟩,(R u7 Z1968 7),(R Z2750 u125 125)⟩,⟨⟨Z790,Z3946,Z790,Z790⟩,Z1496,Z2203,(R u122 (R u121 Z2981 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 (R u122 Z3196 122) 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z876,Z3968,Z876,Z876⟩,Z1537,Z2266⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3439,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1034,Z4042,Z1034,Z1034⟩,Z1693,Z2404⟩,⟨⟨Z530,Z3654,Z530,Z530⟩,⟨(R u57 Z1220 57),Z4112,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1851,(R Z2643 u113 113)⟩,⟨⟨(R u70 Z677 70),Z3878,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1405,(R Z2034 u56 56),Z2819⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u128 (R u120 Z3299 120) 128),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z923,Z3988,Z923,Z923⟩,Z1563,Z2304⟩,⟨⟨(R u65 Z396 65),Z3508,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1073 6),Z4060,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1748,Z2429⟩,⟨⟨Z568,Z3721,Z568,Z568⟩,⟨(R Z1292 u58 58),Z4130,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1895,(R u120 Z2680 120)⟩,⟨⟨(R u71 Z720 71),Z3907,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1427,(R u57 Z2080 57),Z2845⟩⟩,⟨⟨⟨Z189,Z3327,Z189,Z189⟩,⟨Z952,Z4009,Z952,Z952⟩,Z1583,Z2342⟩,⟨⟨Z451,Z3572,Z451,Z451⟩,⟨(R u7 Z1118 7),Z4077,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1784,(R u128 Z2473 128)⟩,⟨⟨Z612,Z3786,Z612,Z612⟩,⟨Z1354,(R Z4150 u50 50),Z1354,Z1354⟩,(R u70 Z1940 70),Z2704⟩,⟨⟨Z758,Z3928,Z758,Z758⟩,(R (R Z1480 u89 89) u125 125),(R u122 Z2162 122),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3382,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z998,(R Z4025 u50 50),Z998,Z998⟩,(R u128 Z1623 128),Z2378⟩,⟨⟨Z501,Z3610,Z501,Z501⟩,⟨(R u71 Z1155 71),Z4094,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1826,(R u122 Z2587 122)⟩,⟨⟨(R u6 Z642 6),Z3824,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1384,(R u7 Z1977 7),Z2761⟩,⟨⟨(R u1 Z802 1),Z3950,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1502,(R (R Z2220 u105 105) u123 123),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z892,Z3975,Z892,Z892⟩,Z1544,Z2270⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3446,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1041,Z4047,Z1041,Z1041⟩,(R Z1716 u50 50),Z2412⟩,⟨⟨(R Z550 u44 44),Z3670,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u57 Z1229 57),(R Z4116 u50 50),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1869,Z2647⟩,⟨⟨(R u7 Z688 7),Z3882,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1409,(R u120 Z2043 120),Z2824⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u128 (R u120 Z3307 120) 128),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z929,Z3993,Z929,Z929⟩,Z1567,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z421,Z3517,Z421,Z421⟩,⟨(R u70 Z1086 70),Z4064,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1754,Z2433⟩,⟨⟨Z576,Z3735,Z576,Z576⟩,⟨Z1306,Z4134,Z1306,Z1306⟩,Z1905,(R u120 Z2684 120)⟩,⟨⟨(R u71 Z727 71),Z3912,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1440,Z2124,Z2850⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3335,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z972,Z4013,Z972,Z972⟩,Z1587,Z2348⟩,⟨⟨Z463,Z3578,Z463,Z463⟩,⟨(R u7 Z1126 7),Z4081,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1795,Z2483⟩,⟨⟨Z619,Z3792,Z619,Z619⟩,⟨(R (R Z1371 u89 89) u123 123),Z4155,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u70 Z1949 70),Z2713⟩,⟨⟨Z769,Z3935,Z769,Z769⟩,Z1486,Z2181,(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3388,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1002,Z4030,Z1002,Z1002⟩,(R u128 Z1629 128),Z2383⟩,⟨⟨Z507,Z3615,Z507,Z507⟩,⟨Z1168,Z4099,Z1168,Z1168⟩,Z1830,Z2597⟩,⟨⟨(R u6 Z650 6),Z3837,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1388,(R u71 Z1993 71),(R u120 Z2780 120)⟩,⟨⟨(R u1 Z811 1),Z3954,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1511,Z2251,(R (R (R (R Z3077 u44 44) u59 59) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u128 Z3245 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,Z3980,Z897,Z897⟩,Z1549,Z2276⟩,⟨⟨(R u1 Z373 1),Z3472,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1051 u69 69),Z4051,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1722,Z2418⟩,⟨⟨Z556,Z3707,Z556,Z556⟩,⟨Z1269,Z4121,Z1269,Z1269⟩,Z1880,Z2667⟩,⟨⟨(R u7 Z697 7),Z3886,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1413,(R u120 Z2054 120),(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u128 Z3313 128),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z937,Z3997,Z937,Z937⟩,Z1572,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z433,Z3524,Z433,Z433⟩,⟨(R u70 Z1095 70),Z4068,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1769,(R Z2459 u64 64)⟩,⟨⟨Z580,Z3756,Z580,Z580⟩,⟨Z1327,(R Z4140 u50 50),Z1327,Z1327⟩,(R u6 Z1918 6),(R u120 Z2690 120)⟩,⟨⟨Z735,Z3918,Z735,Z735⟩,Z1456,(R Z2142 u58 58),(R u128 (R u120 Z2893 120) 128)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3353,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z978,Z4017,Z978,Z978⟩,Z1595,Z2359⟩,⟨⟨Z472,Z3583,Z472,Z472⟩,⟨(R u71 Z1139 71),Z4085,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1800,(R u57 Z2505 57)⟩,⟨⟨(R Z628 u69 69),Z3801,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1375,Z4160,Z1375,Z1375⟩,Z1958,Z2729⟩,⟨⟨Z778,Z3942,Z778,Z778⟩,Z1491,(R (R Z2194 u44 44) u59 59),(R u122 (R u121 Z2977 121) 122)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3415,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1017,Z4034,Z1017,Z1017⟩,(R u1 Z1647 1),Z2389⟩,⟨⟨Z516,Z3632,Z516,Z516⟩,⟨Z1194,Z4103,Z1194,Z1194⟩,Z1838,(R Z2616 u59 59)⟩,⟨⟨(R u70 Z661 70),Z3861,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1392,(R u71 Z2000 71),Z2786⟩,⟨⟨(R u65 Z830 65),Z3959,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1519,Z2255,(R u128 (R u122 Z3091 122) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z868 u50 50),(R Z3965 u50 50),(R Z868 u50 50),(R Z868 u50 50)⟩,Z1533,Z2263⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3427,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1028 u5 5),Z4039,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u65 Z1673 65),Z2398⟩,⟨⟨Z526,Z3644,Z526,Z526⟩,⟨(R u120 Z1204 120),Z4108,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1848,Z2639⟩,⟨⟨(R u70 Z673 70),Z3875,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1402,Z2011,Z2806⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u128 Z3294 128),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z913,Z3985,Z913,Z913⟩,Z1560,(R Z2297 u61 61)⟩,⟨⟨(R u1 Z383 1),Z3491,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1057,(R Z4056 u50 50),Z1057,Z1057⟩,Z1741,Z2424⟩,⟨⟨Z562,Z3716,Z562,Z562⟩,⟨Z1280,Z4126,Z1280,Z1280⟩,Z1889,Z2677⟩,⟨⟨(R u7 Z706 7),Z3903,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1421,(R u57 Z2074 57),(R u120 Z2840 120)⟩⟩,⟨⟨⟨Z164,Z3321,Z164,Z164⟩,⟨Z949,Z4003,Z949,Z949⟩,Z1579,Z2339⟩,⟨⟨Z443,Z3564,Z443,Z443⟩,⟨Z1105,Z4074,Z1105,Z1105⟩,Z1778,Z2465⟩,⟨⟨(R Z606 u5 5),Z3762,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨(R Z1346 u59 59),Z4146,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u6 Z1925 6),Z2700⟩,⟨⟨Z751,(R Z3925 u50 50),Z751,Z751⟩,(R (R Z1477 u89 89) u125 125),(R u122 Z2159 122),(R u128 (R u120 Z2902 120) 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3376,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z986,Z4022,Z986,Z986⟩,(R Z1613 u64 64),Z2366⟩,⟨⟨Z493,Z3596,Z493,Z493⟩,⟨(R u71 Z1150 71),Z4091,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1820 u44 44),(R u122 Z2584 122)⟩,⟨⟨(R u6 Z635 6),Z3817,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1380,(R u7 Z1973 7),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z792,Z3947,Z792,Z792⟩,Z1497,Z2214,(R u122 (R u121 Z2982 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 Z3198 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z882,Z3969,Z882,Z882⟩,Z1538,Z2267⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3441,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1035,Z4043,Z1035,Z1035⟩,Z1695,Z2409⟩,⟨⟨Z533,Z3658,Z533,Z533⟩,⟨(R u57 Z1223 57),Z4113,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1852,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u70 Z679 70),Z3879,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1406,Z2038,Z2820⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u128 (R u120 Z3301 120) 128),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z925,Z3989,Z925,Z925⟩,Z1564,Z2306⟩,⟨⟨(R u65 Z399 65),Z3510,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1074 6),Z4061,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1749,Z2430⟩,⟨⟨Z569,Z3722,Z569,Z569⟩,⟨(R Z1293 u58 58),Z4131,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1900 u69 69),Z2681⟩,⟨⟨(R u71 Z721 71),Z3908,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1428,(R u57 Z2081 57),Z2846⟩⟩,⟨⟨⟨Z190,Z3328,Z190,Z190⟩,⟨Z953,Z4010,Z953,Z953⟩,Z1584,Z2343⟩,⟨⟨Z454,Z3574,Z454,Z454⟩,⟨(R u7 Z1120 7),Z4078,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1786,(R u128 Z2475 128)⟩,⟨⟨Z613,Z3787,Z613,Z613⟩,⟨Z1356,(R Z4151 u50 50),Z1356,Z1356⟩,(R u70 Z1941 70),Z2706⟩,⟨⟨Z760,Z3929,Z760,Z760⟩,Z1481,(R u122 Z2163 122),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3384,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z999,Z4026,Z999,Z999⟩,(R u128 Z1626 128),Z2380⟩,⟨⟨Z503,Z3611,Z503,Z503⟩,⟨(R u71 Z1156 71),(R Z4095 u50 50),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1827,(R Z2590 u113 113)⟩,⟨⟨(R u6 Z644 6),Z3830,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1385,(R u7 Z1978 7),Z2762⟩,⟨⟨(R u1 Z804 1),Z3951,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1508,(R Z2221 u123 123),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,Z3976,Z894,Z894⟩,Z1545,Z2272⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3452,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1043,Z4048,Z1043,Z1043⟩,(R Z1718 u50 50),Z2413⟩,⟨⟨(R Z551 u44 44),Z3689,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u57 Z1234 57),Z4117,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1874 u5 5),Z2655⟩,⟨⟨(R u7 Z691 7),Z3883,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1410,(R u120 Z2045 120),(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u128 (R u120 Z3308 120) 128),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z931,Z3994,Z931,Z931⟩,Z1569,(R Z2324 u105 105)⟩,⟨⟨Z424,Z3519,Z424,Z424⟩,⟨(R u70 Z1089 70),Z4065,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1760,Z2435⟩,⟨⟨Z577,Z3737,Z577,Z577⟩,⟨Z1312,Z4137,Z1312,Z1312⟩,(R u6 Z1909 6),(R u120 Z2685 120)⟩,⟨⟨(R u71 Z729 71),Z3913,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1450 u61 61),(R (R Z2138 u44 44) u58 58),Z2858⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3337,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z973,Z4014,Z973,Z973⟩,Z1588,Z2351⟩,⟨⟨Z468,Z3579,Z468,Z468⟩,⟨(R u7 Z1127 7),Z4082,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1797,(R u57 Z2499 57)⟩,⟨⟨Z622,Z3793,Z622,Z622⟩,⟨(R (R Z1372 u89 89) u123 123),Z4156,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u70 Z1950 70),(R Z2721 u61 61)⟩,⟨⟨Z771,Z3936,Z771,Z771⟩,Z1487,(R (R Z2191 u44 44) u59 59),(R u122 (R u121 Z2974 121) 122)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3390,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1003,Z4031,Z1003,Z1003⟩,Z1634,Z2385⟩,⟨⟨Z510,Z3616,Z510,Z510⟩,⟨Z1174,Z4100,Z1174,Z1174⟩,Z1832,Z2600⟩,⟨⟨(R u6 Z651 6),Z3840,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1389,(R u71 Z1994 71),(R u120 Z2782 120)⟩,⟨⟨Z814,Z3955,Z814,Z814⟩,Z1512,Z2252,(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u128 Z3246 128),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z898,Z3981,Z898,Z898⟩,Z1550,Z2278⟩,⟨⟨(R u1 Z376 1),Z3477,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1053 u69 69),Z4052,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1725,Z2419⟩,⟨⟨Z557,Z3708,Z557,Z557⟩,⟨Z1270,Z4122,Z1270,Z1270⟩,Z1881,(R (R Z2670 u50 50) u56 56)⟩,⟨⟨(R u7 Z700 7),Z3895,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1415,Z2059,(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3317,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z939,Z3999,Z939,Z939⟩,Z1573,Z2329⟩,⟨⟨Z434,Z3550,Z434,Z434⟩,⟨(R u70 Z1097 70),Z4069,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1773,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z590,Z3757,Z590,Z590⟩,⟨Z1328,Z4141,Z1328,Z1328⟩,(R u6 Z1920 6),(R u120 Z2691 120)⟩,⟨⟨Z739,Z3919,Z739,Z739⟩,Z1457,(R (R Z2143 u44 44) u58 58),(R u128 (R u120 Z2894 120) 128)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3359,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z979,Z4018,Z979,Z979⟩,Z1599,Z2360⟩,⟨⟨Z473,Z3585,Z473,Z473⟩,⟨(R u71 Z1142 71),Z4087,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1802,(R u57 Z2506 57)⟩,⟨⟨(R Z630 u69 69),Z3803,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1376,Z4161,Z1376,Z1376⟩,(R u7 Z1962 7),Z2742⟩,⟨⟨Z784,Z3943,Z784,Z784⟩,Z1492,(R (R Z2195 u44 44) u59 59),(R u122 (R u121 Z2978 121) 122)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3417,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1019,Z4035,Z1019,Z1019⟩,(R u1 Z1655 1),Z2390⟩,⟨⟨Z519,Z3633,Z519,Z519⟩,⟨(R u120 Z1196 120),Z4104,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1839,(R Z2618 u59 59)⟩,⟨⟨(R u70 Z664 70),Z3866,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1393,(R u71 Z2002 71),(R u120 Z2790 120)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3960,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1529,Z2256,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3183 u58 58) u61 61),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z873,(R Z3966 u50 50),Z873,Z873⟩,Z1534,Z2264⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3428,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1031,Z4040,Z1031,Z1031⟩,(R u65 Z1679 65),Z2399⟩,⟨⟨Z527,Z3645,Z527,Z527⟩,⟨(R u120 Z1207 120),Z4110,(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1849,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u70 Z674 70),Z3876,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1403,Z2016,Z2817⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u128 (R u120 Z3295 120) 128),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z919,Z3986,Z919,Z919⟩,Z1561,(R Z2299 u61 61)⟩,⟨⟨(R u1 Z385 1),Z3498,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1067 6),Z4057,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1744,Z2425⟩,⟨⟨Z563,Z3718,Z563,Z563⟩,⟨Z1281,Z4127,Z1281,Z1281⟩,Z1890,(R u120 Z2678 120)⟩,⟨⟨(R u71 Z714 71),Z3904,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1423,(R u57 Z2076 57),(R u120 Z2841 120)⟩⟩,⟨⟨⟨Z187,Z3323,Z187,Z187⟩,⟨Z950,Z4004,Z950,Z950⟩,Z1581,Z2340⟩,⟨⟨Z448,Z3566,Z448,Z448⟩,⟨Z1110,Z4075,Z1110,Z1110⟩,Z1780,(R u128 Z2467 128)⟩,⟨⟨Z609,Z3763,Z609,Z609⟩,⟨(R Z1348 u59 59),(R Z4147 u50 50),(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u70 Z1935 70),Z2701⟩,⟨⟨Z752,(R Z3926 u50 50),Z752,Z752⟩,(R Z1478 u125 125),(R u122 Z2160 122),(R u128 (R u120 Z2903 120) 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3378,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z988,Z4023,Z988,Z988⟩,(R u128 Z1617 128),Z2368⟩,⟨⟨Z495,Z3602,Z495,Z495⟩,⟨(R u71 Z1152 71),Z4092,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1821 u44 44),(R u122 Z2585 122)⟩,⟨⟨(R u6 Z638 6),Z3818,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1381,(R u7 Z1974 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u1 Z795 1),Z3948,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1499,(R (R Z2217 u105 105) u123 123),(R u122 Z2998 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3211,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z884,Z3973,Z884,Z884⟩,Z1541,Z2268⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3443,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1037,Z4045,Z1037,Z1037⟩,Z1698,Z2410⟩,⟨⟨Z539,Z3661,Z539,Z539⟩,⟨(R u57 Z1225 57),Z4114,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1860,(R Z2645 u123 123)⟩,⟨⟨Z682,Z3880,Z682,Z682⟩,Z1407,(R u120 Z2040 120),Z2821⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u128 (R u120 Z3304 120) 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z926,Z3990,Z926,Z926⟩,Z1565,Z2311⟩,⟨⟨(R u65 Z405 65),Z3512,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1076 6),Z4062,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1751,Z2431⟩,⟨⟨Z574,Z3724,Z574,Z574⟩,⟨(R Z1294 u58 58),Z4132,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1901 u69 69),Z2682⟩,⟨⟨(R u71 Z723 71),Z3909,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1433,(R u57 Z2083 57),Z2847⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3331,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z958,Z4011,Z958,Z958⟩,Z1585,Z2345⟩,⟨⟨Z459,Z3575,Z459,Z459⟩,⟨(R u7 Z1122 7),Z4079,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1789,(R u128 Z2477 128)⟩,⟨⟨Z616,Z3789,Z616,Z616⟩,⟨Z1365,(R Z4152 u50 50),Z1365,Z1365⟩,(R u70 Z1944 70),Z2707⟩,⟨⟨Z761,Z3933,Z761,Z761⟩,Z1482,(R Z2165 u105 105),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3385,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1000,Z4027,Z1000,Z1000⟩,Z1627,Z2381⟩,⟨⟨Z504,Z3613,Z504,Z504⟩,⟨Z1158,Z4096,Z1158,Z1158⟩,Z1828,Z2594⟩,⟨⟨(R u6 Z647 6),Z3833,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1386,(R u71 Z1988 71),(R (R Z2776 u50 50) u56 56)⟩,⟨⟨(R u1 Z806 1),Z3952,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1509,(R (R Z2222 u105 105) u123 123),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z895,Z3977,Z895,Z895⟩,Z1546,Z2274⟩,⟨⟨Z368,Z3456,Z368,Z368⟩,⟨Z1045,Z4049,Z1045,Z1045⟩,Z1720,Z2414⟩,⟨⟨(R Z553 u44 44),Z3690,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u57 Z1235 57),Z4118,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1875 u5 5),Z2656⟩,⟨⟨(R u7 Z694 7),Z3884,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1411,Z2048,(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u128 Z3309 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z933,Z3995,Z933,Z933⟩,Z1570,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z425,Z3521,Z425,Z425⟩,⟨(R u70 Z1091 70),Z4066,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1763,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z578,Z3739,Z578,Z578⟩,⟨(R Z1316 u89 89),Z4138,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u6 Z1912 6),(R u120 Z2686 120)⟩,⟨⟨(R u71 Z730 71),Z3914,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1451 u61 61),(R (R Z2140 u44 44) u58 58),(R u128 (R u120 Z2887 120) 128)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3339,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z976,Z4015,Z976,Z976⟩,Z1590,Z2356⟩,⟨⟨Z469,Z3581,Z469,Z469⟩,⟨(R u7 Z1129 7),(R Z4083 u50 50),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1798,(R u57 Z2502 57)⟩,⟨⟨Z625,Z3795,Z625,Z625⟩,⟨(R Z1373 u123 123),Z4157,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1951 70),(R Z2722 u61 61)⟩,⟨⟨Z772,Z3939,Z772,Z772⟩,Z1488,(R Z2192 u44 44),(R u122 (R u121 Z2975 121) 122)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3412,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1004,Z4032,Z1004,Z1004⟩,Z1640,Z2387⟩,⟨⟨Z512,Z3619,Z512,Z512⟩,⟨(R Z1187 u56 56),Z4101,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1833,Z2607⟩,⟨⟨(R u6 Z653 6),Z3841,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1390,(R u71 Z1997 71),(R u120 Z2783 120)⟩,⟨⟨(R u65 Z821 65),Z3957,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1513,Z2253,(R u128 (R u122 Z3089 122) 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u128 Z3247 128),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z902,Z3982,Z902,Z902⟩,Z1552,Z2283⟩,⟨⟨(R u1 Z377 1),Z3485,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1054 u69 69),Z4053,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1730,Z2420⟩,⟨⟨Z558,Z3710,Z558,Z558⟩,⟨Z1272,Z4123,Z1272,Z1272⟩,Z1883,(R (R Z2673 u50 50) u56 56)⟩,⟨⟨(R u7 Z701 7),Z3899,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1416,(R u57 Z2067 57),(R u120 Z2837 120)⟩⟩,⟨⟨⟨Z161,Z3318,Z161,Z161⟩,⟨Z942,Z4000,Z942,Z942⟩,Z1575,Z2330⟩,⟨⟨Z437,Z3553,Z437,Z437⟩,⟨(R u70 Z1100 70),(R Z4070 u50 50),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1774,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z599,Z3758,Z599,Z599⟩,⟨Z1330,Z4142,Z1330,Z1330⟩,(R u6 Z1921 6),(R u120 Z2692 120)⟩,⟨⟨Z745,Z3920,Z745,Z745⟩,Z1462,Z2154,(R u128 (R u120 Z2896 120) 128)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3372,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z980,Z4019,Z980,Z980⟩,(R Z1609 u64 64),Z2362⟩,⟨⟨Z474,Z3589,Z474,Z474⟩,⟨(R u71 Z1144 71),Z4088,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1805,(R u122 Z2578 122)⟩,⟨⟨(R Z631 u69 69),Z3805,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1377,Z4165,Z1377,Z1377⟩,(R u7 Z1965 7),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z787,Z3944,Z787,Z787⟩,Z1493,(R Z2196 u59 59),(R u122 (R u121 Z2979 121) 122)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3422,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1022,Z4036,Z1022,Z1022⟩,(R u1 Z1656 1),Z2392⟩,⟨⟨Z521,Z3635,Z521,Z521⟩,⟨(R u120 Z1198 120),Z4105,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1843,(R Z2619 u59 59)⟩,⟨⟨(R u70 Z667 70),Z3868,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1394,(R u71 Z2003 71),(R u120 Z2791 120)⟩,⟨⟨Z845,Z3961,Z845,Z845⟩,Z1530,Z2257,Z3178⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2444370 ok2444370)
