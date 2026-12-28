import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s1847312 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 121510733455565) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6641530511650192507012) (lf 9298240007367613317292) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11363464596172608667668) (lf 3375445) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 56630687899719) (lf 16107233392) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 1351813) (lf 7181475939) (lf 1351813) (lf 1351813)) (node (lf 7969714099905612644488) (lf 2039929) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 66524816023577) (lf 3539301) (lf 66524816023577) (lf 66524816023577)) (node (lf 131955422724240) (lf 1187946) (lf 131955422724240) (lf 131955422724240))) (node (node (lf 918828892453732484) (lf 1062977070777794724) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 55528088969251) (lf 8389599297) (lf 55528088969251) (lf 55528088969251)) (node (lf 1540250) (lf 1106053) (lf 1540250) (lf 1540250)) (node (lf 1531274456545656852) (lf 116561118134336) (lf 1531274456545656852) (lf 1531274456545656852))) (node (node (lf 10403094675) (lf 136904835899561) (lf 10403094675) (lf 10403094675)) (node (lf 8560118005452542083208) (lf 3383707) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 106115221553312) (lf 16644087928) (lf 106115221553312) (lf 106115221553312)) (node (lf 136903762043033) (lf 15435907174) (lf 136903762043033) (lf 136903762043033)))) (node (node (node (lf 1204359) (lf 139103053766813) (lf 1204359) (lf 1204359)) (node (lf 1237015) (lf 16108011694) (lf 1237015) (lf 1237015)) (node (lf 103366241058964) (lf 3490133) (lf 103366241058964) (lf 103366241058964)) (node (lf 1477220814650114056) (lf 11274616849) (lf 1477220814650114056) (lf 1477220814650114056))) (node (node (lf 581639) (lf 15369789603) (lf 581639) (lf 581639)) (node (lf 981871590655615122) (lf 16712007864) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16711622837) (lf 3457383) (lf 16711622837) (lf 16711622837)) (node (lf 5704933443) (lf 16912621692) (lf 5704933443) (lf 5704933443))) (node (node (lf 1433735) (lf 1612345298024710182) (lf 1433735) (lf 1433735)) (node (lf 55528894308389) (lf 8121098305) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738221977645) (lf 11275378728) (lf 35738221977645) (lf 35738221977645)) (node (lf 972894631594852500) (lf 12885770304) (lf 972894631594852500) (lf 972894631594852500))) (node (node (lf 945840594210685075) (lf 136904835670185) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 12684992683) (lf 3211535) (lf 12684992683) (lf 12684992683)) (node (lf 15235326147) (lf 10201653272) (lf 15235326147) (lf 15235326147)) (node (lf 136903761928345) (lf 138554572243056) (lf 136903761928345) (lf 136903761928345)))) (node (node (node (lf 1597587) (lf 1135028616763637916) (lf 1597587) (lf 1597587)) (node (lf 7895918115861830975622) (lf 974931) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1360022) (lf 3473751) (lf 1360022) (lf 1360022)) (node (lf 120410282221763) (lf 13422362641) (lf 120410282221763) (lf 120410282221763))) (node (node (lf 40134926082057) (lf 1876069) (lf 40134926082057) (lf 40134926082057)) (node (lf 10671579287) (lf 14020088513050138345532) (lf 10671579287) (lf 10671579287)) (node (lf 16711622825) (lf 3449251) (lf 16711622825) (lf 16711622825)) (node (lf 14698586323) (lf 131951596797976) (lf 14698586323) (lf 14698586323))) (node (node (lf 139273) (lf 136905372803303) (lf 139273) (lf 139273)) (node (lf 56628003282983) (lf 3187075) (lf 56628003282983) (lf 56628003282983)) (node (lf 16980091053) (lf 14228168788) (lf 16980091053) (lf 16980091053)) (node (lf 1540295949585891350) (lf 126457259802696) (lf 1540295949585891350) (lf 1540295949585891350))) (node (node (lf 46732801122323) (lf 59930565189709) (lf 46732801122323) (lf 46732801122323)) (node (lf 1433771) (lf 3457321) (lf 1433771) (lf 1433771)) (node (lf 55531042054213) (lf 13422878792) (lf 55531042054213) (lf 55531042054213)) (lf 14832853203))) (node (node (node (lf 303109) (lf 1761439) (lf 303109) (lf 303109)) (node (lf 119307280507029) (lf 1851602) (lf 119307280507029) (lf 119307280507029)) (node (lf 66524816023605) (lf 3391845) (lf 66524816023605) (lf 66524816023605)) (node (lf 15906480325) (lf 14630920282) (lf 15906480325) (lf 15906480325))) (node (node (lf 1417361) (lf 13134568224772871192612) (lf 1417361) (lf 1417361)) (node (lf 4362346521) (lf 16980345020) (lf 4362346521) (lf 4362346521)) (node (lf 136902151184553) (lf 3219847) (lf 136902151184553) (lf 136902151184553)) (node (lf 8043744303020015894674) (lf 131952670539816) (lf 8043744303020015894674) (lf 8043744303020015894674))) (node (node (lf 1450129) (lf 128108608430249) (lf 1450129) (lf 1450129)) (node (lf 10920724715757726105608) (lf 3449251) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 139101174472861) (lf 15436128358) (lf 139101174472861) (lf 139101174472861)) (node (lf 119311441764553) (lf 131955757547606) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 117108257235091) (lf 139104127590605) (lf 117108257235091) (lf 117108257235091)) (node (lf 3557187603) (lf 3506485) (lf 3557187603) (lf 3557187603)) (node (lf 117111747322053) (lf 15435874311) (lf 117111747322053) (lf 117111747322053)) (lf 1810525)))) (node (node (node (node (lf 1204357) (lf 139103053766869) (lf 1204357) (lf 1204357)) (node (lf 7822122132367603810436) (lf 1974503) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103916265447573) (lf 3391829) (lf 103916265447573) (lf 103916265447573)) (node (lf 56630687948871) (lf 16644104312) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 1613957) (lf 7181492323) (lf 1613957) (lf 1613957)) (node (lf 7969822190145161576584) (lf 206716307161144) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 66524279021593) (lf 3359079) (lf 66524279021593) (lf 66524279021593)) (node (lf 1728595) (lf 16107044881) (lf 1728595) (lf 1728595))) (node (node (lf 9961593105864873607174) (lf 1892455) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 55528894275619) (lf 1024113) (lf 55528894275619) (lf 55528894275619)) (node (lf 12617859226) (lf 1187845) (lf 12617859226) (lf 12617859226)) (node (lf 121510599237843) (lf 117660629778496) (lf 121510599237843) (lf 121510599237843))) (node (node (lf 14161191059) (lf 136905372803273) (lf 14161191059) (lf 14161191059)) (node (lf 8560118009301034107016) (lf 3211529) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 869298094524989600) (lf 16912523388) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 136903762026697) (lf 131956831289446) (lf 136903762026697) (lf 136903762026697)))) (node (node (node (lf 1335431) (lf 139103053717709) (lf 1335431) (lf 1335431)) (node (lf 10268893331) (lf 1974385) (lf 10268893331) (lf 10268893331)) (node (lf 1507494) (lf 3359063) (lf 1507494) (lf 1507494)) (node (lf 7969930299079227113608) (lf 11275477032) (lf 7969930299079227113608) (lf 7969930299079227113608))) (node (node (lf 1237127) (lf 15504007363) (lf 1237127) (lf 1237127)) (node (lf 10537361557) (lf 16711876792) (lf 10537361557) (lf 10537361557)) (node (lf 12953526441) (lf 3482023) (lf 12953526441) (lf 12953526441)) (node (lf 5704933395) (lf 92369177608216) (lf 5704933395) (lf 5704933395))) (node (node (lf 1433759) (lf 13208400238163494748198) (lf 1433759) (lf 1433759)) (node (lf 55528894341157) (lf 991297) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953559221) (lf 12080685108) (lf 12953559221) (lf 12953559221)) (node (lf 990909030104334484) (lf 131954281152576) (lf 990909030104334484) (lf 990909030104334484))) (node (node (lf 1220629) (lf 1941613) (lf 1220629) (lf 1220629)) (node (lf 15906218155) (lf 3408153) (lf 15906218155) (lf 15906218155)) (node (lf 15235342531) (lf 11275395112) (lf 15235342531) (lf 15235342531)) (node (lf 977398781112287384) (lf 138555109113976) (lf 977398781112287384) (lf 977398781112287384)))) (node (node (node (lf 873787397950718084) (lf 1135028616360984732) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1253401) (lf 974899) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 3440993) (lf 1515577) (lf 1515577)) (node (lf 13691871426) (lf 13422960712) (lf 13691871426) (lf 13691871426))) (node (node (lf 79791760605864921497911300) (lf 1603340847750594628) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1302683) (lf 139104127525053) (lf 1302683) (lf 1302683)) (node (lf 16711622809) (lf 3473785) (lf 16711622809) (lf 16711622809)) (node (lf 14295916739) (lf 105564391079976) (lf 14295916739) (lf 14295916739))) (node (node (lf 663569) (lf 132506789404841) (lf 663569) (lf 663569)) (node (lf 15503532199) (lf 3195139) (lf 15503532199) (lf 15503532199)) (node (lf 16980091037) (lf 14362386518) (lf 16980091037) (lf 16980091037)) (node (lf 12618104419007622332438) (lf 13422641224) (lf 12618104419007622332438) (lf 12618104419007622332438))) (node (node (lf 46731190542357) (lf 139104396091621) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433767) (lf 3375413) (lf 1433767) (lf 1433767)) (node (lf 55531042086981) (lf 14228185172) (lf 55531042086981) (lf 55531042086981)) (lf 14832853147))) (node (node (node (lf 565253) (lf 14631485598) (lf 565253) (lf 565253)) (node (lf 119309428007063) (lf 8121147495) (lf 119309428007063) (lf 119309428007063)) (node (lf 31339638497305) (lf 3424613) (lf 31339638497305) (lf 31339638497305)) (node (lf 8707854109071898132676) (lf 15302008932) (lf 8707854109071898132676) (lf 8707854109071898132676))) (node (node (lf 1679505) (lf 130307497681093) (lf 1679505) (lf 1679505)) (node (lf 11476983971) (lf 139104060407996) (lf 11476983971) (lf 11476983971)) (node (lf 136902151184537) (lf 3416479) (lf 136902151184537) (lf 136902151184537)) (node (lf 1531274456545771588) (lf 105565196386356) (lf 1531274456545771588) (lf 1531274456545771588))) (node (node (lf 1712273) (lf 136905372803301) (lf 1712273) (lf 1712273)) (node (lf 128105521160359) (lf 3482023) (lf 128105521160359) (lf 128105521160359)) (node (lf 139100905971885) (lf 1089642) (lf 139100905971885) (lf 139100905971885)) (node (lf 136903762043093) (lf 126459138850916) (lf 136903762043093) (lf 136903762043093))) (node (node (lf 117110136283283) (lf 139104127590573) (lf 117110136283283) (lf 117110136283283)) (node (lf 11363464596172608782372) (lf 3522869) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 8412634141899923931268) (lf 15436144742) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 6241820749)))) (node (node (node (node (lf 1335429) (lf 121510733455517) (lf 1335429) (lf 1335429)) (node (lf 7822230220957683957892) (lf 1974447) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103366442524836) (lf 3424597) (lf 103366442524836) (lf 103366442524836)) (node (lf 1035945575395639430) (lf 16912539772) (lf 1035945575395639430) (lf 1035945575395639430))) (node (node (lf 73735) (lf 15504023779) (lf 73735) (lf 73735)) (node (lf 7969822190145161560200) (lf 136904835801273) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12953526453) (lf 3408231) (lf 12953526453) (lf 12953526453)) (node (lf 5839167571) (lf 16107315312) (lf 5839167571) (lf 5839167571))) (node (node (lf 1302673) (lf 1612353544697692230) (lf 1302673) (lf 1302673)) (node (lf 29140078370853) (lf 1024065) (lf 29140078370853) (lf 29140078370853)) (node (lf 1392794) (lf 1187973) (lf 1392794) (lf 1392794)) (node (lf 121510599237781) (lf 125357211287616) (lf 121510599237781) (lf 121510599237781))) (node (node (lf 10403111059) (lf 136905372803241) (lf 10403111059) (lf 10403111059)) (node (lf 11745452195) (lf 3178765) (lf 11745452195) (lf 11745452195)) (node (lf 13624713411) (lf 1187847) (lf 13624713411) (lf 13624713411)) (node (lf 119311307448473) (lf 16107044970) (lf 119311307448473) (lf 119311307448473)))) (node (node (node (lf 1597575) (lf 139103053717661) (lf 1597575) (lf 1597575)) (node (lf 14429659287) (lf 16175177961) (lf 14429659287) (lf 14429659287)) (node (lf 1507478) (lf 3408215) (lf 1507478) (lf 1507478)) (node (lf 8560226109437932765320) (lf 12080783412) (lf 8560226109437932765320) (lf 8560226109437932765320))) (node (node (lf 1368199) (lf 15504007331) (lf 1368199) (lf 1368199)) (node (lf 12684861595) (lf 136904768684216) (lf 12684861595) (lf 12684861595)) (node (lf 12953526425) (lf 3375481) (lf 12953526425) (lf 12953526425)) (node (lf 6107619411) (lf 109961363914776) (lf 6107619411) (lf 6107619411))) (node (node (lf 95668115996806) (lf 132506789404901) (lf 95668115996806) (lf 95668115996806)) (node (lf 125906229469349) (lf 925761) (lf 125906229469349) (lf 125906229469349)) (node (lf 16980123837) (lf 12885991488) (lf 16980123837) (lf 16980123837)) (node (lf 1761367) (lf 136352327729216) (lf 1761367) (lf 1761367))) (node (node (lf 29138736029715) (lf 62129722712165) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218149) (lf 3424537) (lf 15906218149) (lf 15906218149)) (node (lf 1613893) (lf 12080701492) (lf 1613893) (lf 1613893)) (lf 1117012018962530456))) (node (node (node (lf 73733) (lf 1794263) (lf 73733) (lf 73733)) (node (lf 10330428900450345598996) (lf 811091) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35737953542185) (lf 3514795) (lf 35737953542185) (lf 35737953542185)) (node (lf 13758980293) (lf 14228267092) (lf 13758980293) (lf 13758980293))) (node (node (lf 9887797121271134814212) (lf 1603340847750594596) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1302679) (lf 16980476124) (lf 1302679) (lf 1302679)) (node (lf 136902151184565) (lf 3506553) (lf 136902151184565) (lf 136902151184565)) (node (lf 14295916691) (lf 109962437656616) (lf 14295916691) (lf 14295916691))) (node (node (lf 1187977) (lf 136904835915977) (lf 1187977) (lf 1187977)) (node (lf 8486285992611741450374) (lf 3219847) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 139101174472885) (lf 14630821978) (lf 139101174472885) (lf 139101174472885)) (node (lf 14564384919) (lf 131954818023496) (lf 14564384919) (lf 14564384919))) (node (node (lf 46732801155093) (lf 139104396091597) (lf 46732801155093) (lf 46732801155093)) (node (lf 132504104607913) (lf 3424565) (lf 132504104607913) (lf 132504104607913)) (node (lf 117111478853827) (lf 14362402902) (lf 117111478853827) (lf 117111478853827)) (lf 14698504347))) (node (node (node (lf 1122437) (lf 193520221159456) (lf 1122437) (lf 1122437)) (node (lf 119309428007061) (lf 8121147479) (lf 119309428007061) (lf 119309428007061)) (node (lf 66524279119897) (lf 3457381) (lf 66524279119897) (lf 66524279119897)) (node (lf 7583965257) (lf 15435874321) (lf 7583965257) (lf 7583965257))) (node (node (lf 1417373) (lf 1062977070778040484) (lf 1417373) (lf 1417373)) (node (lf 15235113123) (lf 8389599345) (lf 15235113123) (lf 15235113123)) (node (lf 136901614182553) (lf 3441021) (lf 136901614182553) (lf 136901614182553)) (node (lf 1531274456545771540) (lf 131953475846196) (lf 1531274456545771540) (lf 1531274456545771540))) (node (node (lf 1204243) (lf 132506789388457) (lf 1204243) (lf 1204243)) (node (lf 6789194545579406164104) (lf 3514795) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 139100905971869) (lf 16107044869) (lf 139100905971869) (lf 139100905971869)) (node (lf 119311441764505) (lf 15301689444) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 117108525703317) (lf 1080994217999302828) (lf 117108525703317) (lf 117108525703317)) (node (lf 11363464596172608782356) (lf 3375433) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 8412670172895966150788) (lf 1106026) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 8389369941)))) (node (node (node (node (lf 1597573) (lf 139103053766861) (lf 1597573) (lf 1597573)) (node (lf 7822230220957885309060) (lf 1892527) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101167217803412) (lf 3473749) (lf 101167217803412) (lf 101167217803412)) (node (lf 1477224663142154308) (lf 10201735192) (lf 1477224663142154308) (lf 1477224663142154308))) (node (node (lf 188423) (lf 15369789635) (lf 188423) (lf 188423)) (node (lf 14698111123) (lf 16712007896) (lf 14698111123) (lf 14698111123)) (node (lf 12416622745) (lf 3424615) (lf 12416622745) (lf 12416622745)) (node (lf 6107603027) (lf 16644186232) (lf 6107603027) (lf 6107603027))) (node (node (lf 1433745) (lf 1612353544697692198) (lf 1433745) (lf 1433745)) (node (lf 55528357437477) (lf 991345) (lf 55528357437477) (lf 55528357437477)) (node (lf 1548349) (lf 10201636888) (lf 1548349) (lf 1548349)) (node (lf 990910679573217476) (lf 126456722931776) (lf 990910679573217476) (lf 990910679573217476))) (node (node (lf 14161240211) (lf 132506789159081) (lf 14161240211) (lf 14161240211)) (node (lf 95669055742114) (lf 3195149) (lf 95669055742114) (lf 95669055742114)) (node (lf 14161584323) (lf 1187975) (lf 14161584323) (lf 14161584323)) (node (lf 136903762026649) (lf 136355548954736) (lf 136903762026649) (lf 136903762026649)))) (node (node (node (lf 1335443) (lf 995415378645057692) (lf 1335443) (lf 1335443)) (node (lf 14429642899) (lf 1085497268139327664) (lf 14429642899) (lf 14429642899)) (node (lf 12349390998) (lf 3424599) (lf 12349390998) (lf 12349390998)) (node (lf 8560262142083443753096) (lf 12886089792) (lf 8560262142083443753096) (lf 8560262142083443753096))) (node (node (lf 1630343) (lf 1035953273856082082) (lf 1630343) (lf 1630343)) (node (lf 12684861589) (lf 8389615723) (lf 12684861589) (lf 12684861589)) (node (lf 16711688377) (lf 3408249) (lf 16711688377) (lf 16711688377)) (node (lf 14430150867) (lf 126454038577176) (lf 14430150867) (lf 14430150867))) (node (node (lf 1187857) (lf 136904835916005) (lf 1187857) (lf 1187857)) (node (lf 1368103) (lf 3162371) (lf 1368103) (lf 1368103)) (node (lf 16980091061) (lf 13422862408) (lf 16980091061) (lf 16980091061)) (node (lf 1540295949585891398) (lf 138551351017536) (lf 1540295949585891398) (lf 1540295949585891398))) (node (node (lf 46730922074131) (lf 68726792478821) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906349229) (lf 3490073) (lf 15906349229) (lf 15906349229)) (node (lf 55531042021443) (lf 12886007872) (lf 55531042021443) (lf 55531042021443)) (lf 1117012018962432152))) (node (node (node (lf 172037) (lf 1794207) (lf 172037) (lf 172037)) (node (lf 10330428900450345582600) (lf 811059) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 35737953542169) (lf 3375461) (lf 35737953542169) (lf 35737953542169)) (node (lf 15906480331) (lf 14362484822) (lf 15906480331) (lf 15906480331))) (node (node (lf 1286289) (lf 1603336999258325028) (lf 1286289) (lf 1286289)) (node (lf 4362346527) (lf 16980476092) (lf 4362346527) (lf 4362346527)) (node (lf 136901614280857) (lf 3187075) (lf 136901614280857) (lf 136901614280857)) (node (lf 14698569875) (lf 126455112319016) (lf 14698569875) (lf 14698569875))) (node (node (lf 1319057) (lf 136904835915945) (lf 1319057) (lf 1319057)) (node (lf 22542605918217) (lf 3416479) (lf 22542605918217) (lf 22542605918217)) (node (lf 139101174472877) (lf 15301910628) (lf 139101174472877) (lf 139101174472877)) (node (lf 972895731106496662) (lf 131955623329876) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 46732801187861) (lf 139104396091565) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187619) (lf 3473717) (lf 3557187619) (lf 3557187619)) (node (lf 125908377182403) (lf 14630838362) (lf 125908377182403) (lf 125908377182403)) (lf 990912328639266970))) (node (node (node (lf 1220741) (lf 6913040483) (lf 1220741) (lf 1220741)) (node (lf 6789122479188201341064) (lf 7986798679) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35737953443865) (lf 3506533) (lf 35737953443865) (lf 35737953443865)) (node (lf 101553901283135817486237712) (lf 15436226662) (lf 101553901283135817486237712) (lf 101553901283135817486237712))) (node (node (lf 1679517) (lf 1044961022799544484) (lf 1679517) (lf 1679517)) (node (lf 1351717) (lf 1024121) (lf 1351717) (lf 1351717)) (node (lf 1540266) (lf 3383707) (lf 1540266) (lf 1540266)) (node (lf 1531270608053633044) (lf 109964048269376) (lf 1531270608053633044) (lf 1531270608053633044))) (node (node (lf 10134659219) (lf 136904835899593) (lf 10134659219) (lf 10134659219)) (node (lf 8560081976655523119240) (lf 3547567) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 106115489988768) (lf 16107217008) (lf 106115489988768) (lf 106115489988768)) (node (lf 136903762043081) (lf 131956697071716) (lf 136903762043081) (lf 136903762043081))) (node (node (lf 117110136316053) (lf 1135037413527748780) (lf 117110136316053) (lf 117110136316053)) (node (lf 11363446580124630417428) (lf 3211601) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1630279) (lf 16107044871) (lf 1630279) (lf 1630279)) (lf 6241820701)))))
set_option maxRecDepth 524288 in
private def p1847312 : Prog := (q (q (ReplayFast.packedGroup 6 0x1741d0826b04de0adc1d4405d8742017413783a9029e0e8402e826f075209ac0498037068a021c0e282b480bb01741d3814700d600d41d0822100c60e3408e82770201018e081843304e10176049806b006a0e84110803b006e0d1402e839703b60ce41ca8083001e004403180610326037411c831d05b60c1c0df81c1034e07e406d40dd84620e8402d805904d609b41d2828f04a2043a02ec09304620e8402d8059006e0d1402e80dd04d609b41d2828f056a09440e28083001e0044031810f845e0a6206ec09300ba073401a83a1044208c401d803901ba08d418b82e10646043c1c981eb038a04d41cf8251027309f415a4135853e1052087c2a5008e0d9c01b834503c609a412a8083001e017c06a810e81bb00d41d08221046a0c7416d82f7055202fe0a3806b0226040c080838c80bb08c401d8039075209fc02d805900ae0b14161838f074a0a3c1528160806b0e8411080bf006a0b5c175832504a60e9c02e8135071e04e406e838b01920e34083810500d6051c0a7834307520e5c157826f05620e1c08f841d02950ac60f381e9072a0e4c0d2817103fa06fc16c82b08687077c0f08393070e02e4018811f012d04e612983a702720b96094838c829702e404a4139819204c41c5413584a60e9c0a58139026a0e2c064838c8297017412983a7006a0b5c19280bf0742088406e838b0192052c1c640dd80b2015406e80e3019e095c172405d84a60e9c02c805700ba0e3c1a1838d01920e2c09c8160868704d419bc05900ae058202ec05d04930b341d2405d84a60e9c01a82d705d602fc21c839703be07841c983870172092413282a507160324018811f071a017404b424984a60e9c21c839703c20e1c05c81df072600d416b82eb017e09241c580c90062047c1c6809702520172124c05900aa0922129c03505ae0c94197843500b2015c1298337071604ac0b04337819204961c6815500b2015c092816284a702fc1d0822100b2015c1d48253071603241c6812502c1094e02c805504a60a6c1cf80d302560372129c05900aa0a8c08982bd01ba038c1d280cf04a60b96123839e85a3044c0b0427180b2015c1d482c10801036e0fb8398806b036c1c580c9006a09c41d3838d059604941c74271806a0e9c13882cf857e0ea2138c0db071603241c680bf087501ee110827102e608ca01ac0db071603241c680c1018e0c6418180bf0742088401a812900f60e5c0f081db070e0e54119826b04de09c41d482b503f207040dd81a900dd01ee03d839507420884119826b04de0ea415a81c5020d01ee0d281bf00bb01ac083404f80b60164135826d084100d606d838b01920e3406080c7060602fc1b28343009e00dc1a28339072e01ec1c981e303d20e541c3817302de069403781bd03fe00d417282d1059e000402e808300e704a4083406f86ca0d0c027806f00e60cda21ec14f057110ee0a7810488730a7c21bc283073d01ee06d838b02e20e5419c80c9071a02fc03d442f81720e3a03dc1e7008a0d9c094807a88170ad41d442c985860ea410182b480f7041c03d80910815036e05f805900aa036c1cf82c9074e095c217433983be076c1c9817107290b2606d82c9073d0b4e19c82d285930b2414183a4859308c401d803905160af4164827d086d036e023824301b60a2221bc3a9071e104e0a682b6830f080c10d40df8826061a06dc0bf0742088402d805900aa037c135826f051e0ea41328267074e0adc14d80db01ba033c123832305c20cb42188119071a10ce0aa84348233016402b811881b70e9c14d83930442044c06d8431065a0b84191824503020e5c0eac1d50221037e18c80bf0742088402c8057046605b406f839302e20e5421983a7086e044c21c8119071910e6089805900ae041c03f83870242100221bc3a1044202fc21983a70536016402a8431065a0b84191843701ba033c1234437817e10cc1d3812b086b0b2c1c7443380b2015413282498262038a06fc05b00b2015413380df031a038c067817f0226092419182e1065a10c409883a688630a6c151442f81a6037a216c22104da0e94215c283048a0e7a214c1a5084f01d40de425984b2048c1c5442582e208ca211c181039d108614783a482330464200c161071d0c260b88233065606ea13bc401046909d615c82b7041a0bba11fc0390076016c13f828e82b3089411f415782ae09dc13a82090082056415c4157856a0adc0ab820885cf046c01880968413082417342dd861208e416e831e883f04cc155441d81120432187c331061d0cfe19f830a883704dc155441987f20c5a20bc29d044610560c082448297052c082441386460cfc17e4411814e0512207c1550571103620283f685df09d417742d985b20c1219dc12905550c5619d831885df09dc020401b862a0bba00bc01b002e06940df440b82520432178c2db05e1102613d804085f7049408642df85be0bea203c2dd061110160df832b863a0cac18342f986120c5417c440386760c0a200c3ef05ed0ffe09782a887fb022408841838306073a1fdc129021d0fe619f832287ef05c411b43f5843e08d2116c22d00250fce114829887e30cac19443ef85b60c721f6c1d1037a0cf618582e106010ba600080cb05d10b9e103804085ab00d416a82e6866f0004174c035059e0cdc172404385d2010a16cc2d90679) (q (ReplayFast.packedGroup 6 0x8da066c29f0199043e1988304820f0cc418d410386620bb206ec2c5034d02860238039014103360e7824507e20c4205fc26f074102f602382250511027e139805b00b2096c147409384da088411a408f82420474092838e811306c414c407f80ae015409b81e700fd018e03183a9010e018c1d4805900ae022416284008113018c04783a880c702240318045030d023e162809280ff01fc052408981120e94031808f01370b1c1d3408f83b60aac1d282cd0125022601b803b042a08440318089011e0acc04f809b074d027e02c80570596057c1c7409b83b60a34153408f842a06bc02d8059008e011401c8037051e0a0c1cf829b074e096c14c808b0179022601b803b042a08441d08063035e011c022803901120e3c16583a703b60aac153826304ca094412d838b073e0e6c111828d056e026c1c680c9013e0b84191824502fe075c0478299017b02a40a280a1817a039a04fc2f3062e08dc05f816d0391026e01d834502060a640e4816902f5025606483f48113085401b803b042201ae02c80570141018e01d803700c60854107406986620c9a031c03b006e084c0878299008a086c0f9808903f2016402b8367068a018c0358095044e08a4009811903da058404e809b00d102561cf8395072e02240fc839b02ce0e4c083809501ba0e9a04ac089054207b41cd805700aa017404a812d013d025602c805701360582045c00f002208ba035c299044a00ec01c828304fa104a031c299072e0e541c78435074e01ac11280cd07360174031806901ba0aa404d838700ea0b92035c395072e06941b38345073e0a7c04a822704520614009816b072607ac0c081cf06160b84180816300d6022c034416b80b6016402a825f031a08ec1478248812b0e7c1ca83970736059c1c98095020d059e14f81a5030205c40e7833d0375041e02d8055020e05ac0b4818c820f016c02a836700760d140c2817d031903361b38345045608b2050c14d02bd02261ca8397019a0e9c04481f905960e3c05083870246041c19782d70606058c03a82fb0719048e02c805705a1041e14e82a281430a7402b805501460284089806b02c60c0c16b832f05450336155839703f2033419d838c819b0a9c1ca80cd02660e1a066c07502c60c0c16b82eb025e04c41c7838b01720b9c1c98095859a098c1d24089872e0e540fc8089019a0e9c08382ab071a048c089838700ea04bc0b1838f060602e416b82eb012903361cb8089034a015c02a829d03860744035830b019a0b841c6832d00ea0e1c0ee80a48247015c02a8037068a022c09980850149041e0e280cd06760e9a066c089072e069414e81d106160b84180832d037605b41cb829d02ce0044045838703ba07c41c981710736041c066838b02460a8a0f8c397053a016c02a8367031e062c0c282590545077608982a282cf015c02a804506ce059c04841c581120e5c035833b074e070e0d2829d07d9019e022803700ce02a20b3c1270149043e0f8803b006e083a027c3a1044200d406e804f046a0c5c17083230462016c02a803b068a10e4141839f048a05fc0c0839303c606340be816704e1037606e810e831306940b881fd0375043e1d08221006a0ea41378235062e0b84191810f02970b0c1d2410f84c6052c1c940dd806a0e84110810f046a09ac13682b5074a10e4131839307ee0e5406e81c3031206b41cc410f862e0b840e2843904c609441c9839f021e068c0d281ad072a06241cc41c5807208c401d827d056a0e940ee81c5072907760fc831d05b60c1c02381a5037605c41c982550511018e01a83a1044208c401d803900c6078c1ca81dd04c60e9413e826d046a0c7416d830702c607e40fe840a83bb018c0f18395034a00d41d082210462016c02a803b0072013c11a8317063a0b8416d8323060e058c0df81f903fa05b41d4818d02fe0ad413e84390855018e1c981dd035a0e6414881a3074200d403183950312094c1d2418983ce0e1c1c9805d006a08c41d0803b00720d140c4827f0406072c0bd827182d20a620c4c22100b60164147826504a20e2c1cf80310302091419182e105fa0c5c0c4823502da09bc0e582030751094e0ee81ad07320e8401a8063072a08c401d8039051609f416441dd81ba07060e083a4838b073402282c90435070616681a7871e0466097833681bb037421c803507420aa4128839f0302043c170831707ea10b419482db0622073a087c18108720c2c0e740dd887200d41d08221054a013c11a831705c20c8c141810e812704bc1c740638442037202ec03507420884035805d070e018c1ca809303c207a41cb839301bb06940b8840c81270e9c02e8387013a016402b82cb0801018e03580630752027411081e703ba01fc0e283a7072e0e3414e8093065e0b5c18c823501b709ac15a409382320a8a031c22104de018c1ca81e7010d018e0318087857e0e9a031c08703d20e5c1c981fd02e20b740b1405d806a08c402e80630126036c06e83a682c706940de408783b60ce41ca823903fa021a0a5c2310742088402c823f08720944087c415073d03761d4805900ae0b14161838f074a058c152823e81b70ea41d0822100b2015c16082bd071e0e9411a81630632044c14182d7073e0cbc2184093812601740238039006e0d1415c81c50106003c03080e70285021e19581c080c7) (ReplayFast.packedGroup 6 0x2fc02c80bb84c6038c119405984620162039c07305860ea2039c063058e0e9c15a80a504d6017c1cf8047008a083404a838b026201cc15440a580c610f2051c113055204641c7811f00e60e2a04dc397034a05fc0e78396812306cc0ba805c810b0b1c1d24051835e01441cb40678586102a02fc283074a026c14181c080af087c1234025808a06c40da81b300ce00940a280bb021604440998090806f015c02a8037014a028c02f8084815702ec0a2402f815600ba053c0a70285038e0b8839280bb071c02e81ca81c308c4031803901bb00ec09c40bd814e07da050c0a1007200ec06c83a900c60ad405e827c814303641d480a1074e018c15a828d054e027e0928397013e013c1cd40a1886a03641d480a10331036606e808681ab0b141c740cb80ae015409380a2818709b421240b983d60442039c26104ca00e401d827c80a3068c0e74003800603f2026c0030281012600181d88053000c0144041800607ea016c003005900c600180488057000c0154023800609d2010c00305dd007e0018156803b000c104401580060102002c07501720014065809703520b8c00a400782e605bc0704005818603dc07f4003800e0014001801f003a07241638030803b007c00e825507fe01ca00fc0f5039a001c0028003003e072416382cb009a0d7c0eb812d025607ac088828501a9007e00380050006007c00982cd01c5007e00e80f5039a008c00380050006098c0c382a7045e078c14c82170371007601080f500460d5c003800500060d3c00e81db042201440d6801f032a087c066401f803e01ce1a682cd00630a0c1af401f8006001c0028021003a076c1088051069e03d4011835702aa06840268113025e04b409581c9033e064c14e82a3019200c4199832d05e20cfc06c80cf01ea0a741fe81d0803b0d3c0118357000e0014001801d039203d414e8171034a0084026811305460cbc20181bf0596075c0aa812d02b2068200ec01d068e04cc026401d800a000c003801f0342008c1ab817101ea069403a81bf003a064c08d8072803b0c041fc802306ae03d40038005000600740ca821f0269008600380050006075401082c5069900860018005000e075415f82c306c20d7c09782250216008408640f58006001c00281dd01ea0d7c10c818681eb001c0028003058e0b341b080e383ae04bc026407382e2101403940cb8292032c08040d3831a04fa010c0b50041013602680b50219013608580f3009901ce064815d052e0fda010c00501ea01ca00ec01d0042095c06940238046001c0028003004207c40e4820b03aa0af41af80fb000e001400181f10392082c0ea82bd06be0b040eb80e3044d082e0038005000607c40e48021058e0d7c109827304160b1c113835e83e3001c00280030452004c0f8812f045907c611481f1045508b6166834c8457042c0798288845307c412d8229055107c6011802103e108a6098822680e703cc06a401f803e00840394227800a061c14280b501aa0442071c12b04ba038a109c2730425056603a819e81f709340ac40c58292031407d415d81920572112c26501c5084e011802104ba0902108c023003e080c0e9c1b1039506660a6813e82ab007c0108155021103d6143804c81c7007401080f501c5061e142804c82bb05c41fb80ff052a074a0adc29f084505060ad815d008103f60a88153030e01040cc82b481f30504074814481c3030c17440d381a604c4070406d80da03e407e420f8446091a0ecc00b001a00aa049c0c90125074e17c81be805309e420440278052009c0e940ab835e07640e34081836e0a62030c0ab00c20202106c38d0012003400581a08357002c0e44071835601c40de41fb85720adc13d8208835307ec21381a903560002016c00d001200b2105c225049a08f20fdc1ff03f60b520f8c24f02b103360c080cc83db079c20f41d1835a074202ec05d073507ae05a8090818f031c1fa41df80c60ad2009c35f002507761a981ea83b70d440ef41d7869a07720eac36303b507261b081d6838b0d6c0ea41c3869e07220d0c34b0389067e1a381c2832b0d640d041938692067a028c355032901361a2804c804b0d140c9401580a2009400a404d86820132006c00d0099002e005804c8013002402640138702004a0f5c3750025077e1b9801283bb0dbc00941db870a004a0ebc383002507561be801283930dc400941c586da004a0e1c369002506861bd8012833f0dac009419586ee004a0c9c367002501260248012805b00b4009402b8056004a0afc21f02bd060e14f818280b3016411f4053827a064a019c053033d005600a8032830b016c0d0402f805e0612040c01f0101020e00f8082810b007c04240918056024206ac02d01a905860ca816083770cc417a41a781660502000c2d30001064e13481e9055900fe01f803d04f9063607880e6830f0834105804082fb087c184417b84ca05ae09882a8824b0494142816a824b018c15c8147056a09ac04f839b074208840a7838d051a0aa4153811303b607840ef8339006a0e541c38393047201d4092832105be03f2092c293052e0a0c142816b00c60ad404f81d5073e09ac1cd80cf02e20494123416b82d600ac016811082d708640264165870601320b1c21f04420f820b0c1650325057e1228125883208ca090c01f015e0bba08ec1bb0656))) (q (q (ReplayFast.packedGroup 6 0x7d400a4003803a000c10180548007007402a80170112009c0178169045e0394001813e805f007410a81b103a6071c0f7806b013a0432016c099011d009e10b8025001608ba002c029057600140034017842e005a012c2170019007602281ed009600b40788411042a02e200cc001002f0a1c0244015804e0512000c2150001001e15d819b002900160c88014800302bc000806f005a0142000c001000a085c00c4005800a000403f814f056e0ae401f801d009a03ac0538064800b0004003825b004900060008017000a01fc1428217005d009e07c80e6802f000400282c500c601fa003c07f000b010404f8014800302bc00083c5059a0f7a000c0af014a02f404d826b015e023400083c707860f2c1e4829f009e0efc00283b301260c5c1fc8057019e028c05c808b010100161e3804f01760efa000c001059a0f62000c08d000a0c4c166807b07c60f9400081f90572051c04b80bb07720454064809506420b7c08080a300ea0ec2000c1a5008e001c1dc8095062e0c7c19083f9067e101c16f807700e20ee414f83a306fe0d740d2808302e605bc0c180730002010c17f80b700660872003c0bb0141001603d8107021e040c0dd830f00d2005c003802706f20e741f08093006e0edc1e8800500a60eba013c1a5002e0a7c04a8233004e05c402e839107a60ed4002820f075a033c09e810a80bb05c404a80bb0712001405183aa800f069408780770376041c1f18095077203040fc82b9028e02541dc83a306fe08cc003817100ba02fc1ea40c18852028405fc0530761026e15a809b056d02f603f80af850a011610b804880330a14022801907f5025e1ef83d502e2025c0b380af061902ee134816a815f0c5411981f901b501de03b81ff0379001608b800480c3080c030406d809601b2039c22300e502661658098814b0ef416683ba809b081c00e804d01da0ada051c1e9083d013e14f804e81430f641eb83df008e0f5204fc279040e0ad2030c061013d01be025828880c7085c142803a8047080c21e4007843e0fd400382328043080c01182b50042018c056806f03a5027e0d881c680c3074c0f280608137054400e405b8012016a041c3b907ae0f7c04183bc81330b1c1e5405f83e603e402f4097834a056a048c2c3002502161428090810703240d2811c80ff021403f40658212041409b80828057019401540498012012400c81108123085c01c408f87ce0b341e6408d87ae0b341e0403980760afc01c4087836e02f2042c2c3058a0f2a03fc3e9059a0f3a01ac19d006901ee0b183dd04460f6a02ac05507d20b1c1f5407381a2091a037c1b102c207da00dc2030362010415a8029015a02bc00d406d816605140d380e901cd01ae0e58099038d019e165802e803707dc0b081ca802b054c0a880148007006c001404d80360132024c01b009100a600d80288083006c020400b8036002a004c01b0011003600d800c80c7006c09040238036008a010c01b0041007e00d801e803b006c00e40158036005202fc01b040a080400a405d822e01b202dc01b001a06aa01cc01b042e0592000c00105aa03dc01c4059805a044202ac2bf05860f9a028c12f0215013e0b8818102bd011e0d2817c808b006c00480488077006c005800d00120752016c0f30033006c01640078032001a01cc115018900de11080c2805f006c0058009001a075a016c00b0059009609482a880370094017801b03bd00be0178249071d00d620b818101bd00be08c83a7010a006c03182b5059d006e00d839b04e6009200dc035005e006c1c38047008a013c1d48051041a00e4141805904ca098c1cf838b0726025418f8407006e079c0f0839503120e5a01bc02f009e01441d4801b070e00ec01b813b01a900ee017801b03da0e1a01cc04f074a018c118803900760a040334051809e0ea401a802f00360e1c03f841b072a07840f481fd072e0e4c0d2817d073e0a0c0a5404f805e0384092839700360e1c027841e806b018c13580bf081500be1d382cf0462018c1d3803901ba10dc14d824307420884031801b070e016c02a802f065e0cb418a833f00a20e4c0378395056a09ac119823502da00d40c5818f0136099c1c58095071a02340654051805e0cb419f832f062a0a6c1d082210462018c15a826b046610940b6839500ba01440d78181072d00be21881230869006e00d802581b20ea200dc01b07de0ccc02f839f004a0e9c0478430804b018c03582b505720e3c05182cd074a02940238045041a051c00d832105be05ec1c580c90142040403a8299072a06bc012401b80be0e7c10f807300360ea405f8234803700d4031807307520e84137801b00be0e7c10f823100b6015403d8393012200bc119407b80e60ea41d0826f0462006c02f839f043e08cc0b6805d034606bc066839680e7006c02f839f043e08c40228063056a09ac119816d00ba06bc0d8821a80df08c40318091056a09ac1cf821f00b601541fa8233006a00be0b6802f0315006e031839500e60e94043805f073e087c04f83a7011e0a6c151833500360ccc1f883a100f6016c02a80bb0726036c1fa8233006a05b40b7818f0316099c0bf838b0496025406380c101ae0e340378097081e10ba05dc395010e017c1cf821f01b6109204fc1df013e09ac05d82a6810f0e5403983a500be0e7c10f83a9010e) (ReplayFast.packedGroup 3 0x1600280b10005001601580b1002202a2001c00f015100060018005000e00041438217001200340058283012200ea003c005010a0152002c003042e006410b8005050a0122002c007002600141444007842e00b414280068027085c143802500b6002400582c7003e004a003c06700b500160a680f1027d000e0018021003a0212001c003003a015400d820300460ad415c800501de09f2002c1b102f2065c03081f68007000c0108217003a00e4142800380be007402a8003030a085400b801d03620fcc002816d02c205dc04381c5002607740e481c3006a0652002c1b103a6071c0f7807d00f200a400280070062)) (q (ReplayFast.packedGroup 1 0x240008005007a02b40694003800e0004005813f00060512005c00701e20122003c0b5000d00260a280f90319000e0568002800f02cc03680ab0221) (ReplayFast.packedGroup 0 0x3800300b2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1847312 : (runProg 5 (evenMask 217) (s1847312,get4 s1847312 0) p1847312).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h48 h52 h58 h64 h91 h93 h117 h122 h127
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u95 := (R u127 (R u93 (R u91 Z1573 91) 93) 127)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u121 (R u91 Z3038 91) 121) 127)
  have u125 := (R u127 (R u121 (R u93 Z3144 93) 121) 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u93 (R u91 Z1255 91) 93) 121)
  have u119 := (R (R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127) u128 128)
  have u111 := (R (R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127) u128 128)
  have u103 := (R u119 (R u111 (R u71 Z2004 71) 111) 119)
  have u47 := (R u111 Z2382 111)
  have u55 := (R u119 Z2806 119)
  have good : Claims4 f s1847312 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2360,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z468,Z2805,Z468,Z468⟩,⟨(R Z1295 u58 58),Z3707,(R Z1295 u58 58),(R Z1295 u58 58)⟩,⟨Z1754,Z3972,Z1754,Z1754⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z2493 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z575,Z3052,Z575,Z575⟩,⟨Z1394,Z3783,Z1394,Z1394⟩,⟨(R (R Z2062 u103 103) u112 112),(R Z4006 u117 117),(R (R Z2062 u103 103) u112 112),(R (R Z2062 u103 103) u112 112)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R Z2593 u122 122),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z849,(R u64 Z3277 64),Z849,Z849⟩,⟨(R (R (R u93 (R Z1477 u89 89) 93) u95 95) u125 125),Z3898,(R (R (R u93 (R Z1477 u89 89) 93) u95 95) u125 125),(R (R (R u93 (R Z1477 u89 89) 93) u95 95) u125 125)⟩,⟨(R (R Z2143 u44 44) u58 58),Z4091,(R (R Z2143 u44 44) u58 58),(R (R Z2143 u44 44) u58 58)⟩⟩,⟨⟨(R u65 Z399 65),Z2688,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1001,Z3341,Z1001,Z1001⟩,⟨(R (R Z1638 u95 95) u128 128),Z3934,(R (R Z1638 u95 95) u128 128),(R (R Z1638 u95 95) u128 128)⟩,⟨Z2259,(R Z4153 u117 117),Z2259,Z2259⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2365,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z474,(R u119 (R (R Z2855 u103 103) u117 117) 119),Z474,Z474⟩,⟨(R (R Z1320 u89 89) u122 122),Z3713,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,⟨(R (R Z1823 u44 44) u52 52),Z3981,(R (R Z1823 u44 44) u52 52),(R (R Z1823 u44 44) u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z2523 121),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z628 u69 69),(R (R (R Z3100 u122 122) u123 123) u128 128),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u91 Z1405 91),Z3789,(R u91 Z1405 91),(R u91 Z1405 91)⟩,⟨(R u57 Z2072 57),Z4012,(R u57 Z2072 57),(R u57 Z2072 57)⟩⟩,⟨⟨(R u71 Z309 71),(R (R Z2617 u52 52) u55 55),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z860,(R u64 Z3282 64),Z860,Z860⟩,⟨Z1492,Z3906,Z1492,Z1492⟩,⟨(R Z2167 u122 122),(R Z4097 u117 117),(R Z2167 u122 122),(R Z2167 u122 122)⟩⟩,⟨⟨(R Z417 u89 89),Z2693,(R Z417 u89 89),(R Z417 u89 89)⟩,⟨(R u70 Z1091 70),Z3384,(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨(R u65 Z1676 65),Z3944,(R u65 Z1676 65),(R u65 Z1676 65)⟩,⟨Z2269,Z4163,Z2269,Z2269⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z2379 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z522,(R u57 Z2921 57),Z522,Z522⟩,⟨(R (R (R u91 (R Z1374 u89 89) 91) u95 95) u123 123),Z3721,(R (R (R u91 (R Z1374 u89 89) 91) u95 95) u123 123),(R (R (R u91 (R Z1374 u89 89) 91) u95 95) u123 123)⟩,⟨Z1883,Z3991,Z1883,Z1883⟩⟩,⟨⟨Z161,Z2541,Z161,Z161⟩,⟨(R u71 Z723 71),(R Z3183 u58 58),(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u91 Z1410 91),Z3861,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u121 Z2096 121),Z4028,(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2678,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z905,Z3318,Z905,Z905⟩,⟨(R u93 Z1516 93),Z3918,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R (R Z2193 u44 44) u47 47),Z4107,(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩⟩,⟨⟨Z431,Z2759,Z431,Z431⟩,⟨(R u119 (R u71 Z1152 71) 119),Z3512,(R u119 (R u71 Z1152 71) 119),(R u119 (R u71 Z1152 71) 119)⟩,⟨Z1707,Z3956,Z1707,Z1707⟩,(R u111 Z2303 111)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u127 (R u111 Z2427 111) 127),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z557,(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125),Z557,Z557⟩,⟨Z1388,Z3776,Z1388,Z1388⟩,⟨(R u70 Z1950 70),Z3998,(R u70 Z1950 70),(R u70 Z1950 70)⟩⟩,⟨⟨(R u70 Z272 70),(R Z2566 u58 58),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u48 Z758 48),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u48 Z758 48),(R u48 Z758 48)⟩,⟨Z1419,Z3868,Z1419,Z1419⟩,⟨Z2112,Z4044,Z2112,Z2112⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2683,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z975 u52 52),Z3333,(R Z975 u52 52),(R Z975 u52 52)⟩,⟨Z1523,Z3928,Z1523,Z1523⟩,⟨Z2251,Z4128,Z2251,Z2251⟩⟩,⟨⟨Z451,Z2796,Z451,Z451⟩,⟨(R u57 Z1226 57),Z3569,(R u57 Z1226 57),(R u57 Z1226 57)⟩,⟨Z1730,Z3967,Z1730,Z1730⟩,Z2329⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2361,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z469,(R u127 (R u119 Z2837 119) 127),Z469,Z469⟩,⟨Z1307,Z3708,Z1307,Z1307⟩,⟨Z1763,Z3974,Z1763,Z1763⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z2499 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z578,(R (R (R Z3076 u44 44) u52 52) u58 58),Z578,Z578⟩,⟨Z1395,Z3784,Z1395,Z1395⟩,⟨Z2064,Z4007,Z2064,Z2064⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2594,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z854,(R u64 (R u48 Z3278 48) 64),Z854,Z854⟩,⟨(R (R u93 (R Z1479 u89 89) 93) u125 125),Z3900,(R (R u93 (R Z1479 u89 89) 93) u125 125),(R (R u93 (R Z1479 u89 89) 93) u125 125)⟩,⟨Z2144,Z4092,Z2144,Z2144⟩⟩,⟨⟨(R u65 Z403 65),Z2690,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1003,Z3352,Z1003,Z1003⟩,⟨(R Z1639 u128 128),Z3936,(R Z1639 u128 128),(R Z1639 u128 128)⟩,⟨Z2263,Z4154,Z2263,Z2263⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2372,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z503 91),Z2859,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R (R (R u91 (R Z1370 u89 89) 91) u95 95) u123 123),Z3716,(R (R (R u91 (R Z1370 u89 89) 91) u95 95) u123 123),(R (R (R u91 (R Z1370 u89 89) 91) u95 95) u123 123)⟩,⟨Z1847,Z3982,Z1847,Z1847⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z2528 121),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u70 Z664 70),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u91 Z1406 91),Z3830,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u57 Z2074 57),Z4015,(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩,⟨⟨(R u71 Z311 71),(R Z2618 u52 52),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z863,(R u64 (R u48 Z3283 48) 64),Z863,Z863⟩,⟨(R u93 Z1508 93),Z3908,(R u93 Z1508 93),(R u93 Z1508 93)⟩,⟨(R Z2168 u122 122),Z4098,(R Z2168 u122 122),(R Z2168 u122 122)⟩⟩,⟨⟨Z421,Z2753,Z421,Z421⟩,⟨(R u70 Z1093 70),Z3433,(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨(R u65 Z1682 65),Z3946,(R u65 Z1682 65),(R u65 Z1682 65)⟩,⟨(R Z2271 u112 112),Z4165,(R Z2271 u112 112),(R Z2271 u112 112)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2381 u112 112),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z527,(R u57 Z2922 57),Z527,Z527⟩,⟨Z1375,Z3760,Z1375,Z1375⟩,⟨(R (R (R Z1901 u69 69) u103 103) u117 117),Z3992,(R (R (R Z1901 u69 69) u103 103) u117 117),(R (R (R Z1901 u69 69) u103 103) u117 117)⟩⟩,⟨⟨Z164,(R (R Z2562 u52 52) u58 58),Z164,Z164⟩,⟨(R u111 (R u71 Z727 71) 111),Z3204,(R u111 (R u71 Z727 71) 111),(R u111 (R u71 Z727 71) 111)⟩,⟨(R u91 Z1411 91),Z3862,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u121 Z2098 121),Z4035,(R u121 Z2098 121),(R u121 Z2098 121)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2680,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u91 Z933 91),Z3319,(R u91 Z933 91),(R u91 Z933 91)⟩,⟨(R u93 Z1517 93),Z3920,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R Z2194 u44 44),(R Z4108 u117 117),(R Z2194 u44 44),(R Z2194 u44 44)⟩⟩,⟨⟨Z434,Z2790,Z434,Z434⟩,⟨(R u119 (R u71 Z1155 71) 119),Z3563,(R u119 (R u71 Z1155 71) 119),(R u119 (R u71 Z1155 71) 119)⟩,⟨Z1710,Z3958,Z1710,Z1710⟩,(R u111 Z2306 111)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R u111 (R Z2430 u103 103) 111) u112 112),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z563,(R u57 Z3001 57),Z563,Z563⟩,⟨Z1389,Z3778,Z1389,Z1389⟩,⟨Z1952,Z4002,Z1952,Z1952⟩⟩,⟨⟨(R u70 Z273 70),Z2573,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u65 Z830 65),(R (R Z3209 u122 122) u125 125),(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1420,Z3875,Z1420,Z1420⟩,⟨(R (R Z2138 u44 44) u58 58),Z4050,(R (R Z2138 u44 44) u58 58),(R (R Z2138 u44 44) u58 58)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2684,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z986,Z3335,Z986,Z986⟩,⟨Z1525,(R Z3930 u117 117),Z1525,Z1525⟩,⟨Z2252,Z4147,Z2252,Z2252⟩⟩,⟨⟨Z457,Z2797,Z457,Z457⟩,⟨(R Z1291 u58 58),Z3570,(R Z1291 u58 58),(R Z1291 u58 58)⟩,⟨Z1742,Z3968,Z1742,Z1742⟩,(R u48 Z2340 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2362,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z472,(R u127 (R u119 Z2841 119) 127),Z472,Z472⟩,⟨(R (R Z1317 u89 89) u122 122),Z3710,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,⟨(R Z1798 u103 103),Z3976,(R Z1798 u103 103),(R Z1798 u103 103)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z2516 121),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z579,Z3098,Z579,Z579⟩,⟨(R u91 Z1402 91),Z3786,(R u91 Z1402 91),(R u91 Z1402 91)⟩,⟨(R u57 Z2067 57),Z4008,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩,⟨⟨(R u71 Z301 71),(R (R Z2615 u52 52) u55 55),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z856,(R u64 (R u48 Z3280 48) 64),Z856,Z856⟩,⟨(R (R (R u93 (R Z1480 u89 89) 93) u95 95) u125 125),Z3902,(R (R (R u93 (R Z1480 u89 89) 93) u95 95) u125 125),(R (R (R u93 (R Z1480 u89 89) 93) u95 95) u125 125)⟩,⟨Z2156,Z4095,Z2156,Z2156⟩⟩,⟨⟨(R u65 Z405 65),Z2691,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u93 Z1041 93),Z3372,(R u93 Z1041 93),(R u93 Z1041 93)⟩,⟨(R u65 Z1673 65),Z3940,(R u65 Z1673 65),(R u65 Z1673 65)⟩,⟨Z2264,(R Z4158 u117 117),Z2264,Z2264⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2374,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z510 91),(R u119 Z2886 119),(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R (R (R u91 (R Z1371 u89 89) 91) u95 95) u123 123),Z3718,(R (R (R u91 (R Z1371 u89 89) 91) u95 95) u123 123),(R (R (R u91 (R Z1371 u89 89) 91) u95 95) u123 123)⟩,⟨Z1848,Z3984,Z1848,Z1848⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z2529 121),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z667 70),(R (R Z3103 u123 123) u128 128),(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u91 Z1407 91),Z3858,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u57 Z2076 57),Z4020,(R u57 Z2076 57),(R u57 Z2076 57)⟩⟩,⟨⟨(R (R u71 (R Z314 u69 69) 71) u103 103),Z2674,(R (R u71 (R Z314 u69 69) 71) u103 103),(R (R u71 (R Z314 u69 69) 71) u103 103)⟩,⟨Z886,(R u64 (R u48 Z3284 48) 64),Z886,Z886⟩,⟨(R u93 Z1511 93),Z3914,(R u93 Z1511 93),(R u93 Z1511 93)⟩,⟨Z2170,Z4099,Z2170,Z2170⟩⟩,⟨⟨Z424,Z2754,Z424,Z424⟩,⟨(R u70 Z1102 70),Z3434,(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨Z1693,Z3948,Z1693,Z1693⟩,(R Z2272 u112 112)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u127 (R u111 Z2420 111) 127),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z550 u44 44),(R u57 Z2926 57),(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1386,Z3763,Z1386,Z1386⟩,⟨(R u70 Z1938 70),Z3994,(R u70 Z1938 70),(R u70 Z1938 70)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z2563 u52 52) u58 58),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u111 (R u71 Z730 71) 111),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u111 (R u71 Z730 71) 111),(R u111 (R u71 Z730 71) 111)⟩,⟨Z1414,Z3863,Z1414,Z1414⟩,⟨(R u121 Z2100 121),Z4036,(R u121 Z2100 121),(R u121 Z2100 121)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2681,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z947,Z3320,Z947,Z947⟩,⟨Z1520,Z3922,Z1520,Z1520⟩,⟨(R u111 Z2203 111),Z4109,(R u111 Z2203 111),(R u111 Z2203 111)⟩⟩,⟨⟨Z437,Z2793,Z437,Z437⟩,⟨Z1207,Z3566,Z1207,Z1207⟩,⟨Z1721,Z3960,Z1721,Z1721⟩,(R u111 Z2317 111)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u48 (R (R Z2457 u44 44) u47 47) 48),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z569,(R u57 Z3002 57),Z569,Z569⟩,⟨Z1391,Z3780,Z1391,Z1391⟩,⟨(R u48 Z2028 48),Z4003,(R u48 Z2028 48),(R u48 Z2028 48)⟩⟩,⟨⟨(R u70 Z277 70),(R Z2589 u122 122),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u65 Z837 65),(R u64 Z3275 64),(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1421,Z3876,Z1421,Z1421⟩,⟨(R (R Z2140 u44 44) u58 58),Z4059,(R (R Z2140 u44 44) u58 58),(R (R Z2140 u44 44) u58 58)⟩⟩,⟨⟨Z368,Z2686,Z368,Z368⟩,⟨Z998,Z3337,Z998,Z998⟩,⟨Z1526,Z3931,Z1526,Z1526⟩,⟨Z2253,(R Z4148 u117 117),Z2253,Z2253⟩⟩,⟨⟨Z460,(R Z2802 u117 117),Z460,Z460⟩,⟨(R Z1292 u58 58),Z3652,(R Z1292 u58 58),(R Z1292 u58 58)⟩,⟨Z1744,(R Z3970 u117 117),Z1744,Z1744⟩,(R u48 Z2341 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2363,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z473,(R u127 (R u119 Z2850 119) 127),Z473,Z473⟩,⟨(R (R Z1319 u89 89) u122 122),Z3712,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,⟨(R (R Z1820 u44 44) u52 52),Z3980,(R (R Z1820 u44 44) u52 52),(R (R Z1820 u44 44) u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z2522 121),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u93 Z625 93),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u93 Z625 93),(R u93 Z625 93)⟩,⟨(R u91 Z1404 91),Z3787,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u57 Z2070 57),Z4010,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩,⟨⟨(R u71 Z302 71),(R (R Z2616 u52 52) u55 55),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z858,(R u64 (R u48 Z3281 48) 64),Z858,Z858⟩,⟨Z1481,Z3904,Z1481,Z1481⟩,⟨(R Z2164 u122 122),Z4096,(R Z2164 u122 122),(R Z2164 u122 122)⟩⟩,⟨⟨(R u65 Z412 65),Z2692,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R (R Z1053 u69 69) u117 117),Z3373,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,⟨(R u65 Z1675 65),Z3942,(R u65 Z1675 65),(R u65 Z1675 65)⟩,⟨Z2265,Z4162,Z2265,Z2265⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z2377 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z516 91),(R Z2911 u128 128),(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R (R u91 (R Z1372 u89 89) 91) u123 123),Z3719,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R (R u91 (R Z1372 u89 89) 91) u123 123)⟩,⟨Z1851,Z3990,Z1851,Z1851⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2537 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u70 Z676 70),(R u57 Z3110 57),(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u91 Z1408 91),Z3859,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u121 Z2093 121),Z4026,(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩,⟨⟨Z315,Z2675,Z315,Z315⟩,⟨Z898,Z3317,Z898,Z898⟩,⟨(R u93 Z1514 93),Z3916,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R (R Z2191 u44 44) u47 47),Z4100,(R (R Z2191 u44 44) u47 47),(R (R Z2191 u44 44) u47 47)⟩⟩,⟨⟨Z425,Z2758,Z425,Z425⟩,⟨(R u70 Z1103 70),Z3437,(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨Z1701,Z3954,Z1701,Z1701⟩,(R Z2274 u112 112)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u127 (R u111 Z2424 111) 127),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z553 u44 44),(R u57 Z2927 57),(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1387,Z3775,Z1387,Z1387⟩,⟨(R u70 Z1941 70),Z3996,(R u70 Z1941 70),(R u70 Z1941 70)⟩⟩,⟨⟨(R u70 Z271 70),(R (R Z2565 u52 52) u58 58),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u48 Z749 48),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u48 Z749 48),(R u48 Z749 48)⟩,⟨Z1417,Z3866,Z1417,Z1417⟩,⟨(R u121 Z2109 121),Z4042,(R u121 Z2109 121),(R u121 Z2109 121)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2682,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z954,Z3331,Z954,Z954⟩,⟨Z1522,Z3926,Z1522,Z1522⟩,⟨(R Z2220 u123 123),Z4119,(R Z2220 u123 123),(R Z2220 u123 123)⟩⟩,⟨⟨Z440,Z2794,Z440,Z440⟩,⟨(R u57 Z1225 57),Z3568,(R u57 Z1225 57),(R u57 Z1225 57)⟩,⟨Z1727,Z3962,Z1727,Z1727⟩,(R Z2327 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z2490 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z574,(R u57 Z3013 57),Z574,Z574⟩,⟨Z1392,Z3782,Z1392,Z1392⟩,⟨Z2034,Z4004,Z2034,Z2034⟩⟩,⟨⟨(R u70 Z278 70),(R Z2591 u122 122),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z845,(R u64 (R u48 Z3276 48) 64),Z845,Z845⟩,⟨(R (R (R u93 (R Z1476 u89 89) 93) u95 95) u125 125),Z3881,(R (R (R u93 (R Z1476 u89 89) 93) u95 95) u125 125),(R (R (R u93 (R Z1476 u89 89) 93) u95 95) u125 125)⟩,⟨(R (R Z2141 u44 44) u58 58),Z4090,(R (R Z2141 u44 44) u58 58),(R (R Z2141 u44 44) u58 58)⟩⟩,⟨⟨(R u65 Z396 65),Z2687,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1000,Z3339,Z1000,Z1000⟩,⟨(R (R Z1637 u95 95) u128 128),Z3932,(R (R Z1637 u95 95) u128 128),(R (R Z1637 u95 95) u128 128)⟩,⟨Z2257,Z4149,Z2257,Z2257⟩⟩,⟨⟨Z463,(R Z2804 u117 117),Z463,Z463⟩,⟨(R Z1293 u58 58),Z3690,(R Z1293 u58 58),(R Z1293 u58 58)⟩,⟨Z1746,Z3971,Z1746,Z1746⟩,(R u48 Z2342 48)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1847312 ok1847312)
