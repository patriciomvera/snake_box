import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s1672692 : Store4 := (node (node (node (node (node (node (lf 141841429446674) (lf 119859250413626) (lf 141841429446674) (lf 141841429446674)) (lf 101716973740181) (lf 121510330785941) (lf 69826438291535)) (node (node (lf 119307280507017) (lf 139653412798566) (lf 119307280507017) (lf 119307280507017)) (lf 139101174472885) (lf 999920078253867210) (lf 140754468700348)) (node (lf 123708011454623) (lf 15235375299) (lf 9371954918370892693662) (lf 3391803)) (node (lf 102815948431523) (lf 113813212455107) (lf 57731273498665) (lf 3473791))) (node (node (node (lf 1433759) (lf 139650862661696) (lf 1433759) (lf 1433759)) (lf 106115288703145) (lf 122609976533143) (lf 140203773452495)) (node (lf 102814874558611) (lf 69823216705567) (lf 123709890977997) (lf 140754603065534)) (node (lf 15235080355) (lf 1026937276964839618) (lf 123709890961617) (lf 3162443)) (node (lf 15906218155) (lf 14027432133) (lf 130307900137643) (lf 131951596797976))) (node (node (node (lf 1220629) (lf 128657088397396) (lf 1220629) (lf 1220629)) (lf 105016045559963) (lf 53332287234073) (lf 132507192107217)) (node (lf 14832345243) (lf 11806208975238779568160) (lf 8265136760400524181660) (lf 17248952513)) (node (lf 1026919682362613922) (lf 127008023044291) (lf 15504007363) (lf 3490145)) (node (lf 11745452199) (lf 16040714443) (lf 68727060930605) (lf 138549740404776))) (node (node (node (lf 1237015) (lf 131956025983066) (lf 1237015) (lf 1237015)) (lf 35738222026781) (lf 15101272217) (lf 827445)) (node (lf 14966595743) (lf 106115288670369) (lf 140202833862875) (lf 3211535)) (node (lf 89464347826477860678582280) (lf 119311039013063) (lf 1892455) (lf 3506545)) (node (lf 132504104607919) (lf 1080987069898670284) (lf 139104127590573) (lf 1572928)))) (node (node (node (node (lf 13020446866) (lf 131953878499386) (lf 13020446866) (lf 13020446866)) (lf 103916265447573) (lf 119311307415701) (lf 132507192090831)) (node (node (lf 119307817394313) (lf 138554572243056) (lf 119307817394313) (lf 119307817394313)) (lf 139100905971869) (lf 999919527894007962) (lf 69826438225983)) (node (lf 1008894837821505688) (lf 117111478853827) (lf 12986944728738600517712) (lf 3309885)) (node (lf 129204361715875) (lf 129207314784459) (lf 62129454227529) (lf 98966247473176))) (node (node (node (lf 1204243) (lf 123158724870216) (lf 1204243) (lf 1204243)) (lf 12416622745) (lf 999917878962077846) (lf 8855513644349823500462)) (node (lf 120407194820755) (lf 140200686117039) (lf 139103053766869) (lf 141304359002353)) (node (lf 1351717) (lf 56630687899719) (lf 123709622460577) (lf 3424599)) (node (lf 12684992677) (lf 15906480325) (lf 1071986469458690218) (lf 1376296))) (node (node (node (lf 99516339626131) (lf 119861129461846) (lf 99516339626131) (lf 99516339626131)) (lf 105015911276715) (lf 119311441764505) (lf 1153054011731837104)) (node (lf 12684861589) (lf 106115691421873) (lf 1826911) (lf 3187075)) (node (lf 56628003282983) (lf 1035945575462789314) (lf 8634112179769926238370) (lf 3359079)) (node (lf 16040452263) (lf 8781650092566125297862) (lf 132507057873069) (lf 109963242962996))) (node (node (node (lf 1252047977422446610) (lf 128657893703776) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 95509714830349899516968988) (lf 1558297154291458122) (lf 2097336)) (node (lf 12819095703) (lf 9445602264933327044768) (lf 140202833862863) (lf 3424537)) (node (lf 101716705222821) (lf 119311039013001) (lf 1612349146650951718) (lf 3187075)) (node (lf 132504104607913) (lf 14698586323) (lf 9298240007368015970476) (lf 1785946)))) (node (node (node (node (lf 13423018121) (lf 117660629778496) (lf 13423018121) (lf 13423018121)) (lf 846777897163571348) (lf 972894631594852500) (lf 132507192058031)) (node (lf 7969822190145161576584) (lf 9298023808193998979228) (lf 68725987057755) (lf 1720444884026638398)) (node (lf 1335331) (lf 125908377182403) (lf 12986944727638820388896) (lf 3522881)) (node (lf 1053937981860438178) (lf 981897982156300482) (lf 1925227) (lf 109961363914776))) (node (node (node (lf 10403094675) (lf 131954818023496) (lf 10403094675) (lf 10403094675)) (lf 864792845361676440) (lf 48934106603593) (lf 1974385)) (node (lf 981871590655615122) (lf 864796144299262110) (lf 123709890928845) (lf 17249067233)) (node (lf 125905692565667) (lf 113812943986883) (lf 9445746397716005126304) (lf 3391835)) (node (lf 1433647) (lf 5436465223) (lf 1941613) (lf 116559507521576))) (node (node (node (lf 117108525703317) (lf 128657222615126) (lf 117108525703317) (lf 117108525703317)) (lf 855787295844221098) (lf 119311441666201) (lf 1859795)) (node (lf 1302559) (lf 141300197744825) (lf 69825498701911) (lf 3482023)) (node (lf 127005338443943) (lf 57729796874311) (lf 130307497681061) (lf 3506535)) (node (lf 62126769446959) (lf 62128917192781) (lf 139104127639757) (lf 123157382692916))) (node (node (node (lf 86871620378770) (lf 126459138850916) (lf 86871620378770) (lf 86871620378770)) (lf 139101174472891) (lf 122610379350171) (lf 2072701)) (node (lf 1318945) (lf 13356277955) (lf 140202699612367) (lf 3244315)) (node (lf 828759099802173576) (lf 972888033719779464) (lf 131407143297191) (lf 3416479)) (node (lf 1080969475564880040) (lf 14430134467) (lf 62129856929895) (lf 1917034)))) (node (node (node (node (lf 1679517) (lf 126456722931776) (lf 1679517) (lf 1679517)) (lf 1515577) (lf 1540282755513507910) (lf 131407411994831)) (node (lf 50031738740763) (lf 69823350956091) (lf 53332555767837) (lf 141304358887615)) (node (lf 12013838499) (lf 125908377247941) (lf 123710025179345) (lf 3424585)) (node (lf 7315365933) (lf 14027432139) (lf 13355938164705535279146) (lf 123155503644696))) (node (node (node (lf 12013723795) (lf 119860995244116) (lf 12013723795) (lf 12013723795)) (lf 1414164371881812010) (lf 48934106505241) (lf 13577312605488510795824)) (node (lf 6241361941) (lf 1144019321196232862) (lf 139103322218653) (lf 17249050817)) (node (lf 125906229469349) (lf 127007486189767) (lf 15772459235) (lf 3375457)) (node (lf 11879702699) (lf 14966989007) (lf 62129722712109) (lf 125355600674856))) (node (node (node (lf 954848893111279762) (lf 123159932829786) (lf 954848893111279762) (lf 954848893111279762)) (lf 855786745484361882) (lf 14564368585) (lf 1024101)) (node (lf 86441664369572614550798358) (lf 106115557171377) (lf 69825364418639) (lf 3178765)) (node (lf 126455515512999) (lf 99135754527527676485861384) (lf 129757741858980) (lf 3375473)) (node (lf 11215908654132681343016) (lf 132506252353743) (lf 132507057823917) (lf 131953475846196))) (node (node (node (lf 1253401) (lf 139653278580836) (lf 1253401) (lf 1253401)) (lf 139100906021037) (lf 122610245066955) (lf 141304224522429)) (node (lf 53330676293661) (lf 13624729795) (lf 9371954918371161194702) (lf 3506473)) (node (lf 58827831894059) (lf 58829979623499) (lf 130857387475110) (lf 3359103)) (node (lf 12550824099) (lf 8043744303020015894674) (lf 62129856897071) (lf 105565599039546))))) (node (node (node (node (node (lf 1335443) (lf 123157785346106) (lf 1335443) (lf 1335443)) (lf 103915996995733) (lf 117112149942421) (lf 69826438291503)) (node (node (lf 101715094446217) (lf 131957099724906) (lf 101715094446217) (lf 101715094446217)) (lf 139101174472877) (lf 999920078253867162) (lf 139104060407996)) (node (lf 123708011454621) (lf 8338874188302428700867) (lf 1843297) (lf 3440955)) (node (lf 129204227498147) (lf 120410416455883) (lf 62129454243913) (lf 3506559))) (node (node (node (lf 1695903) (lf 116561655005256) (lf 1695903) (lf 1695903)) (lf 12953526453) (lf 999917878962176198) (lf 140203773452463)) (node (lf 120407060603027) (lf 106115691405487) (lf 139103322218715) (lf 140754602934462)) (node (lf 12013887651) (lf 1630279) (lf 123709890961569) (lf 3424597)) (node (lf 11879686309) (lf 14832771277) (lf 131407411962059) (lf 138548666662936))) (node (node (node (lf 46732801155093) (lf 131955623329876) (lf 46732801155093) (lf 46732801155093)) (lf 103916399648939) (lf 123709622509781) (lf 141303419363505)) (node (lf 10805813397) (lf 11806208975238511067168) (lf 9298167940976811344028) (lf 17248821441)) (node (lf 1026919682631049378) (lf 127008023109831) (lf 15504007331) (lf 3514795)) (node (lf 12819226795) (lf 14966972615) (lf 132507057873125) (lf 139649252048936))) (node (node (node (lf 47830433718291) (lf 139652607492186) (lf 47830433718291) (lf 47830433718291)) (lf 68723839311931) (lf 14564270233) (lf 696373)) (node (lf 10671579287) (lf 9445602264933595545776) (lf 123710025195679) (lf 3490067)) (node (lf 89464347826477860678565896) (lf 114912455614601) (lf 61029808136231) (lf 3539313)) (node (lf 106114751766697) (lf 1080987069898670280) (lf 9298240007368016167116) (lf 1638472)))) (node (node (node (node (lf 40134926082057) (lf 138550948364346) (lf 40134926082057) (lf 40134926082057)) (lf 101716973625493) (lf 121510330671253) (lf 132507192090799)) (node (node (lf 6789122479188201341064) (lf 139654083887216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 7084401006900703232156) (lf 1810525) (lf 210015244632158)) (node (lf 1008911880453079196) (lf 125907571876035) (lf 12986944728738600517664) (lf 3440961)) (node (lf 129205167055019) (lf 120410416439491) (lf 62129454227497) (lf 1245208))) (node (node (node (lf 1543675923) (lf 125357748158536) (lf 1543675923) (lf 1543675923)) (lf 12953526441) (lf 999917328870719638) (lf 9372026984762365821102)) (node (lf 120409073901723) (lf 140200686117023) (lf 121510733455517) (lf 141304359002337)) (node (lf 99517145063587) (lf 56630687883331) (lf 9445746397716005191888) (lf 3473751)) (node (lf 15906218149) (lf 15906611405) (lf 1071986469458493610) (lf 102265856147496))) (node (node (node (lf 117108525670547) (lf 123159664394326) (lf 117108525670547) (lf 117108525670547)) (lf 105015911276699) (lf 123709622509769) (lf 1085498367919390896)) (node (lf 14832345237) (lf 141300197744829) (lf 53332690034775) (lf 3195139)) (node (lf 56628003266595) (lf 1035945575865450695) (lf 59930162274341) (lf 3408231)) (node (lf 16040583343) (lf 62128917192783) (lf 139104127639781) (lf 116560312827956))) (node (node (node (lf 118207768879251) (lf 131956428636256) (lf 118207768879251) (lf 118207768879251)) (lf 106115557187765) (lf 1558297154291458074) (lf 17181638840)) (node (lf 14966579351) (lf 9445602263833815416992) (lf 122610245099727) (lf 3473689)) (node (lf 828759099802173604) (lf 972891882211819716) (lf 131407143526599) (lf 3219847)) (node (lf 864788446912544936) (lf 14295916739) (lf 9298226494919463764140) (lf 1835104)))) (node (node (node (node (lf 13423149193) (lf 119859653066816) (lf 13423149193) (lf 13423149193)) (lf 828761849185206420) (lf 990909030104334484) (lf 140203907735759)) (node (lf 7969822190145161560200) (lf 1564735) (lf 53332555816989) (lf 1720444884026638398)) (node (lf 2886000675) (lf 117111747322053) (lf 123710025212121) (lf 3547567)) (node (lf 1053944579064430763) (lf 1053955576194228418) (lf 59930564976683) (lf 116558433779736))) (node (node (node (lf 12013707411) (lf 138551887888456) (lf 12013707411) (lf 12013707411)) (lf 1531963) (lf 48934106603545) (lf 62129454063665)) (node (lf 981886983952629915) (lf 1144019871287689390) (lf 139103322218709) (lf 17249067201)) (node (lf 125906229436579) (lf 118210990497987) (lf 9445746397715736690848) (lf 3440987)) (node (lf 3288719399) (lf 5302214727) (lf 62129722712165) (lf 117659019165736))) (node (node (node (lf 117110136316053) (lf 131955757547606) (lf 117110136316053) (lf 117110136316053)) (lf 855787295844221082) (lf 14564384921) (lf 1859763)) (node (lf 4228128799) (lf 106115691323553) (lf 53332690001951) (lf 3514795)) (node (lf 127005338427555) (lf 99135754527527676485877828) (lf 125909316706469) (lf 3359083)) (node (lf 62125695672361) (lf 62128917192777) (lf 139104127639725) (lf 125356405981236))) (node (node (node (lf 117657945956498) (lf 128658162139236) (lf 117657945956498) (lf 117657945956498)) (lf 103916399665325) (lf 121510733439179) (lf 1711436585126035516)) (node (lf 53328528793625) (lf 13624713411) (lf 140202699612319) (lf 3522847)) (node (lf 828759099802157192) (lf 972891882211819656) (lf 130857387704518) (lf 3441021)) (node (lf 12550840499) (lf 14430134419) (lf 69826572574827) (lf 1966192)))) (node (node (node (node (lf 1679533) (lf 128655746220096) (lf 1679533) (lf 1679533)) (lf 35737953542185) (lf 1540282755513507862) (lf 131407411994799)) (node (lf 50031738707987) (lf 69823350956079) (lf 68725987057741) (lf 141304358756543)) (node (lf 15235063971) (lf 954875284611965122) (lf 141302345490641) (lf 3457353)) (node (lf 11879686315) (lf 13758980293) (lf 1630363545428901930) (lf 125354526933016))) (node (node (node (lf 12013756563) (lf 123159530176596) (lf 12013756563) (lf 12013756563)) (lf 1414164371881811994) (lf 53332287332425) (lf 13577312605488242360368)) (node (lf 10805813403) (lf 1581121) (lf 139103053717709) (lf 141304224686305)) (node (lf 125906229502117) (lf 127008023060679) (lf 15369789635) (lf 3408225)) (node (lf 11879702695) (lf 16040730831) (lf 68726792478821) (lf 126455112319016))) (node (node (node (lf 954862087250813074) (lf 125358956118106) (lf 954862087250813074) (lf 954862087250813074)) (lf 1548349) (lf 119311307448473) (lf 1024085)) (node (lf 10805829787) (lf 106115557171361) (lf 69825364418591) (lf 3195149)) (node (lf 126455515504802) (lf 114912455614661) (lf 125909249589412) (lf 3441009)) (node (lf 106114751783085) (lf 132506252353741) (lf 139104396091597) (lf 138550545711156))) (node (node (node (lf 84628054252200188107210760) (lf 128658296356966) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 139100906021021) (lf 122610245066907) (lf 139104127525053)) (node (lf 53330676293657) (lf 14161600707) (lf 8265145767599913156766) (lf 3522857)) (node (lf 58827831861283) (lf 58829979639883) (lf 1071983720075411622) (lf 3383707)) (node (lf 12550824083) (lf 1744981) (lf 69826572574799) (lf 109963645616186))))) (node (node (node (node (node (lf 1597587) (lf 125356808634426) (lf 1597587) (lf 1597587)) (lf 99517816152213) (lf 121510599237829) (lf 132507192090855)) (node (node (lf 119307280490633) (lf 138554169589866) (lf 119307280490633) (lf 119307280490633)) (lf 139101174472861) (lf 999920078253801626) (lf 1153060608667254972)) (node (lf 123708011454617) (lf 1613893) (lf 53332689952801) (lf 3506491)) (node (lf 129205167038635) (lf 120410282221763) (lf 62129454243881) (lf 3539327))) (node (node (node (lf 1695919) (lf 117661166649416) (lf 1695919) (lf 1695919)) (lf 101716973658265) (lf 999917878962176150) (lf 9372026984762366017742)) (node (lf 120409073885339) (lf 106115691405471) (lf 123709890977949) (lf 140203706269886)) (node (lf 15235113123) (lf 47834058006599) (lf 141302345474257) (lf 3359063)) (node (lf 12685025453) (lf 15906513101) (lf 129207851638955) (lf 139648178307096))) (node (node (node (lf 99516071190675) (lf 138552693194836) (lf 99516071190675) (lf 99516071190675)) (lf 103916399648923) (lf 119311441764553) (lf 132507057660081)) (node (lf 12684894365) (lf 11806208974138999439392) (lf 9298167940976811278492) (lf 9482770506746634698944)) (node (lf 1026919682631073957) (lf 963883583378350274) (lf 15772442819) (lf 3539297)) (node (lf 16040452267) (lf 16040714439) (lf 139104396091627) (lf 1474612))) (node (node (node (lf 47830836387863) (lf 125359358771296) (lf 47830836387863) (lf 47830836387863)) (lf 35738221977645) (lf 8265118743802991411352) (lf 17248755897)) (node (lf 12819095707) (lf 9445602264933595545760) (lf 123710025162959) (lf 3211543)) (node (lf 101716168335525) (lf 119311039013061) (lf 1612349146718330950) (lf 3252619)) (node (lf 132503030833321) (lf 1080987069898653896) (lf 9298240007368016167084) (lf 1736788)))) (node (node (node (node (lf 110512261243017) (lf 109964048269376) (lf 110512261243017) (lf 110512261243017)) (lf 103915996881045) (lf 990910679573217476) (lf 140203907735783)) (node (node (lf 7969714099905612644488) (lf 139654889193596) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9298023808194401697964) (lf 53332555817045) (lf 210015244632126)) (node (lf 1008911880453079192) (lf 117111747289283) (lf 12986944728738600452128) (lf 3473729)) (node (lf 129205167022243) (lf 129207314800843) (lf 57731139051561) (lf 102264782405656))) (node (node (node (lf 1234000593027235859) (lf 126457259802696) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 12953526425) (lf 1777753) (lf 9372026984762097385646)) (node (lf 120409073868947) (lf 140200551866543) (lf 139103053766861) (lf 141304359002305)) (node (lf 125905424130211) (lf 56630687948871) (lf 8302034753247350751392) (lf 3490135)) (node (lf 15906349229) (lf 8707854109071898132676) (lf 1062978719843958954) (lf 105564391079976))) (node (node (node (lf 117110136283283) (lf 125358687682646) (lf 117110136283283) (lf 117110136283283)) (lf 105015911211163) (lf 15101272279) (lf 1153054011731607728)) (node (lf 14832607389) (lf 106115691389105) (lf 69825498701915) (lf 3219847)) (node (lf 96218610196643) (lf 1035945575865442498) (lf 13134568226422339960868) (lf 3424615)) (node (lf 8781505959783715651750) (lf 53331750395977) (lf 130307900350669) (lf 117659824472116))) (node (node (node (lf 118208171548823) (lf 138553498501216) (lf 118208171548823) (lf 118208171548823)) (lf 106115557187757) (lf 1558297154224209946) (lf 1769656)) (node (lf 14966841503) (lf 1597507) (lf 140202699612375) (lf 3490073)) (node (lf 792726454291169416) (lf 7969930299079227113608) (lf 131407143526567) (lf 3375485)) (node (lf 1080961229026328744) (lf 14295916691) (lf 9298240007367613317292) (lf 1867876)))) (node (node (node (node (lf 147339658756124) (lf 123158187999296) (lf 147339658756124) (lf 147339658756124)) (lf 846776247694688404) (lf 990910679573102740) (lf 140203907735727)) (node (lf 1269787) (lf 35738356244527) (lf 53332555767885) (lf 1720444884026638398)) (node (lf 11208532131) (lf 125907840344261) (lf 141302345490653) (lf 3227975)) (node (lf 1417261) (lf 7315529805) (lf 1630363545496281162) (lf 117657945423896))) (node (node (node (lf 14161191059) (lf 139651399532616) (lf 14161191059) (lf 14161191059)) (lf 34638710399003) (lf 53332287348809) (lf 13577312605488510992464)) (node (lf 1286173) (lf 1144019871287689374) (lf 123709890928797) (lf 17249050865)) (node (lf 99517413531813) (lf 127007083520195) (lf 9445746396616225063072) (lf 3490139)) (node (lf 3154468903) (lf 14027448523) (lf 68727060930667) (lf 119858042454056))) (node (node (node (lf 117110136348821) (lf 138552827412566) (lf 117110136348821) (lf 117110136348821)) (lf 855787295844155546) (lf 15101272277) (lf 1728691)) (node (lf 2080595991) (lf 141300197744817) (lf 69825364451415) (lf 3547567)) (node (lf 95668787273890) (lf 99135754527523827993837576) (lf 130307497435301) (lf 3391851)) (node (lf 62126769446957) (lf 123709085573325) (lf 139104396091621) (lf 126455917625396))) (node (node (node (lf 117658348617879) (lf 131956697071716) (lf 117658348617879) (lf 117658348617879)) (lf 103916399665309) (lf 121510733439131) (lf 141304224653533)) (node (lf 53330676293663) (lf 14161584323) (lf 140202699579599) (lf 3424553)) (node (lf 1400875) (lf 972891882211803272) (lf 130857387704486) (lf 3473789)) (node (lf 12148170915) (lf 14698569923) (lf 69826572574823) (lf 2064508)))) (node (node (node (node (lf 13691617436) (lf 131954281152576) (lf 13691617436) (lf 13691617436)) (lf 35737953542169) (lf 122610110881991) (lf 140203773485263)) (node (lf 10404224882845128286226) (lf 69823350956063) (lf 68725987057693) (lf 140203773386943)) (node (lf 11476983971) (lf 1026932878649893058) (lf 123710025113761) (lf 3490121)) (node (lf 11611234469) (lf 14832738507) (lf 131407546245323) (lf 126454038577176))) (node (node (node (lf 14161240211) (lf 125358553464916) (lf 14161240211) (lf 14161240211)) (lf 1414164371814563866) (lf 53332287332377) (lf 13577312604388730732592)) (node (lf 10537361557) (lf 35738356162593) (lf 139103053717661) (lf 141304224686273)) (node (lf 810742502202319010) (lf 118211393151171) (lf 15369789603) (lf 3440993)) (node (lf 12819243183) (lf 13893198023) (lf 68727060930661) (lf 128654135607336))) (node (node (node (lf 954862087519248530) (lf 126458467762266) (lf 954862087519248530) (lf 954862087519248530)) (lf 35738222026805) (lf 14564368537) (lf 1024053)) (node (lf 10805829783) (lf 141300197728441) (lf 123710025195735) (lf 3293453)) (node (lf 1384489) (lf 119310502125765) (lf 1062975421309026468) (lf 3457393)) (node (lf 106114751783081) (lf 1008921229322191048) (lf 139104396091565) (lf 139650057355316))) (node (node (node (lf 84628054252200188107194376) (lf 131956831289446) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 106115557138605) (lf 122610245001371) (lf 140754468831452)) (node (lf 123705863954589) (lf 15235342531) (lf 9371954918371161194654) (lf 3211569)) (node (lf 102816082665643) (lf 58829979607107) (lf 62129454243941) (lf 3408255)) (node (lf 837768498751226002) (lf 12544200349672429617172) (lf 69826438324327) (lf 116560715481146))))) (node (node (node (node (node (lf 1597603) (lf 126456320278586) (lf 1597603) (lf 1597603)) (lf 103916265447589) (lf 121510599237781) (lf 140203907735787)) (node (node (lf 119309428007061) (lf 139653681234026) (lf 119309428007061) (lf 119309428007061)) (lf 139100905971885) (lf 990912328639266970) (lf 2089087)) (node (lf 864779649745649816) (lf 55531042054213) (lf 53332555800657) (lf 3522875)) (node (lf 102816082649251) (lf 129206375243971) (lf 57731273269289) (lf 92369177608216))) (node (node (node (lf 13825851550) (lf 119860189937736) (lf 13825851550) (lf 13825851550)) (lf 12416622761) (lf 972895731106496662) (lf 9372026984762366017710)) (node (lf 102815008776339) (lf 140200686117051) (lf 121510733455565) (lf 17249067261)) (node (lf 8338730055520019054755) (lf 56630151028807) (lf 141302345474209) (lf 3408215)) (node (lf 15906250925) (lf 14832738501) (lf 1071986469458690250) (lf 98967321215016))) (node (node (node (lf 117108257235091) (lf 139652204838996) (lf 117108257235091) (lf 117108257235091)) (lf 103916399583387) (lf 14564384981) (lf 1153054011731837136)) (node (lf 14832378013) (lf 106115691421881) (lf 9298167940976408625308) (lf 3162371)) (node (lf 1368103) (lf 1035941177416278210) (lf 15772442787) (lf 3424613)) (node (lf 12819226791) (lf 16040845519) (lf 132507057873101) (lf 105565196386356))) (node (node (node (lf 47830836371475) (lf 126458870415456) (lf 47830836371475) (lf 47830836371475)) (lf 35738221977629) (lf 51133398212635) (lf 2097368)) (node (lf 14966579355) (lf 9445602264933595480224) (lf 123710025162911) (lf 3375385)) (node (lf 101716168335497) (lf 119310502109321) (lf 1612349146718330918) (lf 3449251)) (node (lf 132504104607917) (lf 14430150867) (lf 8855504637150434525356) (lf 1753174)))) (node (node (node (node (lf 11275534473) (lf 116561118134336) (lf 11275534473) (lf 11275534473)) (lf 846777897163571364) (lf 990910679573217428) (lf 132507192058063)) (node (lf 7969822186296669536392) (lf 9298023808194401697948) (lf 53332555817037) (lf 210015244501054)) (node (lf 1008911880453062808) (lf 125907840311491) (lf 12986944728738332016672) (lf 3506497)) (node (lf 837765199746654370) (lf 129207314768067) (lf 62129453998121) (lf 105563317338136))) (node (node (node (lf 10134659219) (lf 128656283091016) (lf 10134659219) (lf 10134659219)) (lf 12416524441) (lf 53332287348821) (lf 9372022478413690945710)) (node (lf 837756402579759250) (lf 140200551866527) (lf 139103053766813) (lf 17249067249)) (node (lf 99517413499043) (lf 12027736546106405347394) (lf 9445746397716005191840) (lf 3539287)) (node (lf 8707709976289488486564) (lf 1695823) (lf 1071985919098699946) (lf 109962437656616))) (node (node (node (lf 99516339658901) (lf 126458199326806) (lf 99516339658901) (lf 99516339658901)) (lf 102816351084699) (lf 14564384969) (lf 1153054011597390000)) (node (lf 8117414157133615939732) (lf 106115691389089) (lf 53332690001999) (lf 3449251)) (node (lf 127004935774371) (lf 1646665) (lf 130307497681093) (lf 3457383)) (node (lf 62125695688745) (lf 62127843418185) (lf 130307900350637) (lf 119858847760436))) (node (node (node (lf 118208171532435) (lf 139653010145376) (lf 118208171532435) (lf 118208171532435)) (lf 106115557187741) (lf 122610379350219) (lf 17181638840)) (node (lf 8191210140627843104918) (lf 5033746499) (lf 122610245099679) (lf 3522841)) (node (lf 828755251310133384) (lf 936859236700815496) (lf 127008828350631) (lf 3391869)) (node (lf 1080969475564880044) (lf 14698602707) (lf 1957999) (lf 1884262)))) (node (node (node (node (lf 1417373) (lf 125357211287616) (lf 1417373) (lf 1417373)) (lf 846777897163456660) (lf 1761367) (lf 140203773485287)) (node (lf 50031738724379) (lf 35738356244511) (lf 68725987057749) (lf 141304358887647)) (node (lf 11476967587) (lf 125908377215173) (lf 123710025212065) (lf 3375433)) (node (lf 7315267629) (lf 7315628109) (lf 1630363545496281130) (lf 119856968712216))) (node (node (node (lf 10403111059) (lf 117661971955796) (lf 10403111059) (lf 10403111059)) (lf 34638576050203) (lf 53332287348761) (lf 13577312605488510992432)) (node (lf 6241394717) (lf 1144019871287591070) (lf 139103322218701) (lf 17249050849)) (node (lf 125905692598437) (lf 118211393167559) (lf 15504023779) (lf 3318163)) (node (lf 7449600047) (lf 14027448519) (lf 62129722712141) (lf 123156577386536))) (node (node (node (lf 810733705035423890) (lf 139652339056726) (lf 810733705035423890) (lf 810733705035423890)) (lf 846779546229620890) (lf 123709622493337) (lf 15168323762)) (node (lf 4228112407) (lf 141300197744801) (lf 52232909938719) (lf 3383707)) (node (lf 126455112851618) (lf 99135754527527676485877768) (lf 129757741859012) (lf 3457387)) (node (lf 62126769446953) (lf 123709085573321) (lf 132507057823949) (lf 128654940913716))) (node (node (node (lf 117658348609682) (lf 138553766936676) (lf 117658348609682) (lf 117658348609682)) (lf 139100906021045) (lf 121510733373595) (lf 141304224653501)) (node (lf 53328528777241) (lf 15235326147) (lf 140202699579551) (lf 3457321)) (node (lf 58827831877675) (lf 1663051) (lf 127008761233574) (lf 3506557)) (node (lf 12148170899) (lf 14698569875) (lf 62129856897103) (lf 2080894)))) (node (node (node (node (lf 148439304618014) (lf 138551351017536) (lf 148439304618014) (lf 148439304618014)) (lf 35737953443865) (lf 122610110881943) (lf 140203773485231)) (node (lf 120407194837147) (lf 69823216705583) (lf 123709890978005) (lf 140754603065566)) (node (lf 12013854883) (lf 1026937276696404162) (lf 141302345490593) (lf 3539273)) (node (lf 12684992683) (lf 15906480331) (lf 131407546245291) (lf 128653061865496))) (node (node (node (lf 7748434236364146507923) (lf 126458065109076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 105016045559987) (lf 48933972287513) (lf 141303419363565)) (node (lf 12684861595) (lf 11806208975238779568176) (lf 9298167940976811344076) (lf 17248952545)) (node (lf 1026915284316102818) (lf 127007486173379) (lf 15772475619) (lf 3473761)) (node (lf 16040468655) (lf 14966972619) (lf 62129722662989) (lf 131952670539816))) (node (node (node (lf 954862087519273109) (lf 128657491050586) (lf 954862087519273109) (lf 954862087519273109)) (lf 35738222026797) (lf 15101272265) (lf 827477)) (node (lf 12819112095) (lf 141300197728433) (lf 123710025195727) (lf 3162383)) (node (lf 89464347826474012186542088) (lf 110514274869385) (lf 129757741613220) (lf 3482023)) (node (lf 132503030849705) (lf 1080978823360118984) (lf 139104127590605) (lf 1523770))) (node (node (node (lf 101715094462613) (lf 138553901154406) (lf 101715094462613) (lf 101715094462613)) (lf 106115557138589) (lf 120410684874907) (lf 140754468831420)) (node (lf 123705863954585) (lf 14161633475) (lf 9371954918371161129118) (lf 3359035)) (node (lf 129204361732267) (lf 12175328513094859710530) (lf 57731273498697) (lf 3441023)) (node (lf 101716973740197) (lf 119311307530437) (lf 61030076833839) (lf 117660227125306))))))
set_option maxRecDepth 524288 in
private def p1672692 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24ea4f5c1fb13d528e627686a4946f0fbc32b4a3581b602ec0844101820202ac077477b8c6a1d263bd874892670c542ab48a784b2094405f88a68bcb176449945e38bc6006c2f249b7807a26da519c58b134928c63468a2f85321f82516c019002e179a515c3e909521a044c08a29890206b405f88cb00390ad607480ed11c10ace15a802105651b2e365868c944f0d141db83c50c95289625e84bb0039288e25b84b90039133e267850f07621062510c01900360a2a50fc3d30be2160c2da8634943b084c10780c900b1286e1d283dc94331fb450bc65f0fc9285620e87230af1284e30a8a11855a1a82507c4f709ea009a506c6af0ccd282e27b8026941302fc00e4a078cc6198441e49f987ce27e2502c667088e1f9a501c0e908550bfe241848505fe0e4a3b4c0bf090d1b7e3b486de94030bcc1c949ff88b2209a4fec0c9123527ee33087ec93f3111c20749f78d4e1a7a4fac1d70c791d9e105855a8e8f1d9c3a346e98ece1ba2365c6cb0f0127ce359866a93e31b0433349ef846219b22d2c5a509111c663b38718939b11144e646cb8d9615924ccc005006e26624f6c03b015d27ae01b825293d31aa4306869e93cf10642b286cb0e5527960fe865693c7277438649e18afa24ac4d4868e935710d44d549df93521a2a4eec75f0eb90d4e1e9835293b707dc32b49d987ce108a4ebc5370272156a4eac2990d19274e2fa8329128f251c34549d18006001c1fc49cf923e142a3a0c7430e8127361f3876a939700140568998939319541c7889f049e12224e3c50b138b1c9439c47798ef21dee3bd8758938718b42d349c183e6094a4dfc5f10ac926f604a846a8da71b4c3a049bb8bde1a824dcc04d042926de4d38656936b0cec22783729367113c33649b1887a26be07d850a935b10ec4d5c3d30a1126a63bf874d8ece1d32369c98f0da61d824d3c003000a15220b0c1d702c126960eb8636934717cc34549a187ee02ba4cfc25b0d05267611386689337128c340493981f624e24ccc3930911265e354867e8e231e1416086d58daa1c424cac5fd0ac9264e268868a93230f4c31a498f87a618f24c6c5fd0acd262e24583050825262635a86688dc31b8400f498786520f4c31a889b8eb21b663bd889a8d931b6400a46c78d921b1a4c2c3290831244e1f78912930705dc0bd846b08d2025c04d837d06f22272348c2990d211c863b48720851f0bcc1cd8320851b0a3c00b828c93030fa4241497f8d0219fc25e891a925b0f6c496497d807201c247fc28511fd25ee1d283a10aad25e630881530ae925de465839092eb1a7c35182ab11a5254e1a1895292e70e9c18d49718aee18440aa496f874e0c824afc95f12da1ebc2c5882a92db163c2c487b892d71844326495f92be21d24b2c2830bbe17844b249698a6e156a4b3c2830bba176c4b2c8b1003a258e1428680850719f433f82831161258642b8447108d257e418858d0f7d25764ae882d0b1a1eea4aec57f0b021eba458c4af1161256e1e083b50c99256619c857291ab184446a4957837e191a4aac1ab00391c6e3af871a92a7183c2b94951835200724a7c2290cd5253611486689297181c468494989a224a44a3c8ed08311ca63b387288e4b1dec392494583ae058a4a1c3d5075924f61448287127925061948564927f14e432b493d8bb6007249dc1f304d6083a49cc3d30a1d1b3e3a4877b0e2d0ff636783fc926f0bc41a34935815a0962499c5d7003924c614086808df71b5437d46f58ece1bd2497c3170aad24b62eb864e9237176c48d492b8bea1592494c4d10d1d249e27a89258c421a7a491c33b0ae52486345891f91f21ce2391c1c7004d1b3e39185110d9e1cf248ec2230cd5246e2ee801c8ddb1d0c3764919871e121a48bc27704a52456106855c8def0c6400e46d18da21bda489c4eb12230e34244490f8bc20072486c22b0cd11dbe3b8876e92171b0c3334909888e19b2483c6b10ccd241611186689207113c3334901871e122247fc283003923f635c866a91f7089c33648f98ef61de247bc653041d1bfe276842a864f0c9c2b246d78dae1bfa47ac6ad0cf923ce19d88ea8df31be438ec6d30e3923c62e5867e91df116433348ed8e521d9c3bf476584461b0433447158eca1c52475c3e7088a109a474c6bf0ccd239e19d844f0aee194421348e5874e0072471c6b108c219aa13ec27d0039232e1ce88ca91c30f9c223842491bf156c2ac83a90bb2007246ec55b0ab20ea418d48d3878a234a46dc623078a009a46cc18d0b5d235e2d9859691ab183c01347538ef61d4a469c1cb004d2346357869e919f051c09348cd873e121a465c39f0cf923260558026918f05f412a48c5855e0ab4013474f8a7a195a365c75f0e9d0006365800091870abc27b86a4821f043c07748c184a603b424148bf815a120a45ec3bf004d22ee27988b989e2009a45bc53f0cad22d61fb88b387ea0022458c4ad003922be13d8898915b09ec13c801c915707e4454c1fb0011229e2d485af035a22961cf801c9147029444c48a187120072370c6e10db70054366c6cd0db51b1e3638000913f15141c785ac913b000400a86c70ed21b6244dc7490ac922662e985d100391dae19d842286630cc41c583028d97007c365876b0dc1225e370801e912b0fc41f980089127053c2bb489186221042447c0bd0039) (q (ReplayFast.packedGroup 6 0xa9c35986a297170efc2434b8981ca0ac2070c0e10215272e2688a8a8ed706ac4e5444388861daa5c3c5cf0b9a00725c2c229065b014c108432b85f60edc1a6400186560cb40004b83850e0a2400e48e58cfe19f4143828911c92e0633f8b7f8cfa1564066895096fb0ea433e4b7b8ed212a4340867d04f209ec5bcc3a900392dde052848696eb0bc41a64b7384a6067c12c4b719382095c0e18a5496df04e42ac4b6d8d221de45194b6b81c2041a5b4c0c900392d9e1ce801c95db14fc5764b6581c601c25b1c54116c3150c0044a938ca62a4a5afc427078624da5aec3c5126d251e18c85568bf717ec192894696b71adc3334b59835a0a2a225c3e9093e103a10dc21b08952d5e3a6894096ab1b0c5a9c45f0ccd2b6627384e5004d243e2ef890e8ed70f9c207449d8a6e248a225c29908962b0c347444b84ba2b621e6c44b0ed503ce1e9844115ca0f34287849d01e52d4610f80fb05852d3e179839b06392d365908412963f0a6458f4b4b87d212a42074b4987ce0fa45524b47862e10425a2c42d0cd92d0e231866c9683113c3b54abf84ba2afa59fc6b90fc12cf614c868e891f143c24780f381e61b8259dc3b707c12ce622c8b16966f27e4590898096472c8c2404b358b86155a599c55d16631cd42d64b2b89262caa597c2990b6f097453440b7886a0f4c4d580b70a1d0f3e1e785b70c692cb62a386569657025c2354b2980160d52593c0e7007d2c9659084869647039c2434b21817a00c402b46e98b961a0a150c6e90e790a7e150829f112d2c7e07d82c0893714dc49740d789221fa2069c0d701a601ea1e6c49b07992c762fa87f2963700ac20d4b19862e157a58bc31708192c56188840c95df12a433e868107d22bbc5144b13923619fa588c7d70be61f62587c6810cfe17844584b0d89a2106a585c86b0be621a2584c5390ab12c1e29b8abb06822372582c11d031d2c0e57d889905051146228833b084d2c062fa881895ff21d42f9887295fb206c2f9881c95f712bc4b14af988c6199a57bc44f06e92bd6005835895e714dc2ac45bf8b7e0f4431a4aef850a23fc46583a9090e2bbc2094a298d0219f451484829457226433f476989521a0433e81ad07d228ac3b485cb0bbe007405f80c9090e104c578c3bf14011da625486810cfa06b41f48a2b0ed2032400e88cb090e2bbe01885bc8ed306b41f484a9081e104c22c83a9063a0074179876895db18142b947078e0e1e12575c499092a1b6a574c45315552b9e116878a95cb0f4c220850895c719fc34084bd11312b861e985f30c692b7e220800b01f601ea247c48f079b0f342844add8ab6155c0d5813c95b725ec1ee4ad983ae0afa3a1c1d70e852b5e223866695ab1fa426687ea8e43172c3908ad3944a19f2568c099000125de44183d3105d1c862f085390cfe06a40cf855d0b5216b418883c112ed0dfe1bf87210d911c0e3818733130608e2567c305025225a2566c0cd09812b2e0aa8007022a2372564c419138a26aa563cac7107610c44144ac7885e10d44114ac591da1a2a561c6d50f092b0619489e6957f075c10d82be957b0f141a24abb8a6e15ca55cc1d7131d2ade2ea8556956b0fac188830295670a8414f86e0956310b4333489d81362272557c45d15552a9e55384bd0976226447f867e955b132c3f44aab845a19aa554c9830b2d2a9e33e8681050a2262552caa5154e216426a884a954f13342688848954b21bc42b84cb10c52a2e54587de82ff05fc2d54aa387720f0c1b94aa180120bf421348a7831a229a54fc3d107961b8254ec05504fe084254dc3190ab92a660e281c9024d2a5e0a9857a952b00941df8a938b5e1dc40c74a9181d601d2547c0fb0a192a361e1834c951728bc3474a898fe6268c3f845bd81ce02ba2ddc5bd110616ec43a4a8787a6002c1ab4a8580421402541c54709fb07d432b44f989fa008c27c4a8187d6151432b4a7f86120db253ec5410ae529ee0fa86570236083a53cc7a9043e1e2a2dec5b50b7a21ca53bc65d0f8929d620880cb081929ce0fb83ed0cad29be2538a6e94db000c0fb8a6c94e3169c3b885ec8e6b045c39a4a6f88de12ac3b8801c94db01341098211035204fa535c53907d20c44525c38f060524ae22c866c8ee3169c0d085ae8e8703ec10f82c48e6b067409e47318afa24aa396c1b914d51c4e3b887308e031dc438040d98e260362383c7130e0d1bbe38986ee805b1d0c01646f38e861cd2371c7430e59036637980d8805b1b8c01649cb8756007246cc54711b126de01d89b693330fdc4cc496787ee272a35ec6bd12cd245e0f9891692f3150c4bc48938a86224a51dc6b9149524ee111893a8443088451d4a0187362802535c19b03dd29a607d821d0581299e06684c714cb006c1484a638ef21a32530c6490776193a52fc38d0a7e18642d3475f85e215da3abc75f0ead29760a383230aed296e2d084868eab1dc43aa4a59862a157a52bc0e704a51b7e2e385c90039007e36f801e94ab06840c847378736157236ec11704a1005600a87370db9294e26a841894a319541294a4f8a52193a526c649074a19323aec75d0ebe1cfa37ec0c700391b3608182e683b3076400a86cd0df9292e138867e949300c405e805c948f047c08e8250948b1de431b4a43873e17a2520c5fd0d1528fe0c68250947b0ccc2134a3b8272) (ReplayFast.packedGroup 6 0x64213fc22b05c60b940f186fc84fb09fc13e4b7993f230140648b78914322842414cef87d22604450c481014a2282676c6510b5e1dc45824ceb8d82240a674c44713b12dae29a8b6b0a55339e22c8a0c97a719fc5e9867c93bf04b42ad498d8bfa277c4c64ce583ae2d42095c12b041d24f6340893d0cf92af62ba8abd0aed338e1f387e699c304cc2ae41898312009a66fc4fb0d49337631186a09537337414382891535337632a821519b21004487868299b7095c07280b099b3195402a821499af09bc136801c99ab1a0433e827b121d334e1bc86e09537194400e890f15351aee32888d90b5222bc0d6839f0bd912e635d84b899a3196432e87d29793095c12880e51791333e1288253030a029400e4ccd8c1e332e19c8578999312ac253801c998f132c4c2444987ce1124208432d80a60314063832d0caa103a662cb830cfe330e0d58214998328942f44cbf82722dbc2ad83a918251b2e2108a908a6717d42c186ca8a5f14bc29983a307bd32f61f98070997706b40d5821699730dbc1b58463001d32de13d82790482007445883890909190631f8640996b0f041f784890dfe1204659c0c118e932c6657842507ce0fcc02c4caf805e01c252bc0ed14ad32b6329857714fa32ae0e48154896312c425a801c995310d44c24ca7831a2f1a0c7c5ad0b4e07140c74ca580e603ba651c1c3031d328625684af170628aa5fdcbfb0cf92c0e35c8b028ed70c5c58b85570ab629d43b54751845619b2371c7510dc610d42688984993f08ac5d24b278ca619440758b26993b0ef417c839099370e2400e84a5013e120a64cc12d1531325e31186a498eb038c63a4c9581da03942414c93814a095a648c3370845323e309869e991b00341b64c8b81d200fa644c06b00da0024643c153004d32165b284249907113c6184c81889a108a63fc4df004d31f61ce839298f710bc265850898f303a41584c77802e131a63ac037015d272e35189cb0d3d0d4e2c4830708760d4a639c5650b0215f43df436386be0d8c1d64c71876a0e641f0428f851e122424080c1074e131a637c4f50c3a1a7a636c61f0d4131ae0e58628988b0dc41b983a10641272e07488d28c4f072401346258576272a1c0c5450701130e31280250c4d12fe25f80190985309e2f88c4487030e046134b07893a2c1a4a3c5d7128d2a561e38a949543194455049bf8b0626fa627c5fd0d192a5e2a18a969837151c60d4ab58a762ad2582c1c1160930c61de8c4e8a9f153c61842438246090a5e8c11717a12d9601b8b6492b325640134c6984e21a02633c00302662872632c1f90cad318e1f3865698c313444d14ae18b1e2b8262fc2f9090131764fc802f11c1316e08f815498b3045c09f4c5784ee1a0a37fc3ef0dfd3156356893098a701045d14c518c1a15d22c6c415081e0fac18e41638b1a002c10f80fb03ae0f4c287873d0e7e1bd438c89dd02c62bd42a5898e872f11743364199832e06641624395872e0e542884b0d885e2c32531c5f314c628ca627c2f9068d31362e2867c97cb13544c241d183a22f92625c3f50cad136e03284db083522fe1fb88be928b163c005821f128931261c78480988f0bd432b4c458b063022621c2fd068d310617e834c987f02b412b4087810e017a61ec66502e130ee231845900bd30e627f8424986f160c4c84c35815a121a619c2f7063930c617b8be0985f291c0aa43258e4a0c92616c093012200bc03b4c2b80a6103a614c37316ea0dd2613c5cd061e169c1e28302984b098c3ef4c2384ee07cc1284c218b66165260fc1d70fe21fdc2f882990d1a1e1436a82be983b032c4b9800500b1306e0c685ac9827084c10780c9182530660f9820f182f09cc13a801c982b07d429e8213041e15642ad80c90752304e0d6801c98231c9420c4c0f844e08a40074c0d88ca003c1b74c0b8cc61f1215cc1cb0572008c3154c0988722b02602c3e71809301e29e855c980b111c2064c038756033400e4c0183e60cb225ccbfd0972288c48d8bff84f219fa5fec6810cfa09ec48d4bfb91320a243404bf78d5a249c5fb802709ee2fe615586a297ef1ab45fac62305521a825f9c6b312192fc629d853d00112fbe4e688f301d601c25f6c1f5178b07dc0044b8b809a0154058449587d22e2c4c043d187a212545e24beb81f21264285432b86ea0cac1b84be9806a016a5f3c0c900ad2f960ea86e097c70334060825497c30ea418e4bdf89aa1a2a5eec45b01192f6e35c8aa697b30e6c1c84243833e090a5ebc1a503dd2f5605f80ae97a70a1c5124bd1833a063a5e7c281018e1a025e6c0c305cd2f2e0638108979303040584bc784220854113813e978b13442844bc3820e14c25e0c53f0c362e625dfc6170d412ef626a89a28c8319042984bbb8d6e2d4a06cc099052e03625dcc4d508352ede22a86b10cd52ed626a868e97671ae43344bb189020f1c2d34baf8c3a13c43524bad84ee08525d5c1d717530f4c31d4ba783960ada26cc18b055a0962192c4d9064a10625d2c6c10cdd2e8e1f48412859f0b3c2974ba18d5a25d25cfc6ab0d3d267e2d8899e8487090c0c745fb89b217ea5cec4e10d452e6e26589aa9733062c2d44b9781da039c12a491d8d8624725cac16f02e606ec0f74b9388a62e46117866a937f0ca44df408f8126023c06e810a971f0dc459d8374971b))) (q (ReplayFast.packedGroup 6 0x391627584ef004d390e1e3862a9b07360c40d4e3f83e609ac1118e3e9c831fb432c87f49c7f09440dc82e29c7b19843eb4433886210cc3c84e3b85ce07840134de9982e09425d8c3f516462ec46f44d85801209b451f4b119622361271cc87b110e20bc42888691b9a38de371894094271abc50948a99152195a71ac8a9127d38ce45582529c6316b41278656947f07e451f4247890e091c2d64e2983f238a2717cdcd0d15357e0558258948b268c2f98a44990f07e42a18c871abd38b60c08126829b1954328814c9c5737b43f34e29831a0962713c1f30cad389669d8008829b009c0a68d5e9c4704a42a64e218156138c2424daf9b1a37346d7868d0cb61dfc3a68daa9c3f1f9470ec65b0fe9357e6af80269c3713cc0134e199836002270bc5a71bca18b2542c025150938561f48dd5081d384e32c88049c231fcc3d48abf0fc1226e32e87c90fb21f543e887d71136287a707c88d0cba1f72706c3e91baa347450080231aa1382e3e28e098cba1fd24e1cde51762270a6c7cd8f151135b630f8026958f2b1c4128d6d106d381e10a820f045201624f6c655090e2c8c4f64b9d8d622e72580cb3d16021a2a6e8c8671006374440a4e0587860d1a701c65d0fa9380601b80089bff1c743b04dfd900e0a6440c4dfb81d6038c2424df989c637e42424b1d963a1a2a6fcc0db0a6137de028840e97630e345d847ff89a21ffa580cb01103937d605f89ec9be70e3426f84809be3120c24384f1140137be43389411051065e31d81970c6937b63f189850fdd37ae32a8a9911692f360648bcc9bd337940134de7804e2a5c0044de58b4e07142d64b1d963a1fba6f1c0210c59378605480089bbf04d41074ddd8cba1f4263fc4e318fd376e6bb84268307151c0c185ac9bb300746ebc04b00113756240848701ce35426e9cb4f063a0e9c2404dd18bfa27526e7c4a912dd37366e685f50be621ea6e6c87d0bfa220a6e5c4df079135ae1fa8dc51ad537266be8ce8847f0ab415381f1047e195a6e3c1c3037a06ba6e2c2ad117135ae6b584889b8706142d64dc1856e367e0768d9e9b7f22ac32b4dbd8ca6151c6d24d4789da351a6ccc1f31b3136ee6ac81850b5216b41c6862c84931fc42da87f2847f092411f81ae8a671f743ec87d50f9214cc3e64db988de169c1e3862c9b430fd46d04bc58cae2a0c5e24da1800a0e3c6d04db78d7225926dac6630fb936ce48f89ac9b63129400e4daf9046210c41b8847107e14ce19485329b5b032c06682149a9b35343ec4dab910a20cc42a887f137e22226d4c1cb0d3d369e53980089b4b00fc0044da38cb21fb26d0c0af0911367e01180e5140212226cec6b915d1366e5c189e4815f030407280ae9b33305c10a4d97861200226cac8bf0011364e05680089b2326a46274d79917e35e424043bf804e0efc61ac3f7186926e60fb89b89b1f1e044ee8d2d0fe93636446865b108d21166c688450cc61f6a6c6c65d0cb61f2a6c3c42b0846114c5b24b119b0e211a168cb110fb90b3e16882ce9b170e6c179831a9b13201c2fa88089b0f20d421888569b0b221c41a888b10ae220419485f113cd360e408880d103226fc40e4d8184ba08ea6bfc025056135f627580269af70fa432b4d7985e600226aecd07084d33466688d5c9aef00bc0044d75809a00226b9ca01090135c61788344844b08941084d6f91f21a3a6b6c43b109535ae12586569ad313c46b3c8b5090135460188d509acb21e432c888c9ac710741a24d5d93f61f6a2ddc5bb1aba21da6b0c1f9038e357e0c381269abb22142d988889ab71a3c3468d3d0bea34fa6acc1cb038616a2698cd3110ee197c4224d578daa33926aac7a919ca1e2a6a9c0ed01ca12126a8c0bd015d064e00b81929a9f1f543e687d10fba1f643e486e31a991d263a48a1e9a9b1f543e687d7137e1f226a5c11f0cad3526433880710321f542db879c9a8f0fbc2114d45804a008c15b4d4390e62134438882b06522652095c22702553506113820e9a7f219c268884e9a7b222c42984d110d534ee2a186569a6734cc42b4d399586339269ac853111621f44418d351a6f17f44f34d3590fa0ca44184d33906a222c4438881184e1e92698c6590cb620f23cccd310f321e4c21b883a8f3310bc21987989a63212c41b843d0f2934be45686829a5b1f8c3f987f10fde287c3f54d2b86ca0e8418d4d2983e62c82693c1f30b52171c36f8c93982e324a692c1c7056d348e25589f898930fd46244d218ca214dc21384250786310a68fc2870bba19fa5d6c1f3175934761f484951402121a68dc4a907d22c3c33e85cb121e02fc0648495090e28042094d198c2e1a9268bcbed0cad345632982129a2714dc09688dc9a2314dc2ba489d812e2272687c33b0af13436035803e9a1714dc4ac4c918a6e1daa142c285121d11162228c909a13104453a8056999718846654d0786820022682c64d0c8e069c0f54d03871e063a034c343004d00ae015806884c3098454f41a382e205bc0d181ee9a0318743524cff803a0c642064cfd8032030c1ef852c99f715040044cf997c2104a67bc1a303d933d61db834499e704cc1094c9b89c6326a286c9210a1933c608f811902d91bf61d586b90dfa0b9c17180c7045a00740d0825504a228d406d81fb094602c237ec3ab034e00740608be304a606e40fc81ed0b8a) (q (ReplayFast.packedGroup 6 0x3d4e29c85c30aae15647a8cd8b16613d3e29c85c30aae15646c5813b0266063a7a6c13311b93d2e6c58f499bca2f442d64f47845e19a23e5c83b106e203c42387cb0f260a645978ac312513d161148b429e8735fc3524b9f80463bbc35280e51b3e120c2448c77073a17a41c9894b8a76155a309c22f1685064e35786a30cd223443098615129626740ac8b9f0ca219541fb83f5001204cc46f8193024d2e7e0728d9f090612241ce83930a76195c0ff855a9557120c244839d07263c9c5cf45298d86118455542e98cc21f520f4c1e902e205cc08a815b0392071c326852905d13d0635986689e7f160c4154e6f87de113c01380e501d239bc2444f3d8cb2219279dc4530cd932162278c849e7300c405e80589e6f08bc3364f358cbe1fb2799c3ab0746193a798ca4901153cbe33188369e5b1a9c4fb867d0b3a12126f0cde10ca216b2795c7d30b661f5a794c9b71e4f00141fb8ef7091138e605f80c505fe12141da85308db31b643ac863a8fff373471c8f050efe2a2451887fe9bf32c3c7808b8295f7266c2518afb11fe232c1d28df9134132ee35b84a3133619f45c1839f074a37e476f474985061ae41118afb050224c4458894d035632ec3a4820e9e4b16cc3cf4d1f8d6a347c458893c8e9300cc02c452f8fb21f443e48d4d0e921f5a082c6c308c20414116852f004630b2791c3ef090612046188d869e4322242fa888c9bc7008c6f14f1f875617b20e6c1db03993c761118f1a9e0b3c143f344fd8a7a13f278dc6a30d3e35fc63549f3844627ca78ccdcd0be2221a78bc3e9093e11542064f158446319e0fa8c669e2701d401f4f1188be2472787c4471e0d02460828461012230b407482e49e1b0454004494986522522783c3ef1e0e1092785c0fb00f93c2600280709e0f108c6188cb29e0b1d344a087e29e070fa42548a28996b1a7c65a86a29e03177c256867c996b32d46354eff893e1202659c4811966122277ec8b108e6174c0c147538ea61d6236bc6d704753bee2f081310ab93be645886750276157277bc3c1072524565d18e79121e24543414ef590d203ec3cf4b9f800e14ec4f246ab8d56128c5cf8eef1dea0fdc4cd86a317aa3bdc6354ef5973e128c3558ef49def0f042424ef589020f0463586a29de728b43414d7f804635fa504c6e9090606a45044ef198161f92734c3c5078239a2777c023004218a2776c1ad04293bae5c3859d094a3baa6f0c48903063782775c09f090932d61e28cb4933300dc4cc8489073a120a774c19d113d3b9e09980089dcb0e343b84ee3900a098c40b4ee181be03a40484edf80320eac4d04edd855e3b6e0048e9987ee3a62677c39d091126064c08ba301ca3542629c30518a51aa61c68cee8c0f1aa43034e6d8dbe39b2735c4711cd53b6600283929daf31dc7324ed5855a3b4e45380089da3061476746078c0e1a7a2d2c651015a169461f4ecf8b52194c12c4e79802e39e2766c4ed0d3d292e1fa8a4a9d9701ac0044ec989520fa4340867d04ee2e0c1d4839f189f37545d147118e22313a763c899095e22bc3404ec5881e3aac5908d1c9d87061461f4ec1916219d40f182e285370a6c54f4ebf871e00226e8c0510895296e0528a5b19251ffe3ff8dd0844b1a0c112804f113132866508bfa9d7b0a9475dc2a3004d33be3b88cee9a1b0fa405681fb1a193ae60c681269d6f171c73a4eb583f2095a759c1c304a5268624089a1090927f60be825092ff12a44bf8c4d0cfa246c4fe80bf1a3a2e8a758c6df0c1605fa173ccd705460b9a757c9a71d5b07ec32b4eab87d21032754c8b108de11c4753c279030a370c32982569d4b335c6674d0d808e343209ac273026a07cc1074d03800e15146814e87814a36c474380c50a6139d61c48c1a991707ec73a8c8b004d3a8e64983890b593a862a2838f1cda2e6472f4e9f814a1222649c1f31926007274ec65108e6370a58fc21f163d3a6e1f780ad03f639d4489825909de062c01348a78a8e07e44534e9983f639d2677ccc919dd3a5e0f98c17199d3a565c186829497151452546038292180c2b34e9387120eb262cc19d18b1036e06d80bb8176041a748c04d17453a3e747813b11621ba2747c1a90b9614e40998b830712063a746c88310d225dc31a4e8b8046138c17f47578eae1e02744c04f042d2d367428cc9169939e61f480551cf13a1e45084850caa168412b4e8599922602741c393186939a618180089ad339a46b44c8f89e2323a740c0270717092c1c584889cff09e445848c983f209640e688c8987f07ec61f4e7d98ae04ec4584e7b98360634093838d0b5207243164e799992104a732c1f3015a399445f4e7787ea120c24080a5070a007273ac0ad117e2dcc1298489199236c4066839d098d0cc619880089c5b09b45238e2c9ce7195412c4e7197c6131a5ccc60b173136c62508db09cdf30c42154e6d871a18242d34e6b96e63322734c38b0011399e1c5802698ef006c63b4e6589120e7460b8e639382095c0e181909cc306a41484e5f87ea009c05584889cbb0f4c4124e5b945e1fda72cc65508ea2dca72bc83b07a6208a72acc1703e6381a729c3d91b9537a66cc81f3033a37a2728c6630fa1393e66b82549c9b20f433087ca940f281c3e5865f0fa50a0e35c82829c97196c3f24e49838a07042bd48c784f2231a723c7411355) (ReplayFast.packedGroup 6 0x69c3298b6e9bd7387435387c51bf23cd26f4ce1d1a3e176c5034c2d8a3e30b26f0c3290fc537460ef86489437193450d86489b9f0aa46364ba5845a118c5d24dc5804e0aa46dec6af0c2a1a826dac21d0f15176e35a85db0ccd3686002800703f9356e1d283e099e71a1c6ad4a638b66298a0b1c44102c5245667989148cf719ec51d4d9b8ba63a9a2bfc57f128132d62a28cb4990b18c46424bb1871e2ec25bcc89716f11c8668d872089d3185c358869f09c214fc27486a101da1c8c2bd8027038616bc6ac839f1939290e29d8a4294b7296c00e4c8b815a322a297c5610a5d252621a89489ad7005c7434d63855e35aa6a5c45516b5259625189649a93225c7604d2b83e6398a67ec1f91c591aee0c686ba8dfb032c67e467b8cf61bf2662c01b19890f4621783d096e307cc5b84d1389c63baa679cef91bf1331e1518e3e866322d419846038b02180a660c01b1bd132ee2058e0c996b19446de4cad800e344a650c007195931ee2468c7a8c4b08cc312445788ae37424c2c0171d6110c621889849933187c76a4c858ac23c625d8c54517610efe1df88be990736846244c1d81da3712095c1f502552de60d68b78888b0f9c2224c0d87563302601c53d19312f3e21a8cc685af0b5c5e74bd98a7a3bea586c4a91d552c263288dea95f70f0c6b14aab83ea33ca514c40b1839251e29b8946848b09146fa49a185e62f6244bc1ad180517e636d86c9112e17e436347ff8b962c22269c4d301ea142a2fcc5f90297052c2b347cb8cc61f22383c11903f91aae29c85cb0aae3d2c2ac40019c3e00047788a190b8b14e42e58e8f0ab100063e5800107de114c79d842508463c1c1148333066e39bc503436990e2197c41f40af853227543838d8080031fbc3e58ef11e8a1aac70f80af06d2000435c86b70f963bc43fb82290b8a268409c88310ffd268647b84811b16156c2af86530bbe304a47bc65107ea2372355ce1f06d202bc00086b90d6e1f2c77887f70fe608a435547cb8b8a1f2c47b4997884a320c21548f78fbe1f9c05783691c3e000435b86b91cb61fdc6ad877f0e521fcc3c286d50f3228642e28ef10d6e1ae43f087eb0f16339426887a91bda04e411388f70cee29645c148f7841e085c32a8f3909051f2e1f7848307de32147914607873e179a2e2ce1f00021adc35c8369015e22c433c86751de217141148f3b0c0e04ec47b85588c0f1fbc11487f70c0e1aae5a187ff0afa3cfa303c8430cbe21d22e2cef10002387c33a8679116212b435b83690b8a04ec2ac855f0ca2194c29d8d41041e085418d800f0cca3ce42448c7114020ef41b945c59de2000470f848b0d6e1ae41b480af0b8a0fbc3ef87f71b9a396c518877f0e9a1fcc3f289970f961aac21d843d0c0e1e6a4cbc65f10e11aae3e586ab0faf197c40b46ab94621e1436a87830e821dfc3a686ab0f151f2e32f88648d5703ec672851107a6181c3dc882b089e23ea303c7310646108c22787e28b8b122c35b86b90fee1f7c6e687990fce28c43c187410fd61344285878b01f61f82000ce1f000204462518cbb133619f40d68afb144238e41454001815e0da470f85c514521a041f7825b0cce10b43038db71bf222d40008af91a9e035633187e4800304443ef8e5b0f961aac7288db51b9a28c4268877f0efa1e1439487010daa2c3420c823b047235243c587f100c603540bc80008c0f387c51486670cd219f434081ad07ea0fbc1b48a2d0bce232c1d483a51342008c1a68607144208a41138c0c8c0f08b41158c0c8b8b02bc70f84ad095e22c450c8db7161e37e4487825b03522e042af853b0cd2199c4b98219089e118c3ef8e5b0f96198c72887d50f121f1c3ee8f690fad0ed653c87e086d3387c1da86b5189a128c4b28af90d6a31342e2867f1162347c2518965034a1924305864f03521af4334866704620da40b6815b1dfa151c6a543b59c3e1af468f86b5076a128c4cd867d1442246c06280bf0a620f6417f45db8d6a2c3c2ea89970cfa14ec45881a9034a157c695864e876b387c35a8607076a2be44b243b58d7a1ad433e8a290d02246c2ed83f5017e19a424282ff045e3bdc01283b51a09259625684af1162246c33f81a507b9181e70f86bd1a3e1ad430383ef120619a45148231095a12bc45881e512360f763278a6107b9181e70f86b50c0e2c3c2ea867d1162199c0d281a908ca193c1b2855e8c0f347c50340af9c3e1a9c3348607015e328478e40af9c3e1a9c4fb86a3039602bc58182b101ca3cb425684af116236845158899033e37842d18b81140d1aae79787cc815f387c35386670c0e32d433486a313ee1aac78d8c6b1dde2594141822b045a25d416383bb07823b7c00784650d020dbc79480af1b9e0fd424446079c3e1af468f86a713ee1a8c0e582b101ca181c3288a07132f3c042ea8b808c0f323c3038a2909122aac25684af1e520e4c48d80070602366c4cb4f6b844621127b2c6b30cce3d9c65a4e6f9eca32ca65ac69f196a1a8c637861f1cdd3da607d87109ecf1a7c3518c8f0c2a39ba7b2c99914020e4c5f88f629487155c5218302906320c42c385830f7d20c641885850f5d3d8e1cf8556982b04cc60a4f619e821fda7afc76510893d76360890c9eb711845c84f5988c219b27abc45f11f53d5609c8227182a05cc0b781df02b502ee29880bb0909)))) (q (q (ReplayFast.packedGroup 6 0xe8621e80fb0a1e18cc161437386e60dc41d083e0836317d43fe802710061fe40d88e7c931b010c0cb87cb0002132454587850daa26345c94dfd8c6a0f4c3f54b9390ce20646fe87bb19ca1e724c6c043032e00042648a8b0f0227742fa87e30fd62ea43f081d70f51247e1148f3a8f9705ac2298ef1093308a4336419782d6065c22781d991f63bc20cbc16b032e07640088d31036621120ecc6c51725065e021800109923e0c50c80110d5606cc0cb87ea8367089c6fa419782ba1fcc3fb87e515121e0c3a0878113ba37347cc878b087a126477a87cb0b060f4c1e78ba9131a247c0cb81b301f6076277acef510353e7e47d8a069cfb1eac3c6858503ae269467280fb087a126431d8199053a2a7a021c16b07de010c73e86c51f3e114c2278d8d1a623e947d381f309fa195c5f88ed70992363a418c83110fa1eec2c7882c9daf05ac1f78ed71e453e9e11886689f4b39f43628669044e21127d1c19104a93e865b28c7d891231f42414f9f9cfa3e7636286669deb21a477a89770a1d3e6e40b886510ea21cc3cd882b01f60f4c48f4f8b9ef6211a639c7f71b9a3ddc3bf87810e9a277463988191f1621ea7ccc6630fa93e5e1f7842518962d9403884890906008c63e4f9586e20bdc6224f9390d2220c417879f02c61ef27c8c95f10ca21d4439882b0f72268c3bc8baa9f1f21046c8cd91132926a64388873132a26a43464e7d8fca39f479a4f8d9f0a1fb27c4cf890fd93e2e43e87bb0b6628ca7c4c2291f093e1e33087dc9f0b19843e24f8382d63e061178f3a9eff22c4238867902fa095a795cf2b0fb13df63f687f10b661fca7bdc65f10f13de609b855e923f143c48f8a409eef1fbc52087f09cfb1f9473e8c0a9b731fc43f087f31b721ea27bac5570d060c3c4564f21895e22c44878f07826e1562625c3ef0846109417c88cd96ca1222021c16b07de010c0f98a83127e195c6258a5b00123a6c05685a5122613bc0138ba7031630fc60b8273071223342d540438086281a763c3ef084630c42404ea9837e05c2446c1ad052122267638c9887fb0fbc0fc81fb00120e3c1fe88990cea2dda1fecbb11d522722021c7e514ee3c1c362816b0a720fbc49f81fb03f20e0440f800910fe21b44468889071e3c844e1848b098e029424489130992010c70b8b1d15f23d1c2d8878110621f044ee89a480871f6c40f86670f4610b4227804301f620cc1e983fd060a107418149c38a72270c75b84869e0f0e0429c85cb115a3c1c3414e1d9df6370a6a0c2eb054a2f2a0b5cd4102d6323470e427f854e1acc1388c69095a09fc33d4e1d940e35063f2816b1b6e38721c0cd4107013ade0528b86870322d41c04e75845a2d0a6a0c5cd1ce9349e7438026907b04e46a0480f8d5e2672097c003095e22c40978e0682d705ac50c47b1901e20f442188471082298c3d8460b90ca21ac4348a630f6d18260f98547031a182c6938609004e02ac12b8eb7182d169605686510b4a3dc4244460b8c16062c6934f7398b204fc0d48c3e94b709dc52d8ec30011296e4588c570ba2296a7b8c389182d23362f68f1f11993dbe2798edc9edb175c4994f69916a04cc7a54885910a21fa79fc0191e7d22164448833137e22127a5c5590ab60ea472a8f3f802e17a2797c9bf10193ae629c81f302663ae2732c1f31cca02b45488d2b041200fa796c0170276237a794cc17003a02946954f1d83e6305c60c821102763ce46954a598bae29626dcc1d7148905ae778816b1cfa387a1c0c5390b9a0e246f28e17138636e41c08489015a386265fc227197d39ee29c81f30266063473d85cf0b9a324a73ec1f31bf209dc76a8f191e3a19d425788b11cfa381c1fb80ad187e245c0be8dc19b82157a78ec27718ae243c2ef85e1014a324c48b8b71030e0adc076802305fd3c6629c85cb1cfa1562783c8b1030a370c6dd8efb88ee09525d4c5831751284e50982af191e009a132c4d904c93be65b981909def0f4c77b4bfd92ca2ff277bc1d10c752a1e1948a869dbf176c422429b89e60abc3514265975e3b7a10ec21d01f6143c31982c505860994133829d05353bae31b89e305893b7e73780269dab1a9c760cb0f1d633c044564eab918a3a9e01384f30d45126624c80f781ee142a73fc77f0eb61cf42878693057a18ea4dfc5f107a626fc2c1877a993319f473f867e89b332640fd80ad09b13a1e01084f31cc63b72737c02109e602ac74c8e290012398e1c78e5e9933187c0c58c990a8a0e3c2d74e519c52002271fcc771e3d38e67058b138d6a2ff425684af115a2c4a625c545189538b601080ab090612241ce8a6718ee131c12b80cb191638341c98007032138361c7818d001132363a48d3096d71f7c3e28b6b1c3e1adc6fc4b6d88be19b25b5c7ef0f8a000427084c90fca390468f84a30d6e19f43408bfb0b6228b45c183a9074a1fdc6e687e71cb61a543bf87290fe610c472d87e10fda1f8c4f08b6d08be0c8c3d48c8d16d537d609c8c151bd305cc0b781bb02b52cd629c8b3482d737a40b54c6d98da009a6f4cde90e92387a6f5c2231e8137a64228db7140d05ae3f787df0fce1fac0b580d500021f946f48deb0f8a396c26487f30fee2c744a487850daa1f8c3f08f451aa92f5e022800882d703543f28de91bd61f1450c822700022a1409c8c1502b605ac5eb81ef041e) (q (ReplayFast.packedGroup 6 0x41f78ed5165a3c8c63b819703ba0a0c16a8d26850705ac09284ed00023b547918c7703ba09bc0c8828317e22e4c5338c3e85ab0fbc49f8baf0496244a0eeced509da0ab426c8e9904de2fc4141419782d60494276800107de2cb476a8f810c8600440cb81dd004a056c0d186651d9a0f041e288cc83bb13b401382ad14721a8c31381bf1879065e59680231d0e2e7a092c1251a6204940cb8042824b010c0b581251b6e0772092c043024a1af47af41258086049469881978e92281a092c125032e000426480431b6e0b520cbc16b00862c0c0cb81dd9ed626ca0cbc043160634c4092804302d6065c7ae87cb1ea5065e0b58043024a000458183ef0a72195c422819703ee2a0c11184eb0cda1074004838f1496385c187855504fa085c5148dd4832f088c79d412582d6065c27784eb024a07740218d31089e0fbc4d98b2d1cea263433381fb015a009c0f1c2dd145d065e0b58125089e078c02183ef0f26108c212822d174a01b419b83331332009c26180090546061c0fc825107de19ac32b82df02422322092c1dd1a6205ac021819703ba078c09284c905aa1b0457484ef09d60fbc59687650cd2199c20f80870012391429d82a303c22b7456d864d061e07141738a351c9d021e0fd80ad004e00fc51780c9010d0b566c78d8c824b010c16a86c103ba05ac7918c7703c60fbc57486331d5e211c00381f90cae04941a382a5054601c4013899708560edc24488d3014a131c1d58646868f1b04128825919ae225c6c383a3068e0f1432348478d822ba41f780091732195c42382a505463a02423c3ef00121b0433d8bcb00e2265c2158489067a091471d463382d61b045748f2307de19a448d82cd054a0a8c7998027098e256c74f42d583ba05ac7918c7703c6065c02183ef1a622cb413782830a7600240568e9909120a8c1ce819119ae30fa141c3ef165a195c0f9813d0ab109be1d585e883c705ac02181dd03c60a0c13784ef089e0fbc4118e7513190a0e22783ef0846109419b833310460fbc0048d771d360a8c645427190460022137c4ef09d63aec74d41e383ba39040b581dd07de2cb43198381127e07ec0f184ef09d6010c75d816b03ba0fbc5968633070224fc0fd81e309de13ac0218cd7004e062c0048255071e11c44e141e382d60fbc1418f2283bb065c021816b07de1ae45818db703622ba475782a5054607742278d7d1f2d07760b580430d722ba40cb81b1054a0fbc6db8b031d5e01c415181dd064635f421541dd80861af40cb883103620a4c58181dd107e3e3c42341dd80861af40cb883103620a4c6db8b031f16373432f89a8832f010c0b581e3032e0884698419782d6010c0f1822b07de26cc13884eb09de3d740cb8d310cda2cb4229841f083a00446f4813703ba00240fd80ad004e28bc01f826f00bd077672282a307de391452181dd061e05c466b801d0382029412a419782d6010c0f18e4102d60fbc4118043045626cc336819708a60e040088cd71bd204dc00e80a51c8a0a8c0c5825484e305ac02181e304e234c40b5822b13663c8c0f183ef121a19b459684530022246c15182d502b605c248dc16b07de2cb463b8e990cf601c44cb842b091200240528b9905e2131c3fec3ab0aad19ee01180210156002472f8191073a393a138c16b0086078c11589b31e4631dc1f7882304e219ec00887fc8cf705ac1f788230086078c115890d127e26cc36081fb1e460e04141c4c7014a3afc244427182d6010c1158f3a83c708ac35c828304e231a457488b11a92078c6a041b18d7219ec6344043808606c468f8e1e8f970fbc29c85c31e9e195c2ac844f03fe19b20d8c16b036200042758043108a1ad43e5890312ca0fbc340867d1442246c05f848707260014003830103fa28da3e5c16b0362000427784eb00861ad462688b108de261401341b1808606c40b5844f07de2c4c33687cb03e6195c52c8d30989707cc70380a5145d1b2e1f781f30cae208c00480ad0b4a13bc3658027007e08245174a59845207cc22783ef0a7213f429d8793001213ac27780ad004e28bc60b820714b12cb629e8c64945f3acc12b4497884a108c035833308772fc4632800883631fdc0218b13165a28bc0b581b10f960fbc0f986570fea125c62584c91eee1e0c3a0843b0bb5312e0b583ef1d5e07cc32b8b131e46190c63b8b990a92046c0928a1d192619941d583a317fb193c32381bf03d52e6618082fd1199125e3fa8b9309923ddc3c187410fc210ee3f587e50876125c28580fb0f152e4e29e8ed717e12cb60b58043162618cc7204a3d9ee216aa517c16b123e1f2e71c8042836306c40b587cb089e3e7a4c6c00900e228f23e5c0430f9606c469848cd87de361c244482383f22cb23fec1431bd11f2e35a8bfc8bb7196440b41b182d6010c2ed81b1089e23ec422479387de108c2128c4b066e3e820d8c16b00863e040088f55036110ee21d8823087a1e4221dc43b08821e4a321c3ef0846109461888cc8c670fbc29c8b350b86362c5cc8e311c8a12220d8cedf0085065e3348f8100220fbc29c8b350b8624fc6c58b9903f2169c0ad864302e1010e50c87f7032e1f2c007816b0086000427784eb09922a2c3c087830f0a27743a086d51de21fcc5c9898d089e26cc10c86670d8a17140d88a2f0fe21f943f08373064636442c287870fd6) (ReplayFast.packedGroup 6 0x79c6d8853105c219a2048c05d020e049404884b90d7e14a463f8e99044201cc080802707b2193432381e71b6217ac73b8383049d088663f82dd004e0f6411086468123049435f8529002207a47a9851707b6335c29186490122079c39a813d03f20942291c3db19ae17642f286451b62040c0528bcd019d02462af80910ab1145e326864703ce175c2f28db119ae040c05280cf0a6214d41728e8b00b632bc5f484df010d07a635f822b03d2327a219c1f31382094405280ad18b2381a1ccc95d0fd90bde0d58e54849f0d2472942219ad61b7a0f5c1eb0336069412841e59b6239da0edc17d1ce6120a0cbc3db0a423a2a083c12500ba041c25c8d30820f049402e86bf020e137c271819703b6009c11081e5174e06f40e1892d0c92176464941e583ca029479c85e5198200741ed8957125907960f989c104b2305c0dc892c83bf06f432641db824a077c02e41cd800e2b720cbc05d024a1afc7ad801103663bc2083c05d024a12e435f8197039a00941ec82b71d32076c0ef8107094212946d883471f4d076e1ec86bf1eb6041c2528db10bca079453041078a62036c0838483018a29420e6c12500ba065c0e681db03be093c01382f7094212946d88967068d0bde35f88bf05ee312c099813b073105f645f818702fa0e6673b800885ef305c13a83db1785093e0ef82218d7e3e9a0efc6bf08ed076e09281cd0d7e3d6c008802703be24b40ed84a5014a0bfa0edc1df0bca00746e881370c4e05b20e6c6bf166a170c6c58ea112e60c6c1ed852b08c202ea0cbc12509721afc01180210cce07340cb862f094a14842f28646839b2cd413d82dd1b1625cc6a9409185ee0c6a02ec12500ba03545b587c5191a049406a8b6b1b6e387a02ec12500ba137c27181cd0d86024428b84a11b62009c0ed82e6812304940e686c318d2390409281cd00ba132404885290865024609281cd0d860e0466b809103e624ec1118221198e04ec67b8211003a030c1754091824a0734361838119ae14e402e890d002602441278479071e36fa127c38119ae14e426f8c351386385c02d847b170e040c06740918d8608b404841cd824a07342518e41024a07342518db100ba1294250846f08e2138c26f84c90a460e6412781f3182e28bc01345238a7206145c385ac839b073450c447788c2199a21dc6b711110e6644088351116160c588424f87321fd20e6c12500ba138c264824f039a10ce3f28d331c5e1dfc39487e7086637b21ccc3991c5d093e09282d500ba138c2648461049e3cdc009883116221fd47bb8399129e08a461643998efe1d3421d42d58d6e3ac4340424f824a017427181cd839a24fc41189c303f63afa0e6c3f507ee11ec23c800911b22e9c714405d824a01740b58e4082af03fc452855680bb0b54092805d0d8605ac486801302ae128408288450446319c78e4157824a0174361890d002605ac0ab82a5054604140e688b51e2a21120e6c8bf165a1204733800882af22fc092805d0d86243416a84c302d607345f88156839b049445f8013020a01cc0808655116a0e6479c884504462aaa0abc8bf165a195c24184811af2055c05580a5049e3d8c00e8009039a399a16ac12502d63904092805d08ee148c1c6838105aa195475e8ea48a47312445f8e191d6e121223bc3810a7212946d88b87030a36ec6e184771c9d0d1e09d8e5485bf36c4450405d824a05ac720805d024a0d1c6d88523056e0b7c32888b50262358216fc125068e128416f805d0a460adc01289671b622cb4004853b0cae092c2448d8b01fd149e6e6868c8a4704941a38db102d63a6472c8b2d001214ec1eac65703e621121a3c12502d60b7c02e83470ca20f5414988b5056e358409987f71b9a1a343bf874d1b5610ee32e8d4c87ab0d1c1fa83490caa22fc16f84c300ba04940b580090732029423f843b04a206040c3801d004e0f546e5443b8ca210ec730888d0ab110ee09988f6873312145b982591b16061c08b8027180e0e0c2f44347965a35e445f80090a7603fc73b42df824a05ac29c82df094a36c45c38e9d1b8636ec596838f1db50b7e09282d502d60b7c45a42d5989222fc21d40ff8ab606ac2ab405d824a05ac720812502d6017407f834705aa02ac74c807301de148c71084831d16362c1c28655073e002412c8117180d0d1e092816b04f60b7c00483f703f624fa16fce7b10890b7613d80ab1d32394213dc0210046398a07fc12502d6017407f827b05ab0a4c6d7427b82d602ac74c8bf100e603bc07e827b0caa0fd412c8b73001236c400e81171c420e7c39b427b8906149c3334197815638842418e8b1b1619447b140ff8046008431680ab0702065c07e80df170e3b4400e405d8046049423080ff032e3cdc009827b1dc203a4114808d0dfa017445f84a112cd09ee092846101fe02ac0b58e9901de2fc413d865516e636c46fd852d07323a2a13dc4611e6e122432b8b2d1b1607cc56e41978046008431680ab0a720e041ef852d094a36c45c381851b763b3a0b5c6b70946266c64c8c6904f622b41d288cb0a6214ac7108461020d04960b583ef024a13b40008197089e351c21283370666272c35386af0506009c1568e9900122cb4698419782d604942768001171a065c3578f670ccd065e0cb8a188507008c46182af1cde3bba0eec0231c59065e0b5812509da))) (q (q (ReplayFast.packedGroup 6 0x32e21f1c02518ee0d1c1f1826f0ab2155c08a83a7032239c21f1c619114e2aec19f8008875b2d8c000436386c6000405d81b11d32051463b826f1a6215642ab843305e20e9c455800919ae1b721b1c145000202ec0d8826d1c7e1912136c1b10c8a17345c38ea5014a2f8c32a85a1091106c60d8817d8d7224320a2c0bb117e1f2c2ec81450dfa00240be8d3083b70d1c5238cd7075a0eec1db857282fb1bf445f8001068e148c7868a470876156c18a8cd6828b02ec3e588bf00021ff432a83f5111a002445085e302fa10cc28b85710c5606fc58481c503b6094423f826b19ae09b41b18145045605c20bec0bb0f96223445085e30ffa0fd445f83e3068a05f2450c0010ffa0fd445f888d01761f2c1858844911b1ff405d87cb117e000416e85ed11651ff645f800109021ff442388ab1c49211e17c84328ffb02ec45f8c491b0a22823e5c6b918d110ae0118343084610ac22980708e9331dc0048d0706060e742638be31c92064239bc65703f2341c6c346fd804a008c1fa8e6709011b363f387eb09a236e235ec7dd0cc221e2322c2dd1782009a219c5770ae60724315417d800222ac004831f0cae10cc31581db02fa2c24052847f04a20eb44a845ed914e186c01345eb8a7e1764256896716c5176600088bf16c5169619a8ca08af72c2c43745178aea054c08e8d5f004d10ce2bd8de7023a357a1edc4ad115a22c42578899030a387205dc0bb14310d4e1a9882e85c322644e4424f8aee189c2b94107868a224c00440bb800214dc05d83ef165a195c0fd80091a0e15dc2b988cd194205441e0838f0c5502ee000853701761b1474c8669020e008c01283470a460b8419c8af9049e256444981150c323d2c11842e18cd2199c232843b04523d1c5338c2e820f000405d86c50cd23a6429b843315f2041c11881f30cae0fd41858e9705c20c543fe430b8a6e3b9c7a542e19d2e0c542e6897b1d25041e05d86c500023a642198537133a0b8463b8a67061609bc2ac8557025a041a185ce99147e002419a830b14950b8674c80010a6e0b841cd80ab004e0f6c0a88b2d090215dc25cc2f900110b8674c82dd1892009c17080088867000433486670a6e11941148f47024a001c1fa8add0cae0c3c25c41258a6e0d1421988dc8177000429b8125004600941a3852301760ce468583bb0b4a145c65c88bf062a093c4568a468b4b14dc790814f1acd02ee01280bb0a2e10ea291c3c1077a15ca28bc4ad115a30ba21dc8bf09020fd478688f6868f15d41e28576824b000429b81250a2e0d1c78c843a868f14dc1a388b101fe39641858dbe868f0e6c052890f0aae0d1c341443b9112172c3ff843b0cf21cd477d85ac8a2f14dc790843b073602ac0528027121e0f6c2ab8b2d1af110ee2e586e90aae0d1e18a88ac824b000429b81250a2e10ec78c83468a2f000429b84ad1162396432b80ff09730c6c6b88ca0887714dc45f839b014a243c2ac85571eea35c4219cf0d0aed0e6e24282ff07363d8a1a3c5cb0ffe3d442ab4125800202ee29b8cad1e4222fc0048e770bc23dd2000c05d024a1ac45a9812500ba1384000816b1a62049402e84e100022e7435880bb142610ca05dc05d024a13840008b9d055e0ab45c686b10d3e10ec01383c1077602ec1c084a1094a36c41fb8346887708a44714433824a0174270800102d62e741578b8d0d621a7c4838461118a18741e083bb017636c41c0865507ea22d423a89730262060460382d504ad0e0624480ad04962fc432b4331877a0daa17bc01b09422282048c44d11d10176092805d09ba00040b58e4107de1374640844d165a024424b83331c6a1e4a048c3ef165a1374640844d1d8e30c46d88489015a00245f882f101fd0176092805d012203545b58f110f89024609280910d862d4c02e41df974e077c15b4091824a017422f88e9024a0cc40488e410d6e128c13b868081230cc421982f700ba049404883811e7e10ec60b85e9068e068461f443b824a0174198843305ee0e04250839f186a17621c0c1f30c8a194429e8bf11e8a2db40568e6504e604ec5178dc085ef049421d83810972145c60b85ed002e3b0c17b451789420e247108c35174e0adc46c81c3001215142d744b983e612e42a38545001202b42d284df09c6009c5d381c3147a28ba1c0c539070212e42e78db11926062c2d08e21056d12e66ac8dbb09723a8c15b8db107ee383471044338a2e0cc4291843304ee3902291c33100ba148c2f546458ab2155c099813b062a3ca2320c597110518ce40d87bd0c5f16144d245eb83e604947a28b6d0bb2000c1fb80ad16e639922ecc125012207cc5f88f690cad148e1c08e968a2f0cc40928f5700b912e66ac8dbb056e36c427188a087b7008401288b5025a0532198cf8d024a024470542e183f2300c45342d59e7e2232127c107066107a60fd8934820f0c2c004409189460b5202ec12500ba024406a8b6b02071d943e2409180ba041c3b2810700ba049425c8091054a0a8c66881250d7e009c1ec84df03ce040453085d90bca36c4081864083cf0f6426f864d03ce0b4c6d885308123017409284b9020e024466881e1024a1afc49682e70206179452786668123017409284b90122041c0f48cd0844338f443941e9824a1afc294801103d23d4c31783d909be04044968a6119ae1b342f241018d7e) (ReplayFast.packedGroup 6 0x24166824f0d6e128c17c899b048a121a136c105017600041ea865508f609b40c3802101da0964714811d0c5615d20c3c027030e0b6c12c42cd8a02341c12742c7915609ee77c8258837706fc0dd857483cf146428d866683b707040e28574832f389c705416b8a261454333410581760004080c3c3078e15ca06dcc5b0cad03160c88c3e8177000405d816b018a19442a085430a7e040435f80db020a04960ee8008820b002430781e71d31036e29f85430a821944092816b01b5040605d8001018a14fc29b85430a82194c32881010d86243409280010046079400480ad117e3dcc252896f1276065c009810500be3c4a080c001018a14fc3288101024b07745b14101817605ac00080c50a86150406dc023004a002415b8e98818b02ec00080c5024a1afc30783d90a46193432381a71b6214c4295848508c2040406d4125800202ec062812502d609ec16982d50d8607e40038001068e19a43338115023a117c47b831f0bc6076c16382cd035e095c6d880a505ba00720edc347022a148c67e8db103b50b761c1894285ab09ec0038003000202ec0628125004a008c0b58347022a0adc5238d3106160b542ac41e5868632020cbc3d70875049623a838d0c323b9445a8db10901031605d8001018a1afc092827b0006001c0fc8979004e02ac63e83ef0cd2199c22f8461032e041c1a28577023a095c12c82c701be08c429884a1182d049635f860515da049416f81e507de0b72092c1850b9216a2062c0bb0002049413d800705a60fbc06286c308660b76333845f0689031613d81f9024a000406282dd190e0084055862b04ae04742ba42dd83f2045408b857505c20942062c2d3000202ec1f7827b000e0494219834502d634c405d845f000e000c0b5800106160b542ac8557026239841ad8db1018a14b2169c4af04f702ec0b5826d916a0f520d8caff10f1049600080bb02d606c413682d31a6200040b5827b05b6037c1f7800700060494689845f183615642ab8473022a14b41ad857685a706340fc816b04f60b6c055825701be0fbc00388d90ae615d435d8473068a04544b4845f05930d6c296427b85ba17b2136c4af036302ec0b58001116a0bdc16f81b105b63a6432280090b9e0e3c013861b14e106c645a827b115102ee00081b1162602ec32885430a7e2d8c05688bf03ba122463b8025070610aa0eec0ad03ba22fa05dc001036202ec1c58003000e07e44bc826d0046183c4a9834712b215cc0a78115023a33d400982b700ee24ec360864d05a60b34164866f04ae3cc4232426d873a00040d8838b03f2001c58980bb05b60a94055826d07de16842ec83451a623db41cd8133098e032c6cc45d983f215dc08a811d04ae09d446f8d308b4338e40d842ff94ce0bfc1d6c01914c90e761c581b116261824422438b916a06c458983d4836300040d88025071619442a085430a7e002405688bf09120e741d684b998ee10ae2638191019a30fa1d6c1b10716194400085430a8200240568489117e0e7429f8025004602ec4568c3f14aa28ec15b438b83620e2c21583ad00020d1c08a893b108911d61c68474895f07e469d8000852317cc14844758c322362215c38b03f2195c1d687cb08ea07e425688b1115a0f8e0c08256871702ec1c581b0875b02ec6a281b0871722d40f58657071600220d8c0010362194429f83ad0bb202b40eeccef12cd06c605d81dd03f2001c0d8800105b60a94362826d07de199c1f182e1086615d41a2835d022a25a469843e380020b6c05581f9031a095c1f18d53112e16b21f1c389182e382a136ce271c59077605d8ebd036202ec00082db04da10cc45a80ab1c4e077424482f9115509b6055827b00120fdc13642db849e1c8c469857484db389c241848914ce0e741c784c70012032c0fd8a2f191506c600085eb017600040d881f91a7609b417085750e4602ac16d42e1839618aa16dc001017606c40fc8d3b04da0a4c08e8257115a12b41cd848506ee1fdc3f687f30fe217cc2d982918b2a1d5c346426d83f232dc77e818d0d06228c12b41b1836207ae1fb8eac836300241fa865706c6092c257848905c2211a05dc00101762c4c74c81eb07de2d8c4a9835304da06c20f5c0bb16263a640008b630522008c012860f068e25642b9833f076e00240fc814f023a291c12c80a503d61b0432682d90cd107ae0f58a270bca34c2148cb131d32000414886c104da07e44bc80270156094c334822d05b63292136c6c116263a64000826d00120fd41b18c770cf6093c013833503c2184450d429196263a6400081b1000e07e44bc8517004e18140558b7304a6096408b811d0aee0d141488019019a0bfa148c29107c608a4087c073021d0f8e5a18a1c83632c4c74c800104da00241fa836303620be472f84890c2202942ba84c703760eac1d1864a86c7120424180ab0972093a136ce990c8a1b7c00480a5116a24020d8cb1318ee00042bb85730012184431383f5032202ac713814594ce095205dc001017606c474c814507de10ac000814507de09b41a9c1f91a750a3e434888306a621ca136c001017606c40a28e99075a09b41b183ef051e1d2439b848286c70fbc74c80010c8a38fc2408c490b3a3b4a136c3ef03623a6459687371a0e120c1368432828b000405d81b11d320eb40a2836307c606c4698443b8672)) (q (ReplayFast.packedGroup 6 0x116453f42cf859e0b7c43f42cf8b761fd441882cf0fcd0b7e32c8870859f1f8c79e81c5930e220c4df87f2837f064c27881eb191e3c6a0c9c1bf032618a470d869e8327064c22e8a0c832706fc75581bf03d60fa40e28193101e3a9c166c2b10d3a03942448c7d000a001c18089e4832707ac0df81c5059a19a41188ea705621a740c942cd92fe39020e2c8d10d4213cc15841bf838a06fc67386151b7a06f450d42598ce6196477141c587d2127c78b84e11ae506fe0df86a11d9a07140de82ad07d20b3432b88ef04b207ac3b482df05950b3615682590ed20b3212cc76903d60b3c4d388ef0fea0964165c2cb05ab1fcc3f885f10fdd096600881b3058d06fe0e281be83d32dec58641c588ba199a0dfc8ef05aa17bc0e581bf038a07a435184ed06960fa432b82d10d4613b40f587f504b20b7c0f982c685bf0b443fa80111b460b760d98cf103f909661f482cb03e607e412c8009156a0c4423e846f08262f9c12a42d58bde072c0e281e9059a0b461f484a91d921a045bd8be708250b363fa8bf11b4507a635184ed03d21da416682cf94e60b3a166c7690d4613b44d388ef00220b440d982cc85a323bc0f587690d4613b4165c7df0fea1fcc3f885b50596098c53c82a68597206440a8f2f10210a9e41887f10b6a0a9c3ce87bb10ce20640eb80fb1dd50a9e3f888310fd63c143ad8a1f0fc507ae35981eb054e0aa62788924854f1acc0f58bf504ff078c01341eb84fe0a9c0f586b3055213c45c6869f1eca187416542cf8cce1164166c2c70fe90aa613f82a703d6078c35980270552373c35184ed059723bc3fa8905058f380c32e852e84ff1acc13f8aee854f127c22a84e1173a0b3c5db429b89e22442147c77b128109d621b8585150d09663fa87ed05d2198429741eb83c61acc6478dc483c71acc2798bf8830f0d14127414591ba2b7409e801b0635044635b8110820b148c17c824e818b186c2d740698002017c034802309e60abc055829b171a34645ce86a71d320314003854303f234ec129825907de0bfc08e8275021e3d141a28576818b02ac15784f30042008c7b7827b07ea07cc24182ff18ee3e8a034c06900be000435982a7171a337445c408b903e1f04419886d02c61e8a03bc007004e0d143118a9680d3017c06284f1000201dc0348027055a33740f486a703b614dc69840778a8607e401388c50c46145a034c05f018a13c400080690d4e009c1568cdc80d301a402f80c509da078c03b84f10002009c31182ad116a002453e86a10a820be42ba81db1c4e05440098145011604120a2c145090d022e0528a49030e038404541e380be03142788001004e07863118009066a29f2062c06900be00040ef80c50002017c0ef800307ee02b445f8027091218841c6838313ee12e20efc2ad192d031600080c50a86017c0138621068e148c3528959022a077c47b838083bf009c000805f0c4206e64fb8d30832f20343d78d570f21022e332808a830f0294524810b0119041623289ee818b017c0008b630177002404382db192e009a043c621067e15ca034c05f173a000427086b1124a231202fc001017604142a085430a7e017c05580ed032d017e000805f020a150c32880bb00d203143608f5d0eca19a4333822d16c6061c275841f010d061e2808a8508ca055466640c580d2017c5898001020a14fc2a185410ca6194405d8b63015a09b40128611150a28bc06281870af21c8c0f541878842107401f82090cd903161d68a671d0501a6000805f01761afc034818718fd01a600080bb00be079c35f84df03be01a401381e9037225aa034c00116c6041202fc05f0002041429f85430a82194c05d80c509d60784004841d00d202b433381e30cd90316147805f0002041429f85430a82194c05d8501150a00241e183c7015a0efc2bc827b02aa08ac4868bb3059631dc062428f820a02ec26f805f0d86137400085430a82194429486690cce241403a8087001105ae4658c3480bf000408285370a7e150c2a086530ca202ec264816b058e0c8c1e18009004e1404056833b08421074517803f0cce19b410480c90d8a3dfc02f8c35045e0ddc166817503d20a4c3d886bd05a22a243bf8719051e1df43aa87d70b2a3e443308f2a859b0b34168c2d105a719840d842cd9c9a3dec544877f0efa1c643aa859b051d0b1e00081050a7e150c2a08653017607840128009015a09b615b827a82d70004082853f0a86150405d84dd09be05ac1a281e183c21c8c170857883c307840138579001207ae0e081e883c3390c0e281e9001105ae00080bb020a079c0b584df0a7e150c2a0865308be199c33686b70012009c0568c35145e2bc41c98375181e0eb20cbc021058d061e30881e112d6293428e82e6820b02ec0008105162604040c3800703f225e401384ef015603b452b8259023a15dc1a28845182e3db46984187820a2c4c45a8196820b02ec000810503d607e469d847b030e00840768e290c56145a0f5c1eb116609b40f5810501760b3405580ed00120b4c1ed891885a709b405d8105059a13bc271800103d6002401084c90c5610cc2ba8323066a0be40aa8ac716463c8424584ad115a2e5c0ba82d310ae21bc4458ac910690b4e5638a890fda1dfc3be87190e521d54169828f0be6235a147c28f10810b4e20c8852859b000405d81eb0cae) (ReplayFast.packedGroup 6 0xd4c5a784f109e635c40f88c3519f6093a0f8c4a71866093a0d7c07f03d608fc0d786af0c1a050450641af847e022c03f81eb07d209cc586840d0822178c664828305c208bc023828d055a34ec0918119035e07c4012802100ed0a0e1f48273082208fc045807f03d60a0c17f82b11a122c840028c7c85630fa4100804d0cae34ec67d428387d209cc206848b161a08fc78b808b00fe07ac26484f109e60a0c11386671a121a5c0028027068a05442bc42838fe616ec4af828284e708fc78b808b00fe07ac216845d0cca0aa43b485bb0fe605042f7862304e6122c01384f313021a8a0a0c2a90d3e1a8427982b1038e050416d427386621fd211fc23f04e62c3472042dd809a2d8a139c07f03be022c3328300847f022c11f8b0d05ba0fa42068471199210440f58273044e199c684869b03f639aa139c231040209cc51788ba847f13cc278807f0cca08fc31188ba847f284401340bb83e63664139819d04ad022e03f83e90176022c29b866d0622195c2028d1d0076002408f83471ae215da045c0bb00fe2edc0f583e9169e19b422e840516461204278866905ee08fc26486a70fe6368c045426594fa002205dc07f05ee0fa405d82650a6e03fc2ab866919921a9c20985e9073e3752132c2650cd10cc612c87750eee27743a08331102a205c406858913210cc63f587e307a618d4288858901f61e6a18fc2f914f90c2e1a2857285ff18847a142f78d5e19a2141c08b04b20a0c3bb88151022391c406428384b21fac3ba877713ba1d0414181d7131e1f8a045c08b10ed0ab60fe80090a82195a05dc07f07d20d4c05d85370cda195c71380ff0cd211740fd8add1992043434b8d111ad213cc0a88026817702ec03f84f109e608fc1f48353055a389c5368cfa855b01fc45d82ad19ba1a9c668423f8cda19a434b802702a215d40a0c5790a822bea05dc07f0176043e30688d081770e5c008866d01760fa403f8bb705ee0fa403f835303d6043418586a705fe1a9c2f180170282043c67d823e821f077c3528621021e009a185c07f03be0c061548eaa817701fc0ef8bb703d60fa433486a70d5e068c0a782ff001202ec2a0808709560d8a17fc3e9000a07ec0568edd00ea22fc203803e817700242a080bb055e043e055810e85ef389c14dca6d16c50a0e3db87b313561eba0e1cb7506e504361f48b4c80ff043435387f50386043435786a707d20a6c276844705060bdc03f8793092e0b7203fc1c3053613b408686a70d5e0a0c17b8ce90646111c35883e90c8630c41708d0d00fe2cb479b8bf1001220c46b18a390bde226a03fcce911c20fa4163844900fe3cea17bc3e909b2208c17b42c785e2374a14dc1c3021a1abc35883e91b460a6c22c83170ed60b1c2788bf1015a1224638833085ef0b2c01342e988ba3cda165c3e905950b761708cd0859713c430e838d0d5212242a28d928537043435381c30d621abc16583e910460b7426c83e90536009c2a284f10c3a1aa2085c10b0186031c20742dd80463a1a165c2cb0fdd0a6e26c8f6f0012009c056829a85971fac3f182dd0fcd070e0e1810d0d4e09061708e0a8387070c08686a707d209042238f0f0f263904153c5390ed5090608686a70fea090416584590386043435786b103d60fa459c8317058e1dac2538411004635fc29c8bf11aa23c9c352424183d61f846d18a77021a1ac4357801103d60fa40d984fd054e14e41748baf06960902174c53914e60fa427e8d7f069629ac00442a78fe61fbc53c87f10be21f7c13182a685cf001400381fd15010b7e01386271d51070e08686af0d4e1ac427684f10d2e070c3fa82e10fd60b7c3e282c713f50b8622e849885bf11741f487ef0fc61f9c16e8da30a7229bc6158a7685bb1fcc12489bf0fe1070e0f587e1021a1ac43f5810d0d5e13b43f983e90d4e132434b81c31c8214e45378b390f1603ec3f187e707a610e4287873d059f1ca471541c389e213b408686af0d4e1ac416582c703861fd2163c3e908b22ce418b876b094e31041f0836a8387043435886af09da07ac35384f103860b1a165c10d04cb1a9c72041c39c82070c125c11b002206ca0e1c00f05960fa422c8b391852129c1f0411b88b223ea086c10d02362224132824b023506fe4e2850e821b046c0f583e90ed20b3c08686a30d3e187c33382b101ca122424185a3095610140ab8cd0821b046c27884f318da13840f581bf05be13cc0868769059e0a34477801102360fa434e82b105c2070c0de85390cae29bc2d485af05ba2e1c23e8033019d0b863b48cd1059f26740df424d86520f4c36c41bf823606fc44482650497092c60e869e8497187446241bf83d606fc333866908ba08c20dfcad7023606fc35186a1175e13cc6b641bf91de07ac6bf83e902362a0c1a581bf0a7209065358da6837f046c0f583e90cce06fc34f8c830c3e374c1588c7913022f140728407196906fe1f48a8303d613cc34e82b1038606fc1208b4f032616aa120ca4b1d2200220dfccc908de29bc20385ab0ca606ac7764193969e153c2d7411b83d60fa40c98023004a13c464786a30d3e3c0c46985ef07760f046e484810912332424f81bf0702092c120824d0b76195c08d8135059d0b7e22e8b90859f199c22c82c710da221442a4135844e04d208dcf030bc607c40d7811b028215244a6800f059e))))) (q (q (q (ReplayFast.packedGroup 6 0x107a218cb2f0cc22192215cb4b09522c9220fc44707ce2d7c470441d888e0f9c1ec8407804603ac1edc93719d10f666578071081e001425d831c87af1ad456b43d587ce1044684802f000a23847028426879f2fbc47989cd005e01bc5a584ff15460f1c0b38d0e877f1c5c3928bce875b045455e439d86462aea07bc49301ed0e6e44b8bd287272e14029867917060c4c20a438b88ba197c421438385f2148c1c94381803a243c49943038ca61954181436b89f600ec2804363875613021adc13306970fac1f68008867f088c54e432d85d2004c049c055045211741968092866b1ad4472433185021ae433f431b8d6e19fc33e84b717050bfe0f98211183201544aa42cd823e195432983470aea186c2ce8b23004d0aa634b869901dd09fe01d85af02462a4c65180250042337a092c539170e157409d813316ce063a088c4a9096620042668802821f3ba4681403f807613ac19d84328077043c01d84e10d6200fc00082a9059a09fa087c03f000200ec35882a909c20b34087806909d204445ce8b8905fe199c29b81250736117c24484a11b620fd418d80fe860304ec2ac42cd8c461a7a139c5371a2d078e6da87c4807700fc01d8e1e83731f7c70887c4828336b4703412f85f20d1201dc03f000200ec35389f70d46249430b833101ca0504180812e828314dc5878f010736225c5c0412f866200fc000803b13ee185c35386a313d206e432a83f507ee00240a08f8d11620a1c09741b980761a9c351833101ca078c139803f000227dc30b892513d201a40dc8d9f059a12246388335133a32e219ac94d08ca199a198c03f000200ec35389250372009a139c03f000200ec4fb86170d4e2494351856b11b60c04072866704e60fd41a2835d06620a0c458839a866300fc01d8ba10d4e1a8c00089f70c2e236c18080e504e624941fa834515f21f9414985ef13d20cc43f541418cfa1a040a08d5286631f843f987ed1efa1e2c33187c5133a1ea451989e319c90c5640c882d17561eea180c3ef01d2039413986fe84df07542dc8636847f074416141e18a86053c1a341b9807e0004311803b192e071c68881b8820b0f3c77b403b917600ec32d823e807700ec01f8001020a09bc5df4105807e000429f84f309e20b6a01dc03f007600043598bf4807713c401f803b0c2a00046de86af038e06f4333857914360d844b5403b85fe00fc000862309e613c427685371576041416d857519ba05440a986a715ba22d46b8835f06ba195c0f083150cda00e401d8033046237c404680c7098d0bfe79a823e84df1a9c3fa423f807e1f92082c03f0002188c03484f309e213b429b82ff15760b6c11f8d7119ba0fd4082855701fe1a9c32b8f3f04de27b217fc5371a22054c12788b5066a345a17bce571085064e34081930cf90b2e433883b105210c442542c782160232054c0050152009a139c27309110ac644b8cc2855b00cc00442838a6e03fa139c3bd05f231f212cc5370cad07c674a8b83198507ae3f5878b1e161f820efc3e909062c845d141dd90f62144417857f10e504c629e81310ab106be487801d0d0606a42ac4193945a2d620abc9b717aa3bcc2de4141835a181a054c0a918f9049629b85231402155c79f8156820f013405d408b8a6e021e1888b2d115101fe2a0808680ef0fa42548412807f01fc03b803f09da273201fc07708b201fc33386a707d2324401f853f0c2e22dc2b98575066a047c0048a7319a100fe045807f03d600fc17f803f00ee01fc1f484591922199c3538ce70b76022c358892b03d6041c1848cbb18fa103c04a848b024a02a40138c97052605042ed881e82831fd412c8e130eda098c36b412588b20fa464881251a7607d4668403f80ee01fc1f484591922199c3538ce701161ac449581eb09e213cc34b8107061200fc00485431a76047c2ba403f88b20fa44958c91020e32ec207847102161164648892b0282194c01f8a911e8a33420a0c0270cae093c2ba8a7300720d7c0a88bdd0461041e22c83e9081a129c1f08375181e3342045c07708b201fc33386b119ce24ac1f48353020e022c0ef81410046188419c8ccb12b229f40aa86531b2a002479b8167015a01d41b8840b007d05061f481dd024b365c1f4840d094e00241f0833506d5022e08383e900fe0d4c03b84590cce13c4279869b004e07840fd80ad1cd63474206407780fe0fa403b84ed11c233a41a183410116049429f8d19056a0b6a092ccb3072631f400c8c74811701fc2768ce906820d0c1f48353020e049203bc07f03d6022c29f8617020e050427884f300ee009c6b88e491576064c2d441418c2e14fc68c82ff19060c2a03bc08b020e01fc1f488b70c2e14fc27884f314de01dc2098dd500663afa083c07f07d222dc41184d903f60b2c00488bb1cc5022e03f81eb07d2022c0a085370cae06bc0f88311047e0bfc63e8d71030e00ec2bb8021020e316a11fc4f109e6061a0f8c3e901fe156c66481ff0232104c01981fc835f0fa403f85370cae0d4c76a8e2703f6002418880ff0ab6155c56e8cc902ca0ba42098c511e7e015a0a0c23f035e022c03f83e902820b1c6e98005000e150432b8ca1044e07f20a0c08b035e08fc5a7807f03d613c42798d7103e2385433280270c46050211fc1af169e01fc1f4823f03be374c2a080871cbd08fe0d783e900fe) (q (ReplayFast.packedGroup 6 0x36b40998d2a89df2af417d857689db03ec220851089d3133459e44e1850e19fa26cc5f10c5d066e2e58539166505b60cd816c898f226434144b997721354562442189aa274a103c55f0cd2081c33f43cd86521b8c398433787860cdc32142f5867631147ca82f514fa15dc1e681c915b1093e21080eb049d12ce62a8331095f28b41b1406f83ea25f4683806e894b0f4c2c5816315ea1c7c38c86d50eb633943448baa894714dc55d84a1995615da24cc1390aaa0efe0078374872b0e9c10a8dad081613020ccc3eb0622104c44b855c82bb134426581498fee00ec3f44071888e0fbc602840f083e01c465784ef13b1034e01787e481731f8c2c185610f161fac22083d30f5229e405c849315ea122c2468305180a1f9205cc78b0fc6002c0ae87eb08821fbc2c183d30e2e1c7c38d871911f21bbc37d86d50e7e1d6c24b83bf0fc2075c53c80fb02c22d445d5863d092607ac0cc814901a617dc1ca80b90dc1125e3f787f70bea133434543bf8d660efc4828ef0877f1acc56b4275877e09d2249c1d70b060f4c00580fb0a221cf439f86f50e3227740b083570ac62ea2244c5f508fb160c71b447b95760d0424e8537160e04540b281448897115422544758d1e1a2c54587f1052617bc0f9853f114e11ce5408da6888b035c6d1431f85262702185c31f16c2148c185443b844e2624218c0d71c8110ae3f280fb0fee1fa4312848d139d10760ed85ae87fb1f8461287f487b3095c12880e5174d0f5e149825103750f3e1a28cf5004a0f3a0ddce5b0fbd035e06b8abb037614dc0998af30c7e199c2ea855b1c3e0ffc27e40d787ae1afc06b43d78a6e06ec099855b03ea32fc4bc80070eca199c1ae88dd15ae33d41a283cf8c1e341206bc1bb02662bcc2eb85d50b623054114853711be07d43b286af0cca36b429b8cbf1c3e01543fb840f042a36641f48b4904b62a2c3be87850ede1b543f583cf01ae19ca0ddc3d70d6a387c1eb86bf0d5e06ec29b8f2d0eca251c18883eb003a155c53a80551cf21fdc31f842d088e199422e8413154a2aec245889706460bfc1ec8a8a87af06ec29b899d0cd20f5c17882fb12d20f8e0ff865687b31dfc3c187290e820d7e20c826d8f2a212c4d78810837714dc00481f7197e09b41af866707ae06ec22c835d156e387a0ddccf5068a06ec0aa8346837706ec4b543d78a6e25c455d43cf8f461f0440f8b1f10150d7e29b800914e61ad470f426d8a6e00241f989da84c7098c33941e189ce11342124071883e24dc0118cae80df03ac211402f888e0f9c1eb8ad70d4e1ae435b866d1f0223ec01783cf00de01c425d84a90cf209b4329853f0a82150c61984111aee376c4708343099213fc52b81e084db111c1f3865704da040427f80eb084e0d0418e841100663422136c44707ce33a4470834100720c74684407180de3e0456b86a7088e19b435b802f079e004447d86b907ae0f9c60289f9169e10ac038811105e20d0c18e80190036015c62e803309fe00840f7816d0ade195a0f0c7f7030711c40a1c7f10fe61f843ef85f30d2104461f38427084603ac1ec407182ca01c418e8c330ebd01c600c801b00ae000c0a1406f9f022b5c35384470cda1adc01783cf002223ec35c83d707ce01c429b8319062204444fc806f11c2109c1e18183026e04b46ec4183862214dc1f387ff0ab22bc448785e10856012c12c84ff001233c401081ee8223289433a8f0680df35dc657812d03c2053c01087ff0c563442017c44711f63e0456b86b70d721a9c1eb802f00e20c5c188841f00de27e4073c407195d01be5b28a250cf219d409b81310ab21ffc004865300de0f8c517826c80e32b5c6028a250cea3de2017c44711f63e0456b86b70d721a9c1eb83e700e230142088b0d1a1212ec5128b210006001401780331bb6238432b8323193a13242a48d9b030501c67c0844711f62b5c1eb8071083a23ac19b86a711c21adc191811109fe039c15a831306121ae41af88ad1c650d7e47084c9083a23ac19181828223132420e83130d6e1ae4353844707ce2d2c21584ef16422bc408881838fee2a2c3bf874d06be396c3f781830fa627843ec435f901220143988806830710ec54587850daa396c3f78431102e278440e411187fa22b46678a2f056d01c622388fb1f0201c45a584a9166e03ac65740719f02111c47d841d06122b5c35c83d707ce01c4674835f0222005c25e89f918ba2f9c6bb8caf004207bc678818287c71fdc6e6847114621f7a0c1c4bd0d06195c2a38a2c82231074189807119d23274191844516ca0c2435c86a7003a044462e806f0072009c2398679145e0aca088cb650d4e1ae422383e70012015c20786790cea060c1f187f71b9a0442239cce90646111435386b907ce000c62e806f0072009c33a8b730cae1fdc2a4817f0bde04463f987ef0fda1f842be811080e31a9c35b86b9088e0f9c26480eb195e01c427f840f004a19e415b89eb0fee2a2c238c7850daa11be3f587c50f161f8459787de883b111c20e83d488c33df44c842bd9b9a1fb4230868b0d1a0af440a84cd102511863bf87810e9a27742b2887d10ce20b443d83d30b6618d215ec7f30fe21fa43f18f7d0fd613341e98a45057a14321f1c1f907c50446088877f0e9a15943f741118d162754088443b8f4a1e743cd87a10f1a396c4f0441d883a) (ReplayFast.packedGroup 6 0x1ad435386b90d6e00340f98277107a01640078037007a28bc4e080cb0dd2172c29c893f000a00d41088665056e155c01181c312e500f602f8059006e011435b800d0f321a9c0148561154a09dc0f9883d001e013c0508031007a243c1088c570cca13041d183a706ea24fc3fb8f7702570b3c3bf4037801a09dc0f9883d001e016402f804f0006011435b83f30cae24fc06580a1006e00c44878211175a315c332855309820e8c1ba8d20819707cc13b82571a56005c095402980be013c02286b50d4e1ae435b800d03e609dc01483f30cae032c02c8537127e20643ce8881107e219c42e8dcd01f610f424684cd0a161cec39c871311f211ac3498095063d032e01481f3009e0fcc32b805f0006011435b800d04ee02740658f390092095c0958d2b0a7e0da2095c01b0342130462b40cb80be013c00180450d6e07cc13b8bc70036005c26081f0813b02ec02783f300be011435386b90d6e07cc13b89b9088e00bc15a8c59056e095c0128037187100a602f804f008a1ad435386b90d6e00340f982770052214c4088857109e027405d884d0526032c0268a73042214fc11380e990a2298c3d940cb90ae21244258aa50f3220dc246826d1ade1ce204ec00d0f2a011435c881100be212435a88530d6e212c3538aa5009e07cc13b883d00b214dc3d98799106e276c246803d04da27043a282931aad00a602286b9013a016401487e080b3013c02281f304ee0fb402689b9042204ec3328a25081d00a600680450d6e1a9c027805f154a02743fb8029000a1ad411987ef00b20a4c139803d122d027602286b70d4e017c02786b50d72003413b8b3f01760a4c04e87f680bf013c0028003008a1a9c02f83e9044a22fc61a8e9114b62bc205dc04f000607cc13b8917006233045e3409d954a00a4119809d00b31e643f580590fd10276002800303e60fb402689b904222f1c1138665003606ac0ce80bb081e0f6404a80a709160adc01283910b56182c3f887f318c21df43c287130daa027423587b4813b298c672879a80b32ed43bf877d0f061ca4389874108321f945f5848d18f6134c23584690a160ec404e82ef01f61bc43d0871517360cba027c059143201140f98277009e084433280ca809f013c62b85e10b9609dc0f9883d00b201a42d880450d6a1a9c35c800d1e72095c51789c11a5605d414980070a7a04cc08e82b711ba1d3c07483f911ce1fbc08b88211116221c3e18c850b2e1d4c26c41179b9a1a343be87810eaa27742cb86330c81032e006827703e620f4007804f18ae172c02c80690b62011435a86a70d721adc5d681330aaa1544004865707e20bec55284a306e220c43668d3280b3013c62b804504ee016448785df00aa0bfc5d686650aaa105202cc059009e315c02286b503e609dc065811702e20604095801d0bce0154653412b801a0ea41d28b0d02560efa0c0c04518ae16c435a86a70d6e00340c085e707523014586840d02562a9432883eb12be2af469987ef1b9a1f9c3f181c50fd5060644c85d100aa16320b8c1f304ee070408e8a55178e050602a8898822f011435a86b90e5a00340f982770cca116410782ff0022045c62c85d1032207040b840cb808a01640278c570d6a1a9c35c86b703e609dc611825701ca032c10882ff17160e7c1d483e90902301454282b6826b1e7443e8867127220b2065c1f304ae0394607866507b20adc69280251ab6032c32883eb07ce0fa42ba8c2917162f8420a40cb881a103c1d4888e80b3013c62b80450d6a1a9c35c86b7001a07cc13b801b002e174c0d085e1026a0bfc61182570a26003c33280ab16ca0fa458682b70cae30cc0128b6303860dcc3f688e106461324639404f808a1ad435386b90d6e00340f98277091619d41128bc9009e289425e8135097606140ce8181001e083c10a83950012199420085170abe195c0118a57167e0bf42a083e119d20db43f68aa50fde3e4c3f580591116215c41a85b3137d01661cc82bd1bc21f9a027c141022e06740048059009e14ec623855680b3002402c801d178e0e9c4a5404584ee1a04065804500760896254805e819709dc33f8681075613c40f98003009e28ac00e8b7100623312027c01701962f1a022c2770cfe1a041d584f103e62f240d08a25003a05040658117178d00360f9827704523004107821100d2013c0228513033a0074006867f07561a02006c1f304ee08a41088045041e3004034804f0a26045c004819d003a1adc35c86a705ee145455285170042064444c83870a8a169c2f7868b0d6e1fac0f98277045208440278c0100d20114289820f022e067435c86a70a2e00840c888990012151400e8c57074e1ad4336855709161adc28a8aa5044a00341c588748a2f07cc0588a2f056e270228ac1f304520844022804f180201a4229800903e60fc432b8aa10a8a01b40588d2a8a2707cc13b851285ef1a9c3fb42259072197c42d400d8f061d043be871303e609dc1148211009e083c35a86b708d6025412b8a2f18b2045c0ce8191044a00741d383a30a2a14241e982f708c6003217bc2f70cbe20aa28ac42d001a247c563400d801a0dd2289ccdb184504ae0f98277044e04ac6ef821105fe013402a85d116e202c401080e50322308a288c3eb001113ee223833b139a13ce551837289e307cc13b867f0d0223c448785e10182))) (q (ReplayFast.packedGroup 6 0x89c333844f007a02e2108c0150cce113c14f889507c60ae20f7c80110c6204c413885f0f6a17cc2c782108093081c31887e510621fac3fb8dcd03de123402442b9802a199c227829f1bf2089c01e88dd0ab60bc425180b9840e02e43f7429f800e14f47a640b98fc202e43f4427190061fe43c687ab0ff629e4249423f84e21f820f7c6870376081c31887e50a4e1e0c3a087eb0fc62b544d641c98fd6159418a41c78c6236cc54440499002204c41382110f6900560db81c9002a3d14024829f1022205440687e5085e1344343800d037624a43bf872908320c8c3c187410452081c4d689d3091a20644098c151bf2071c25141c983920a7c0248687040e18c400681bb19e61e044ee877f0e5200045528015045207bc7a286ab0596373411f81391e8e3cdc6fa80851a2a085c33b8b6e847f081c31888310fc60c5456087e683df08a45a241c9802a08a40248687053e003410385371e8a0a9c4a68c15158e1aac0e384a3064607242648aa5116222d462f827283932a2c3bf87810e52277420c884b104a21443d985f304e100560248687053e003410386310fca1e643f3801503761fac26889290efe1e0c3c287290e821b543f0841907a22fac19182b90a6e2aec2bb82a7039207bc15d878b09b603ec267823e8577086453c866d0272275c0b9836708c90ae602487e7001a0a7c3cc80150fd6134434387df0fc20004215878a81e317bc55d40158fce0a7c024800d04460a0435c8db7024a1fac3438aa505761e6410386310fca196c3318a890efe1df43c187290e021c4c3aa874107521f7c1e887e9064612345958c7b0a160f2c07882e505722aec6e687f102ee005215bcf490a462682024c7e705ee01220e3c53702722dbc48786771d11012615b87f70a6e0a9c333829f129a11941c08289003219a410c8905133a2ac40928df9001a081c13486810b62122c17f84a3064601243f582c30bde15d435081c703010b0e1d487270eaa1c4c16182930d4613243ef87e915521fc2161c7a905860ea217fc9d109f90b0e393872b0e5e1c4c3aa89dd0daa1f840eb8ce50c720b0c3c6879f0f2e141455442b7853e0034103863105ee04943fb8253120a00dc63589f701da0daa14fc6b706360adc144890e840f1fcc50c8e1f040e3bc2134c67d159a19fa09ec53d0279081e2ea86b5066a081a00ac6db053e005438482690476026417f41778b7205dc2cb42ff8d920054559801f0e1205e41348238809300ec29b855912d2177c48782f11706237468b804906760fe2024c1f700920852092c4f10b962fec47888e5019a049215bc67f0d02178451142a78bc20c02151c537112a0fc47a6844f093a0cec31083728507162431a42718b1e2eaa135cc610ef22b82129c6a70d461a8477783c706d507b66fa866d0ab60d9c00841bd85ca0bac0de81ec846714e42e58b7f11e1083e29c820f1e9108465d5877913a9083e2e588ad06d21a0a0e6c5d10cfa232c1d3819a83971bcc38241c5800e150c55e41c188aa23a20c5c459054d05fe29c85570ab23d2439a813f93420f042d440c181162b7205ec3470aee2af46b881cc806b25a414185370d7224346db8657120a23bc48189d1027900c606081f3006200d429f865707ce225417f818d1e7208cc108403183e600940c58a2f04a2072c5b28031042a084407288230cae02f409f81c50a8a111c00d817f00d20e42072c65107e20fbc2d485af073e0e4205ec02503e6208c32b8427027e07142a286cb00360e440bf403183e628bc0188f3907ce2a04138403583e600d4107821118b2094412b80e5017a009a01ac0c103e608cc62c818d042a225432b8545001235dc018825304d6009c0768035038109ae01182b709ea31bc33284248467094412b839501ca2d9401384f50c3a31bc3328425085219441de85ae817b00c405e8f390162111c2758cb0818307cc49d826b0446316410882510466095c1518027006202f479c8b6501620f9c223842701820cda1d4caad0831082660b8209081e0e9c20843a58cb220aa1ccc9b300210e5612b825101ca0ada1c5c927118a0e1e49386a319ba282a1b6c75d0a110da603484bf001a3bc21aac3d309d90cbe22a82bd063f103c58a8dd685ff063475a42df8346008416f42fd87da0fac0048651062e277a167c54302a62a642ba424f884e093c21142bd896233fa15ac40f05623032152c5590aae04ec37b427780aa12d4207406f8a6e0964539806e838b06ac09f406f80de07120d0c53f073e32740d0426d8eba18e2119c2a504a107c62b98e690865071632a81f51ab9070e3f4848d0fd507060768a02836f1ae448241a18b3a15ca0cec09f090d0306489838d09d60fbc24080c10c3214fc52f87711cda226478f41859baa34a42434181822a05520b8cbb511da2ee2083cb050b5d032e6648c4e81771a2c0db868e814f135469b40a18fee2f7c3f3409d8b1e1b4438d816114ba0d5202cc4d5177a11d2027c92b062e23bc60783750a4a2ce420a86510ecd013629c85cb0cfa155c022c3a7170100f62268b5a806f35fc35083c70d4500a611188fc801b09dc0f980450d6e1ae435386b5009e000c00280290ac2003405d803707da013404e8211178e303c332801b0822041c18e80a70386009415b4037801a286201ac425089e310a006c0290ac2017c0278003008a) (q (ReplayFast.packedGroup 6 0x10c01d83fb07d212a402b87690d721adc0578b0d180a01dc216845d08b237541bb80c90d0616c402f890f0bc20154025810d09922a14721830b02ae221c445886f12c220d44df888082af3734717877d0f061d543a085951de9017e25483e900ae02bc03b8dd501921a0c1cf8b0d08ba010c02f8b2102ae099202fc043015e2c3422c845d00ae1da425480c90d060fa403b8dd5073e179c0d586650b620ddc2168c0500be1adc35c803b1d22304c53d818503761fdc3f587f305220892064c0af161a117422c801109520fa402b80771baa1da43328c0500be1adc35c8043007619dc064855f02d63a4474a8203070a195c00481211a7605bc3fb87ef04661fb43f987e3079a1f9a0b5c4a907d2375459082651442055e24a8ed8819303240d4820d051502be02f80570ed21adc2548043007632ec68e8b4b13f20254332845902ae0c640b58191170602ba0c8c03b095234740b5809519761a0c2aa8217015f353c3fb87df1b9a02ba0abc05719762d2c22c84a91a3a0fa40218b4f164612040ab84a907d2015c65d8b4b08b22d3c24087690d6e27e4591836b0d72132468e8665012a0c1402181010a9e30cc341825b1442345409487f1007606ec3fb81430fda1fcc3be87010efe1d1c2d9854d0b1208ec3fd405f80ae1da435b86b90952010c01d881d1036208440a8afd00be32ec68e8b4b13f21164408880d18c20f4c3bf87810e9a27746c1816b102e16cc141416b89520fa418883190a6e2af40d78657023e02b6051800880bf015c3b486b9008600ec4108afd0d6e205440d881d09520fa45868c0500ee11644088dd518c20ddc3bf877d0e9a1d546c18c21102e25a429b89150cae00cc383405789520fa4021803b00be05ac3e586b7015a207440d8821102a06440f4881118c21dfc3a681df161a01dc22e84591642015c1328d83090e00645968537070607c20efc4a90f9602b402f87c71a3a02940fd8661102d064625487cb015a017c2238c0513f2064402881fb1f0a205a0c8c4a907d23b12056c16b0d6e017c25483e9008600ec168844708ba02b403b81df16422a1424a8501192a07a402b8be704ca005c12a8b2d032107a6254800303d1099602b8be71de502b60b582d108b21174223842d04f61adc25487cb00be0fa4021803b1a3a029405680ab03f62d3c24084c9150a0dac72183c304ca38bc3c1874105e109961a9826485e3353c09a86611f350b4602f84a907d2103468e80a503f63e3213dc03b0fed0896441888710a221ec41789771b9a13442c18b571cfd07ee18c890f1a5d0616004854107d200ec03b81f105f206120f4c3e9007602b40fd88bf092a2a142808c9504f505ae01d822500d207a4340845d115a05ac16842e599aa28942f08bfe812302443f542d98d6e11da165c6b71c81078e0f187e081cb22540c480e48327064c2578110841f0f9c00a417f8b9614e4618819b16ba169a069c5cb007e00f43ff80d3041e111c1f3866d127e07fc08c82ad11562d2c0bf420f8a72172c2ab87ff0d56362c0068b3081a714e42e585570ffe0c4418782f3041d00fe01f82c31816034a161cf810366089c1cc42bb85ee240a15cc6a7071500fe29b817d1f0200bc02182b91576224c44a824f002200fc77842b9867600bc29b834111ba04e477842a783ee341c0f7427386f6334a088c67f144209a2075c423084e04440758caf0821098622a8014834b116400a416988de1fda021c6b5008624f40b48f8c81531a84076869e8087010c2ee8a250029010e13986b50cfa19fc06686690cce098400e8b8311fe22b40d2864f0c92298429085ef07ba118c22c836104d200ec0218aed0c2215dc05482a70cae22d44498230854f047c0fe40a980760fdc05481bb09921fdc238869484e71ad433e867f019a19443338261003a2e0c47f81a50c9e1924530852107ba116461d836104d200ec0218aed11aa18445b18b270151098635a8669019a006c79984b709760e8c16c8bfd06d2267414541698d6a175413086690cfa19fc06681a505b200741d383a30abe05a45fe4045808a19f2130c5d50d6a193c333867d0cfe148479980cd07ba00741b281a90abd093e227833b16820f1c127423390060a64305421191162024430885309aa2cf2103c295052e097c13041ef894215ca0e6c29909d2065e5618b5082e71b4c1aa41178d020d8c33f401594321f9433180150f8903c60e6823281730c8c07840498e52106419184a2807f14dc113813916de05cc0d380b8802b387c00a81b7007e0a7c44a891f0022081c3188197009214dc15380b909460d0468b40b982722e52024c015123e00fc0db81970cd21a9c008800d0d5600f400081b3009100fe00a800d040e18c47a289b3089e00f410c8223181e089c05c86a7007e01740e3832306662fb408b893f0376081c31887e50fee3734293877f0f061e143a687410daa1fac3c58ad50fde1f841d08564822f06ec10386310ca2225409987ff0ab21fdc2d88dcd0a4e1fbc3bf81170e9a05d44678568838f13cc1b984230852008c65e405d889e26d419d849d07760dca01fc44f1e8a003402e85c50a6e00fc3c9419781721a9c1138015053e22540cb805d09460d041394197802a00f400686ab01721a9c11387eb0376081c31887e503de12343fb84cd1512071c0cb8784817300546fc82110a6e) (ReplayFast.packedGroup 6 0xf4705412592f60f7a078c12501e109fe56580bc84fb269413dc77917bd09e61148a7681c7135c032841a800b0e9c6194003800a038c00140059c02038c00242718c020c9a132c5b10d09071e227890306761b0c0e38751001d098623d857484ab0d54108873e84a7116418b837106ea0ce409e425188aa242a0f4c8ef08ba07a2127c455041604ec2aa84b1082902062ac82a5027604cc04040d381a602f2112c5b504d5084610f800b0a6e1b4404e8acf1289022626689cf011104f618b8d5b07c224bc2af801b0279080e29d8d7483ef12440fb41fd939633a20fbc4cb138e2f3a0facae307362fea0f6cf490ab10226266808883b72fb410a41a5889e23ec0078903136a0cec1b881c705ea146c1f38c80833b0d6c54d418d970e0a920c5c6a70d4106264a283550f6d061e021825282b3160c14740cb87d2032a040c34b010104ae44a8dda824f22d46bc40b187d62c52023cb0300ad00260238008807300e40044005800a02c2001c003016103f610f849281df1e843c78787157e1e32072c7791321033e431886110ba216441385f5186d021626583d31736143c2488084817f19743e340a38872108204fc2fd031502263458b011b110216436881f01f61e8a02dc991134a2032025c04b0b96382a025c5cf170e016c32a81f500960054040c4b5065d012e02d81f30096173c5c38539013e089c0d9813903da19b4309899d058602240408085042e0ba42ad80bf1b1609fc30f861d0552009a04fc05b03ea07dc00481f30caa012c01985cf170e172c2e185b1013e01541888411082610b422e8459088e122c44b80c701461fcc3fa80e50ee61f841318271100d028e11186b30379027e2e58e1e80b7012c2e68539197e016c60b809f01de14e40998eb9114e35840ac409f8c3e18742cf8027055e094202dc5390cae32fc0198b870b96170c2d880a30446027c06780ef02660a7c66c83e704b61fcc3fa80e50eb61dcc33987e10fc61fbc3f5849107a6016c3da40e58e521fac3f187e70fde10d407240ef88e60052072c3290751033e02580c384c2241a04fc04b013e117c483409f8146088c29c8cbf013e012c2e685c30186033c6bf81a5001e30a46318014819f170c2e6804b0146088c0618539197e027c0078657019e03bc3328aa301c903be477801481cb199434b8c2909ee0392067c539197e027c007804b0cae1a8c68086a50cca187c2cf8c29093205640938894814714e465f809f001e012c32b85cd0b86304c3368f41182a19a42aa88950d6211cc23280c306de0bec1a68a8d0145030e1f083b9014735fc680409f970e3d14196801480e713543f340718a5a1994298405b8b0a27d2025c5390096173460b805b00e201cc00a8a730a2101ce02581f3127d01c60f98539031a04cc51f8d610729016e02581f3170e0cfc00a404b80662e1c2e685c3002a01543fb804b067e088c13e86551256085c2aa841314ea12d42168447154a04ac58e404b802a00cc5c385cb0b8614e43fb85b10376012c362899d11de0cb4418805b15ae33cc3f987810bea27746fe87e280b721f4403885d0f761e7440c886703ae0732025c7f700aa12d422a804f0096110c3f087ef0376016c3bf868d0bea084202dc8310e9a1fcc3f387e30bea2502025c22702723d640f640338b9e093c01980150a720fa402d8a7300e500ce29c8071002a0fa42e7824f00b63324019803b170e2ce432b80c3059a07f4051804b1d0a103c691809f0a01031673a86c481870e3430c8107068d027e5c3809f033a120c2ce8afb157501c62e187f3170e01c400083e908ba080a038c0010b9600cc2e785b119920fa459c80710fde00ec3fb83e91672030c2fa886d10aa11f441940c38bea0fa459c80c30f02277432e8ddd186e1f22061c68b09922cdc0ae407389fa002202dc3e9071e0c4406540338b9e36c41278b870b9614e402d8003000a0fdc05184831be60cbc26e84e30002276c0c3865716a600cc361851f051a033a02dc5cf1b6214e402d800907ea31241c78c7f065e00040ed80c480b7093c01d8b870b9a030c02d81f50266304c1148223056601cc0008055089501ce09981f50a72195c1678a3707d2095447b8073044a03f407740c38b9e36c41278b870b9a14e4447809f08960004166865708fe062430c8ced068d016e2e78db1170e14e402d83e907de000412a8485071a167418585751576030c22f8115004e25a407e82c884ab138c26f84790313009c0c480c480b7173c6d88b87090e120c6f98c9b0b3a137401380c30002115c02d844a8187054c688405b970e030c2e78db11be6093c01d85cd0b96170c02d8b391e2e11541ef8d710a6a2aec36181bb1c1214ca127c069170e02942e783e91992121c1c78233915624fa112c0270c3225620fdc4170a06132c0fd8d3c841b12f4487420380a212ac20741fb80762182070cb0d01c20c4c45641f195c609e44578ad283d3126c18b8675121e014420a40e188ba015c2548b4b00a2131a035c45101c201ac5b14007800e0d0425141df81da0b6a047c053011d064622388fa830b29044ca84c9064633a20b7c0571c8105763f5815d0fcd05ae34587f682af1b540b4410d8876382a070c24f124503260fa82a6815f1094070808c80ef208443787c3157220d202bc0570029006600c8a2d1d29017e1a08a7c80af)))) (q (q (ReplayFast.packedGroup 6 0x3dc03185f882bf2c8c1b5848082af0e242e884ad048d05460048410821f06a45b4401d8a721564087801d015b0fa401d865702320ab45a58f9c803b111c0a887690a7224bc2ac8f49071a043c1a2845d07120fa43fa81570cba1f1409d8133003a02b474241578a7215647a4838d021e00ec5428bd10b5218b43348577178a059411841518a7211742ac8f4907120fa401d86c509523a3c50486570d06132454282430b5217bc3fb81bb0d26051e0ab878480e71a2c03987e8827f14e43ff85cb0e6a155c09f85ac824316945f6403187ce0824018407b81f6087c03d41098cda035c4f8823081e31adc07841018b5216b41e0839081db09ec31d40c591de031406fc8ef12561b14111822b001e02fa04ac3171212020c22440858d72088c14082e305d6037c16b810880ff01043b0405b851e0a34002c00500b60b542f780151b4601de0428d10800b17bc16a800500b61fd404a807713ee064c0c586a708b203b4334836b004a0f0c0808ccb00fe0ee42a1815517e6059c01b836f06d22df4190409580b60b5414785ef0a6e2aec19c87f7011f27dc0ef818a810b11646488317069604544b4405b800a1f9c02d85ef0fe60b540028077011e1fd43f587e30bde1fcc16a8077007602143f48435099612445cd873d0e761ca4389841b0832197432c846b00c20c8c04a8579157615cc53e81210fa619443298bd71b4902163f9805b00ee00142f782d5011e1fd403b803b0fd217bc3f982d5000a016c03b808f00761f8c3f58435010a1cf439483a9073a368a042c4350109023e01d89f70326062c35384c9052603b41b580250786040401b85790ca6150c00681551e8e023a095c42d13fe1e5c49c881281b7213433087cc811f1fac216878b0fd21f1404787450fc224e43f1408f8daa1f843f180fb14d20f4c12d850f0cfe1a0439d8a5509161c4c4de82568083087c005858f01f611041e986ed0e3a1d0403e8af506aa01044c5406b8b1e15cc2ba8323028e036a02dc05b17e601da02dc2d5000a1fcc147805b00d61fdc3f5808f15cd04462ad811515b9023e11182190fc61acc333842d0bde023c55d40d9878627da047c7a907a617bc29b8575028e0c8c2c7800b06ae1c7c37d815f025225a46b883c31742382a035c28f1ec1017e116839680b70a3c4fd87f71bd61f12002c28f000a016c00a8ad70d661ae46b2405b8bde0b54002805b051e005456b89090d66088c707405b8a6e15d435c8bb3036e2b5c23d4005800a242400a4005800a005201ec53704c1001601e807700d60b542f7805f00b614dc2a1808f0af20cec0028d751c1500161f3844713f20014208408f8a8614dc1f38447018615bc211812b141e27e42088151074e003c27d831c80b701dc03582d50bde017c2ba805b11c2283c631815117da08c202dc07705aa17bc02f857512462b5c01e80c3007601ac3f987f101b235dc0a782310f16044440f8815101a1eb402d85b50b1e023a088c7a903ae1fd43f482490fd61f8c248858f02e50366223807707ce0b542f7805f1b7e1f7c491857515ae00f4061803b00d61fc43f989f90822122c1d384c5063a3cfc2ac812902ca1e2c02d80d910da20cc3e0844104a903662da80d880b720343d6858f00b5036613187730eee1bd43a081890fc501de14787f6807b01ac3f8821905aa1fcc14785ef007a0aec06c8227022220843d2857b106a05844b681b100ee3e2a088c1930d4e27dc0c580a9124e285206cc2d5007a015c2f7825903261a9c4fb818b0572111c088892703be03642a88b0684b317bc14782d500d600f410c87f30fba20843d2857b05a6058601f8537093a2aec3e18575106a0c8c0a384410b1e002c1e980db86ae1be40b0406b85aa17bc02f828f045e08a4229806b00ae00f40c987dd041e198443c8537157615d41a1847b04b2008406d425989fe009c47081531d9501ae229822900d60a0c7ce406b8bde0b54035822f002608a402f82790fb6198443b8537157615d41a1847b07ce322414f41938d4e199a085c447040610442a9821481d7163c0e985c1131d036635380c300ae064a046c45d02160024046406580ca036203bc5b31f0e111c1f3883507a61f0c17087a501d6002c220832306ae1c643ad802900ed02de22084cb016e123a109c4551239024e42d86610f9d023e04784910cb2216a047c5db03ae023c04981730749024e32c879a811f004c00a822908ba024c04740fd888203f20ccc44d07e2320421384e71e1102ae0558a2f090622f424340ab8156230209ec2130332085a05fc31708b20dd41b883b7027901a66bd806880f30fa474b86090712171c25384871762364a035c9230ca201aa02dc81f054e205422087ad001601e440f834f103a1b141e9803b102602fc2f786170d2e206c2da805b0eb61d8400a87190e820d5c042832319d2204205fc8150076204c40e83d30a6e11043d6800b00f20d3c0098abb06460d5c38d873f010a204405f80c904b20f9c15140bf817e207a153c0d7017d0666329819917d90a1e5128287054d080e29e8202854f12f4512890f02760a9c10a865317da0c442ae42a7944a04ec25e890f081615745ec8202847f1ea411f87e2853f0a0c22986670cda14dc21284f7141e1a5c2ba825908f6054c15682c6851f0a3c3f9429185962b5a147c5f30fe10a3606187f68507) (q (ReplayFast.packedGroup 6 0x8c200bc015006a0c6429b81af002e1ae44b14017802a015400b802f0462242200bc37700aa005429b8035062e0c4418c81af016a022c32b82451a962af408f80170b62172c021805b0fe6021c3538681006e098c12d80d10fd61f840f180490fe21e2c3f480fb06f20dec0e88eea802f005418c81af002e091402a8043031e0114043c7f7154a060a01ac377048a015429b80151a96010c024855701fe156c2d8890f0bbe172c512805b180a00d459c8657082629d4043810f085a2ad434083230d4e1fdc552868b0efe1e0439489dd0fd610640c48991104900d629b865506960fac0968115157a24ac0f480350461021e00a855701fe156c4878a250232049a033c0150ab2155c09983111b4d015602a80148093041c024801500ce015614380550465019e0838049002a03bc033845911de0bf458b867503b5019e04387df002a01246a5810701de05f403387f7038a0ba40178377048a2a940a38b3c810f01240218377020e09ec02d8067002a352c077802f048a2a9427c826102fa1fdc1748011043a09b43be87810eaa27743f980870ca219541a583eb020604b41a484c30ab6156418c85b10cee0f9412383c90b2e05340ba80d8810f00545968087121e19d418f4087965a0054043815b081a06842af415b8a6e194c18c8553115a1a0c512828902b605b41ca42899b8e27f2043c015010e155a13dc0150a72172c2ab8c1b06220d2c6df4245802a0fa425480571646121c49f82450dd1087600a80491a961fac024810701de019c3fb80151a9600bc552826d0f0a1b543c18741038a08743e2426d802a00bc0218b1d151214dc08185cb0116155a10ec0150092352c0178aa50fee010c3f98015085a0ba410e878a84c300540248d4b020e03bc0be80670fee0ba401780431a361c845528a890f0a1b54172816880cf012408380ef038a05f400a82e9005e352c021803b0d4e064c390866905ca016c10c87df006e1fcc13085b1121e098c05a80d10fd60574033426386d6009c6d486a284c3005433e8a25080a3de2033c7c504ba10b43f8878b0fce1fa407d837b06f2019c0e8872904c21f8c1a8841884c309b428741c582fa1f82077c0150092010c07786b911de0a5a077c0150092352c0218107038a003c05f8831051a098429b80ad00b6015c13182310cd2242433686a7017a1fdc55281110d160ffc3c286d501161f7c14c8b2f01dd098e15187ac838b00540248d4b0086041c22e87f3072e064c3fb81c5010620c414680ad09a2016c544878113ba08fa041c01508ba010c18b80bf0106092e20a8411144a2f641a541c58092041c00a8d4b00861fcc3d487e70b1e1f8c04ac095017d041e7c68049002a010c3f6810708b21f8c2c487f2820f1fb402188fb0fe6162c3d440498fea196402487ec8207053c1a54049802a01241748e0b0272092a024c7f50cba0ddc00a81c5085a116422a844704c6040c146883104c20014024827b0f6501266f587f704463054268899300921dfa002c015044630541a585370bde00142ba818d1c4e005c083427b904a163c4294263802a071422c87f505121fdc131827b0f5e0a3c3df4263802a111c22c865d0d5e098c3d387c90b0e1f5429b80bd0c1a044455d8311079d098e22c8262851307143fa8377054a005432e842d08b2115422387a90f8a035c153828909a237b4394877f0d163ddc2f7804b0a72169a144c28910510a9e4128587109d0a9613d87a8854720342c7881c84f7005422c827b0fc50a7e041800e84f7163c3f941c58fea071413d82978fe61f8c147c58f0f510a3641487b70b1e21aa144c58710cd09ee3fa865d038a1f14131c0d704c509e63c587e30fc22b7c3d442638fc61ea42c387ee8487005411e841114ea080c12142618f4e1f242c787d8838b197413087c4829f053c0e2413d88b2098209cc13911f6089c4eb84090279082610486cf1651098600a8317047a1044101876a847b0054328834b0266156a0ccc0150ca233841a54055802a0a1c487828900a905e600a86ad11ea19fc0bbc4bb11fd007e1bc81771306119c00f4055921e00540ce80550331019e399870b01f62cac16082c5052e074200fc6c9156608f40bc817b003e019c3634233802a3a5418c8015033a0a1c209805504060a920ccc1990aaa104a0d5c1ab1e2e0c440d68bed042a00cc65d419999b201540cc415787d20c441198d1c81ef22d476086770cf222b40ab855701ee0c3c6c940ab87d202aa12cc5f512422b92062c0c50029095e43a804310ed05062548e9502822d2a123ce8d10f6160c41742438bca0a92104c5871281077e47c8a8b0fed06f601d84b283170a040de818b09c1014e5f6865508b6014a0c5c2eb034e06f2029c0530315076e58c81a1826e28920a8c53d0a76054206cc0210729023e2b980d9011d006e29f86170aea15cc01d86571526068464e85a900362c120d8c65109dd0666143841306320c445c181da83030bf464840f18406156a022c6a70089034e1a0819880ef23bc03b863f093502b62e587ff0a7e010c0788181027e1cd4069889f015a00520c0c53f0b96155c3ff800d0b8a0ada069c5cb0ffe14fc39a85a90c36060429f85cb0aae15dc1ae80d283170c24208418990c2294c42941738a720c020b3c1f10ed105861c788aa824f375c20940f7916a049c578848680c7) (ReplayFast.packedGroup 6 0xddc00a8245012e1fdc0018d4b154a005c08386b9012a016c0368e2f0efe1e043a689dd006a16c433a805501461fcc4c887e280ab0c5c4958b390656105417e829e806b025c00b81070086000c1bb8245002a352c04a86b900da0154341848b0cda00d406580bf0106003a01ac7f7000a2a9471787830e821e044ee877f0e9a016c0248d8301461fcc3f183d313561434427885104e203d200bc003012e0ddc12280151a96010c00b803500da02562e5809480db005422c845d085a2a943fb80050092016c69a8e2f0efe1e043c187290e9a27743a08d83014604ac09a808b1dea0df41bd837917722f94137879101c6018a01ac6b9050a006a00bc035002a199c33c806d002d028e6f7884a80db2ce4328892e802f025c3fb804300060ddc12280151a962a940028b1d0f02277402a801700d9025629c8de50b5a1ffc13d8bd080db00143f987ef0fce1f8c3f480a30f15005e33386b9002a352c0218f370fe604fc02d8016806b19dc333400380aa0a0c0218015000a0ddc02a80750fe6367404a844707ce00bc04b87f7048a012401a819b180a104453a805b144a243c5ec80090a762ad419e86570aba0c8c6d08735035203a4470806d0006009c46382930a4e1dfc3c0874d13ba0722074cb9709fd00d604b8015000a0ddc02a80750086367404a844707ce00bc3fb824500920c4420f806d1d9614f43a781f9024606ec074810513b213241e381df0b5e1d6402d8034820b010c191817f0a4e1dfc3a687f1132a1fba074c4ff07b502560178043177602fc04a800e812f030c3f586a7020e005439082e501d2001404b8b79006f00dc054c0c3030e1a9c021826318d602a204bc0050fde1a9c33e809701f32b5c00a40b583fa238204bc0b5000a0ddc12280c30d4e03a400a872105ca1f7c083825b09161fc4512819500aa010c3e68811030e21241498097099227dc01b8c6a816b00141bb824501861a9c074801511de1c8417287df020e096c24587f1144a0654021805b00aa105c0c38293016a209c3e4880d0996025e381874d012e11ac0e58d80816b105c0248941065210d43a589e70e0202d411c83d30b260562074c6ad01d103d607c80f50209041e00a867f041a1a02074c01502f2243c25e8962812f0de41be80490132227404b82730bfe052a065c4bd121e076a042c539006607b2037c16700ad019e41586610f91006e00a867f02ee19f200cc0851262069c5124013802a12a470a4005800a004c72040058032004c1bb80150a6e035c09c80670b6201bc074842d08aa03bc32b8e2709fa2fb40f78311064603fc2ad80cb03fe08143348413181a00143fb8617083a006a002c0af01ae01241bb86870d8a2a9400287f302d61dfc3c0872913ba106431a8e5d109503be00a83ff047903a600a8019027202bc037853700ce16c406b801300920ddc336822301b219541a583e9036208f408a83190806366410a81ad0bd233b42f786170fee338c3f087f30f5209f43f440d9802a195c5f68201112101be17083e7088e01ba057c13d002900667058013802600647c6408d8fb2198412b407595ae00bc48480738d7208c201cc6751bee226200cc01505c200340db8039002600546a5804300920ddc046800f00e611640d288ef0242064c05786571a761fdc0dd8aa50032150429f8a8906e635d43bf87830646104420787470e521d04182848b0cf21fcc10a812906be01d43f587ed086e3c942a64075909a03a44084073811a00e400980750cae032400a8d4b002602340db8072816b07ec42940b387a60db44c84075802a194c2a18541053635d403a84bb144a0c746628665082101d600a840f082619945f0867c803300540118075004a194c2a185410a7e35d46d280b3097a0062012c0250cae316c1a340af801a00542548057090202bc29f8a8315290236006803900260ddc00a802f0236053c05a808d095205bc240853f152902361138043002a046c00881b7016a00940d183af001a267435381bb0fee23ec216802f0fbe00e40098d4b154a023454587eb0fda17bc30c856d0efa1e0c32b87010e261d543a08bed0fe604ac77a82ed01162cac46b801f02e102d64ce86a70fee005408d801111f6089c01781b7001a00e40098d4b008601241bb80af154a023454587ed05be1dfc2b685710e8e195c5f68303060a0c34204840517063a5410b85b11c4502be254815e811b06ec3fb842d0fbe00545528a8b0fd61fb43bf877d0f061ca438087130eaa1d043f9812b1656022c0b8841906460ecc17785730a7e016c77a801f11ad022e3ca881112722092043c8650cc21f4201cc013007206dc7c64039802a0f9c01c8459020611740098d4b00e7010c02fc7eb0fda1f843f9878b0f5205740b187e2807300540098d4b0086064c333866d0fee2d2435c80391f1a003411481bb15161e1436a87eb0fe601166aa87e0807323ec7c640358fe6005e11f87ea8027010c1bb80150a6e01541228035062e004c32a834b07ce0ffc0d8810302a604740c98667022a04fc3fb86b90ab2016c03986770f0a0f5c1ca86d50371004e00a8537006a0c6432b801708ba004c6fb81ae8027005418b82e900261174333805f062214dc6a584bd144a102c33a8131007207bc04680af004635c200bc0150a6e00d402a8017097a2894202890f0cce19b42ac86b9026e))) (q (q (ReplayFast.packedGroup 6 0x1fa432d801f038600743f087eb00121e2c07d843d0fea010c4ce800d0d4e02243fb401d8fca196c0be87f48013005422e866d0452382c22e866705b2002400e8f88801312a4004401d88ba064c3fb80a70fe61fac11787a9003a16c42e585e1121e303405187f100a20c5c4fc87e304d61f9a00ec45d03261fdc56a806d003a083c1a583eb005602a200ec45d03261fdc56a80a70fe608b43f5822f045204fc02d823f0eb223e47bb80650285002622e83e9081e08b4114804300ae00e45d88009104600747c640a98fce1fbc02187f30ce2007c3f586670cda064c35c8229045e1fdc3f087c50f5217d410d81d70b0a09343ef87e301521fa4070800081531f9c3f787f30f5216140eb87f70bea09343f1827d0b6227ec036c06d0029029e02187f50cb609043f240a587a601043b089f48147243c028824a8137115424f8f1707d2055c0588b2d1b250266291812e812f13940f24095849202ca00fc01f0fe9024e3f8878b0fc6309c3f7408d89f627340f389b4811710dc3f48bdf01da17ec3c181d3039e1d0405b40878e7a1ce439488f914a602e45ef408396aa27c4062405588b2015202ec1a51366303c02e407d846e1662032c3530a6e0302019c31708b2019200ec033003901ee1e989911bfe0d6203cc3e90952131c0528b7702c202aa036c317125e19440a8401981860cc400c81bd00861ae4111828103162fec063811680cf10f418384a4800b301400289f880cb03fc2ab837500ca25ec2f440658aae0dd41b885cd1675018e6f586670a6e24345fa838700c609fc0aa8c5b02220ffc69d40638a6e02f42bb8a0f12e9012e1e981bf1951012644c85d3144a23bc173834b1bae33e2022c67d0cfe0334510828b04d2067c1738100805714dc1d68558802f03ec10f807b005601f2009c0651bda10d43c8400581ce107a001c0031c82004c02280110006001402480150f161fd43f787e30cba1f140d9804b0696005c0e087650fd60ed43f0844101f6018c01d8a0d0fd2111c0fb87e680c700540e0865d0f8a1d943f087eb0fee018c3f384471212090c06c83190aa6194c29c820302161fc46cc825b03761c42031c65d0f8a00544a48e3703ee0a4c0dd85fd0fd201e43f84017802a012c1a580050026011400880030fea19743e281b30f521f8c3f7878b06ee1fcc02987f7002e1f9c21c848913a610843f584c91dfe1fa200bc0050fde1fcc00a80130f16000c3fa80450fc619743e2801103661ea402987f70bea012c1a5804906ee111c00b87f10492018c69689a5123a1f82031c75b0eb21d3447c818480a700ec06187e90fd609d424887e701fa111c4f987e08097001400980450022000c3fa865d0f8a06cc3d487e30fde1e2c024801509fa0fa41f387e90fce0ca421c804b0fe2029c3fb805301861fcc13a87ea80a703bc506404b808a1f8c009878b002a000c3fa865d0f8a13f41f387e7087200143f783290a7a00440d987a900920ddc02585a7033217bc1828208808b000c3fa86590fda197405787c4806b0c5c1b88375076e3104195876a805b101c20f40178a72012c2d386571c2e378c4be83c5084d004e00a82410007000c01682e10029000e02187f3002e000c016801517b600340fa87df0d4e396a001c0151a961fac00a8017005a07d435387f706ee00145ed80530bea1a343bf87850daa1e0c3a08729008a004c00187e08027003400a83e90952004c240842d08b213246f6808a800700140018017005a00540fa86a70fee0ddc5ed80530bea1a343bf87850daa01243a68565008a0bbc1d9878113ba1df4389800d0fbe352c2c88aa500c61e5c3cd8035165616fc12f837e80c700546a58017005a07d4353800500061fdc1bb8bdb00a617d4346877f0f0a1b540228aa50f061d04394800d0fbe018c08d8065104a11040454065886e37b2031c5f50d1a1e1436a8ce501f601243bf874d0aca0bbc1d987830e821e044ee87b90f6a1ecc2df8035086e019412f80630971011600a8bdb005e0112029c00d0fbe00546a580431032219c0298cf309d2111c009885c80a71e7443380430f061e143a086d519ca1eec017811b109e34fc21b8134806b01243bf877d0e9a1c042b38565047208ec1d982ef036a044c04d8ad0802f000c00b86a7006a005422e894f1f1900d60298005002e00d40548003003e061c35380570086016c0248067001a35fa033c0150126036c04384cb00ce1984438879b181223bc4154067802a1e243ea8c0911de019a029c0170006007c00a817900323e3201ac0170d4e03e200bc0430006007c00a8017088e00b4014800d005e1fcc3fb80530fe1007e6a58014802f015c0218003002a005c00f802d001a046c01a87f30fbe1fdc036885f10361e7c3de81d7039a21a2036c7f700a71fb40dd87e114c61ea201ac459129a014c1c9402d80063e3200fc01508b2006e0148f8c802f015c55287f70086016c00186710092005400b86b9003616c400c808d0442021c03380e51345006635c8aaf0031005e02b8aa50fee010c02d8003000a0124717877f0e9a350c6c186610fe6353400687df002e16cc0ee401780922a94717877f0e9a350c051878113ba16fc3be87550e261c043948783019e3a3431b89910c6a0df41bd8b2b04de165c36481d1130620940bd86c70132141c00f8b1b0059000e02180050092) (ReplayFast.packedGroup 6 0x1ea4004878b121219a433687e5085a113432d87eb0fea1a9c00687f70376019c67287ed04221c32013c0010012001c00c87c50462242406a4021800e00640008009136608c40108043086100860048007000200644d9823100560172003c0190012001c67581c6800f006400386b90fea196c3f2802714ed001e00c800700861fd456b8e4a800f006400880210046000401787ed0a6e001c3348ad7120a237401e87e5041e051432d81190fea24fc5fb862a805f00647c28027142d006600c801f0cb61f940e08251005d0066000800902ba00cc318803f007600643f080130fea1a9c01c87e511de007402f40398fd21fac00087a900121e2c0e1866313621f1439d8745001a1c4c36a87df08d6339411a8742803300fc01980090f161f9c3f5843702ba00643f2865b0fea06dc77840198c621acc00882ab13762efc01d87e900021ea447787e30b1e00643fa84910129006635988ef00220aac01d80010ce200e40318018807f00cc3188001001200fc3fa8015009200740db8045007101363f087f700021ea4004804d0f15012601f87f50fee00cc0ae87eb00021ea4004878b009200340db87e1009b06ec69c8a8a809718c43f587e700021ea400487e300be1ae455387f11efa09aa024c7f5006618c40008009008a00e402f4045925601cc477403f8ce2390432d87e5006618c400986710fee1fac3f38011004200043d480090f1614dc06f87e30b1e0f4c11287f114ee088c0c68c15067e128c0aa81f3013215d404285ef011500ce3f9802580861fd42228e0a802300540128011125623bc11186b91c15004601280110fc600cc3e2865d00731f143f980010f521f8c2c780090f16002c3fa801f0d722a9c3f5805b088219843f685370cce2b5c05e8111060a101418c807b11fe0992019c025006606dc3fa403380221fcc01280270fce084c0ae87eb07a600243c58441044600043d4858f0016368c29b8c151bd607bc3fb832306ae1c5c38d871911f20c9439f875b017603ac079402784462422012c01100020024012801f0cb61f9422a802f01a60f9c14880970a6e19b40138231019209dc040818d049e0ad41678d74805f00ac3f187f300121e2c3f384390186007c32d87e508aa1fdc33880010f521f843368231005e1fa402c878104223902017c0090002007c32d87e508aa19b411887a90f16002c33880c30fc2075c1da8f1708960c1416e820100d202741fe81bb0e1a0afa015c01f0cb61f9422a8009000224ac118804f1b45009600887f300021ea43f081d70012003c3c587eb00261fd401587e5004a0234495845903261f9c11887f7001a1f7c0dd81970c49009601587e500221fcc00087a9004a1fb42c587eb0fc200243c587e300be058c22383e7099202942128f7d12fa22da015cf35004b004400a801d8002004c3fa80ad00b61fcc004800f003a094c22c819d192100763f080090f161fac07d80010f521f8c11f844107a608443b0873f0082143c1f3815c80271fac0008009076a1f843f9800f0f521e2c338865b0fca368c29b80330fc6002c22083d304aa01ac24885ef0fd208fc1f4807e8023010c46a87f51b46010c3fa865b0fca000400480d7021214dc03b8abb1a22111c08883ff004a35c2000c001002600443f180150002046c3e28459030227ea008c011001200741a7802b08ca0762015c011003a0574004878b0fd61f9c21b83d3000200ac3fa817d0fc203ec28787450daa1ce447c834f029e00bc09c853700721a9c3fb8169010e31843f487f101ee01e201cc009000200ac3fa817d005e04e40f187c50a6e00741a78103002205743c587eb0fce10dc1e987e101f6143c3a286d50e7223e439d87550e2618c4334806f009a1fa43f8805b0142195c047862105ca098c3ef8da101a209742db829516562af4162816503aa156413985b100fa11b2017c001003a0d3c0a7802b0fea05f400887ed005e267403780390a7e07c4024804480731fb42c48011003a0574004878b0fd61f9c21b83d300561fd40be87e101f6143c39f89dd0c62016c230402f803a00440ae80090f161fac3f3843707a600ac3fa817d0fc203ec287873911f21a9c3fb86250fbe00347c2402b8ce2390432d87e5000204e453b401d803a1fd432d87e50cba111c01c401d805e00fc50c40138fe6010c0864011803e19c432d87e508aa01b2000c00100221fac00f845511f629da008c0010fde140c009801104563d74028892b0fe605743f387e3003a00ac3fa401d892212240a440118026000400e801102361f14245805513f50046004878b003a1f9c21b850302ba1f8407d87ef0fc60044021804b0fe5004600480111c16089c6fa8e40803b004c2458001001200bc0328004802700743fa8a7700260644000406d91f6382a032c00100ca1fd2009c0090f16004c3f080fb003a1fd4281800102ba1f9c21b850b0e7a1ca46f68065823629da009c503000200243c5822b1eba014449587f302ba1f9c3f18013138a2b92028c22b1212000201cc8fb0f890076004878b000200bc3f384370a06057402187f30fde00ac3f0801d01f6046c02587e28057000401787e700861fcc004822b0d722a9c4958092803b1f14004878b000200bc3f384370a0605743f080fb0a161cf439c872911f237b447786a70fee3ddc04f89fa80031f9460587e50002)) (q (ReplayFast.packedGroup 5 0x1fac34380050fd2125c3bf874d0c061e1436a87830e822b5400a80090f16003c2458a25032a005c3f0804d19ca1d0c547800d053a2a7c13387c4802f002c3fa80138006006a008c0291f09003e00587f50006006c003800b0fea010c3f9801f0fd61a1c00287e9092e1e1436a878113ba1fbc2fa80010f52000c3f6858100121e2c3f089a5133e1d0a002c00b0fea00540008009008e12a402b800508b22c34189814113dd001600587f500861fcc00f8003002a001c00480050095002e6d1800380061f140088e08800700240008007002a0044001800f0fc61e2c00987e708721fbc19487a90b0e002c3fa80170fe607043b287eb02ba1f841da80fb182207dc39c86e70e2e1fa428581eb1652122c62940178012000400380150022000c00787e30f16004c3f384390fee1fbc21084890fd21fac1f484550896026c13b8203010206ac15e40138022382c00a8007001200040088003001e004c016841f12fa01840028a290632242410c87f70fde1ea43c582230fc2005c09d82b1042a36640b9825b0fbe06ec3f88c1f0e221fcc07d8090802f1f8424580090002001c00a80110006003c3f187f70f1612c466487eb15aa03ec22082790542142a009c90907ce111c1ea8411041603c2007c00f1256116418b8083006a0dc411883e70666345c1018b468007005400380090002003c06180030fc6116418b8ce7006a2bdc5c783a31809000e00887f501861fac01d87e90922005400387ef00261abc56b87e702ba2f3c3938713000611a2009c0010f52001c3f787f5002a00243c587f300a6382a008c015000e1fbc0048001001e1ea43c586710086007c3f987eb00261f8c008803b0fd209d43f38005050e01d2009c671003e010c05f8459062e0a1c0ce840c802319c400f87eb00121e2c3f1844100861fcc3fb8015000e1fbc00880050fce05744e940118ce2007c3f580430fe61fdc00380150fde00243c5848b09522b5412c4007804a008400c801100460024013802b002e1f9422383e7000e1fac06984e70522078413b8bed0a6e020409280dd031a0af415a8071081603fa003c019002e1f941f384470056009c01087e300021ea401287f30b1e001c3f080090f16140c02080a5002600743878f7d0fea339401881930375005e01380250fe600043d480090f1600843f1800b000e1f8400c84170022034432d843f0fea007c00687eb0fbe00bc375870d0e7e005c3a183550dca097c575402f80421f8c01287f30cb6007c3f583d300121e2c21f80070fc200043d481d70b1e002c4ee86d10e3608444c7894506b2152c3f6402b804e00943f980210fc6001c3f080190002) (ReplayFast.packedGroup 3 0x6390400287f701861fac00387ef00021ea400187ed0b020054004878b00861a9c3f9800b08b219ac10c800f016a132400887e10462075c07d800d03ea2f4c3ef805b1efa2de45198eeb0d021d843b1848b0e821b54547820719c9004600a800b08b2004a007c0050fee1a9c00a800b08b219ac00187ed000e000400480110d4e08c400681f5006d002e02187f3000a1fdc35380c30fd600ec3f48015000e1fbc00087a900121e2c3f1827514090016001801500161fd400f80430fe6001422384590095001600387ef00021ea400187ed00161fd402187f3003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1672692 : (runProg 6 (evenMask 217) (s1672692,get4 s1672692 0) p1672692).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h58 h60 h64 h91 h116 h122 h123 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u124 := (R (R (R Z4074 u27 27) u60 60) u91 91)
  have good : Claims4 f s1672692 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4081,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1298,Z2150,Z2823⟩,⟨⟨Z562,Z4157,Z562,Z562⟩,Z1520,(R Z2323 u125 125),(R (R Z3207 u122 122) u125 125)⟩,⟨Z775,(R u65 Z1685 65),Z2433,Z3591⟩,⟨Z1035,Z1879,Z2651,Z3884⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4101,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1412,Z2214,Z2849⟩,⟨Z612,Z1550,Z2357,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u65 Z834 65),(R Z1744 u66 66),Z2472,Z3661⟩,⟨(R u70 Z1093 70),(R u70 Z1944 70),Z2736,Z4028⟩⟩,⟨⟨⟨Z421,Z4118,Z421,Z421⟩,Z1457,Z2241,Z2888⟩,⟨(R u70 Z668 70),(R Z1610 u64 64),Z2377,(R u124 Z3308 124)⟩,⟨(R Z895 u66 66),Z1786,(R u121 Z2528 121),Z3762⟩,⟨(R u71 Z1148 71),(R u71 Z2000 71),Z2768,Z4046⟩⟩,⟨⟨⟨Z474,Z4136,Z474,Z474⟩,Z1484,(R u124 Z2268 124),(R u58 (R u57 Z2955 57) 58)⟩,⟨(R u71 Z721 71),Z1630,Z2411,Z3384⟩,⟨Z976,Z1830,Z2594,Z3831⟩,⟨Z1198,(R Z2061 u72 72),Z2797,(R (R Z4064 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4086,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1307,Z2158,Z2835⟩,⟨⟨Z571,Z4163,Z571,Z571⟩,Z1526,(R Z2328 u125 125),Z3231⟩,⟨(R Z787 u72 72),Z1721,(R Z2456 u64 64),Z3603⟩,⟨Z1043,Z1886,Z2659,Z4016⟩⟩,⟨⟨⟨Z368,Z4105,Z368,Z368⟩,(R u124 Z1417 124),(R Z2221 u123 123),Z2855⟩,⟨Z619,Z1569,Z2361,Z3292⟩,⟨Z845,Z1754,Z2479,Z3719⟩,⟨(R u70 Z1100 70),(R u70 Z1950 70),(R Z2748 u125 125),(R (R Z4033 u27 27) u91 91)⟩⟩,⟨⟨⟨Z453,Z4123,Z453,Z453⟩,Z1465,Z2253,(R Z2907 u116 116)⟩,⟨(R u70 Z676 70),Z1615,Z2382,Z3318⟩,⟨Z905,(R Z1796 u67 67),Z2537,Z3784⟩,⟨(R u71 Z1155 71),Z2005,Z2783,Z4051⟩⟩,⟨⟨⟨(R (R Z500 u3 3) u27 27),Z4142,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,Z1507,(R (R Z2297 u41 41) u61 61),(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124)⟩,⟨(R u71 Z729 71),Z1638,Z2416,Z3434⟩,⟨Z988,Z1843,(R (R Z2620 u49 49) u59 59),Z3866⟩,⟨Z1207,(R u121 Z2096 121),Z2803,(R (R Z4068 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4092,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R Z1318 u122 122),(R Z2167 u122 122),Z2839⟩,⟨Z578,Z1533,Z2332,(R (R Z3235 u61 61) u64 64)⟩,⟨Z792,Z1727,(R Z2461 u64 64),Z3619⟩,⟨(R Z1053 u69 69),(R Z1900 u69 69),Z2700,Z4020⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4109,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1422 u91 91),Z2225,Z2859⟩,⟨(R Z628 u69 69),(R Z1581 u91 91),Z2366,(R u124 Z3296 124)⟩,⟨Z878,Z1773,Z2485,Z3735⟩,⟨Z1110,(R u7 Z1965 7),Z2753,Z4037⟩⟩,⟨⟨⟨Z460,Z4127,Z460,Z460⟩,(R Z1476 u125 125),Z2258,(R u121 Z2942 121)⟩,⟨Z686,Z1620,Z2388,Z3335⟩,⟨Z931,Z1805,Z2574,Z3791⟩,⟨Z1172,Z2025,Z2787,Z4055⟩⟩,⟨⟨⟨(R (R Z521 u67 67) u91 91),Z4147,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,Z1511,Z2306,Z3158⟩,⟨Z739,(R u65 Z1670 65),Z2422,Z3445⟩,⟨(R Z1002 u116 116),(R Z1849 u116 116),Z2639,Z3875⟩,⟨(R Z1214 u72 72),(R u121 Z2104 121),Z2807,(R (R Z4072 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4096,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1375,(R (R Z2191 u41 41) u59 59),Z2844⟩,⟨Z596,Z1538,Z2342,Z3246⟩,⟨(R u65 Z826 65),Z1736,Z2466,Z3654⟩,⟨(R u6 Z1077 6),(R u70 Z1935 70),(R Z2724 u61 61),Z4024⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4114,(R u65 Z408 65),(R u65 Z408 65)⟩,(R (R Z1450 u25 25) u61 61),Z2232,(R Z2883 u64 64)⟩,⟨(R u6 Z651 6),(R Z1586 u91 91),Z2371,(R u124 Z3303 124)⟩,⟨Z886,Z1778,(R u121 Z2519 121),Z3758⟩,⟨(R u71 Z1139 71),(R u71 Z1993 71),Z2757,Z4041⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4132,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1480 u125 125),(R u124 Z2263 124),(R u58 (R u57 Z2951 57) 58)⟩,⟨Z709,Z1624,Z2399,Z3372⟩,⟨(R (R Z949 u67 67) u91 91),Z1825,(R (R Z2589 u116 116) u122 122),Z3826⟩,⟨(R Z1184 u8 8),Z2045,Z2792,Z4059⟩⟩,⟨⟨⟨Z527,Z4152,Z527,Z527⟩,Z1516,Z2313,Z3200⟩,⟨Z755,(R u65 Z1679 65),Z2429,Z3514⟩,⟨Z1019,Z1860,(R (R Z2645 u116 116) u123 123),Z3880⟩,⟨(R u121 Z1260 121),Z2112,Z2813,Z4077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4082,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1301,Z2152,Z2824⟩,⟨⟨Z567,Z4158,Z567,Z567⟩,Z1522,(R Z2325 u125 125),(R (R Z3209 u122 122) u125 125)⟩,⟨Z781,Z1687,Z2435,Z3593⟩,⟨Z1037,Z1880,Z2653,Z3885⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4102,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u124 Z1414 124),(R Z2217 u123 123),Z2850⟩,⟨Z613,Z1562,Z2358,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u65 Z835 65),Z1746,Z2474,Z3710⟩,⟨(R u70 Z1095 70),(R u70 Z1946 70),Z2738,Z4030⟩⟩,⟨⟨⟨Z437,Z4119,Z437,Z437⟩,Z1459,Z2250,Z2894⟩,⟨(R u70 Z670 70),(R Z1612 u64 64),Z2378,(R u124 Z3309 124)⟩,⟨(R Z896 u66 66),Z1789,(R u121 Z2529 121),Z3763⟩,⟨(R u71 Z1150 71),(R u71 Z2002 71),Z2780,Z4047⟩⟩,⟨⟨⟨Z478,Z4139,Z478,Z478⟩,Z1485,(R u124 Z2269 124),(R u58 (R u57 Z2956 57) 58)⟩,⟨(R u71 Z723 71),Z1635,Z2412,Z3408⟩,⟨Z977,Z1832,Z2613,Z3832⟩,⟨Z1200,(R Z2062 u72 72),Z2800,(R (R Z4065 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨Z161,Z4088,Z161,Z161⟩,Z1309,Z2161,Z2836⟩,⟨⟨Z574,Z4164,Z574,Z574⟩,Z1528,Z2329,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R Z789 u72 72),Z1722,(R Z2458 u64 64),Z3616⟩,⟨Z1045,Z1889,Z2660,(R (R Z4017 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4106,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u124 Z1419 124),(R Z2222 u123 123),Z2856⟩,⟨Z622,Z1570,Z2362,Z3293⟩,⟨Z873,Z1760,Z2482,Z3721⟩,⟨(R u70 Z1102 70),(R u70 Z1951 70),(R Z2750 u125 125),Z4034⟩⟩,⟨⟨⟨Z454,Z4124,Z454,Z454⟩,Z1466,Z2254,(R Z2908 u116 116)⟩,⟨(R u70 Z677 70),Z1617,Z2383,Z3319⟩,⟨Z911,(R Z1797 u67 67),Z2560,Z3786⟩,⟨(R u71 Z1156 71),Z2019,Z2784,Z4052⟩⟩,⟨⟨⟨Z504,Z4143,Z504,Z504⟩,Z1508,(R (R Z2299 u41 41) u61 61),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨(R u71 Z730 71),Z1639,Z2419,Z3436⟩,⟨(R Z999 u116 116),(R Z1846 u116 116),Z2632,Z3868⟩,⟨(R Z1210 u72 72),(R u121 Z2098 121),Z2804,(R (R Z4069 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4093,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R Z1319 u122 122),(R Z2168 u122 122),Z2840⟩,⟨Z579,Z1534,Z2333,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u1 Z804 1),Z1730,Z2462,Z3620⟩,⟨(R Z1054 u69 69),(R Z1901 u69 69),Z2710,Z4021⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4111,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1428,Z2227,Z2878⟩,⟨(R Z630 u69 69),(R Z1582 u91 91),Z2367,(R u124 Z3297 124)⟩,⟨Z880,Z1774,Z2486,Z3737⟩,⟨(R u7 Z1116 7),(R u7 Z1971 7),Z2754,Z4038⟩⟩,⟨⟨⟨Z463,Z4128,Z463,Z463⟩,(R Z1477 u125 125),(R u124 Z2259 124),(R u121 Z2943 121)⟩,⟨(R u7 Z694 7),Z1621,Z2389,Z3337⟩,⟨Z937,Z1820,Z2577,Z3801⟩,⟨Z1176,Z2028,Z2788,Z4056⟩⟩,⟨⟨⟨(R (R Z524 u67 67) u91 91),Z4148,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,Z1512,Z2307,(R (R Z3182 u61 61) u64 64)⟩,⟨Z746,(R u65 Z1673 65),Z2424,Z3467⟩,⟨(R Z1003 u116 116),(R Z1850 u116 116),(R (R Z2641 u116 116) u123 123),Z3876⟩,⟨(R u121 Z1249 121),(R u121 Z2106 121),Z2808,(R (R Z4073 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4097,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1386,(R (R Z2193 u41 41) u59 59),Z2845⟩,⟨Z599,Z1543,Z2343,Z3247⟩,⟨(R u65 Z828 65),(R Z1741 u66 66),Z2469,Z3656⟩,⟨(R u70 Z1086 70),(R u70 Z1938 70),(R (R Z2726 u49 49) u61 61),Z4025⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4115,(R u65 Z411 65),(R u65 Z411 65)⟩,(R (R Z1451 u25 25) u61 61),Z2234,(R Z2884 u64 64)⟩,⟨(R u70 Z661 70),Z1587,Z2372,Z3304⟩,⟨Z889,Z1780,(R u121 Z2522 121),Z3759⟩,⟨(R u71 Z1142 71),(R u71 Z1994 71),Z2758,Z4042⟩⟩,⟨⟨⟨(R Z471 u66 66),Z4133,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1481,Z2264,(R u58 (R u57 Z2952 57) 58)⟩,⟨(R u71 Z714 71),Z1625,Z2401,Z3373⟩,⟨(R (R Z950 u67 67) u91 91),Z1826,(R (R Z2591 u116 116) u122 122),Z3828⟩,⟨Z1191,Z2051,Z2793,Z4061⟩⟩,⟨⟨⟨Z552,Z4153,Z552,Z552⟩,Z1517,Z2315,Z3204⟩,⟨Z758,(R u65 Z1681 65),Z2430,Z3515⟩,⟨Z1022,Z1866,(R Z2646 u123 123),Z3881⟩,⟨(R u121 Z1261 121),Z2117,Z2814,Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4083,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1303,Z2154,Z2833⟩,⟨⟨Z568,Z4160,Z568,Z568⟩,Z1523,(R Z2326 u125 125),(R Z3210 u122 122)⟩,⟨Z784,Z1693,Z2444,Z3595⟩,⟨Z1039,Z1883,Z2654,Z3886⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4103,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1415,(R Z2219 u123 123),Z2853⟩,⟨Z616,Z1563,Z2359,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u65 Z837 65),Z1751,Z2475,Z3716⟩,⟨(R u70 Z1097 70),(R u70 Z1947 70),Z2745,Z4031⟩⟩,⟨⟨⟨Z450,Z4121,Z450,Z450⟩,Z1460,Z2251,Z2901⟩,⟨(R u70 Z673 70),(R Z1613 u64 64),Z2379,Z3314⟩,⟨(R Z897 u66 66),(R Z1794 u67 67),(R u121 Z2531 121),Z3764⟩,⟨(R u71 Z1152 71),(R u71 Z2003 71),Z2781,(R (R Z4048 u27 27) u91 91)⟩⟩,⟨⟨⟨Z481,Z4140,Z481,Z481⟩,Z1492,Z2271,(R u124 Z3097 124)⟩,⟨(R u71 Z726 71),Z1636,Z2413,Z3424⟩,⟨Z979,Z1836,(R (R Z2615 u49 49) u59 59),Z3854⟩,⟨Z1202,(R Z2063 u72 72),Z2801,(R (R Z4066 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨Z187,Z4090,Z187,Z187⟩,Z1312,(R Z2164 u122 122),Z2837⟩,⟨⟨Z575,Z4167,Z575,Z575⟩,Z1529,Z2330,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R Z790 u72 72),Z1724,(R Z2459 u64 64),Z3617⟩,⟨Z1048,Z1892,Z2663,Z4018⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),Z4107,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R u124 Z1420 124),Z2223,Z2857⟩,⟨Z625,Z1575,Z2363,Z3294⟩,⟨Z875,Z1763,Z2483,Z3722⟩,⟨(R u70 Z1103 70),Z1952,(R Z2751 u125 125),Z4035⟩⟩,⟨⟨⟨Z457,Z4125,Z457,Z457⟩,Z1468,(R u124 Z2255 124),(R Z2910 u116 116)⟩,⟨(R u70 Z679 70),Z1618,Z2385,Z3320⟩,⟨Z925,(R Z1798 u67 67),(R Z2564 u49 49),Z3787⟩,⟨Z1158,Z2022,Z2785,Z4053⟩⟩,⟨⟨⟨Z507,Z4145,Z507,Z507⟩,Z1509,(R (R Z2302 u41 41) u61 61),(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124)⟩,⟨(R u71 Z732 71),Z1640,Z2420,Z3437⟩,⟨(R Z1000 u116 116),Z1847,Z2633,Z3873⟩,⟨(R Z1212 u72 72),(R u121 Z2100 121),Z2805,(R (R Z4070 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4094,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R Z1320 u122 122),(R Z2169 u122 122),Z2841⟩,⟨Z580,Z1536,Z2340,(R (R Z3237 u59 59) u61 61)⟩,⟨(R u65 Z821 65),Z1731,Z2464,Z3645⟩,⟨Z1057,(R u6 Z1921 6),(R (R Z2721 u49 49) u61 61),Z4022⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4112,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1431,Z2228,(R Z2880 u64 64)⟩,⟨Z633,(R Z1583 u91 91),Z2368,(R u124 Z3301 124)⟩,⟨Z882,Z1775,Z2487,Z3739⟩,⟨(R u7 Z1122 7),(R u71 Z1988 71),Z2755,Z4039⟩⟩,⟨⟨⟨Z466,Z4130,Z466,Z466⟩,(R Z1478 u125 125),(R u124 Z2261 124),(R u121 Z2944 121)⟩,⟨(R u7 Z697 7),Z1622,Z2394,Z3339⟩,⟨(R (R Z945 u67 67) u91 91),Z1823,Z2586,Z3803⟩,⟨Z1178,Z2039,Z2790,Z4057⟩⟩,⟨⟨⟨(R (R Z525 u67 67) u91 91),Z4149,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,Z1513,Z2309,Z3198⟩,⟨Z749,(R u65 Z1675 65),Z2425,Z3510⟩,⟨Z1004,(R Z1851 u116 116),(R (R Z2642 u116 116) u123 123),Z3877⟩,⟨(R u121 Z1251 121),(R u121 Z2107 121),Z2811,(R (R Z4075 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4098,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1387,Z2201,Z2846⟩,⟨(R Z601 u5 5),Z1544,Z2345,Z3257⟩,⟨(R u65 Z830 65),(R Z1742 u66 66),Z2470,Z3658⟩,⟨(R u70 Z1089 70),(R u70 Z1940 70),Z2729,Z4026⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4116,(R u65 Z412 65),(R u65 Z412 65)⟩,(R (R Z1454 u25 25) u61 61),Z2236,(R Z2885 u64 64)⟩,⟨(R u70 Z664 70),Z1595,Z2374,Z3305⟩,⟨(R Z892 u66 66),Z1783,(R u121 Z2523 121),Z3760⟩,⟨(R u71 Z1144 71),(R u71 Z1997 71),Z2764,Z4043⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4134,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1482,(R u124 Z2265 124),(R u58 (R u57 Z2953 57) 58)⟩,⟨(R u71 Z717 71),Z1626,Z2409,Z3378⟩,⟨Z951,Z1827,(R Z2592 u122 122),Z3829⟩,⟨Z1194,(R Z2059 u72 72),Z2794,Z4062⟩⟩,⟨⟨⟨Z553,Z4154,Z553,Z553⟩,Z1518,Z2317,(R (R Z3205 u122 122) u125 125)⟩,⟨Z769,(R u65 Z1682 65),Z2431,Z3546⟩,⟨Z1032,Z1869,Z2648,Z3882⟩,⟨(R Z1263 u91 91),(R Z2139 u41 41),Z2817,Z4079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z4084,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1306,Z2156,Z2834⟩,⟨⟨Z569,Z4161,Z569,Z569⟩,Z1525,(R Z2327 u125 125),Z3211⟩,⟨(R Z786 u72 72),Z1707,Z2446,Z3596⟩,⟨Z1041,Z1884,Z2657,Z4015⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4104,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u124 Z1416 124),(R Z2220 u123 123),Z2854⟩,⟨Z618,Z1564,Z2360,(R u124 Z3291 124)⟩,⟨Z840,Z1752,Z2477,Z3718⟩,⟨(R u70 Z1099 70),(R u70 Z1949 70),(R Z2747 u125 125),Z4032⟩⟩,⟨⟨⟨Z451,Z4122,Z451,Z451⟩,Z1462,(R u124 Z2252 124),(R Z2906 u116 116)⟩,⟨(R u70 Z674 70),Z1614,Z2381,Z3317⟩,⟨Z898,(R Z1795 u67 67),(R u121 Z2532 121),Z3778⟩,⟨(R u71 Z1153 71),(R u71 Z2004 71),Z2782,Z4050⟩⟩,⟨⟨⟨Z487,Z4141,Z487,Z487⟩,Z1493,Z2285,(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124)⟩,⟨(R u71 Z727 71),Z1637,Z2415,Z3432⟩,⟨Z985,Z1840,(R (R Z2616 u49 49) u59 59),Z3861⟩,⟨Z1204,(R u121 Z2093 121),Z2802,(R (R Z4067 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4091,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R Z1317 u122 122),(R Z2166 u122 122),Z2838⟩,⟨Z577,Z1530,Z2331,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R Z791 u72 72),Z1725,(R Z2460 u64 64),Z3618⟩,⟨(R Z1051 u69 69),Z1895,Z2666,Z4019⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4108,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u124 Z1421 124),Z2224,Z2858⟩,⟨(R Z627 u69 69),Z1576,Z2365,(R u124 Z3295 124)⟩,⟨Z876,(R Z1769 u3 3),Z2484,Z3724⟩,⟨Z1105,Z1958,(R Z2752 u125 125),Z4036⟩⟩,⟨⟨⟨Z459,Z4126,Z459,Z459⟩,Z1471,(R u124 Z2257 124),(R Z2911 u116 116)⟩,⟨Z682,Z1619,Z2387,Z3333⟩,⟨Z928,Z1799,Z2573,Z3789⟩,⟨Z1170,Z2023,Z2786,Z4054⟩⟩,⟨⟨⟨Z513,Z4146,Z513,Z513⟩,Z1510,Z2304,(R u124 (R (R Z3103 u116 116) u123 123) 124)⟩,⟨Z735,(R u1 Z1653 1),Z2421,Z3439⟩,⟨(R Z1001 u116 116),(R Z1848 u116 116),Z2636,Z3874⟩,⟨(R Z1213 u72 72),(R u121 Z2102 121),Z2806,(R (R Z4071 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4095,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1321 u122 122),Z2170,Z2843⟩,⟨Z590,Z1537,Z2341,Z3245⟩,⟨(R u65 Z824 65),Z1733,Z2465,Z3652⟩,⟨(R u6 Z1073 6),(R u6 Z1925 6),(R (R Z2722 u49 49) u61 61),Z4023⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4113,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1442,Z2230,(R Z2881 u64 64)⟩,⟨(R u6 Z648 6),(R Z1585 u91 91),Z2369,(R u124 Z3302 124)⟩,⟨Z884,Z1777,(R u121 Z2516 121),Z3756⟩,⟨(R u7 Z1130 7),(R u71 Z1991 71),Z2756,Z4040⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4131,(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1479 u125 125),Z2262,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨(R u7 Z703 7),Z1623,Z2395,Z3341⟩,⟨(R (R Z948 u67 67) u91 91),Z1824,(R (R Z2588 u116 116) u122 122),Z3806⟩,⟨Z1181,Z2042,Z2791,Z4058⟩⟩,⟨⟨⟨(R (R Z526 u67 67) u91 91),Z4151,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,Z1514,Z2311,Z3199⟩,⟨Z752,(R u65 Z1676 65),Z2427,Z3512⟩,⟨Z1013,Z1852,(R (R Z2644 u116 116) u123 123),Z3878⟩,⟨(R u121 Z1252 121),(R u121 Z2109 121),Z2812,(R (R Z4076 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4100,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1392,Z2203,Z2847⟩,⟨Z610,Z1549,Z2356,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u65 Z832 65),(R Z1743 u66 66),Z2471,Z3660⟩,⟨(R u70 Z1091 70),(R u70 Z1941 70),Z2730,Z4027⟩⟩,⟨⟨⟨Z417,Z4117,Z417,Z417⟩,Z1455,Z2238,Z2887⟩,⟨(R u70 Z667 70),(R Z1609 u64 64),Z2376,(R u124 Z3307 124)⟩,⟨(R Z894 u66 66),Z1784,(R u121 Z2525 121),Z3761⟩,⟨(R u71 Z1146 71),(R u71 Z1999 71),Z2765,Z4044⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4135,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1483,(R u124 Z2266 124),(R u58 (R u57 Z2954 57) 58)⟩,⟨(R u71 Z720 71),Z1628,Z2410,Z3382⟩,⟨Z975,Z1829,(R (R Z2593 u116 116) u122 122),Z3830⟩,⟨Z1196,(R Z2060 u72 72),Z2796,(R (R Z4063 u27 27) u91 91)⟩⟩,⟨⟨⟨Z556,Z4156,Z556,Z556⟩,Z1519,Z2320,(R (R Z3206 u122 122) u125 125)⟩,⟨Z772,(R u65 Z1684 65),Z2432,Z3589⟩,⟨Z1034,(R Z1875 u5 5),Z2650,Z3883⟩,⟨Z1297,Z2145,Z2819,Z4080⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1672692 ok1672692)
