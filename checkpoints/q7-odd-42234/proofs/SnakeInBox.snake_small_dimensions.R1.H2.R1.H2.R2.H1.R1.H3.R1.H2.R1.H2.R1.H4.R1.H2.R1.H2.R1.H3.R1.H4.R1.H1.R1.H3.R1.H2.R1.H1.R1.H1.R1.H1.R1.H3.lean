import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s1835613 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3244321) (lf 286739) (lf 286739)) (lf 132504104607919) (lf 50033081278531) (lf 15772442787)) (node (node (lf 118207768879251) (lf 3285391) (lf 118207768879251) (lf 118207768879251)) (lf 12953526425) (lf 14430150867) (lf 131407546245291)) (node (node (lf 12684861589) (lf 119858847760436) (lf 12684861589) (lf 12684861589)) (lf 140200686117051) (lf 15101272277) (lf 140203773485231)) (node (node (lf 56628540137507) (lf 123159664394326) (lf 56628540137507) (lf 56628540137507)) (lf 125907840311491) (lf 53332690001999) (lf 210015244632158))) (node (node (node (lf 148439304618014) (lf 3309885) (lf 148439304618014) (lf 148439304618014)) (lf 1482805) (lf 1679437) (lf 1044961022799544484)) (node (node (lf 84628054252200188107194376) (lf 3441021) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 7010609527555859234970) (lf 121510330785989) (lf 62129722712109)) (node (node (lf 12819095703) (lf 126456051843126) (lf 12819095703) (lf 12819095703)) (lf 9371810785588751483038) (lf 1558297154224209946) (lf 132507192107241)) (node (node (lf 129204361732267) (lf 128657893703776) (lf 129204361732267) (lf 129204361732267)) (lf 56630687899719) (lf 140202699612375) (lf 141304359002353))) (node (node (node (lf 12013756563) (lf 3178833) (lf 12013756563) (lf 12013756563)) (lf 1396149973103861798) (lf 5302214727) (lf 131407143526567)) (node (node (lf 7969822190145161576584) (lf 109961363914776) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916399665325) (lf 12617996333166656798742) (lf 132507057823917)) (node (node (lf 123708011454623) (lf 139650460008506) (lf 123708011454623) (lf 123708011454623)) (lf 106115691323553) (lf 1810525) (lf 1859763)) (node (node (lf 11879686315) (lf 138554572243056) (lf 11879686315) (lf 11879686315)) (lf 963883583378350274) (lf 12986944728738600517664) (lf 17248821441))) (node (node (node (lf 810733705035423890) (lf 3440993) (lf 810733705035423890) (lf 810733705035423890)) (lf 855785096552431766) (lf 62127843418185) (lf 16175145191)) (node (node (lf 120409073901723) (lf 1736788) (lf 120409073901723) (lf 120409073901723)) (lf 9298010295745849426076) (lf 53332287348809) (lf 69826438324327)) (node (node (lf 12013854883) (lf 125357748158536) (lf 12013854883) (lf 12013854883)) (lf 5033746499) (lf 139103053766813) (lf 17181638840)) (node (lf 11879702695) (lf 119311039013063) (lf 141302345474209) (lf 3244301)))) (node (node (node (node (lf 1597603) (lf 3211569) (lf 1597603) (lf 1597603)) (lf 131954281685166) (lf 113813212455107) (lf 130307766132963)) (node (node (lf 100615985488019) (lf 3457393) (lf 100615985488019) (lf 100615985488019)) (lf 1414164371881811994) (lf 14698602707) (lf 131407411962027)) (node (node (lf 1302559) (lf 128654940913716) (lf 1302559) (lf 1302559)) (lf 140200686117039) (lf 14564368537) (lf 9372026984762366017710)) (node (node (lf 127005338427555) (lf 131955757547606) (lf 127005338427555) (lf 127005338427555)) (lf 125908377215173) (lf 52232909938719) (lf 1720444884026638398))) (node (node (node (lf 13825851550) (lf 3473729) (lf 13825851550) (lf 13825851550)) (lf 103915996995733) (lf 13758980293) (lf 61029808136231)) (node (node (lf 101715094462601) (lf 3359103) (lf 101715094462601) (lf 101715094462601)) (lf 846779546229620890) (lf 121510599237781) (lf 62129722662957)) (node (node (lf 1318945) (lf 139650191573046) (lf 1318945) (lf 1318945)) (lf 35738356162593) (lf 121510733439179) (lf 132507192074417)) (node (node (lf 102816082649251) (lf 126459138850916) (lf 102816082649251) (lf 102816082649251)) (lf 12027664488512367419458) (lf 140202699579599) (lf 17249067233))) (node (node (node (lf 46731190542357) (lf 3408215) (lf 46731190542357) (lf 46731190542357)) (lf 101717107957927) (lf 14966989007) (lf 1071984270166999206)) (node (node (lf 50031738724379) (lf 123155503644696) (lf 50031738724379) (lf 50031738724379)) (lf 139100906021021) (lf 122609976631495) (lf 139104127590573)) (node (node (lf 864779649745649816) (lf 119859653066816) (lf 864779649745649816) (lf 864779649745649816)) (lf 106115557171361) (lf 68725718605909) (lf 1024085)) (node (lf 11879686309) (lf 1035945575865442498) (lf 123710025212121) (lf 3187075))) (node (node (node (lf 954862087519273109) (lf 3539297) (lf 954862087519273109) (lf 954862087519273109)) (lf 31339772813337) (lf 123709085573325) (lf 132506789388489)) (node (node (lf 981886983952629915) (lf 1867876) (lf 981886983952629915) (lf 981886983952629915)) (lf 35738356244511) (lf 53332287332377) (lf 140203907735787)) (node (node (lf 8338730055520019054755) (lf 138551887888456) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 15235326147) (lf 139103322218701) (lf 8389500989)) (node (lf 12819226795) (lf 119311039013061) (lf 9445746397716005191840) (lf 3211535)))) (node (node (node (node (lf 17717329929) (lf 3473719) (lf 17717329929) (lf 17717329929)) (lf 12148170915) (lf 129206375243971) (lf 130307497681061)) (node (node (lf 819742003801809042) (lf 3228021) (lf 819742003801809042) (lf 819742003801809042)) (lf 105016045559963) (lf 14698569875) (lf 1071986469458690218)) (node (node (lf 86441664369572614550798358) (lf 102266795671606) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 140200551866551) (lf 8265118743802991411352) (lf 9372022478413690945710)) (node (node (lf 126455515504802) (lf 125358956118106) (lf 126455515504802) (lf 126455515504802)) (lf 1026937276696404162) (lf 140202833862875) (lf 141304358756543))) (node (node (node (lf 1234000593027235859) (lf 3162439) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 101716973625493) (lf 14832771277) (lf 13208364209916567142438)) (node (node (lf 119307817394325) (lf 3473791) (lf 119307817394325) (lf 119307817394325)) (lf 35738222026797) (lf 990910679573217428) (lf 132507057873069)) (node (node (lf 35736342732825) (lf 117660227125306) (lf 35736342732825) (lf 35736342732825)) (lf 11806208974138999439392) (lf 122610245066907) (lf 141303419314353)) (node (node (lf 837765199746654370) (lf 139653278580836) (lf 837765199746654370) (lf 837765199746654370)) (lf 127007083520195) (lf 9371954918371161194654) (lf 17249050865))) (node (node (node (lf 117108257235091) (lf 3539287) (lf 117108257235091) (lf 117108257235091)) (lf 101717107859607) (lf 16040714443) (lf 1908841)) (node (node (lf 87421711769747) (lf 131951596797976) (lf 87421711769747) (lf 87421711769747)) (lf 139101174472877) (lf 999917878962176150) (lf 9298240007368015970476)) (node (node (lf 1008911880453062808) (lf 128655746220096) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 106115288670369) (lf 123709890978005) (lf 696373)) (node (lf 15906218149) (lf 40136939708425) (lf 141302345490649) (lf 3449251))) (node (node (node (lf 30238650343447) (lf 3408231) (lf 30238650343447) (lf 30238650343447)) (lf 101717107974297) (lf 132505178579145) (lf 1925227)) (node (node (lf 6241394717) (lf 2064508) (lf 6241394717) (lf 6241394717)) (lf 69823350956087) (lf 119311441764553) (lf 132507192058063)) (node (node (lf 125906229436579) (lf 123159530176596) (lf 125906229436579) (lf 125906229436579)) (lf 14161633475) (lf 9298167940976811344076) (lf 141304224522429)) (node (lf 16040583343) (lf 8560262142083443769540) (lf 15504023779) (lf 3227925)))) (node (node (node (node (lf 1417373) (lf 3391803) (lf 1417373) (lf 1417373)) (lf 12282388627) (lf 129207314800843) (lf 128108474179749)) (node (node (lf 963870386419851410) (lf 3219847) (lf 963870386419851410) (lf 963870386419851410)) (lf 105015911276715) (lf 12544200349672429617172) (lf 1941613)) (node (node (lf 14966595743) (lf 117659958689846) (lf 14966595743) (lf 14966595743)) (lf 140200551833759) (lf 52232909840411) (lf 13577312605488510992464)) (node (node (lf 58827831877675) (lf 138553095848026) (lf 58827831877675) (lf 58827831877675)) (lf 47833655337027) (lf 123710025162911) (lf 140754602934462))) (node (node (node (lf 14161191059) (lf 3424585) (lf 14161191059) (lf 14161191059)) (lf 828761849185206420) (lf 15906611405) (lf 131407277777095)) (node (node (lf 6789122479188201341064) (lf 98966247473176) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115557187765) (lf 1761367) (lf 139104127639757)) (node (node (lf 10625612834976808796184) (lf 126456320278586) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 141300197744829) (lf 999920078253867162) (lf 9445818464107209818288)) (node (node (lf 1053944579064422562) (lf 139653412798566) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 118211393151171) (lf 1843297) (lf 141304224686273))) (node (node (node (lf 99516339658901) (lf 3490139) (lf 99516339658901) (lf 99516339658901)) (lf 105015642742935) (lf 8781650092566125297862) (lf 62129454227529)) (node (node (lf 120407060603027) (lf 1490998) (lf 120407060603027) (lf 120407060603027)) (lf 7084401006900703232156) (lf 1777753) (lf 69826572574827)) (node (node (lf 11476967587) (lf 116561655005256) (lf 11476967587) (lf 11476967587)) (lf 9445602264933595545760) (lf 121510733455565) (lf 17248755897)) (node (lf 3288719399) (lf 114912455614661) (lf 141302345490593) (lf 3178761))) (node (node (node (lf 47832446984211) (lf 3359083) (lf 47832446984211) (lf 47832446984211)) (lf 12416639129) (lf 1080978823360118984) (lf 1630363545496281130)) (node (node (lf 14832345243) (lf 105565196386356) (lf 14832345243) (lf 14832345243)) (lf 69823216705567) (lf 15101272279) (lf 140203773485287)) (node (node (lf 125356406513826) (lf 131955623329876) (lf 125356406513826) (lf 125356406513826)) (lf 55531042054213) (lf 9298167940976408625308) (lf 140754468700348)) (node (lf 62126769446957) (lf 8560262142083443769480) (lf 15772475619) (lf 3162395))))) (node (node (node (node (node (lf 141841429446674) (lf 3277089) (lf 141841429446674) (lf 141841429446674)) (lf 132504104607917) (lf 58829979639883) (lf 8634112179769926238370)) (node (node (lf 100615985504407) (lf 3375473) (lf 100615985504407) (lf 100615985504407)) (lf 864792845495992472) (lf 14698586323) (lf 130307900334251)) (node (node (lf 14832345237) (lf 123157382692916) (lf 14832345237) (lf 14832345237)) (lf 106115691372719) (lf 123709622493337) (lf 140203773452495)) (node (node (lf 56628540203047) (lf 125358687682646) (lf 56628540203047) (lf 56628540203047)) (lf 125908377182403) (lf 69825498701911) (lf 210015244632126))) (node (node (node (lf 1433759) (lf 3375425) (lf 1433759) (lf 1433759)) (lf 101716973740197) (lf 5436448843) (lf 1062975421309026468)) (node (node (lf 101715094462613) (lf 3473789) (lf 101715094462613) (lf 101715094462613)) (lf 855787295844221098) (lf 121510330785941) (lf 68726792478821)) (node (node (lf 14966579351) (lf 128655075131446) (lf 14966579351) (lf 14966579351)) (lf 9371810785588483047582) (lf 122610379350227) (lf 141303419363565)) (node (node (lf 102815948431523) (lf 131956428636256) (lf 102815948431523) (lf 102815948431523)) (lf 47834057990211) (lf 122610245099679) (lf 141304359002337))) (node (node (node (lf 14161240211) (lf 3211601) (lf 14161240211) (lf 14161240211)) (lf 1396149973103861782) (lf 6375989323) (lf 127008828350631)) (node (node (lf 7969822190145161560200) (lf 116558433779736) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916399665309) (lf 119311441748119) (lf 139104396091597)) (node (node (lf 123705863938201) (lf 109964048269376) (lf 123705863938201) (lf 123705863938201)) (lf 141300197744817) (lf 53332555817045) (lf 1728691)) (node (node (lf 11611234469) (lf 139654083887216) (lf 11611234469) (lf 11611234469)) (lf 1035941177416278210) (lf 12986944728738600452128) (lf 141303419248833))) (node (node (node (lf 954848893111279762) (lf 3473761) (lf 954848893111279762) (lf 954848893111279762)) (lf 855784546461073558) (lf 62128917192781) (lf 132506789404873)) (node (node (lf 120409073868947) (lf 1753174) (lf 120409073868947) (lf 120409073868947)) (lf 9298023808193998979228) (lf 53332287348761) (lf 61030076833839)) (node (node (lf 15235080355) (lf 126457259802696) (lf 15235080355) (lf 15235080355)) (lf 13356277955) (lf 123709890928845) (lf 15571026104)) (node (lf 12819243183) (lf 128107132035271) (lf 141302345441489) (lf 3260685)))) (node (node (node (node (lf 13020446866) (lf 3359031) (lf 13020446866) (lf 13020446866)) (lf 131954281685164) (lf 120410416455883) (lf 128108474425541)) (node (node (lf 118208171532435) (lf 3482023) (lf 118208171532435) (lf 118208171532435)) (lf 1414164371814563866) (lf 14430134467) (lf 131407411765419)) (node (node (lf 2214846491) (lf 131953475846196) (lf 2214846491) (lf 2214846491)) (lf 140200686117023) (lf 15101272265) (lf 8855513644349823500462)) (node (node (lf 127005875298467) (lf 138552827412566) (lf 127005875298467) (lf 127005875298467)) (lf 125908377247941) (lf 69825364418639) (lf 1720444884026638398))) (node (node (node (lf 1204243) (lf 3506497) (lf 1204243) (lf 1204243)) (lf 99517816152213) (lf 14832738507) (lf 1612349146718330950)) (node (node (lf 119309428007063) (lf 3383707) (lf 119309428007063) (lf 119309428007063)) (lf 855786745484361882) (lf 119311307415701) (lf 132507057873125)) (node (node (lf 35736342749209) (lf 105565599039546) (lf 35736342749209) (lf 35736342749209)) (lf 11806208975238779568176) (lf 121510733439131) (lf 141303419347177)) (node (node (lf 129204361715875) (lf 128658162139236) (lf 129204361715875) (lf 129204361715875)) (lf 12027736546106405347394) (lf 140202699579551) (lf 17249067201))) (node (node (node (lf 46732801155093) (lf 3424599) (lf 46732801155093) (lf 46732801155093)) (lf 101717107957911) (lf 16040730831) (lf 1044962122311188646)) (node (node (lf 50031738740763) (lf 125354526933016) (lf 50031738740763) (lf 50031738740763)) (lf 106115557138605) (lf 122609976631447) (lf 9298240007368016167116)) (node (node (lf 1008894837821505688) (lf 123158187999296) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 141300197728441) (lf 53332555767885) (lf 1024053)) (node (lf 12685025453) (lf 1646665) (lf 141302345490653) (lf 3195139))) (node (node (node (lf 1237015) (lf 3375461) (lf 1237015) (lf 1237015)) (lf 35737953558553) (lf 123709085573321) (lf 15638241481)) (node (node (lf 981886983818403986) (lf 1884262) (lf 981886983818403986) (lf 981886983818403986)) (lf 69823350956091) (lf 48933972287513) (lf 132507192090831)) (node (node (lf 1351717) (lf 139651399532616) (lf 1351717) (lf 1351717)) (lf 13624729795) (lf 139103322218653) (lf 1711436585126035516)) (node (lf 16040452267) (lf 128107132035269) (lf 9445746397716005126304) (lf 3244303)))) (node (node (node (node (lf 1245321) (lf 3506487) (lf 1245321) (lf 1245321)) (lf 12148170899) (lf 129207314784459) (lf 125909316706469)) (node (node (lf 963857191877664914) (lf 3252619) (lf 963857191877664914) (lf 963857191877664914)) (lf 103916399648939) (lf 8043744303020015894674) (lf 1071986469458493610)) (node (node (lf 10805829787) (lf 105565330604086) (lf 10805829787) (lf 10805829787)) (lf 140200551866543) (lf 1794139) (lf 1974385)) (node (node (lf 126456052375714) (lf 126458467762266) (lf 126456052375714) (lf 126456052375714)) (lf 1026937276964839618) (lf 123710025195679) (lf 140203773386943))) (node (node (node (lf 10134659219) (lf 3211591) (lf 10134659219) (lf 10134659219)) (lf 103915996881045) (lf 15906513101) (lf 1612349146650951718)) (node (node (lf 101715094446217) (lf 3506559) (lf 101715094446217) (lf 101715094446217)) (lf 35738222026781) (lf 972894631594852500) (lf 139104127639781)) (node (node (lf 53328528777241) (lf 119859250413626) (lf 53328528777241) (lf 53328528777241)) (lf 106115691421881) (lf 122610245001371) (lf 9445818464107210014928)) (node (node (lf 1053937981860438178) (lf 128658296356966) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 118211393167559) (lf 9371954918371161129118) (lf 17249050849))) (node (node (node (lf 99516339626131) (lf 3359067) (lf 99516339626131) (lf 99516339626131)) (lf 105015642841255) (lf 14966972615) (lf 62129454243941)) (node (node (lf 102815008792731) (lf 138548666662936) (lf 102815008792731) (lf 102815008792731)) (lf 139101174472861) (lf 972895731106496662) (lf 9298240007367613317292)) (node (node (lf 1335331) (lf 131954281152576) (lf 1335331) (lf 1335331)) (lf 141300197695649) (lf 123709890977997) (lf 1675407237814321204)) (node (lf 15906349229) (lf 99135754527527676485877828) (lf 123710025179297) (lf 3514795))) (node (node (node (lf 47830836387863) (lf 3424615) (lf 47830836387863) (lf 47830836387863)) (lf 12416639157) (lf 132506252353741) (lf 61030211084363)) (node (node (lf 10805813403) (lf 2080894) (lf 10805813403) (lf 10805813403)) (lf 69823350956063) (lf 14564384981) (lf 132507192058031)) (node (node (lf 125906229502117) (lf 125358553464916) (lf 125906229502117) (lf 125906229502117)) (lf 15235375299) (lf 8265136760400524181660) (lf 139104127525053)) (node (lf 8781505959783715651750) (lf 7969930299079227113608) (lf 15772459235) (lf 3375385)))) (node (node (node (node (lf 1679517) (lf 3440955) (lf 1679517) (lf 1679517)) (lf 12550824099) (lf 129207314768067) (lf 130307497435301)) (node (node (lf 1253401) (lf 3375485) (lf 1253401) (lf 1253401)) (lf 105015911276699) (lf 121510599237843) (lf 62129722712165)) (node (node (lf 10671579287) (lf 119858981978166) (lf 10671579287) (lf 10671579287)) (lf 7084410014100092207262) (lf 1558297154291458122) (lf 13577312605488510992432)) (node (node (lf 58827831894059) (lf 139652607492186) (lf 58827831894059) (lf 58827831894059)) (lf 56629748359235) (lf 140202833862863) (lf 1153061708313116862))) (node (node (node (lf 10403111059) (lf 3457353) (lf 10403111059) (lf 10403111059)) (lf 846776247694688404) (lf 8707854109071898132676) (lf 131407277777063)) (node (node (lf 7969714099905612644488) (lf 100065759117336) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115557187757) (lf 1540282755513507910) (lf 139104127639725)) (node (node (lf 88521357631641) (lf 128655343566906) (lf 88521357631641) (lf 88521357631641)) (lf 106115691389105) (lf 999920078253801626) (lf 9445818464106941382832)) (node (node (lf 1417261) (lf 131957099724906) (lf 1417261) (lf 1417261)) (lf 127007486173379) (lf 53332555800657) (lf 141304224555201))) (node (node (node (lf 117108525703317) (lf 3318163) (lf 117108525703317) (lf 117108525703317)) (lf 855785096552530086) (lf 1712209) (lf 132506789404901)) (node (node (lf 120409073885339) (lf 1523770) (lf 120409073885339) (lf 120409073885339)) (lf 9298023808194401697964) (lf 53332287348821) (lf 69826572574823)) (node (node (lf 12013838499) (lf 117661166649416) (lf 12013838499) (lf 12013838499)) (lf 9445602264933595480224) (lf 139103053766869) (lf 15638143161)) (node (lf 3154468903) (lf 119310502125765) (lf 123709890961617) (lf 3227913))) (node (node (node (lf 47832447049751) (lf 3391851) (lf 47832447049751) (lf 47832447049751)) (lf 106115288703129) (lf 1080987069898670284) (lf 1630363545428901930)) (node (node (lf 10805813397) (lf 109963242962996) (lf 10805813397) (lf 10805813397)) (lf 106115691405495) (lf 14564384969) (lf 131407411994831)) (node (node (lf 125356406571173) (lf 138552693194836) (lf 125356406571173) (lf 125356406571173)) (lf 117111478853827) (lf 1826911) (lf 1153060608667254972)) (node (lf 1369129474381430828) (lf 8560262142083443753096) (lf 15504007363) (lf 3244315))))) (node (node (node (node (node (lf 1335443) (lf 3211559) (lf 1335443) (lf 1335443)) (lf 105564995961004) (lf 58829979607107) (lf 1876069)) (node (node (lf 118208171548823) (lf 3408241) (lf 118208171548823) (lf 118208171548823)) (lf 1531963) (lf 14295916739) (lf 130307900137643)) (node (node (lf 14832607389) (lf 125356405981236) (lf 14832607389) (lf 14832607389)) (lf 106115691372703) (lf 14564368585) (lf 140203773452463)) (node (node (lf 1324114368627269666) (lf 126458199326806) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 117111747322053) (lf 53332690001951) (lf 210015244501054))) (node (node (node (lf 1695903) (lf 3408193) (lf 1695903) (lf 1695903)) (lf 101716973740181) (lf 7315497035) (lf 1062977070777794724)) (node (node (lf 119307280507029) (lf 3506557) (lf 119307280507029) (lf 119307280507029)) (lf 855787295844221082) (lf 117112149942421) (lf 68727060930661)) (node (node (lf 14966841503) (lf 131953610063926) (lf 14966841503) (lf 14966841503)) (lf 9371806279240076607646) (lf 122610379350219) (lf 132507192107217)) (node (node (lf 129204227498147) (lf 138553498501216) (lf 129204227498147) (lf 129204227498147)) (lf 56630687883331) (lf 140202699612367) (lf 141304359002305))) (node (node (node (lf 7748434236364146507923) (lf 3424597) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1396146674501730326) (lf 14027448523) (lf 131407143297191)) (node (node (lf 1269787) (lf 117657945423896) (lf 1269787) (lf 1269787)) (lf 139100906021045) (lf 122610110881991) (lf 139104396091565)) (node (node (lf 123708011454621) (lf 116561118134336) (lf 123708011454621) (lf 123708011454621)) (lf 141300197744801) (lf 68725987057755) (lf 15168323762)) (node (node (lf 12684992683) (lf 139654889193596) (lf 12684992683) (lf 12684992683)) (lf 1035945575462789314) (lf 12986944728738332016672) (lf 9482770506746634698944))) (node (node (node (lf 954862087250813074) (lf 3490145) (lf 954862087250813074) (lf 954862087250813074)) (lf 1515577) (lf 62128917192777) (lf 15638257865)) (node (node (lf 837756402579759250) (lf 1785946) (lf 837756402579759250) (lf 837756402579759250)) (lf 1564735) (lf 48934106505241) (lf 69826438291535)) (node (node (lf 12013887651) (lf 128656283091016) (lf 12013887651) (lf 12013887651)) (lf 13624713411) (lf 139103322218709) (lf 140753059381432)) (node (lf 16040468655) (lf 128107668906183) (lf 9445746397716005191888) (lf 3293453)))) (node (node (node (node (lf 1122313) (lf 3408183) (lf 1122313) (lf 1122313)) (lf 12282405043) (lf 129206509478091) (lf 128108474425509)) (node (node (lf 118209782145171) (lf 3506545) (lf 118209782145171) (lf 118209782145171)) (lf 105016045559987) (lf 14430134419) (lf 129207851638955)) (node (node (lf 2214846487) (lf 138550545711156) (lf 2214846487) (lf 2214846487)) (lf 105015911309487) (lf 15101272217) (lf 9372026984762365821102)) (node (node (lf 127005875364007) (lf 139652339056726) (lf 127005875364007) (lf 127005875364007)) (lf 954875284611965122) (lf 123710025195735) (lf 141304358887647))) (node (node (node (lf 1543675923) (lf 3522881) (lf 1543675923) (lf 1543675923)) (lf 103916265447589) (lf 15906480331) (lf 1612349146718330918)) (node (node (lf 88520954912905) (lf 3408255) (lf 88520954912905) (lf 88520954912905)) (lf 1548349) (lf 121510330671253) (lf 139104396091627)) (node (node (lf 53328528793625) (lf 109963645616186) (lf 53328528793625) (lf 53328528793625)) (lf 11806208975238779568160) (lf 121510733373595) (lf 132507057856689)) (node (node (lf 129205167055019) (lf 131956697071716) (lf 129205167055019) (lf 129205167055019)) (lf 113812943986883) (lf 9371954918371161194702) (lf 141304358904001))) (node (node (node (lf 10182981059645553156114) (lf 3473751) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 105015777091751) (lf 13893198023) (lf 1071984270166769830)) (node (node (lf 50031738707987) (lf 126454038577176) (lf 50031738707987) (lf 50031738707987)) (lf 106115557138589) (lf 122609976533143) (lf 9298240007368016167084)) (node (node (lf 1008911880453079196) (lf 125357211287616) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 141300197728433) (lf 68725987057749) (lf 827477)) (node (lf 15906250925) (lf 44535120453701) (lf 123710025212065) (lf 3219847))) (node (node (node (lf 30238247673875) (lf 3424613) (lf 30238247673875) (lf 30238247673875)) (lf 35737953542169) (lf 132506252353743) (lf 16175145161)) (node (node (lf 1286173) (lf 1917034) (lf 1286173) (lf 1286173)) (lf 35738356211759) (lf 53332287234073) (lf 132507192090799)) (node (node (lf 99517413499043) (lf 117661971955796) (lf 99517413499043) (lf 99517413499043)) (lf 14161600707) (lf 139103053717709) (lf 141304224653533)) (node (lf 12819226791) (lf 128107668906181) (lf 9445746397715736690848) (lf 3293455)))) (node (node (node (node (lf 1638537) (lf 3522871) (lf 1638537) (lf 1638537)) (lf 12550856883) (lf 120410416439491) (lf 130307766132933)) (node (node (lf 963870386017198226) (lf 3449251) (lf 963870386017198226) (lf 963870386017198226)) (lf 103916399648923) (lf 1744981) (lf 1062978719843958954)) (node (node (lf 10805829783) (lf 109963377180726) (lf 10805829783) (lf 10805829783)) (lf 140200551866527) (lf 52233044189259) (lf 62129722695729)) (node (node (lf 126456052433063) (lf 128657491050586) (lf 126456052433063) (lf 126456052433063)) (lf 1026937276964864197) (lf 123710025162959) (lf 140754603065566))) (node (node (node (lf 10403094675) (lf 3227975) (lf 10403094675) (lf 10403094675)) (lf 846777897163571364) (lf 14832738501) (lf 128108608643271)) (node (node (lf 119309428007061) (lf 3539327) (lf 119309428007061) (lf 119309428007061)) (lf 68723839311931) (lf 990909030104334484) (lf 130307900350669)) (node (node (lf 53330676293661) (lf 123157785346106) (lf 53330676293661) (lf 53330676293661)) (lf 106115691421873) (lf 120410684874907) (lf 9445818464107210014896)) (node (node (lf 1053944579064430763) (lf 131956831289446) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 127007486189767) (lf 9371954918370892693662) (lf 17249050817))) (node (node (node (lf 117108525670547) (lf 3391835) (lf 117108525670547) (lf 117108525670547)) (lf 105015642841239) (lf 16040714439) (lf 57731273498697)) (node (node (lf 120407194837147) (lf 139648178307096) (lf 120407194837147) (lf 120407194837147)) (lf 139100905971885) (lf 999917878962077846) (lf 1957999)) (node (node (lf 2886000675) (lf 138551351017536) (lf 2886000675) (lf 2886000675)) (lf 7121298999747529801888) (lf 139103322218715) (lf 17248887001)) (node (lf 8707709976289488486564) (lf 99135754527527676485877768) (lf 141302345490641) (lf 3547567))) (node (node (node (lf 47832447000599) (lf 3457383) (lf 47832447000599) (lf 47832447000599)) (lf 106115288719513) (lf 132506252353737) (lf 59930564976683)) (node (node (lf 10537361557) (lf 100067638165556) (lf 10537361557) (lf 10537361557)) (lf 69823216705591) (lf 119311441764505) (lf 140203907735759)) (node (node (lf 98967590576290) (lf 126458065109076) (lf 98967590576290) (lf 98967590576290)) (lf 8338874188302428700867) (lf 9298167940976811344028) (lf 140754468831452)) (node (lf 1450033) (lf 8560226109437932765320) (lf 15369789635) (lf 3424537)))) (node (node (node (node (lf 1679533) (lf 3506491) (lf 1679533) (lf 1679533)) (lf 12550824083) (lf 981897982156300482) (lf 1062977070778040516)) (node (node (lf 84626873552489231146975240) (lf 3391869) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 105015911211163) (lf 119311307530437) (lf 68727060930667)) (node (node (lf 12819095707) (lf 123157516910646) (lf 12819095707) (lf 12819095707)) (lf 9371810785588751548590) (lf 1558297154291458074) (lf 13577312605488242360368)) (node (node (lf 58827831861283) (lf 125359358771296) (lf 58827831861283) (lf 58827831861283)) (lf 47834058006599) (lf 140202833862815) (lf 140203706269886))) (node (node (node (lf 12013723795) (lf 3490121) (lf 12013723795) (lf 12013723795)) (lf 846777897163456660) (lf 1695823) (lf 128108608413863)) (node (node (lf 7969822190145161576596) (lf 102264782405656) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115557187741) (lf 1540282755513507862) (lf 139104396091621)) (node (node (lf 123705863954589) (lf 131953878499386) (lf 123705863954589) (lf 123705863954589)) (lf 106115691389089) (lf 990912328639266970) (lf 9445818463007429755056)) (node (node (lf 3288703019) (lf 138554169589866) (lf 3288703019) (lf 3288703019)) (lf 127008023044291) (lf 53332555800609) (lf 17248952545))) (node (node (node (lf 117110136316053) (lf 3375457) (lf 117110136316053) (lf 117110136316053)) (lf 855785096552530070) (lf 62128917192783) (lf 15638257893)) (node (node (lf 102815008776339) (lf 1572928) (lf 102815008776339) (lf 102815008776339)) (lf 9298023808194401697948) (lf 48934106603593) (lf 62129856897071)) (node (node (lf 15235063971) (lf 119860189937736) (lf 15235063971) (lf 15235063971)) (lf 9445602264933327044768) (lf 121510733455517) (lf 17181769944)) (node (lf 4228243495) (lf 128106595147973) (lf 123709890961569) (lf 3178765))) (node (node (node (lf 87421443301523) (lf 3441003) (lf 87421443301523) (lf 87421443301523)) (lf 12953526453) (lf 1080987069898670280) (lf 131407546245347)) (node (node (lf 12684894365) (lf 116560312827956) (lf 12684894365) (lf 12684894365)) (lf 106115691405487) (lf 119311441666201) (lf 131407411994799)) (node (node (lf 1368103) (lf 139652204838996) (lf 1368103) (lf 1368103)) (lf 125907571876035) (lf 53332690034775) (lf 139104060407996)) (node (lf 106114751783085) (lf 1663051) (lf 15504007331) (lf 3490079))))) (node (node (node (node (node (lf 1597587) (lf 3309863) (lf 1597587) (lf 1597587)) (lf 131953275027628) (lf 12175328513094859710530) (lf 13134568226422339960868)) (node (node (lf 118209782161559) (lf 3441009) (lf 118209782161559) (lf 118209782161559)) (lf 1414164371881812010) (lf 14295916691) (lf 131407411962059)) (node (node (lf 8117414157133615939732) (lf 126455917625396) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 140200686117047) (lf 119311307448473) (lf 9372026984762366017742)) (node (node (lf 100617059360931) (lf 128657222615126) (lf 100617059360931) (lf 100617059360931)) (lf 125907840344261) (lf 69825364451415) (lf 1720444884026638398))) (node (node (node (lf 1695919) (lf 3440961) (lf 1695919) (lf 1695919)) (lf 103915996995749) (lf 14027432139) (lf 1892455)) (node (node (lf 101715631349911) (lf 3539325) (lf 101715631349911) (lf 101715631349911)) (lf 855787295844155546) (lf 121510599237829) (lf 62129722662989)) (node (node (lf 8191210140627843104918) (lf 138550679928886) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1581121) (lf 122610379350171) (lf 141303419363561)) (node (node (lf 129205167038635) (lf 139653010145376) (lf 129205167038635) (lf 129205167038635)) (lf 56630687948871) (lf 140202699612319) (lf 17249067249))) (node (node (node (lf 1220629) (lf 3359063) (lf 1220629) (lf 1220629)) (lf 105015777091763) (lf 14027448519) (lf 1071984270166999238)) (node (node (lf 50029859676187) (lf 119856968712216) (lf 50029859676187) (lf 50029859676187)) (lf 139100906021037) (lf 122610110881943) (lf 139104127590605)) (node (node (lf 123708011454617) (lf 117660629778496) (lf 123708011454617) (lf 123708011454617)) (lf 106115557171377) (lf 53332555816989) (lf 1024101)) (node (lf 15906218155) (lf 1035945575865450695) (lf 12986944727638820388896) (lf 3162371))) (node (node (node (lf 954862087519248530) (lf 3514795) (lf 954862087519248530) (lf 954862087519248530)) (lf 35737953558581) (lf 12396644407632502292552) (lf 16175145189)) (node (node (lf 981871590655615122) (lf 1835104) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738356244535) (lf 53332287332425) (lf 132507192090855)) (node (node (lf 15235113123) (lf 131954818023496) (lf 15235113123) (lf 15235113123)) (lf 14161584323) (lf 123709890928797) (lf 2072701)) (node (lf 11745452199) (lf 128106595147913) (lf 8302034753247350751392) (lf 3162383)))) (node (node (node (node (lf 17716936713) (lf 3424567) (lf 17716936713) (lf 17716936713)) (lf 12550840499) (lf 120410282221763) (lf 130307497681093)) (node (node (lf 118209782210711) (lf 3539313) (lf 118209782210711) (lf 118209782210711)) (lf 105016045559979) (lf 14698569923) (lf 1071986469458690250)) (node (node (lf 2080595991) (lf 139650057355316) (lf 2080595991) (lf 2080595991)) (lf 105015911309471) (lf 14564270233) (lf 9372026984762097385646)) (node (node (lf 100067236438178) (lf 123159932829786) (lf 100067236438178) (lf 100067236438178)) (lf 1026932878649893058) (lf 123710025195727) (lf 141304358887615))) (node (node (node (lf 1812127763) (lf 3547567) (lf 1812127763) (lf 1812127763)) (lf 103916265447573) (lf 14027432133) (lf 1612345848116068390)) (node (node (lf 101715631349909) (lf 3441023) (lf 101715631349909) (lf 101715631349909)) (lf 35738222026805) (lf 990910679573217476) (lf 132507057873101)) (node (node (lf 53330676293663) (lf 116560715481146) (lf 53330676293663) (lf 53330676293663)) (lf 11806208975238511067168) (lf 122610245066955) (lf 141303419314385)) (node (node (lf 129205167022243) (lf 138553766936676) (lf 129205167022243) (lf 129205167022243)) (lf 118210990497987) (lf 8265145767599913156766) (lf 141304358772929))) (node (node (node (lf 99516071190675) (lf 3490135) (lf 99516071190675) (lf 99516071190675)) (lf 105015777091735) (lf 14966972619) (lf 1071983720075411622)) (node (node (lf 10404224882845128286226) (lf 128653061865496) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 139101174472885) (lf 999917878962176198) (lf 8855504637150434525356)) (node (node (lf 1008911880453079192) (lf 126456722931776) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 141300197728417) (lf 53332555767837) (lf 827445)) (node (lf 12684992677) (lf 48933166964805) (lf 123710025179345) (lf 3227907))) (node (node (node (lf 47830433718291) (lf 3359079) (lf 47830433718291) (lf 47830433718291)) (lf 106115288719541) (lf 123709085556937) (lf 1080992019110461640)) (node (node (lf 2214830107) (lf 1966192) (lf 2214830107) (lf 2214830107)) (lf 35738356211743) (lf 123709622509781) (lf 140203907735783)) (node (node (lf 125905692565667) (lf 119860995244116) (lf 125905692565667) (lf 125905692565667)) (lf 15235342531) (lf 139103053717661) (lf 141304224653501)) (node (lf 16040452263) (lf 128106595131529) (lf 9445746396616225063072) (lf 3490067)))) (node (node (node (node (lf 147339658756124) (lf 3359035) (lf 147339658756124) (lf 147339658756124)) (lf 12282388643) (lf 129206509461699) (lf 130307766132901)) (node (node (lf 963870386419859607) (lf 3187075) (lf 963870386419859607) (lf 963870386419859607)) (lf 103916399583387) (lf 6241820693) (lf 1071985919098699946)) (node (node (lf 12819112095) (lf 116560447045686) (lf 12819112095) (lf 12819112095)) (lf 140200551833775) (lf 51133398212635) (lf 62129454063665)) (node (node (lf 1400875) (lf 131956025983066) (lf 1400875) (lf 1400875)) (lf 1630279) (lf 140202833862871) (lf 140754603065534))) (node (node (node (lf 12013707411) (lf 3375433) (lf 12013707411) (lf 12013707411)) (lf 846777897163571348) (lf 15906480325) (lf 128108608643239)) (node (node (lf 101715631349897) (lf 1245208) (lf 101715631349897) (lf 101715631349897)) (lf 95509714830349899516968988) (lf 990910679573102740) (lf 130307900350637)) (node (node (lf 53330676293657) (lf 125356808634426) (lf 53330676293657) (lf 53330676293657)) (lf 106115691421857) (lf 999920078253867210) (lf 8892402629997261095088)) (node (node (lf 1053944578930204834) (lf 138553901154406) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 127008023060679) (lf 9371950412022486253726) (lf 141304224686305))) (node (node (node (lf 117110136283283) (lf 3440987) (lf 117110136283283) (lf 117110136283283)) (lf 100617327796375) (lf 16040845519) (lf 62129454243913)) (node (node (lf 102814874558611) (lf 1474612) (lf 102814874558611) (lf 102814874558611)) (lf 139100905971869) (lf 999917328870719638) (lf 62129856929895)) (node (node (lf 11208532131) (lf 139650862661696) (lf 11208532131) (lf 11208532131)) (lf 9445602264933595545776) (lf 123709890977949) (lf 17248886969)) (node (lf 1433647) (lf 99135754527527676485861384) (lf 123710025113761) (lf 3383707))) (node (node (node (lf 47830836371475) (lf 3506535) (lf 47830836371475) (lf 47830836371475)) (lf 12953526455) (lf 1008921229322191048) (lf 1630363545496281162)) (node (node (lf 12684861595) (lf 102266661453876) (lf 12684861595) (lf 12684861595)) (lf 69823216705583) (lf 123709622509769) (lf 140203907735727)) (node (node (lf 125355869642914) (lf 128657088397396) (lf 125355869642914) (lf 125355869642914)) (lf 1613893) (lf 9298167940976811278492) (lf 140754468831420)) (node (lf 62126769446959) (lf 8560262138234951729288) (lf 15369789603) (lf 3490073)))) (node (node (node (node (lf 13691617436) (lf 3522875) (lf 13691617436) (lf 13691617436)) (lf 6863008549520194945170) (lf 1053955576194228418) (lf 1062977070778040484)) (node (node (lf 84628054252200188107210772) (lf 3416479) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 102816351084699) (lf 119311307530389) (lf 62129722712141)) (node (node (lf 14966579355) (lf 125356540198966) (lf 14966579355) (lf 14966579355)) (lf 9371810785588751548574) (lf 12765570287955624935450) (lf 13577312604388730732592)) (node (node (lf 102816082665643) (lf 126458870415456) (lf 102816082665643) (lf 102816082665643)) (lf 56630151028807) (lf 122610245099727) (lf 17249067261))) (node (node (node (lf 14161207443) (lf 3162443) (lf 14161207443) (lf 14161207443)) (lf 1499191) (lf 5436465223) (lf 131407143526599)) (node (node (lf 7969822186296669536392) (lf 105563317338136) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 139101174472891) (lf 1540279456911376406) (lf 132507057823949)) (node (node (lf 123705863954585) (lf 138550948364346) (lf 123705863954585) (lf 123705863954585)) (lf 141300197744825) (lf 999919527894007962) (lf 1859795)) (node (node (lf 7315267629) (lf 139653681234026) (lf 7315267629) (lf 7315267629)) (lf 127008023109831) (lf 12986944728738600517712) (lf 17248952513))) (node (node (node (lf 117110136348821) (lf 3408225) (lf 117110136348821) (lf 117110136348821)) (lf 828762948696850582) (lf 53331750395977) (lf 128108608659657)) (node (node (lf 120407194820755) (lf 1638472) (lf 120407194820755) (lf 120407194820755)) (lf 9298023808194401632412) (lf 48934106603545) (lf 69826572574767)) (node (node (lf 11476983971) (lf 123158724870216) (lf 11476983971) (lf 11476983971)) (lf 9445602263833815416992) (lf 139103053766861) (lf 17181769912)) (node (lf 11879702699) (lf 110514274869385) (lf 141302345474257) (lf 3195149))) (node (node (node (lf 100615582834835) (lf 3457387) (lf 100615582834835) (lf 100615582834835)) (lf 12416622745) (lf 1080987069898653896) (lf 131407546245323)) (node (node (lf 14832378013) (lf 117659824472116) (lf 14832378013) (lf 14832378013)) (lf 106115691405471) (lf 14564384921) (lf 140203773485263)) (node (node (lf 56628003266595) (lf 119861129461846) (lf 56628003266595) (lf 56628003266595)) (lf 117111747289283) (lf 69825498701915) (lf 2089087)) (node (lf 132503030849709) (lf 58829979623499) (lf 15772442819) (lf 3522847))))))
set_option maxRecDepth 524288 in
private def p1835613 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbac3c14bd38db60e8457f878097a301d41358b7d05e22f3e5c18242979b001400484929797090c51582408fd71fac0104bc98cb618725e3c75b06b92f1656285c0978721842e34bc18f4a2c8a432c86710c92efe24089da977b001c0718b7097771d0c20d89ed053e14fa5dcc3830c3a18e41ba4bb7826e2df45dac5c117672bf442e4bb18e3222a64548baf9156220a5d6c70f0d1d2eae10782a4975301740614ba784f203025d2c6d70c552e8e03584d29743015c11d4b9f97021d125cec68905552e6e27f8b1097330edc33284fb07f12e5e27d8762972b04dc2e04b9389ce2e4623285be971f0bc45818b8d84822e2e457880f912a203a5c4c8af10e722544394b8785ea1e2a5c2c5f90d1d2e0e427886710252e0600280070c052dfe13f80c296fb01d425e4b7b8db21e025bcc49101c92dde0c5864e96eb062c3254b738aaa1de2576c13715d92dc620f853e96df1e843bb4b6d8c061d12416c8b5065a1f563ea882c96d70e845b4c6e10c552d9e2c1878096cb09cc106823496c7119438c4b618dc218b25afc57b0a6d2d761738242913319843d8875e9017202c45587f28f9722643e547e98fd200825adc3a108ca1c645acc88313c722ac4f147dd855e0cb23e4c7dd002d1f1e3e487c696af0e8425d4aa589122a925aac199033a147428d80c9019a10141ff89e696a70bac3c3483f912e20fa16ec36508520e4a16dc2dd00320b6a5a8c15704a208e25a7c4830a712d363bc87770ade2aea56ac47315a92d2e01e8090950b0b4c5424b49886610bc30e4b478de606243244b45968a15a43638774968b2a7c3ba87770ad62a125a1ca3708392d063ca87990616293258bc3bf162d2cfe21a838c967b122c1de8b3b0c8e135c37986f1011e00a259dc009077a2ce63238b378c961bcc0c74b35886a0e4a599c8ef11be19644744b318de61cea596c2d10d8e1b245964b2f8be21882361c2d10d8a1b0c596ca09003e2cae169877885a31dd43bb82d114112ca64c684f312f92c9e475865511bd28262b08a08964b1144222873a96470c1c3cc4b21859e08da58fc3b50c8d2a4627a8a90963b198c3244b1b83ca1cca58cc1d1003d20ee445883a962f1bc43234b158316097a589c1cf003d2c4613f8760961f09fc3af4b0d8bf2191a585c17d04bd2c263748a3e960f18743b684ae960b160c581c2f10f092c062c18acf15ff29a425d484b912a212a57ec8ab108d2bee234843a95e30b5c16a8af095f30e843154af78be61d1257ac0e300892bce256823a95e31b0c00f4aef841e0ae411a4aed88ca1712575c86f115620da574c7410d212b9e071853e95cb0b9455347d18fa21262571c36307852b86372878095bf09cc3b14add81c60aaa56dc6bf003d2b66167877895af0e2430e4ad58d7e1cf255dc6c315752b4e36d862a95570bec5554ad1842a0c441524acf8b061e12566c5a915971c0c3ca4ac9876e191a563c781158b29fc42e4ac383da00a23e8c8450b8e1f444304ac18cc21d7255fc2730ec12af613e876095771b1400f47f790ce1fda55cc66d0eb92ade3708632956b202c559c8ab10451fe644b87f89563106c29e4aaf859e09bc1ac4aad858a0a92555c21504b92aa61c5801e954f0834139825c954b167c551c4190a7d2a863bc87770ada15bc54fc6c9003d2a763778796913b227c44e4a9b89f22a663e0875c952f13cc3b14a9589e61d82549c27d0ebd2a4624084d2951f0c044ef4a8d8af61342545c20d04de0972544c41b0a7d2a1e37b8028950b0b4400f4a838f6a1d82540c7b30ec129fe45588a894fb1d0411a4a7b8b42135a53cc39f0c5529de3da881784ee1d7a3ebc7d7102d29d63d2877494e709dc3b04a71872e298a41ec65d0eb91f4e3e9883c94df1acc3bb4a6d8a0a1d72535c78b14d3212c44a88ae94cf09f43df875e906b224c41a4a6586320c5c0144a63890213c42694a61841a09cc12f4a5f8f7a1d7252ec3b70cca13ec325873f09a5296e21a801e94b304142bb842b08721a5252bc7a90a1a1d8252ac2cb003d28de2158a3694a7120427984d094a3188430f84370d82007a527c6210c3e10dc1c64a4d88aa2902525c705149311540144a47835e1a5a522c69b0cf1290e351867690f322ac43c4a4183e200a251fc7a70f2928f60be816894771b5c4cf4a39885a14f251bc42d0ee928d63a182950a7128ce07080289463067c1534a2f862a0c4c0144a2d8bee1d12515c07b00f2289a514c81110eb222c43a4a278302060c4ebc9d70005289618a85ab0f39288e0a88126944304141524a1f854a049429c4a1d81c614e250dc44f0051286603a8242942f169c50ac5a50051284e2fc8744942305d43114a0f8a7a28362488a0b891e002a504c55f003d281e16489e0940b0b24501c2c7003d280610d89ff843a002a4fec6910d2e074c4fdc42d003d27e606d89e093ef1e7c3cc49f58826007a4f9c70113e31bfc01447e98fd21f7e00b87cd8f9a1f7a4f7c6d70c591f1e3e3800293db17fc20d869493d717fc4f4c6010015279e00180170f8e225c3ee49e59156202a4f1c86f0c55278635d86b9003d277e10782b90549277617a878293b70edc26743ad875a276620a837493af00843e588990fd127563f4802093a70da41b2868e93a3122c4e7c48d0015273604384d293970e0c25949c980ba12ca4e3c0f5003d) (q (ReplayFast.packedGroup 6 0x239c69cc57d11c934de14087608ffb1ff443c8b550cf134d6086802f01de033a699c2790ebd34c63ba877905a62782401c6990ee91f3e3e788029a5f24042be88fe9a5b25c44b7857d12d934a66948d2b131e161c4c04d2b8afe160c4bf4d29934e26342be899a834306843494d2789660d8c2694d258892114c1fc4d2380160dbc2694b9f835e2e7a690c46308ba1fa268fc05f059a08da68ec0750981346e08c814a9a331b3400f8d178716188a68ac1eb03de05a2689c1890c9d3446650868e9a1f009c2278d0d8d2e216c0d84d0b91a2233462288c09a13048c04b4d07889211f2682c4e516f9340e22983c899ef318467b4d0185d60bd44894c618f0a33cc6304cff99e624945bd892299fb26fc4e189b919f71b5c33b4cf9823e039267bc92b16062442352c6a513761a8c4d64cf5804616ca66ac5f3168a3352679c2f50f0933c62d684570b66008c091870f0c72134a677c4570e1e33b601185b499d718042d8c2110e8916b62d880250b5933a6393872b0d1d339e24285ff0e8933960918092848b2e0c1224ce3870a0fca670c37b07e5337e091809899bb17ec3234a3b9476268266dc2110e8a057411a4cd9846e08f4108817699af236413588b68d4b1a7435289aa99ab120c2f98383083612d4347885b0a7a1ad44e34cd3933a15144c84cd1918e01d448d4ccf8012059420e8696999b33242bb84ae99970e0c0054cc98966040c2574cc78426121c3a24b458ab22d12662c08d04b9330e10381cd03821a42660c36506fe329259ec00504262cf265fc01b01c93296347885b0da521660ac8858968b14942ae885b003d2cf602b8b3b847208dc0e7817695a71414455c6650ec5227e10b82190015224e2f984830706224620d837491031414433c66b0ec5216e34781c70d2d21660e1817490ab2ad419548538bf62cf2427c7bb168920be2fd8b3a903f194c569402190b600823e7c8810f9d1d4e44987528007224c00147f191261fc23edc8930fb5206644f88548fff227c40c47fd9156214a088c82f02211fbe417881e8fc3219c3f0403190ce00c23f6c86710b11f8e433884e8ea722443a941118ffe04423f0c7fd022100c63f7803080431fb401040178fc2005a3e7c7e3002d000e3e78002977b10e400f4a478c02291a5dcc5fb1771225e020889696e312445b847b989222ef2361c7b90d85319e2f98ca496a3085c5a84c5f8ca6319a5e7c65f179d30fe10b8c5e84eb09d461f4aad841e2ab25a3c5fd168d32f63358b96991f1ed46474cbb84fa2bba60dc429183532e609b826d065932de0828579196b00741714cb3883214da658c4190d2932be39a844b0e7932b620c85f90df61a3a445c41908b121fe445887e99571a1429e487b913e21ea654c0f306b1329e1c38624994b1ad434784290c39328e08f82a499431abc358801e993f069c15147e78fce008264ec1c70365326e2cb8798993310a43114c9782b20a8a3f2c01710b61f9264ac5870975324e3a182a4992315144b74bb18e6a10cc39d488988ca2ec45b348099112222c43147cd80ea09a41228b8309811f2e3e5800283f707ec00b87cd10112ba657482a2991f0afc3bb4c8d806a03d40334c8b82c2057c1514c8991521c6a643c075118532165348b7c9907070c1514c81830218b263fc46f0bcd31f6370878098f706bc1514c79875e134a5fbc21d17ed31de1d784ce98eb16843ce4c7389121d12637c39718dd31c608980f3029505060a080e1024d31be22d83f2975f1c64437cbaf10dd31b620b837498d722744424c69870e18725cfc2ab054603dc4fe47d980421f9c3ec4adb8d661a42366c6c115b51b2e365801d0d99225e0218b9e9063225c4184c678db618b2632c2f50511318e4ee878318c30bac4894c5f8316098a62ec01b00321b3a62dc4830ab61de45a78c598a6e074c07b8a37003d2f3e2f883b50c952ace03a8bcf18a90c7e090812514a50c7618f80230639211e135813716fa0cb4559884698af2ec44ee4b758bfa2dd262ac07509ca12fa600cc010f05314e1e0844708aa1cda628c1eb0365313e2b7856d003d31362b4856b003d312e00d801d05b131260928320988f1e9c3ae4c4588ca1b5c32b869d0e31310e11c8235188304040314c3f860a020c12e4c3d886611da5f6c2cf17d930ee173824098731d344ba4c3791d21d344704c35898a2b0c3264c338dee30c61898796985f16ac2d48028985b13ec55c4c2b8b5600a2614c6670c49309e3cc830b005130963a8874f12e5304e2408c1298470c240144c218242135a60fc5390a760dc420f4c1d81ee14f23f3c8970fcd306e1b2841e983314144ae4c1782022aea60ac74f11d1304e27984b098231e7c3ca489584621882422c8951089303e37c8794981b08543a2486d912a21b23fac8950fe9300660088b098171eac3b04c0985061d8a603c7bf15793016346853e9073225441c4bbf89e22efa601c057046d20564178814980321d43154b71800e00ec5b84bff8d1a0aaa5fec04101c92fee2f88bf9841a1d125fbc03b05492fd63d086ef0f292fce25d862b17e321d44264bef843e1d125f6c2c5063520a65f0882897d7194c5698b890f092e462708b9097d32e243c04be785ca096a5f2c20f15ed2f8e32e864897c3222c4444bdf89c22f761d08bdb88ca0f4a5ecc2130e892f5e24084ce97ab) (ReplayFast.packedGroup 6 0x99c177807b0485162e2c5839d09751f7613382e70fb93b8e08a80989dc30a0c3b049e593ca217276fc7bf0cda1d9276ec18f0c913b6e0c7864e9db3079c0d94ed7890612d276ac239066608ea769c33d0bd13b4603d84bc9d9f0e8462a4ecd85720a8a765c1e5040d3b263d28b409d8f1b543c44ec5852606c2761c5910f313b062be8b909d7f06b43484ebd85e2090275dc125023e0a9a75cc7c115792a0627c8a809d6f02140a64eb58bd61d542f34eb387422e925e8c4df17a13ac606180bf022a0532757cb5717662e4a756c6490c9e3aae33283c09d530c043d587989d4f1d0c0a681131d3e14e2752c44f0a793a8e08e831a9d4338ec1964e9f823205325dec1d1177937c62778df09d3b1adc35a801e9d3709fc74cc05d046d3a5e156823a8c5f12fc5f8862e87ab2bac1ea4e958cda0fea749c36d088e0f22748c3a5074e275a747c2d505ae007a52dc7770eea0b5416b8a5a9d1b1ddc3ba861f020a2c4a745c2c70592313c00f84370ee93a2660e855b0ef21dd416382c91d0f10dc00f4e8581b614f2741c36307913a0615281c5055539fe5d582a903d2327272bc5650eea1de40e98e57003e10cc2f285ef069239f608c81489caf03f40808e569cf709cc530825b00660c3c0494e7986220a8a73bc42b003d367e2fc8d9e9ceb09cc12d4e7384f62bba738c11b012139be2fd8e6d8bfa002a735c4b1096604145544e699a3e2952733c6170c3210ea686c7411a193996269845315c5398e22a8ae29cc314045394bc987162f2272fc03300c1397610187389cb71f0469b4e598f8229ca72bc7b30aca12dc2f785e9089210bc3ae83eb08f139560e982d89ca7304c25985631ca30f741b1838e9c9f120c2a884b09c9b21cc57c4e4b8f022dec36d89b29ac31f042858d60909f213c2b58b2a9c9316642ca8028953f1b1c54f4e478aca37c624084b093b717c46f844f789ee276a722c6610ec537e610b8df89c870d94720c429071d38fe6fb84b49bd3197c6f44e3d87420f4a3edc7db002d38ee3ea886895fb2bf41e94399873212ea71cc4f5096138de241855b096138d628788669c67119446f4e318c3e188c335838c9bbf377c4b74e2f89b21d8a716c481090634a2715c38909652bf657e88369c5313cc713c65d0ec5389605f80c101f60532711c665159122ae28788aa974f021c27f8ba69c4313ec4ed4e1f85d61e1270ec44708f5386e67c853c9c3314146ed4e17982637dc5a74dfd9bfa14da70ac6ab0c39384e3118e1190b21a52707c4911c0b08643a247cf8a8e3812086c5c10b7e043409c84630f9d38361758cb9855e32e2705c4530b6503c62708465172203c42e2446188c21a7c38c4e09842e381e30087449c0b032428e4e0390321482700c11f008937fe6fb853c9bfb047c29e4dfb831a193a6fcc18704b537de07a803500c137d607a84b49be70a243ff88249be3197c5644def8d661df217cc6b30c450bde17c82f713a937b621384769bd70ad409b832c992315346484de98be22b5a6f3c5090ec1379654a88e2805b00b425e4de389e614244624de18e8219226efc9171186375c4b64ddd871218926edc389095d37661c184ae8ff31fe43e44dd7891213fc6c44ae18b162bfc5704d418ab61dd43bc84831a8231626eac7790eee1b245044dd38b0612f26e8c5f10be6267c37089a09b9f268c36c89a09b9b17cc30f4dcb8be2355c1de8a4e9b93057c0d84a8d901a22b4121878500d62a326e3c303005137162878d609b87255c17389289b83135c6dfc59f005113f627e83b709a536f61df80289b7713ec6a24db98db6253a6dbc94d1b2e199c36d89529b6b15845954d9d850236726d9c50f1a8936c627d83fa9b5f199c3af4dad8c0206943484dab91c636a603a88b69b4f17cc35b86229b4b17c432d861e9b431a9c23187189a830b4c5428a37086e14f46d084b498b31de43ba8c590a7134c6698855f0ac2350262dc9e10eed30762ad87790eea074c2418c5b183a1acc363801f01ee040429e84b51b47113c60d4c1d8ab61de43ba81d30906316c60e8101003e28dc29e8da1806a33e260ec1d30906156c25884b50a0a10dc1c7801f06ca30726cfc6e70c8d1fbe3f788b49b3b13fc3b04d9b8db6277222fc54b08bd36665c988d09b2f253432e894e9b2b119427685be9b2723bc6c8cb9311bd363e2bd806b14a536363bb87790ade27821e7c4f30eb90f361e783cd0b7d362e24084f51b13021c268445f88be16fa6c3c6210c3a07440ba4d85969211da6c1c08704b920fe359883f189e1dd26c0c0cb13ad35fe32e88ea968726ec2328964907f1b242f98777039e071431186910d2a0e0c2288b42880f101c41f87c89afb19743338d5f08ca26d26bdc8650b7d35e640d885716aa0a1a6bbc6db158e2e4a6bac1050ae535ce0c78d718012055c5274d6f97662e426b6cd6d12e213744af4d6d89b613844ac4d6b94d21e026b4cacf1972359e3ea88b49acb0e845f94d638cce187a6b0c66b0eb9357e32e866b12c5357617a82429ab722b43c04d5988aa0f026abc5f10cba191a6aac6bd0c39354e242838306e935462f8861c9a9f0be417b87e89a9b1d0412e4d4b8cc21d7a6a4c5091a8f09e43b049e7819a279a69bc5091a6d3516332875c9a8734c42b7856d1a83278454287769a7f143c3b04d3d933a260c2be89909a77))) (q (ReplayFast.packedGroup 6 0x107284dc413003e155c06a8538a133023413150978436002a84ac0070125424e382879ca0b7046c82d509181f60522842c1252109423e32d8648a11b197c324508b81b60aa2844c3b3099d421e3708908a10b047429c50838dea1e52840c121008941fe0c48028a0fb11146f6407d80fa002a83dc4790bc941e62d38028a0ef0fc41fa850f002541d627d8faea0e713e426750718b1e00a2837c27704b541b63828028a0d70704102506988360f0274ac66d08ea142c76f85e50502004c74a83f906c62cd2833c42b083d419626d857d0b7d418e1338b5ca0c3048418d505f8a7e14dc07c80e4a0bb00642bc505b807603927efc7991fbe1e5282cc8f911ea22e447b905784d60b9c6f54bdb8cb20de42738bdaa0ab19543298966a0a71c04014505192ea413e3a889069e9f242c7a78906a09b18ac825c65311dd324664889710a92263a824c1a90545411e222842708f53c3e16e853f0a6e03e421a85788097012c1368f0ea08b040417150438556057c0c8504182463f3a81fc317207140f62d4903b8dfe1e5281cc7010f2d2bf626d865307420de42328afd16ad40de0f8870aa06b0fdc1fc842f07253f7e0908a4c9f9f07bc0144fc7811e1342204c5ff0811372e1358fce998b19746e5470984d22862383c219198915d638380270e1115c62b8801b0ae9211e27188469f471b5c7e3440988123e8a73dc2151cf5372e4ed8dca99830da46604ccf8e82333a693c4851a4d2f2635f8bc888bf139c22f4d0f88ae343a691c73f1a452ee62428bb89d67195c7594f958dc21e0a689c5fd1a253cb63008f949c8f1be479644ef89de391a73cc2151cf1354e2fa8d529b93079c6e44faf889a3f7a307c60f1f5d3b160b28ec49e77056479d4e71807639c2819c3f7088e0fea58fcb1f00513c6601d8f18a06309e471a502f857e1de2816c2f5048140ae0238236a05300140b88c42a04f15fc2e05025831e192a811c36709020e324f1c3a107a6278c41b502184361d1280fc7b50ee940762408744a03715fc2a285bea0330dc420e50178b062dea80ac2150622096a809c4c114d22b3a808c20d010e09c412f500f800a0182806c20d18863f0c0028f98a017199c533500986d614da803c2f10a9540160b0818ea0071eac69b500182b205da3ecc2c50ef9003e3ec800e9fff141c2584ffd835e1a4253dc48914f53fee18087969fef00147fb4ff98f4a2b627fbc15718852c763778b1c9feb12dc2588485071d3fce69b8abd00c13fc600380609fdf2e243c44fed8a1239127f5c17b02d13fa61068e749fcf12246064dd389b6374a7f2c15702ed1aa635487c89fc722bc42584bc9fc315fc5814fdf86d60f0a7eec6ad0ee93f6e42588af16093f662c38b5699830e0c6604f4b83ee3d2a7ebc65d0ebd3f56191815f05553f4e2478744943b124450e4fd180c608ea7e7c2f114313f3620d85369f9706c434b4fc986ce1d127e3c6571ef93f1653f87849f8708e40198c429f830dbc1e14fbf86de0f227dec7a30ef13eee07182a8816b02d40344fb98b6613425e2c13717893ede1b483929f6b195c5b14fb381c614f27d8c369071d3ebe1b48f469f5b322c0c74fab807e00f43a24fa98186030401980989f4f01742584fa587f23a0c1fd4fa38d6a0e04347845506e93e8617d8f9f01ea277a7cfc26f046d3e76162820f05453e6e34d86769c83274c7204f9984be3bf412e4f9782062cfc00380629f2b06bc34a4f8b847208d40808f8a9f27083c7c8c2351f1f0b04161801e9f1b08442fb8239046a187c3108101086e3e2e0e9801e9f1304940144f8784fe004a7c2c0db020d3e0e288801307e93e063f688b29eff07c419280250e193df62728d649ef312047bc4f7b8bee188a7bcc4f3095d3dde21c8105003d3dd61078e989ee73dbc2b58c4d15763dc616387769edf1de43ba82c915753db64f082d70ef11a7e34f83ff0ced3dae2d58f6986161e627b3c7a51ecb1c1418487969ec717d42fb800a9ec3048c0484f5f84223d76109800a9eb7192432383b10316002a7acc05700be039a752c4831d4a2d3a793c03f19c9152e133824088c7118c2a58f269eaf04d42a785c09eab1d0c12d825f0242024a749c3fb1d260fda7a9c10100c13d4647d890b11fe195c1d08bf31e9f1b5c4844f4d8f3233941314f4b83f21fa27a4c10501f20a9a7a3c437071d3d162c387809e87141c05d4f4188521072762c1c51d893cfe07b80e49e7b0b546274f3b838606c279cc1cd040d3cde0e482069e6b0b3c07f87789e6703ec1ad4f3181fe052a797c0f901cd3cb62fc864e9e5705dc11d4f2988ca315a793c5830b7d3c963d187749e4705242f5409f80ea027a790c50b0eb93c7e2858d449cc31f047304f1d8bf21bf475f4f1b8df21e5a78cc11b01253c5e2c38b7a85d3032c17481109e2b023c1314eeb9dd60642789c1e106b93bae0f78eea961701ac5854f118b0e12f2787c137013d3c3628087a90ec13c2e2c387849e1315f425e462f874218ba783c7b50ebd3c1629b8f0388ae1a3a780c6ff0b4a1e72393c79d0e4e1e6277fcbf1097d3bf60f6819083bb07740ec832a85f317cc17c4efb970612fa77cc7a715813bde162823a9deb137c5be4ef38f7a2b02778c4650e393bbe0d682aa9ddb1f6c0074eeb83ce1a42774c1f106453b9e0d6831305553b960d982a885df) (q (ReplayFast.packedGroup 6 0x15ec8ec873f239647543ec877d02f60a3c0b4817d11e642fc8ef89ab17d226a28efd0bd11d542fe4da89bb0dc242fa8ecc53d052247628eec15d0e89476e30388e8a3b31df48ebd1cb23ab26bc3a6897aa3a7009c01291d30646337c65d828100ce02fa8e9c2fb0f8a351a8e8cf2d0aea11628ddd1d10c3217dc398821b00120e348dd84291e5a14ec2ba829d0c7605a28e8c5f7043631ca8e7c19502d147062c1899c8e63086c01380090622169439885f70cd6186432e8745032a120c0b4838d053a10a429d47318b4a4704180821b000a473c7528483053a0a4406d85370e8a102c228815d0e621e528e7c5a5238247368e388f0a3971d1c3a48972a39347248e588c309c625c28e5c4db09be23228e4c98112da13a446251c78e9223828e2c9ad0e9a25e28e1c74912d947068df840b223546fe29d82910ef946f648a892512462484622891ca37718642fb821b00120e34214842f0a76116414e83c50c7a05a28dcc53709060e4c1c8842f07ba11628dbc3e9085e0e328dac20f1bed46ce10786910d5e3284845cf8f211546c6090811b055546be0f68322a35b157460942e18036007417051ab802a030a8d4c66915ad3f362478fcca34f21ec43851a58e7e17c426984d108a63f028d1c42f086a17ba362c2d50d8a1dda77bc20f1ded46862418ea5183614f28cfc55b090637543ba86b3153e03dc0808ea50a7a306c25a506b8e72077c835519d8df21e728cdcf5f0e8946663a08238a32f21e43f9408b891a022c26b5195842608448c04eed826a04dc776519380ba13d24f3c0c913cd46460408044a23b17c488e518f8be2197c5de517d823e08541558ca3038a06ca8bdc5ab0b5242640c6917d0e82085c8bd517d831a098c8be84cd1a25426610c8029031a4262169c2d3153d42262789088a31b052c1ae518b863200a28c4c4b3199201828c3c4b5014a12ba8c2c5d10b9612ba8c1c167193943ee38190faa3030ef4005517f811e41b28becf15213241b4737917ba2ea002a78ac3191e2945e6186830f005145de43285c4a2eb0ef4327517385f60a928b8c1e30e71290622b81251481371e1828dc6a2df1bf437d8028a29f1cec39981cd0409273e2d5808f0632008c61f8645229e273c26b516d883642ca8b5c18d1b7a135a8b4c10300c5459e01483171f9e1e728b2c6ff0f39458e00f838b095d458600d80fb08f2179a8afc5fb00154576621915b80c600640bb5159888e0f028abc503218a12c28aac1710471454e0c6831704b541b6381906c9ccf08e411b8b3b1cce29528a8c1731f16188a8a7cc2f0916135a8a6c3110f39426e2c9909aa2972b1c2e151498422002a8a3c4390f6a451c1ad835701fe0a0400f81c7054e0a8c6388113043a155407351478872073400f80f91e920a940ef821b040e1ab40d9514598661e5c37a80288e63009c012801f01ce106439582090d960752395c7310e56075252ac2cd14a93a1e6098f7902023a1a4fac9f50a71450e2418b4f13eb14dc06d89f4a2831cfc34b885b1b9144fe248800aa27b2c3c588850f0cdd44ee13c8012a27313cc5eb4c9f858e327a7dec5651f7939f62f78e7d0bc944de54f8615020212da578cb4d15e23cf289ac5050cda311a79ec7771e7a1dd2899c31721252fa63708be916c1350e3da8d42a2631ad432e8d570c9242740af8696a25f1de457887749ab319246ac864aa25b120447141ab835600a2895c5651e4944a60e38776a24f193c324865f0781449638287969a2f449416a82d71a2d44963a1823b2242128c54f877ca2470aa408e80e6a2431d0c02f823aa23f0af415d801ea23b197c58f511b940a1df288cc7790eea0b2454f4adb8e7e2b6a88bc3ff0fd1345e39f801f153e345a88ac73f148e1a4450381d3085a1b4a889c2c7189d3dce3db8f72a2231cfc381879d08a6193a887c2fb04b54436073801f023a0b1c885c1a3054544263a3874b1209441e3cb879903d6441622b8028a2070a7485651018dd61bb40144fff80a23ffa797c2a90546047479750ff85460a940d390fd81b6007a331c6630de243ee1da864ca1f315742ac801ea1ef15f45ab44f5890213d425950f580ba03f407f8e990e8612c2879ce8f0eee43c60e8823aa1df15ec3cc50ed8f2e3f3c13150eb989e1b42874c73f086e10e425a50e793860bc44a950e58bee17c40c950e385e2090a600c6db0cae3002870c5e90bda10c423c4a29974a28a412150df8b2e326c3ca8315149a133c26a90dd891a024286dc1cf21b3041416f50d783a6074411e50778cca41da86ac9e10d21434e16482c70522007c50484130a7531ae6358718a1a31144244853f14f614dc867c0f920b5433601980909947049465150cb85e20bd44aa8cbb127d43263a0864b19ba431e0f7818ea18b158c2b3801ea18708640028a6104e600cc59d50c189c22d5a85fc789171218b285ec6db1fde317a85dc5590a7942e61788788a16f08ec0d78176a16b064413150b38d2a1a3c0f581b0a163025409350af8d1e42bc3494d118dd234443498797215f1804856c1e9036142ae1068273046d42a62af85611d1e316a7b6cf6d0ee934c63da8d30977b0e246ed861d0c4233245de50a790ee1f8c270858316ad42962c18bd2a1470e842728eb317e32fc42604e018e821cfc0918e00a1431874312909f8bee05d284ec44d06d6) (ReplayFast.packedGroup 6 0x490e2738980a483283429e922381c6002a65fccbf23ab0b741708a0d0a7a038c14d8e6780160da43a24cbf85ba47f41708cbf1cce475480f83209643083459051d585ba47f49204e6785ba47f49119243064a0c84922920304ee4754884820d1ccd491616e8a0ea4870b74920c029247f169491eca0d0a6d0cde19b85ee997f0b741708a0d0a7a475c0118cbf0cca225c79f877ca40700d4901523b923e260c50c88caa4731d8419e85eea46f07b40f892358c9e19ba919c023004e487426385b4a46326c43a389c4997f0e441ca8007197d488e1f5842f072919a600d801d05bd18c61ee836307210b861708669244a00a43189233244648c2919c5f70c324882918c6310cd24684148877d245f23c490ac74711d1484e3ab8cda8c630b843349225005207a40f88ac30906002490a85f70c320e2434881692426306c1088217234214dc31880f70af61df49138d130cce1424279922da45248ae4b489bd136e262c4e088d32146249a914c74b11ad428e03a90a2a44f13141e05225824a04745a7521d8606093c3e28760a427120c002921323411a96352921d135d3ca64358607126e26b448f89ab133a258436c8f2890d73f144355215a42a488e3009218a42b008c3348483001200148d080e52406006c8dfd201071d19a61708009242a46fc2fb8619145e488401480e1024a14ec60d8413035e0e34348865f0cd21c3a910c21b03da487e0d48168a42f0c5401451bfa42a086c170800907260b7400e91bf024a00a456181a923ae1f6490b8feaa43b26f434d89c0a42f1cfc3be82910a7946fe8df91d6a42b002400292150e7e182c1c982dd0036386c29b521585c248543359216a4371e143c18fa30db642fa90cc1f103d21a4290bc2e1242a0fb4004839305ba47f400d8631003a0014072853b242e14f424485b502f63ae418e8abf0f66475a90bc00501ca14ec3c8877523ad48560048391071a17dc30c801b085218c631891fd824a047429d4631800a00a456180e503d214f43a1816885c318c417091fd07da009424180051d4a484e90184b0a42344244d7874f1219483610b91ff00be05b400f520381ea03928fec63123fa0b849069202836b00640da520f8cce482a906c483004a009c19292058bee4812905d1f124131d2c903c90711fe240c487890b11f6429c8ec5205842e1d12901c0250c620b840048005071e006c0728ea4a3fb0b842418631004a00142d285371d4a114407280f523f948061f684b0a3fb120c25887550f294796759886f90de31128ecc90711fe242475988fa96d7193c0b0874485c300245b585f70c320b842058e30995b02fc06080fb00cd2fa624484ce85c32dac30c85f70c62009c0128009000a47f41928321042e32b4718827700360074072853b0af6167c2c784570d1e06d40b4817d04b2407c00d866b002a199c002865123e24764170823500ce479405f84d917d147968e48be885c347c417084d923b22fa68f2874912ee2fa44ba51e5a3ca26328ffca5504de08d2656c2170c3217dc0138009195a197c0c5838d02d200740da42e185c20cdc0609028a3fb2dac30c85f70c620094004800516c246e6072801b1c612dae3188027004a0024002839305ba0e4400d83ed01ca2d84192832114e61ed48eb4b618b4a14ea318c21b2372120c51691b91d4a0a443be84830c62002417286510cda19841c784291e5a2d8429b857b0b3e2dac47951fb915e1e128fcc87323ef1d1c8fa4b6b8f0a22bc43991f50e8e25a44c589bd16d626da8fac9ab130626a45b58960a3e70cfc19d873884f709ec74c51dd93561b844d451b98c620024336866707212d862d286f5237118c610d8631090628b410d863109061cc4752829101b60a7400291dd0b3e19bc1f683ef070a12c45b0801ea3e325a48f889c0a3d31d1c4d651dd843618c42418ea50522036c14e8009000a14dc205844d071e007c89c83ed07de12c45b0d1dd16c147064e2898b0b0626928ddd1c1130542fe4cf858313093e8e4e189890b06268a5b0c027004a0754104833b06820bec65d8fa900c11cc62fe87448c631cc410d8009000a0b9432890bf0bee19ac30c865d071a46ec00a801b003a10a42bd859f0b1e3cb47d18c8f0fb21df43ba8e9f00ce0a3c3aa8757018605a48e4817d23da23ac8e986db0f1222bc4398b610c6225948efc3a1130d474e8ef898c9f4715ec33580150cba17dc01380050ca23e8c8e984d90eb647b48f4896923e327144c589bd134a26dc8f7d0a71d6547b68f58988a3d319ac00a865d0bee086c21e800505ca19448e191e902d20a3c11a806723d647943c288af116222cc425887317c2219425e84bb00d6097c05c91bd025201ec03c91ed07420e945138b6112c947b632e899f1afa17128f5c9c3136a26ec8f086e117e547a632e866b05ca19440be91d923ca1e1445788b31096219425d91e907422fa44b251e98cba267c4ba8d5f0a9a2e428f2c9a712d625f44dc854d1d5d47664e189b517d226ea7d1c21b000a018c8ec823b23ca25a44e0898b137a26dc7d188d2a3cb472417291c323be1e14457884b23ca12ea8f3cd0b119d479682891e38742237a8f0c9b50742259a8efc96b138626fc4dc8fa311a9476610d828f02d2065417d824d201a0b8a85fc73104360024172865107260b741c8801d085e3cb41ee866523a2)))) (q (q (ReplayFast.packedGroup 6 0x18c459a8fb7072a001c24783ed0606475c2aa853f024a489495285b5004e0c8419292a98f6a29ca952c4d30e8a09545a5831d25431ed46ce5225891e002400387910b4a29943bb91d59d1e2fba659c2dd166a001c181848f0a7d0cde2f6833d0ec10c0e07c811d01c90b861708303066e32cc305921923aa0e0c91292a9254d4756659866b254a0cdc1819293254142be7c7823a996747549128337254a32cc702830305c24a7485752a99c0a002a857ce43254132ce8ea8483066e0c0c17081f103d2486465990af0e82038c2098e4305520fb47c784b100aa007c1639210a54f287400552a585c20c0c19b92a3943a3f3400551d5a3aa0cda950ca41215d4a7e33686650e1d42be34786930e7e0a7429e4cb383e2274c0054337a15e489418183370c164864170838324024864659800aa15f0c0c19b860b24320b848579277824a48066878028a15f0c0c19b860b05c23f3433587c29967124465980289c83047400584910a711f0e94987c307190cde19b82e1060649dc91284831ffe42bc00380291d4a115c90192011c8142be170830324ee489424190af253b0dec00550af9c8614f4072801b00323ec48594e419c8242bc1c74fff890614dc29c8e432406480219bc2e1060649dc9128483004e07c40f481e30342274c720841300160fb41ee83eb1ffe12c49018057006601545a78a63003e4a742da817903aa0cdc73e87b325110cde3e08336a53b015c0f181e906121e443ba8179251149de16e91fd034200a450685371a1e115c7db90af803a42ba3e1c01d216506860f881a1215d0c0e17087c3060649dc1c19223234149de17087c30606182c3359293197e002c247853d24bf0a6c3a2523997123e527d9c215141a1d12730ca1d237e14da702c029089e32fe2488fb286073814181877506721df2181ce0524ee1f0c30c82e1197e47341c1848307120e2c333865d06060c94013800b183611e41e191f31cc216d428087c12471398660984f30066134a181c65d09060c0c7348e61241e13cc6df925ea53729545d0c213174139a6106826f1cd208d294cc7492455496e92d89c4a52f135c26784ff1ce14a46948897c9da70cfc769529388520d941c6523d92721b6c49e51b9a3fe09bc2149273240614ea65fce050f860b84184860b141a49dc50a8cbe9c0b49dc3e1860b05c246e418e8321004e283460d923d0efa14f407b8e0501c948f68dc82e1141a0c743e1860b247a0e0c702800aa513015c02a82db03aa007a91ed23d0af649dc8dc83210f860b94333865d0cd64a2494952958e9623fa949d29312f627144c589c112d226dc26e8bd2a5271d24947529192d613744c6528f92fa25644bc896d12ea4a361d08c00a51726fc4b589c3131a26e41d086d717e54a260f6831d0b1a48cc5309266a50f014c022523da4ee46e4190802718360b8491e5285937e1a744e151b98f86182c17091b90706120c8d087452507010400551b9a4ee1f0c30c860b05c246e42bd87910b4a1e4c2d0877518362b0c931864f0cce19ac50687450a7a01049018cf901ee299410f9281847a09fc93fd22b24fb1d2493dc97712da245c4ac89751186428c4bc5279928e250c4a78eb312a549de0128c1b23f949d61578288849f02ec12780c2a4cf499c4bd92718ea22432933c74b24bb1d2447e525b8e9225f28dcc2e12372283429c8537023a306c8edc027063546e63e186190c160b8418c8cbf091e12448df91b90a7532fe3a285390a6e01048df47c3997e1f0c17091a101c60a6c8ed525789061d128edc4831ccd46fe1b2800a8f8732fc91287c323421dd490187551c6d1f0e65f922509060b848df925b0f86476c192925724ce48948ed8325004e120c2da8c1324e20c9401385b50cde13cc9088fa70962433402b9259a302134a8edd25d0af60b941bb865124b212ac13b86a511e61e14457886d23b605ac9089273841a08e292cd22509064962934d2690015497692e827724e60fb43375273890647cc258836500160864934c0331f314976241866524d147ce24185368f87496c8df8cbf244a0b948f987c324e60c9401381f103da078c92b873924ba15ec2c683eb085e3ec493a8d371d7223cc8849276a10f421c4835277937a249c486898b136e234c370870917161e2a93ad2630c9d49ce8f9925b1cc232fa8f9d25b237e32fc91291f3064a009c0f881e3248e1efc39c527187ba0dec531926b8066002a8f9d25b237e32fc912926b24da12ac27985b508ae11248f987bf0e72080c19a926f99b24842936c7bf14e549ae241866d24d3390c29b525f89a22f5c014808d0772002a92dd1bf197e48942418321063a495c92d925f24cf140492c526580ae002a931c3dd24a5497e013925f0b694986046800aa4bf1f142798abf2421496e65f9225237e0c8492b81e303e2009c241925b24ba496692c84b0a4bb173c2e88738a4b716d46099259a406468292bccbf0906009c92acc1b0a6d494e1b183c0a4a326f4927c6e1136d46fe65f848305c2468408e91bf0af616943c987910b22168456192470052047490181e3062e1ce4927836306f60dfc1b4864f1fea142491591e90e8e258448f89ab1352260c85188caa49f002c02084b10eb6493659d924b91ae49263a588f0a48f0fac2178476a37f32fc8d0811d2406120c29b842906ca46fa922c17903a9) (q (ReplayFast.packedGroup 6 0x1d125b6c2e1086a06841c9838f090612b42ad90f90cca484410790af02da2db2952c20f25494b1e333866d071d4b160f481e303a93b9618682151dc94b0e29f80f90af144161b48365091e1a5490c89d3053a14fc0929104a5830c4c50a52bfa4be14fa95ec1a70d294aee18983150052169437a8458a56f261c2c189a0a5670c8c955c12525554abe5008744a54b086c0bc52778e821804931523593162434493870911a5222e2d286ff11152fa62d08be8a15f083c8575233a432069c1a1c6910d2a1064387424785320a340ea41a185c210d417281a10c1618641239219068648cc333865d0cd638c4241855b24ee0c9418f8303251a1d2c91a528d921e242c48388fb251a23fa93bc48304a548ce0049277049d4896292868f08ae1c3a1eecb6712610d0e12381a10c16186417084350686093c71884830ab60c0c92543438a4a1e4c347424f891e093a181c74519d63d72127c00708360c0a123c1a10c32182c1708435049e148c092824706c60df41c183dd068648942c785570b9615542e48029003e07a40f181d524ce2afc52a831ca44b197409285b5004e48cc1908bf9241e2cb63da8b2c8687199c09285230af61504172858d244a2824952834309fe2fe49408785255b22cc432929b12b225c44bc8d9511854a6e3a888d6a50325f4923c751121d48962bc8103020a499c5fc823d04fa0c728b8cac5172532ce2ab801e984704942cf8ac3005207c432743dd8342091c1c1837d06c60024003824f024a0b84291857b0c32182c21a85a10b221e443c985a50e8a29945618029248e087c327917114b615e408181052501091e127812505c2148c0d086190c1632cc2a88389095a129c2ad82470cba0f742da920f246609cc93943dd824a167c3a283c309a609545a5831d050236741a291aa848f0b8465984a7095a15740d083890aa2093c09285230c1616843c885a50ec200546118745048e049474f922486870c741928b2d150a0d0c0f481d4849f0b841278007091e0f7291ac969131626dc4e0928d138948764bb897d1f2a25d277ec103020a08ea127c1a10c320b8421a8cb3090615441c484ad094e156c90e8efd0cba48d418e9233049e0f0c267920ea46b19741c484830c320b9491a920f099e0e5c94d8969136e270460089c4a53748ec3a5890b120e300447d523b8e96243a91ace69256548ce012923aa43b0b84659855d0342120c30592ab04a61d145fe853f1836114401387950f560c6a8ecd1d9121548064de8969131626dc75989c0a3ff07c43ca4efd8cce068276acbfd0a7d32ce0d086190c160b8421a8e30849f3b541279148996308348ff468782d2002a318c27124e5094e44f8744849f084c76a41a185c2093c31881250a4a0684129910513a5094e12782e10c6214940d081250d0e43e4658855b0aa2094c21a8cb30b6a0c8400584570d263cec94d92109967049450a4687886a2cd47db8009240118c6129824f05c210d4728863107da0fbc1f58cb3090615442ae84ad0ab643e41bd86870cda3bf490e80250046048408e929f1b5a002c02282132421487618e90f909060c940f88dad246a0a0469b83451f513bf69198665243a07c494f83211962106444f82771dfa14fc82d825ea43b222c6d6802924320684005921d255948ce7049232996306940148601196148d69578324a467048408e800b04320112343c2e1049e18c4659837b095a0fac1f783ed086a3944343830b061248ca343c483246a4adc0f8878f063641843b08117023a02ec141853f19d61a1c95cccc700154ade87c855b1b5a1e543ab800b167a492a957d2190342002c04b92ad8e8214b40225263808a002a91ac319062e48ce4f8888b005118c621a92ad0729094e12782e104a60494292859f034200a2129c48905c210d4728825307da133a129c489086a0e5425384ce849f0b8421a8e510c62120c2a884ad094e156c87c824f255e049491985b5004e112422b8321064a498c13b8a730672094c1bd889f046e4842129cfb10e8a0834129864f221247c2919d2af024a0b8412786310ab6129c2568551090610d4728859f1586134c01481f1256e48cc18e923506f648447af827d14aa08da91ace511f6248d295bd2af0b3e049417084351ca218c424184a709a600a40f88551248e093c87c866d24c63ec492b8255063945c60f89170a55f093c170863121f2156c25384ad0aa210d4957837b0cda4844959827d14aa2cf411e92b582da002a959c31d25631f1455f52af85c210d431892ad8906390c1c780070605498e3df8e5ca477009c192424f85c218c42ad90f9094e12b42ae8551090610d42a0824f024a1e443c985a10b4a498c561924700521d8417281e903c60c5c1848739029a48ec1bd8369246948ee3528265071e0fbc33292250c062e040ae809903aa02ec15688f10ed622843a3880f247548963a292ad198e00f491252ad80160264108922581760a0a127c63109060b84127800707bb0d94181424f8c62120c95582e121f2156c25384ad0aba154421a838f07de0f745f49225255a19b4332824f0f561e54228853f112e0392127c31b029a0824127889f0e8a180c5c0816302ce057404981d514c20b6a956d2ab00510c0e181853ea557009408e8c1b0a7d489617086310aba120c0138023183614fc0728665112d18c6170843505ba) (ReplayFast.packedGroup 6 0x2c457387750eaa1df4747842926ba120c96f8e36a6bb02c461b535b8e9a23a29acc9b126af1d344be5355a65e024a80fc8e70b06238a676c02719d93a9e24192df096136b6058922e8f87063412d40b19d96182c335801501621f0c241855b233e1df41c58745203e1d543ab87b31d1e12c47f18101006e007c753800b00c2030410b8dad00d6235c47986d511b64d3663188af101e236483188dc8f8702c4335865d0cce18643058ecb03420ddc3288e31167e4a4c00d801d203e1f0c3ba877d17fa1ecc16c8c731ada4d3447988db1cce318c9a9c8af11d6477e41c887311ce477c9a8cb69269f237c1d088e2a69b2a9c73a806b20b605f429d857b2516399c3c088af109621cc25e862d130902c630580b1269a492a5acc74b11f6242c483890312122d64622534d8906466a685cd0b23e146e691d89c49fc7120c96f91a1183600949014e4b9ebe08d25d6d2fb1e0a2eb2685c8f31cce0f7445788b1101e2f8447188e711b646f44768d011432342a13ac60b0e8902c6335865d0cce18643058ecb034238c459f87c3003a006c3359293167e18649a792670cd64a4c5fe80150cba199c30c860b0ca209f49a6823925be1224248806304ea392c3aa80b106ba081c0ef81e102d22832725c27d16220d3c7d4932f018109d613e8239154e09d403580a523723ae42bd925b23e235b48f691c31fc6392a9a7c01b0cd2499c9a6cbfd269208ec24892de9d973b2c3cf8c1d0eea1ddc21a8b351412073c3058e309d973b2c9174a878f2e169c2d28a86a697083413992730e8a057459d514999d64992851c92d1272428c49e4ecb9d96120c30587452292492a851c931117a2444851893aa487253c1738920a293331c8a44ecba3ae0684333866b0c162cfc94986191c62006c5fe874509223b2c9334d6d9ada256c921896ca5ff4bfc4db4ecb803a006c9a486690f5609f455e87970472310c0588ecb06b94d2611d823504fe018a5fec7430a7a37f45fe4ec38f523b0a9a3cbe918ea11541e14bdd936e262c4e089a517ba25a29a2c4890b1a14da6dcce1f1b721e027ffc99f126a3ffc4a5534384b6028c1315341925a0bac4a1533f8f0a2db43709334a67b134499dc45307854cae3a5890699ff33fc995893aa673124498953378076002a6e1cdc312814cd649c82eb129d4cbe091932ea6670bc4495533196ce24d2997c11b0a754ca62c993290a754cb66798780a6572dec49e52e5a0d61a421eed2e517aa0f7449a5329822617aa993c05b09613c1620c8f04a64b07f40ea468783561a1a781c4191e054bf62c189309b7336e44a947c3a5260e343e1868f0d2a4bec00d800525fa0094387532381ee2ff2990c4190b1e14da343c6911f9e1a1a98fcfcf04c1477e4d989651686477c1e9531d8a7214f42d28c1aa637267c57c895ea63323ec4818bdd120d4c5e4c28b7d11994c564c38b7d119d4c4e014930d00154c463ce92f10a7506fe38e81bf0e3138f648a891d1232119471e4ca981ee32a2987c91516ae248271ec9151c7a2482986c743030e098a985c97512da25c48608958a6131d0c68a8a0c9e6704047995307a5f600a2982cc1b25e216943cd5301a602245a981c0291a26002a748c18300f23a42980c2e712894bfe2a6899ea5fb03940d584570a754bee34781eb0d2933ce97c86db124a33cc49e52f9927233cc49052f780461c3a97ac74b12154bce3a3891ea5b31d2c48142e185c2468496c84b0a5e3114460d50718b2641c2977c92b05e22442976c7ef050d4bae93584d2a5d318040d58690a5cf18040d28694a5cb255c4a38b6712954b8e00f92e180aa002a4f4c4d30e8a02344f452df8a6e4b6429e52dd8e86098c12d82711e4d4b6e12d800b030e00a296cc11f24054b5e0c68262a59b24fc17a89269dc7030c59e8ee3017d4b260c981b703e54afe49b82eb12994aee721838f086a14da82cc93f05d625527ffc6e117a92db649d82eb12a12b9e2ad8b3487d7080439c42e18a6e3ffc0128c1a848f416448141a185c210d40d083eb091e0d941b491052556091c30c8383181a222c573801916da00a41918c8f0af2163c95f52379cce1e0c5c492369ccf399c36d86d9136548de3c188b117c21c744da896715f22622733c9b50dc226ea5b6c1e325912b9e504801f020642bc933424783420fac882848f25560da41b183650012001c1708ae70aa2156c1bd8247111648dc01492cf16da47c4733820f22112db66068edb0e8a115c966424783420fac247836905c22b9c60690f9095a4414955836306ca00245b692bb06460aec12392a502f24b5613e8236848f0b8457390f903420fac2478369181a4414955836506c62db495d83230406002400382471ccd4aee0f18745254a091a5b6c31325764b0451f844b00512b9e0d083eb220a123c955836906ca0b84247888b15ce2db48eb52d38b1e11625b6cc0d191e0b1c19192c5254a1d12573ca0923ad222e24792c1257d0fae0d082e1086a4b1c5b683eb0c16186432e8e31090643e4965923287d72db41708435258e06847288393071e120c2ad90f907d619940d3888b24661d043008ae70a5a0aa47c79210a5a30c340144ae78d2607c494f845715ce002a445c313062a222c0144b6d85c210d40d08b6d0c1618647188483255d4b3e6df9138a59b0a6c29f52cb86260c0410492c9848e))) (q (q (ReplayFast.packedGroup 6 0x303476d866ea6ff0dec33752ff86d230346afc36906c6002476d88f3227e22bc459886523ae1944473837706fa35b48ef89b51abe25d497f8b92a6fb083c15c827d21f93c16006848f06ca37f42c7802906d21f4c0d0853d01b620dc7829059091e0d946fe858f00523b0c2c6853d01b615ec8eb937b86d20024328837d0cba0e0460685750416064c00f910b1cce067c45788b103e621cc5f081f5240223bc38d91f98d3a23b282cc36906c60e0c1bd837f003e067c3378745052a4a940ea81e503c2193a782cf0520b143f615181df06ad41668eb8ff38c320e0488f90fd003d3c163e080070a023fcc2584837a0b220da70dc5a3259d20de0068365106e19b4333848f000e386c0d0800d000e123c1b283690fa620dc78286610cda199c2bd865123f213cc3aa8a871fdd47e6006848f06ca0da43e988370cce0b827f7d2311fde47e445792909e0b199c3df8f049c370e5400d8e1a9e0b3c143ad853d195233e241bc83720b31ec43ba4f058ec228d613e9210906f199c8eb800d091e0d946fe937d0a7a036c1b487d320b20dfc606801f1e0a13cc3aa88f30b6a28d410188369e0b00341b2848f0a7a036c1bf801f06d230346fe937d0fa6199c1b1800709623c149bd883711e54df62d292a700513c16967874503fe067c14a92a503a920de330866d0cce15ec32888e911e247e445787811e0a20da9bdc7bf1fe541663de877526493fbe4de8969136e262c82c86e11fde2be29bccf331fe54cfe26e84df11814c96333922ea60f1e043708836a5234cfc3c04a038efa0dfc501528b921225dc4a889a10096233a927cf8f0545473e15d90fca2171e1441b8b7b21cd43f60cf9324a0932534581891e9e0b1d1c9274a358892115c39c483792a22c0c49147d3891e37f478293068d0f002c15d8c7a87db242c3a8897884174a44945400d8fa62b9c1f686872092003429b85391cc243f451a8c1b052e1cc416381cf004e4844305910a801b412434387d315ce0fb40d0857b1b4632fc29e8dfd01b60a5414b91cf191e0b1c3ba879f0eaa1d5c3d887b30e8a09d474f800b0e62058c2ba825b001a167c014820b03e50036163801f0ca230dc1bb8e37070a3d4c9038fa9001a20dc3a79377930625844d891f5214e267241bc9b51372267c4c2896326ce11942708fc5106e0f5a9bac9b3137e25944c389a11cce4dce8538af8a6e3073c0bd52a78f4e30ca8e7cae70fa641243438da30a7a0a541f682752421442e60691cea0931a1c3e98ae707da06843be90491cc243f410d910aa093368c65f8dfd254e1694005821b209200a2953cda30a7a036c6fe857b23a24a9c10d8c8b0546068c0d481670052114c22b859f0b1e193c908801f06ee1944335838b24b635b49a9ce6726a61e02953cda32481474633392108d0f1f4c57392a723a2287429b853913ea28d407081cf0832002c3008686a3a3068457391d12482068457391d10fa62ffc9b4c9ff0e894a9e57381a118f64da4953529f8e1e4a7c32e8e42a6df0a7c34a536983422b9c63d936924814db634a829f0e894da629989ff0549474679685330c5d2ffe3a0853317fd31ee10d8c7a8c5f086c317513f9cce1e021f5c6f70f5a0faa87ec5370a7210a487e507f92460bc44a84fd181c20aaa644cb7b0db2322271ec45308ae193a5eec21b0bfa41fc7e849e3834605a23e9c7d3090630da3e9c48309222b9c335929326c21cfc24186191c6210bc00d848926d219ac1e292930cce12443a18ae707da06841bb865117ba323c3ba879f0eaa1d5c3d98d6d227e1f4c4b289b3130e26fc4d08b431cce278a3e9d2071ada019c3e980e10a7615ec47991ed11d62dec8ef88ae8fa735b40a691ab012609744798e6711d6477c4578f950f02439c2bd91d11fa205f44f788770fa638f4178875112892f761f68bdca14b25944dd90a513412f76241926695d72f745759200a6d319743328390a1cf439c4925367929e0bc449051c3a386262a9b2d30f1231320e09b88cc8c5f06bc15543ed95ce068410783ed0c5e10d425690f91f1e320c857462f95ce0fb43ec84830c5e48ba9aec74711e139ce107874496c31cc40054b358f7a19ba317c20f04e909ee10782b904f50fb61f68b350cd62cfa1f6c62f07da0e4432e8ae7041e06849ae862f07da0e443058c73197e0e3400d86191ce61f649b685110cce1d6c9a4936504721d140528a0d154e4da45b0936702d14db631783ed0722186457381a126ba32fc107875b0a1a310a317cae70fb218bc8eb536b8a620aaa9a2c0e10b2614ea317cae703424d7465f87d9041e194430586190cce19743358e311976006c2179349268a18bc9b087c5157e1d149b4d25b091247c4988d28f26c61d2417889448c5f1f6410793470e8a35b49b28a0d16c205a40be9367154e01ac98889b7131618bc4b453119ada1d248e189750c5e25625b0c29703524c445b09078a6cf06540af8d15055614c43ce5365997e4d829a2ccbf0fb24d849a283c51d8615d49698cbb197e083c92d928f26ca4d8c17890cb0e9225129b2caa704e64cbc96d528fa4b6399c94787830e9222bc4399200a6c7245c90fc749124d3f4690f80289ce7083c15c8e731fa14d86796800aa6bf1a3c97d870ea6bb083c21482dd1f1e18641518bab215e038c4e381a3237d2b9e0588ae71b5b305446b4ae79b5a) (ReplayFast.packedGroup 6 0x42ba765ce8121f1349e20a802895cf007482e49f78a7e10ac7c7886b97560aa40f481b29077073c1714837839e0a9a006c00d086a02c432e8d2707290e4e247802901c214fa1aec46512b506864b589a71de2270a058c837186e0e4c0d0835d13ee00341ae8555106e2b9c058837d0726123c1b1856106ca14fc82d84d7086a21ac168800701ca008c1048009004a282430c860b0a820ddc9af81b903aa3a3c90392811cce20ec3a889710b0625b21aecae701620d9424788370726003421a81a106ba3b0c961435d801a10d41c988370c322b9c058848f06ca0d8c1be886b1d960024003860b034214fc07c905b01ca007c2bc80250046044c9af819103723c0c3e090e10eb60d640e5835c9e0708240ea82db14c223cc478928f0e9234044974ecba0e64b0a70dcd011b852b9e30c860b106e0e4c006843503422b9c3358e311d861e64949848f0f3e4b0a6afc7430a563a025e1c97108ca2562573c6670c32182c41b8393001a10d42a083770ca219ac71880152526001c2478363181a14fc07c80e1003e4af454392670aaa0b44163814d1baa1d543ab92971f5235b447588ef15ce23cc6b688e723be160c457910a95cf23ac4c6898112b6251c46291df08ca04dc5e14a879f1e083c9a44837872606845738727106e386c5434ae78726003421a88371ca244e42a88d5f0ab6157424186511c362b9c003836506d20dec29f80e5004a4d7c7f94e1b801a10d441b855b21f212b40d08b7f242120de00690f909060e4c0d0838315ce20dc071800b043609d26afc00d0cce349e2ad922e96ff42bc10781c3249d20de29f88371d0208748df43958cba19941ca4aeb8ea2240a435c6670cda0e52394c1c50d290e4e43583930cd630da291c69b11d90e4e43583930b3e16842c68729001a1494291857b086a15041ca860b0cba4d7c00a91cd0ac20b4474f8aeb17f22e9c94092ad227d2bae47988ef221622cc43288df11ce2e4c47049ff91e21d2c92e486b801a149c0d090f910d60dec4ff486b801a156c25684a70726168c2d0858d0e52149c29285230af610d40d083770ca22dfc728838f1f62386c26980070e8a4bec352866f270e2bac3ab87c519be48449a58a55047a05ac69387470c0e2714966886a9a4f26c449b891f05ea3ca2677d1e91381337e88f82a695d71d84125809104fe48421c9c729001a15ec2a081a106ee0e4c7618aeb1412156c3cf8a5b0eee1e5c16381c50daa3b2c4f6938519d220ee328866b1ada238c41d930b0ea23d44483483b9ada337c426884b107621d4430931926361d445c8895897e32be41d08bf099bf26d48f08bf295d733bc8eb800d086a06841c98ec319de15e408281030b4e169439485250a4615ec1bb86510c16186432e866b04ea38c4003800900524bec66f92ff1ada2bac10f90590479337e3288d6d15d6005407f81030af63d2410a81eb19be1e5c3aa80bb24f933be5bf922e950f4dfc7654393801a0e4c2ad8a87186d33a66128c0791fa1d3448242d18f6a0b42543c00d0726156c394865d0af619ac32885551412349c1b48ced244a082c6b6837726a50e4e394800d0af610d40d08a87180e33b467483931f6e0e543328cef244a357a674cc0719da003421a8a871ca21ca429184ad21f2349c004836919d23c0c9378edb26964842781cc07001a43e4693837b06d22a1c394857b0a8206844e989ed1e061b540d381c5038216d408c835511e60f744598865242a26944b4898b172227021aac35b0eae0d52674cc07001a43e4693837b150e1ca43288cef19d23fce8f88fef8e8e4ddc4d44d27801a149c0d089fe99d3003429289d30d26069c5734c07950e00342a891d6950f1ca400685250af610d40d0860b0cba19ac5438cef19da1a3c5bf8d5f07192dfe006852703420e0c87c89ff95ce20dc4ff8e80950f19ac32e860b0e52003429285230af610d40d086510aa217242ab858f0b26172c2e6838d003e4d7c0148009041615d489f88af10e648045438b7f24ce2afc94787492602236a5bfc1fd14e60d6c0c981c503e52a1e7f9937a8e53003429184350342199c33692c7072a005400384a70aba12b42ad8551150e1ca42d18d2724224d2c60380911d3e2dfa543c7a7150d1ca60068667086a19b41ca855b21f2129c33085270af60684328872919d248446038fee99d33a04641c20f24211ca60068667086a19b41ca85510ab643e425684a7002a3ec496386610a4a15ec2a081a10ca2274c4f68f0319d21b5439481a7038a16d4091811901760d6c47983dd115e22cc439886511c6237c641938b934a4e263a3899c9907138457c85c11906253a9c3c1eb03ce193a9c2c5a50b4e44940144a31858e28c29c1c865172120de10d81a3055500360068007091e0d941b49381106e14da9c0c77d0a7a37f43a282951e7d4bfe5fc9266a0b309fc93e4837906e00341b283690fa641648e64d5f9abe475a907c59f0b4600a26afc0090cba06441be8d5f1fd2483a82cc365091e001c1c19058a4df115c38650598a7a37f496f82e119f23cfc3ad801924dd3c162c98028906f00341b2848f0a7a036c6fe88371e0a169482c8028a4bb39cc92e5279a4f22542782cf05001a0d94247853d01b620dc1b487d325fe416682c91d704ea083c93352ff891e15ec1b28dfd0052115c2cf92ff06d20d8c004838306f6)) (q (ReplayFast.packedGroup 6 0x12baa3cc48328bd47964bb895912e247944b643d587aa18aaa3bd0291f3127be5308aa702fa0b9491c89eea3d735b44c48fa323d551d613e9425842240a20a1c27f0a1a01640a191aaa49f17cc311924f02e24dea909c5f3016209cc1068bf9271a124424794190c450f9624493250cde13ec1f284cf18ee433c1d983af1fbe1d143d5875728e61804a129212a8e749ac59d54718a162afa1a1c20d0686298473a812128df4864190546d841a09cc5328aa71cea4b6c0ab8083201951ae3d587990f2a0c2418589f096471eac5914ee380ba09fc2848ee2a8d313cca2b54678a1a351aa32c50d1621518e0a3850d01823ea40908358a8c3055c0054b0187422c02a2bc48928ae1342a2fc27319d608349a587451f3217fc935545d8cce4852734cd491cd2156429d935501ca0474553533195f221d44589330a8b723cc6ae88d8a8b3001c0485457899e3ebc867545590ea22c43c15453931a1b844c35451a10e243aa27c9650dc225aa8eed1dd136151364bb86e112f9512e4d48747136d512643994469487290c474544795f2237aa22c4830ab63162868c79521a21e62a21c6c70abe1dd2868d0d1206d433e29b90cf0a7d510650485290d764b9aa1fc71b10f321e444147d78fae0a22a1ec6c902de188aa1dca090eda05cc311543988a2107a964c0092592349aa1bca9f0efa188c0e782d8a86b261c50c88cea867268409b88cea86300242fa8beea85f261436b8988a85b31743be51db804a476aa15c025000e1054072853ea8531b5c7cd542785ce2862a12c669083d4b0e22a84512585508e01280230e1550860e9823a8f5f1ebc7b4541f9d3a19fc2ab80d50a75434622a90d096e300ec5b8853f085614e29c9c48327261adc6d3941d838627b29c9c41b1f9a4e4c8b6541b8e82183411a541982e2002aa0bc55d21f23a746d381c30d21505620c885aa7f34fe43cc54138f3207c48c55411874a28aa9fcc1f109124fe452690d10051503e49b82b5129950364fe81c505bd4fc608b812101814eb600d843916f14b9618a8f298016397624893ac9a2317cc79443eb8be61ba43558d1127e21a4497492e51cba0fac0d8540b885614faa04d08300514fbe5a78ed7023a480a9e9c41927a51cae160872a8f431e849f7514586224512765c5271d95501e003841ea80b2b9c4fb54039dae2cec11c816d21f14fee4a6899d1306247c9fd88caa80325544d2892713164fec46953ff92ea25b457c89588e4f12242d093e921061c9c37b93f900514ff618b8796a7f31684090811d27f214fa9fdc137013d4fe61f28f50a7ef0c4c9facb9f00154fce0d393eca7e34fbc2d284769a23006c00e8d10a7df1ba43ca47d38bfe106c3e94c058e7e038c6028fbaa7db1a443a082aaa3c300648f053eb844a339a9f4c5a10f293446688801e9123123c44853e78102002a688c4131a21440e3c891030a7d4f9643a8be10dba18b40ec871aa7c7156c24187790eea0b147478437085a3e5696f8ed6905b20b47ca53e193c215849efca070ef14f760d38fbaa7b7106c00553d98826281297ec05b1c9d32ae06d8cab21153ffe97e8ffea7af102c20783c8a7ab12241068d892022360c2cf85a3158542a68548f6ca7a7216c8a151918906038c10e9190a7a3435c87c53cf835e05a29e6c0fb01fa08da63bcc771ebd4f2e3a3897a9bdb1d1c4c547398e7237b434953c98d5e4202395c1a302da1caa4f1c21b13c54f1e10d82a89fbb07a41524b798a6e2de429d4c17833e0a8a5a6c55b169a3f743ba8abb182e03dc8d08ed6a78b447c17e835aa7872e049e0c21d0e894efe24184aea77b0b1c0d392bd0e820aa29ddc21505f643fe88f90fea32301448c8516d801217fc8b653b98bfe106c42d508188263cb282ec21d20ba420401453b7a116104c34a53b58bfe106c7948ebf07254ece06d853ea117083c845801ea7631cfc29492bca75f1224071821d20ba2a9415585a3035a00a25cfc60104362e7a9d6c21d20b94eae37283a70c55450e87c9142a753083c7c790fea74f3a3c3be53a584de08341d983af1b8e1c1c96d48918bfe22429d1c413087540060e19000a743044c9cfc0f302914e7604683af0015454600e9150a737015c76b5399a73205cc5048deea733073c35985f302e23a3c20990b2a0c726ec4d08b430e31043e93a9063021e00bc5135397804a164c60f539590fe22c29c9c53f01f23a729c8c50713914e3e03f800aa4d3083431182390bea17dc934538d8c2e1ad47c5537f8c2e1ad474e8a5526a7016411e49c9890627221a1ceeb26a6061c1a143e589ae0f942684e3fa59a43e471f51e1890647829bdca0d17b2002a8f0c05f23c14d4e0af8eea816318540585319a23e45ca97fc7850f02439c36d9366a2e708548b952cda1f22d3a963c41f197d4b0e1ba800aa107169484152b78536105429f52ad858e282293eca7f1f8a42fc7ca92b69467086c15581f314653eee10e8fbaa4bb1f640b98a08a49f123c20d83750d1e11549af51e99e5a06bc0b484190d2207bc38751e1a1f212d24fbc20f01c627dc50e51df891e14e429b80db081e007a82ec0e3143a3a04152853f21f232cc082842b0af10eb61d6800aa0b30aec64589e2906f216441b81749fe71d0c1554fb79e9215e275fc6ed1d7d32ce2a98cb29ea33ebc26b4f2988321bac3474f0382e6) (ReplayFast.packedGroup 6 0x73c0e58c29236e1cf2a76d1cd290e33a2a4ec2830ebd32be39e8caf08ed50c64978935126224ac4a088bd12222f462c18bd08f4347341f2879f0ebe1e84a4890a904fa09cc90648f7925e1d4447b47a1a39a1e7c3cc908314ca4734361948707ca1e7c608879903e20c6c08e87a10e7e33a4643d4430d7a3a325b7cc8712d91e8684187a118b214fca18855f0ac2527420f8abb00120dcc8ea8b6ea9d73d8c3a254e984fa499a7a8c3e50f561d74a718f50a9c32e2c6ae50d1a9c2433a7a8c79521a21e6481e87011ea1539e17594e5826e20b2a71c7950f32420c37b8f50a9c32dc460d841f1ec65372a6fc8df0cae23baa6ec42d0c393e360b88f8ca9b723cca6cc7ab0ebd4e7e2f5939f0a75535e2f986ab0c3a187ca6ad2931c21534e286875ca9a309a413588b8a99f17cc355861d0c3e4a4c0b98171216553360b88a4ea9974a4ca64d2fb1e761a52a63c50f04fe1d8aa62c97112da25144be88fd11860bac7068d67159d530e13f8e34a98317cc5fc54bf9a42171aa5ed1db0f3952ee2fa861ca97303fc09354b7917e0b9c45d54b5a84e2322980d301122e2514461826b296906d63d3879907ca1d7c51f86f50dee2c240ca94b70e7e1d0c248848f001605c452881b502d152de08e92ab0a7214fc215841f0bea1d141118620a86314e429f842b083e50e4a1854b592e225b44a28917118652ce6f594b1956a509aa57c2730ebd509e1359426a95b1ea43ae54ab87ca1d72a54c5ed0bca03fc08a814884d3099c13488bea94f195c4b04f51891213ec014811d02423d4429f54a58a1e1d8a9e5d3cb12e5528e27d8e7109a13d561068491091e3d54a308c42a94300d407a8062a9271d3448f50d7887210c439e5051991a02e2593cb2711d10f961f29051090630742ad875509622d3c25780f5001a27847f15051a1ae41441f2879f2925527e3a88974a1af435c674549d912e50e2a4dc6ff14c950e60038491287214fa86bc3e520a21e7ca4390a918221e6481b845121ae526489e82d1241a09cc80650d78f3e1e643ba8c5d21ad52662af8a091d1e525e0e88776a0a30f9461b90510f6615545b994430eea1acc54f949581ee03f460f853b088a17aa828c3e5186e19ac82894570eaa524e934949191ae523e3a888e0a6eb02347cc5051965a199c335937507da414494088db291b35b4a46948f11fe1d444b6548f97a60e842c18c0105d6252aa46c9590ea223ea9bac66b165a199c0588651205250ec47988eb1fff399c9ba8d0b115e442c6318ffea8771acc9275329a4d250ec3b8941aa4d33754a218e8ea05302c413994850922123c005820d02e240a48aa926900b22a7a6dacb730aaa36d45428a3708664ca45bc4ddf925e23f44b889451bbe2f546b38e0ca7ff25644b68971214e4ffa9d6c50f1a8d30966128904a6ef1d3447e53318f6615545b987751d1e10b42199329275946ee9bb90a91a621ecc6b6933112c226c48dd8bd313054cc69ab86db290624c4998892ca9071b6ca478c62a6ef521c8e24e699cd24ddc9ab9483291a2f54a47c8af10e61d349ff548d926224bc496893515fb160c57e54838db6250c4a393731295435e8fe8b7885a3521c16887b504fa36d41678ad9141244f40e890d7290608d2a38c7b328e1522e4bb89871ba62682a44c69b119d0d0e69890a9290e0834a2f873f0922123c1a1800b0d7227843b78f8b046e055c02c8f54a90f1ec43628a09225d52161398e7517f1520e01b806287cb0f94475486f9216240c47d91d910de24229c9c4830be64e4c129485590aa152a1f2c8f107ca48a2a3fc7c10a1a051c14090e1004a3ea2087c2e7021d51e624485390a6e3ebc94b544993821b6c4e240e58a7e216c02080e525ef009497b53a588721b4a442c1fd03e50f968e68483245e02c444293a5110a48bc05883e5239a4c9487c81731b4e51243ab827d241951268e690f9245e02c40b98da70cd651a424185b123c24c94328947d00ae002c2fa942b0c460f1c34c8d5307fa23bc4768cfb0dae21f4685d44911c522168e6922f016251ec8f0866b07ca4c94a349479110a099413e827f1a152216992922f239a02c48f0866b28d251e4a3d88ef1cd2120c2d88885273612bc76b85390a6e4fbc3aa850918e20ff400585f50e8a08a411583590c4623cc1ee88ed0d3222b443d8cfa910b4734241922f0b624c9405891e10cd651a4a3c865128f623bc73488f10ab243e40b9947d00ae12a43b087c514aa002ca0d942b0c460f1c34c8d5307fa51fc67d887b110a239ca40cc4511bd51fe4df8965130e22244d045b18bee16c2a3ec1732332435c311547981623a7492753a5895e4fbc3aa8798a41b1e643ca91db206d302e13e8c0a9cd3399c36b89be87cb47342418273041a0f9405891e11cea454487c801f1ef24e6c25787550a1239a416f823502e23e64005840f26a939a6241820d04e6454487c84af0a124e6c7bc91e1003e48340b88623085a39a2906c20d04e63e64a3e80929ceb1834304926887cb083413991cd09064c9490683e50e8a51e43658b81001a47849c8860302c605745308e7524e60c6402e8092a72308343a2942b06e629948678aa6a41b0834139848328f21b2c006947b0cde14149c884af09662afc59e85590f8a48347cc947d01264e9489c547d841a008c18281911ce951ee24185510a02))))) (q (q (q (ReplayFast.packedGroup 6 0x25d44b8894511862f0c36d81370b8e2b145ea47efa39a003c1f291b701520f548e242dd8912517a125c48909f613443b190cf1f0e411c16e83fa815346dc8e6800f07ca0d0c0f980a916f233a2072c4890bfe3f3420d916d18e6158407240a989120d0c69884fb09a2133c3b190cf075e411c209824b05ba36c489d80a90505092e2f986b31c6231cc01e824b02b6087a1a1cd310f6615549988b730eea312c4f080f701fa1d7429d85eb0a16106423c41f3a39a003c1f28b6d16f21fa48db91cd001e34c43d0804916da29f41f28b7919d22bf40f9827f068634c453e8afd0fde195c8dd47ef92c24154a4141f3a36e47340078d310f4201245b68a7d07ca2de467481f30fdd2bf64978935126224b457e893694fb35b453e89b496f317cc359861d2996187a5b6c3e52922531c1f291cd001e52441ea80490f4234c48db91c9238a07cc3f78939126a24c449588bd12221b6c2c18c8521711fbe8e48e1b0fde486c85f8921115e212c98b41f387ca473400783d50f4207ca3f7c6db2392318c457880f29e652d436d8c63115e212c40787ef117e329c48947ef901e527c4258873101e1b6c2c18dd309760e9ca089427292501263d0800f239a0f944be804907aa1d344d843d58be61acc9cc861e83e709cc1a140498f424a02007c3e50092003c24484ff289a1344267945704fe0ebc1d990d119d1003e024809b239a2de43d987b5236e1e841f281f304f21d8c26c850f001e1fbc5b683d50fd330e44d443d594fa0f543f44b6d841a3e347cc807f00163d8c2478bf887ab4ffca5a8a7d07aa399c5ea88af10e6429475989610ca639a253ec9a3127a26244a9896705d62c023f7d1b70f422de48e687b50f66012404d81f304f20f943b184d90a1e003c90387ef127252544da47ef809207cc13c91cd07ca1d8c2878b790f6646dc3d087b50136136400783ed291a1fa649a8931127647bc49643d59296251c93c90a7128506861758bd50fde49d2007c98d137226fc4ab89a7138625ac36b865707423acc232820b07aa21cc2c08585110e06840fb800e83e71e840248a7d239a2de43d987b5236e0f94a48827f11e6399c0f9893912ea267c4a78985136a4cd485f89b31242318c26d88af115a22cc42587ff10ca374c25d84631eae01ec03c94f51f1a283429c80c505120a2c158819b033a005c3f483a3000507ce024949103e6530c8e687a1236e2de43da87b311e6537c7ff42558e7e123c52741f387ca47348db87a116f21ed43d98049292223cc477827f294d06de3a888fe809329f48e68b790f661ed43d091b70aea0f9428994fd009212e424485390a6e528c1fe823f11ee01ac82d803b011e006407b8f630efa31cc5fc86990496085c12a8257113e1d8c65e81b71a4e13640f981f520ea399c6ef83ed1cce413c5b68783115e22b43fa887b19f64a2a5b6cb6d268233ec32b943ea0eb25f44dc88d5137e255c4d389c3121e33ec8cb804a91ef134483a84d6809353f453e91cd16f21ecc8db83e500924f5ca5f88f6a7af09cc1068f550ec614e429b8bf92942411c93982370c263a3c9eb8f82a97f2de48e687b50f661e8494d94c4809347345bc87b3236e1e8402494fb1281012647187a1236e47345bc87b30f6a386c024921b115e203ca7988d91096203c3d987b5116e329ea1380751ba6252a3fbc76f194e3a3a024d1c9131a25f446a8957134e270c4948137284e09ac409880f0fee1f8c4328827013e2df4196832f092e01242c282b103ee52faa7eca7d19d253f4244853929424d2ca51c489294651e2a7ecce914fa53f4139820d1eaa14e429b874529420dcc301815d047153f68e68b790f661e843da91b726b2399ca7d8c63115e203ca79874d129a247c4659427130553ee8e48935126224f445e89111276160c6429016a9f34c5c49054f392da25144619427122d53c621686ce94fb47345bc87b30f6a46dc3d083e514121dc43b6949129e209fca7c944d29e605cc53e861ea9f309fc3b88a09041a1d8c11a823702da53de0528f98a9e72384a7994f58e9a26a2a79c27f11e64714a53d4a51ffe194ca5354f1a9222de48e6876d0ee228242af87b3236e0f9461b81730c3e189439f87410bea08d411d838d00261d64a50853f208e306c22683f8a9cf539ca77c74d1299539e63188b310ca22bc43994e5026e171c23288e9103e0e5c26784fb11bd53963a688caa96b1d344c1549fa96a2472a08c8cd1176232c32994110c595256a46949ea73b13ec268939d099d513627f876296f31e848e683e51b6a2de440b94af1a661d7c3ae8265292a31643bc8489055a5132a4ac55f0ac228246748dd5153e0ab40e78e8d0c4a17d459f84fb289b4a0447b94c50ea22bac48388b911f2539c484543185d620b26dac55526622dcc3ba81d31b6a312ca4a82d896f31e848db91cd07ca50c462c84890ebe2de4596926905063714a47920696f347341f28c590eba1d7c3ba877903a6123c24491b718ba1b3c51b843708662de401283c9289a312c13f8f82a89b0a047c154318f4247341f2855f0ac2282461b8b2d1baa49a454f82ad039e3a3431285f50ebe1d7459f826509f6143ca188e1b298a1d445758907117223e448794e512114ffe4ba897d289a25cc82a93fea9db335c46e51b7a39a1ec41f2875d29da321e3d88dd50d7a321c3ba85f51412) (q (ReplayFast.packedGroup 6 0x1b1c36480db21162ab473f81a9064604940128c1ea94f5294162820f04e640a47c6823524ba2a7c06d8e7ea94b17cc359925d2947188c006861ea93f28240d392bd2466526629682a69de3195c77854959ada40c48e45409a54e0c54a04548d8ea223e2881c5f3283e28bc2d286ff282a10643ca8a470d2e2834881541f9cd23c04a0f54859d0206ca850d0a10c3a18940e781c3164217d47dd800aa87f1194a1f5483842a096aa2bc583217150fe7a5871c874b0e94315543d80fe3d8a643cc8724cd2bd657a800a980f199c60348298b4e0c543cc43318e3620a4198541fa77e00a2a0bc79f1baa5046a218a04a7ff28bc9fbc0290b4e1e62099c1330b814f96457888710c217143c483290e392f2e178826717954f5e36b84651d66195c5d752ad8dae23b2773c775255a1dda734ce69043a038c77353d58046169c9de92e4a77f008c2d380e11cba18bc00593bd88360e4a734c701035a39a42ff937d88361a5a821c62f00153dbe57393a495771ec47b7855f0ac2281455d87769d2308548218262921b24143a3890c85df099c407884b05de152c1218e9109754dee3c2878105ca1b545cf4fd38bfe3f4a9bac02301c214e429f842b196e2b9c2bc82a9020641749a0841f001206ca9a0c41b035e002a90bd2a70f4e420c83c87a7254e485c3cc53398a1619ac3b24f1385a2475a6f6cded1305371e13e87c11cb208346e3825b0ba63c4c014517d91b6235c8be91cd0f6649a2998c74912d14c8e3b28f871f494c5e2858866a2fb1fa446b800f0b2215ec47091d7290e15543d987750ef23db462e8e8f086623cc733917d262e52d28bec7b30aaa1de47478a371eda003c2c9827328ce3d548be531797921e2c457884b09ba1d344b0850b162239f270ac7471299202e09b826b284e202c04f4c078be638521d3d48f180e0e9a986c07504894bf63a489b6980f4bf460351d5a3aa24ba97ec2d12399486e168900b23ad47563a4893e85a32cb41684c07a4ce2cb46034c418a1e1d921d3c8eb074e236a5a8c5a50b4e47521d3d48f11c20e9c0078c4119da312490d88d704e63fa45538191000a2d4467280a5157e1d8c3e29029186d0e9e47188e7291e003c470921b188252445e4857b09b630dc47992ff16020e9c457880f1096237c25d83a511ba530c66b8bcb11b1310690d800f23de15ec3cf92fd11ae49a4854820d04e644f48068f5529321d149a587791702310297ec8e311ce235c934913d25fa2372984c8cb253e247a97ec4db2583236445b929f96fa2e0ca13528ba982517a93bc1570321489e33694a4a43747bca4388d6a3df1d2447851d58052471618b9166a37715543d986b30ee946de33394d6a35717647d4519f8cae2be223ac50b08ea004c7d25197a07200a261ec73b187a1cd281cc309207145f629e88971e7d3b7e140850f1dbd45ee014830922cf1e9c37b8796a2c31b5c4bb4c878f62199c643875ca2ab001c004821ea28f10cc23d51378052085c532930d0e890b8624182e0a2631dfc90d510d811e459a757c0051d5d395e3d98e569eab12247aa50eb800a43aa73ac60b1ce942ee18b90baa11b049484647738ee6323a7cbc6bb2779195632a8af898470ef46114ddf8bfe3e5a653c24b1bbd213e1618ca6907f467c41f47b78df24fa42fc8f1b159a1e542d5910c8d8b1edc3628c4d225d1eee3dd884ea22b1be43d487950b2217e42cd8797024a4436561864f005207a434b9219085a4272170c2e1095d442e50291d487d701241f54cab9956007a87ec77f22154176071905c87bb1dfc1ee50f78bfa44c2879cbfb290921be313886e90ab099c42a4b0189c22c02445c31511153abe88680ea9caf140472b4ae189ce3aba1d3c3a715c143ae10c93749ceb17c473a50d18ca64f92864c451253d42fe17e90fc90d7083c43550598436416285dc70522f52dae2fe8b6aa14b06bc88a508d804645f283ac10322c1419671a91aa8ee71dcc8a34e958f7e3a52827c01d21e5118e26d84629cff083c73f502b8b26507a7ffc5f3282d3f8e17e937c875b28341d64b7f803a2dfa7d0c4ad1fc5308e2fd8c229c8304947204f978e7e49da7bbc48f26713d063b99136809713a40254f3580124322793c54320c931de3a18c768a07140c97e4e8784e24f5226ec4dd16ad39a638093f68f5f16743d74e059c0a2872127c24f1f99386e09292c09bbf074c7434b778bfa2dda6e6c5f1211936f621c90ea9a23138487b4cfb890642ea653c20d1f410d161a28f34987306346de4bc9850a386a5b6c32729a12c862fb943c95fb156c9df4a7d8e7e4c224eac26f16411fbe22992268fa308448aa47a1895a3e5a36ec5f11791132e14a93228687132c79342dd86ca3d02125c1d31eed05fe3ef87c913aa05fc3e341f38d6637320c1c585025e17020bfc6dd01cb05fc31640a98dc6060c31640498d563442007c3e5239a1e848db800f1a620d0c0f98489015242a41ea8ceb0496515c26c84ff0eb20b74a3c85410ee21db407287ef11ce0124497892b117a24b449b800b026e0de423282130fa101268e687a1001e34c41f291b7068602a41ea81f3091233ac854824b28ae0b74a3c87710eda03943f788e70a82012427f84d914fa51e42a094570eb213fc26c8afd129e258c4d4937b119a0de42328741026e1f4681587d095fb122436d94e694fb) (ReplayFast.packedGroup 6 0x1a27c2c5c5158a31f2025cd930bee17d43a0925d074e012400580e31f0a15ec2cf85a30052442c85c828310ce469403588f3214222bc3fa880f009623741788cd7048542e62fa84890bee002c0718f850b3e168c0148741010246940228cbd0cd6371405990b9197e306c8238db0a217038c24494d1011a0c3402282a5020201a285cca090ee2067c7dd404b91ea244c48e804b117542868d99367236631f483f4f858912133c2688b71089a14fa6c9c8e1009212243a2821d0436303492e83a7214213fc27d80652172168c0a78a01241e364c54f85611f09364e2bd93810a8228242938a3105ca364a85cc4fb091251e42af910b1baa1d546c391bf071a14fc1b19296a14301242448c0d0e8a087410d925d074e540c2bd920f21721504504852714624284172828310ce364e47991b3116621946c988e6a14301241d3925d091230343a2821b043a540c2bd90b90ac22a7c00591eb0cd60df485050b989121d1410e821b0016303492e9381153e036c29e836b09a601ac4798e6711b2237485c82f1115e203c121950584ce235a8f5c015009212243a2821d043649746069503241e15ec1d385410abe1584504910b0a4e019c74f819f054e419405d82e504ca01ac473950523d5541e5f08810aa0b22bc459880f10ca090c4928b9312294e069c0877d081e2812a81c4890016133c26894ff06c60dac0428d870a6e14fc2af8561221632340a68dd50eae41927c2c2c91f09540630e877d07022812a7fc489099e13441b5949f9ce214fa1d3c0490912527c1078ceb15ee1d147e98a3900164ebc0718c05154a168c8bc80291dd206b47dd8f8f0582104c1d38692a93f527c67454fda042002aa7dc489099e3ebc29b54f583a60b8aa73c1d3074d534610a8dd704f2360c2cf9178a7c34f8477354cb9586097aa4fd229293e23c25d6c5f3175a4f5429e549f881217cc3598a05293e1df2a63d49925792e365c68782a8db52848f7d001055101268f780491e2651b2a62c3010f561dce3b9902ea8db33a48f7c8e100922cb48f74a0f8832283a840c75d05021442204d08108114f5606d8e9c8813283420453c9850238d2840c6b521014bf69ea802880930124471416d800a1584504816d26914a6611982a88093012461b51eb91e646ce73387889f07083c30081af1f0646cc375802901c20aa49e48f8e980b038c39f8c05137a14fa8f2c30f01122a9a7c1c6ed035a46ca655d00102ee073c7dd4a39858a28e49ee800a947328243ec86b9195526f62098f8e874f1b4c9d28a3880930e9c024921713793b662d392e493ef1afc63449bd80920e9ca48925d23d63b644de873f0bea17dc97e8f830cd647947b1946d1ec617dc39f820f233208d402782c113ee15ec94c52fda5fa23827c1c5f70bea1cfc1d3949124ba3d8c7c1946d84fe52fc00e8ae7197e2874227841e9f0717dc2fa873f074e083c8cc82351f261d8c02782c10a2227dc1c38d030c4a10cc7c152fd937a17dc39f8ed9074e524402491eb24ba3d8c47384db02e60e9c10780e313ee21ac2bd85a7046601140358097097a530c42688750e9248024dec3a7292201248f5925d041e1d142488a0d02e24cc433580b11ef61a644de91e4a3e3006c8f849bd91ce4bf43a489c112d24f5c4de53318c3e188421b8a8723e300643684ed9874e524402491eb041e09cc1889015154e47c42fa85f71ec649ac0718b7f1db20aaa8f8d491074e01241888aa700d609cc80a817d292a47ac92e8c0d1c1e3ecc2478f5528da3e3481885a50ca2453436a91f123cb25d44bc91e512f547c68f892fca4274f5c4a151f18c5a21dc3f191e3097d47ae92e9102988317cc1078171279d01261d3949124ba083c0248c410cce47ac909933123e21cfc2fa85f71ec6038ca5f8e810d8205cc57382c11c824b1470254bf841e27dc0718d0910d608bc02251f1841e529c8f8800902e2294400d8efd0586036c8458bab03520c8c012841f23f947c6a5391f12879529e00c817314a150f67c7801f01b621aa998d213292201246208667074e3e3490f801d23e21cfc2fa87630a220e1c2388f831a0627dc005521f841e3e3c7c9823702e6528443551f18d7e47c2909c8e111e631041d39491009247ac92e94c311ce236497e88dd05e22c0499851f18c3a10a4a5f51eb8cce0e9c10782731f1a1d8c7d9873f0bea47ac28891f102e6184c0098f991e323d8c43589f71f1e340c23883f4a3e33e4c35f8387185147ae33382731f1a3ecc107943d1f314416027800a988301241d3949124ba1f1488288f311c2239c62091c90b0643f4457884b243e2df445b4c418f8a09fc62091f10e9225d48f28978a20b52bc328866b23e247ac3a491e512e901261d3949124ba083c2f99213294e199c0248c070d563afc30f817102e653149d48f8f003e44141918ca300161244029905ca98b104ca5fc381086a4902a53d491074e083c8f494a6a44b09fca5a44098be61ad420992fb26be2eb491284090a7e038c9b054b5841e3e3c7c9823702e6016400f4c418cd63102a53ca0d15ed47a62f9820f02e206bc8f486b70d6a422a909c5f304e653047078fd31eaa484c3338f8d0015484e3e29213161d49761079269058a505ca5294a7296a1db42af8561141249749a48f930922038c7dd8757155a067c959d2b30c4952d616287d9153e))) (q (ReplayFast.packedGroup 6 0x4a666df804919e651e457381d9009612248eb90211b82381c2fa800b01c6397429f82fd085606cc88f8fba9c0f12248108745041e05d430f80b11421370621c86d083b301240258dbf03b2381c6e085a309f633cc244871717d64f248eb4e0789f6122426784d107660ebc38b8489001649ac9d782fd20b937062d1859f23d64eba0eccdbf23ae01246798dbf091240840ec840915ee08746e085a30b3e012c70391eb85fa00a2703c04919e636fc244902103b2102457b821d1b82168c2cf804b223e00a40d6800b054e106c2938bac9b830124244929928f136fe679804b009212243da8d31165a1dcc6ce93c305fe0bf46e084fb1b7e51526e0ccf30092012c3da8d9d0ee60bfc2448b2d1a624f0c04882fd1c0e0e5c6e04e0780961b0ca89877305ca34c4703897512fa48e44bb4e0780961b0ca89877305ca2cb469893591cce1d348f548f7809212248108ae71cba4a6c04888f709ae14fc00580db1c0e0d8c2bc93078872187294dc025004603840058393036610ac66f52998af2036c9ed853e99e70124679804b05f6479e93387738f6a1dca643c08704f2532c6c1404b8096321ca4391cca37b122433385f30d56533c3a2861f09f6088c4334c8799d2321c02550bd841e4d2406d8fdca04317dc8104fdd9fba0aa2854c4d1099e02041d78eed9ec653f275fc4310e7a1ccc0f282049c0f0dcc1b78ba29a0f17dca028f62937b26f43494cf38912083c3a294d104e643ac806815d001617d49a5900129424a6263ccabb24cd2fae005809118f12e8e24492970a7d1c5e10d8e068ca71d1c465454fa60e4d9c3c243d78912133c26894ff076646f21bcc37912b213a4460437989ce13b446141fb8912133c2688faf293d076624485f3180e1aac9498ebf26da483c29f41bf924e01a63a588f4809723cc034871711ce341c00980490096003c2d1859f0af612246798ce9115e22c4459883917c2219447788eb0db6238446d8d0111d21d1c85e8beb11e20e5c0df88df09f6134c1fc8091219a2d2c0028c7316762e043ab90a8837f194c6d084651de22e4c2738379037e0f5c2e281d90a9e3bb40fd471791e6341c00980690092012c007859f0af633cc45988b510ca1f54a4888ef11d62e8c27d8cbd0cd609943ae87c507aa236c68088ed11c223741fc8397247222dc473832f89d204dc2e28717065d0fe61fc83f7085e11ea5d1c0690096003c2bd8cf3115e203c0248d07292221cc47591e704ca4ca494d8ba2a65323ac8f394910eb249a48e652c98e3211944734ba3aa2612243ae87c507aa236c4768b69072e2e8a8f3cd070092012c034800f0af633cc457880f2922237c459886510e6479c94dd1cd0162544c244926928761d5446d88ed16d223741cb8cd717472e8ca2d51e78ec6136447388dd08ca17148adc137116d341e61b8d0729865242683c8f30092341c3378ce9205309fca264d0780d2012c007857b19e6237c4588be12a260054683804909fe0c742d1848929222c4413f87c50ec602c42d8943b265223bc2ba8e6711ce119438c871d0d3207d43be93a705ae0b5421d814d2592030c93580c09d2f090c6ae933299e733cc63092ef0f113a1ea19895080d3012403487c51d0e13eca874e8780d2012c007857b00923a1c27f84c72052475c74b820d04e651da814c04900d2122494592669d0f5444034c04b00921224034948d09f63a1c8f3820d04e640348148c7321d64d2c0ae915aa3cf23cc8f3929b04ca219c674529b9f0a4a6c4ba8977118623f44978137055e50c2743c4fb0912021c13c944d1d0e0f9c269548d80d20124025800f0b46167c2bd948d09fe131c74b83a7874e2982a46c01500d2012c007857b00923a1c74b8273205219bc3b1502984e640a43b14e9791e63e1474b91e795d625c27c2d48d12893a5e1f6929b12ea25dc4618bc312b204dc2768f849d0f3a1c043827921d632b21d3cac3154d01a602484890096003c2cf806928be33a2034c5f30d6631cc707935f042e4f6a025c04909120e9c0258e9709b213fc27d925b23ae01a4933820f0b621d147b194050af64bfc45888b317c2219446e88e724b623c447791e70a9a04dc4ba897717863e12a89d4df11d5153647788f10a9a3642a02c04909125014a3c50b983660a9a034c21500923a5c27f83a709123f9c2fa85f70016038c04680451f3209cc85c810300d13a5e0258e9723ad46f673890678a7e419c29c4e97aa260e9c02587c5009212243ae87610cd6099492d95150af6428445888b517c21f5447888e7237a23741789267041e16c4588874523ce17d430691a5026e49ac74b832caa2b01243ae80b10cd6122426784d129f63ebc573853f01b6038c738801f1ec62c4421c874504362842a89c04b2a231f14a87cabf24cd50ce4d0943316861712a86c94d133a26b44d588cb12c204dc2328f84aa17399c4d4894d135a247c4b082f10cae47aaa84c8f32a07399c85088af10e64134475545589121344a7f8e71012214fc29c802520cd49761fb8369206948e691c8b68a3d726a44d5945516d1012e470804b26b5412e82588eaa217099c1214d93923e248c34d89248097364c02588e09b27364c2fb85f50e8249741d3804909fe13ec00590b90abe15845048b3f140a2a7c6ea8fbb0eaa070c31250b981c6122450e8cbf0b3e131c20f80450036) (q (ReplayFast.packedGroup 6 0x3a0416844698be611a24fdc049174604fc2c9850d002a27ec9338b1104fe46aa5d1c7b328221de24fdc50d0b26163c6a382790bb2030403f8f63005230341868df9141922164428af70e2e2eb410e93da910b123c24885310a5e002c5238ee90c5d11a6024813f0b1e08546068e0f1fa614c4683413f8092012c09f91d6828317744fd861c827f2e8c024813f009600540a0855308d20beca3f926704fa509490f446980923ad40a0c049027e0054025814105fe0bec17e947f08d22834a3a926688d3287481085371a4e002a0a0ca1d009204fc5d18575009611a40a08f63110905060248a1d002a51fc04a81410e8628346df94a124ce09f43e84885943a40843a285390a6e39840c9820f01c2036c14f8cfd003e002c4428d2699fb00742168a1088d3287410a827703b211a4a418aab091e002c0af91b09747012402591d7009204fc67e8d85083210245d1874321fe3b8617f91ea9b0b3f3450e936127aa14ea67ec4090be6155c6598e9d034e48cc95e852d19bd33ce0b98a8698e332cc4fa413f8092012c8eb813f009231c46598ee119fa0c8c679873f141a05bc9104cf3809231c42a98cf3027e3b8467e8323004e1ee40258d8499fb01246388cb30aa6085467e873f091e14ac50681a302de0aa41258e3099fb3b84172804918e2154c0258cf3204230342fa800b01c614fc1fe8ee71c0e3bb44dc898d12d6270c4df89c5250a33f48d38eb29ddb399c3c14e07915e21cc70392009dcf09cc912921e9dc301246388eb59966012c72e8d5f1b0b408400585f513fd31c6024804b19e631c46c24e078e9647626c2cd8519e615d409f8049009611a4479931111e136fe29d8e8105564a4c0d4815900523dec20586d088d3123c1e28743143a01246df80db0a6a282c70392d308d2007c1c681a302de0a8c0e98f7a9c0f1d0c96d931304f23c626dfc743143a012429d82ab141a06a40ac815f00523a4412a9483088a024c0538eb49b0b28740ec90211cc214e406d8537143a04fc0248099001617d420a840f23be1d1423c85dd041e3ad464680150292143405f87570bc9076681081d9181933ce024804b0be633cc2ab8cb31d3a4ec495e92332042106c7944cf380922e8c0258cf31419341e8bc904297473f3450e8eec8bbb18840e8861c827f012402591d70092012c519813f1746341c63880e11cba025409385dd268a14e49cb9293081e1d0c216800b055605647bd4d078092012c5f58cf30016124410e8af699e747a49334c9997d6038472e904297d7008c01293bc97470124025813f17462fac638c2e5251d2fae0258a3301c239747b18095024e04f45f58743091e0aac740800b1966007c0ac9345085a32625f5c5390e8a17841078ee097d303849a28539272e4a4c39f94dc97470094011870f01c210245d1813d022e3a749f9801e827f0094024850d027e2e8c00a8be927e2048413f80bb20ea019c50e85530f712fa6024850d004a04fc87080e1009639740938f6317d21d0c7408cb3265e179c213939697d3143400a85390a7e1d1481085572526083c0338d870eae030a5d1c02500461c3c07085f3081211e42f3855719663a740d3923327d928ce0708023042a0c3c74882ab1d02397415280831966477c9aa800b2682057c9cb8fe905a3006c171404b8f6615545b98ee7205e0b245028433146e17ac2f293450a1a0522024c0490912012c2d0800f05a213ec5f484d107660ebc7ef879f0f4e153401483131cba002c81091d685a3012402585a1001e3aa416887a70e4e538c3ae4a2586021e6247bc9070e9626da2a6c025144a0c549df942285a3012402585a1001e153416891d68d8700949ba454d8b421e7c60893e10f3220a41889037149a11445d142d18092012c2d0800f0912505c81082d128f22b9c2a688f70d864bf247bc04900961684007941728f22b9c2a68dc10366381c7b18d07196e3eea361c48915ee3c0414d8aa48a9b505c2d083131cd239746e08f631c0d0b462449021282e16841888c0d1cba07662fa800a809707648eb81d905a2012a0ecc04b009207645968a3283b3012c0ec86c3245e012c0ec86c32016499a0ecc04b03b2475c168c2d119d107660ec88f7001e15ec0258b2d0a9923de024804b1a6223dc8eb8a33a9d232f247bc04b1a62475c0ec804911ee46f48db48f7809212242f98745009634c40ec926704fa33ac10988f70162493c74e8617059a08f408193db25bd23de024804b03b2003c69884890be61d1493388f7042633ac13e859f0ec61314005841b11224d7c1c0861b14aa08f43d092de91ef09f4a2680b126fe493a1a6c01b00321b4a1a5c1ef0d2d076602481d90b46167c47b8dbf19e6012c8eb84fb091232f481093c90cd62fac3ae821d01c600a41a58fdc83b3012447b84fb03b233cc025848907ae133c26882811dbe02141d983af16e200a42ba800b05fa06a410d82a309121d843a2834d02c628ca47bcdbf23ae01240258dbf03b223dc2bd854d0f7e36742d1859f09124084333900b0ebe1d7426380b50016483c2fa82fd0402361c6c2873b070207ac9e28c7119bd02d610e80e3005201147ee81010169153692d913f11662194473854d11c123de02592991b7e33cc0ec88f723ad2c963a389a891ef01243df8d9d28f21224333875f11ee0cec17f82fd21ae00a42bc8b252765) (ReplayFast.packedGroup 6 0x3c32e85f1016e155ca528a568aaf19742f88557141217746af837d255d155e23580db153e18742ab877c94af4f8435981f314ae1dc442c94990d29295e3598def0c3a155e1c38a04816f003c32e85f114ae155ca5280b694af003c32e85f10abe28246af8c0d0e8a1774519c38d24a63cd22abc5f1143a11ac06d8a9f0c3e1874a80925308e75184325446b8a76307c21494dc816f1acc0f994d50c39003e09f80490b22003c76183150f521e545268ea9009611cc285875d0ec219ac3368a2f08d61bfc2f285ed0d96155c0068149016e0fca239c049027e1644007804b23ae012409f8591001e3b0c3d48a33281211ca519c13f009216440078ec3062a0c4c75487a90f2a26f4014845108964e7c23a85530aae32cc2488cf2937b09fc52b4473809204fc2c8800f00963b0c18a8ea90f521e54239850d145e1bfc228844b273e32cc23a8743091e28342958b3f02de068c7bd83ad055111d629f80e3053653aa239c5911d860c4418987a90f2a1d740588195145e112c2f28cb308e61cfc506816f13c511ce22890210a7e038c7b192c2866f111c2f641c9a89e258a0a3c44d07e104fe024813f0b1a003c24484f909a241cc0258147041e1d141b781c9076648bc3a28af716e23d8a0e4c0490b1a003c107848920e613e4a7d8faf0aa6155c659853f1f1e038c95a9348828f012409f858d001e012c933413f809204fc0a3948f22fa235c3e0827d26723c4a0a3c049027e07240a38edf0cda11d42c78d611d29051e02481c90f8204fc19b820f19760ae413e8fe31e6e4ce41af82372002051ca5082a8866f01240e487c1027e142c23982ff05fa00a42c7846b066d174632988d288e7479c0e444098f823c820e4c049027e142c0e487bd15710d0e7748343064507260248a33039248bc3d98555058a1de20e4ca3315aa2b74204813f0092072423991f10ba23e3c3688cf3038e3eea2e8c049027e28cc56a8add081211cc3358553085a32fc58d44738cd6083c5f4873f0bee3d8ca61931701c652fc16081731fba4aca204c0490ba210244de8a871f1e1b4c00c93dd08e52a1e2a98413268a32fc7748323148e07a400585ff0d2d26f61078a870c0217fc00580e3180a163c2c980291dd207a44de8fdc881317cc2048a870d6e32cc84581ad0d0a4d141914a87a43248cc54393b7064632cc248934126892b765198add0e220b148eb4add95aa28cc09f8add17452fa630f861d02e205cc1c3943c975b19e44764ba38cd6083c02494c3262e2c6c002849101c63a04a5f4b1b809207241078f630e8a28340b8933095bb10249d44ad59466012409f850b28e209cc43391d6950f486491983231966164c4fa4a3399d201240e4926693f73f747dd9096910b251c4898ef5117d0eb68f894f486a30d441d64735843a2b721a8c37d001507262aa8ba2827f012409f81c9291e45f490d88d68393012409f87bd03920d441078cbb057209f411b873505f6402ca36801511091cd615c89df06b2051ca504351827e01247b9926684071ef41018cb30bd60d443af41c9827e01247b981c923ad1c461078bab0546036c071900126911b0678c82aa8b9b176c3ae447383a22a1a234d05d0015070610281c103960a8a192ccb323bd0b460cf8ff30a71076623985db272d0726024813f0f7a199c0e481d90b1e164c1688029064a11a477481e303d22b5439a86c1211511a623480db29421b345bf801f08e62c6c56a4469841e2eac1558f8f03be2b521a1c1e30e750b4602482d1027d07f60048d8683b3072409f866700923dcc3de81d903fa009c23683231cba0b441a185530aae32cc679949c868717ac9d081490a7203f464941fd809204fc0ec81fd03920b441a1802908d2154c2ab8cb30f7233ca234c7bd143a11a485e817102e617320cfca1d0352067c2e6d1df001511a67c782c308e63c8a1a1c2d1064b199c3de949c85a3199c3de94d283fb1ef460386ab25264ed459f838d08e61794286939e83b3199c0248f730f7a0094011875d03b22fa438885570bb61b3439941d9980e2fac64c9293167e47f20e4c13f0cce01247b987bd28ce52bc3ae875f29ae07242c785930b9200a418682d103b207f45fb80b485a30d0c7bb41fd842a30340ec85f501c60b4465f41c9809204fc3de94670cce3dcc51981fd004e11b48a78451273e154c2ab8cb30d9a1cf40e48c2914a20da41c641fd809204fc7b98a330f7a519c96881459cba07640498f76827f012409f948f001e45f42c7859311ae371c7898049291e45f446b827d0f82003c2c9858f0af62cb44fd942524fe17cc0fe832508d2078c90c835f028a3a72234c5f306b20d5c0a281e503be3a743484325864a1c3c661835683fb17cc52a82cb08261ad4859413f809204fc2c7859308d21f045d685cd0aa632cc01481fd27892eb602484690f8240bc09f90711fc6499a4fdc281028e143400a8fa8910b1f04140946288d301242348555027e154c29385930b1e499c1078f8f1fba00a2234c469186d17463d993e088d3012409f85930af627ec234888524f6474c89f88af109623bc471933f29f22f4c46f446993f6012409f85930b1e17445d681d908d232fca57929321e51746024813f13f617442348273284a40343b1860d1f6511a6024813f174611a42bd95130416381c89f4bad868645e47bb42d1883e)))) (q (q (ReplayFast.packedGroup 6 0x1d1495b800a80d3003c034873f0bf227d466180e3037f502c3dc40698576003c03481b78cba475a034c0b707da086c00482bb001e158417f87c508d212243ae806914ae341c32483c107b6055c59791d680d3003c2b080e105fe45e410d82e5035e0aa403491fd04961a52034c7c5001e1d7c132875d09b212242098f8f0d86429436a81bf072e3e1458d927115d606dc03441bf8c9605f44798783115e203c12081be8d871d7c004800508e6371414144699ce64dd21f6c0b71dc2283405b925f001e39cc05b83ed08d2295c15d853f0a7210ac5738cb7083e3b941b58351180911a6506800f0cba0aec05b846901c60a740058fcd1ede27b2234c00f0cba0aec05b853f0a7210ac20d8f6f0af24864081846887db0aec05b800f0ac20fb46838a0d01c239cc361853f06d628021f6c0e117d6002c24883ec8ac305145618a4d0c910fb673985390a7e32dc215841b0af2002c081821d1fba417215dc00f19e602dc00781c10576002410d91790e6231cc2b08a5713f21974332801507824c0c32782ff01c2048408b817d02be0aa447082c9058a2814033855f0a7628dc3aa80bb11da3e141f68cd71abe491a4fcc0b7001e0aec10d87310ac2295c3248ac301c227e252bc1f10e1927e600780b70576086c398856102be0aa41628a050abe11ac67447118cee4e543c145618436434ca2081af0efa27e415442bb8382282c0e08745181a0a6c29c853f0ac20aec005836b180a07c41a8c1ed0c9d0aee1a8800a838312449e040b7801e02dc3308abb1cba07042448e6f162e361438882ba838302dc55d8e5d001e19847378a57004a009c3788557163e191c1dd84470016086c0af8c8b0556036c0e087bf0e760d1c3af41c18cc2070462986cd23ad29f68e089a5131625544938fdb0975295e55d8e5d001e198452b87bf0e22086c5a3802901c20a9440b875f05020d2485847118f7e2aec72e800f0cc21c44005848f14662b9c94d814500520ec410086f31879295e55d8e5d001e198415d800904362d1c5ed80290dce038474082a5055605640af864b0782295c00d8105183d295e1718fe914ae09fc511c0951445295e9138c4285772aec72e800f0cc21c44005848f14660aec1b583930a7e1bcc06d86490af2078421c84310e6d28ce29b853901c205141b5800a8e2339746a38ca10016036c5068a8885772aec573800f0cc2192c323800b0de63f3c24781b301c239cc0cfccb7054d02de00780b70ee639744fa819f09120aec01283bf099e135c27f8fe701210aee007819f0912361415d4687934226ec51989aa8577003c05b8773033e39744fa82bb0d0e12247878d610e2214e2343c4891cba003c6a38f6f0a6e3f3433f93f4857712243b98e5d0cba408438891810a720aec683419f801e02dc3b98e5d13ea067c3438a5723ad27661dd89d894af009c573865d0aae295c6e0861f0c3a055c21a81b31f6d295e37d8b9f1aae0eec00549f59cde003a343c687001e02dc3b98e5d033e2b9c6e091d70cba187c30e8d0706c610d4500800b223e325a343c19f001e02dc3b982bb1ede351a15dc7731a8e1ad474e90ff01b63d243a186850a7d067e05b8a1d1986067c693800b057636fc8eb42d18aae322c88f843b0896111c32342bb9a4e2874007865d0aae2b54a308c8b14ae18841c3911e833f02dc50e800f033e1d0c2478687001627d4168866517b61c3453e81eb05460ae415d817a85a302dc6df868713ea1b2c0cf848f143a11f41e082d093eb003c0cf848f143a1a1c05b8dbf15ba499a343c19f016e36fc50e800f193233f4505419f816e287400785370a7203843438029033e28045b0419f833e36fc8ef836b0576341c151865d254a1b2c8e74687816e28747e6868713e936fe3da902e9b0b086c3984d6195ce002c8c08375085615e47a4938703651c463a28c0d0436460494b40b78e2202dc8eb4d27804e00942478d270a6d1c4605b8d61058a1c426b0c0b719d1357e36c88e129de2fa446c4d4799323c740144d078c96191c0f7870c85a3003c500800b07221d145dd870d05a2067c53e80db0a6a0a8c21d8b1299fb2e7c37e802899e717e4661855f0f7239ba661c00f143a39ba649c3b11e6930163868eda97ef373c4d34be985e22e325edc6490312057c7e880289777193c981815f1fa12e8e47688f316e31b644774a878abe2814504856113c2069ca6341b7a5022a1c0db4b1b92da25c44be8917150f160c5434aff8d761df2543caff28ad28ce5ed896486a327845dd41458c963f3c32340b7801e17c432e80b709123f9c8108745043a002c8c08f34816f003c32e85f1016e1f1472e875f028a0094013855715aa28cc6e28351163e062c0ab86fb26620a0a519c00f0cba1d7c41e851114ae09fc6998cb71f590516007865d016e1f143af8e5d0be228cc6e281450506083c3a2848f15ba4ea45438387260d2b7632e85f128324cc2543d3a9070e1ad45a493a2828b397432e85f1028a3d6c0118c990e1928ce007865d0ebe20f42f8851104fe34cc2398009091e361c3a28381146511ce2f883c108e6293a05bc00f0cba17c405b8025004e155c56a8add076a44742258a8720ee28741c38351140a322a56ec0270be22a1c52b4ad588a211343234a878abe28245028d5f181a3eb252bca1d0a6e123ca3082548aaf192422a864a816f) (q (ReplayFast.packedGroup 6 0x11cc15d8a8900510aee007804b016e070469882fd0676197423980291a62197423982bb1c790cee0ec81450a5216d217ec00f1a62163c17e865d08e600a217ec58f0ac233f42c7833b1e09070605b804b001e07043b98dbf05f60bf4293802924de1b0c2298eda8383003c0db804b001e0764014856105a207043a1936a8383003c6c2800f009607642b0802905a21cd40f08145016e002c236836b0f8207041ad85d30eb9070605b911f0aa614f414a8744816f012c00781c10cc22aec0ec80b70012086c5a380290b4603840928ca30556057c32583c124ce3e3c4fb91d689b7136c53e40b783822aec05b4533897624620ecc45308ae191a0e0c04b001e07640e085330012086c3988c730a62172401181250c5e1c345ed8eab177514ce0e08a0b001e17340e081d9009615ec7398c0d0a66008c2c985a301c2049400587330e1a1a1c76d865d0cca0e5c1b58dfd0abe281475d81970bd623ca399ca8715611a1e2e68c0d03b214cc00780230e1a3b722f5cd6d21fa309445788ad1072212c43d85cf0bd61b6452245eb8d0e25da2e7c4bb131114ce007804b03821d142e7800b00521ccc2da918118464e1c2998a31054e28242f58a048a67003c0e085270a664e041ba8395886e0e52399c7b30aaa2dcc50284cb0bd7103c29e45cf801611b40a287b30aaa0dac5b984cb0a7917360ec804b001e27fc3a1848f091214c405b85c900460494155862f02be1c3475645c9805206a4155856103e219941e08d128a530ef495744739e3a1bf40d686970a66106ca7389fa88db16d48c0814487b328041c8d48505550d061b18d8686771bf40d686970e6a4f6a0f0c1e503c21922192c5cf0baa1d72168c1e703d61922101c5c90b961d720ecc04b001e009c71e81d90e8a303480241d9804e00943a18a0d0a62062c7ea4069837e002a025c0690096003c0ec81ff8be2475a0ecc069001e07640ff86610f7a1bc42368ad50e761ccc0e68cb30bd6179429d850d04064e820ffc00f00d207640ff804b064a0d041ec81b705a10cce4828983123e1c2446542d18f82086c004800f0aae1d7c3ae815702be142c12a83910d960b44199833b03aa0aa465980db08e6007a168c55702ae2b5482c8cb305a111ce2058afa87b3003c034804b036e0c940048005001e01a40ec81ff004e009402585570316055c1918c8b23ae2b741d6861e86832c6c192c00f03b2283403481ff00960c9432e86cb001a27649574325801e076450680270aae0aee606818e83ff2a2420c86fb282a2834659853683b301a400782bb0cc21ef41a081ff0012086c5a3802901c2419c244875f0eba142c28681d90782192c5ba815f05520aac1998117050617ac2a98f8e83ff01a400782bb0cc20d0450681bf00160c9451981ff07260dac1ec41ff8f7a19840ff85cd16610f66239800f0576198432381450c961bcc07083d9042a40121ecc3d9054911ce00782bb0cc228340348341037e28cc00583250f7a072c12585cd0e790f66187818e86831ef433086e71b3e0cd46388325091214a219ac1a70d621a4215dc069001e0d0415d8009066a12241ec87c10eca197433283c1162e00a45ee8fe326e211ca58bc21b0012001401182ff0e1a2eea3b2cd070a531d7428583c088e7086c0ab81590a52193a1ecc00f07b211cc03443d98576086c1a0800f07b21d945ee802301c21c34154815f0c911d9610d815702b21924294ca5705450f6619a800f00d2122415d80090682341c1e0804b23ae01a42858009000a012c0078add075a187c30e816f10760f6465980fd0bcd0d060078069068211ce32e804b23ad0d06007806900960aec19a876523ae003c02583410ac2045c2448009000a11cc815850b1e5a187c30e852902ae179c1ec864a8ecb06bc10d804b0682158407082a9022e12240048a470c8e192485285290782055c597850b08d30f642f34341993233f219ac069009627fa15dc069009602de50689fe80d3003c0348abb016e1cfc2fe85f91cde038c50e81bf0a7e2b9c013840b18a506fe07181bf143902de00780690cc202dc15d80050012086c5a38469004a1bc458b8557163e191c0c5815702be456400a8323013232ec3df873b06820cec19a87650552414428844699886003c03486610576086c0048abb016e158417f80e108d2122463c8cf30782475c4fb846b02e215e408190ae99e7086c330864b02ae057c15482c314a2475a63ccc7900d1136e26d897a998732dc60f8cb5803632d2621c2bb00d22aec7c1926689b7269426d898a8577003c0348661141a0aec3788ad50c8e14fc1dd9222857701a455d80b7001e19842b082ff061e0384234853f043a002c1b58f3480d3003c034802705761cfc2fd85fd0bf2002c0718a1d0a7e10ac6218c9795ce314e2bc81b3020a3eea621c06905761cfc00785fd0bf6002c071853f089a11442f88a1d085617e43a08027004a02dc5048a051f7632740e18c8f064627e4602c637218633a24fcc64d049a08d4674452b8d3623ba15dc069001e0aec29589f9036e003c2ab81571976499a544c41915112c6e10d8731001d2bae36c871095131bec523452b8576086c3a289f91b7e14ac36149f9816e0aec0078069004e0094191818b0aae27d632e8c368f7311442268b768d87086c2af8a09140a0fb60d182a8857702dc0348a0d0382) (ReplayFast.packedGroup 6 0x1eac39d876513d600a418487990b4229f454384830bea22144fc4a878f5653146a049eb93d6105253ec5510a0216447618ed31e1922ae39d8028882b1cec3d584830e8a1054002821b115600a42d28a338f2a114482f48ab8f561cec20a88ab09061d1410d8c1d02b60844002876520060c2476187990f2e16840f28a3313f61d7428289f90c3e18848f89305094e2ff2519cf3300c122ae81c80290b4a40ea20ac4830e8a1cec3d58415008222ac51985a51d4a1e542ac94389467120c3d5873b082a1d1402088ab043a307401b8cc7000e1d94801802920ce0c242d085910f2e07944fd875d0a0a27e46c384a7234127ee24189fb0162282e365800c93f712d42598f31178d22ae81c80290b4a2a8a20ac73b090622ac2d2800b082a3aa482f48ab8e76400c3d589fb232e22aa4ffcbaf15f127ee39d87ab16460c1c13b85a10f2e339498f48ab89061d143b2873b20061eac014830900163b0c3cc87970b42079444283c711562a4c10f94c513f20e0c6c349f991de1a9447388eb13b323b446f93d711c522ae241866f1aa602c429284b5095e3ccc3ad918c910b400c1bd8505181646223b2c73b0f56420c8bd473b8f56169c7b4473387820512361ca4f1b0e05d400e838c8d0f1ecc3ae4663a6c653cc3a489551316509c46945d78f6636d22e4cad506d605121cac00f072a00322aad15d1675102e498892f12223bd445e43d9910a25121a1c6fd0d2d080629f853701f250aa0cfc00f016a067c01285a7062a03844148ea9233a3b0c3cf8e5d040200242fe821b0e620a9415584891986057c1618fe9144614a41e081b70c95080607083150b4e008c0128ed90722123c107853919862b9c85c419f816a003c2aa8201033e085418885c907b2001c071840b0e6a0a942d2910700521e7c8a98e6904e60d0a2e4c3110bfa062c83690150c921d5c3cb43d9816a15540cf8311042a003c1ec85d70b4a00a48a9875722490f662aa819f016a003c1ec85a500521c14005818d0bf619222aac0b5001e1eac1808ea9224a2852262c00900520f043828d12833f02d42e4800f033e19742d28029062644943cf91d6833f02d42e485a5001e13140cf80290626449439a879f03fe0b42294c27f115513162fe821b005228bc3828bda833f02d42e485a5001e067c3cf8029062644920cfc201016a17242d086630132169400780290e0a0c4c506800b19ba1e5c2fd836b05a239cc00a819f0a5213120cfc19f0a7914a606d8c8d0a523a7c2aa4663816a17242d2800f00521736382800b076233722e4c201016a003c2e9840b0b9a19742e480288bd74f340a645d7801e1974100840b1cde0804205800f016a174c01480b5001e1c0c506800b13b23044787440b801e02d42e980050922038c50e80290a7e1c0c20c840b1822325a2e9c3132125173600783d90bfa02d401487030aae2b543ce8b1f02ae173412a84748b9b00a400780b50b931c0c2afcc1123ad15563ac80b88a53036c646814d017513162888c0887b302d40078e6f07b111b6218847a87b3002c1018561212600a2101c7030776191a100c0b51d86003c2c887a903832b2c51740b5801e012c0e085fb0bfa17e405a80e1024a0bf205ac00f0406198405a820106b71efc40b420187b202d41018abb001e19840e085f90bfa17ec3a0804b0402167c7378029061a4262100c5b519da002c224845701c638141c88ae7040a3b941258736816b003c1018661038217f439f804b04020d6c3df8a670ebe1d741408e6f08da167c26380b488db16d46768511031e198a1adc20104062aec0078661038217e42fe85fb0e821cfc0258e6f01c611b401386f319da3f741a184730c9a2b0c1ad4473899a1314022822f0ec50d0e65a8cb7258d080600782030cc2012c3de8343040241c21a1c00f0096080c33083250f7a163c1a1847300521cd40ef8b3088e7003c73781c08407080c00781c10be217f47378cab197633a2101c20308e6070400785f1180a39ba239c00f040607041ec8e6f01c617e42fe8741009611b46768fdd001e07042f88e6f0c6a17e439f804b0af6475c1628a05058e11cc2948cbf05ca28dc3aa84d300d623cc5d188e911c253bc46c8789115e4ddc298c80f221514a600781c10be239bc39a819701c61d0474085f908e632fc1fe88f317462384a7788d911da0bc43c193950cf511ce5048cb688db0c8c1c843d98096163c00781c10e8239bc07180291fba003c0e085f123ae1ecc2aa8a05067728dc65f4203801e07042f885fd0bf61d0439f804b04060cec229800b005216d407184cd098a3f740228763045e33a219dc203001e07042f885f90bfa17ec3a0804b0676009c22b800b0c9a038c702839106460934655875f0f8a1dc44fc4203801e07042fc85fd0bf6012c2c6858f04060f0419dc33b1586295c326433b867600a4326800b06b7079c39a433ba4de07ac39a800a8407003c02581c1064a080c2c785f90bfa17ec3a0850b0eba1d8c3d9800b0052038c65f8fdd1b46107c1fd8f871969070600780b70382198455d8a6724cd0bf601183d884031bcc1008b311762175c9e242bb86823cd20e0c04b038202dc09280e10ee6277c93341c18096003c0e082bb091e124424482fd00162a242da42fd8a6212242478743001e163c2e48a0c857702dc0e08d310096003c17e833b0cba))) (q (q (ReplayFast.packedGroup 6 0x224c0054765942a23ac47686d70ec922f60038009043e339a437c1b50f4e1e7c3d485a10b4a169c3c688bd11e2272443792110cd62bca437c9c90a12120c43789eb0be61d145a284b100a2016c10f8e9d25d127ae4e4921093cb0144259486f90de272628484831f4e017413f93d10a1209fc4e4800d0ec522f60f288dd090607940da87a90f3e1e9c2bd85a10f1a27ec4f585f3168a386445e893f1382269449388d3131625a409b84e3284e11944f285c4917b120c0f281b50f521e7c2bd85a10f1a27ec4f585f3168a386445e899f1302247449a88c912be0b9c1358afb87422aca45ec1b50f521e9c2d08a15090607943cf857b0f1a27ec4f585f3168a386445e81b50f521e9c2d08a15090607943cf857b0f1a27ec4f585f3168a386457d4b17a0ae22da57dc8b715f6415c413880f284e238a57dc137122a246423284e50b8a2184425936493d723744f5893f134a249c469898b09c64a7a4f5c8db15f6239a45ec9311272244449689eb11792bee32992f320ae209c40794270e8e260a4fdc5a50b4215ec0da87a70f3e1ea44fd8ae695e7120c2828e1907122ef42ac8fbf08f60fc2573c1b5150f1e7c91749fb802627ec24185050cd638647d2855908f5285646889251346262449e89f1a962415a4f5c4e3026e0e842328d1d11232ecc2e243eb89c2202a0dac1b507d640fc44887991e0241e2448d03f063222444f8879491230c6450a43eb836a0fac9f0941f1122386c3ca48918dfe28ba1f5c3eb0a021644a5543eb87d6307492544758ebe142414143eb93d606d444883eb08ea3e1c69f801293d70f3c2d093f90f2922463cc87971e02169c82943eb890606d46758c1d07d607948ed84750a0a1d741f285a70f260c6c0f48891095e12c46609264912343e42ac8525168a11ec34987411f7e0fcc12581d115e511d60f291db090606d467583c708ea17cc393c893257111d61f581b503ca120c337875d08ea1e54127870125760c6c83093ef060604742548dde88eb120c67581e50b4e1e4c18d81e908ea1c9c3b4ce4305c21a4a393c8912736002a23ad0f90a4a2d1425486930e820744a1043eba42e06d45848b51036a2c242c885a7226a0fac374879721062d340f28ae703d2078c39c8ca105c2478490842e19c86183c34b41b583ca120c0da8025004e169484187990f2a293436a844b08a24b3c29b853f21f21544170847505360a4414e8745288a1b2c10481d502ba05e4301913d00261c9c2828ce08e4f512c35288f12a26238c46f9389082b2d6c4dd93d711dd0b860da85a5288a079484184830f2a114429b8551004a009c3cc8a4d259e48341f294af082906d617081b50e1641e43ca41b58e4e06d42848a87188d1c9e39383ce836b0b840da918b16a21e620dac2e127fe06d2236c31b0f26047429f9067000e00241b98bee836b07941708ae708da199c3af828327ee0c6c3c981b488db07941708ae70daa2d3489a846d09062c9c47880290b4e1e641f282e525561d7c9f782650a8215644718477289627ac685882711ba28cc34c873d03ea1da41954ae7947e1e5c2d3831a85c311b417091350dee459c0f18a8718792b763a3899d1196247c49b880b13052a1e5a6932494671dac3a3940e93d7228445388731a161f5498d88cd129e24e482b89208e6b183c006446d89061544a3d859124a90b8623687950f2e4fa41898c1d14660c5c18982e503ca120c170874513d614143b08735044a0a0a4f5c57b03ca30744f542e18af60b941898317150e30740f28f630d962b74282875d0ec21cd41708283045e08c496290f895bb15ec4fdc9fb157723bc4768ab18dae23aa543cc1d03ca120c5588745198e00dc39a8505150d2ac65c089f913d748ac85189fb11de28ec476869d0dae50bc4f588cd12422a8e66b94b288db11b42848a3314db3a2457e4a338a122c4492547358eba120c71b84b314da282a236c1eb004607c436a84830e6a29f42368745146614144fc875d0ec21b2c0069189044a12ca519c48308da008c36a81f11f9e07ac39a8a7d0f3216846728a33226e2a9c130800b24222a261c18d870eb64622519ca7d0f321684519446d80461b540f88fcf03d61cd453e87990b421d047a68fbf0906004c7b186cb146614141fc800d07e611b42574a7d8906156c9f187791d123d4c25a4a338af627ea39ac7990b4215ec0f287351466331c7078a7c950f21bc9154a7d983a0a0c3b0850513f528ce5c089f90e82079460e87990b4215eca8989fb21da01ac0198a6d09b228cc4db896917e2262a519d513146626d44b38bf1131129b6241875d016212ca519d51311c623ac536869d17e228cc4af4a6d92a22594a198e4d10c128ce5ad88de93f748ac3b288ee93d7253c4a59213128d1d9647588ed2a26239c6858887290107963d581e50eca22162d28aca8ecb1eac0f28f65115507965438a7d0eca1eac0f285a51d521e547a883e50dfe2a4c20ac75d0a0a21bc47841e5910a10543a08a8714fa1d9439d90030f5600a418490390f321e5c5c0857b0b423f3c0f289f920de27aa4fcc66b14d927ae91589eb152621ba4f5d22b13f6015c437d32b0e9621ba442c73b0f56120c44285a51d5228ca442c9eb082a2a1c53e87650e76400c3d5802906121e643cb80130b4207947df8885001617dc4fc850507f24de44fd4885882a) (ReplayFast.packedGroup 6 0x3372100c14716b6120c10082470be219742ee861d0ebe43e43cf84b50da210b496f487f92aa2694493898b12d226bc49f88d308ca1964a1395070e310e9e51988a3114a229c5f088650faa0e9c4a5894d12860fae32c8b62874f239c1d384650e32171c32c813711950e9e48a88c120ae24b21a8c36b19b9091e0a38b5b142a0e9c1008f0d03720794241887f15fa12bc25986a51382150402388dd048e2694493898b12d224fc1f588d2848f079451988a3114e2f843ea814716b62ccc0f281b917763c3424188e70e96091c59e835117ba008c3ce811d20ce14fc00485fb06d63b6a1a8c4c50052417c0058705212617ec1b5835090ff051c5ad8a15074e080478681b903ca120c26c887f096a4fbc02387990f3e2b744aa89a5124e262c49f880b11a52b7656e8e1490ff08040a38b5b142a2dcc01181e503722eec1d38f0d090615042ad84a90d4a2d643aa87990f2a047436a853f07fa23c45998a3311462f8443f8a4320c52d6647889c10d4a2ccc51988e711462f845ac94030e8240143248bdd8daa2ec6719871896b3228c5f086cb0d4a08245ac8bb1001217f436a8bdb8782191a5b9c1e5028e06e45b98bbb8e0652f25b9c0290e0a424c3ca81ed0eaa19342b085fb07812d6e3d38d4a942b07941d3857b04023c340dc848316b62bf425786a50a8206d44e0c9c1142a254a0dac8f11466229443281b496b7051c1d385a50b4e13142bd82011e1a2dcc8f08b3d19f2285c0058b5b0f3e4f8a5adc1470bf61c140eb84d90372189c0f2848317761d5489281ed0c9e0dac29e854121f206ec5ad89550e8e365a5ddc5fb0906172429e854121f206ec5ad8b819c2a25525adc6a516b623c451988e7114a21942e085bf025e04d46904b7393b230749084b5b942a2702573c21f001617ec3a24201828e120c6c282010be219747398d86840308040a384831b0a2b9c7398b3d22bd2b9e0a38a17062627648924a898c9a17ec3f74201828e0804445c6ef147d08061d382010906051c786888b0906051c6c281b903ca15345ad879f15ce1e7c365801902f22a248af92ca9513174c3ce8703151200a25adc1470ba62bce44293fe95cf120c003821d01c64b9404b8a1d09520112544c0e1144508060a384830402222e73987c3967a39ba1d3c5091392080657e92108373051c2418bc7037217e437c8a131c1e3034005841b1a1a216c81f91c521f21e7c6608f948373120c0a38bc7074e09e413981b90be2383c544800a83730e9c0a384830372390c3e182010b4a169c929888b0ab23a9c01487591701222e7d88a170e0a37ea100ce4316364aec2fd820114ca1d143cc82490eae192a3e1ce430906051c5e38c0d0bf63ec42ac9240837309cc13c81470f8606e43ac8885170241e45b981468373120c0a38bc702f22bf425784b3231215646fb8219006606e42d285a700520c5c96b41b9800e079424190672872009c51f81b904121b2c94447c384e609e40a38311042a1f0c3ac888510522eea3e1c48315fa12bc8c48ecb1cb90e9e2418147178e0e9c2f8865d17f6222a1d3c483028e2b9c5798bc7074e390c7d087c3094e468429b8dfd247e3c645ed92530ebe05143c88d4c8f8739143b18e3714150e9e241814715ce2bcc1d38b5b0b4a169c5ed875f0f221e34014818d1bc21f0a5edc5a70b4a1d545ddc02917030c5c8924b5b8906051c5e381e522662e043af879f0f4e1b2c1048b5923c22cf49c8800a96b30b6c5dd854c874f051c241876309662d6c5ac85a50b4e33941d3918895cf051c2848e2715cd2f1e10b8730977706e49224bb196662ebe38c8e3311cd2e060a3875516e72214a09879496b7051c2418763199212cc5ac9189041a4e445b04b598432383c019863704bd2bce1888c0d042a17f412e91531e320e42573cd49139227663cf9210836b239c4718b9111bd051e24181b50f3e051c4ec85a114a62b9c844939d14ca44349028fe924212b9e4ec85a1227213cc0a3848328d20c44606836f268d27660a381b50f4e1ea44ec8af315cd2d4674183f895e71414433866b071244ec8198af2969b3c6413149fb842a3b2a4ecc1b50f3e23c45a6814713b217cc70784831c1206d44fd878d19aa002a4fdc1b5090617cc3a281470f3e27ec9c98383113d2d364ec8483028e06d43cf945f24212c8e18b879c93f70c4473487171e024bf2445ce0f0e4f332c6c3454d890638fa0fdcc4511d9051e0da879f11e21c9c0da87a70f3e120c0a385a109e615344fd81fb07ae42a44f541fb8e4e051c2d081b50f3e1e9c2a689fb22720e5c27987a9090607ec7d789c9232248448108f630016544c4458c750daa2d624fdc4831cd21c5c4fd4b1b86c64aea0a3c727036a1e9c3d48483242a2c6c282866b07122ef457985a51ec6038c29f9047028d2c6e3939215036a1e7c88189d893f7224c01449d991d606d43d387a911de47e44ec88e69127120c2d286ff08324f4c29f85ff244521be0a680fb01fe12c2393c1b50f3e1c9c4e4924a8e4f21bc1f281b50f3e120c39384f328d20f5c91787658be62ef2393c1b50f3e23c43938ae70a0a21bc1f281b50f4e1ea40f284831c320e245798bbd0ab212cc01291db0be63d8c90194390f391c9e0f288dd242a48a40da87a90f4e079424185b10eca17cc4498f01078e1c9a449c5f3198e120c2d891db078e)) (q (ReplayFast.packedGroup 6 0x1e546088027037213443aa81ff0ac1157e0138045001e1c14020909303da008c0cf85a70b42157a2e4c5f1211d16162c28ed088c31184a1f45a7800e17ec32785a5891e0dac82f45a18be2449a2bcc65d0be20512020ca1700821d242e740418082011400785791e361e7c4784579808a003c2fc87010b4e16942d081ed03d2158472386970cca41a2020c0450082003c3d58f648083169402280410dee003c8b387a70cc207b40f18ac10c9a30f41f08b3087bf24bc980897a80831c9c022800f0e0a169c2d285a10cba17c46ab85c90ac21924892818d03121e7c6c38a0d24a60f7c1ed87450b9a0e1c713803d008200dc141931d017603fc2bc4727a6b6173e02288e08b9301140078705033e169c2d285a10cba17c42e78d570ac21c9c9299125091e172430e85dd0f3e1d148f88dc117f91316139820d22a5117e7ab846508be3bc41cf84c50b8906d60da89348b9f17c46e6865f0312051450683b123350f364b383cd0b9d2bce5e1897887e31de41f8877489bb267c4b8895f09ba2602573c023004e46742fc856093d727ac29f4add83ce0a8a544c317030e085c1314a33849643c250ac0370015282e32f85f10bb927ae226836b20cd24fea11811d0f39228e1898c16813f04dc135809e913717c43a24897a74e3a3c878416782ce1d12449c1731b4d21fe2f985dc90f3120c29c8df71dad20a64c0865513391f5e4d9898712ca19544d545d3802a02e20b7c5f702de187a293ca9f003e1df40e7861e898b04bc7a541a9843600a40d48a2f05450fc662e8e54874f225c79f942d19f1093e0e994f084033a2c3bc41e590f21c620a0c5f115aa306c30e91f1028106fe30a800c836b247461d894a828f015c12340df8be20e0c810936880d3120c2ad84b4808b051c03480450b422efa022c0690a0a051c332875d0f3e120c8c780450bf21be450986470c920ec40b0800b198e4842022c1b5028e01a4569866503ca011406f8703177643ec126879c81bf01140348147090614148c786650eba1e7c89a86a5036a1ea456981e5037e0dec7d09067096203142a0820101be00a484982e511ba23c451988db11360ad43eb42018a0a120c332918f049e1cc41089210808b01a40a384830a0a463c332875d0f3e44d40da87a915a607942d285a70f1a06fc1bd8045001617f439881610c91011628284830cca2b4c8c781bf1f4212c4293886f008a2b7c92540458a0a463c3328ad304021d040228d090a5248421c9c2e711b508063a28145198e00f41ef8f43050506fe2828483095e156423d83fb1f0e48420dac0690a0a051c332875d0f5244d42418d85040206d42e981bf0e0643ec170d14d031d06fe24181bf049f4a7424184af0ab2002c23d83b107e106d61008483028e361403485050cca1d742d285a70f2200a42e6821d01c63b2c8d084ae80d3051c24181b50b42294c89c83bf077a3f7c3cf8069037217e4509919d1ebe0c7c2b0865d242106e6867841f20ce006c82d4069828e168489c83bd077e120c6c2820100d106d60a381e5090606e40da85f90df2080412785a50b4e0e4c0149253270e355c1708690849f1be42fc919d1776093c1e08e4716d607b476d4393836a08040a3848314261be42fc85a50b4e2d1426284b525be00dc9ed4201828e120c50987171cd20874449800b142e4ef20dac1b9028e07942418201036a17c432e874507260e9c1c187271776494c399864b00464012393c5a50b4e1cca1d3c4830bba188487c822302b612d401b821e8727120c0a385f10e8a19746c28e730407087439341b58372051c0f28203074e06d410081b9028e120c4f5839316364aec2fd8f350e890e4e10081b513d6080c72181b9028e07942d285a724a6228c753875900521c1443f4203828e20a477c81b51c8608040a3848313d624fc2e992bb0bf6080c1c9493f840206d44f58483028e361472185a50b4e494c4518cbf127d27ae3ab800d1d121b2a49fd15f0289228e2ac855b1f621b2c00681449053051c0da8e4304021d643ad84a7110a20a465f92531cde05120dac1b9028e079445181b5074f1e9c33086ef10fe311a0dac8a30372051c0f28483074e2bf425784b30d9643e40da89c900a20b6c573873102ca056c0ea8209004e008c26241b589060e9c25988a3040206e40a381e5036a2eec49f91891bee001c833493f8906229611280570e8a1cc48af41b589060e9c257854115fa228ca3d81b903ca15ec4e086a503690e9e451947b040206e40a381e509b214243ac875b110a307435289c110fe1b5438283a70a8200a42d393ef0f3121fe44287950f2e169c18d81ed151215821d3c3a710fd228e45188a515fa27ac24188a3114a12cc0f282010372051c1418e73114f015c73748a5828e174c100875915e5228e10081b911462bf44f58483095e149c87c84b303ca0a0c11282c11fba285a451c5a70b4a051c3ac88a30e0a285a451cc310051091e10790af0582070c1544201828e120c10082470be2197471383830e8a129c8d08041001605842ab92530c95091e100814716b6120c72188a3094e12ac6fe82470a6e169492988a50ebe307450548a5898a1e7c3aa81450e824932123c4830402390c0a38b5b1146129c6c28e61247e494c12348a38ec21d8c3cf8a0a848f120c0a38d851c86129c65f8a170e0a0c4c00593850eaa) (ReplayFast.packedGroup 6 0x1b3400f861d070e10bc3228cab0de21bcc1e090248c8b084c56f82730a2208dc2e991e505bd0e363de87b10cc217c40058cc704261d14248897b19761e9c694803f14ce006c322865b0c96239c36a86f30e46063c30e8aa7292a0e3417294c311e61e1c45988650b8223c43a48945026e230a322c7bd0f6219842f8800b198e084c3a284910ae232ec3d38043007e00e45338397168a330c32285d3029e472408382c3196e08e413984da8ba709fc29485eb0ba532de2b885f1029e4724083822d1c4e144458f818d09b70f7c26d8581938a255c4d38929131a160446a44db8e92136a5a2c3970f7a1ec433085f10016331c1098745092225ec65d87a71a52010c01f8039004a008c1e094c3239232dc0c78adf04e62a9c1ed823705ca2d14156869911e61e1445788ad1096227425d876b131532de3de94c323921ec44bd85710f4e34a42f8866114ce192453087231b4a18741ed8cb71c8a08b4083812926c61704430885d109629fc1ec8b0324b5330e32485570de600a265dc5f1001612345ec4bb9856a1daa150c2c30541214e10980d1250d0df63c188af116621144328499128a25bc4618137204d023e37385f10cc2187497886f30de2529c1b1837d070200a43258015003e063c56f8273041a4f3465d8bb910a6023c0928aa69977020c65d413b810604ec65dc05901712ee65dc837d0a2132de3ae87bd11cd32ae324873703c2063a64ccc6915c600948664c979d0241141524c918aca0802646c8a110ae23e411f8cf70f0a1e042a2851d0a3603143a48747128a25346db8c8d055a3e3c3b5838b0d3219cc30e85f320fd323611f8cf7041e1e1417282a48a632c0c1788531115d322648e857f123524ae09184ce9047208c53f8827101e33dc6c78e96922343f445788b5101e1f544888ebd04820bd44954c538902134c267812318a531e662c90cc9223247447a88bb122638344884c759206252c48e82f122150ca6733950b18ea1e043c18329129615fc4a44c75915e22c44398be10c5626d44cf89631366119434d871886530bc4873907f123624546c9891d0afe1194644832922950fb610d83ec98e338dc2ad8dfe98d313cc2408e6514a53166012812315c644e2629d0cd012212c4003856d071d310e24084b3231200cc0038c3194a64cec26949e580ea138c78446a98a12121c4f246a78d4e1aa2612c84b1d9d308e2808686983f05cc00f4c1ba53e24a2604c1571ab130161cb8d5693af0e6c1cf89d695731efc55c41338a8e04ca5fec7430916518411a497b992226644d2854312f513ae1bc895f09d623221f3c3e700292fd61258f3c97e33a6c02e87711d1e0e1425b4bef95aa107a1a5cdc906952f7609185ae97870ec41be83f49777007c54f8c6896e71d043a183748b5f16bc02085b496b310e42b94b458be2197c30e4b238eea10cc2f74b1b8896115c2f64b1982e2292e24284870015288e02f827315be49cc11b8619020a12da4f5c27d1a3d25de00a88ab80be09fc28490f5018522163d88a5a900f0b3c3da8776900b1ecc3bb87750ad315a474747cb841e08dc7c9805f163116062dc84b9133634a42a28bb68747255c2dc84b9033e25f44cd8d29030b150c5db4021830a201440387cb004216041d184ba8b4317c432e85570b411c9e2f986b316f21c9c22a86390e1e3ebc97d47278be61a3c348836b1f5e4a4c311815910b24604246919a8c7f05943a08ccf0d2210b434b45d78e8637622cfc1610e861d042ab86490dfa19fc6fe80288b231e343c781268aa7133c26985a90b5600f400580290e02333a235c5f31d3a188c0b981711cee42ca0dbd41d22d905068c084d6808b01042cf83b71a0d01060db80410b221ea43ca8045001e2214a098140836f01042c887a9008a003c442863f11550506022800f00821ea444285910c7e222c0cf91150bae3b0c75181b702821c9a0dbc041008a067c2c8800f222a175c0db4141907a17c40a0846b0a1614fc2a98cb3091e0e342ee497382e6187a497c70116451cee18887988c7f1c143ca45cf8be2466a236c4d91a8a35b2127c8f103cb1d241ef4041808a01048e641b9804a02545118127003603fc60f416d9dfa4d22020c045001e01043cf8c110f322b2c37c863f023a05b432e85f11baa510c235824b1d1905b631f8045001e010460886f90f3e1e645fa81b90e86123c248800b049e079450482d502d907960228ce8837301043cf87990c7e047418c873b0b9e01140078c110df21b545658bf5033e06e462c92ab08da14fc50483fd208e0b543bb869920ee4d6c4bb897912e62bcc4ac865903ca3e6a31fc045001e01043cf8acb037200a22e7c045001e010460886f90f3e2b2c3cc863f149618e42e7811d0eba27ac24783c107b624bc5058a0908d524be022819f072e0104764879f0f32003c60886f91496173c18c86390eba136408e89eb1596123c1e08db326b624ba127c7750ef2093c8fe492f92da24bc48b8b6f1df653ca53dc7e3097d285e07090668cb717c432d86468b9f1224090811d13d629ea2e6c15f031d169e2fe8b3a8abf07e4350871a83ff04dc460409f813e230a0dcc041008a003c0cf90930e0a07a451f8c110f2a157c24481b90bf22b9c90c86970cba1d547b7842d0da6134429c801920b506e6020855f0912011400780230e0a067c84981ed0b4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51ea331c4810a1222ac4e491931f4e10d42bb465b9aae0ef44ed85f10cba33140ab86c288ef1404727420588ee00741024645803215da320cce7257116964f288ca813f012c44c809f23ad16064e2857f133114b684e868e871b190446941b98e8e12f44658075123d027e04f81b911cd07961728baa8373391427988e30cc2299c46e86610442299c025809f03ca39145ad88991fda13cc59e81b9071a34a426c88f30a5a456c2e0452d90c221744258a7f0f0a0b94553806b1e2223921c6c4d90b02239c69484d911ca0e344a38919076a2b147f0438d9a520e34296884b09760e5c2d288b310ca170409b8645117516963c086d51cde191a296c861115e1704582813711750e364aa88bf12260e345be4351929624744649427126906e672284f31fda198426c889916b6027c0258a6703720d4436a852d0bf6495c107820d1e6a03441cb85a50f0622bc407884b1bda196c4a5891d1b96232232dc583097519064aa865b124d169606889a712ae24a44e2898d11aa2a8c4a0452d89062cf4296435189062cf41a8852d8d8a002a1a8c48309e600242fd8cdd0c920d8c1dd91e106a216bc92b820f1da90d4659e84f30046063c10687870952500a0dcc04b167a39142798ad30cc206e4127c3511cda2b545ed41b980962b4c72183fd167a39142798fed0cc222645ad809f14ce1b5437886f30dce093c320831d0b4a011c76b852d0a4a06e4014464195a6390c10794030952198a2d2c4f309b21ef44d38957125216944c6424f8daa2b4c72183fd090613cc1069403101639ec3208e7283cb012c0f28273041a093c59e8e6f24ae1b72405c8f30f7b13cc1ee88ad10f623b452188f08f0f4d548fe8aa68dbb07941398899013e2394473854511e11afe4c0898b0a8a25fa2aacb3b00661552331c483041e1d14737939b1c8632fa2b8c5711609196e4e291c10ae22c0a26dcb051716509a0f2c541013e1984533824f09b607945ad87a7188e1bbc13f83cf09b223c432d894b123a23244c0866310a22054a138935254e2a7451f914f062a11242d7466396fa15ec445465b808214ca0f2c54109b607944784571915e203c6e541e58a82093c32d81e50a8a198c0f28e4504fe198453386bf090612c425786dd00ae002c2fd85708dbb120c362c2110e611afe4cd891b12fe19144a446638a82093c330882f1ebe304c240805716c1196e3308a67013e093c47388f311ba2364279850911c6191658288af0b93203c6e588b68b4b235440589408ae30d8c59c45338a8a239226dc7b1225d093e0f2824f290e23841efc54311c90e8e2bf88e4871b212c4578c8c8543260c3a6896c849f012c8eb41e5813e239a0dac2d10d2d063615482a3023a3ba209dc2e5054603466e18bc925dd02de668897e813f19843de875d0a02012c36291d6811f246c1788948809719842f8804b001205c46d280b70cb61c8c3ae808f0a161404527408f816e196c377866100963e3413985f1001205c46d2872302761d7426c86bd0d561b5435f8bef14a209fc13282111dfa188453388e701a2023c0c68047294206d404f857b0a7634aa04fc781115e1fd442583d90e92245c04f896c836b249c86591c128023f143f9418da15e093a09dc3cf185a293a068c49d0b6102de1cb80d10f7a02da068c5f10cc2012c0b88621168e0024533875d07b6293c1e7915907821bc48a740b7809605c46d286bf0d7a1a643308f8d04fe09cc13285f114a2084477e8b470012299c3d387590e4617240be815f016e331402f8c12816f3bf405b805f11e612c411d90af090638b41568cf7115e22b4407889d036a23c43b58545123625fc6688e96816f17c43108377149e447404788e72392034405b90af01a625ec694804705420b943c288af116621143fa884b10ca126429983d9013e0ed2068c3df23aa198c40788af0e92470467b408fa39227144d38929131a23541d181e4809717c433080d1000e1e1c3de84db00962b7c139808f1aae17247ad83bd06c60eec0c68511002a1874014813b0d99023e3c387bd01a21c8c047404b81a219141de80d10c8a0d8c3c385f10cc2187439185c9031e008c3668b2f0f621e9c1cb86dd09b61ef453385a51c8a09fc116823119da053c1c6804b049d0e366b6857111e6041c062838d2385191633086448b4b1e1c3de866101a21b7426d85110eb235b43d387b1000e17c4533861d0c8a005436686bf0e46016491285c9031e008c6768099017204a42d2897b1a52239c2e0885d14fe33dc92d46dd8762191226dc7870f7a1e9c06885f10cc2529c53386dd0706121400f861d1992017c8f088f30e46136427987590a1212d46948d570a82092c1cb87cb046e083426d8cf68f0f03442f88661295e1d7c322836306da2cbc2a4c2230e89136e45788b3109621941f0c4bb076b23144c08b95128d0e364728587097621244258819115e14741c68b03122e1524493438d92aa15244a241e197920902068c5f10cc232ec1c694af0eba19140f085050a160f6c6aa80d083c345641e081e1031e155a068c6610be2002c1c694af0c8a0e5c3af875d09b22c3c65d94a714ce14444fb801f07b60ed41f08c07165e08b40f08029031e034458e8bd9092221ac26d41e183c22cc2322c5f1166e196a1c6ccbb0be219840058213294e299c3d887bd0e8a331c01c803f071a) (q (ReplayFast.packedGroup 6 0x105411b87590651105603187d90d921acc162820f02da067c34c8ccf0f621e7c3da83cd29420aa47ee8bab10d6065c17280090bee50940b8815f04e61d5c1918a4f145a04842498a5d11e60fce7338783115a21ec5d6437d919a26e44c98975133e399c274854306f90ca61e682c5041e004c03187d90d6605b40cf8ccf0f621e7c3da87b3046e3bdc139875702e2186c308800b0e8a122c1b68d29160a0fdca8988eb23a6399c8508d0b115d05b603187d9199e0b140b68a9f0d8e017c3e58ef70eb2186c25b416d82da018c3ec8ccf0f62083c162832907e6327420a8b3d003e1b3c02f90b6967b333c1e6843708662bf40098b3d0eae0fea20acccf0fb21a643d8879f0f660f3465586cf086e3de457e84af1a521cfc2428b3d0eae2ccc6ac91d311d6399c47188df082a239a655c9e10d72017c7fa4c9d841e0b140f3815f193a3cac02f89e087e7333c10782c50eb232aa194cccf198605b403187d90d321ec43cf87b50f660f3410782c51f3a0aa4172811d065208dc3e58f590d7210b421b84830a6e3de457e857b19da16d426c87550a0a0c8c937845319b6002c73d8cdd02fa0fcc4d389c3137e26e44c693d712d50fce73391b324fa22bc42e887309460fcca8644a3919a26d44cf8aed12c50fce82a862c8653083c154811d04e63e1c3ab8759031a0c8c8d78027228e068c39f84850902120c3248fa51eb23d1c25b41a3895e12c421b89c682db018c3ec8ccf0f621e7c3da87b3079a083c162801d00321aec0e386c90f963e741548ccb002609cc3ab875901c239c42418afd06461d147d880271cde2d441fc88e914a60e5c2bd950880c7333c3d8879f0f6a1ecc1e6820f058a15043b68cf91e5e018c627856f0ada069c0e181a3002608d411d8945001609cc3ab8759094633a43128745004a328c1b785fb08f644e41f988e911d623b4473816d138626344b5869b27ad05b6593934f0651018e0b681590386002c031810319aa08dc2fa875719e73f2430e40638016018c00f82371e5610d43ab94ba999f0b143bc8cf3199e010467cc55b016933ce16287770ef210e464c820f000a335462d801f1cfe00d48274cd58032040c7954ccf858a1ddc3bc84391932083c79781c7189e007c0b6810302b23caa1e6c20f058a09fc7ba8235046e067c02c804f1996070c00f83cd0eee10e43bc43cd841e0b1413f8237009e08d47ba819f00b2332c0ac800b0386007c3d987b50f3e0f345fe8cd51a5233a401181b313c210442ff868f0daa1e0410782c504fe08dc02c8f75033e013c665823502b2070c3da879f079a33a401181b313c2002c2ff801f0fb210d401287b108221a3c3878cf30eaa18742a087b319aa34a46674cf39c4e4002674c20f01ce3f741918baa99ab083c13f8237009e01647ba819f09fe002c107848b0e8a348c2ff808501ce21aa665c20f058a332a5fec79f11e50f363cf88f3041e0b1413f823700b208d47ba819f009e33a43d9879f0f6a2ff469483cd19aa4002674c20f058a3e74154830f01cd335610782c504fe08dc02780591eea067c11a94b502e205cc54f800b0fb217d41c0842b0c3a19747cc808301ce2eac77282e51d8e1a3a1e6c27f058a3dd40cf87b30f6a083c11a8237009e2ff43cf8d290f62016402388af11662114425886519aa52d4a618171153e525400587d90bea0e042a0861d0cba13749858f99093201ac1e684bd1726256a66ac7b319aa239a667cccf12de1d344c84cd5858a09fc7ba819f11ca09fc1628f7519aa33862a188e099ab15fc10782c504fe08dc027823519861ed43d98ccf1606335478582e520023e7266accd519c22ff41504ce18afe1d348244bfda05213fc13f8bfc99ab09fc4b6891709fe40a45fecb1d2022021c1f38bfd09a5333e4568819041e0b1413f82350a3a03148f74b3d841e0b1411a8237167a400402f8ccba2463e72662c4850015330e3da88dc997713cc1db8665177e32de69283f89957400411a4c99841e0b143bb877914de2a7c36480f91dfa05c44354c8d9ab20db432543098f3e09f440382cf18163fe464683090f76142c3374c8d859e201c13e879f227a31fe54f861726a50c2618483590f3203fc68d430986160c247988f3906bd30f63d59039207a3dac0144c2d826e13b42e34bef8afe387a5edc9610d3625925cac6b30be6384a5b0c9e10ef92d6e78885871ad52d1e2c38bd284c309dc1838260845b18943af822d0eed14962828ab886eb12bc2928374968b0e84853881e967312cc21a8c12871b0e344c54b378ac631fa27bc3b7206a49741b38cdd0c9613dc0f78e48840b30f4102914e828b1334091814496633fe4403892b98ba2d622aac18b0aa9198e10682111696460449540c389e609fc455805d0cc602fc06187b51d6d2c7613f820d174e360c08b85ea960b17c46ab8aa3a18e192a521c7411f1e42bc4e382a91fba1a0c8c149f78c3625ee00983fa928b10d411d8efd095a15ca26fc8e3258222dc26f88e08bdb17942f688c381fe0522394c24b020a17fc3944899849604142ff86230e5310d41b28729003d222e2428383096a092c311482f8b0615f449480411235202e2408c1309660e2c2bb47bd8902331c2d887451ce6002c1c1846b0bad168e27984891ef212c46348c99219a168c5eb47879af622ca379c6db0de3195c9b946dd837e) (ReplayFast.packedGroup 6 0x1e543cb8c331f1112fe25d84bf0afa3342667c4350965332e1868eee997f142413f805d017d32761df81d9227132161408a8298b700940138320985735bc6884c2180d629825e8c9690e8e2582562c2a905460474191498d8ce234a44c0898d12b644fc5628b93131125c662e877692df2b34517896d959a1e648928c2a92b325644b7897112da35b47608bb316ad2eb640485be9757242c45c890311f223ec5d0c46518592dbe2ae800e96a314044bc84b11bb24b82579c033231125f64be897112de2bcc80d4b3d84e63e34556820d1f322b7c04984c317f12ab610682731f32008c09081911fd102967c6820d24e62ab47cc80a5006649ac7e18f6307061882556c5f1165e187c21b8f8a95534f340a54a5d835e4f1a521c115020d28e62fe81891a2a19220a2c4d3028a133a4bcd0c522c524de30f861d02e62aa23fdc05f0ace12c2331c5f11136331c33187fa925323544638b5b1189245e2fc86f9082a391a461c5f9004e1bec7e547af8bf210b484e87ae912f07443694895936226742bf899090d7191c9618d068fd3460432787e9158520d632485570e191fee3a1821124b11fa60928c208fb31ed454947af8cfe191a3c4c0d50a791d3649c894f1242509c466467b8f56205a308d2df236a14f2086cf17116621942c388ad10321f3c43d87ff0db20bd4145810d0a2e19ea086c10d0d4219e22b9c2711b0515ae003918889d3230c2f2449382ae063a243cf0b14d23c4221fc9570082252220acdc90d2d0f3687c8f94875715943bc43678f5e1ea481c83298052166c81d42c586122a4a150c66b11020e244fc8f8707f6177c70c84b70e7e22520f2c4351d19070e27c8686830b1de42b58c5a82db45844bc415d930625349848936828f476c3cb84570f31033e13e8a82811710dc2574063858a083c66787b30f6a1e7c3d88063000a001c067862702ba0614045848700ae05b411b8f2b04e63e1c3ab8759003a12cc0a3838f01ba2d440bbc0270645022e0ae8185199e330c0678627016a018c00287b10f3e1ed43d983cd041e0b140e194a1007200cc7ee81e50e8a05dc1508323004a328c04584d109f63f02150c3cd199e1ecc03180b5019e05740e18039000a52840f2862728bd05de31382a128be05da0aec0cf0c4e02d40318005199e1ec43cf87b50f660f3410782c502ba004c19483671fba2eac0f28def0d6617cc57b80050322001c01c803f046e29843ab8759064618740128b51167d0d9e05a815d0652333c3d983cd23921e7c06786271a520b14107801300c61ec43da80d7006a010c54f82370fb209cc3ab87590a8215cc218843507f62bdc479927b2a2642848f688af1166212c4328d9109b90ca61e682c5041e004c0ae80b500c6001466787b3091a1d1457b81e501ae00ec01a8a9f046e3bdc3ec87570eb2184c2b9843107f646920f2c20f058a0aa443580190651033e05a8063199e1ec43cf87b50f660f3410782c5019e12343a2836702ba17c457b894f119a26e44ba899f1326399c09b84e90a8615fc2e0885f10ba206453f851d0f1203140f24367819e083c031848d0e8a02d40028ccf0f660f34162816d0386528402982a9065221ac2fc87e8865300740e385730fb1070e05a8063000a333c3d9820f058a3cac00e80190ae6225a0b6c18500c6123405a8ccf0f3e1ed43d9820f058a015c5d084f3063e4d2c80083230552009c01d8fb8819f238c66787b30f3e02d469480630f6a0f3410782c502da070c0ae80cf1292253c2f88bd9008600e45d5823705ca09cc7858a6907b105760318ccf041e0b142438057174208dc0b98759189e12c2067c2c5041e0f34031816d000a033c11a823702e6528401c8af710d5033e162820f079a333c3d987b50f3e018c05a8d2902da070c01580070f620a14139815d019e0b942e780431559070e4d3899b12ae23544dc84e30be2070c5ec897d0072150c11b8bb704e624a20b6cccf0f661e7c05a8d2900c61ec43da83cd041e0b14661818505ca05b44d388d513624d5c0e1c4e3090e015c11b82730eb224a42588541176d02d60318007000a333c3cf80b5090633e450e8cbf273628e46d1418580c6001410782c5155a00d45bf8f2a82db34a4015818502d9033e8e480cf131e232448e8c851e15033e06788c712de2f4448d4185800e0014107848700ae2e8411b8f2b04e61d6400e81d10386091c258818d018a03742a08323004e107434988e7030a0ca4468818312490ca680b88ad103214744724185919e248c0c1c4e3176d05b68e488e7041e0a1406788c712de2f4448d82730309033e78588af115a22cc425881910ca12ec4708f570a863c9c0c1851d0a36170421f80cf06c204dc3fd88d1106a3b041d54063879a083c162816d0652018c0c2c23528da08da0bbc15d1a5247244738177125225f44cd818511a905de0bb896f12f2245c5b786db16b505dea498bd129c9057646684151371018e667832902da067c03187d90f621e7c3da87b3079a083c162826504e63e1c3ab875902ba08ec9a480472942006c00c8c5d05523f745218681035e063c3a286490016122c1b38e9302ee23ca20ac98512ea24845e8899e82ef34a497f91c9115e1fd442593fb0e9a4c2a0aec20f058a074480081771f3a0aa40c68ccb0012057408e801b18ba0c8c34b802708390ca6667820f058a))) (q (ReplayFast.packedGroup 6 0x3c03188eb11be18ac316822d11c22e4c1cd839f10c2217c42287f5103212641e888db11ba236445b88e519ae02845134033809e274432e800f0cd6018c3a2821300160e8c1d8879f0eaa23cc019822701721504138c27111cd089e74782270ede0e0205cc23d0c2e1df2019c9d1045200cc6f780b888170e5c1ecc62b11d50ec610983d9076208a48b48778876308f41d882d7153e1dd21ecc617044e1dda1d8c23d1d1e092c1c0c3810c450e8e16787b515b2201c8b4861704790ade389917119fd09c611688e111d6239446f820b8afe35da0ffcf810a3502e605c810d8746239a05cc22d11c213ac94888b310ca239c47288eb0a8635dc2e0807f83fe250a027c10d04e60834027942500fe197473a8aad1f32024c01f874480ff0434139804f284a1f9415b820d041608b43898adf0a220294009817300fe2eec00d82d7046e014c00583b1167901fe3bf822d0e26525447085f10be6003c7338f991a521e0403588af1166212c43284bd076a26042a1897e809f1f9408682b704e609c47c6807f00b2013c54f800b0bea25cc30e8381003d01fe1398f8d295e40c41068237002a1dbc03f8f99154e02e408b85d280ff01fc7b18cf3001509c6086903104161dfc3f2822d0e260adca4a820d04e6018c47086510cba003c69482710fa23e64556806b0bd641943aa8a6f2522399c45788b11166212c4398be110ca137425e927911d6256c22f862a84e3018c3f2820b021a09cca4a82b720621974007827105ae2a7c7478e750466013c3118381100a002a138c77f1a5239d41168713041a238411a827118fe05cc0b8800b1f3201ac3a2877d1a46150494888af109612f44c6948a856f083413982cf0f6a205c4ea8a73046a1974335817129ee1442086c10d04fe0adc16787b50fb231fc3bb42b784161dfc03180d10fca08b438988e1056e003c8988d29115e22cc425886507b219ac26e88df07be2e4a1ecc7e504161dfc116871300c6003c694810d07b2530c5bc8e67045a1c4ca8988df11d6359447143d984fe38ba15bc10d04fe082c3bf87e500c617c432e852912e63e346b68b05072e0adc2bd8d291412283480485ce856f33dc457884b0976238a086c20b11c608b403187e52392043415b85830efe034456788af1096102c26f83d8856f1dfc068871312960d4449a8821101e0e5c457913117aa1b546ab410d91c61f948e4820b0efe018c116871304fa0b3c3da8b2d14de34a40868bf71192247449a82f514d62df2086c77f1a520c9c8e4822d0e2623843a4875119fe22bc45688b310961ffc40c887b10ca374c25f840b08c633441cb85430f9e3c9c2e0845d02520d647bf8d571cce04344918199056d04365be931516aa0432162d4c915aa0b72105c8e3041619741628bfd295d0b165fe820b0cba1f945878a9308da49a40318805160a0e5c162882191920d4448e881300ea29ea402cbcd0b610b1646d88dd11ca15f4960420b8fca018c116871304162ff453788f31ac20b140a39037182204942d7420b97fa1f94a4a820d04e6003c031822d0e2629bca5786510cd639d41058d6117f231341728bcd055a0b5c7cc8a9f00d61dd42a08805110a208447248859476267c98d83a11dfd2086784884b10c23b02402c92d12be25744b2857d1e12212c6bc420b9a52082a3f2c7b3100a35ac16b8a9e82831e640f880130fca09cc0a390610e1617c432e8d630b622f640a047e583e250943af89d10cba508c18d86a19cea2fe224bc953178a387a116c8ef186e08b48e6424580ea09144f2422d845a524217bc7751aea1dda019d169000e00cc99e92ea814304ac06580a1092e1472116c6bd0f62199c442822c856f1f7c17b87e510420adc14480cb1931066635081990cf132663e487e51a9e1f9c410819b056e0a1a34fc69f0c56147428d8b55019603342208405193131363bb8779153e185c77e47a38f460b5416b8a9f18991e8e3d18d6a989b31347924271809e09c411b4945928a1df264cc6790d4205fa537cc990d663db45378a5b020a11aa6b5c7770ef21b2462649738d9225ca690c59b1a411b0e2f88d870ebe0a0c6d98b050d860eec9294d638be2274424594cd09f6276c1db870307f135863cf8d5f8f321e5ca118d5588ae16ba6a6c667295d14565d081370a2a1712454c8a916f5351e44e876a97872e0c4f243b197860ec423d844b1aad35061078213237e42ca69fc5f30d56358a103c35906be078c10348998be61acc5378775020a007c0e788991c6134ae2f98e10946f1ae43ba8a37086a2e52693cea11741348e004837121652eee3358bba9a4316740144b8995f22e247a24d1f8512148440ec7ed103934562f9861d0c3e532442c8d0b85ba11443484d09835e17cc30e8d0705ba3cb2101c5f30e2e080c57b49b181be361a376c7630ec219b43e241fd8aae192c6ac925303f91bae32f8b2f141617c43da8b2d0e8a2a4c4fc8dbb179a05d2373c9d111351ab63d9877482ef00940bb42cd8d5a0b3447846b1841e0aa2166c6ad19421aac37686e70dd21bac01482cd022e047439287230e421ac41728747239644244d489b100be0c7c0838983218a267458089610a0a4c8a166c7230e420b34182830f295e0b6a166d21105860b3418e4d078e7e1a44228869499fb1cfc245848919d31a4434b842d0839335622686969867) (q (ReplayFast.packedGroup 6 0x1fd60308f532859038e19d88070a0a1d5428484f309b220143d9855b1b7e02d424181cb0082468406d80e301c21fd472185370af633b42d7926f08a6214c89f88b310ca2112429cd8519ba002a422d20709461d3ca864807816a156c24184af2342036c3fa8dac900b010447947f7937626fc4c389b312ca2d0c73385830cae39349f247f587162a7c88d47e5801617ec241804100d221ac1b58610843b120c02080e3043a28747528ced0b6a42141c8433b808233e40cf8a6d0ef21424502833b14f907060e087988f6317145d98b7c8f470aa47ee81b28e17446462786c91ee100ee10a83110e761e5c22b94230e1643b40f58e7905560b2401d80e68f0f07b40ca4751839623ba39ec667188d1c9e36d8be88def05ec9b8949689d3052458d844b09d10ec60a4811721c1052687083b102911af665c88b6891b27440d58cfc88d729941df8b7685ef0fc449582f685f3120401541f1839617cc35986a30cba11ac00786bd008e1e7c3da87550f661c4c37b89d109161234393929305f221646838691083a1c3c00d842b004607c4073862f286d1c9e24589d10d662e547969023167e312c6f747138d6617cc7d78b951cc61a3a37bc4cf09a6048c67885b3089e1a3a35ec46b0d4617cc0e5806314de1e7c3ab87550e4e50944e88af717f2133c26982131ec111ae351865d0d66072c2798481107e2bdc3cf86bd1ef2310c664806308d51af632e85f3070631a401e800b042e059404886950d22008c86446a38d6607cc35186bd09e612043b18af70446056c50a8a011c6e345235ec5f30d6618740f98b792526018c70846a38be61acc30e81f307060d945bc80631a5509a65b6826911f11a7e3cf896e8c6708341099181056d18a620191168c2f17e478d86f9181e04942d781471a1e114c5bb460d8396140472b87608c1322e447f94511ef917ae27288c88bb723942c388f283971ec40e58af10055174e24a802a8b9f118c475456984ba096c672800503210bde3bb8c4b05ed152626784d318a6048c86684b289d7237c4718b5711d5072e0e58dac89bf1d3c47a44dd9282235460d895689331d3c46b447385ea2862236c94905d624ca231d35111d9117e47f89031a5e23e494f88b888bb1e5c0928794881700a42d786f7147d0fce17888dc87d304943cb40898112002a1efc64d07af17f40c74347930a161c4c941cb8f62199c35e83d70ebe1dd43bb810503960d1c75f801e83cb07943ba43d78d7a199c3d8873d0eba1dd43bb85db21ae0414657801f07d2073c61443d389f619941db8e2108ae05121e8c7ab1ff50ec6870801b01fe41ea1d1c20d04ba2abc08a8aa8872723b435188e88703270c49e89971312161c70f437d91de236c47686d917a90cbe36c8c56856f2a8c3234271826e09ac693424184223502116c57d176d06165fc892f13a24b720a0c77916b21dda05cc2d712e102a67b68569030902863c38e1e805700ac61b404f91fe34bc2c18041121d00ae0159490808f28dc44c40458afa2b82015d1cd009e0114023865d0056003c5cd87b30f3e02a2023c0a1008e09cc027902921d63d8c59e40a1808e013c022803313a22fea023c04f008a00cc4e88141009e40a402287d901721d7c3cf81c3001e02a2022c04f00c608b4389866b298632f427d81c304ca09f47c3827301421e7c022813f044e0e5c1d983af1ebe011c57b824100d613442d9811f23363d8c700847310a608c454f89450c490906068822d0e2623844798e671dda22bc45988b5101e21cc43287d511ce3a5c45d8c891242244c197862a808f034411687130e7e27440b881f30fee187c310823b11e61a641bb80471cce3bb41be88af07e621cc0cb8a3d0c65089e65b83f9099e135401290dc827f13ec3358b99076e276c22583f8808b32f413984fb298619ac031813f07aa17c402283d6817302843cf802b009e00cc4e880b9027e050658283bd0b9d02e6027802b0386018c5bc80a10f3e239c11688e111ca150c479857f056e237a050c04f0056070c116871324d229bc3ae84fb014217c405481410af608b438980630eba13eca8981c311ce136411688e111b6237447588b711da239436b81370a861704430885f10e6206443d87cf0d3d0286027802b0eba13ec01989d10a920282054c8e10152239a050c04f00561d7427d803313a2136493482650386018c11687130c3e293c31086990d8e0ddc1b18e8f160a1de42a0827111e605042bd88e711b2028411688e1044e02e4409414194de018c0a08c10844f08b4389951311be090c120846500d6135c2bd85bf10c2218c41c8be107a623ac3148718815323cc1ef8270806700242fb94cc805700ac2fb821102e250943ab8c4d05ae2a7c52d86228057018c01582650eae09f41398a6f00662384335865d001e19441168d7f0142237446c88e7116e23b447288df0dae150c2328c2d10c2203c4398243174a3204054807100da275a050c8dd07262362019c65d005609cc3ab8a6f0eb609f4132804f13a21944031822d0e261e8c46c80d111e6399c77688af101e21cc121806b0816134a015c04f1502013c4e8865d001e19ac3288063006617cc2fa86090c1a39d48cc800b24d6201c023802b234a1d543ba854104e223cc0a38fc109ae15ec475822d11da238427586d711ce08b447080a110ee02e64328d908143) (ReplayFast.packedGroup 6 0xac2f9848300ca331c12740d9a70e0d0a06ac5f318e616c47ae40558be6095401584830d6e2354032825321f200dc0208e9d0cba38643a282d10b3e087c06c8055259a12c48d680d50b690b4620c86fb082a155a06ace9d01aa1e2429c867f0fde355a12ac6ab11de3a7412a800f090614244174255801e1acc01b88d50d6e3a7434c90f900ca0b4412a920f1c2d095647b80412372120c70c804108d2095418e44698db611dc4d242d18d6e235403290f90906010435986ab006e3a740138e1907860b4423489c5134a26dca24847793161bc44b44469a656120c35b88d500ca3a7487c8e19008200dc34c831d04aa48ea18ec941125a24d4379893085a3120c27991ad0b46382497542558db6120c70c825511622f843a592d91f6a23ea12ac4830f0227742bd8b4f1c2e03642a692050015093e2d8800a827b1d2c45c40658906106c1c183cc806f1adc65988d51d3a1acc2f98065000a001c24880d90a724c845a8858d0b26003c32e8bd90e661d1478f80370f82176416d810680cb1adc65985f300ca002c2478fcd083641c45a8800f0cba0b441a1406591aa010474e86b5049e019410881711f1609fc13e8273063a04f4007805f08ed04f60b882110be61d1432e8a3918e6120c2978255012a221409e8126849f1adc65988d51d3a1ad42f989c701aa11dc007865d0b3e1d1429a85030df645042ab40658d6e32cc74e85f300ca120c244800f0cba14bc29d84190cfe093c5f18d570b42142c0ab8029165e04f4234452f8b26163c2978503805206ac1a140658d6e32cc74e853d0a724c8484d867f0af6163401492050b42003c281806508ed168600481890b41019674e80fb0d6e32cc99088d500821ad435986ab00ca3864a3d850108f2494c2f78d570f8223cc068928d265a0344457874b101e48d246ac8d5033d245e3178a41148d235674e80db0d6e120c87c853d083622665008af6910b00a437d8b1e8d5312e42dc857d0d523e8a43cc5f910b6245a435c74104be058c7cc485383c63cda422c08704f200548758b1d195920be02d855d09611aa60208996822b017413f8509002a22ac5d48cbf022a1aa42b080991dc6084c1c58e99162608e22b0c4810ac22e6a354ccbf04fe14245d481150d52464c04c463180ba18c2403ce4319823d1c347480582ae064a3fbc0410f52265c2a289a289fb405418887a90f321e5c2ce859b1f9d0f9e240808704f208544e684fd07ce51323f4cde907121db454f805b096d1b0e16b8cd889fb097406080bf27e2016c0a643d38cba34cc41e865d0be237142848b0f0d8635c40fe40818cca13f41e980811cdd158613f84ff1f4e030c2f08ba886eb1a8c030421984f2021c10c8743162a274210cc27909fe36244e683bf06ea049410c8741190d0dd63838374843313fc4e683bf1b1204946438a4d042e08643f44375a302133461f41bf824a158202bc00f1102015c0df42cba5b226920dfc0612495015e00784830ec606fc25790f90966018402087610fee199c3e28651100a015c16581731cce506c11a8b6515de188c10883e511de1a64005857b06ea33fc1cb88af116221cc5f088e70e32418c5b48d7c8fef003c36e8b348feb120c87c84af096246841c289c68fcb017475846cf8a0a1bb2364d2510cef1d1c8ee44db8d4a136c7338bd126e622244da44db937e136c4e1426d8e82300c737426984d222ec47a826d122518ce47c82f1121d153648e882f12310f4e1e98ac889bb084431943a786be0d5c08b8f3081431194050421d89a23a7c05d406180c200aa0d0c01b18ba4e9a05ac52311d101a61de8cdc80c3072c02084950906156c0308c1d0f6a1ecc0d08afd1ef201a426c85090eaa141496f83fd043a1df434c80b5153e1b2402f80550a9a15ec676926f049e0e9c4df89c3134e2ca426dc96b27ae26e21d3ce67227e22b4459887b10ca19dc74340b58ab6120c03081a100d24b7c10e877d085a2bf428481cb016a37dc1d387f4816b072c0d08afd0a0a14240308c1d0eaa156c10e877d090601a496f842d0d9e07443ac869907fa13647bc80b50f661ed4020939b1f16336c5b287e501a223cc47388ef15d61fda10ec1a115fa1424282855b0906018403492df183a1d547bc87b30f6a072c020876f043a189426d939b274e08a4207800b0e6223cc47588e711d223bc46f8b4511c5136e2ad848325be37dc3fa8c4b074f3a94a03421d8202073c11982d8834302d40308c1d0f66156c0e580411f42468471b8c13018a1d543ac8505074e0e2c10e84db1d1e068226dc0410ab6468410e80c51f421df430d823d0343481c47988db1cce06821d3c0611f4238dc282855b2342120c0e58e431bfa14dc1d3855b090601847d08e370a0a390c29b8c1d0f66304c6fe85af0f6a010462d857b2342142478c87590eaa03141bb80b5092a072c0ec87410c1e3ec412e877d055a312c8cc816b09ba26fc4d0893b130e233c26d892289bb010406884d9100e13745944807a1fa22b43ff815d100e24f46328924900f22b43ff88af10da1a6c3038659051224b210ec55b09060e0c1c585f11ab2149c3a2816101c7036400540b580c2330c60e40618ab636fc46e833b0f6602d42ad84830396010440384f30a12038c03488791bee33b475285b5210a08740308f530fea00641539021036508762ad80050439)))) (q (q (ReplayFast.packedGroup 6 0x1eb63d686ef1ff5213e427826f05f62aac4ef89c39386046c00249c3a66e046c04c46e58dca29e23dbc7b31e3d185e3db8f1b060e185a4dfc5011de526ee2fc825293731ecc30649a78a022a623f4c6df0a121fa2109c501046205cc30d90c5096d02fe30f893702e605c4109408384e62b4c10685091a9201743188e9b002a02fc0e788ab1752020c00f834f029a1ecc33449a184e6083412d8a61024242524ccc273041a062c4cc499b841a2f1c3a285fb24c9266612d8a61131f0484049498d8a023ae42408f790ff639f44bbc42f12591c7e2848ff08d471a8c0fe46df8a0a3512353c15702e9196632c84651e9650fc38f86df0fce1a9a422c4ff108901162a180448287050c1a349738cce297a4b8cc43070618969308c6888f70e248a3847b15ae189400e909e898331f4457884b10e613045858ab692df17d4932496b8a8a25024abcfdf227125563d4860c928b31a425949418afa2ed4688493f9b1a2fd47b6456999da31242b4493d8a1e321249dc5090ec517567af823a89ef13ec0098dbb173219941db8adf07ee089c27b85d5090241ca49acb191a2d24ce74e89369263048c8b7492f8d3a1b642bf88a991522d8a496c479088e16545eb492b9e1a13cc2d749218f3e1e5a31bc63703162446525874491ab09a448846098c12241a411c23f1045211610c88448077010401d45538082154a442c77f25fd0dc625c83708f63138c3d8487983963582429c583202520be32b89fe9043227c4f447ef94962d421e6c48307990c260e5830883c308fc0f0478d823e24fa383cf5f28e51236245848c8427292c10946f18df221e2308c7430c211ade2418c7085fb019c17e461593a24baa2f5ca0d1cc10e0610883808bb3120c41745b593a24e722d1c4831ea9168610a8cca8ae71be45c240eb890a376206ed1bb00c1035e69880608017035c005406781ba002a028c0510015010e021800a807b00f400540398072002a01ac035001500fe01f800a800f001c03340e7800e03aa04cc00701cd001600280e6812300140484093800a024a046c0050131021e17c80870b5616a456187071ec62fe2043c087011a1c1c7b182f917f1023618c8ac2810f009c0128087284a15cc046800b077206448368d568ae7021c0129425041a0be48b58f98810f083417c8573010e0c5c61784ff09a1167e74e8d068b1f0ca46834567804e008c2d7892e8a6b26644d2857d131514be4cd89971326263c4ae86db1f69140e2be84651d8217142a2848889d713945a344918f0236e491e448f81fa03cc52e424f918223241278d98891b30bc2674489934a255409b88d288ef1eac53940959f560252234c95f12ba230448a894307eb1514116c4e304590f2602d850901750dc6a7c930f097a2d5c03a88c08653014c359924a828740fc18c832880a71adc74e81430e860844029802b0427159c5a84207901e212c4718b570e99014e0a182110426002c107820d0e86014c02a86b71d3a1acc35586990056017c1c184b3096a142428284f30a82092c07f81b111e211a445088dd1772236a0d8c27d0f56081a0c2c935123a252c464929f1301050e02986b50be6050c0c28f8f03620f242f9817118822e7c9108194863b257c4ad88c112862edc48a41b18e021bfc3408029062a0a8a0d5c7a9068e0c541898328830b050c0298185271a1d5c13e86b500aa17cc3a2814720320fd41e487970f2a1a5c09281aa830b06140a185f30e8a015474e86b30d3206c4132827d063a0dc41e481710066448424082ad11e211a441388a10ed61afc46e88df08ee24e4466899f248637aa23bc3a10a6617ac4104469901e212c47388df11c61d3427083a1097d0fd62f987010d0206541c083c98c8200aa1c0c17102d10dc602994ad0697140401543478f521e643cb87011a410c76029831d0a1652b218ec1b104fa17cc0c2814300a61ad4355831d068e476c1a583598a0a00aa1a5c0131f4a407401543478d561ad40298143036209f418e85f3030a004c3a2834706b21d64692834a86b327e4015434b8eb21e347d285ab09190d1e2f981850026050c02987450f3245943ce87590e021a047d289f7032a05a44e841b18be60614009814300a61d1435a86ab1f161d8ca6c8f8d0ebe186c4e887a90c82144418e83f506da0f2468181b0863b11ec22481b1a3b645920c2ce9d298625dc01541438be6014c3a286b70d6a09cc9c68f8d155a3e6401f8b3d001648941b88143062e0d2c0c24143836200a437f869680a73a7435a85f30286083c7c79225063a09cc9c6823700a62cf21a1c58712320bc44a3431d8be6050c35a8f8f063a0d0c1a3802b198e33121a3cbe502850d0e10785f3035e05c463d922115890c760a1820f1d3a27ac015414380aa3a7435a86ab0056017c479814313d609f452a8743041a220411e861b096a33242b384d909e634a49968255915e212c27541438056015474e86b30d56050c106827314464e3428087c50ebd050e479869901a2050c3e289f912ee544c47582552262270445886db05a32f845d7425589e612041e786151991050e479805f0ace140415081431be2237412a8939068e24844c288cd12c6139494f425581a2095445787830db60e0212ad51310e623bc47188df0db62be2127c8c90afe231a10fc6db11d501961af885306b1015635b88d500aa) (q (ReplayFast.packedGroup 6 0x3d7c14142519746120455d80b90daa01a495788db0c92388c36b8143008213fc4778251116e237447888e511be239c46c82b50a8a0b9c13846d79576286c05c86d511e6169c3cf8c11124211745668c3489ff02e450d84ff0dae169c47946d791e209fc91445a78f3e1d722cbc481113513261418a96874f13cc2ca84b30c2608ea1d1c20f0286165c44d431b84fa5362182c2fb0ee505b628087b30ec2159464883ab146e183205cca1b1576271c36a88f31242304405c8c2f1ece1e7c277816d08ba0c141d1831b0bf61d0432e8d13074e169c9328c36874f271c36a88f3182202e4617879f02da0c141d18d1313a219745cd86650eb6152461b43a3877a132431a919a817323cc0a186d5138e1e7c22e8c110b5e199432e816d00c202e41828063022a2cc40a343058cba36b205dc50910de014405d40b9938e23cc36a89210f3e1174608816d0cba050c2d788e30172239c17bc6d512420b9403084991322232c48f8bc3066506c64f28b83143102e6013879f0286018c05c8bed028e346c3bc8777036209f40e683a682db1b5447989c70f3e30449fe8c2f05ee4eb44778d4913ea271c0a18061137a28ec47586d702da2654022898685d301cc17442f7938e1b54490831111b630443cf93fd185e0c1c172857b02860bdc18283a312ee3d3c47789bd14764ab4415c465129e261446686bd026e13848bb882a92ef236c313865d1b2e26b44ce898312c224141f886bd0a824e0c41543a398221e7c22e93fd0052114c617814304e62afc28883a30cde25bc5bb8a4a874739d449a8bf8860b199433589a913561b5c4d642f7938e1b544bb860518221e7c22e93fd0052114c490831111b630bc18382e5028619bc5bb82f7149625bc1f8854111be23bc46e88e7116e235c5d08e3b0d790bde3cf814300c2144455f82f680cb08341d18065060a2aa250dcb7111d927fe2808eb8938f2aec455c65d245d1f9613f850911561f924dec9630dae25924cdc5950c17182c259497792ee23ba4c6c3070f561e5a4bbc8ed0cca2ac24b7c99b2695166610a8fd30906303470492a32446168429e8ea5005239045ff448b89f2122c83984d30b325162445c65d1aa121de279802a8f77119480d43958bf231cc7af84dd08360ef41ca8b728a731eec7ee8539143614f23ddc0e1143d1b6636c8f9a8f631d0c2574065859e019411a47a989ca3f6226dcb3309b51e866fb8c968bdf13f40b98e6b096608dc1c18f5e89fb08e427e823c887f15f42c1843e8bdb0e24335850507f60fdc223847a8bc3495c0cf459d8742139468e459b9b0e188430e81570e462f8a2cbc65d0902358a27ec74111163d7a16acc4f05aa13f22cac5f712dd13f62b78c4f153e05cc27e823b0e823d7c2bcc3830c4513f662781730ade2a7c2568623164225ba277c7950f2e0c4c61744e988ca1ec21f9c481255d0d9e1b38481068e13e4277907309a6166427483f3219a271a274c48109de41cc2cc84e9144613f42b292108ac73fc4807861489fb0d1c27c8f791be242442f791a3125913be1e784ef090213e472944ef89f21d841e784e9068e13bc1b187a11ca23d1c00d91a3085e39f41a4877b242113be27c83cf09d212041a38c43199218d41de900f142a1d12274c481068e13e41b383cf131a2afc2b1866f07e6134631a834a87e7120427c907309a616641d8d0cd28b20e3c25943678f6648ba1a5c3bd23350d1e27c833d162209fc814802b09023e9c8c9805d0bc2172c2b190651ca244e219ec4f9067a1ecc3b0802b0f6613e42778565015e17bc4bb8f78867b001c9084149828623ca003c0070291070e08082a68293070c9254007800e1ecc92540a7838e0a9a003c65d09f2005417c8761014e134426991a50b2a2b8c1e180090292001c05784f50055001e05d85ef0206001c2b2924a829311e4219801d1421029e27c876105f2029c19e857b02910cf60a18d9d09f21974a33806b0ec2099446c88f3066f4bfc457880f03570fcc12141438b3a1ea40a1834b28ca52b4015924b22563d047de4149899e0cdc8704143828605241b387a9069616743b0883d12e61e543cc9037067a2c6a0a4c34b0b3a050c23b8eb906ce1eec3d494ad0cd620f44b9857b0b2e48b20a1c59d069652b433587a9107a25cc0a481ab068e050c19485f323b6486469083b0829316741a594ad0cd61ea441e89730b36165c27e81490af2508c27441498b2e16741a594ad0cd61ea44b982f913fe41cc0a484470bd913f61a587a909fa437a2cdc7a90696167441e88eb0b3a0d2ca56866b0f521d844b988ef11c6237c47688b71d660e8443b87e318aa236413988d70e96166a4aac74d11c51e6e0e5935c8b3b36b447489bd0e8e166e4788955005515e63cd91db076113f63d4831109fa1cec3cb8c9b04f21674690859b03d615e251bca05096e02bc591431ba3b60c6c56187050c9d011e53780468af3085436090ec868307f451380270046062439983410af1289e6b981fc944713e472c47b98bf208546068f1d14963cb40d787b922f200a48d88c3e943b01ac53845898b1201cc25e4a09a7ce08724ffc5991f8d27de21a8fb093d313cc13c827318852776006947a93b7142456049d78506352a4eac7a70382112461949cda17630ba12ccb7724c209642fd864e813f09cc04f49c78ac6304a4e2c3bd113d) (ReplayFast.packedGroup 6 0x176c46b88b711be1c245c1859c8f5323fc48088b90f5223ea275c8e311ca23ac47788b709d6237a551c963130a264c466807509ca2d6a54cd38b170237b42b885d0950315c445c443f929610fc4a34a7da0c626cc32b89648cab19544574a7b928615c4460465590e6212c2ce8655119529e65c888ee94e3199c537c6cd126d29b6796842b0719263e12f898f04b529ae08f8d54863329847f483190125297e3af876114b714143374a558ebe1d8427d866e949f29fc67b88f2949b1a5c2278ce89187270c26945079ebe1d0c283805d118528f615c820f144a42fc6174a3b97ca236a1efc00f0a021ecc1ef4a39809e240a506c023004a0f5c5624a03859e1dda3edd09d1949191e2fc86f90c92191c02087451a1a1ebc84e8691003a3722008c7db0021253e39f8c8c8bab0b5425a838b07063a3c2ea46fd842a443a351c0150a121f9408a87b5157d046624085091b162e9c08c886e83cb1e7c0f245358f7e352a1edc37b095d09c632f86df04e21c8c6f443d584e21be44a743039952270a162c6b303e617e40e58535058a263442c83db13da0c0c01542c58bf21acc30e81f300c60f5416243db8d6607cc2fc898d10b21a444f686fd07b6055c2498a0d14050f6e2fc86b30c3a192c1ed86a292631ecc05448c386f612ca226c5f9077a193c267893109a50db63a289d106da0f04226885b118528de4cb8c951311288e1068f9e943f106c50041d9a5c212d20dfc1d9037d286e1c1849d04a528660cb815f17ce0a1a305c73f0c15280e2f9825293ef43e47658e811ce2294a2f5c37b1fe212ca2d1d223055109be25684a70bdd05fe50685eb1b4614f2099c20d04de168c509406f826601bc0bf49f59bfa16bc29b49c78c3a177436849bd896212cc394838e934b26548898d8c932b4f7c3ba4789941a041408087890836498a2c9c55101c2164c5a7438d8012180427441b7839e040400f40e38be6528c0db848304a6038c181c48300821d140ad8a151c6e12cc3e2800d0eb9038e2798995183a17cca5194c9036e1424209848300820e34181874b11ae05cc0b8801f01c64b32181c5f32946532420c81b7008233b479d86910e1e3f5c1818282932b17cca5194c90826120c02087c50eaa156c9cc87450a4e056c00c8174912b2834911853d27b214e2047c781011e1e0a2c0d38b112a1d1c2c0446f8f0223ca1a1c8d112a62494a138988811f0d0c047438788de0e1c1fd498d8be607cc35988590c3a342c34a49778cd61ecc790494f8be619ac1a286b315ad249e1068c931ebd2416049870691370e0c44c47cd890a12c4257805b13c2280a36bc05d0bdd19360518c6887631204279913909a6048c1d845b780a212c225fcc0d042a339c52581af09d2341c25f45358f66011e41f80468a5b047400244f5841e19040d789fd14b913a6348869508a2107225fccb507ad07b636a8a1b0a5a191a0c6c2a3031a2b140f6864887bf29b400743d7a2f20a8a1afc027004616da150c74b0542235a1abc02b068b27e41a293c90f890d164fc88810f8a09f418bc0130bd909463358389152e02cc27a414b8f6a09f4167835706be045c1a2814a837314a408a4149829202e612881b9157602e436a8747005623a4138c2711b99094655d80b90daa09445d1824d11e1094636a80b9157609440dc88f11746304449081250b5e009c0ec83d721f509c6282918f0712292c0ab8b2e8373094447186d501722aec1288ba3062e0f7c47888e703720c5c138802b0e96122608a88fa84e31b544778abb1746010405c81b911ca13842be85451d82218442f884b103212f425d874b0e8e14740358397018a19346ab864719ba058c482873f0e82441493141b991de09c45d18041062e094436a80b915760f7c0dc8469934a25a4493853511a6122427441b99746010447286d5017223bc55d825104e22e8c18b83df008211a447384e10afa140c430884b097e30140dc450389c2140a1efcc11124204942d7802708a60f7c0ec465b89b230644638aed1291190e4c1874f11fd0ede4ce874f12050c5e5d18abb01721b5412691cd11be239c05c8ba305ee0c5c1db88b6862f09c446e424d982224843cf8317024a1d7c014824d08a619321dbc4ed11de119436a80b915760bdc0208251026e238c472857d0b8a2184434884b0faa0edc39f85f112de235c908892105ca0c4435e88da876f0104472857d0c8e0e5c25d42f784f224ea138c251143602e413888f30f564204a6c427181722aec1408251143609c417b88f311ce17c436a86491aae09f427f925308a63b2414083b711721d2c46944ff8c42055c6c343b784fa09dc3d5883d09b21b546ab88e300821b542f8864902fa0e5c46c88d711ca15f43e642f78172286ca6d4281850224ea138c251143602e447988e90e9e1b5418d898d11fe240c17b921084a3286c05c8251076e0944138827d2921052650d814884e302e41288f0704e2286ca6c923084e302e41288a1b04e20ede1e787ab11e509c636a80b9157609442f886491436536c13e865a84a302e41288a970055094601586d7174613fc55d80b90daa01a412885f10bfa09c432683b70c2a49949084615890213cc60989f7096509c62fe85f1090213cc0a186430c2a304c2598435002632ec1c7425181722e8c27f8abb0daa01a4323864904a2294c2d5901d1872))) (q (q (ReplayFast.packedGroup 6 0x117c47a42c589b200ac61d845f05ce204c42a87e310ca07e40fb93150c52196a124c02b006e19440e585e504921ed44fc83cf0eba544c2f881fd09fe0e2c2538a850ef1092601580370ca2308c0e585e506ea004c2f6951311ce235c2f882c50292018446e82491fae2a5c3b1879f03fa23cc69484ff0f02127445a87d501be1fde46d8e0d116d09260e585f10056308c00985ed05060ce43fb84f303fa09243a247f78be200ac3ae8b070706094a1bac02b006e194461181cb0bca142417b893b0b4e0994479837509721e24a8988e70be2160c0fe817d11b22e3c46e4789805614240e583890bda02cc3bdc4b70966313c5908a4a86eb235c015877b06ea23723bdc65105ee23621bac02b006e194461185090b4e23cc49d826503961794178877b0796544c47185f1058a0dd464e8149021a2e34298817d00d620d467a8a528ef700ac01b86511846072c2f288e311be094612885ec8bcb36b401b8651039617948148b3309ee1d3682588e88bcb00ac0e585c70ca21f640158c230b4e1d8c56f88f304fe237447188b711ce15c446c45c78a0a2cca01bc8f1006e485221dc4150f8a01046694415933a25344d7822d11e601044c84339949612040c5894e830715c40c1890f0a8a010448042138a0225ca01bc8f10e9619441fe802b006e1364282850109e6084c11888e72a26235c1d188e3063623cc13e8f8d152600ac2c18b67115e212c25d84bd072e01ac6a98b0524ca2a2c19c8a22874700ac13e8f8d149617c436a80b90c9224cc7398019082908c653388d6842700ac01b850909e6140428288f1042623cc11895130be21d2c46b88e7002a00ac46f88ef07460fd61068999122108c6020802b0e961e9c46e88d70a1213cc2808651295e239c45b88e311ca0fd446c4213805600dc28484f30a02141426c88f10e9608c4109441f84e608340258f9900d6160c25e884b115e2b3c70f82e511b63fa40c881e7055508c646e88e711ae237c45b88e3009604dc2c1857111d623641d0896b04e6083447284c10906530447642138efe00ac28484f30a021d2c32888e711ae1f14a5788dd116e23642b888e2806f23c43a58651087600da0d5c0b3002500de0d5814311e625cc0158651134e1d8c13288f10e9608c4a8988d707160e0c2f88adf04fe3d7c05f821311be237446c82f1083e236c01b81490da22e340e981c702fa08ec1c09264806f22dc2f8802b006e24cc47287fb225a161c27292c0883f00ac857805f24ca24cc00f8149083e278a0d5c6510ec61d74478874b0bca00540d5951311ae2b7c13f827d0f8a239c3a688df0747010423288dd116e239446c813709da15142e3822d10d2238c3ea83a320ae236a3a6c041005623444cb8953124a1fdc11689890902198a0d5c8e7005623c43a585e504620e0c46b8f5f0ca21d8c13f8adf0096311c479875d0f7e0e2c132874d0e7e17cc2ca8613096242bc11d854111b60344156877b101e06ac46f806b18d2238c58089548ef7206c450828711da19d43b5474d8ca21d743df8c4715be1d8c13f8f5f0e9a012c01588f314e2017c3bd84b11dfa2dbc07c817124c601ac328876304ca2b7c0d588af11b2043458188dc8357203c0d588d88ef700ac538805f009623cc5258e2d02e20e0469f90af0476065c2a788db01a20ab4976474d809600ac47990e5100a29c402f8efd215e12c446d8e2d225a3184457880f1096237c47390c10e991cbe7f08b8b1d7908c632887630462235c01582d7096633242ca8a6e846319440159513165e235c16b8231096517963a586510875178e3a5843b8876235a2cdc4b908d1164e2f8859a87ab17c456b90c507aa36f228bc505087511f660f8cb0887700ac1c482d7096616545de42d780561cfc52581710c41049601582d5153e0b5c092441f82fa2e32207c8f317de236a200c02b0f4a29d43bb83e38ada2a1203bc3ff03322d5428b807686a70e245ca4125953e00ac49a805f0249041e02d81068517048c5a540778f92353c145819b033a1f9c03b87c6837b203440787ff1032209c14482870f9e0cac0de8f4b0802279a17fc02b274e0e2c015893505aa12bc25a805f0b2a24dc311817302e208cc00f92650ef610ec6a9872f07c6178c223847c824b049430d84b482ff15440bf841f088a00942f285e706a642420bfc55123e5059e911817e824b448402f85d481c3085417f8028814f120c01180e102ce002420780a7041e0e44092853f06e61d12053c40f00c2029c908440f82ce120c5f5841b0bfe37f487c81a7257a074c75d42ff861e0e42055c0ab014612ca0b3c0e1081e2d3c2ad80a7259a01045008e8105fe059c0d38a0d05824842207c1671402120c09281231d96103c6fe4167940203840128483142e0494155816705f9103e07082a51d02104c3178789003d029e07080230906408405390f9259a37f40928593096a21fc207841b003e06cc0808eba90ff408444c82fc8b27120c1c188992341029e0708483014e0e0c500889925563a02053c483204203842c98e810e82083c41b862303a6029a2c9c0410b2603840128483024a0c7c5a7887f0ab61974335866725ee3ffc50b88f10bea39cc904487f804a177443f85f5142d168e2fa85f70b4514e62418538935f25342b8899c935b1b6c5638d948e1329ec4ad45db935a072c4d7459d91c6) (ReplayFast.packedGroup 6 0x15240d0834a863b236c015860d049323640a488b70447088c4d1898906ea254c4b384e1253d088e46f803711c6139403a8223129625245b185e51e11088ea13881117c24b220dac8ab007902ee677802b090237b424184690e8e232c21d891e807b00f405d922e830b00ac2798ded0a121404282859b0e8e334c4658415123d02ee0c2803d07fa00ac2f8804b04921a641088015058a02ec26c850105ae1d1473985b117f63d7c15b8383072e177431083cd044608ac7eb84b51b7a0c7447986f9036a191a18ec211009600dc1fe877f0f8a34a41d188ef08de22bc458884b17c212ec38c835d13010b5e015849d05ad02ee01581850422005416285f10492012c01e83fd0ec62b7c132827d044a1d0c525894f05ae055c0be838b094a42bc11d81d30da2450436a86f911e6034405d422580561d147af822513950b162b0848109e6198a108c517005507b637d869683b3009c0118732830b00f4925416b92161d3c2ed415d8212079409d89e50e9e22e206fc643076e07943cf87b511e6037c3a789af119503a61e780ed152d00f601e80e91b590426480874f132103a601580e904fe24ea074c06311b61f640ec8109007a00ac61181cb006e0ff4009815d0a0a13dc36f89270b4e09a43a2873111e634a407485fb0bf243f41fc9265115e22cc1cb84b3096221b4407884b10ca0ddc2a08771068608ec0b583e111c60d4409d84e32912181a0aec109007a06843a284dd021200f40d087451ebe076410882b706c6018c46d87d90056308c0e5803707fa09a40ae87b1096a136402f822504521d7c3be8b610f3e1a640a488f31a52318c0c288d9058a1c220aec109007a06843a2802b02ba0894254876282bb00ac2b68e8f0a820ff4611810904d200f40d087451ebe076410882b706c60e5c03187d9039600dc25984d908421e7c3ac876d11e634a411e81ed11de057418e94c90a451086031802b127e3cf434c81cb02921504a7688db006e0c7421f854d05ce10844af898115662322210cd3911c50dd63548988863b072c0c2831d066323bc18bc465175a2d8a162c8af1162203c5f08b630685068601587410bfa17ec3e19265034215b4627838f209e1d6425941a1805612c425a87591e8e1dd2074c02b004a025c16287410bfa17ec2fc926524c603a42b781a0858b009c3a290050aad09a6031802b0ab6018429b82450bf233ac68742458ab627d210ec8c5128e2bb44ad41d9821200f4015896f007a36b2084c03d0056308c39f8a4b0902042417b89990672062c5ba86430a0a19241cb85a70daa23cc7168781115e212c25d83b7037b138c45b410980561204241803d184607642828509129e05f40848f070fb2099432181e5037a239a0f2c4df123d06f60de874f1202091445c41bd91964c3409d4109805612040ec8505129e05f42848483007a308ca7681090506235c3af874f0f3e34f448f894d171e23ca084c02b0902076428285091496253c0ab817d093e126c24287430e7e308c0e58063047608e446d82ad1d1e1d64210893f0eea052434c81e511e6051c399810911ce072c0a488db0056142428288d911de53b40158481006e06f421f8c3b10222f845d841bda9da00ac52581530906087445f94b7118e06f461d421d805612042418037043a25244a18331128d0876015848105ce211c47141e5a9da340405d41d9805600f461185a70eba1d8c4798e2d0f6a09946d6806304fe236c67b912d115e203c46c816188e622da09dc9910b4a247a06fc80511f100f60e583fd005617c409284cb03b20e241c182ff007a1d0c5258481093a253c0af85a70eba1d8c0be8157131a23cc3da82650c3e05243b7813b01772e3446c403d805617c40ec838907060bfc1c5874501be142401e93270a4d00f60158389002a14243ae8281070617c4611856f189e12b43b6816f007a0adc05d821d004a494a06fc02b0be207641c4838305fe0ff409280df094e1d743b180ed8f6a0a0a06fc02b03b20e2c2f8852701be1ed459540df805617c40ec838907060bfc1fe812509920ff4092802b0be207641c4838305fe0e2c29380ed01be1d142658c231ab205f40b092e10962079434c86b30396052446d84d906ea23bc1348037062e1e7c3bc814708be0ab408482c5088610fc2a682e71876215440881f703f22f843f3871908461f22162c4d9006e061436382c5117e25244a1891306632d8c2f289e4858b09a401b82c5124622ec48d813707fe100c7a583308d8f09a44a382c512310796015838b0a4e00642658125039642cc0f2831791e634a446a41d987fa132c09285f10056308c0e580370c3a17743108699153e1b1c3598c4f02923de418b86eb1c321d1425a8cc903b206dc02d84d91aa645543bc83971b7e1e7c4798d290f0222bc458880f10962f843f184bb146e2d8c4ad46eb8be21d0c525848502ae356444087e90dd60a0a18bc1250056308c0e582f710360c5c19c481b8be204949028d868bcb2f8442642ff8672094a0ecc02b0c3a17743108a9f189e056c0ec42498056187c30e817107064ae2092c125005500de2f2803707fa00ac124812585aa049417f4813a58a305a406c02b0be61acc30e8f2d0706292c95744cb8056120c2ad80611bfa14f457b84cb1bdd201647a8a8111fd1f8e4648981123a01d463a445f8b5e00a48ff879886eb)) (q (ReplayFast.packedGroup 6 0x44fc45788730f6a1084092877d0a8215b462781bb03e61d8c0b780c90bda1e2400940c991e600f4694913f116621944588be1115a20644578873101e15d40a485ad006e0ff4015920724f2109423f88ef06a6256c4ae896312ca4eac5d283a50a3a2f2c1cb80c5019224546a9845911b6227c7ee80e086a711945c8914b130a261c372812e83e723cc335803d006e173a0d2c3a30f6a132c01583751a5223cc09281cb0be61acc1a98def26be1a3c34a81f30ade313c01286d508aa06940d387550eae05343c08d531496236c00a88af116a094c680880f0faa235c7d487e30d7a2372169c33d026a0ff4265802b06ea34a40e5803d07c60fe416984210d6607ca210c02b0a0a142426c8d2911e600f401b814923da44fc45788b11166212c4398be110ca49e4212865b09460874743840508060ffc7888fd90abe23042c4806e85a71ed416943f98056141426c88f303961d5438583f905a70b4c11143f984aa12421f1c2ad067a04d41fe84cb00560dd469488f3024a0f8c1fc84210be620fc6a192fb172a1a3c34a875707161b540cb8ec50f02281448888ad11b61ffc50c80d1050d10861fc833d026a0ff4265802b06ea34a401e8037039619ac479913f115e21cc2e743f987c60cf409a83fd099600ac1ba8d2911e604940e5803d006e1d743da877103e60524210913f240e0fe445788b505ee21cc3ea9279084a1fdc502838b095e1cfc30e4425a6362602210ce19082b1cfc56b43f98eba1ed409a88f303960cf41fe84cb00560dd4694803d110a22bc4398125006e0fe20f9c5f325f61a540f9880d1e750fe60e5898d0292238ca2388ea87c700ac7a0876f0eb90dd62b285010f66308c6b58f410d590cf61fe8125039600f4015837507520f8c19e81cb005600f41fe812506ea0f8c2798481026a23cc265803707f22e547bc84b3199205246278a9f164201442fa8d5307721d14311839722aa21640e7841514a602144e1802914620b9477688af07b321cc1ec44159d7616ca1fcc135005600f41fe812506ea0f8c0e592a1075213cc24088f3070631a403593e7145a086c46d83f917ae15ec24888af101e236446e950521c50fe60e588d70e2605249a643e3875213cc2408c4301d209d46348c5916950ea60e589770bda094400943758056072c1ba888112ee44ec2f643758056120490284f32552005417987610f6604644b84135828604d447342f387c60e0c4f441358f3e0e8c15681cb005620fc0a4870b11b627e409a814307fa132c092803d07521a64653887905ca0f340a38d4907f20dd417989930afa26121fcc149007a0fe447782f391be1194179882f130d0bce17988e287f3258c483882b13690f360a188790f3e072c22f903708b90ea601e88eb007a0ff4265879f026a00ac4fc883f0e160e8c15687750a8223b462781cf037604941e684f3075231a48d28622875300ac1f0857b152a236c4fc803d07fa13346a983e311ae236446e82e7075223921f1c48113d2481431243e192ae294a1e6c3cd007a0ff426581430f3e04d4015883f0e16236c1d182ad0a8223b462781bb024a072c47f894710f225fc17283a90af614646089275206e1ffc0a388251a921af21e6c03d07fa132c0a1879f026a00ac4fc883f0e16236c1d182ad0a8223b462781bb0396052409284b910f20b94179895d11f6250c2be83a99af221cc064851d103a49d2179c4b9006e2be41d084e110e22fcc3ff8375050e119433a882e826b1e94179412f826a04bc23043a3954200aa179c02b01cb100454f856f165503261ff8405006e032c4f380c90c521b8c07242b3856603246f9832c80db1f7c00b883300060ea40368a2883f3292c25a40c788ca1452039c36108822f8436d871b21a21c640fc842308ce210442188310fce1f7c1d480c702560bcc03987e086bb120471c43518bea4e3c435434b803a1912134c9610e9e23ea05bc9090e9e26aa01ec03d0cba02dc6d6422380561ddc1f18774816f00f401580b7044619743aa850104d248bc79e81cd82962b640e68c4e863b1be46864269805600f432e8223016e13cc124875b0f8619843aa866504d2083c03185e1030a33ba134c02b09e648bc01593e3127e3cf434c831c844702dc284802a83c30c445a68ad0836b499425841a18056156c75340f180ba1b5c3e88a4a816f00f432e922f03421d8401e802b0cba1f0c33280150cc20ff403180cf0f3e1ecc46d87e511e606d412494ed01a223641348d29044633dc21288af116222cc407884b17c221941a18243016e44b403a835100f6232c45f88c101e213842c58658816f00f43328015005606843b087b3019e1f9432e87c3036a09241fe826900c61e7c068866111b253b44798d2919ee22bc4078243016e236c0f0817d068622cc43288ad1032088c21286990ece088424a87451ebe0d2c31c8b7306fe3a3c9d38541189e12b428e81bb047a032400b94c90ea61a6ca1a434b8d3200ac327868f06c6238c5ed84af06a2150476042698056120c134422391e634a4111424992de26645254223802a00ac06787e500c6236c1fe824919ee22bc458880f17c20d0c11186d510b61a3c6278caa8447236401b82230e32232423288c0836b00ac240896f0e8a46542a441a1807a1984332865d00561d5c13e827304fe06d403193e3127e3cf434c831d0902) (ReplayFast.packedGroup 6 0x1c486d825b03af0aac0f38390839b0524015850109b223cc6948929135a23ba0d4d4af06b61e9c4798d290352514c56383b483530e8420f84c112a10686000924a833b00ac5258763033a227c12982751f32266c579860a833b00ac2fa838317f215aa0cdca4b09e60bcc0cc85f507062fe46214199913e49847cc416b800223c4000816b245d060e9328aad212905ae01585050cd6178a084c38907ee0fec2238fbf1d262ef2063c001018e492a078cc5918d1031e000816b019a031c47840cd8cd60842063c1090002033411f807b007a22dc47594ed11ba237c47780c711c6309457d886105e223cc020814311ca140c47340c7821200f40b5823f00f623bc46f80cd11ba53b447588b7006e0ff4015848109e6031c473814311e603c417888ed1dda48e44578397101e134c03590e2818f0ff4232813709da060c5d080c70b8a15045af88e48307218c4348be10faa311482b8a3b11d905ae000922e825b10d472883b0819b0004917827d005627fc1108109047e01ec000803d006e0ff444088f111be23bc4738465019a12042798a971816266c47980f11ce623b446d869d065d033647788df11d622dc47183a10de63154479884d0f562f8406681fa82130004084924b201648ba084c07b000200f40158109245e084c09682cb11e204d63a588f9117223fc0278182825b48bc333802b0426084445b88f111d6237447188e711be15c409b84e311e625ac088c04111c90426000922f005613cc03d8001007a084c333873d152e23cc9258265005613cc2408225116e23ac46e88e70e8217cc1d382f1026e23b4156882c81e317cc194868f0e8a4d7c97b8b4b08aa134a066c02b11ae2af4549827d0cde17cc1948695013a532427e84ab0c4503263d38a3f040a11248a7409d841e06bc488407b800200ac917807780de492a038ca650f1e1e4422c406f8a1209fc078404d802a1f92000c0c9007a00040268dad00db00ac0d289310d4501360e588ef005626e400080c9007a01346d682e50056350c031893f11b61e7c4798bc9266a4afc36d8fe902fa317c43a88b10f0238b4a2f404d805626e4473802b000204d449f879f11e60ff401e8d4311d61b6c01b8783115e21cc31583970c5a05f445988651096203c064806d00de01344a48947117e138c4f28b5b1842244a037c063005626e4241855b0342091429b84d90a0a316c2bd821d1fd20dc2026c03d0192000409a802b127e1e7c47988eb0db61e0c457880f006e21cc315839700da0d8422088b117c222b440c806311b626e43388d2900de231c465804d0f9e3684158840680df00ac4dc8001026a24fc3cf803d019223cc47586db0f0622bc407803710e618ac1cb806d1a52018c46d86db0f0622d409b8037115e21cc3158361088222cc43288b117c223a447288e31b42013427182e9056201bc5ad406d805624fc3cf806311b6350c24084f309a6517c03581cc809b00dc45788ad10e61ffc316862b050e0a24220836103b605540668d80805b4bdc1904017805614245888dac8003005c01e802d00020f34064807710f21e7c0e5802b1b5a018c8ed8abf14b652ba00bc03d005a00041e6843d019201dc43c82e500c2072c0a487670056100480194c500620c1c34c88db02d602dc0848643076e079420283ff0afa05744248851103221ec40a87cf033219e419987c9033606743a787e713ce22e403d812d02210046015879f07c216ac2d48c2f00c2072c277831303d600446538c5d03520a9c151809925050046015877722261dd2000c0c91b5a00b4015879f07c230bc0eb80c9007a072c1e7866f079615ec54a826509e612e403b80610292088403180cf1e7a2e6c55f88db0d32329c47387790a82313c0dd88dd11de239447588ed006e00ac24a840508060ffc45b88d90ffa04dc17387f30566004400b862900da1fc40388001009a0272016c0c900ee00f40158135005a0694351402d8396032403b802b005a13cc09a80cf00c6018401e803711b623cc0a481f310ea22c43c0878317aa11b42bf894a83e723cc47588db005613cc24081490c5618b41cb817d17ae134c2bd812300d636e42d988af18b6203c7f481cda9da516a03bc1cb0056159428087b302da0eac356860d03a631745888e5b05b100b6479806103960524064803d006e00ac694802d00ee44fc457880f10e604d403181a511d618ac316844106c223bc476817d11b623cc0e694ed28b6238c51588d8839b09cc4f78fe91342048448241a58a0a072c89e850717e104d60648dac80ef00ac282806103961d9c49e80cf255205ac05b8643076e05745348b7a805b018469488f3039605240648767006e00ac01687b504461a64018816b016e0edc454826880631ed469b81cc805b018469488f303960524064803d006e44fc457887323ea49e43a788ef23b2018c46d802d0d361f5a016c0371a5244fc457887323ea10944588be11b4222b443d88190ffe212c459852f20c61c6c5b18719080a100c3e7855f0cf21f247a58b5512b606743e380cb0b7601dc01680308193072c01e803707fa00ac265813511e60cf41ba8d2905a60e8c3da81a50292108489f88af116221cc5f080c90d321db4092842503572ec447741258712220470c866b1d2606ac25b40c9826a23cc16983a303960cf401e83fd099600ac1ba8d29034a))))) (q (q (q (ReplayFast.packedGroup 6 0x30bc0438a650e060962043c273041a2a9c7f480870aa90966532846b077e274412c84d680871e9c130873a807f08543c2878105ca1b548438b9f0d56301c2f98af70d22274c02181ad007e3a4221dc9d1298110b60af8ce888431efc6d743df87a21eac13b873b0dfa2aac22b9040868319bc30b83f0867703ec0a8430391e63d1447142118ea223c20fdc33b057e0c0a054c65d134e0d02039c8f100e602a206ec9ff005502a605480dd11d21ecca32849881bb1ecc286814303960d1c47788f301ba20f447188e511be0844475407391e21ecc28586870cd601cca328dac80e723c428586870cd601cca388dac815326e401540738a161a1c33581fb02861edc3d9850b0ec20994343866b0ca20f7c47283cb11e616e40e5828300c602a446d80d10292108447180730af623ac46e88ef17aa22bc474880f10e6207c1cb84d500d6516a039c78b115a22c4459887b11de23b446e88e911d6540c36c869b00e622da210c5870f1622b443d88ef11da23a400086d8883f1b545868148882b32840d392230d26168420c802888132684383432599762efc5cc86650649101e240896e812312045eb84d3024602420b1c16315ba06421abc66b08122ae41ab42039c6a530c287814300820e240848125040602cc1a584b31b7a1052092c5050249101620e869288071f7455a8b5c8803079c2e6413f89ee2e5c7c3813e87ff0104106945f07fe2d9411c83f902020c4480a8aa70322270c31743ffa8be1cfc80092771fd21e3c34b8691085a225a1fcc73f041a01045b28239020219a4a0682df1f161bfc0e290190d290fb61888b9e81230244a2c870687c71e9c54e43e18cde0f3a1dcc705079e30bc31c913881e303c430a85ff0c020142078c3b9100e03c44f943b98286010416d8f79003a10ac9d2868f25f61bfc6178029010a294a013c0270f390ede011831507210eae10782b91ce6165496a43a79b0a17c432e89b085c317cc32e86f9233a2b9c6ab8be318ce4274347885b0d2e43dc17090ac874b0fbc25b43a381ee270a1d0c5f30652187a1bac00f09064a2a1b0c04b242904d63b381350595038e000871080ab015407141118b0615f408888f2866f0cdc80f88f286b731ac5dc43538f321e5418a86f508bd0cf60e08d28833f083c32e8665033e17842418735114e1f0c3ad84b2866f238c0208d3a8667257c414899e81b7120c2ad8b6101b63a1450f8538865f42741e184550d1d0c861dc8c6c861715b4627855b140a3abc1f6411b8e7e12c2060c113023603020a0c77718ba0502110d46b0f560c6c13e8c0b062614143378f1b06160884495431384fa1eac0a18a8f144a28f453583d0860709dc55582fb060645ca183c21500c617e43dc89110d76062c0d78fea85d321dc958407b9ef201ec60942db890213cc7bc8cc90aed0b662ee861d07f60b645a486d085b318741fd83f70d6a3872101c5f30406292c2428d09035e0ca43d781ed0df233a216bd031002a046442242d3a2760422159c02b0cd614141c4810907f6177c7bc42b1875200aa144c873233d098618891c5228a048c08f8e90848b098460741bf8cba17c40df865d0cf60c6c41e85f11eca25b41228a27031e401427f849d0e6109860df8f1a84b7050c0e58307178229cc4908d5f185e131c0f78260848b17c432e81fd0c9630bc5a0423191224302112cb731401088e1078ecc804f009c01185ae8443113c22986f0843b2f3467542178be2302430f42118db6195c5c44205805614140fdc0cf1b5907ce333823083cb1e9c6a641db8e8e334c4a68991026e25020e6c9151182256c4af89f1128507262bd853b1a5101960e582730f6a01920d4c7b51a6d05ae01585010efe05241098ef30d91031e3bf806b066e15eca54407b98f231a2038c969007b1d2c47d403784e605cc7c84001800248bc06388d900f6000401e83fd005601c42fb9205042e120401b83291e5a4b9c34792fb0d2a53240af8d3f0c460e2c25284a1003e05ac0d0827705b600b41318f191486024a016d49b0059068610b898e82d709cc3e84037805601c490284810906085c2fb816b00f6000401e8037249609cc0b887d1046a017c24f84a50ec245440d081a908ee06720d4c273042e0b7c3e290150622057c05241a1807a05ac03d8143033b13ac47940a58d822a9a01bc6670056084c0389205090205ac03d8001007a00dc0ce804f04e62b7c0b880a4833b199c03892050e7a0b5c0d04071800201c4139924a809f0b2c479804f0e96234c4db8969131649448e08f7c809f23ec027860880e300ac01e807b02d6066c525800107fa067428080710bea354c1c18bf90e8a30341e38d87004e115422986670eaa34343ca920a80e300ac01e8a4b0002227c1298f9924d601c43099273249501c603d802b007a05ac0cd889f1f323c64935806b1496094c2f983c5033a140426c8001006e0ff425a8541034239d405290ab28fa52bc08290f9003e10c403888f31a5207240ed81a9039a26da0edcdd1130235944cf41cd807a05ac015807b0336067452582530be6227c7cc806b24d612d42a081a128fa43e473a94af07fa00041e28f19014a42ac082801f086201c447981c9055a13640d489b3130a264c7848b5b109219cc6a341c989b200ac4ad81c916b630620d4cf991e3201ac015850109b206a40e640718f56) (q (ReplayFast.packedGroup 6 0x85417489110bea4cdc0eb42e982be322c15591b1057a00120cec02b042a0ca42f98911035e0f3201fc037109e442201bc09f006e1d9c47288f3005600fc0ce858117024e2c3e285451a92194c09b82e91bda138c2e0886110ba212c53f8f110e9644c40358ae512190ba60158215006e027c01f8767033a16049c587c51a920ba4673848109e60f3c4108717157e19bc1d985b5088e0c3c2d9419d807e00dc479809f11ca0674473857f05d323944798237115a19dc3c04237903215140efc0010a35067601f9109007e00ac13981df033a1abc7c787ca83bf027c39f945e833b00ac10a8745013a341c8bc821b154d00fe04f87670056085401f83290be612fc488838102e234fa01fc767006e027c015803f068a02963b387c51a9206741749228807f1d9c01b809f0056029401f88e6814b199c1c488810a0a44ec0848db108e20b6a01fc02b0cce00fc2798adf245100fe47988e50afe1514015866705ee00dc04f8215007e09cc56f8f8d09b2292c7cc806b03063c6411b82c31f1e1b341c584b508620dcc3c087850daa0b9439b80a503be0e421b9c8af1166212c4328f09076900fe04f88f311ca15fc3a5802b0cce0bdc483803f14d21ea204fc09f005602b432e83390be2303204fc09f221102e605c8494813f00dc3b3802b04e6027c42787c51a922a5412442b391ca2d6c471403786e600dc474802b0a02197456f80ad06720e9a01bc74b242a235c015850112e60acc479827300de00dc86287ef02e23e4c1c58f7909d500de10a801d006d0e0601582150652027448883cd070107ae0f5870e86e7181490a404386220f8c02140e1804a008c070435f8f3e1cea0f5c30d03d50be616888ee85130be460687170bfe498499e882080771e7c4ca803a84d3138432b8d64843f0fa415141fb801212144888369038312bc38f84b4821701843b38073007634a40e588f3038244fc459886511622f84456887b10321ed42d6857511ca052410a80630a821dc42b7856d0616292c488860306de0dcc0fd82a91fba065c070843d08b2116c23f85050bd60bdc47786510e3a239c47485c31b42291428e895102160d7a0fdc8e5018a14720e0c03b00c208540fd81c1189e15bc18582c712221ddc30181c70552283404c41c180c21d9c039803b1a52072c479913f038235240a4821500c61dd4100869918ba112c16887508077072c3cf803a8167150405988f30ece01cc2898063060e10fc6948751043e09a44758781115e0a24321443f842a339c2408f790e2e1892181c1cb11de072c031846f0efa0b2424c843f060512660e581490ece01cc168446f839605243b3807308de1256168830382920c0a237c4811ef230347d8837f1e8d112e28286df092a12da168c2d11161070632885c70eb902ce0e585411b7e018c3cf8c11223226543ba873b0ef207043cc90370896281422a8437016611ba24ad00f1fe211ee301891081671e7c0e580b30506297a059c79f0396379c28484b70b4e02cc671866e88df1d9c0398ce111cd103e20788dc88db313c16c425f841a097c7fb8f9888a312d42ea838b0c364e9a224c6ab0be61a448d4868f20fa41aa1fdc6011ff90f6e2788e2a87af01ac5ae43d58bea15e21dbc9a50eda2ba40d38c4e87471e947b38acb184d03963d280e4870f0ae41078f2a861715bc185411f98f618bc08f80f70009059637c860114262dac0b28cd50c7d0e1608f83b683f33e3c1c5862302e208cc0fc435f81de3d2a16cca4b07b60e12138ca4b07b606d210dc21507ae07be1d182aa83d708540f581ef0b420a8c1d18262815f086c9e740ad8cbe17c40568505177902b61c48a0b0cbe02b4138850507aa12da056c3891416197c59784510d4e37345e787430be22b5c24f80af015a0b6402d93431d3a299452b42d98cbe17c456b838914162cbc22886a71b9a127c0578bcf00260fec23d89b9249502be1c486cd0e4a016c4bd40ad893e0e2432f84510be22b5c056844901d902b624f865f071217c405682d9002602cc71a40ad893e197c22885f115ae050c1ab8881015a0a0c05980af01460f2474e40ad893e0e24505865f165e11443538dcd179e12042418a4b0be22b5c38691f1138e0d7c8078387015a2cda228c389149605c459743cd8d2a1a4497b84511f9d0e1652584af09620e1497141b5949606d206dc9a50ab6036c5008894848b17e41224147828e0f321fbc0130cd62204282838906ae04241fb828309020ebc8cd85951c5503b656980ed0dbd036630880d881b7156c06d876f0fa511ae07584b1095e014402d838b0bee149a06cc41b0bf23f3476b8d0f06c603640144469841a284a050c99f298601bc007896312ea264c27387490a8615fc4db8063039624e405089b488cf1d2c03944618e0230ba22fc1751bb911762fb874110b205d42d1834a88932a7c02d877a888f1e8425884b3086a15dc07c8a20882b085405384830e2e44042cc8ce716de105487c432f87160e0c1c4848100820ca42f98745065e154a159c88113f244ec1594443835e31ec65a838c8883272c44c443f9826362c72f8a52815317c432e8a9b01521f0440b4193832606543c381ef173d102e1fe8f2c87d314b415442618f4e051c1f4840a827704ec4c1425984c209643ce42618e061c148bf8a65005230fc4e789d11e2a271426b4087898a) (ReplayFast.packedGroup 6 0x10424180a70e2e013c191803b03d21ac47c7841319f5013e2418ee1141e10642ac90f90a7e447c0d38a4105521d04a0a403b89061c5c06d88f1014e01040138ee9007614f420d889900871d2c486403b89061c5c06d88f121f24ee444c9108804f085401580270082120c05388f30076339c2cc89bb1c122bdc2ad85510ab243e420a922311e24eec0d387c51c2a4e2c74085a1055235241728029055a3e3c2e88aa5121a35a46f6403b804e0184478803b04e648a201dc02700c2085401584830e8a010401d88810a0a2b4c3b187f50cda007436589dd0d9e0bec37e911f02c500ee10a80270056120c3a2803b09e62a5c54a87351ef212cc66490f90086013c1b786351f82114c0cc866f1bae1cac807404f8056009c05392cf22720c344fd40438bee17c41a8819a807700ac013821509061d14021803b0bee17c42fa886b00ae49ac027875f0112129c0b34089804e085401584830e8a17dc2fa922300c2010425a85590aba43e498c82470f8a1b34614883b08b9013e2fb85f100820d4403080430ca239d402740438a0251ec39a87628077009c03088f10056120c01d896f221100ee013806111e201045938fee806f4e2c2e88ded2896076c5e84027806e0c440158215004e00ec021879f12420d7c62789a508ae0e1416388a30051010e015803b1496009c01b831107be050c10a834b0086041405c8fe9154e270c15581e70322284c1c840438622085473c8ad101f2270c13181e70322284c0d9403b804e00dc021831107be050c015821506160d2c01d8089016602e4568878d01f2001205cc10505c502ce01b8311042a3fa40598aa6807731ec30081af14b1009e01b831107be085401d802701720fb463d862f035e27cc07b91b1154e0386a7a8442817300ac01b8215004e339c01d831107be050c5258911017a284c57b945f0f42111c60984b50a0a159c7d88191196a0782013c0370622050c015821501722444070802724c20da47bc40279496009c99b8f1906d2461a013c2ab1d020e44628802681c300dc01582151222292c01d831107be050c553825d04f21e842238c13096a1d641b4873b0f2e0bf46aa40b9806e00ec0218311042a022405c82631512322c74880f70f1a001205cc0370076010c18883df0056085405990151fd209e43d080b91826024a05cd42302464532059c15f03de322a044c0370086050c47883df062200ac10a8c3f0bfa062c6c2901d202a3fa48888bdd04f2086c39d81e102b21d5c1d6861f221100ee188814300561e7c490835f007626941dc87031aaa2f7461f908c806f2394015821511e600dc47881cb00c605ec48881d701120c1c2fd814901de238c05980bd02162d6c03580e11bee02e43be82a9054a071c77240b983ae00dc478802b011202cc0bd80b911ca072c18380ef00e616b416388ed11d211b4599852b060502e601b88f102f600ac10a8911011217ec0eb8063016623940e58307029223cc07788e3017a042c5ad806b116e01cc47385ad0a0a2ccc46b814d0eb21dd434c80b911dd053601581cb16660c1418388f3042a097417283030d321df41568d6911b9038601582151222292c08d84b524c61414100860f0eb21df4148825c817b292c28485b6816700dc478802b0ade150403980ef1a52072c0eb8089060e052410a817b122217ec18288e511e6238c7a288ad1032147406280e1029a02cc13c938f00a2142405e40b3806e23c40e581d700560224183814901de238c03988e7189e06ec2a088f311ca0a1408580b281df00dc478802b042a05ec48880890bf6075c1838a4b00e613cc077410b806e23c40eb802b01120c1c45b807311ce08540bd89110bf6292c26c84e311c603be9308a5309a6423470540b38afe3d1445987ed0a3614744328b5b0b8216fc0778d3508461fe2044c1d702f600dc47881cb00e62394479802b042a02cc2798d290216269404485410ee2313c0d38c9f05520b940629131115a206428e4089805600dc478821502f6075c05984f30216339c03981eb1222292c0448b610efa4b8430784b4811300ac05984f3006e23c4039817b03ae07ac10a810b19ce0f144d287590a1216b426c8a4b11e628147cc806b1e32022493582b30b4200a425a86d5081a10bc22c410b8056085448880630396180c08581fb059250b2059c03711e201cc0bd81d703d600ac525830500c6072c47288f3042a05e433782f70412339c0ea8289189e16b425884af016637dc970926b0b422d8485a82ad05ca0a3c8988769115e22cc36a887310ca0ccc5d588dd11c635a445b4209805608544888a4b00c6180c1b48c43021612ba0f5c02b042a2444525830500c6072c282817908da00640ea860303f617ac1f3810a83ab0b1c35d81a703aa204c10441d7806e23c4015821502f6244403185f103ae0ea444085050cd60b4a0ebc03711e20854015817b122217c4182807303ae0b5c0cd41d7806e00ac10a817b122217c45258af700e634a417f417b806e23c40e5807300560854004830b03ae17dc5168e2d090205ec09282ff035e163c0f58ada85ff23c40e588f3227e22bc43995130b9d05ee056865d05fd027e04f937115fe05ea0ebc03711e206760318dac813f1804057403f91e2072c3a64037806e09dc01f809f08421bf40ce81d685d310ac66641d784ee2aac37e82fb0056))) (q (ReplayFast.packedGroup 6 0x6b43428439044a007c07f81270052042e1dd83292421041e0218a01041e350c1c192108147350c07c837f1982274c051801f0f7e12c407f875d0e5a0d5207cc4af199a10e4215868e8147350c1bf8cc113a6007c3df8f330e5a1d7204ecd430a0243144d387c11cb612bc2588ff11982274c3968f32808700e45cf803b011206b40d38a4b004e339c4888af70bf21a3405182a5008602f404e81b5095e12c416c8fb1085e49ac03d83c5021632d41e880f9020e16b43e091a2821700e45cf89110bf2009c0218ce7017a00ec0d3809d05b201ec1e28a4b096249ac9708af7095e3ec421780a30d1a02240d6816d1242350c2d68151020f11640938028813b00e45cf8ce7008602f40138a4b15ee13cc280809d00c6037c4d2409d8a0a140427984d900722e7c6738043017a028c48885f914962bdc01d808911e244244ef803680fb01d409e40438072028c1528b9f122217e45258af719ce00ec04481ad034e041462790c5003e23c421a809d0052010c931804f096601f426c8505006e00e44ef9210808700ec01c8b9f034e313c4788a4b15ee339c02140f986920d3c3b0409d80722e7c01d81a7189e23c405182a5020a007c5258af719ce009c012809d00874524021409d9496027493140a3807600e45cf8a4b15ee339c0d38035052e3cac05180db989e4842051c039173e24445258ce7006a00ec0d38af7052e3cac341877d242102260d681a7014e450c87c8029089e3a94920829f1fa500ee01c8b9f007602243a0937d140102266739223055500ee01c8b9f0076022404fcce7006a0aaa044c089007600e45cf8a4b0e82083c500869706ca12bc2848ff11bee070a044c03b0072009c46c85411e92027c00f808903a627846508e9d05460a9c47885770e82083c4e18df702861a5c3ed8e5b152223cc3a5863302cd02265cf8ae90d223e3c502911f0e8217fc01a8c968077022401d809f887210ac349403b807202247a4803a811300e45cf8a4b096212d4282889b0ed100ee01c8b9f1496007c01d92af21aa0cd466084b5096614042bb403b8072007c5bf87410be6327c9084039804e00e414d829d023a339c01d8a4b244600d4488800b15ee027c04480db014605644f0856d02ee1012051c039053a00ec525829b19ce00d44888af7004e047404f808901b6002c91180a302ee050c2bb840d21d21a4a06dc11b096a14143b440a3813e009c01c829d0536339c01d8a4b244600d4005811d0112244457b829101461a4c874801f03a208ec90840a3883a0b7421584b4813f00e414d803b19ce292c57b80350522350c96a9210807700e414d8ce7053a1c5c30084830a5a006c274803b1a863b8404f82cd0df60ca41a6409f8e2e120401d8301090623cc01c852d05363b8407c848f11ca1804673829d018a291c52683fd088a036c6948521103222b49bd403b80720a7438b84830536339c300852d003613a408e8027011233a45268177161205640a6403985ca009c46c803b0072028c38b8601035e297424080ef020e0e3479683fb2432341c21484270daa29040148ee1145e045c65a88f301b6072c694870f0f16222c457880f013e05f446b900711b9041e0518a5d035e1c5c01c8a07020e3b8415e859f2421041e0518a5d140e1c5c24081af0c02002401c803b11ca53d4083810b145e1bfc5268b09029b0d341708328821723c419b88f326f622b411b82ca820f028c52e8a07007253d42478cb5007603bc0d786010012009c0a18177083a33a448b8089059a036c97b834d015a11e2077c1af049629b2051c0390076009c525810b01de339c2ff8299020e13cc18f80890d2e0d941b584171ef23324259913909a6158c51785b30b96028c3b0410781de339c14c828d0bfe042c525803900762394172814d02da26940ac8d2911e61e144568819029e041c2a0876d0d2a0ff428d410782da009c4d28b611bde041c06f414f822e21bc284814e829b03bc67382990bfe042c01c803b11ca009c47881790d2e1b54044831511e6053404788ad103205ec2a085d7242105ee000874b0a36161c47f417991e203bc673810b007200ec1728365082e28bc479814d0f6215040b3c3fd11ca1d2c47f858703fe3c2a0a6c02711e223642808509026903be525803914024abc0a6868d0552059c0778a4b1132009c0b689a50ee202f406f41679402292c957814d0d1a0aa407789a5140a1dc42148f78829b05340ac80ee82c723fc61588fa82b31e7c4d2414d829a292c9578a010216009c0bb80ef1f2e313c0ac80290242377c97089e116c20a3c349415983d23f745038692829b292c95785f91132042c01c802701120c5497b812383964842085c10b1a8623c4770803919ce17fc20b82990d2a07b419491088217350c077ca4b00722264908409d9496013c04b8509199e02f2027c4f3167100e61078ce7009e0ae496a8a5d00724522027c03b11ca018c47882e5004e013c39f8a4b0902027452e82ad1f1e0b0c27a86d51482022408b831511e61e0c456889d103202cc5368f2d03f20ff421380db066e146c2a2938a81b714042f340b391e21a6465086b5087210cc3b5874719de334c0c285e6809f083c67380270e2e39cc5f2914924c6048402780890166069c1478f2a81671ac434990e91f1d02264f98ee8809f1a343588f8f085610a425a403b804e) (q (ReplayFast.packedGroup 6 0x3dc39f803b004e008c6508e9d086e1f1437c8067096e08cc0c980ae80cf141428480ba804700e40058a4b18f60b040d782230086006c19b848311ca18bc07b8005004a031407784850e861cfc0138f2d03f20ff429088571032212c42f802309b21414284849f0eb21d541e082391fca192c1b886bf0769008e01c800b149618bc2418f2d18f603dc002802505ba1cfc07780230076009c25b822f04661d8c057863b0329010e01c800b149618bc2418c7b01ee001408980ef023e14040b685e70bd21f040148f8f0866109c79640298c5e31ec07b80e08017006c01d80390e2e00a40218a0111324abc00580352446019c34489f322020a8c03e808502da43145bf9210810b0214044856d242102265028576810b23cc01388d900c62dfc1c38a990f8a1424588407d80761c5c014804300ce27cc47992af006a226400d802711b202f425a811b0a0214141c7801d00fa018c1c38a9880fb1c5c02180bd005200d4957811b0a0a006c911803b00ce27cc28084b506ee23cc01385f92202226436a88d92422350c0478aa3115e537c477883911ce238c5ef88de808700a401c8ce70bfe0a7c021869506ca01f47a48df480fb00a4673829f0bfe010c34a836508220ff438b8089041e031404281c111ca006c01d86d50a8215dc0ac88f31a52147c02dcf810f01010e0148ce7053e083c01c80431e920272021cce7041e00a402184b5095e03d438f404399ce0dfc1bd83830086278402d4043807619fc34c8029053e083c00d86d50072009c46c80191d0a010c06985010a1227cc88088f31a521b4c6a18781115e22c4407884b17c21f8c09d870907d623ba014c03b0072009c07d8ce7041e00a434082a703a6092c503807d06fe0e0c00f8cdf0da60404391872108ea12c203ec4b5095e040438f4029807200ec07d8ce70e2e01f405180ab096612d404f85010a1200a204fc09f134902ae1bf80db003d00a628284d90112239400d8337004e17fc04a8ce7041e00ec36a80390a82129c2bb834b1422104497d8225072e11541e386f911e600a40948781115e22cc4258865192a17044c040a38e2e00e401d80fb011201f4673820f0bfe3fc42848085014602ac0d3801f06fe284490840ab8bfe0a9c34a8a5906ca12ba044c08913d9028e4d287cd013f1dc462781a7054d02166738073041e48a203ec039007603ec673820f00fa0404081877d249500a619b86d511b223cc2d6812700521bec3c08aa31bda19545e8407d807200ec07d807d06ca1a2c7a484b480fb00e401d80fb19ce083c00d80850a0a01f40ac85730dfe0f1c6a9921080fb006c0138039007603ec2ff80850a12025428087170d2a02244728ce705264bec10788d90b5a027c3be84b5070623c4479850909b21b546f6807d16b5027e25380ff044a049c5244085807200ec07d801909621104627805b9906339a00dc03b0072009c24087170146027c00d800b01f5006e24084f31992006400d85ff06f60e0c1b2836307624bec26984cf0bb2016c8ab848d010a115c2d9409f8146120438b803b0072027c00f804f0156037c07dca01173a4aba06fc4810e2e028c04f801f009e00ec36a8ce70bfe0dfc208820f044a0c8450892fb1fe20e5c1d783bd00520214529857b08c223cc3c088af164e0f62055c03519ce17fc208936e813f028c240871709e600e40d380ab095e304c04f80db8e8228041b292bc815700e424084f30146036c16381a7003a009c06f8e810e82280495e89ed0e520dac2bb84d3099e122c05585cb0ec1037e01c848109e6028c06d82c705820a5457b921081b7069c15182a70e82280495e89ed06d6230a051c48109e600ec01c867d0d02329c73982a7008602764f08e9d2421010e00c8f49034500ee01c8027173e292c01d81a700861d041078a01013a13cc051808b003e33241bd838306c60ec402d80db06b9022e21c808a81471a3c4e984111992007a04ec03b00862804107874100722e7c0d3809d13a6284406f409d8076010c14f829314021d0401c8b9f011206b45258027014600a40858363013a05b449083b713c216b425a810701f60254093409d808628040858363007606b40518029013a0a7c107874100722e7c04481a71496009c08e84b5095e14042828509078e02547f8833b024e006c2d683e30f2e045c369411d808628040858363007606b40518029053e083c3a08039173e02240d38a4b004e431421c80f9003e141428480ff078e025409385ad07c61e5c9d281178eaa0aea085c03b0d0a010c5008d5301bf00ec02182931402083c01c8027242205b44d283b701be041e28487cc814700ec342809d00860a7c1498a0100722e7c04488e51496009c05181cb02da24841db86b9039216b4479810716e611641bd847e820f0e5c1b183bb095e221426c88af1096325447140a380761a140218a01041e028c660810a81471aac908409d8076010c14f82931402083c3a08039173e02240d681a71496009c6a183d1013a16b40518509012a041c2558ff101f6049c01484170d1e042e0858224820f009c021874100722e7c525803b034e02245008293041e02740518509012a0f442d6829f035a041c25a81170d1e104420b801f297200a208bc039173e292c08384b5004e010c3a0803b034e02245008293041e02740518509012a0f442d68d43053e) (ReplayFast.packedGroup 6 0x1c471802711b200fc478800b04ce006c01388d9000a00fc478806111ca000c003807305e2072c89888ad10321dfc69488ef03be15044588be10292013c07189ab024a29f2027c06311ae1a64002806111ca001c001802711b20bc40e59131116a1f544568819115e21cc40788ef0efe34a40a4854b03be06042a082ef0efa0ab4195832d182a1c542de8125084900fe9148327004e2364178804f115e00fc0158005072601bc00385c911c50146384895e807f0c9c01388d905e200fc027c7490efe000c0138007000a3bb43c1921d0a9e47741098336807f1d9c01388d905e21dfc0018007000a22bc407874b0002013c01f809b04d6372ca1a898528a6038a027c77f28a21c44484403f8056009c46c82f10efe000c002803f01c605ac8ee86e10142233201fc9ab00de233a008c05f0b2a29c2003c00711d21e6c008401b800623aa008c01b11ba016c0278007000a052400d805111e2018c473806111ca000c01f802b004e236400888f30afe23bc46b88ed1fc2540c298869b143a0b42008c007000a014400888f080b7001c4744051800e4852027c007006b4854039401b90ee001c0018005006a1d9c030806325420afc3da8dbf0ee6323c0398141189e0c7c62e848107c2071c00d85eb043e11ea01ac007245d006e2408003004e083c5008b4b09a60ebc1b18c42801300140a488f111e601fc9c540078056001424084f3003600242fa8383199200d40378d870cd6199c00a800700ee01843858a9f191e1e7c3ab862311e6013c060831f106d013e0018027000a235c00488d90132389441b806b05ca3bb4457880f2216237201ac4f3003612041c184b3199217d47398ff080371204810801a805313cc2408c308037006c50084f309020014014926b096200d400c81050f4500d6240802924d6013c00f8f03090200a4935804f003e00d427984b327ce2804013827509e62a5c0748283134e202a01ac02927ce120493584f3096212cc027801b1402000c00280270162015c4fb8247079e0cfc14140298036280427984810006009c52984d324c6114c93292e100a20f0c4fc83890cd60ea48c2802900820fda014cddb069615dc045845e803713cc2408003003600d499b83db1289006e24090208007016c0018699003617c4015865d004e02b4445838307e617c410b81fd03b2063a00dc01b00061a64002839311e201cc0e580610efa1ddc0a488e50a821e7c47388f30afe1e04012c8ad1032077a00dc0050006006c1c988f1039602d4477401b80061a6402d802b0be202b432e888b0c3e0e2c1c181b7039e05d488f8a05042e02e460940038006197401580ad0be2016c01383a7149612044a7818909fe0e2c24e875d0ec6006c88f833f1f59006e001865d0056016c1d385f1015a12044a784ff093a1d741c580270802121452582170e86009400d8085000a00a43cf91f1075a087a014c18d140a1f12012c05b0056120c1d3401b8056000c32e805b004e01e40148593070628042cb802b0006197402d802700f200a42c98383039623c400d80ad002a17c404281fd03b210040c78493042e29443918d57078200940bb808d01020f2407980fd054d0206013813511b101e60e588f100061d2c0f9402993b6275a00dc7ad0035000e02d8123010a016c0158005004e23640a48081011e018447280970f3e1b7c01488e711c62ccc46f808909c223bc2328887111a223c18b884b10ca1f542a0854713ca0e6425e84bb0b0a17143bc8775040201e41cb839d055a0b2416394f1044a07ec0ae8de7017a09940a9800310021fac09c81f705da0caa04bc005011e01840408149010a016c015802711b223cc694878111622f8404480ed0cca0a0446e82f101c602da040c08111ca0014030808f80b64842040c05b01021a7c908408991ce2ccc0d5408180b64844015848100b6009c044808101d9022647980050292021459988e70afe0be43c0408580e648a402dc02b000a018c478805b010a1a641c985f10cba02fa042c02711b2016c0a188f3000a00ac4df89ff0292237417880e311d9016e03188f10056083c002805b06260ae413e88f30a6a09b40a485e111ca239c03fc57f046e356a03ec6990726197449b405b80c623c4013802b0372083c02d83610f8a239c03e88e50906029c0cf85e11b0a0f3c45385fb012e2bd203ec06300b623c4013836111e600142bf90fd046e22b202dc027005606e4009806311e2083c02088e511ce01fc02d802700fa236203fc8e700c6006c02088e511e2009c01581b911b202b427b807d866e08dc4248067916e2794471405b858a4074453803a80870cdc6828980807713cc240804f09660e3c1b183b0807316fc2e0846500fd00a62bd833c80470f4c1418fd68037198437787a7254e27548a7400b80c6235a002c02b004e00e401d86d50036002c24188e5149631ec31780f7018a010c0028d4302b227844798e2d1e5a023c1fe8e031159001602180390016292c317848318f603dc062811f11ca006c01d88f1000a00a4a35805b00463cb202dce9d2211008e47983370daa0ff402d8520800b010c00d83370016120c4728039149618bc63d80f7000a044c06282ad023e06bc01d86d5004e088c7c780230f3223cc3c088ad113a2064059840b0a41008e01c800b149631ec7c781af0446010c241862f01de)))) (q (q (ReplayFast.packedGroup 6 0x13cc0e584f70d8a25bc01d8549077a499204bc0870396025c477409f872a018204bc0970055027604f88090071025e02580870396000c2798481010613dc04b809d0bf211a43a285490c7a137204bc00311b6021c04b879f11e6012c0e5808309ee009c03088e50afe027c4418a7f16a6237204fcb33016a2ec204bc04b010e072c001808309ee12042798a95157e229401d404b8096238a043c04b11c622ac04f9029012e006c13994af152e021c3e2409fa052025c028804111ca237404cd4ed005623c4013854511b2000c46d8001162e000c46d8827104a203c40c8b5d1b1e146a028c01b0f8a0f3c015404b80560264025809f008223cc00d84830006020c01381110972236c05085f908d21b143a288d918c23d7c45788b3101e21941a180a70a82156c5c887c50dbe0142053c41b090637f406c40a18036010447980270006018435281490f8a0f7436f88b116662f845d88cee8097027c02088f30006020c25c801b11b6012c02a865d029201841ee87c5115e52bc40780a111b1019e4258066814353b40b0409f8006027c041c0830371027e01381bd0972028404f8da911b1028e32e85f1126a0b543a284511ebe08ac1c18b2e813f12e404f80a1841a09244cc85f11221027e47280271e12214440a800311b62364a768b5d11b9027624084f30bf211348cd40998396025e1b088f0811f006c0e5801109f61bb2046c20d1676060c7cc408994c20c6420440858d4601bc29481a481030bdc284801b00061f9402e8631002a42ac86d83a480ef006c03b88e680f31e7c023407791d6238c03b8079010223bc45c81cb2491020602088e5026e0844270896a80f3259c0e5807080ef010447288df0afa1384232915b0461018e01580630f3e492a031c011152a0f3c179866e80b7004447788dd04e6005400d8b1d11d6000c46d88df116e1194276813700b623cc36d8bd5116621942e2857b021a01241f28a9680b7005400d8b1d04e6004401f91cd090213cc54b866f13362fe201fc2730f3e2a543b094af14aa097c26186a0802300d40e588f1238e13cc39e866700361d2c00888d915be235a01ac1cb245d009e473801b80e61d24470801b004d00a600188db11b236ac6ae402780e648a401388dd006a00a4037814311e612e400188db05d6140446f88b709ca00fc3b18adf04ca23642398075101e121c45788e506fa120c2f987fb126500fe0a188f30cba1b742754027806a00a4012802711ca016c4714027806a009c01f88e2804f23bc01a85010006236c0a188f311b244b43fd8979037601bca76807311ba0ad4175802911c622dc4118027065a0cac0a488ed025604c40fb869d0c521c4202dc5010dba1d8ca3d838b0aa203ac7278483068e163470b80d502fd00fe2408501041a2b7c1398e750e8900a601a8501054201ca013c01b0902050c47984f906ce0d1c2f980250ff625e400e892d004e24cc44988d90cba31a403d80c70eae09ba013c4812981009691480728037084c01a4011839608fc008826529da2a5c08a91d08023072c47888f3047e1d2c008811511ad00460018823116e23740e588f10006236c82b88e6801708fc00588e3000f30f4003400b91c6237c00884f300161eac60583e101ca492a005c011029213cc0a1800311b608fc005879f0b4e2a5446e88ed11ce544c477866f04ca0b9c00d856f189e0b5454f88d70eee073c1ea802900d628a41218403073e20445f0812e803713cc24084b11ef2193403d400b8022050c02088e511ba239c478854511e2052400188db11da544c47784650015004627981cb0e7a48ba005c69d06b50026001879f028d001e001848109e6001c2f98329065e407466484b30c46056c3de88bd1429001e2798481000a19bc2d38a9701e200ec14193eb229100160a1800316121e9c3748261207a11243cb848109e630bc0f481e30ed21ce46648ca08007001400188f0800b002c0048007000a072c0308dbf298a1dcc0a488e50a8223cc69482e5004a1e2a001c74b0005002623380038006002c06e88d68007002400588d7039623c40038003000a0c4c8058a670ca219b47f7400b80162372004c00b11ba00140a480070006009c46c801111e60024030806311ca23fc48192071e8a24f445788b910962792004c011003600ac13e803f0ec6009c001800711e20cdc00280110ca223bc0a488f3227e22bc47188e7007e09f44588be11096236413d801300b622041c980090d96174438c88e5001a138c6378d1c80b7001400380030cde015c275403f91e21d2400880070006001401f93cb271637b428284da807f1364478874900220d6401f88e109060eaa01fc005000e000c478833711e644fc45988650e92009c4be811509d5006e4788749000e000c002890d11fa0d149034011800e000c00287ab0602357a005c00b0c0a48bc00586050339002e00188eb0056002c479814300822394003801b039644d447883370022260c4ce8961046e2124688401180360c9c00588f300561cf428487a70cce1d7c953800702860d4c89a8005004e03241418d550f26083c008838519462dfc2fb81710586346200dc00711c6002c479804111ca050c015801b11e223a40038337004e23644738545045a23bc615803e809f14143358108807f001c00188df116e19ac101401b8f3e1c2c474400b8056) (q (ReplayFast.packedGroup 6 0x3e007879f000d00a647184e10075003e00282f70672003400182450eba1364003824d178e1c0c53290ef001e0fc42a08011801a0524013809d11dd003e2f88a1b1b0d00360e58007a4960016002827f001a489c003802a801b001413f8033001a38d401581a500b900360198027000e003c4728ce1000e473446f8033000e003c472800511de009c014800d17361e7c479820b11c100360038033001e006c4778059004e239402288e2800f001400d804c800b006c0138007005a23c401c8011001a001402088e50a8a0cdc028400d805a23c401c800503ca00cc0038041003600443d38abf09b200da002c02d11e2006c01980070072004419b8005000623cc006929100a623ac10688af10e623b401f8adf09b2238c8f184c0807f194433391f6807300b44788749004e006c00188db11c200e447987c5007e13cc54a8abf04ca236446e8823162d00fe00d802d00721f14019800311e21d2400388e1001a09cc10680a5295e15a41f24039806623ac01688f1008223940198749000e238401c8027000e00cc01f805b11c500fe01688f1000e12e4040403b89c6230201cc8f1004e010447285450036000c46d88d9001612e408881cd18562702016c007000a00cc01688d90072002425c88eb001600aa01cc003005a001403088e5000e00cc0e58149004e23cc477857f11ba00e40258a4f00f6217445b88df0a822e82016c03311d6009c002806111ca00b43cf88f30afe001c01981cb2a26000c46d8db9115e21cc02d8462805b00b41068273000e00cc0e594af0cde39d449a8744805b00140e5814900c2001c019801b00762afc288803f005900ee0e5879f005b00e44794007819a001c014c03311d5001e01488e50ba6001a014c0050066006c00180410092018447988f10d9e0e4c13980d111da1b840714007800e23842828abf15be19443368a87000a052413985130066009c00d800311e615fc24888af10e618b4315817d072e29847f48c5b024216cc89c80930119001e00294ed11ba238447488ed006a23bc917869b000a052446c800311b60b9c019800101c6001c7cd88f3209a21f40048397101e0f5c5314007800a21c443d88ed11de50a447440058056011c0198003000a14140098007009e00a41398abf15be00ec046866d0e7e06840ab815f030e49cc5b2805f13fa00b4553809325ee1e7c1ff4029808e001c033804729da001c019801b0006072c49f879f11e60344014913080cf009c00d88f1066e003402088e50a8a0146028885703bd014646c8067004d003600d806c800f0014240800d007600d4003403b800a0034019945e801b14143358764800f011c0028505000e3d7c63b83af0516298a003c0050a0a120467582710036339c8a484b31676001c01d834b1466010400680508077000c86c8f2a800f000c0238005002614140198027003624fc2ad879f0eae239447982270afe23ac1cb8491115e23bc4748873103d00160238033000a072c003848103e233ac337945f00762a5c9f59264800f001449f879f008e00cc00d800700db0cdc025400783960834003893515ed001e139866f28be02343b1849f0342055c939400580da011c0198003000e0214002827303ca517c046808902ae0fe2042c8f10082239401988eb11c6020600d833711be009c034c545185623ba003c06d000e00cc479801b066e000c023804b00d22afc24884d904a901b60038003008e00cc00d84f3079e2afc008866f11ba015404c88e4800f006c00387c50022001c00d87c500d3006c19b80330006011c013804b06ea239420788f10066006c19b805304aa1364a2e8762809723cc00194ed009500a65c5802880a723cc001801b04ca09cc0088337009700a45c58cf6800f23c40238033004e006c00188db008223943d3804b04e6001c0e689c111c60cdc28184e1040e2182025c7a70066006c025805309e601a2029c7630cde010400180530be605c430c94c914960ba425740698082011c01984d90eaa01a402985f302e205cc30e82410c8101a6478801b006d012e4788041008e00cc00d804b09b213cc3aa83a1006d012e3d38041008e00cc00d800300960cec02f806916ca08d400387410e863d7c04a80e700da330407c406d8b2227ca034c05f0082000c334822905be339c7c581c5071a4992025c4fd047208f43a18068808f006c13f804b008e1f946f3879f00ba0052034c6691379017602e850904fe24ec00d87e50006141c1f78e990472436c25b4047809647343cf80470066072c89e405992ea34b44ac404b809601bc015404b84fe00cc00d8003009601a41ba806d010a0164a2f821d13c21cfc7758aad28de3fa2036c081005501a613f806900da489c08a802a80db00cc00d87c5227901a6019806c8097006c13f80331736023c03687c48067009c00180870396012c01986d5029217e403480970cba09fc5cd808304321e7c04f80d111e623942bf8cf7115a1ffc05090d500b3006402c86c28143000c46d8197080240041439175055a392a04bc087009600cc36a81cb029217e471181f1014230da034c6d5039605242fc8e230006107c0348649077e3d7c639842d06d900ce02580870396006c04b865d0be240a426e813f014600cc3734039804e23942bf83790036000c46d8781116621944708543049e00e424b40a18902) (ReplayFast.packedGroup 6 0x23bc3138005000200ac4ff827d008223943d590031816004c54a88c91bc623c419b85451855006e0028001005609f400d80230f563792011c01b0136189c0078005000200ac4ff827d000e0f2c4798021004623c44718a970cde23bc473800d0a6626b2011c00f000a000401589ff04fa001c1e5800311b6350c3da87d90296008c54a865103ea23644c4898105ea119491b40218af623cc0028001005627fc13e8003066e2a5c1f2810c80370014000802b13fe001c25c84e500360cdc0078005000200ac4ff88f3000e2f4c01089a280470014000802b13fe0192010c8f3001e001c37988ee803712e4313800f000a000401589ff000e0104472801311e20cdc0348017800a000401589ff11cd004e000800506120c6a008c07510a5003e0028001201600d2000c0010055002e02188c8800336b400280010f6a492a000c0070796000400280a90cba0a041e7883d09b23f5c132881711b217c40fe817d0016003c00980110e9615ec69483a311e1004e00383cb00020014054865d05020f3c41e84d91fae099440b88d9000617c40fe817d001e236c81688f301ca4922008c0050006236c407874b115e23c40e58d4301ca05245c388f2801f23fc51c88b9261a2df2005c0050002197440b800707960f3c2f881fd02fa23647eb82650152000c46d804111e60bd48168337101e47ea000c001000a035c92540018ba62384007800707960014008800111e61eac80180292496072c6a1825b0292236447780130016195c0888d6480270004479800524960394483874f13510006008800f000e000c46d800111b20bd400988f10e9623fc58089068027000c46d800111b20bd4008877f000e0f2c00281cb1a8606a40a4859d1545000600280131a86072c472800f0afe44fc4588be1115a206453b865102921ed4003800111de146c5b185411005004e0028277002223c400984212421004e007800726564bd43799294802300142798013255223c4995800f00260044479800509e64aa4478926d11ca23bc36d807e8027001400981a92495004e007801111e62364472857f09e6001c1e58c4318d201ac925800311b60bd400281cb1a862a0c0a4826529c21e2a008c4f30972001c1e580050f56400c23b83cf1886236403d812d0016039447b40078056001c46f801111c6001429285050026033c4ff8345245d004e2828013000a0d5c9174013800a0ea410240118a0a001460587ab13f236b2006c4f30902001413e85ef00be2a5c4cd87bd00ad001e0028007001a257c03989ff007900360028505001a09f4007c02511cd003600288670ec22a0c3e0938a800f0014003827711be141443392a9245d00264cc8a4b17f5001e0028007035223c43a58489000a06a49e4922e800f23642dc84b9000a000c46d88df0a0a002406b8d430f6a2a0c36f8265001a0b9417a8006801b239446c81b1116d002600984b90012013c9174009800a02b451a8ad2800f21e44794005801e237400288d700561d2c4788009000e2392004c00d0036000c02a8060800f000c46d82af000a001c46c950500120004479801101a2009c2bf8bef0e5e14c468f88af115a22d401788e30196212c3ff88190faa0a1c28d87dd03ba05542de82ef004100260158011000e003400280270036010447288ef0012003c05680230f3e23c419b8545046e217c46f8ec12529002647580052496189c0028dad0022001c03c8008802300ac46e800311b6001c46c8017002212e4313800b11e60b9c24084f3000a0034a8288d7151a1ffc4778d9b0e4e237c4578c01101e0e7c1cd810e802f23ac01b800f090213cc0088007000a006c41e865d0be232740a283bd0e9623c40748b0708d600542568c4f0ade1db40b78a08802300ac00884fb000e0034002801b002e2a5c2d3828304a2484200bc0110056001c002866b24221e7c54a80170505004600280110cd636b2008c01b000a004400683cf0f8a0ac46d64011800a5242003c5d311c2001c0168011139a0962008c01111d500b600888eb000a492c003800d0432004c19284f3000a00b4019814911ae009c47988e50afe237447980270006236c3fb8d6716a500ce24084f30bf2284c12983bd089a095c269402d801a001400d800300c21adc57e80551c8500460038005005a0f2c013801b0006236c00a803311e600ac08c80110db6237417588d717aa359c35e4033805a0f2c3138007000a018a016c8e1000a00b4908800d000e001400d82d7002617b4038402d800e001400783a911bd004600688ee800f00ac00380111a9200b402088e50f3e00cc4754037800a235a019c02711e2151400d8337001a23bc00292110e9640c40b1402d800e004400688ef004e006c479800f206223ac46f88e3066e1b6c134401191ba001446b802711c604440028013000e004403b804f1b59004600680270006236c4798db91ace1fda003c007001e197417b88e311e623740138111000a000c46d8e1f116a1f543fb88d6801f00146d64007800a001c36f80ad13b1001e002800f0cba001c4ec8d48800f003c32e800d000a006c00180110e7e1d0c525863703421d5c00383410dee313c0b481c522510046007865d0082006c00180110bf2159c37c8a1302ca185c18e879f0eaa390c07c4011804e00a400680050036000c003879f0682150447181110021))) (q (q (ReplayFast.packedGroup 4 0xa4002804111e609f446d88d905ea007c474865d1f1a0adc1cb88e3002222da00fc01300560014000827d0be21f0a00ec0010056000c00980830266001200cc00501ae4d72009c01311d500360078005000200ac13e800707962a5c0108019001a19ba00cc013001e00844da8005000200ac4ff899f09e6033c4788c0b11e609f454b86510902006c003800311ca151449789b30032007c8c982db119a022c6ca885d14fe1d1c97c89a91336188c0b8843a803300840028001005613cc067827d152e120400789ff000e0f2c00e801906963e9c03d847d0cdd007e0108005000200ac007800704fa2a5c24083cb003e09bc337401f800a000401584f3019e23c400980211826017c00f838b164900860028001005613cc13e8a970902000c0418e29080e1344048401b80560014000827d000615ec00b801b09e6120454b9139181623cc2bf88e509a20f9200dc005000200ac4ff8336802b00ac00080050f6a0b3c16a877880270014000802b13fe001c1e5801b0026378c55e88e3116e005406140138036004c479800f11de0014000802b13fe001c01088e513921bcc46440218c4e006c009802111e6003c4778005000200ac4ff800700461ed45e984e1119201bc9c54023802623cc00788ef000a00040038abd09b22d1a009c007001e) (ReplayFast.packedGroup 3 0xbd43c288b310ca23c400488e50026020c0068007079626044c480290f7500560158011002617e40008003010600341fa401180220054000802b0006004c041800d000e0f2c00b8029001e052400488e500362ccc00c88f10d4a15141984019800200ac00289ff0062280a008c017001e052400488e5000a1ed43d5801111e1005600b800f0292002447280010026001400a865d11e20c6c008c07f11e50026000802b000a27fc473800f11de001406b88f1008200ac00383cb11e6000400180130106003400780190022083400e89eb0292007c03e800913062ccc44440118032001c000802b0006004c041800d0796)) (q (ReplayFast.packedGroup 2 0x4015800f0026004400188f30f5651ac0df82208007005446c80050056000400180130106003400d89ff000e236c17a8785115e212c0058017002a23640078005005600446a1801b0006236c17a878511662194478800911ca001c2a28a78802f005446c800f000a00ac0088d43000227fc00d800311b6) (ReplayFast.packedGroup 0 0x280070796)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835613 : (runProg 6 (evenMask 217) (s1835613,get4 s1835613 0) p1835613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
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
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h20 h58 h60 h64 h84 h122 h123 h125
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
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
  have u2 := (R (R Z3905 u20 20) u84 84)
  have u66 := (R (R Z3906 u20 20) u84 84)
  have u3 := (R (R Z3945 u20 20) u84 84)
  have u67 := (R (R Z3946 u20 20) u84 84)
  have u8 := (R (R Z3981 u20 20) u84 84)
  have u72 := (R (R Z3982 u20 20) u84 84)
  have u124 := (R (R (R Z4045 u20 20) u60 60) u84 84)
  have good : Claims4 f s1835613 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3471,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1198,Z1863,(R u121 Z2532 121)⟩,⟨⟨Z504,Z3823,Z504,Z504⟩,(R u124 Z1420 124),(R u121 Z2093 121),Z2730⟩,⟨⟨(R u70 Z676 70),Z4054,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1564,(R u124 Z2261 124),Z2847⟩,⟨⟨Z913,Z4124,Z913,Z913⟩,Z1725,Z2387,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3603,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1269,Z1905,(R Z2591 u122 122)⟩,⟨⟨Z553,Z3876,Z553,Z553⟩,Z1475,Z2148,Z2757⟩,⟨⟨(R u71 Z729 71),Z4071,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1584,(R (R Z2302 u41 41) u61 61),Z2886⟩,⟨⟨Z1034,Z4142,Z1034,Z1034⟩,Z1754,Z2420,Z3292⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3689,(R u65 Z411 65),(R u65 Z411 65)⟩,(R (R Z1344 u25 25) u59 59),(R u7 Z1971 7),Z2633⟩,⟨⟨Z578,Z4020,Z578,Z578⟩,Z1512,(R Z2195 u59 59),Z2792⟩,⟨⟨Z775,Z4089,Z775,Z775⟩,Z1621,Z2329,(R u121 Z2943 121)⟩,⟨⟨(R u70 Z1086 70),Z4163,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1794 u67 67),(R Z2458 u64 64),(R u124 Z3309 124)⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3760,(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1373 u123 123),Z2023,(R u124 Z2678 124)⟩,⟨⟨Z622,(R (R Z4037 u20 20) u84 84),Z622,Z622⟩,Z1532,Z2228,Z2817⟩,⟨⟨(R u65 Z832 65),Z4106,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u1 Z1653 1),Z2365,(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨(R u71 Z1142 71),Z1830,Z2477,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3546,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1214 u72 72) u84 84),Z1879,Z2568⟩,⟨⟨Z512,Z3829,Z512,Z512⟩,(R (R Z1451 u25 25) u61 61),(R u121 Z2102 121),Z2739⟩,⟨⟨Z686,Z4058,Z686,Z686⟩,Z1569,(R u124 Z2265 124),Z2854⟩,⟨⟨Z937,Z4128,Z937,Z937⟩,Z1733,Z2395,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3617,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1301,(R u70 Z1938 70),Z2613⟩,⟨⟨Z561,Z3880,Z561,Z561⟩,(R Z1479 u125 125),Z2156,Z2766⟩,⟨⟨Z739,Z4076,Z739,Z739⟩,Z1595,Z2307,Z2892⟩,⟨⟨Z1041,Z4147,Z1041,Z1041⟩,(R Z1768 u3 3),Z2425,(R u124 Z3296 124)⟩⟩,⟨⟨⟨Z434,Z3718,Z434,Z434⟩,Z1350,(R u71 Z1993 71),(R Z2642 u123 123)⟩,⟨⟨Z590,Z4024,Z590,Z590⟩,Z1517,Z2207,Z2797⟩,⟨⟨(R Z786 u72 72),Z4093,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1625,Z2335,(R u58 (R u57 Z2952 57) 58)⟩,⟨(R u70 Z1095 70),(R Z1798 u67 67),Z2462,Z3318⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3764,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1378,Z2039,Z2685⟩,⟨⟨(R Z630 u69 69),(R (R Z4041 u20 20) u84 84),(R Z630 u69 69),(R Z630 u69 69)⟩,Z1537,Z2236,Z2834⟩,⟨⟨Z840,Z4111,Z840,Z840⟩,(R u65 Z1676 65),Z2369,(R u58 Z3176 58)⟩,⟨(R u71 Z1150 71),Z1836,Z2484,Z3384⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),Z3577,(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20)⟩,(R u121 Z1251 121),Z1884,Z2574⟩,⟨⟨(R Z521 u67 67),Z3845,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1457,(R u121 Z2109 121),(R Z2748 u125 125)⟩,⟨⟨Z709,Z4063,Z709,Z709⟩,Z1573,Z2271,Z2858⟩,⟨⟨(R (R Z947 u67 67) u84 84),Z4133,(R (R Z947 u67 67) u84 84),(R (R Z947 u67 67) u84 84)⟩,(R Z1743 u66 66),Z2411,Z3247⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),Z3642,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1309,(R u70 Z1946 70),(R Z2619 u59 59)⟩,⟨⟨Z566,Z3884,Z566,Z566⟩,Z1483,(R Z2166 u122 122),Z2783⟩,⟨⟨Z751,Z4080,Z751,Z751⟩,(R Z1613 u64 64),Z2315,Z2903⟩,⟨⟨(R Z1051 u69 69),Z4152,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1775,Z2431,(R u124 Z3301 124)⟩⟩,⟨⟨⟨Z451,Z3724,Z451,Z451⟩,Z1356,(R u71 Z2000 71),Z2647⟩,⟨⟨Z607,Z4028,Z607,Z607⟩,Z1522,(R Z2219 u123 123),Z2803⟩,⟨⟨(R Z791 u72 72),Z4097,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1630,Z2356,(R u58 (R u57 Z2956 57) 58)⟩,⟨(R u70 Z1102 70),Z1803,Z2467,Z3333⟩⟩,⟨⟨⟨Z480,Z3786,Z480,Z480⟩,Z1404,Z2049,Z2700⟩,⟨⟨(R u6 Z648 6),(R (R Z4046 u20 20) u84 84),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1541,Z2251,Z2838⟩,⟨⟨Z880,Z4115,Z880,Z880⟩,(R u65 Z1684 65),Z2376,Z3200⟩,⟨(R u71 Z1156 71),Z1846,(R u121 Z2516 121),Z3415⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3591,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u121 Z1258 121),Z1892,Z2583⟩,⟨⟨(R Z526 u67 67),Z3868,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1465,(R Z2139 u41 41),Z2753⟩,⟨⟨(R u71 Z721 71),Z4067,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1579,Z2291,(R Z2880 u64 64)⟩,⟨⟨Z1013,Z4138,Z1013,Z1013⟩,Z1748,Z2415,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3654,(R u65 Z403 65),(R u65 Z403 65)⟩,(R Z1319 u122 122),(R u70 Z1951 70),Z2626⟩,⟨⟨Z574,Z4016,Z574,Z574⟩,Z1508,Z2170,Z2787⟩,⟨⟨(R Z760 u8 8),Z4084,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1617,(R Z2325 u125 125),Z2909⟩,⟨⟨(R Z1056 u69 69),Z4157,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1783,Z2435,Z3305⟩⟩,⟨⟨⟨Z459,Z3739,Z459,Z459⟩,Z1365,Z2005,Z2659⟩,⟨⟨Z613,(R (R Z4033 u20 20) u84 84),Z613,Z613⟩,Z1528,Z2223,Z2808⟩,⟨⟨(R u65 Z824 65),Z4102,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1636,Z2360,(R u124 Z3097 124)⟩,⟨(R u7 Z1116 7),Z1826,Z2471,Z3351⟩⟩,⟨⟨⟨Z490,Z3801,Z490,Z490⟩,(R u124 Z1411 124),(R Z2060 u72 72),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u70 Z668 70),Z4050,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1550,(R u124 Z2255 124),Z2843⟩,⟨⟨(R (R Z895 u66 66) u84 84),Z4119,(R (R Z895 u66 66) u84 84),(R (R Z895 u66 66) u84 84)⟩,Z1707,Z2381,(R (R Z3207 u122 122) u125 125)⟩,⟨Z1178,Z1850,(R u121 Z2525 121),Z3441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3472,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1204,Z1866,Z2537⟩,⟨⟨Z506,Z3826,Z506,Z506⟩,(R Z1422 u84 84),(R u121 Z2096 121),Z2733⟩,⟨⟨(R u70 Z677 70),Z4055,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1565,Z2262,Z2849⟩,⟨⟨Z916,Z4125,Z916,Z916⟩,Z1727,Z2388,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3614,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1297,(R u6 Z1909 6),(R Z2592 u122 122)⟩,⟨⟨Z556,Z3877,Z556,Z556⟩,(R Z1476 u125 125),Z2150,Z2758⟩,⟨⟨(R u71 Z730 71),Z4072,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1585,Z2303,Z2887⟩,⟨⟨Z1035,Z4143,Z1035,Z1035⟩,Z1757,Z2421,Z3293⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3690,(R u65 Z412 65),(R u65 Z412 65)⟩,(R (R Z1345 u25 25) u59 59),(R u7 Z1973 7),Z2636⟩,⟨⟨Z579,Z4021,Z579,Z579⟩,Z1513,Z2200,Z2793⟩,⟨⟨Z778,Z4090,Z778,Z778⟩,Z1622,Z2330,(R u121 Z2944 121)⟩,⟨⟨(R u70 Z1089 70),Z4164,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1795 u67 67),(R Z2459 u64 64),Z3310⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3761,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1374 u123 123),Z2025,Z2679⟩,⟨⟨Z625,(R (R Z4038 u20 20) u84 84),Z625,Z625⟩,Z1533,Z2230,Z2819⟩,⟨⟨(R u65 Z834 65),Z4107,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u65 Z1670 65),Z2366,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨(R u71 Z1144 71),Z1831,Z2478,Z3376⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3572,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R (R Z1215 u72 72) u84 84),Z1880,Z2570⟩,⟨⟨Z513,Z3830,Z513,Z513⟩,(R (R Z1454 u25 25) u61 61),(R u121 Z2104 121),Z2742⟩,⟨⟨(R u7 Z688 7),Z4059,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1570,(R u124 Z2266 124),Z2855⟩,⟨⟨Z939,Z4130,Z939,Z939⟩,Z1736,Z2399,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨Z368,Z3618,Z368,Z368⟩,Z1303,(R u70 Z1940 70),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z563,Z3881,Z563,Z563⟩,(R Z1480 u125 125),Z2158,Z2780⟩,⟨⟨Z745,Z4077,Z745,Z745⟩,(R Z1609 u64 64),Z2309,Z2896⟩,⟨⟨Z1043,Z4148,Z1043,Z1043⟩,(R Z1769 u3 3),Z2427,(R u124 Z3297 124)⟩⟩,⟨⟨⟨Z437,Z3719,Z437,Z437⟩,Z1351,(R u71 Z1994 71),(R Z2644 u123 123)⟩,⟨⟨Z596,Z4025,Z596,Z596⟩,Z1518,Z2209,Z2800⟩,⟨⟨(R Z787 u72 72),Z4094,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1626,Z2340,(R u58 (R u57 Z2953 57) 58)⟩,⟨(R u70 Z1097 70),Z1799,Z2464,Z3319⟩⟩,⟨⟨⟨Z474,Z3775,Z474,Z474⟩,Z1381,Z2042,(R u124 Z2687 124)⟩,⟨⟨(R Z631 u69 69),(R (R Z4042 u20 20) u84 84),(R Z631 u69 69),(R Z631 u69 69)⟩,Z1538,Z2238,Z2835⟩,⟨⟨Z845,Z4112,Z845,Z845⟩,(R u65 Z1679 65),Z2371,(R (R Z3182 u61 61) u64 64)⟩,⟨(R u71 Z1152 71),Z1837,Z2485,Z3385⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z3578,(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,(R u121 Z1252 121),Z1886,Z2577⟩,⟨⟨(R Z522 u67 67),Z3854,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1459,Z2112,(R Z2750 u125 125)⟩,⟨⟨(R u71 Z714 71),Z4064,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1575,Z2276,Z2859⟩,⟨⟨(R (R Z948 u67 67) u84 84),Z4134,(R (R Z948 u67 67) u84 84),(R (R Z948 u67 67) u84 84)⟩,(R Z1744 u66 66),Z2412,Z3257⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3644,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1312,(R u70 Z1947 70),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z567,Z3885,Z567,Z567⟩,Z1484,(R Z2167 u122 122),Z2784⟩,⟨⟨Z752,Z4081,Z752,Z752⟩,Z1614,Z2317,Z2906⟩,⟨⟨(R Z1053 u69 69),Z4153,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1777,Z2432,(R u124 Z3302 124)⟩⟩,⟨⟨⟨Z453,Z3733,Z453,Z453⟩,Z1359,(R u71 Z2002 71),Z2648⟩,⟨⟨Z609,Z4030,Z609,Z609⟩,Z1523,(R Z2220 u123 123),Z2805⟩,⟨⟨Z792,Z4098,Z792,Z792⟩,Z1632,Z2357,(R (R u58 Z2972 58) u60 60)⟩,⟨(R u70 Z1103 70),Z1820,Z2468,Z3337⟩⟩,⟨⟨⟨Z481,Z3787,Z481,Z481⟩,(R u124 Z1405 124),Z2051,Z2703⟩,⟨⟨(R u70 Z661 70),(R (R Z4047 u20 20) u84 84),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1544,(R u124 Z2252 124),Z2839⟩,⟨⟨Z889,Z4116,Z889,Z889⟩,(R u65 Z1685 65),Z2377,Z3204⟩,⟨Z1158,Z1847,(R u121 Z2519 121),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3593,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u121 Z1260 121),Z1895,Z2586⟩,⟨⟨Z527,Z3873,Z527,Z527⟩,Z1466,Z2144,Z2754⟩,⟨⟨(R u71 Z723 71),Z4068,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1581,(R (R Z2297 u41 41) u61 61),(R Z2881 u64 64)⟩,⟨⟨Z1019,Z4139,Z1019,Z1019⟩,Z1749,Z2416,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3656,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1320 u122 122),Z1952,Z2627⟩,⟨⟨Z575,Z4017,Z575,Z575⟩,Z1509,(R (R Z2191 u41 41) u59 59),Z2788⟩,⟨⟨Z766,Z4085,Z766,Z766⟩,Z1618,(R Z2326 u125 125),Z2910⟩,⟨⟨Z1057,Z4158,Z1057,Z1057⟩,Z1784,Z2446,Z3306⟩⟩,⟨⟨⟨Z460,Z3756,Z460,Z460⟩,(R Z1370 u123 123),Z2011,Z2674⟩,⟨⟨Z616,(R (R Z4034 u20 20) u84 84),Z616,Z616⟩,Z1529,Z2224,Z2811⟩,⟨⟨(R u65 Z826 65),Z4103,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1637,Z2361,(R u124 Z3098 124)⟩,⟨(R u7 Z1122 7),Z1827,Z2472,Z3353⟩⟩,⟨⟨⟨Z493,Z3803,Z493,Z493⟩,Z1413,(R Z2061 u72 72),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u70 Z670 70),Z4051,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1561,(R u124 Z2257 124),Z2844⟩,⟨⟨(R (R Z897 u66 66) u84 84),Z4121,(R (R Z897 u66 66) u84 84),(R (R Z897 u66 66) u84 84)⟩,Z1721,Z2382,(R Z3208 u125 125)⟩,⟨(R (R Z1184 u8 8) u20 20),Z1851,(R u121 Z2528 121),Z3445⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3500,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1210 u72 72) u84 84),Z1869,Z2541⟩,⟨⟨Z507,Z3827,Z507,Z507⟩,Z1428,(R u121 Z2098 121),Z2736⟩,⟨⟨(R u70 Z679 70),Z4056,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1566,(R u124 Z2263 124),Z2850⟩,⟨⟨(R (R Z921 u3 3) u20 20),Z4126,(R (R Z921 u3 3) u20 20),(R (R Z921 u3 3) u20 20)⟩,Z1730,Z2389,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3615,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1298,(R u6 Z1915 6),(R Z2593 u122 122)⟩,⟨⟨Z557,Z3878,Z557,Z557⟩,(R Z1477 u125 125),Z2152,Z2764⟩,⟨⟨(R u71 Z732 71),Z4073,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1586,Z2304,Z2888⟩,⟨⟨Z1037,Z4145,Z1037,Z1037⟩,Z1760,Z2422,Z3294⟩⟩,⟨⟨⟨Z417,Z3710,Z417,Z417⟩,(R (R Z1346 u25 25) u59 59),(R u71 Z1988 71),Z2639⟩,⟨⟨Z580,Z4022,Z580,Z580⟩,Z1514,Z2201,Z2794⟩,⟨⟨Z781,Z4091,Z781,Z781⟩,Z1623,Z2332,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u70 Z1091 70),Z4167,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1796 u67 67),(R Z2460 u64 64),Z3314⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3762,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1375,Z2028,(R u124 Z2681 124)⟩,⟨⟨(R Z627 u69 69),(R (R Z4039 u20 20) u84 84),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1534,Z2232,Z2823⟩,⟨⟨(R u65 Z835 65),Z4108,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u65 Z1673 65),Z2367,(R u124 (R Z3103 u123 123) 124)⟩,⟨(R u71 Z1146 71),Z1833,Z2482,Z3378⟩⟩⟩,⟨⟨⟨⟨Z141,Z3574,Z141,Z141⟩,(R u121 Z1246 121),Z1881,Z2571⟩,⟨⟨Z516,Z3831,Z516,Z516⟩,Z1455,(R u121 Z2106 121),Z2745⟩,⟨⟨(R u7 Z691 7),Z4061,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1571,(R u124 Z2268 124),Z2856⟩,⟨⟨Z942,Z4131,Z942,Z942⟩,(R Z1741 u66 66),Z2409,Z3245⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3619,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1306,(R u70 Z1941 70),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z564,Z3882,Z564,Z564⟩,Z1481,Z2161,Z2781⟩,⟨⟨Z746,Z4078,Z746,Z746⟩,(R Z1610 u64 64),Z2311,Z2898⟩,⟨⟨Z1045,Z4149,Z1045,Z1045⟩,Z1773,Z2429,Z3299⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3721,(R Z446 u2 2),(R Z446 u2 2)⟩,Z1353,(R u71 Z1997 71),(R Z2645 u123 123)⟩,⟨⟨Z599,Z4026,Z599,Z599⟩,Z1519,Z2214,Z2801⟩,⟨⟨(R Z789 u72 72),Z4095,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1628,Z2341,(R u58 (R u57 Z2954 57) 58)⟩,⟨(R u70 Z1099 70),Z1800,Z2465,Z3320⟩⟩,⟨⟨⟨Z477,Z3778,Z477,Z477⟩,Z1387,Z2045,(R u124 Z2690 124)⟩,⟨⟨Z633,(R (R Z4043 u20 20) u84 84),Z633,Z633⟩,Z1539,Z2241,Z2836⟩,⟨⟨Z876,Z4113,Z876,Z876⟩,(R u65 Z1681 65),Z2372,Z3198⟩,⟨(R u71 Z1153 71),Z1839,Z2486,Z3388⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),Z3579,(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,(R u121 Z1255 121),Z1889,Z2579⟩,⟨⟨(R Z524 u67 67),Z3861,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1460,Z2117,(R Z2751 u125 125)⟩,⟨⟨(R u71 Z717 71),Z4065,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1576,Z2278,Z2872⟩,⟨⟨(R (R Z949 u67 67) u84 84),Z4135,(R (R Z949 u67 67) u84 84),(R (R Z949 u67 67) u84 84)⟩,(R Z1745 u66 66),Z2413,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3645,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1317 u122 122),(R u70 Z1949 70),Z2623⟩,⟨⟨Z569,Z3886,Z569,Z569⟩,Z1485,(R Z2168 u122 122),Z2785⟩,⟨⟨Z755,Z4082,Z755,Z755⟩,Z1615,Z2320,Z2907⟩,⟨⟨(R Z1054 u69 69),Z4154,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1778,Z2433,(R u124 Z3303 124)⟩⟩,⟨⟨⟨Z454,Z3735,Z454,Z454⟩,Z1360,(R u71 Z2003 71),Z2650⟩,⟨⟨Z610,Z4031,Z610,Z610⟩,Z1525,(R Z2221 u123 123),Z2806⟩,⟨⟨(R u1 Z804 1),Z4100,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1634,Z2358,(R u124 Z3095 124)⟩,⟨Z1105,Z1824,Z2469,Z3339⟩⟩,⟨⟨⟨Z484,Z3789,Z484,Z484⟩,Z1407,Z2054,Z2710⟩,⟨⟨(R u70 Z664 70),Z4048,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1547,Z2253,Z2840⟩,⟨⟨(R (R Z892 u66 66) u84 84),Z4117,(R (R Z892 u66 66) u84 84),(R (R Z892 u66 66) u84 84)⟩,Z1687,Z2378,(R (R Z3205 u122 122) u125 125)⟩,⟨Z1163,Z1848,(R u121 Z2522 121),Z3434⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3595,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u121 Z1261 121),(R Z1900 u69 69),(R Z2588 u122 122)⟩,⟨⟨Z548,Z3874,Z548,Z548⟩,Z1468,Z2145,Z2755⟩,⟨⟨(R u71 Z726 71),Z4069,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1582,(R (R Z2299 u41 41) u61 61),(R Z2884 u64 64)⟩,⟨⟨Z1022,Z4140,Z1022,Z1022⟩,Z1751,Z2418,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3658,(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1321 u122 122),Z1958,Z2630⟩,⟨⟨Z576,Z4018,Z576,Z576⟩,Z1510,(R (R Z2193 u41 41) u59 59),Z2790⟩,⟨⟨Z769,Z4086,Z769,Z769⟩,Z1619,(R Z2327 u125 125),Z2911⟩,⟨⟨(R u6 Z1060 6),Z4160,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1786,Z2448,(R u124 Z3307 124)⟩⟩,⟨⟨⟨Z463,Z3758,Z463,Z463⟩,(R Z1371 u123 123),Z2019,(R u124 Z2675 124)⟩,⟨⟨Z618,(R (R Z4035 u20 20) u84 84),Z618,Z618⟩,Z1530,Z2225,Z2813⟩,⟨⟨(R u65 Z828 65),Z4104,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1638,Z2362,(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨(R u7 Z1127 7),Z1828,Z2474,Z3372⟩⟩,⟨⟨⟨Z501,Z3805,Z501,Z501⟩,(R u124 Z1414 124),(R Z2062 u72 72),Z2727⟩,⟨⟨(R u70 Z673 70),Z4052,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1562,Z2258,Z2845⟩,⟨⟨Z898,Z4122,Z898,Z898⟩,Z1722,Z2383,(R (R Z3209 u122 122) u125 125)⟩,⟨Z1191,Z1852,(R u121 Z2529 121),Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3505,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1212 u72 72) u84 84),(R Z1875 u5 5),(R Z2564 u49 49)⟩,⟨⟨Z510,Z3828,Z510,Z510⟩,(R (R Z1450 u25 25) u61 61),(R u121 Z2100 121),Z2738⟩,⟨⟨Z682,Z4057,Z682,Z682⟩,Z1567,Z2264,Z2853⟩,⟨⟨Z935,Z4127,Z935,Z935⟩,Z1731,Z2394,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3616,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1300,(R u70 Z1935 70),Z2594⟩,⟨⟨Z559,Z3879,Z559,Z559⟩,(R Z1478 u125 125),Z2154,Z2765⟩,⟨⟨Z735,Z4075,Z735,Z735⟩,Z1587,Z2306,Z2890⟩,⟨⟨Z1039,Z4146,Z1039,Z1039⟩,Z1763,Z2424,(R u124 Z3295 124)⟩⟩,⟨⟨⟨Z421,Z3716,Z421,Z421⟩,Z1349,(R u71 Z1991 71),(R Z2641 u123 123)⟩,⟨⟨Z584,Z4023,Z584,Z584⟩,Z1516,Z2203,Z2796⟩,⟨⟨Z784,Z4092,Z784,Z784⟩,Z1624,Z2333,(R u58 (R u57 Z2951 57) 58)⟩,⟨(R u70 Z1093 70),(R Z1797 u67 67),(R Z2461 u64 64),Z3317⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3763,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1376,(R Z2033 u8 8),(R u124 Z2684 124)⟩,⟨⟨(R Z628 u69 69),(R (R Z4040 u20 20) u84 84),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1535,Z2234,Z2833⟩,⟨⟨(R u65 Z837 65),Z4109,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u65 Z1675 65),Z2368,Z3158⟩,⟨(R u71 Z1148 71),Z1835,Z2483,Z3382⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),Z3575,(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20)⟩,(R u121 Z1249 121),Z1883,Z2573⟩,⟨⟨Z519,Z3832,Z519,Z519⟩,Z1456,(R u121 Z2107 121),(R Z2747 u125 125)⟩,⟨⟨(R u7 Z697 7),Z4062,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1572,(R u124 Z2269 124),Z2857⟩,⟨⟨(R (R Z945 u67 67) u84 84),Z4132,(R (R Z945 u67 67) u84 84),(R (R Z945 u67 67) u84 84)⟩,(R Z1742 u66 66),Z2410,Z3246⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3620,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1307,(R u70 Z1944 70),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z565,Z3883,Z565,Z565⟩,Z1482,(R Z2164 u122 122),Z2782⟩,⟨⟨Z749,Z4079,Z749,Z749⟩,(R Z1612 u64 64),Z2313,Z2902⟩,⟨⟨Z1048,Z4151,Z1048,Z1048⟩,Z1774,Z2430,Z3300⟩⟩,⟨⟨⟨Z450,Z3722,Z450,Z450⟩,Z1354,(R u71 Z1999 71),(R Z2646 u123 123)⟩,⟨⟨(R Z601 u5 5),Z4027,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1520,(R Z2217 u123 123),Z2802⟩,⟨⟨(R Z790 u72 72),Z4096,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1629,Z2342,(R u58 (R u57 Z2955 57) 58)⟩,⟨(R u70 Z1100 70),Z1801,Z2466,Z3321⟩⟩,⟨⟨⟨Z478,Z3784,Z478,Z478⟩,Z1402,Z2048,(R Z2696 u84 84)⟩,⟨⟨(R u6 Z635 6),(R (R Z4044 u20 20) u84 84),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1540,Z2250,Z2837⟩,⟨⟨Z878,Z4114,Z878,Z878⟩,(R u65 Z1682 65),Z2374,Z3199⟩,⟨(R u71 Z1155 71),Z1841,Z2487,Z3408⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3589,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u121 Z1257 121),Z1890,Z2580⟩,⟨⟨(R Z525 u67 67),Z3866,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1462,(R u58 Z2136 58),(R Z2752 u125 125)⟩,⟨⟨(R u71 Z720 71),Z4066,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1578,Z2285,Z2878⟩,⟨⟨Z1004,Z4136,Z1004,Z1004⟩,Z1746,Z2414,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3652,(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1318 u122 122),(R u70 Z1950 70),Z2624⟩,⟨⟨Z570,(R (R Z4015 u20 20) u84 84),Z570,Z570⟩,Z1507,(R Z2169 u122 122),Z2786⟩,⟨⟨Z758,Z4083,Z758,Z758⟩,Z1616,(R Z2323 u125 125),Z2908⟩,⟨⟨(R Z1055 u69 69),Z4156,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1780,Z2434,Z3304⟩⟩,⟨⟨⟨Z457,Z3737,Z457,Z457⟩,Z1362,(R u71 Z2004 71),Z2653⟩,⟨⟨Z612,(R (R Z4032 u20 20) u84 84),Z612,Z612⟩,Z1526,(R Z2222 u123 123),Z2807⟩,⟨⟨(R u65 Z821 65),Z4101,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1635,Z2359,(R u124 Z3096 124)⟩,⟨Z1110,Z1825,Z2470,Z3341⟩⟩,⟨⟨⟨Z487,Z3791,Z487,Z487⟩,(R u124 Z1408 124),(R Z2059 u72 72),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R u70 Z667 70),Z4049,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1549,Z2254,Z2841⟩,⟨⟨(R (R Z894 u66 66) u84 84),Z4118,(R (R Z894 u66 66) u84 84),(R (R Z894 u66 66) u84 84)⟩,Z1693,Z2379,(R (R Z3206 u122 122) u125 125)⟩,⟨Z1172,Z1849,(R u121 Z2523 121),Z3437⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3596,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1263,(R Z1901 u69 69),(R Z2589 u122 122)⟩,⟨⟨Z550,Z3875,Z550,Z550⟩,Z1471,Z2147,Z2756⟩,⟨⟨(R u71 Z727 71),Z4070,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1583,(R Z2300 u61 61),(R Z2885 u64 64)⟩,⟨⟨Z1032,Z4141,Z1032,Z1032⟩,Z1752,Z2419,(R u124 Z3291 124)⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3661,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1322,(R u7 Z1965 7),Z2632⟩,⟨⟨Z577,Z4019,Z577,Z577⟩,Z1511,(R (R Z2194 u41 41) u59 59),Z2791⟩,⟨⟨Z772,Z4088,Z772,Z772⟩,Z1620,(R Z2328 u125 125),(R u121 Z2942 121)⟩,⟨⟨(R u6 Z1073 6),Z4161,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1789,(R Z2456 u64 64),(R u124 Z3308 124)⟩⟩,⟨⟨⟨Z466,Z3759,Z466,Z466⟩,(R Z1372 u123 123),Z2022,Z2676⟩,⟨⟨Z619,(R (R Z4036 u20 20) u84 84),Z619,Z619⟩,Z1531,Z2227,Z2815⟩,⟨⟨(R u65 Z830 65),Z4105,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1639,Z2363,(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨(R u71 Z1139 71),Z1829,Z2475,Z3373⟩⟩,⟨⟨⟨Z503,Z3806,Z503,Z503⟩,(R u124 Z1417 124),(R Z2063 u72 72),Z2729⟩,⟨⟨(R u70 Z674 70),Z4053,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1563,(R u124 Z2259 124),Z2846⟩,⟨⟨Z911,Z4123,Z911,Z911⟩,Z1724,Z2385,Z3211⟩,⟨Z1193,Z1860,(R u121 Z2531 121),Z3467⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835613 ok1835613)
