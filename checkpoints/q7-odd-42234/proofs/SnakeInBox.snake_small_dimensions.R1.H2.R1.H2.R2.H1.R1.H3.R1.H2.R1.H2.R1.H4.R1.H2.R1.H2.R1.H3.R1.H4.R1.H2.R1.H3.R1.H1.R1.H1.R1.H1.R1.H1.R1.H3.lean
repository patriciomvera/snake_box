import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473689) (lf 155653) (lf 155653)) (node (lf 101716168335497) (lf 119860189937736) (lf 101716168335497) (lf 101716168335497)) (lf 9445602264933595480224) (lf 122610245099679)) (node (node (lf 10134659219) (lf 3359063) (lf 10134659219) (lf 10134659219)) (lf 33538661720085) (lf 128106595147973) (lf 127008828350631)) (node (node (lf 119307280490633) (lf 11275378728) (lf 119307280490633) (lf 119307280490633)) (lf 66524816023593) (lf 5436448841) (lf 860241)) (node (node (lf 106113677910173) (lf 117657945423896) (lf 106113677910173) (lf 106113677910173)) (lf 95509714830349899919622172) (lf 66526426882073) (lf 139104127525053))) (node (node (node (lf 303109) (lf 3424553) (lf 303109) (lf 303109)) (node (lf 102815948431523) (lf 15705260122) (lf 102815948431523) (lf 102815948431523)) (lf 15235342531) (lf 12987084340327049003088)) (node (node (lf 10268876947) (lf 3490145) (lf 10268876947) (lf 10268876947)) (lf 103915996881045) (lf 8560262142083443753096) (lf 66527500509225)) (node (node (lf 120407060603027) (lf 15301910628) (lf 120407060603027) (lf 120407060603027)) (lf 101716973658265) (lf 1728659) (lf 679987)) (node (node (lf 12013854883) (lf 15436415016) (lf 12013854883) (lf 12013854883)) (lf 139100905971885) (lf 1794139) (lf 8658067521))) (node (node (node (lf 6198790635083801870468) (lf 3359035) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879686309) (lf 138555109113976) (lf 11879686309) (lf 11879686309)) (lf 15369609413) (lf 15772442819)) (node (node (lf 118207768879251) (lf 3359091) (lf 118207768879251) (lf 118207768879251)) (lf 101717107957911) (lf 1053962173398221003) (lf 130307900334283)) (node (node (lf 6241394717) (lf 12483354682) (lf 6241394717) (lf 6241394717)) (lf 11585104750433446281242) (lf 120960776290500) (lf 113643749955258445950943320)) (node (node (lf 125905424130211) (lf 17047126068) (lf 125905424130211) (lf 125905424130211)) (lf 140200551866527) (lf 121510733439179) (lf 3195139))) (node (node (node (lf 1695889) (lf 3342661) (lf 1695889) (lf 1695889)) (lf 3959873587) (lf 7896134315035445444742) (lf 128108474425509)) (node (node (lf 18143619768329) (lf 3309947) (lf 18143619768329) (lf 18143619768329)) (lf 31339772813353) (lf 14027432133) (lf 68726792429613)) (node (node (lf 10805829787) (lf 12886089792) (lf 10805829787) (lf 10805829787)) (lf 1548349) (lf 122610110881991) (lf 8389615675)) (node (node (lf 127005875298467) (lf 125356808634426) (lf 127005875298467) (lf 127005875298467)) (lf 106115691421857) (lf 68725718605853) (lf 3178765)))) (node (node (node (node (lf 1335429) (lf 3195163) (lf 1335429) (lf 1335429)) (node (lf 101716168319113) (lf 136352864600136) (lf 101716168319113) (lf 101716168319113)) (lf 4765294659) (lf 140202699579551)) (node (node (lf 12013723795) (lf 3490135) (lf 12013723795) (lf 12013723795)) (lf 93091568025198314593337364) (lf 119310502125705) (lf 127558852591782)) (node (node (lf 7969822186296669536392) (lf 12214902838) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107974313) (lf 114912791199888) (lf 958563)) (node (node (lf 864779649745649808) (lf 15704719384) (lf 864779649745649808) (lf 864779649745649808)) (lf 106115557187741) (lf 66526426767385) (lf 139104060407996))) (node (node (node (lf 1351813) (lf 3375413) (lf 1351813) (lf 1351813)) (node (lf 102266125508770) (lf 15436906596) (lf 102266125508770) (lf 102266125508770)) (lf 1613893) (lf 12987084339227268874272)) (node (node (lf 10537345173) (lf 3391845) (lf 10537345173) (lf 10537345173)) (lf 846776247694688404) (lf 113813212455107) (lf 136904835915977)) (node (node (lf 120409073901723) (lf 1917061) (lf 120409073901723) (lf 120409073901723)) (lf 136902151184553) (lf 14698569923) (lf 1728691)) (node (node (lf 8338730055520019054755) (lf 17047027752) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9298023808194401697948) (lf 51133398278171) (lf 8658034753))) (node (node (node (lf 1207006484530167812) (lf 3522875) (lf 1207006484530167812) (lf 1207006484530167812)) (lf 15906218149) (lf 179225227747394) (lf 57731139264549)) (node (node (lf 100615985488019) (lf 3539315) (lf 100615985488019) (lf 100615985488019)) (lf 105015642841255) (lf 5167996997) (lf 129758144512202)) (node (node (lf 85837127663781805736280084) (lf 14630838362) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 105016045559963) (lf 120960373522580) (lf 113643749955258445145505848)) (node (node (lf 99517413531813) (lf 117659958689846) (lf 99517413531813) (lf 99517413531813)) (lf 1144019871287689374) (lf 122610245001371) (lf 3293443))) (node (node (node (lf 113260302041222) (lf 3375433) (lf 113260302041222) (lf 113260302041222)) (lf 12282405043) (lf 8486466157489704943750) (lf 130307766132933)) (node (node (lf 18143619751945) (lf 3441021) (lf 18143619751945) (lf 18143619751945)) (lf 35737953558553) (lf 15906480325) (lf 139104127639757)) (node (node (lf 10671579287) (lf 15302008932) (lf 10671579287) (lf 10671579287)) (lf 33539064504349) (lf 122609976533143) (lf 68727731888189)) (node (node (lf 1035927981061849222) (lf 138550948364346) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 141300197744825) (lf 14832853197) (lf 3326221)))) (node (node (node (node (lf 1597575) (lf 3211553) (lf 1597575) (lf 1597575)) (node (lf 128104984289417) (lf 125358687682646) (lf 128104984289417) (lf 128104984289417)) (lf 6644359235) (lf 1144036915530023070)) (node (node (lf 7748434236364146507923) (lf 3440987) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103916265447603) (lf 119310502109321) (lf 7047258185)) (node (node (lf 50031738724379) (lf 12885991488) (lf 50031738724379) (lf 50031738724379)) (lf 106115288719513) (lf 6107619411) (lf 974947)) (node (node (lf 3422855203) (lf 98967321215016) (lf 3422855203) (lf 3422855203)) (lf 139100906021045) (lf 136903762043081) (lf 140754602934462))) (node (node (node (lf 1368199) (lf 3506485) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 17047519332) (lf 1417261) (lf 1417261)) (lf 11953940561512599404548) (lf 1594329250314862626)) (node (node (lf 1237015) (lf 3539301) (lf 1237015) (lf 1237015)) (lf 65424767508503) (lf 129206375243971) (lf 136904835899561)) (node (node (lf 981886983952629915) (lf 16912523388) (lf 981886983952629915) (lf 981886983952629915)) (lf 9150449853405433594024) (lf 14564352149) (lf 8121131061)) (node (node (lf 55528894275619) (lf 109963242962996) (lf 55528894275619) (lf 55528894275619)) (lf 106115691405495) (lf 104576584825608357357961290) (lf 141304358969537))) (node (node (node (lf 1286277) (lf 3408193) (lf 1286277) (lf 1286277)) (lf 97318323159184) (lf 127007083520195) (lf 59930162274341)) (node (node (lf 6715326495144419672198) (lf 3424633) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 7010591510958326464662) (lf 6241755205) (lf 129207784521898)) (node (node (lf 14832345243) (lf 16644104312) (lf 14832345243) (lf 14832345243)) (lf 105015911276699) (lf 52232641372183) (lf 141303956054201)) (node (node (lf 6641602578041397330052) (lf 15704965174) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1441187618913452064) (lf 999920078253801626) (lf 3482023))) (node (node (node (lf 1712273) (lf 3490121) (lf 1712273) (lf 1712273)) (lf 12550856883) (lf 99135754527527676485877828) (lf 1062977070778040516)) (node (node (lf 84628054252196339615170568) (lf 3383707) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 66524279136281) (lf 14027448519) (lf 1135037413930598604)) (node (node (lf 14966579351) (lf 16912621692) (lf 14966579351) (lf 14966579351)) (lf 35738221977645) (lf 999917878962077846) (lf 114852675792889672658419772)) (node (node (lf 10920940896786378424328) (lf 119859653066816) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 106115557171361) (lf 139103053766813) (lf 3277077)))) (node (node (node (node (lf 873787397950718084) (lf 3227941) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8560081976655523119240) (lf 138552827412566) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 14161584323) (lf 6376103969)) (node (node (lf 10182728842672787832836) (lf 3375457) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 99517816152213) (lf 7969930299079227113608) (lf 57731139051561)) (node (node (lf 1270064576834273307) (lf 14362386518) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 136901614297241) (lf 6107586579) (lf 1007699)) (node (node (lf 11476967587) (lf 109962437656616) (lf 11476967587) (lf 11476967587)) (lf 106115557138589) (lf 14564270233) (lf 8658067577))) (node (node (node (lf 1188972293469052932) (lf 3424567) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 11879686315) (lf 2080998) (lf 11879686315) (lf 11879686315)) (lf 15369543875) (lf 15369789603)) (node (node (lf 1252030384833749010) (lf 3457393) (lf 1252030384833749010) (lf 1252030384833749010)) (lf 11437512781245968695318) (lf 129207314800843) (lf 1117020816129425576)) (node (node (lf 2214830107) (lf 10201653272) (lf 2214830107) (lf 2214830107)) (lf 1531963) (lf 14832836805) (lf 8121147479)) (node (node (lf 55528894341157) (lf 15436513332) (lf 55528894341157) (lf 55528894341157)) (lf 140200686117047) (lf 104576584825607806998102042) (lf 141304291852480))) (node (node (node (lf 1679517) (lf 3522881) (lf 1679517) (lf 1679517)) (lf 3691421747) (lf 118211393151171) (lf 107598678058756990325784612)) (node (node (lf 7896026205551422750854) (lf 3539321) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 855785096552431766) (lf 14027432139) (lf 7315693613)) (node (node (lf 12684861589) (lf 11275477032) (lf 12684861589) (lf 12684861589)) (lf 855787295844221082) (lf 103367511405016791359471638) (lf 140754200232120)) (node (node (lf 8412526040113757855876) (lf 105565599039546) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1441222253865271328) (lf 6241869901) (lf 3178761))) (node (node (node (lf 5570207763) (lf 3244363) (lf 5570207763) (lf 5570207763)) (lf 12550824083) (lf 99135754527527676485877768) (lf 1062977070777794724)) (node (node (lf 101715094462613) (lf 1187973) (lf 101715094462613) (lf 101715094462613)) (lf 31339638497305) (lf 14966972615) (lf 9298226494919463764140)) (node (node (lf 2214830105) (lf 100065759117336) (lf 2214830105) (lf 2214830105)) (lf 68723839311901) (lf 8120901719) (lf 114852675792886373586534460)) (node (node (lf 101716168335525) (lf 136352327729216) (lf 101716168335525) (lf 101716168335525)) (lf 141300197630113) (lf 1826911) (lf 3326231))))) (node (node (node (node (node (lf 548883) (lf 3490073) (lf 548883) (lf 548883)) (node (lf 128105521160359) (lf 125357748158536) (lf 128105521160359) (lf 128105521160359)) (lf 9445602264933327044768) (lf 140202699612367)) (node (node (lf 10403094675) (lf 3408215) (lf 10403094675) (lf 10403094675)) (lf 64325524299813) (lf 110514274869385) (lf 127558852821190)) (node (node (lf 6789122479188201341064) (lf 12080021509) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524816023577) (lf 663629) (lf 1657395038865129552)) (node (node (lf 106113677910169) (lf 119856968712216) (lf 106113677910169) (lf 106113677910169)) (lf 95509714816837451367415836) (lf 8120901705) (lf 140754468831452))) (node (node (node (lf 565253) (lf 3457321) (lf 565253) (lf 565253)) (node (lf 129204227498147) (lf 136354072559706) (lf 129204227498147) (lf 129204227498147)) (lf 14161633475) (lf 12987084340327049003040)) (node (node (lf 10537312403) (lf 3514795) (lf 10537312403) (lf 10537312403)) (lf 846777897163571364) (lf 1663051) (lf 136904835916005)) (node (node (lf 120409073885339) (lf 1884165) (lf 120409073885339) (lf 120409073885339)) (lf 136901614280873) (lf 14698602707) (lf 111830139851395718072385586)) (node (node (lf 15235080355) (lf 15704850472) (lf 15235080355) (lf 15235080355)) (lf 139100905971869) (lf 52233044189267) (lf 8658067521))) (node (node (node (lf 7379382255801213173892) (lf 3391803) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12685025453) (lf 17047683192) (lf 12685025453) (lf 12685025453)) (lf 8412634141899923931268) (lf 15772442787)) (node (node (lf 100615985504407) (lf 3391859) (lf 100615985504407) (lf 100615985504407)) (lf 105015777091751) (lf 1053962173263995074) (lf 130307900334251)) (node (node (lf 4093878293) (lf 12886007872) (lf 4093878293) (lf 4093878293)) (lf 1414197357163462682) (lf 990910679371776148) (lf 113643749955258445950943288)) (node (node (lf 99517413499043) (lf 102266795671606) (lf 99517413499043) (lf 99517413499043)) (lf 140200551833759) (lf 121510733373595) (lf 3219847))) (node (node (node (lf 1302663) (lf 3162439) (lf 1302663) (lf 1302663)) (lf 3691405347) (lf 8486430125394151096454) (lf 130307497681093)) (node (node (lf 31338296188951) (lf 3375485) (lf 31338296188951) (lf 31338296188951)) (lf 31339772813337) (lf 14832771277) (lf 139104127639781)) (node (node (lf 10805829783) (lf 13422960712) (lf 10805829783) (lf 10805829783)) (lf 35738222026805) (lf 122610110881943) (lf 8255135803)) (node (node (lf 819747502366670982) (lf 15436562490) (lf 819747502366670982) (lf 819747502366670982)) (lf 141300197744829) (lf 8389369933) (lf 3195149)))) (node (node (node (node (lf 1597573) (lf 3277083) (lf 1597573) (lf 1597573)) (node (lf 128105521160357) (lf 138551887888456) (lf 128105521160357) (lf 128105521160357)) (lf 5033730115) (lf 1144036915530088654)) (node (node (lf 14161207443) (lf 3539287) (lf 14161207443) (lf 14161207443)) (lf 93091568007182266614972436) (lf 128106595147913) (lf 127008761233574)) (node (node (lf 7969822190145161576584) (lf 12482723845) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107974297) (lf 114912791167120) (lf 958547)) (node (node (lf 864779649745617040) (lf 136349643374616) (lf 864779649745617040) (lf 864779649745617040)) (lf 139101174472891) (lf 14564384969) (lf 141304358756543))) (node (node (node (lf 1613957) (lf 3391797) (lf 1613957) (lf 1613957)) (node (lf 128654404575394) (lf 15705342052) (lf 128654404575394) (lf 128654404575394)) (lf 55530236715075) (lf 1859683)) (node (node (lf 12147957909) (lf 3424613) (lf 12147957909) (lf 12147957909)) (lf 846777897163456660) (lf 120410416455883) (lf 136904835915945)) (node (node (lf 120409073868947) (lf 16643981317) (lf 120409073868947) (lf 120409073868947)) (lf 136902151184537) (lf 14698569875) (lf 15168323762)) (node (node (lf 1351717) (lf 100067638165556) (lf 1351717) (lf 1351717)) (lf 9298023808194401632412) (lf 51133398212635) (lf 1056833))) (node (node (node (lf 1286289) (lf 3277117) (lf 1286289) (lf 1286289)) (lf 15906349229) (lf 179226167271490) (lf 59930162520101)) (node (node (lf 118208171532435) (lf 3252619) (lf 118208171532435) (lf 118208171532435)) (lf 105015642841239) (lf 7315497035) (lf 129758144512170)) (node (node (lf 10805813403) (lf 15301927012) (lf 10805813403) (lf 10805813403)) (lf 103916399648939) (lf 120960776175764) (lf 113643749955257345633878072)) (node (node (lf 125905692598437) (lf 119858981978166) (lf 125905692598437) (lf 125905692598437)) (lf 1144019871287656606) (lf 120410684874907) (lf 3326211))) (node (node (node (lf 1187977) (lf 3408201) (lf 1187977) (lf 1187977)) (lf 12550840499) (lf 1646665) (lf 130307766132901)) (node (node (lf 48930482233365) (lf 3473789) (lf 48930482233365) (lf 48930482233365)) (lf 66524816023607) (lf 15906611405) (lf 139104127639725)) (node (node (lf 12819095707) (lf 1884305) (lf 12819095707) (lf 12819095707)) (lf 68723570860085) (lf 999917878962176198) (lf 68727329366077)) (node (node (lf 1384489) (lf 17047175226) (lf 1384489) (lf 1384489)) (lf 106115691323553) (lf 16980353243) (lf 3522835)))) (node (node (node (node (lf 1335443) (lf 3277089) (lf 1335443) (lf 1335443)) (node (lf 128105521160329) (lf 15436791894) (lf 128105521160329) (lf 128105521160329)) (lf 6644392003) (lf 1144036915261587614)) (node (node (lf 1220629) (lf 3490139) (lf 1220629) (lf 1220629)) (lf 101716973740197) (lf 128106595131529) (lf 7047258153)) (node (node (lf 50031738707987) (lf 13422362629) (lf 50031738707987) (lf 50031738707987)) (lf 136902151184567) (lf 5839151171) (lf 974931)) (node (node (lf 6644080675) (lf 100066832859176) (lf 6644080675) (lf 6644080675)) (lf 139100906021037) (lf 119311441666201) (lf 140754602934462))) (node (node (node (lf 1630343) (lf 3522869) (lf 1630343) (lf 1630343)) (node (lf 4094009381) (lf 1917158) (lf 4094009381) (lf 4094009381)) (lf 13490495683) (lf 15504023779)) (node (node (lf 47830433718291) (lf 3285391) (lf 47830433718291) (lf 47830433718291)) (lf 1396146674501828630) (lf 129207314784459) (lf 128108474212521)) (node (node (lf 981886983818403986) (lf 2080773) (lf 981886983818403986) (lf 981886983818403986)) (lf 9150449853405433594008) (lf 14832787653) (lf 8389566565)) (node (node (lf 29140078370853) (lf 117659824472116) (lf 29140078370853) (lf 29140078370853)) (lf 106115691405471) (lf 104575551798932480008470554) (lf 141304224751809))) (node (node (node (lf 1417349) (lf 3440961) (lf 1417349) (lf 1417349)) (lf 105564995944592) (lf 118211393167559) (lf 107598678076773038304280644)) (node (node (lf 7895918115861830975622) (lf 3449251) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 855785096552530086) (lf 7315497029) (lf 1941613)) (node (node (lf 10805813397) (lf 16912539772) (lf 10805813397) (lf 10805813397)) (lf 105015911211163) (lf 103367511432038939215151174) (lf 136904835801273)) (node (node (lf 8412490009117514285188) (lf 136351656640566) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1441222253865304120) (lf 990912328639266970) (lf 3514795))) (node (node (node (lf 1204243) (lf 3539273) (lf 1204243) (lf 1204243)) (lf 12282388643) (lf 99135164195684672269221896) (lf 1062977070778040484)) (node (node (lf 84628054252200188107210760) (lf 1105925) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 35737953542185) (lf 14966989007) (lf 1135037413930598572)) (node (node (lf 14966841503) (lf 2080913) (lf 14966841503) (lf 14966841503)) (lf 35738221977629) (lf 999917328870719638) (lf 114852675792889672658288700)) (node (node (lf 1333122668064743432) (lf 125357211287616) (lf 1333122668064743432) (lf 1333122668064743432)) (lf 141300197728441) (lf 16980353229) (lf 3326229)))) (node (node (node (node (lf 1089541) (lf 3309861) (lf 1089541) (lf 1089541)) (node (lf 8560118005452542083208) (lf 17047404630) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 15235326147) (lf 6376005665)) (node (node (lf 10182836931262867980292) (lf 3408225) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 103916265447589) (lf 8560226109437932765320) (lf 8121032777)) (node (node (lf 102815008792731) (lf 14630469637) (lf 102815008792731) (lf 102815008792731)) (lf 106115288703145) (lf 1761491) (lf 1007667)) (node (node (lf 12013838499) (lf 117659019165736) (lf 12013838499) (lf 12013838499)) (lf 139101174472885) (lf 16711884953) (lf 8658067577))) (node (node (node (lf 1188989885655097348) (lf 3473719) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 11611234469) (lf 16644915320) (lf 11611234469) (lf 11611234469)) (lf 13758963909) (lf 15772475619)) (node (node (lf 1252047979033059346) (lf 3482023) (lf 1252047979033059346) (lf 1252047979033059346)) (lf 1396180759429439510) (lf 129207314768067) (lf 1049465172316979368)) (node (node (lf 1946378261) (lf 11275395112) (lf 1946378261) (lf 1946378261)) (lf 67624059232283) (lf 14832836757) (lf 8121147447)) (node (node (lf 88253503491431971867082756) (lf 15704948788) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200686117023) (lf 122610379350227) (lf 141304157634752))) (node (node (node (lf 1679533) (lf 3547567) (lf 1679533) (lf 1679533)) (lf 3959857203) (lf 127007486173379) (lf 107598678076773038304034852)) (node (node (lf 1253401) (lf 3162491) (lf 1253401) (lf 1253401)) (lf 855784546461073558) (lf 13758980293) (lf 8389501005)) (node (node (lf 14832345237) (lf 12080783412) (lf 14832345237) (lf 14832345237)) (lf 855787295844155546) (lf 103367511432038939215052822) (lf 136904768684216)) (node (node (lf 100616656707747) (lf 109963645616186) (lf 100616656707747) (lf 100616656707747)) (lf 11806492703664571351072) (lf 8389369947) (lf 3211529))) (node (node (node (lf 1812127763) (lf 3293515) (lf 1812127763) (lf 1812127763)) (lf 6863008549520194945170) (lf 99135754527527676485861384) (lf 128108608643271)) (node (node (lf 119307817394327) (lf 10200743941) (lf 119307817394327) (lf 119307817394327)) (lf 66524279119913) (lf 999913480378728646) (lf 1135037413527748780)) (node (node (lf 4362346525) (lf 102264782405656) (lf 4362346525) (lf 4362346525)) (lf 68723570810925) (lf 5973401625) (lf 141304224653533)) (node (node (lf 92919941079177) (lf 138551351017536) (lf 92919941079177) (lf 92919941079177)) (lf 7121298999747529801888) (lf 6376087639) (lf 3375385))))) (node (node (node (node (node (lf 1161964990027153412) (lf 3522841) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 128104447402121) (lf 15436677192) (lf 128104447402121) (lf 128104447402121)) (lf 9445602263833815416992) (lf 140202699612319)) (node (node (lf 12013707411) (lf 3424599) (lf 12013707411) (lf 12013707411)) (lf 93089501971846011145191444) (lf 128107132035271) (lf 127558852821158)) (node (node (lf 7969714099905612644488) (lf 12080685108) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279021593) (lf 663625) (lf 974965)) (node (node (lf 106113677893785) (lf 125354526933016) (lf 106113677893785) (lf 106113677893785)) (lf 106115557187765) (lf 5973286937) (lf 140754468831420))) (node (node (node (lf 1122437) (lf 3506473) (lf 1122437) (lf 1122437)) (node (lf 129205167038635) (lf 138553095848026) (lf 129205167038635) (lf 129205167038635)) (lf 15235375299) (lf 12987084340327048937504)) (node (node (lf 12147925139) (lf 3539297) (lf 12147925139) (lf 12147925139)) (lf 846777897163571348) (lf 1486237360156401730) (lf 128108608659657)) (node (node (lf 102815008776339) (lf 1884293) (lf 102815008776339) (lf 102815008776339)) (lf 136901614280857) (lf 14430134467) (lf 1859795)) (node (node (lf 12013887651) (lf 136350717116456) (lf 12013887651) (lf 12013887651)) (lf 7084401006900703232156) (lf 52233044189259) (lf 1056889))) (node (node (node (lf 7379454313395251101828) (lf 3440955) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15906250925) (lf 17047715964) (lf 15906250925) (lf 15906250925)) (lf 1630279) (lf 8634112179769926238370)) (node (node (lf 118208171548823) (lf 3424627) (lf 118208171548823) (lf 118208171548823)) (lf 105015777091735) (lf 1679437) (lf 130307900137643)) (node (node (lf 6241361941) (lf 13422878792) (lf 6241361941) (lf 6241361941)) (lf 105016045559987) (lf 120960776290452) (lf 113643749955258445950812216)) (node (node (lf 125905692565667) (lf 105565330604086) (lf 125905692565667) (lf 125905692565667)) (lf 864796144299327646) (lf 122610245066955) (lf 3227907))) (node (node (node (lf 1695879) (lf 3211591) (lf 1695879) (lf 1695879)) (lf 3691405331) (lf 8486466154191170060422) (lf 130307497681061)) (node (node (lf 48930482233367) (lf 3391869) (lf 48930482233367) (lf 48930482233367)) (lf 66524279136309) (lf 15906513101) (lf 130307900350669)) (node (node (lf 12819112095) (lf 14362484822) (lf 12819112095) (lf 12819112095)) (lf 68723839311931) (lf 119311441649815) (lf 1702428837122097210)) (node (node (lf 1035920284480454790) (lf 15704997946) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 106115691389105) (lf 8389369885) (lf 3244301)))) (node (node (node (node (lf 1204359) (lf 3391773) (lf 1204359) (lf 1204359)) (node (lf 128104447385737) (lf 17047289928) (lf 128104447385737) (lf 128104447385737)) (lf 5570601027) (lf 1004422578034032798)) (node (node (lf 12013756563) (lf 3359067) (lf 12013756563) (lf 12013756563)) (lf 93091568025196665124454420) (lf 128107132035269) (lf 1908841)) (node (node (lf 7969822190145161560200) (lf 12483338298) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614297269) (lf 114912656949392) (lf 958515)) (node (node (lf 864779649611399312) (lf 138548666662936) (lf 864779649611399312) (lf 864779649611399312)) (lf 103916399665325) (lf 16711885015) (lf 17181958366))) (node (node (node (lf 1122439) (lf 3424565) (lf 1122439) (lf 1122439)) (node (lf 128655344107691) (lf 136354743648356) (lf 128655344107691) (lf 128655344107691)) (lf 55530505183301) (lf 6778806339)) (node (node (lf 12147990677) (lf 3457381) (lf 12147990677) (lf 12147990677)) (lf 1499191) (lf 129206509478091) (lf 128108608430249)) (node (node (lf 837756402579759250) (lf 16644087928) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614182553) (lf 14832836819) (lf 8389599349)) (node (node (lf 29139809902627) (lf 102266661453876) (lf 29139809902627) (lf 29139809902627)) (lf 9298010295745849426076) (lf 52232909905947) (lf 141304359002361))) (node (node (node (lf 1417361) (lf 3350935) (lf 1417361) (lf 1417361)) (lf 8707709976289488486564) (lf 113812943986883) (lf 55531981545509)) (node (node (lf 118209782145171) (lf 3375481) (lf 118209782145171) (lf 118209782145171)) (lf 100617327796375) (lf 5436448837) (lf 129758144315562)) (node (node (lf 10537361557) (lf 1884295) (lf 10537361557) (lf 10537361557)) (lf 103916399583387) (lf 1761367) (lf 141303956185305)) (node (node (lf 125906229469349) (lf 125356540198966) (lf 125906229469349) (lf 125906229469349)) (lf 1144019321196298398) (lf 999920078253867210) (lf 3416479))) (node (node (node (lf 1319057) (lf 3424585) (lf 1319057) (lf 1319057)) (lf 12148170915) (lf 44535120437257) (lf 128108474179749)) (node (node (lf 31338296188937) (lf 3506557) (lf 31338296188937) (lf 31338296188937)) (lf 31339772715033) (lf 8707854109071898132676) (lf 139104127590605)) (node (node (lf 14966579355) (lf 1917073) (lf 14966579355) (lf 14966579355)) (lf 68723570860077) (lf 999917878962176150) (lf 68726792364093)) (node (node (lf 1333096278779002888) (lf 109964048269376) (lf 1333096278779002888) (lf 1333096278779002888)) (lf 141300197744817) (lf 14832853149) (lf 3178773)))) (node (node (node (node (lf 1597587) (lf 3457315) (lf 1597587) (lf 1597587)) (node (lf 6789194545579406164104) (lf 15705227350) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13356277955) (lf 6376104025)) (node (node (lf 29138736029715) (lf 3342685) (lf 29138736029715) (lf 29138736029715)) (lf 101716973740181) (lf 128107668906121) (lf 66527500738633)) (node (node (lf 1270046982634954770) (lf 13422862408) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 101717107875993) (lf 5839151123) (lf 974899)) (node (node (lf 1306097771362943011) (lf 102265856147496) (lf 1306097771362943011) (lf 1306097771362943011)) (lf 139100906021021) (lf 136903762043033) (lf 17114579134))) (node (node (node (lf 1122313) (lf 3359031) (lf 1122313) (lf 1122313)) (node (lf 7315234853) (lf 16644882552) (lf 7315234853) (lf 7315234853)) (lf 125907571876035) (lf 15772459235)) (node (node (lf 47832447000599) (lf 3408241) (lf 47832447000599) (lf 47832447000599)) (lf 1396180759429439538) (lf 120410416439491) (lf 136904835670185)) (node (node (lf 981886983952621714) (lf 2080901) (lf 981886983952621714) (lf 981886983952621714)) (lf 9150449853405433495704) (lf 14832787605) (lf 8389566517)) (node (node (lf 55528357437477) (lf 119858847760436) (lf 55528357437477) (lf 55528357437477)) (lf 140200686117051) (lf 104576584825608357357961242) (lf 141304291885304))) (node (node (node (lf 1679493) (lf 3473729) (lf 1679493) (lf 1679493)) (lf 105564995911824) (lf 127007486189767) (lf 107598678076773038304280612)) (node (node (lf 7896026202252887867526) (lf 3473785) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 855785096552530070) (lf 7315628109) (lf 8389501029)) (node (node (lf 12684894365) (lf 2080903) (lf 12684894365) (lf 12684894365)) (lf 102816351084699) (lf 103366625961301253300994070) (lf 140754200363224)) (node (node (lf 8412526037914533249156) (lf 138550679928886) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 11806492703664571351072) (lf 999919527894007962) (lf 3547567))) (node (node (node (lf 1543675923) (lf 3162443) (lf 1543675923) (lf 1543675923)) (lf 12282388627) (lf 99135754491495030974873608) (lf 1044961022799544484)) (node (node (lf 84628054252200188107194376) (lf 1106053) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 35737953542169) (lf 13893198023) (lf 1067481769849749676)) (node (node (lf 8191210140627843104918) (lf 92369177608216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311925) (lf 1777753) (lf 114852675792889672121417788)) (node (node (lf 10920940896786378424328) (lf 15436611648) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 141300197728433) (lf 16980353181) (lf 3162391)))) (node (node (node (node (lf 73733) (lf 3375401) (lf 73733) (lf 73733)) (node (lf 8560118009301034123400) (lf 125358956118106) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13624729795) (lf 6241853521)) (node (node (lf 86321931657363) (lf 3440993) (lf 86321931657363) (lf 86321931657363)) (lf 103916265447573) (lf 8560262138234951729288) (lf 8121032745)) (node (node (lf 120407194837147) (lf 14630821978) (lf 120407194837147) (lf 120407194837147)) (lf 106115288703129) (lf 1794259) (lf 811091)) (node (node (lf 15235063971) (lf 119858042454056) (lf 15235063971) (lf 15235063971)) (lf 139101174472877) (lf 136903761928345) (lf 70926889590849))) (node (node (node (lf 1188989886728839172) (lf 3506487) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 12684992683) (lf 16913350780) (lf 12684992683) (lf 12684992683)) (lf 125907840344261) (lf 15504007363)) (node (node (lf 87421443301523) (lf 3506545) (lf 87421443301523) (lf 87421443301523)) (lf 105015777091763) (lf 981897982156300482) (lf 1117020816129196200)) (node (node (lf 4093878299) (lf 12080701492) (lf 4093878299) (lf 4093878299)) (lf 1414197357230645298) (lf 14564237461) (lf 7986667575)) (node (node (lf 95119098552483) (lf 136351522422836) (lf 95119098552483) (lf 95119098552483)) (lf 105015911309471) (lf 122610379350219) (lf 3162371))) (node (node (node (lf 918828892453732484) (lf 3178821) (lf 918828892453732484) (lf 918828892453732484)) (lf 3557187619) (lf 127008023044291) (lf 130307766132963)) (node (node (lf 18143619768341) (lf 3187075) (lf 18143619768341) (lf 18143619768341)) (lf 1515577) (lf 14832738507) (lf 8389500973)) (node (node (lf 14832607389) (lf 12215001142) (lf 14832607389) (lf 14832607389)) (lf 846779546229620890) (lf 119311441748167) (lf 1153058409375531192)) (node (node (lf 127004935774371) (lf 117660227125306) (lf 127004935774371) (lf 127004935774371)) (lf 106115691421881) (lf 6241869853) (lf 3227913))) (node (node (node (lf 3422740499) (lf 3342667) (lf 3422740499) (lf 3422740499)) (lf 1482805) (lf 114912455614661) (lf 128108608643239)) (node (node (lf 119309428007063) (lf 10201636888) (lf 119309428007063) (lf 119309428007063)) (lf 66524279119897) (lf 1712209) (lf 1056877)) (node (node (lf 4362346521) (lf 105563317338136) (lf 4362346521) (lf 4362346521)) (lf 68723570810909) (lf 66526426882121) (lf 141304224653501)) (node (node (lf 128104447402149) (lf 17047224384) (lf 128104447402149) (lf 128104447402149)) (lf 9445602264933595545776) (lf 122610245099727) (lf 3408153))))) (node (node (node (node (node (lf 1204357) (lf 3162395) (lf 1204357) (lf 1204357)) (node (lf 128104984289445) (lf 15705112648) (lf 128104984289445) (lf 128104984289445)) (lf 1597507) (lf 140202699579599)) (node (node (lf 10403111059) (lf 3473751) (lf 10403111059) (lf 10403111059)) (lf 93091568025198314593337380) (lf 128107668906183) (lf 1044962122311188646)) (node (node (lf 7969822190145161576596) (lf 12214255621) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288719541) (lf 114912858317001) (lf 1007733)) (node (node (lf 725166411895472272) (lf 15436283928) (lf 725166411895472272) (lf 725166411895472272)) (lf 106115557187757) (lf 8120901657) (lf 140754468700348))) (node (node (node (lf 1220741) (lf 3522857) (lf 1220741) (lf 1220741)) (node (lf 129205167022243) (lf 17047437402) (lf 129205167022243) (lf 129205167022243)) (lf 8338874188302428700867) (lf 12987084340326780502048)) (node (node (lf 99516339658901) (lf 3309923) (lf 99516339658901) (lf 99516339658901)) (lf 828761849185206420) (lf 181424519471170) (lf 128108608659625)) (node (node (lf 120407194820755) (lf 1916933) (lf 120407194820755) (lf 120407194820755)) (lf 106115288604825) (lf 14430134419) (lf 1859763)) (node (node (lf 15235113123) (lf 138549740404776) (lf 15235113123) (lf 15235113123)) (lf 9298023808194401697964) (lf 52233044189211) (lf 8658034753))) (node (node (node (lf 237573) (lf 3506491) (lf 237573) (lf 237573)) (lf 12684992677) (lf 47833655337027) (lf 1876069)) (node (node (lf 118209782161559) (lf 3506547) (lf 118209782161559) (lf 118209782161559)) (lf 101717107859607) (lf 5436448843) (lf 129207851638955)) (node (node (lf 6241624093) (lf 14362402902) (lf 6241624093) (lf 6241624093)) (lf 105016045559979) (lf 118761350267028) (lf 113643491687329514818043960)) (node (node (lf 125906229436579) (lf 109963377180726) (lf 125906229436579) (lf 125906229436579)) (lf 1144019871287689398) (lf 122610245066907) (lf 3260675))) (node (node (node (lf 1695903) (lf 3342663) (lf 1695903) (lf 1695903)) (lf 3959840803) (lf 8486466157489772093574) (lf 125909316706469)) (node (node (lf 48932092846103) (lf 3416479) (lf 48932092846103) (lf 48932092846103)) (lf 35737953558569) (lf 14832738501) (lf 130307900350637)) (node (node (lf 14966595743) (lf 14630920282) (lf 14966595743) (lf 14966595743)) (lf 33539064504365) (lf 122609976631447) (lf 2072701)) (node (node (lf 1035927981128999046) (lf 136351925076026) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 106115691389089) (lf 12839492372788972978204) (lf 3260685)))) (node (node (node (node (lf 1335431) (lf 3178785) (lf 1335431) (lf 1335431)) (node (lf 128105521225897) (lf 119861129461846) (lf 128105521225897) (lf 128105521225897)) (lf 5033746499) (lf 1144036915530088606)) (node (node (lf 14161240211) (lf 3391835) (lf 14161240211) (lf 14161240211)) (lf 93091568025198314593222676) (lf 128107668906181) (lf 8121032805)) (node (node (lf 1269787) (lf 12885426181) (lf 1269787) (lf 1269787)) (lf 106115288719529) (lf 1728595) (lf 1007735)) (node (node (lf 1335331) (lf 17046896664) (lf 1335331) (lf 1335331)) (lf 103916399665309) (lf 14564384921) (lf 17181958334))) (node (node (node (lf 1237127) (lf 3473717) (lf 1237127) (lf 1237127)) (node (lf 128655344099490) (lf 138553766936676) (lf 128655344099490) (lf 128655344099490)) (lf 11953832472922519257092) (lf 6778806307)) (node (node (lf 6641530511650192507012) (lf 3506533) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 31339772796951) (lf 120410282221763) (lf 136904835899593)) (node (node (lf 981871590655615122) (lf 16912449541) (lf 981871590655615122) (lf 981871590655615122)) (lf 7084382990303170461848) (lf 14564352197) (lf 8121131109)) (node (node (lf 55528088969251) (lf 105565196386356) (lf 55528088969251) (lf 55528088969251)) (lf 9298023808193998979228) (lf 52232909840411) (lf 141304359002305))) (node (node (node (lf 1679505) (lf 3375425) (lf 1679505) (lf 1679505)) (lf 106114751766697) (lf 118210990497987) (lf 64328745918501)) (node (node (lf 118209782210711) (lf 3408249) (lf 118209782210711) (lf 118209782210711)) (lf 105015642742935) (lf 6241787981) (lf 1062978719843958954)) (node (node (lf 12684861595) (lf 1917063) (lf 12684861595) (lf 12684861595)) (lf 105015911276715) (lf 47834326425623) (lf 141303956185273)) (node (node (lf 125906229502117) (lf 15436529718) (lf 125906229502117) (lf 125906229502117)) (lf 1581121) (lf 999920078253867162) (lf 3449251))) (node (node (node (lf 1450129) (lf 3457353) (lf 1450129) (lf 1450129)) (lf 12148170899) (lf 48933166948361) (lf 130307497435301)) (node (node (lf 84628054252200188107210772) (lf 3539325) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 66524279136297) (lf 14027448523) (lf 139104127590573)) (node (node (lf 12819095703) (lf 16644186232) (lf 12819095703) (lf 12819095703)) (lf 68723570860061) (lf 972895731106496662) (lf 114852675792889672658419804)) (node (node (lf 1333122668064743460) (lf 117660629778496) (lf 1333122668064743460) (lf 1333122668064743460)) (lf 141300197744801) (lf 139103053766861) (lf 3227925)))) (node (node (node (node (lf 1597603) (lf 3178789) (lf 1597603) (lf 1597603)) (node (lf 8560118009301034123428) (lf 136353804124246) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13624713411) (lf 6376104017)) (node (node (lf 29139004497941) (lf 3318163) (lf 29139004497941) (lf 29139004497941)) (lf 103915996995733) (lf 8560262142083443769540) (lf 66527500738601)) (node (node (lf 1270064574820999186) (lf 14362001413) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 136901614297257) (lf 6107586627) (lf 1007715)) (node (node (lf 11208532131) (lf 105564391079976) (lf 11208532131) (lf 11208532131)) (lf 106115557138605) (lf 16711885001) (lf 2105473))) (node (node (node (lf 40134926082057) (lf 3408183) (lf 40134926082057) (lf 40134926082057)) (node (lf 7315365933) (lf 16913318012) (lf 7315365933) (lf 7315365933)) (lf 13758931139) (lf 15369789635)) (node (node (lf 47832446984211) (lf 3441009) (lf 47832446984211) (lf 47832446984211)) (lf 11437512781245968695318) (lf 129206509461699) (lf 1117020816129425608)) (node (node (lf 1286173) (lf 1187975) (lf 1286173) (lf 1286173)) (lf 9150449853405299277976) (lf 14161584277) (lf 7852564533)) (node (node (lf 55528894308389) (lf 125356405981236) (lf 55528894308389) (lf 55528894308389)) (lf 106115691372703) (lf 104576584816600607743361050) (lf 141304291885248))) (node (node (node (lf 1417373) (lf 3506497) (lf 1417373) (lf 1417373)) (lf 1466419) (lf 127008023060679) (lf 107598382910851810972958756)) (node (node (lf 7896026205551489900678) (lf 3506553) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 828762948696850582) (lf 100344827939109294114947140) (lf 7315693645)) (node (node (lf 14832378013) (lf 10201735192) (lf 14832378013) (lf 14832378013)) (lf 855787295844221098) (lf 103367511432038939215151126) (lf 140754200363192)) (node (node (lf 8412526040113556504708) (lf 17047142454) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1441222253865304096) (lf 1810525) (lf 3383707))) (node (node (node (lf 1812111379) (lf 3195211) (lf 1812111379) (lf 1812111379)) (lf 12550824099) (lf 99135754527523827993837576) (lf 1062975421309026468)) (node (node (lf 84122774184073) (lf 1187845) (lf 84122774184073) (lf 84122774184073)) (lf 66524816023605) (lf 14966972619) (lf 1135037413930401964)) (node (node (lf 1318945) (lf 98966247473176) (lf 1318945) (lf 1318945)) (lf 68723839311917) (lf 5973401673) (lf 114852565098911132447113276)) (node (node (lf 97318121824421) (lf 15705047104) (lf 97318121824421) (lf 97318121824421)) (lf 141300197728417) (lf 1135028616763637916) (lf 3211543)))) (node (node (node (node (lf 172037) (lf 3408169) (lf 172037) (lf 172037)) (node (lf 8560118009301034107016) (lf 15436824666) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14161600707) (lf 6241787937)) (node (node (lf 99516071190675) (lf 3473761) (lf 99516071190675) (lf 99516071190675)) (lf 101716973625493) (lf 8560262142083443769480) (lf 7047028777)) (node (node (lf 102814874558611) (lf 15301640197) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184565) (lf 1728707) (lf 811059)) (node (node (lf 11476983971) (lf 125355600674856) (lf 11476983971) (lf 11476983971)) (lf 139101174472861) (lf 1117012018962432152) (lf 1056893))) (node (node (node (lf 110512261243017) (lf 3522871) (lf 110512261243017) (lf 110512261243017)) (node (lf 15906218155) (lf 2081002) (lf 15906218155) (lf 15906218155)) (lf 15369576645) (lf 15504007331)) (node (node (lf 100615582834835) (lf 3539313) (lf 100615582834835) (lf 100615582834835)) (lf 101717107957927) (lf 1053955576194228418) (lf 1117020815994978472)) (node (node (lf 4093911069) (lf 12214919222) (lf 4093911069) (lf 4093911069)) (lf 11585104750433446281242) (lf 14832672917) (lf 2039929)) (node (node (lf 99517145063587) (lf 138550545711156) (lf 99517145063587) (lf 99517145063587)) (lf 140200551866551) (lf 122610379350171) (lf 3187075))) (node (node (node (lf 1302673) (lf 3227973) (lf 1302673) (lf 1302673)) (lf 3557187603) (lf 127008023109831) (lf 128108474425541)) (node (node (lf 13745439023113) (lf 3219847) (lf 13745439023113) (lf 13745439023113)) (lf 35737953558581) (lf 15906480331) (lf 68726792429645)) (node (node (lf 8117414157133615939732) (lf 12483436602) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855786745484361882) (lf 119311441748119) (lf 8389615707)) (node (node (lf 127005875314855) (lf 119859250413626) (lf 127005875314855) (lf 127005875314855)) (lf 106115691421873) (lf 68725718605901) (lf 3293449))) (node (node (node (lf 82814444134824463330082835) (lf 3391821) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 33538930286629) (lf 119310502125765) (lf 128108608413863)) (node (node (lf 101715094446217) (lf 11274616837) (lf 101715094446217) (lf 101715094446217)) (lf 35737953443865) (lf 5436448841) (lf 893009)) (node (node (lf 1297071879269613592) (lf 109961363914776) (lf 1297071879269613592) (lf 1297071879269613592)) (lf 95507501207548606221221916) (lf 48934106505241) (lf 141304224522429)) (node (node (lf 128104984289447) (lf 117661166649416) (lf 128104984289447) (lf 128104984289447)) (lf 9445602264933595545760) (lf 140202699612375) (lf 3424537))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x7b447f4bbf87220d625dec27105a92eee39c874497730c343ac4bb783e22ed647f8bb383be248a5d8c8d10f9e2ebe42983d2975b110402e4bab8042007434e8b3183da2cc43a54ba984d20c3416a4ba786ca1dca5d2c82f03e22e8e3e8882297430d841e94b9f8bfa2e7625c85d497371ebc3c64b998f5e1e3a5cbc4370a812e5647b801b0f5e2e4e3c38785172317cc2fa8b8f8dde01725c6c6ab17170ca43ab4b8991fe2e1e0ef8b85861e0b625bec5ff0f292d6e3b98b39919e2c1e47388e494f3245c07180b1167224ac5ad87050e1a248c58382b5120e05f4487831314f2240c39b8b7c94f323dc479801b15fa2dac0f083b714f201a422f858d0add2dbe31986a30d052c1e58388ff0042007441a87d7103a07b25adc917167224ac071810f01622dbc5ad8906970716343ad4b5b924605f4487893306261ec41dc82d50e522d6a5c0c58d0eb12dc612d828a96df008400f801d16de1c4438a893312462c1c47f817d121e1ec45b88903051620ac3e6881f03e21a345bfc58d0ea92dc618f8b7f0d1a1d5a583c6ab0b1a1d6c1948b0696df2dbc47f8b7112652dfe0118021003a07c440f87cd115219645bec91f0b1a2dee351875a96e32dc448188f711e62de440e87d7106a0ad4130890b15da181c56f817d1522243a5bcc021003a07b25bbc31f0ead2dd628d856e96e716443aa4b6f96e2240c49186ab16de24ca5b8c021003e096414582b5153220a25b7c3230eae1ec45834b63876a2a4259cc91701ca038c0588b39120e248c5b1872f0e62247c481863316db146c5b3c2690e552d8e010801f16ce23fc5b1893302fa243c1dc8b6b12062db438a828a96db008400e882b0f9a207c0f886a1162d2dae134830705a92da618783b905b12d9e0ef817d121e0c3c5b2cb0905b12d7e47b88f300361cbc398872d123e240c497826906122d140e681db05460a9c1d083a3014a017400c84410dda18dc33b4b39967223fc39d8b5f0fae20d415a870d16c71a745b0c021003a07c43a38b319662208a5afc021003a20745a6c69d03e12ce639d8b4d04ae1c7c12c82611206242c491817d121e0c6c1c28b3896af1e943a24b3991e6006c15182a5039a06fc052891f00322ce422e86951602244a5a6c73b11ee006c15a88350fae23345ab868d169a248c0be890f16be1cbc398872d123e240c4978633039a0c6c1cd867305561bb437780ad00b92d7e00d88f303ba29e43a2879712662d6e47b88f316b62d76303860900d12d6e47b88f30ae6117c0348b5987761e4a5a6cb5712462d34347891e96af05dc47b801b15f21d2c3a389030f2e1cbc396891f125e07343d3890f07360c6c20282ab049e02b43c286ed00b92d563e688cf0e892d4e23b891296a31cc45a44b4f8faa20ca5a6c68d0c661a125a5c39d00b92d2646788e7168f20ac1454b4584d20c2416b4b438f661d625a0c7b112652cfe191875a967b2b0c4174b3b8daa247a59cc02300421cbc32c8adb0e8d2cde46888d3116d2cd62ff857294db23cc00d872f0e5a247c49781cd0a36162c21f8a6d0ce92cce2ed8772966322ec46a4b2f91e6006c596c275165709cc00c4b298f662c9e1898756850b0a14386828e964b04543b1811696471f5c4204b2191ee23cc1de8068963f1ebc3c14b1d84b6008400f828b050a1cd41b1892f121e163458dc7b316330c4c3ac4b1792262c5622b8b00962710fc2504b1190e22092587c6a30ea921c63e98870961b1b8c3c24b0b8b2e1d52584c3b912652c1e0be890e960b115c3434b038bae16c2580c51b0b1615ba56ccad910552bfe1cd840495fb09a418682d695f71ebc1cd878495f31cc43a34af784b60dac1434af589ce0172579c15d0bee137427586ce95e3110429e82a907322bbe1cb805c95c313745704aed8a3616342b64aeb81ba0ada574c87511ba2172573c2270da12b960ee86ab0d0d2b8e31f801895c3137c3c14adf878201a256ec6390e552b6e4548ad991ce233a56bc28715ab06ac33b4ad381121caa568c3c1159f18243ca4acd8a421caa565c09305152b260ae8358958f04ac2e74ac591aa194c561c7d111592b0605a82b6957f1efc4318448957b0d3c3954abb8c0a180c0344ab98c761caa55bc6770ce21ac40e84ab58a5614a400c4ab38bde0172558c39515292abe13b827900312ab636586d10496137c02e4aab8f4e2aa654d8a6a954f1f5c41a82b4954b12ec3684aa38c861b2a3f1c0490f861f8a3dec7bd00092a8632084bb0d9d2a7e320864300312a7600280490f7a23743f04a9b856a233454cc8f110692a5e3478654952b1bac374805c952712e430185cc952309ac1c28358951f1cc41434a8d8e4e29c2545c6d515130dd43b84a8788ae15aa542c44d150712d42134a818ede29fe3e788e894fb106c20b86c894f70c54085474b8e961c143a44a798a4a149c00c4a7783ba1a1a53ac0c70add29ce22b868294e3077c3434a6f859a1a2a536c7270c6e18e400c80a505521dfc2a24a6b8e5e1a3c3a14a69838e09bc14c801914cf10e42a34a658e52147c29080ab0032298e0df82a694c302ac2a34a5f81560a9a52ec2f71389296e4e28a598602264a52bc5750a8210fc52ac5790b0627fa529c2dd0546294652789c505ee26aa527c2e505d626ba526ca3514971a3c5144a498af22842523c02701060534096805f00b9) (ReplayFast.packedGroup 6 0x1f4c46b8c1d0e8d0cee0878abb121e2f8c0878abb121e1c6c3838021003e007407a87fd0ffe20043e687cf0fa220ac42988230516240c5db879707aa0d8419d8c2912151f0e2bd8001808e2c9440487c30fee1c3c38380e3003e007400080bb03da2f6449582f101ea200c3e988d716ad2f660f68047164a20243e187f7000202ec48b80e317ea0b8c1748903121e2d045ec4bf5803e007407a871b0e1e2a9c3fd41ed81622fd2023c0e30162011c05a89070af607b4610892a984f10fc3384c219842243c6138c21121e043c00f801d01ea1ff43e6882b172a240c0738b1d12160d84614cc171265309e17e8c25972a240a611c3b916d5308600f801d060603d440187d311ae307c60ec69d183a23fa60fc7a90e9530765af8bc0983329fc41641ed808e02d448380e30af602c40f682dd12662f8c48783b917520b6448182f917692f8e17a82ff120623fc5d98afc8cb7240c17c8bda8caf195c384865a83db008400f801d01ea1ffc40087cf0fa2214c4118be3176e240c58e836112663064487831307720ff40f682d8977b0ec45de4c1b83be1a125dbc021003a2bf418687570d1a2eda60cc10f06c2305c485836506c624bc4818269061a2ee43c3853b0549305e13883bf06b12f8e5f18c159682243a5c0c6a912450ac632c8c01103d011e48b82b1008e2e02609c90f172b2c245b54b81926623dc479878f078601a45b8c6070f19039e010801f0e622dc2023cb8101ce011c00082b1055a02ec3fb87c31012045c08a80e301622e54608c30505fa23fc4818c0f97662d125cac797003e007407a87fd0ffe200c3e687cf0fa6239442988d717c6243c49983b90f5e2e545b5892f0e0a240c1b58b32981b23fc603c1df16892e062c380e6963b008400f801d01ea0a1456f87fc81cf24ac023800105620ab405d87f70f86202408a891701c602c40738b1d05ba301c5c04c0b8c5230263e7889c980f2c745a0890f05ea240c5d489330f162bb258ec01f003a03d43fe87ff0f9a1f3c4158853163a240c5d48c070b1a2ee2603cb090f2e243c1ea8365180b24bc5a9c7ad1265039e495804700020ac415680bb0fee1f0c40481170b42045448b80e3016215d40738b5306261d6418987b10b0a244c580844f15da13e45978611076e0b525a9c5751256245c4878b531772240c58e825b06c62fb641488418fae210419e4b53921e24cc3cb8b5317da24bc5d4836512060f5458e8a7995be2142158c917120e29e4158890e972b1d145ef872f0e622e544974c03803202940484bff88ae248a5fcc31f0eb12b7e473882a8563038c5fc82b115bd2e5648f890307362e5258bc50508f50ac60588021003e0074382871505621cec491892b162e03d43fe87cd10560a2c4818bd9863e2e0256fcbf901c6043c56f8bff05da0bc447f8bd91255300647388a897ff007c00e80f50ff61f5c41a82b504b20984481890b16c624ca56fcbf90aea039c56f8021003a1d643aa831f06521a3448188ff04b207c415a881d953220725fccbf90e762d044954bf98f2e038c00f801d17f224cc3d787b1125e24ac1788bdf01ea2ff646b8bfb9146200a5fcc9330f622b7a53cc917016229e45facbf5122d2fde21f867497eb248c58bc585162d2fce21d854097e320d4478884e97df1f3c468480791ba201a5f6c5750f162fae28d856c97d32344469885297cf1ad459f4b538f5a2b7e2c3892a94f3241c17480e30162007c00e80f50ff61ffc40088030fae1f3c3e887d3106a214c43788d714f22b7c4978be317ca24ac011801d16a6248a5f2c73b0f3a2f7a5f1c79707b12f1e39d8bde95bf241c53689330046007456f873b124624ac5a9c58d0a3615bc3aa844508ae1a345a94adf91ee23cc15a8bc704c224ac4858adf0c0e2bb25f0c5ff0b9d2f1e3d48b9191ee006c1ea874506c21cbc3c287871722247a53cc8030fa6235c0878a79125e1ffc3e78853178e1e8c1ea4bdf8e5a1d125e3c36106ea0d94481890b175709ac1ac4a79978e29b649987970f5a24ac39d874b0e8a2eac346869b0e6223fc4898a6d12050b4646f880881cb1cc43a240e3821e02c407180e514f202d4483817d121e0b4455dcb0911ee23cc5ef892f0ebe1d8448d890b12662f4c55d879097bf2e644994bd184e22f42592c04700022c92168c90f120e05dc58482d097bb008400e87570d1a07c45edc8ff17b32e344914bd786261ecc3ab88f7073609a457e82a3080a07f41208250979f18dc28f8439095312a421342d1921e241c0878021003e0074168892b06262ea416a82d91206095c3948271165e242c5e7892f0e6a0dac145882b105a1f343e7881f11d22f5c20181ed8eae07fc0f64bd78f2e1dcc2eb85db1236249c25d85d2979f23dc3d983ff08061d5c1ce81ff04a10b4648789070042007c00e873905a224bc396879b0e8a233c46a87cd0fa220ac4118bcf16d6240c142836107fe2f5618781ec979f241c48782d1021e2f3c4858bd384e20b541f98358979f24bc39687390f361d1446787cd1056008457b8b6b12050b4647b8bcf0e62240c1cd8269060e0fec15182d1048207dc1284bcf821e2f245e28903179e095c12d890b17a30e2c1ac4bcf8042007c1458bcd90561f344678bcb8f4a2eea5e4c7af12652f1e3c78932978b0e6c18383fe97871d8448583bf12652f063d38bba83db)) (q (ReplayFast.packedGroup 6 0x7434e84758f861d0a071c00111f624ac41182dd172224ac0718b41121e208c38b87070162008c010801d163a240c17988ff16c21a343a686b10d6a247c48986590a0a22a43e6886b08f611d42bb844516ea245a5b0c92b10460b745c44b1d92562d04487882305ba000447d80b111ee23cc00d8bc30e9a2e045eb890717522c745ee482381c624ac00088fb10461c6c3838021003e2f542cd81ed12060a2c41587cd0eb2207c1968b7911fd22b61928756904724ac071871b0e2e1c1c0118021003e208c3468b6112060a2c456882e96c324ac5b08822915b1f444568659185d208e4118bc392562e263ad800111f6166c49548239256038c38d8707000223ec010801f064a0cb44818bc311fd038e49580e31046000447d859b17b1208e071892b10462ffc60a82f317112ffe16e80010ffa23ea5d9cbb305ad2d7e2ca875a9047240c071892b05ba208c3a6800116be23ea5f1c0ab02112f76022810b0212054c0b2818897af0b9c5c4cb1d11fd038e4958b891206038c5eb8737123e000447d859b185a1d525ebc00111f62e245eb890297b709644858bbd120d2f5e5c88021003e0c64196890711fe0964145882b0f9a207c5bc8bd58b361d525bcc021003a1a340f840e392562e2448180e30e6a30125a9c6710ef61502071c92b182a000447d859b16f2241c5ea8b8912061d6c5a987970042007c4978375050a038c41685d70bb61f3c48d88e90a3a2a2c2a0891f0872197c597872a96f32f543cb8b891206008400f8259051620ac41687cd0f9e207c47489330f5a2de4497875b11fe2a2c358891e97ab2e24481800111f6008400f8319065a241c47f825917870a2c41587cd103e2de2590c25712162c8416a40e38042007c0714bb791a622125dac8f111012e4e60486209713000447d832517122e462cd87589713208c5b0c74d000223ec1928b5f816223dc479801b163a02ac0848b810089208e00088fb064a1ff62cd875a83db0c943ac40018162000449587fd016a241c60881ec8cb717cc3c441ed8ffa02d44838001125607b4058865b121e24cc1dc8b6b12061cc44118bbb16ab1e5c3c7482387722dac48187310042007c00e88cf11aa1f343e8882b10460a2c12b8bd505a9196e3fe80b5120e000449581ed0162007c00e865b16be23fc3d4817d01ea200c3e988d70d3a1d2a32dc7fd000224ac0f687a70e72196a414c6350e551ff648b8001125607b405887fd05fa20a44838b91121e24cc1dc87a50e62008400f8b550e2a0a2c491882b0f9a233c3a58b2517112d563988b550e6220ac073890b177a0c3c47f8b2516c12e4617e87311722008400f801d0e2a2ed25c8c2fd0e622f0a414c00112560bf43988021003e096414588290fae20d4000892b10031cec15a47fd8ffa241c400890f01623092407c7f511ba203a5abc7c3183d2c963508b5c900300044958303122e1ff4483890303da02c400f801d164a1e9c40187d311ae248c3a58b1512261a8460647fd9206000449581ed11ee006c40087fd121e2d5c397872d123e24bc1cd8b9296af02c40f6800112560bc439d8b5711aa1f445db89168ffb0bc439d801f003a1ff449787a902fa03d43ff88030f9e1f4c42988d717212f263ea88d89787007c00e8b2510061f4c46b87a90e891ff6178801f003a1e743fe4801922e20044878bc3179224ba5e1c797000224ac17881ed01622f1c46a87d1176f21bc5848b5d92262c5e5ff8b009613008c00e869b162d29b6135838505452006000891703da2004497817d000224ac17881ed003e007407a88030fa6235c536465b803e007432d874490031e5c49582f1003e00743fecbc70cb7235c3e98803164900060f680b116ba02d448380010cb6200448187fd05ea0be45ed890e8ffb241c40089030cb61c6c3838021003e0074145882b0f9a1ff440f80f502fa243c1898bdc9003196c5d48bc3125e20045f18b09121d200600f801d176e1f4440080f502ee05f45eb890e976f208c5db465b8e361c1c010801f003a2d04487865b12060bd45dac28b10561f343fe8b248cb72ea45e18c0480032d7405a8907016200045da8be3121e196c0588b5d016a241c0008be318252fd61b5833e976b2ed45fa4c218a0a189a5dacafd182a0bfc5da4bf592060bd460a4b1d8d56248a000c1ed01622d7405a890700022fd458e890f1842240c189875718561cdc617c91f185b1a8c4914c2b86262ef4485825b0042007c145882b0f9a207c5ee4c2196ba02d448380b1000207b45fa8c13163b05f400f801d01ea1fec40087d70fa222344118bb712062c746108361125e1e1c2eb85eb123630a628885fb0b6930861ba8b1c97eb241c5fa87511842305400e801f01ea1ffc3e7885318522ea416a890304e22c741b1890a98531e5c1ea89330f5a0efc497836512152fd65fa8c2182fa305260ec7270d952fd660a801d003e03d440087d110461ffc3e788530f2e241c5fa8903163a0dd46024bf58042007457e8269061a1d6c1ea868d06c207c415181fd11fd2f6616e875896bb245c058893311ee23cc5ae8aec964b05f407a4abb882a118a413c30d0eb507b62bd81ec90130e6c3c347c391b207c419dc7d5104d0a3e469882081c70a3c023cc190ee50006058801f003a043c07180470e0e1c3c00080b5120e2aec48787c3067624ac18180f51006) (ReplayFast.packedGroup 6 0x1e32635c3610f1131a61918756965f2cbc32a4c1180de01ac16e82f11821319e56d865498cb07843454c6383c21a1a54bc72f152d31860be8c2098bf12fc2ea48598c8a1caa3eac7d510b1317605a895698b714143cf870298b3098415b4a7f94fe22aa62bc30d04d20a8a62ac7ab18a714143814c5180de01ac0ef8214989f175c2a44c4d885a194a625c06d00d6017c49b80ab054e040c137826901b131262eb8c4788521522622c6d30f11310e4ab82dd12de23443e7885318860aa41b0839b12c205f43d483d4988724dc47c872704da09bc00c842708ba25aa620c26d04de006261fc83511e21fea61ec36105451f0646f87c0987705f41ed4c39816a156261bc23307b530d612c82b6986701bc03682f705ca303c4b04c31812e0a22617c36307a930b629d82a898570bdc12d8363151d309635686828fc31f840244a819502234260fc3b50801304610e81df12b91efe356830512b11ef63df87bc981f25745ffc3b908052f761ba879d0ee52e7e2918b9e97031cac2118b810b821e0a43acb3d0ca90ea646e8874874f0ea402b83a697b7065c16382a697b314742e74bd7811203425e6c30f1793077c10e4b4b873e2d2a5e1c4e509c219c25d9c30f05a52e565168691149a115c5044b8195c212f25bccb7513321a4c5014b758d3e1a444cf4b25941a1a645184a6594ca1bb43778b2496bb1a34014802b122a1a645abc925168f24845a0c6330ce92c96411805d15670e7c3c34a658f061e141ce882291ff163450d48f382c605bc20048238be22aca23ac3b90f21038e07180b114ca23fc411890f11e611d258ec39b05492c2622a868288eb038c3d280e308ea245c5ee8b0914ca23fc39c8021003a1f0c3a449138e4a151a479c2ef05f63094483447588ea1e94071447596ba299447f80e308ea038c53288ff11e6244c3508b5d1046243c0588b25163a1d2a592c0e314ca23fc3508b5d000223ec0588023003a23543e8886f08ee111458b4b1d85de2e52479c00111f6164c5ae8a6511fe038c479847592060bec23a48f39046243c532800111f60c745a0482381c61e9c47980e314ca23fc41189130d420c04010801d16612c5e2c78b7491e7208c489858301c5208e0718b17122e1ce447989030e62299447f83010f4e208a23aca6508ea23fa479c0e314ca23fc180800111f6008400e859901562c945ab88f300361a3458e4b2581c62c5c5bc4b0997ae299607180b114ca0b745848b4696431c9c3454b0994ca0b74590891301c62f0c48b8b25121e2e043d28b089703038c00088fb01562eca584cc0f01c615f439c8b090e812c9653280e301620bac5ff4a659642244c0718bc3122e15f439c800111f629944818b25121e0c9c34d8bda964b038c53289031642244c5e189170afa30ac48387a7000223ec18a80e314ca240c3988b2112262f0c48b857d0e7202c4010801f164a1d12532cb211226038c5e189170afa1ce400088fb064229944878c0f01562ecc584874694cb000447d83211786245c590891301c623dc479801b015629945c0872f0e5a247c49781cd054e0aac137826d07460e8400c805d087217cc2a44b818f4e15f439c8b8097872f0c000858f11f520ce4198bc90e852e565ca89069787038c5e689031642244c2c18bc30162146c2b78c1105ca2f62608c0e31642244c2c18bc30f4a038c0588b4917b330444834bcd9642244c07185831786000447d80b111ee23cc00d80ab14ca041c2a285470ada055c273816700ba06240e4839705552f0e071800111f60b741908327062a240c4878c2b120d2c8600088fb0b322c825e0c73105ee2f02590cbc316412cbe56d8740964302c460f8903162e245c617800111f600fc08480a101c61ce45e685790216054c590890f17b60b944838b2f08662f6424e4b2f91e6006c5974bdb81c61cc40588021003e1d1c46787cd10560a2c0738bda979b000447d80b1007e307c4818b17122e30bc08480a101c623cc00d868d179a0b944838bd9093a10cc597c019165e304a5eccc1f1206000447d803f01622c5c48b8c2f021604240a98b21121e060c5ec8922979b000447d803f0162307c4818b17122e30bc085810902a62c8448780e30af21cc46168907177a242c5e680e6985b245c2bc87a516912c8607187a916412f6647b88f317b12c8607182f7079e1ce439888f7031215e461680670e8a241c46c8b4f164130be071800111f60b741938315121e241c616c57918571ea45a44b1781622c5a60fc00111f6166400088fb064200fc0588be2982b093c10f4c1383b60b5a608c92303be117459782d6981f1a6c0714c0d8e520b52602cbef0e812ffe607890697671cbc396891f125e07341cd82aa96cb22ec4374b4792060bdc172890f120e248c0ef8b64964b233c3e6882b0516095c5d94b2181c61cc40588021003e0a2c0738b2088eb038c39880b10042007c592874b119e11d43e68715168d2d263988021003e1cec12c8b490e892f760718b5d16f12f6622a806888eb038c3988021003a11d25ebc8ff0d3a038a5aec0b101c6160c5ae4bd583c20b5a5e1c6ad12452e26340872a97031d14584c8d50fa221bc5844b798af2245a5b0c24700b92d0600088fb016223dc479801b0156146c08485470ade120c0224b1d8d2e247c4918633087e19d42a381c70a42147c00c48238042))) (q (q (ReplayFast.packedGroup 6 0x10fc25085750b322eec181895699bb2ed444c4cdb99b21e7c4b84cd98582018402f85eb0c19335e65185568fa71f4c41e82b899ab0b04030805f0c250b06160897299a732e44b14cd18e5a29ac36a8a8099932c4c4b14cc780be24dc07c808101a1330e3b981b711de2d3c1434ca980da01ac16e82e505e2256c4ab858f192302ac0864c43960e226a332c06d00d6031c237c31902150b0628d85d700da01ac49b804f009623e42ff85f7058219944ae846f12ae163c0638105014215bc4b58b2b95c61174595872a88df19944ae87050bf211bc4b787a50b0e25ac64889630d3631d444e87cf11a21d2c16e830317fe2582237c7ad0b1a1d6418b846f12b11996382873b188625ba160c04b009e17fc2fb85f90bae01bc0368665188625bc3d28cb912c6162c1608ca912ba330c4ab8c8d0b0e0bc44b087af080a0d841cd895b0e8a096446688cf11a21f5c3e687cf106a20ac44e862315d60a22661c58b00e201b4035810b021a15a4657c53f093132a6036806b17fe25846468cae97ff01bc03687af17fd32462c5851b00e201ac49b88f908ae2c5424c80cd0866006457182730e550b062eb85f90cca012c02785ff0bee310c4b78cb912c6162c3d2851b00e201ac6548c91198e330c5808499019a0b0421f872b15c61ae2663c30f062a2584646895699731e942c1869b18ea30243a04ca980e201ac2c58ca79986127a648c2dd0bae012c02785ff0bee1994621896f0f4a17e4346874311a21f3c44e8c7512c6162c2eb85f90096013c2ff85f70cca310c4b782dd0f4a1a343a188d10f9e227463a8963119e1f344548c9112ae161c3108cc30a3601c4035805f126e2c0424c8bd7085210fc39589690c561bfc3294c918bae17e4025804f0bfe17dc3328c4312de0b743d2868d0e8623443e7889d18ea258c46687d7106a257428d807100d624dc47c8cc31602126405880c1086600644b686430e56095c15b4c758f4a14142c186209887146c0308937009623e43d6858d0eb21d542378959065a1ad43588323062e1aac621856f1576118c2a38015015d310e02f8937009e23e406880150102110c2a3446f88de25aa410c259050d1f4608785b488df1eb42c687550d1a1d6416e851b0bf2012c47c8cc10d46258c4b4850508de25841898bf9065625744ad8957036e09642c280370fa220ac3e6886b08f611e421484450a8e15bc04080ae8fa3013c02688f9050e0a2c1b080930f0a151c37a8443082e2ae400b8ca88e93024c664446f92c614143d687550d1a1d643d58749116a22dc45c87cd0f9e1f4441588a91042227c312862108de05f465c446f92d2258c0f587550d1a1d6416e895d1886255c0f6895b036e096414381f506c211bc3c286d30cad1d263d687030da61d22621c7ab079e258c28280db02fa16141978629198e227c3c287d10da622e462a46658096013c2ff85f70a36175c332896f0f5a16343ac87550d1a321c4b4873712b607b45fc895712c205f43d5896b1982258c66385050b0a1e1431486d314d3329c4504749970225b2332c04b009e17fc2fb851b00de01b4030893711f21cfc39787a50e6225a44ad8cd112ba29a43d7839b080a0c746488cb10f0a1994149829512ae1b8c137826d0b0e130400c87490872310a534c5ff0096013c2fb8cd10a36017c534877b0f02199413583c50f1d199649b88f90e562b7431b86650032300e05282a894d317fc025804f0bee334428d806f00d624dc47c8c030ac629a43958add0c6618dc0f48019014a03042a3865f0cce086419a82a694d3146c49b88f90e4e09bc1368cd514d2006420b86769807012c02785ff0bee146c0268c030c6a1cac135826d045231d2601c5ff0a36018402f804f0096130466a8c0302620e44669878b0f09335628d893711f21c9c137826d003210e433b84270ac229a2601c93711f21cac56e86371805334e026826b06ae2b741154cd18a36017c49b804d009623e4134872b15ba18d431b822b00320294066809102620efc1c88356999f01b403582dd05d60c0c4ae8957018e163c0854ccd818e2c5a646c5871919332e19880ab066933262148546998f013c47c8291053a1cac2a3841b088533162ca81ec9987115c4b54cc180e201ac22b86a90b22127a65fc5910eb532f60be8622997714143104cb98632255a41cc8d3107132de036806b018e0c440854cb580da01ac16e82fd195d32ce31d86c8996301bc03682dd05d62bfc4b04caf92ae32b6063810a99571b444b64ca98e4e01343c786d1069e08a2653cc550fa622f2652c0b518f2328e15c8ca19112228c41e4c9f802600543224c9d92d62ae44b64c9b8842106c24d4c99953e25b2571c93711f218f45714c9784d23256319872a992701b403582dd0606042c4ab4c9180de01b41cd8c8f880a0c6c34e8958981f01bc03682dd05e2303a646c30302fa1d143118c0998122342645c96b0d4625a2644c037036e07d263cc73d18f1321e351896a990b1aa44b54c8382fa1eac3114c8180da01ac02f893701a60364185810c98ff2ed44664c7d8d1e25ba63dc36312bd31e605a855698ef01b4035805f126e041408682c5011603625c0c061009a1e3c3c687850f0631d41a38229034a069c5c086c898eb018402786cd0d9616f421284bc98e701bc0358317179131c6295812c98df17ac2e64c6d8bf2) (ReplayFast.packedGroup 6 0x25aa642c0b1056d2f3639484bb15420d542ea4b9385821e523e7c6d50ca50b062eb805f126e17e4160896519aa336c5e6896f17262584642895d0f9e0c341348cf112ae322c3c58ba90af633a405880d31132226c05287d70f9a0a9444088e519be1c143858556991732144ae87cf04d22f344b7830d1726335466c804d00962ee429d82a50756321e1df878e8f9f32144ae8b9319aa3364027804d0096256c1d787cf12be305c2df85f68f9f33644b88b9312c20dd439a8c8512ba2f344b78cdb058225942fc85d7174e096c47288e90f9a1f3c44d882d00da01ac64586210c4614140be896312ae165c6434c8b80da01ac2ba857b0aee255c4b18c8786321d6c08686b5012625641798288990b2e4c4b08bcd12de336c66c897119aa0b044b285f90bae01b4035806100be01340258c850f16183428e85bd0b7e322c2ba857b0aee255c4b18cf112b60ebc39a837504b20b7c64388e90f9e20b414382890126151c086843f065a25a4680c1b712b1322e4b08971191633a444c889b0fae1f3444088e519e2255c63c870b0e322e9c3b9895f19fb0d845d54cf180da01ac192859b192133a6036806b0c42188c282817d12c6255c2cb83251921322e39e896112e201c4036806b009a012c4ad83af0e6a0dd412c82df1916321c47188e511d21f5c3e687cf1102226c41686210c460a24282817d0126258c4ab8597093e041422280b10ab5321e5d3877912be1b4c1ac896d0e4e1b22642c2c112ca1cf45c98961179a25bc66d85f90bae321464387550eae166c67482dd12ae1c8405a817d0c4622643eb8835056d321e64285d70bf20b044b28cd912e2336c5e6896f172625846788937009a23e43468c8b12b633f41b0836512be09ac6818d010f9a22a464389670a3a16fc395835d0c56069c1158635153e25a405286d5055206ac32a4c8799e214443af8c870ede1b544b44d01990a2e4c4b08bcd12de336c2fc85d71a01340e6428b9312c22f344b78cdb0bf2175c47287cd1a03226c31086230a0a05f44b189570b2e07b267eccf912b20b9c67b8cfc99ff143c3954cfd99e21dcc3bc87190daa321c4b44c8b8d1a0dd412c82df19f22564645828719f720ac3e6881f03dd33e6355896a991706dc6454c85858225945e6896f0aea1d54642857712c533de47287cd19eb21441e94cf18e161ccc39a896912b6321c2ba875503da1abc4ab857f12c5321e6748c870ea933a62cd895718bb05f463c8cdd0c452e4e66a8bcd12de336c66c8971058225942fc85d70f62334c4ae8c5d0e161cd44ad8bf90aea166c2cb895712c631e42828b931109317666a8bcd12de334c4ae87b119b633644b882c112ca17e42eb8ce9076a257c3b0826118ba33ac3b9895b06c20c7c6764c5d91c623943eb87cd106a226c62e87590aea165c65d896298bb1cf416e832b18ba0ada674ccd5179a25bc670c7b10f1d337e1b08cdb19b225c42eb87730ef21d7c36986d512da259c4b4863519c5334e3d8806f00da0ee41898402979b336c66c897119aa0b044b285d700be24dc3968cdf12c233846748cd312ae2f3446887cf11d233d44ae8c2301a6021c6784cf58582259466d8cd912e21cb466f896119c233a46698957179a23343eb8881106a1ce42fc8c7905e202d4679c721056d33c6037806d07720c1c54883fb12be0d843b08772979b1ce4037806b19921d0417883050d1a25745e6895899db01bc03683fb0f161012669cce119be258466c89710e5a0b044b287390bf2175c036806b01560c74086859919a533a6036806b0aea16044ab80ab063a0432670c2c112ca15e46704ce786c21dca670ccdf12c233542eb8cd912e2336c396895b19c2233c3e688e519d223443e7889d105623343eb88810582259439c85f900c2017c3068cb90c4616f42df896319ce257467687190ede3344369896912da33be31a86c899db0b044b285f900e201b403585570aa631e4058844512ae1664657ccaf0209339e4b8895b19d6257c673831112ae305c1b087730e321c6c2ab80dd051133ae3b0836b0ee5339e1dc897100de01b4026804b0806339c1fd4ce992b6338446787cd11ca23343eb888119be258466c89710e5a0b044b2873919b633542fc85d700de01b4030805f009a012c16e82e5186625743c5860d07f615e42df8ce786c20eb43b98bd30e3202c42ab4ce199be258466c89710e5a0b044b2873919b601bc0358cc905ca0bec4ae89590af21d043468bcd979a25aa664c73900e201ac5dd8a6b0e8615d42be89690d1a332266fccd912e21cb416089650e72336c67088e50f9a233c673895b05ee2eec5358cde99cf338447287cd119e33644b8872d0582259439c8cdb0bf2175c2bc8cb9191a2eec4b189570b323202672c04f009617da66fc7430afa25a43468cdf12c532061758303192625744ab80bf01563202670ccd912e21cb466d85d700c2013c5d3895f19c21dbc5ee86d30daa256c4b4896d04d618d467186c9097a147c3954ce38b7a1b22670c5d719b225c466d872d174e257c16089650e7217e4036806b009a23e43af896d12ce14742de85bf197232344b189570b3233843bc836106ea256c055826b021a151c154835d064210fc0cc81d299c31664038806b009a23e436986d512d218d421f86cf0a8e19dc250822701561acc0e84ba78ec22e9a66fc07100d6)) (q (ReplayFast.packedGroup 6 0x1e545c987b1057a0f12605c5971815345e3518d17009a013c37d896d0c76038447c89370a3a2aba68cc2710e552ad60cb8ab494ff1ccc3cf86910ede29fc32a48ab91a622aa688c63b12d91996688896f0cca345e16088848fff234c3ff4d1590de234420e85d499331ec43ac46659a2225bc160866500be25cc3ca878d0f622e4c1e24a9f84b21f3416f8d0e8ccb2594688896f01c2148c160804b11f224dc2c68aed0ad619940668973153e02bc2a3841511a232643954a9f81c2259429182c11a2225bc2b5805f009623e449b8061009e2ee41348b930e5604b454f842118bd344e23c88e910db234c4364d1185962592543c58b150d343e4748839056d340605282a4907f216c41f4aaf8e561b2436584bb034a2aba672c0b10ae533260588c34998f255c657c0c712b90b2e4b6897312d618ec07082cb0b16258c34d85eb12e21cb43cd858f0aea1cfc29182c100be24dc2eb878d0f2a1eec5c983b912be257441a873b0e82233c4738ae311ca33ac4ad4c778d8e0d7a607c1cd04292cb602f804b1657023409648d191f224dc596486f80be012c1388275025920d600a845d01a215ca165c96b05960b0407085230ada03342b588f9126e2caa165c82b12e21e6439682cb01c20b044ae873b10de25ac41a8ca90e8520d6291856b08ba257446688f1106a25b431d88d105ca2b8c4ad48d192da02c4468895c95c723e449b8c410e55234639d82b704ae2ae2440c32707f521be0708523058215b2415c5eb01c10b2e34d88d112c50386165896901c2259c160807100da01ac2eb8ce5181e25bc39787a50d1e25cc41589650a221ce42fd857919721d0463b8963119a255c47888810aa6155c22280b1195d20ae67282c101c20b2c4b48c0f12de25cc347872f00de01ac47c8937009e146c664856b0ada25ac543845d12c6110c2c1854710de024c04088cf15c60064473872b1056095c0d0827304da066c663895b042a34041454d0d87220f12607c2c1181e33943d68972997715dc65d4d0b99e2256a684c1dd0d090b2e025804f059617da681cb390e8532d66548cb512b9333e3518684994f16243a54c0b8d5e2c4a450cb1312c51f361ba87350ee50b2e16587cd12c622844b948d180e201ac3468ca691430b2c684877b0f2e340c4b780e112ce0b04038806b11f224dc3d78961087e2c4c24c868d0d6611144ac83011142259428885fb0af2154c63f874a914310fc28d844f0ada151c04080190c722b740cd86768597340c4b780e105821cec39c897312ba25944b587950c66146c2b682cb0e551f36681896f0d3634243bf879701c2259c16085d712e61ebc4b0858311a2146c66787950ada1d2c60580b1119a255c47880c7106a257445087cc9a130b046074b1380e201ac5894d07888a154a681cd0312d9341645d88b89a07013447c8061009e1b8c31a86cb0d9212f400b8417084608a455b8c8184d61caa557caaf0451234634d89650bf623443a58bc11902256a674c26f0e5532c628d856a991f18cc0e686a70ce921be3a587470f4e21bc4b04c0f8f1a25ca57fc06f00da0c7c57f4af98d4e19c2540c2dd186632c44ad48a995021d02070c57512ce01b4035804b009e175c2fb853b11520384081858f0b32166c16e896512c625bc2fd87390d3623443a58af90f52256c18e896091a32344469889d18e9038645482c101c225bc442cc8b12e503863d280e090df1cec641895c81c325cc4ab85390a5a15d4160806f00da175c0708ce90b16259428885fb0e72221407288d312b62274311817d12c21ebc607839b191e1d2a070c57511aa23444668c771176234c478896510de227441a858b12c615cc664869b0a0a1114605862908f21e440be80e112c2320c1da895d12be1cec62c4c77919a23c444088d111a6227428885fb18f2188c4ae817d18ed33a639f857512c6167c34d8cc90e95337e350874a910b01c4035888511a2154c222849b0d1a1d043a5872f060a25a43598958915322a44b940e585fa0392454c52d0aea0b042eb88a90b16163c2c6896312ae25bc664878d18171a6c3cb87af0e962584468850502fa302a66dc17d0f52188c66ccc090e9533266548ccf12ba31de641896098230c1460889589153259428885fb115231dc39c896f19171eb43c64c77990625844b280b10aea155c44088f1113233243c882cb0e5631dc05f8c8a999315d43cb86210c4605f428289570b32258a641c7af08e931de6418956915325942fd8511016215d402f893712ba035c39e85990b36155c4b1896f110223c444c8c7491431c3415b47d7914622823e6c95d05d61cec1608cc9119a233c3eb87cd106a22044548c7719b225942b680b1056e095c38f82590e56256c66d8547055210a40d5866712d21a3c32c4cdb80be24dc05580a501a133662eb807100da01ac2bc85110bf632342ab85531972255c0588445195e258a63bc5d70a6a146c63b896512ae17ec6464b93809e012c5c985f699931d0c664869b12d625944b18a878a362a1a5c9cb93058224dc47c851d19b21cac55783510baa12ec4b64cd997260efc4ae83b50e4e012c28e897112c21e5c16085d7126e013447c87bb19b22a7c31a812b12d2175439986d50d8e0d741b083af0ef233c447289570f9a0ba40be885107a9336628e82c100c2013c6458cd5802a04ac62f4c8b95c6) (ReplayFast.packedGroup 6 0x24c446448c7925a231a462c9351189230e49488c29183245446048bb920a22ea459c8fd1165229e49288a69147248445148979202225a449c90d1125223e48e888e91bb0ec45e8406991f201a2426c8f9109900b6012802c91b700a46c24045804a0112020c0250081010e012804280d323d40344011802201a2007c00f00d1003600680688033251c00c48d392860062465c93f003123264a98018918f254400c48c592aa0062461c94f003123064a28018917724f400c48b392720062453c94d0031228e4a58018912f24ec00c489392820062447c9490031213649b801880c7018c00c403380660062018c031003100b6016801880cb019400c402f805e0062024c84d0091001642680048ff321343fc47f3909a1fca3e4c8970f9121ee44b887a8fbf225c3ef47cb91661f2a3e3c8b30f8d1f1646587c49033232c40c47ef91961fba3eec8cb0fb921de46f88768ecb23743b247f591ba1fd23f4c8d30fd1223647388c289af239c26b414991ce0522444c8e7111d210e47388428fcf23c43f3485b91e2223203fc85b00fd212642d8848900b216c402487f9146224a40ac8a31111065645d81948ecb236c3b2480d91c21d92391c8c90e451fae46387228fd3231439147e791821c8a318c8a70c61135e43f84d6832b20540ca4149901a052203fc7eb00fd01263f480488fcb1f9402447cb8fce0122002c7cb00091f263e480048f8f1f1c00247c58f8a0012573c64315cd373e3868dce95e300ac5784a7f8daa29fa668c79919a120d6008883499ab14ac66a4c8d8f523232545c7331515365639a8d949bab1cd46cc4da98c6a36a25edc27317b52f7639a8bdc97031eb45c04bd3877e2f4a5c5c6b11715355e1398d569a830c446a04ceb8e6a33aa5dfc26b177d30ce16e8c3296930b945a44bc18af22f025f2c2eb17c92bde39a8af68133007c04c409b803e026a0ddc021037510be011842e8863008c2184ae58c7e2b9201dc01d007500e600e8038807b007401e4d8584763612401c7b3100535a618d8d6895ff1ecc57f4abb80662aea639c6ab18e52f5e0178bd68a1701c42854469806611a2230c03308c11196019846488cf00cc23344638066118a022c02d00891436038850c8a1301c428440af804e02ba128c06f04a109560378254831701b40c54041805a01020c6c06d0319010e0168042830f01b40c340d1805e0342069c02f01a5035e01780d681ab00bc06a41e78062079a0f1c03103c5036601780d884a701bc12941d9805207620c4c06d031107a601881e883cb00c40f244438056110a0ebc02903ad074e01481d283ab00a40ea41d1805207426b8c06d1ae1349e26d8d269ba71ac43ad4dd18b0231e26e7c71f04c606ec32a4dcd84e235726e5c17d05ea0f526e4c05b075d371e01f810a9b8b12e42e64dc389721b3a6e0c45f0d1536fe25c86c89b7b12e46594dbb897213ea6dcc4150d0d369e6d387449b6f07ec24d4db5807e04326d9c4450d0d36c60e5821e9b5f1b142e9482d91a620b26d6cad9177536ae0fb86849b531b9436484db0ce1369e47288ce9b4b05b41ac4da3844a0d5a6d0c1450ee5367e11f822a9b3b235445cc8bb1172316a6cdc47908f610242184d998bca365e1be87729b2b025c1be82889b2714442a94d918da619da6c7c8b91176227a6c6c2590e7a02d417182b91942156a6c5cb071105362667282b88f831f040024c1d983a0d5a6c3c049085e1f9442fc8cb10bd200e1c587848fa71f4c4014d858332075a6c1c4510d0536060d0819f06ad35fe11583569afb11143414d7b8ebe176c3b748e591ce23943b84d798bf21e526bbc22706ad35d6227856a9ae70b945354d7182c2052c0c34d6f8d621d5a6b6c6d50ee135ae25b84269ad307345364d67960e22d26b2c35f06ae053c5564d63870a0fea6b0c6e30d951bce36986ca8de31bc402d86f290c723744314d5f8caa195c316842e9abb077c1694d5b93ae1cf450d4d598e721cec4e44d5783c20b6a6aac05900ae1bd26a9c51d0bd61e1c6a8cbd90b9a092c0a78ae100b9353e0b7817315d93536474889d0bca1dcc09f862298c718fc6314d4b8e1e1c6c3a28d4995b22a3a6a3c5f50be60172104c20b041212826a2c3f307c60b4a6a1c05900b60e926a0c3b701860b5269fc9e506ca27da69ec02b0ce934ee3d187cc9a1b0e6c6864d3984c20ad2461c8c30e4534de0e086729a6b00c40344d33804e00ac2a34d3184b609644e14d2f8a3616342a24d2d92a201a2695c16f0ae534a60a785d29a4f105c25f4d259446165c5004d23804e00ac2a44d1d905625c4442896f0f3234744b9882b12e222144b789690e5e199416085d70daa25c44b787390af21d0446788e711ca1dbc3b0895f1a431e5468fc78d076a1eea68ec969110a31f268dc6d50edd345e12d828695031ebc16e8a8117fe257268ac3bf05b531061a8812c979b23a43bb4aaf84b22b02442c96b058222145574ab591f224dc6204aaf955e345c4b6863b01c21994160851d0e562ad45e685970eb6346c4b94bcd8c76153449b806108c21a0a55ac04d009e12ec2ea8b2d0df62f32557c96d1a2e18ec070804d11f224dc68a89710dc619cc31d8685156a2aba68ac96d1a2e18ec07082c100be1d9c28e872b12e61e343ca868317261ec468a83c49a3703844b6863b0a3a1cac160805f0f1a)))) (q (q (q (ReplayFast.packedGroup 6 0x45a77dcad90e893be66758ef79082238a3e4c7c913813bd61b087869de71e1c3c286ef10453bc60be89769ddf18bc31687c0817701ec05d4eed8c6a19ca775c19f04513ba601d81f09dcf09cc13a88c49dcb031c7724ed78a463b8c0f085730bfa3b5a772c59308ae15ba771c1e108be3b5a770c4290ced3b7e2c88e789d8f0cac763436786ce06cc68b4edd8b3a39e276dc59109413b2632182230d95389e36b850309ad1f263e48ec91c4e291276cc16708013b5e008800d006104ee144813b067d3b5601b81f29da718d437386769da300dc23d4ecf88ba167a713c339126a25cc4d48a430a3a17ac17d87870f0635441b0824b106628c453286e31c4e0e92419c1b70d2e20cc68b4ecd836e195a765c82d17de0a243a280930aea1512764c7c9148a0ce44b98ae09aa31e1c6a887829aa72a543c24ae18bd61e1c3c1824b0a3a348c6a98ae10dc61bb402e8e27829e05642e985491a5313dc6934ae18bd61e1c3c1824b0a3a348c6a98d2902b2017457085d30106389a694c24b0a3a17ac69185450a92165c274844300ba105c6944ec78b2a1d62762c6e3147d3a0674089409d4b0bec12d8ea49d871a743a14ec18ade11740f24ebf8d462d0275ec9f30d4627d275dc5050b0a188275cc5f901622bb275bc5190f893abe56f828b012622242a28eb50bae1c742da4e7b818e2c52720c6a114051f2675787c9138229144d48a311c82290c2c687591cf625041b18adf10a2247449f898f0632275a75acc0115be19643a4828a9d0b024c2a34e41946226a472082fb0e86233c56f8e849d67146c2c78eb1818e15b2757c93512e6291474f8a3e9d5b024c1b182889d57176427fc4ff0c413aa633a867104920742753c0c705a93a961b381b3151d3a8e431885c9d3f1b8c74f8d470f053a862828a069d3f1bbc31a8785047a1b2a74ec01f00420a2a741c5051d2d1f2674187c9148a28e474d86330eaa28fc37186710a721e0a74dc6a314713a6617983d29d2f1a8c3578a049d2b281c48a89631ced1f267418a451382191c72c8e6f04b6290c49989a91436289c17d85790a221d1446788cd15be22345da85530aae104473d836318560a240d680750c631f243184e7d887e2832002c0050f7a219c3f68449197617742ec8e7d03661f82749c51f0872109a748c6330ce13a0e7418a309d1f1c9c16a4e8d81321f1c3f84e8b8b360c643ac4e839d062702744c0b105a93a1e0898a9c9d073a0c4d44e85928239ea741ca451cf625041798e8186c639fe56f8cf49ce7166c7394e7d84b617742ec87e106ce0a3468b807505f2026273dc93512e628fc73b89fc9cf31aa43aa4e779cda17d42f98a9516961e1273aca110bf628724b3c96700220034007888e90f321e42534e7386561d6209cc07b02720452738c62f1cc939be3b18a269cdb1e0c3c3839f152939ae13981e4901f0444089817f101e02e2734c17f1ccf1f2c4094e65889200144334e638bf62772730c9b50bf626ca408c81102fd397e28885569cbb397418082f7132139764cb82fb135d396e72d82ef05f626aa72dc99105ca264a4a0c3631281396650d85fb144d395e2a384150add39562ed8a229ca7181c30480109ca313cc27c849e9c9f38c4210856e9acb089c6b24e4d815a0e641524e4b816a156a724ce4913260c144bc4e4985e20bbc4ba4e4782da04ba722c305006e07d2721c5db144d39065188697135138fe0b381869c7b110433b4e3b89ee38e63688931045138de3b089e49c6b35643a04e3389f213dc2134e31806600bc2b74e2f89e6142a716c4f908d138ae3af8a209c53176c5104e2782da04b269ec0291a79291e0058635129a291a712c98f135228342c28e238a0a00dc23c4e218052009c1534e1f8c86183e136872a8c17183c033860a9c3b019403186129c371d844f54e198a3e19043954e1782e2034a70ac7190e36335a709ce130b06161c4bf4e13931616145044e1188761262707c4330931375e6f28dd69c1b05c406c4e0b8c7a1a0a704c6930d3a28b2703c26d0e5606741514e05854a0aac13681d2808b01ac0224e039c06264c17489749c070bfc17389789c031b545154dff8af6188a523c51d0c6a10e425d85490d9224c42e986e5148d37f6003800904f537ee2c389849bf3176c50e4df7930602d44e54df5802e069425e86d09be737c42fb85409be3151c0ad85409bdf09bc566494d858217a44a64ded819a0b526f5c75f0ec2277a6f4c251048a379e11c86ca9bcb15e42c389809bc702ac0834de18af200626efc5db111d377620b843712a9252e009826f1295376e3b08ceb0ede1b544db4dd98d0a1a2c24386be9baf285c2bd898a9b9f26cc2bc89bc9b1f0dac3b086d512a230643b84d8584f600bc01882d897a300a401382aa951700cc018868a8a9f153c15c49558d9224c437d48f5833223d24a9c69d0e721d0a4a8c1b715ed253e36489310df613a4275854a929b16f42f6893100b9252e0528949854e0a9412381d2928f147425d84b30b7a110c2a049458b2e250e354875a9283096c17981b7050d24fe17383d2927b271c1398275118124ee25d84269273165c49bc6af0eb524c6364823f0da124760be82ff07b523d611d81d091e32fc41e948e79b1e1c0a470c2591b9d20d6292883491bf1e84545401992320062469c91111a5232e48488ca9193) (ReplayFast.packedGroup 6 0x15244c78f4b012a21a47808bb51d5d244e2eb8e430a3a1512419c5970d5e10fc4898674822f0dac17d88331462045c67588e9105a2fbc57b81ab1e41045e17d8e430bb6147408b4005935211cc52280050f6627f41798f8513521ecc4fe82f306c639fc4d487b313fa0bcc1b18d17035628fc37186351e7d3e1e64289d69f0b28c40db894119f71a4c67d4f83974607ba7c0c7dd0fc93dfe0be80989efb15d4697854b143610fc2bb8a0c9ef3166c7bace9b0eb53dbe1ed8f6d8faa229279fce9b0ce53cde47a86ca9dc306ac7704ec189661b22757c4470a2521f60bd81450c45001652289a914860bec34e874311aa2e8c002887d14622b2e0db81ee90fb17e452189a905f61a743a188cd153211cc3dc825b1596263c43e8e591d663dd2565ca4308e62b2c3bf8f6c959726a434e82fb0e8623545b285871e963d6c4678adf04b61524049828906c23da2002ca4313520bec34e8743119e2b7c60088cd08e61ee4522893304b600144c78acb146206dc419828b06d2024c7b78e6f144e3b0479b85d7197228342cc8eaf1d6a044c316862f1d193b065da89330a1e146c3f38a1b0c5a18bc2bc8f0d1d192b2e4c789a905f61a743a188cf15be235c3eb83cf126a096c239887d1cde289c76085d70ef632e45068599087e2b2c2bc8a1b0a36151c04980a1051606ac33b86370c7238c2565c93512e6351c4448adf1266096c56585111e6a3cfa760c9a910fa0bec34e8743119e2b7c75288d70fae22244668ec10af2160c50d8a0d1ed710fc7bd4ec1944e39bc4c78a99079e26a449a825b08e60ce47b58a1b0a36163c78180451d823dd615a89d69ed72ed4499825b0a223cd43f385530822399c2ec8a3f1e4e0d841448f0d1e0121f617d869d0e86233c56f8973126a096c7b585eb0a3a0d845a582890882024c2a440059352290c17d869d0e86233c56f88d70fae23545d18c01119a2914499825b0b0e21f451881b70516024c7b78e6f144e001450d851b1e6e175c31180e903e93cde17d869d0e86233c56f825b036e0a2c0498c011e6d001604a8bb504b614442a987e70aae18b431780049edf14747b7487d9486161c4d482fb0d3a1d0c46a8b65119e2b7c522825b08e63d2c43e83610efe1df454782890356024c33b87250a9121f64d48a430d3a0bec3a18587119e2b7c7528a451eea24cc46a8b6511ae1f5c4678adf1862191c7bc8a0d12e624d412d8f690bae351c3108503009221f47be8acb9436146c5658a3e9efb1d8c4668bb5119e222428885530fce16c420884a69ef7146c2c585409ef3141475580371eef1f9442f8d9a9eeb29147b58a269ee718cc35e4f4b885210fc7a58a0c9edb3d6c2fc8a4313520bec34e874311aa2e8c4678adf1802096c7b68a31036e0a2c0498f6f1cb23dc47228a0c9ee32a1c51c4f6f8bd63cde6238f369edb290c2c38f5b13520bec34e874311aa2d945d188cf15be25cc49a825b1ed6396451f8f271a8e2b2c50685051da210a476981ab1c892b2e21f858b1da6151c0d58aca9ed717ac7b4cf27147d3d9e2c785449d5f222456f81b70516024c7b28a270b6a143c7574f658a3a17ac2a24f638a3a17ac7814f618b3a24da7afc68d1d51306660c8cea9ebb30641444f5b8a36147472c4f59887e151a289c5130aa53d5e2ed8f5599d63d4e62186209ea31aa453949438b3a250a237c0c70b2a11ba7a7c27504e6234a74cc3631d313d3627885089e9714147684f498b2e3c0a798cf310b993d1e3f780989e8b23d43394f438a0618827a0c52b04ea1caa760c58f0622031c76083ef02153cd62ee8f349e7f175c6a382311ccf188c310817f0a06399a79ec3631b9505062bb8505197605043134f3b84e63ce6321872a9e6f0bec41986971d9a0d846224f35822216d2799cf2d0ba53cc60b685d29d83163c76044cf8c4e133c3114f2f9d62261a796c14d010602ba795c84310a13ca63528a72981b031c6068eb09e4f1b8c3c44f258dc619da618c25b06d230c2239c47313813c8e1b28c3a8f93256c0068011001e22ea239c3390f92386c1b5825b08e6390c77c4f218e8a1d0c2c1868d141a3c6c51c4f1f8af2286a760c51b018e0b6416a827304ea3b046c24f1d8c66309a78dc43f16813c5e28d85469d97055c0864473935211cc17082fb05f2275c5218e8b131d11ce28e89a90b42096c3e4836b0672386c5f6811714860ce470d825b06d63bdc09dc36b04b60a2404983391c3604ec4998ceb0bae178c69785450a92286c2ba859b0b2e10a44c78a0d012a00dc7808513088e11cc73ec25b0679045e1b588331462045c5a788ef11b233ac3a285d71e2d045e1b588331462096c1448093022e33ac4748bef1cfa1d1208bc36b04b60ce470d813b1266175c2f18ecb108a045c19f4f199d7e28e2239c84510da2edc23986170aa539f62ba85831cfa151a78bc5750b063c0c5064f1580220034789c00f112d01de03b80989e23003c463413b84b60dac09d4f0f8b0e03925a4cb49120d04ee6ea88e911c620b4591813a89ff178c27f47f58fea02e2785c58f1e153c3603a85150aad3c2e06382d5162e0b6413982750a8210540184f09812634ba783c58d0b362602000c01f003a00040784f05887e19e2781c43f0a813c0668b83671dff06b454e407b8a2a01ec2ab4efd8872150208bc25b06ce0a243e580771016)) (q (ReplayFast.packedGroup 6 0x231c39387450e961cbc3468d3d9a7a24826fec3b5077237f2817c7310d2e06dc633cc670e8540b60b9816d06b540ae0b781029fe33fb47f88188a053002c00480070522231c39d82570e5200ac01380b505e2160415b883d107e205446c8dd10e1614445dd888f0a9217ac813c79b119140964388856a04703140c450218c5a18bc3de501f84a6087a80ec5f9190624d280dc32d0eb140663698c54a02f0d2c365501597ae019c2314ff58c12181c03442919fea0a42809c1b70d263f245d74ac18e7a2b02808c10d0212403e0b1818885230a4449a500d8056009402a9007893a3d342504ff9919609a44824c418c0618140344291a01e0b7448c829104e2242439e9007000e00240058c4111923fe412b87290bd634cc2cd888f0aea4032807c0070012002c45380070012002c62088c90f5a1d643ab8919200e0a44138890904d622ec7fc82570d56225c17085750e7a002c00480070bd6166c447900d916614446524291800e00240058c4111921eb43c780070012002c62088c919160a4445381730e4e01a427c83c520170b243454ff98bf2322c49a4291876a0ee46fe82911ff1402662187789ffb0ed43d887909883246480385d700a201543b385f70e5234cc2cb800b000e00247fe88a7126a1ca439380510016001c341846100ce180c27a8795188217527fec9151ffa248439987670e4e014c005800900aa001c3a686fb0f3e1b548048cbb11362c1c3b788c30ec21b2c49a8893069e1e3a804c5f90f1a24d27fec7270056002c004800700523ff2803c7291a453ff67fe8674a00b1ad43ad50038c0a1e52800c7b112693ffe36986d50cee24827fec6a3114d3fee1da878e9ff30c7c5e84ff389ee174a7f7c027004a060c061810285233fdc028800b0012001c6fe82911fde3fcc4594ff78012001c1cd838b04f53fd6394858d1a653fce3d68dfd1212095c0058009000e2f443ac839b0aea24441748c8b0bf223e42c6801891f323e40058009000e1cf405a82b7107a205463c851115c2223a7f8c1650f213fbe3d68759004e00940038c8b0b2a38340818fed82ce06227f5c7ab19753fa637386e500b93f9e1928fe581560a9237cc05900ae1be2544c73515113f8e20f84f108d13f861d083a300b92bd63c2878307420e8c57a4b618f0a1e0c339815d16c13f7e41f87229fbb2b842f587870f060e4c1ca84e900b93f6e09185d29fb317e42a94fd7882a11a27eac359047a0d7a7e9cd9f06b93f460e686729f9f1ccc1ba82f3036e3f227e6c72b010a09dc0194fcb980222d27e4c8ab105a3f1e32a8fc58e3e0a1a7e1c30d0616375a7e0c3bf06ad3efe264842e9f7b18bc12e87e89f770f0c0694fb98e660dec37087709f6f18bc12e888c9f6b0c341694fb38c0e1e527d8c16901a13ebe31e8fad8c7e230a7d5c1df062e086a6cacdd50e3636525d6c5450a8e05745d64aef9c9a2bba7d4c03f093938e63938e389f4f1a5c3a14fa588763dea7d1c00f002200ba7d0c0270056152a7cfc56f09f22aea7cec5890afe285a7cdc081015d3e6646787429f2f2b641444f958d1e267a7c9c0f3100a222a7c8c8e310b616c27c7c84911dd3e36089811101313e2e12583a49f1312047c3c41508853e1620e8f7d89ea11825c7c6ed171d3de631a86e3005200ac33b4f4b8a3615127a2c6331e513cfe17d82f313f13c861b183d2800b00144e04f1d8e3a154a78cce251e021f842f186db0edd3c062f2836f0ee539fe42f87e49c4b0db45a7c6dd0ee1244e3108c430edd08d611a87708c4b0bfc30ac17d07b115467a286ca88e7105c146c4db088504ee7968548822f1a9478e400588e60ce412d89a9000a386c1b58117148604ec16e82f9131e154451881b70d261b543b888e911da22ac41687d71d9a0a3451c84290126166c4a289130a8e283428d8f5b1976286a2a8c9a9022e290c09d82dd05f23de44c7413b935204ec6c78a30827726a408b8a4306d60ce470d8973126a04ec4178831169e2b7c5b28bfb0fae23bc4288ceb1baa1dc42eb8e430da614747a48a0d0aa215d47be85850a8218544c745518bae390c28e86d312e624d42a8898f0b36244c2a08615814202a421c8441118a017431c81c51e7d15464d4861511fe3c8c2eb8e430a3a3d2450689a9006e036c312861901e61a7c2a88e248c2b175c721851d0c291896721851d0da6178c2eb89330dba1f2c51f88130c6a18944c7859b1e062834282817f0c4d189630a85970e9a2834338869f1e9518562a08f031e961a7c506413b86d6096c144809315ee06ac4d48117148620cc50686250bf204ec30a85850aee33ac4c78a1b11d23acc57688391f0d04ee31289a9022e290c57b81ab06d6096c1448093106601143b3813b0f6d21a6621862882773d6c08b8a4315ee06ac1b5825b0512024c4198a0d0a0a1a7c434859b131e04ec67588e910da3d2c78c413b84b62bdc0d5836b0512024c4198a0d0d3e175c2a48f4b10d62c1c09d48699226151c67588e911da21b43eb8f4b0c52263c0bb832b021918964d4811714862bdc0d5836b04b60a240498833008a1d9c3db811714862bdc0d5836b04b60a240498833141a141443485750b0a244c4c78ceb0656043447681770fae1892434c11714862bdc0d5836b04b60a240498833141a1a7c28289331eaa175c72185e30bca244c28e859b11fe) (ReplayFast.packedGroup 6 0xf8413e800700160024832889320f63fc466b88fd004e0094841800720ea38343ca5083820a040c3a8878ea0ef1cf415a506384b2418a7f8c29100a601440c4816502c241dc7f8508186e206cc143507f919a2a6482d507d86e20f4a83dc00b0012001c46390751232242412c873d07c2244416f85790f521cc48395065921241d448c873d19ae23f41f0891105be002c004800720ca15d42cd88c70e621ea483c8744a0cb001c005800920ea246483d88c70e6215e4832507ba0ea335c47e83e100a2009c01280071ff21eb47f8810501b238340b78790a0cb0f844888363121241d448c873d19ae23f416f8027004a1ea43a2906b119a05dc54c9064a0f3233454c8d38a0eb335c83a88fc9e2f163c78b507786b21eb41d750758b1e0f9a839ca9b0e8941c63f187f6a0df33dc3e6506d84560d7277fc1b31dfd41ae5dd906997d20f52832d065020930be16f8c2ea0cf0d841ea506592121cf412c83e112220b7c642506385be0ad2324c6490e8541860b180d8a0b31aac3ad4cd7801600240038cd7118e242439d83e104b2244416f85870f522a6c072505780160024003906099af0f8448880070012002c66b88c906ea1e8c0be890904b20b7c1ea8853207220e4560891899af002c004800719ae415681c8018a0a717fc3c650398b1a0f9a66bc3e11222242412c82df00160024003873d0af602d4652888f0a2217ec66b50338eb21d54358832ea0531e8436a877887c30f8449a4ff980a200ac01380550a8e3e8428e85f68fa71f4c0784899953222627fac7351eba1dc26fec1e30d15377e01580290d1a415236fc6df1d9a13443b74b4f86f62d3a673cbdf18fe1562652c02b004e31062f58bcd8a3a15221c0c38111f31f2c42544a58d4e2d021f3c51b1a650f86484829100a6009c0058009000e00a482c83e111920f9c1da83bb045201a425289050e470a9c1ee82a8894b001c00580090c06223c30389190a221cf46ef84f7121a1d84130873506d6230c71d86cd0c561b4c3f48bcc87d7102c25243e7800e002400583e111924164484829100a23384463873b1ff21cb43c7879720ae22ec5ab8743119e2c1c831889307ce223c7238ddf0ebe339c1ac43e7a0b2001c004800b07c223244848ce1118e1cec7fc878f0f2e415c45d872d16ae1d0c4678b0720c6224c1f3850f119a2ed42fc8291004e00942ff85c7123238341ac8dd107ee0fcc81443e78522002c00480072066230c414892119a21d7c620888e87c31ebc3c79059000e3fd4706890907c23fe44968009001640e445d82e311fa414c3d78dfd12022e3416e8025005207a41f5821487c3242482c8ff512321cf40038e0d0f5e17e40058009207222ec12c88f9118e1c8c287878f1bc20f8465288b287c3009c01283e10f0e14b408483e702090f86013802507c20f7408148f98012001c0059039117609647fa89190f5e17e43c783b511f239cc47e48f98af623e2391c90920b20024003800b207222ec398873b04b21ebc148872b0f1e18ac1da83bb121a01a430386031232223c3b185110e4620fc15a505f8d12249282cc9090f1a0024003800b20b222ec3cb87af0f62232446387350e763fe45ab8743119a2a6482f5063801600240038ceb20c3175c6ef851d1a45417e0058009000e1ec4463905d8e76416e12c82b4a0b30a440138029054e0aa482b83dd0f250dfe3e5884b06fd415e148802700520a9c1f982a896af1a3401580290d1e2d5a82acb411249414e01380250656040a828cce70551413e1da904387160d5a81cc291004e00a481ac39b05513fe614882dd05ca34f26fec29105ba0b8469ece2112092f461c28356852334f40058009000e0a444638bd1126a1e9c4698269206934f60058009000e0a444638bd1126a1e9c46987971bfa1e3a5e8c007001600245e888cb04d234f47fc88d3206a24d269ec935000e002c0048bd1119609a469e9035a08640d269ed0391a7a23643ea8007001600245e888cb04e2243413488bb1e422442820c7af126934f60058009000e0a444638bd1119609a445d87311a7a1d2c8208740a09b17ec65d504b87b204fc1e95049919a2a6412b82b4a063164c2b64bd197a240c281ec34b045140a608188fc9fef1ebc3c24bd1855a40d40058009000e0a4446382dd1ff20b9446989051fee2f426fed0351bfa3fdc8148bd0a063095c0058009000e0a44463873b153640c281ac00b0012001c14888c7003623243968799207a412c449826b04e222ec484873b05ca40c446788cd11ae2c1c5da87d7207240d482487790e321d7c1be837b06ea24d444788d3076a1e542fc85ff123231e4733504b8ec2412681e800b0012001c14888c70f321cb469e9039206a1dbc4748bef0e961d0439d90411195411e2fd8feaa0871ebc821504586d6369a821cdfd0f1d41060048007001609a445d8291118e0bec48082fd11fa3fe446982dd0e7224d449280191bfa077c06382d8a07f1e5449a50378bae245428286289a7b002c00480070522231c393868d0d1e34f2818c7290056009c81b9030a07b1c9c7ffc02b00523ffa81dc1b906e22a3a7fcc00b0012001c14888c705ee0bac7fc50398e5200ac01390378aea151a81ac7292067175c691502980160024003878d0f1e17e40b982bd1bfa242418e80691166181c8148918a063002c00480070522))) (q (q (ReplayFast.packedGroup 6 0x3ec43c83d11fde002c00480071202231c48c873920be11b4346874b119a2ed449a908f111e0f441dc902690f3001c07d83d110f2335c70b82cf207d335e07d83d105222452480c46d01f60f441489039211a3fe43a6908310f2240448acb5705a924061e88053000e034c167816304a2100a43cc3d10522001c16982d7076e034a236c46d125a001c004800b01f6421446480551242388445d9083112e1cdc82f83d100a6363c44983b1177a094480080510eba100c0b18cd688db0f44012800b0012001c0148901122a417c02a89210d2a1d2c467888915be300439780fb001600240038e21117606dc23686d30dae1b5436c88c9194a21e4822c42b0c5a196243cc0070016002444788c911760154490872f0036411484c828b050a1c6c390825f04ba04f40a385b70f8a21e284cc3d100a2002c00480070286025c68b88fd11263fbc09788dca08b001c004800b1176006c3f09099208a2a3a84cc01b04be09743de5045800e002400588c906c24106820878488db002c004800700aa248434a905f0e96233c6008e21117606dc46a8ba31a0a195c0fa846d0e0524064809045043524260be80ee81f724d40058007001203ec84688b32072246471088bb1222417c0be890911921eb465287590eae223c2cb85fb122a426444e8c20a1331a3402a892100160024003828f124a4194644889692130154490873706ea415c4849093a12623ba848c68f0e9534ce3b088de9a47385c3ca40fb8016001c00488c701f622cc02a89211c4222ec39b891120be0f44148817d1a4634cc48c8739177623643ea90911192329444785fb191a175c16a906b1e7a0d844498787077e1ee2848c05512421cdc82f903786ea41aa699c009000e002c71088bb07a20a4469982d49a47002c003800901f622cc71088bb1222424400c8d231a67146c82f805512420f440058009000e34cc2c589150d2a1d2c46c87d5126a3cf41df88929a47001c00580091c4203ec84880190a3622cc488817d212e235c3eb8d331a46162c81b5097a0be015449083d105221d2c34b89251aba240284ac8d921271f546e55091816201544908009000e002c45d873720be0a4402980510a9a1ce45dd80d31c2e233c466816f02d22c1c5da908f111e329446483af17b20d642eb8ceb121903ee00480070016388445d8911004e0094843858f12322f0439c88cd176a03ec08180b1211e223c65288c906ea2f0446c87d520be0f4a847c5110bf6155a07dc3d10522014407d818902ca0b52843c051004e0094808505f8016002400382dd210e231c71088bb20be0bdc488505f8016002400388a705ba002c0048007210e231c71088bb05f624041e8829120bd421e16e800b0012001c71088bb211a421a7fcc3d116321ecc7fc508d87a2014401380251d16166c086810902c63fe43d98188a10f22cc17c9086a1170ee467050898f621d5a843d083120142163d987569c430a4471050838016001c00488a720cb0f4401280291f571aac7d5505f926a0ee46ae50559aba229a822c1df114d40a6094902780d2402630187949ef31a2c792c2cf0ae53afe0638bbc9bbf0efc3ca40558016002400380551bbe231c7bc90269bbf002c00480071bbd01560058007001201544968ddf914e00ac0148ebe99af03ec0c345c787a61dc4252cb0710a1015602a8f25124a00a40158b410d4a24540058009000e129444b8cd71bbe0f442c1874b11b21f5449a83b907a6244202ac055124a18cc148872a80ab00ac01489250c6619dc029800b001201542e38f7904521bdc36889350f2a38ec2e284bc9ef33de449445c78b8e0a44029800906be08ac792802b0052249431986770da62d043528915001600240038f7911921cb449a87950bf2415c8048c748b8f249431982910b8e1caa792c0290016002400383d10522009c1b082a91176230c7bc88c906ea0dac4698893076220a41ac85c7a07e014400385c71c8d38363b087709a7b1cc48224cd785220b7417d8d3c894b002c0048007094a229a5abc3b912691296015802909490f8631a8f2487a3002c004800707a2231c1f089110f4e38342ba905f19ae2414148802700522d5c154874b06c22ec27ffc71b05692d1e0058009000e4192484c00b0012001c3bc90291ffd0f460058009000e41541f08911001600240038cd7120a0a440138029054e0c9445982a906c2417c484873d016a2d1c15b883910a605f41e84b4787c224440058009000e335c4828291004e00a415382a906c238343a9905f121200ac38d870d04c2224c83d88c90f420f4c4288b070ee2249436a8b469fe31cf441c82ba9c1b2424706800b0012001c39e83e70031383666b890507c22444484800b0012001c7068261112641ec46487a1000e00240058cd7120a24247068261112641ec4648ff10bae3e8283dc291004e00a4828c39105513fc6706870d0e36335c4828291004e00a47f89050a0eb0d841544ff1a0be335c48283e112220a44013802911de1f547f850658daa3ffe7ff88c30c6a2482706d05f1c1a0f843d58910a0bf335c482829105ba3882706ccd7120a0f844888291004e00a4706883910a63fc65d082a89c1b0ad44844cd7926a41d466b88fd04fa0f840138025001600240039065112641ec7f88e0d078201a406c810502060cb43a8875303c61e3427c905e9c1b) (ReplayFast.packedGroup 6 0x19da846c58d0a81421e275815d00b93ade28b8eb6a10709ac7f2507b8e661e7c6c75077829604ba83ac3930f09419654a83a30f0d417e228868696b318245ac50578f622e3282ac95d001e003400888caa0832a1c58a817101a140fe522903d8f3a27f281cc2b513a940a6137863b04da2a2c134826b1c72137c20b841d0d16078c64786faa04f008c0108656a03b1a14341845103c200ca806c64b0e11400605280ad025d3fce28e8ff317b13fe60458e169fef255c0078011001a22ca7f4c72905a60b5c0b780d29fc712847f1849c9f8b056405747098e123f127f0c9dd13de1eac74c4fdda0ee284a7e6c04d00960ee41df83a49f730e2c1dc895d1a62200257ad0670f1101460dc872f00a1144e2048512800f001c57a4fa3800e3f72577c00715dd3e860038fe09e17001c7d14b8f800e2e3a779c0071fd1354e0038d529cef001c73b4b61800e2d825d6c00717593b8e0038fcc9aa3001c6a84ed7800e3bca74fc0071e1539b60038ee29c9f001c76b4e31800e39b2710c0071d3d35960038d649c3b001c70e494d800e2532031c00700c500be003802e9b0b001c6c24065800e0192018c007006135260038e308067001c0194a8b800e2a2a6a3c0071c9d32ae0038d4694cb001c5324b4b800e2d2a411c00710452ade0038ab680bb001c02e4aad800e2ab254ac00715292ac60038ab0994b1ca42e982c10ba92cb620e82c100be0184394872708ba18342e98b2d06aa32aa644c7bb0f1d30660ae815106b5303e2748442977716640574b5d8b320412492c0070e5224925abc7d50c4924d626d84bc925b08f481e49298486094a492c58d1c612486117824c923314fc29d8498922b08ec114491184760aa2486c291118524161cd81570f0d23f60ab8186881b054409743e785ca1cec12c8d490e850f4618d8c0e8523001c0188033036a229a12ec2a505520c8c0e941b58c761a2a02ac3750ef1009e0da81af1539006e18783b11b99002e0d8825d0515002605a80ee800f006c0058009000e1e7c3d588c9122a234a00dc01b0aea002c004800707ce378448c8055004e24b2034cc1915ed01562ba800b0012001c6f08ff91259009e2ba83d10af623f418c90868037001c005800900aa24841e88069003623f418588bb062a225c0db8319118e417c492401b80d20f4400d8905060e2444013907b121a2d5c82f800b0012001c18688c700aa248418488970d2e00a65d8874a804f006c4828291004e00a483a80070012002c464905f00d20f4400d8905061a231c02a89210612225c34b874b119e2c1c39786d520ae1de2012c7710e2e195200dc01b004a24a420689109253015449081b907a201a482f800b0012001c189830f118e225c492c697111f1d2c07dcf8311a901467dc837b1a950096034905f00aa24841e8800b0012001c5f7802511a60c4c18788c7112e1a5c3a5402597de2edc416828f00aa248400d81b9000e002c0048737124a417c02883711c4223241438ca50e421c544478745125a419481c8897123205f42fd908f123a037c42b81f50fae00945ae401b800e002c004805512421cdc492905f00360a3c5f78929118e1d2c5dd869501f60062494c0070016002402a892120ca225c3498c891182165c354900c8037006c206c92910a6372c003800b00120a441e8892501b60144464863b0e56146c44e83cf04fa01a41b083631126103419b81df126a0b6c1ac8b4782d2034a49ac3d1077e24d2206c0070016002414889250c761cac28d8919194a223c03485fb02fa188c2eb8fa10ea21e1a028cb47081a23a4028440d968e2fbc492905f00aa24840058009000e42444969065112e014e3498fce80a3014c028827d079e1d9c1d783d1001600240038a890ebe1d8449a888f11260efc8148c168037001c005800900aa248439b83d100d2417c4698313061e231c44b8697036e1d2c4678c0115be006c1438d170e3e224c32a86d30daa0024005800711a623241c590008037417c0058009000e01a41e888d30626231c02a8921061e225c34b874b11aa2e8c4678adf180206dc39b801b204e0a2c04b80951fee1c7432a865909a610343f2885f1c8a10ba7fbc36120be002c004800700d20f444698313118e0154490830f112e1a5c3a588cf1112300481f88c9203a24d43698ff6a03b001c0058009119232944478055124206dc469873707a2006c76686550e2e18bc31687c50fca1344264901d0b6140fe82f800b0012001c03483d10626231c02a8921061e225c34b874b119e2c1c60081b70e6e006c5a386550e2e18bc31686df1539409e1b0905f00160024003806907a2234c18988c700aa248418788970d2e1d2c4678c01036e1cdc38f86550da61b54800c0090016001c469904111913fbe34981ee9c430dc40dc8284805718042b6402580d200ac01285530c4e111427e84990ea6126a66bc1b503dd2d5e1b189050522009c014907488db033c16d40fb9182162c1f3406981f60f4449a83b900160024003846d16ae335c4639097119a2ed414882d501621e540b880691f66180c48c888f0e72423a66bc00907a20a441dc82d321121aa40f24b578016001c004829101f60f4449a83b920a9245649a83d112030ee45cc446d81f60f442368b5707ce0f4414882d50ac640fa43cc7b507fd11b607d83d1052211b4058891488db)) (q (ReplayFast.packedGroup 6 0x434081858f01622594625873903561d0459788cd0e3a2ed4636855698e71efc4ab872f1a1625ba3dfc7bf12d5307e02f80610bb644c25f0c385183d2f2e4af8361183d2e9667c875696d31ebc404441f888a017c030896508d2154c20f841d21b92a0632a88b1067607ba3dfc96d1502258c3238d1d01b6344402587bf002a005c28f843308a238642a48683036a02bc356826903c51efe4b98b6912de1cbc54089630c8e344402f8061009e2e9455c851b222a147429084bd0c1a2134368878d0f2a067c3df89550f5e0f125d2c58701b6017c12b88d117ae257458a8cc12292451c4b282b9107e23645e54b699502258c3238d1d12e63444038806b009a013c35485970eaa128424f87ad08661bec4b686cb0d0a3bac88a8ee30a892bfe12c8d0e9503191c68e8973009a013c2358691150225bc57f896116d225643558ba50df625b4688804d00c2013c36586c90d0a1a0c20e81dd1dd6118442684bd0a4604ac5f04ba5950225bc3488aff12c22da44ac86ab0c8e34744b98d110f5a1e1c3aa878f0f1a1a0c2fc856118e625925c0c9730da61b544b88b8112d92da63d582ff006e07cc5d188550c492bfe540896f12e62e941da8b6912be1b5457f8970974b33844b94b69950225bc8ad895912e6334c4ae91490f621a443238d1d00de01b41da895f15fe25c4399879f0ec22da48a5895b063e10141b0877111d221b45d2515ba0ae25ca5d2c95f15fe191c026804f0df6141434885851a2200dc23c84450d1625b477586ca96d322e44174aff92e62a044b78cd312ba452434886471a3a017c0308aff20ae1f244ac8737006e06dc5d2914a95031a444b987a516d2456c4b08a810f5e329c4668a990f1e0ee41da895d12be1cec69c515b96d21e9434886471a3a05f41818ca711b21f548ad86d315e9456e3d285050d220c0c8ad4b698f4a1cfc28286910b0a25cc5b489610f7605f41818ca711ae1f5c636862696d3191c39f846b22ba1afc4b886d50f4a1414348858501b625cc5b4895d229245645e34b699a22017c0ef83b916d21a2c8828795011215a4069515d92e21b543d285050d2230448adcca722b323546828702a2af0ddc61b8024a2ab445455c51538f961fc404d4fb992e6191c68e805f00c21ebc3c788090f0e3ee43e451518f2e1e7c3c18970a29706dc4b989511a2e25c41b087af0f0d443e02f806104d209c43e4894112bd33fe1dc8bb28f7f45444b787bf12e645444b787a50b0e453446688d9176a1f54887845119fe234405882db077218544b04cff9a22115c228896511a21ce467f914aa2a334448a7c6a90d0945362c387a52121452e22284570ab225928a4c2e905da0bc44b0895920ae25ba660c73d0e762594660896ea28f02c405a8b1512c945162698380a28701b40358c85021545062ba8579196a259289fc4290ca544f60d58b2ea277300432951398a96151428f8442a26f005405746998d3200dc17f817d0a0a189c44e889f051e21b468281f51da2194462a513595be0a12899c5870b06255c73d8962a26314744b3512f9a2234627dac2691f6944b62918d1899271d0c3a085750af2324a895c19703a544a61808fa6a24f1cdc00251258db21f82685c7371a153e9e3978fa6a247087c10e819703ad448620e8462a23f149c395511d8d5607a410a47bf8f7e304288dc6d315a9446604982890156256a88bc73506ea0964144511580c2013c28e85210a3e12f4573884c9bbb10e46ee511384521b2a888c3051da9443e688868a9cd70b5473582d8a21b1a8c3ab510b95fa0f2a884c5290e55441e1bb86dd1b4d44161878d5c958f14ac5635103838e0aa2880c69f21ff00dc17f81f491531b5434788a8a1fb06ac0f84ae39a2225b42e684bb15c543ee3b083650ee143e625d85cca1ef08a436850f5807a03d2538c6a714e131ce2ba8d1100be01843558c730d06257468684451b1a1f22879c68b0d06080c35f4cc7884612f4295884c988b0e446224c9385d6324c1818cc712c943c62108462a1df108423450ed8da643ae5d08788a1d31cbc3a08adb0cb1439e038806b087e126a872c12b06b9438e2bc86649b432b7c583872d06fa0a146a58da0a1c30dd414450d98daa436432950dd8bf217ec86e50df894a0f5286ec5cd12cd436e09585d2a1b32b0c475876ea1af106c2214c1f80de01b460f50d58836303a688cd1112d5434e20183b5075943466c081e2a19f2a6c7614ad381162b4a866c51d0e552286030805f0a9a0ab486683210f920c9c4b0873905ba1ea4450873120fe1d0a866c06d00d6017c86248a18d1e1a6c4508968a19701bc03581df062a0872864c06d00d6017c030810b020a0c8418a80930f92257412c83751fe92c4e3528b12a18f09c470c872b0a422132862c10d0216020406c50c381561512860c1dd043142fe32c871f051542f620e86c89ac701bc0368d62a1770ec485c814d152142e618382a483ef07dc1fd50b784d609a44e28365138542d635386faa1670e7c54a50b1862e1d5a857c39104d60d5a2a7c73d0e42153a146ca7d051942b60f282d6a157098449f90a99e560cf2853c2270d9d427e15382a302b2427a852c26b0546428e1c6838f00b942861368639054e0a8c339867502b213a484fc24b00b9427613b82791195426e3558b3ea1330c8c1928040a11b146c84650978c72) (q (ReplayFast.packedGroup 6 0x9c463d828895c720ac4ae841f0f7e255c1348a5f15c601c44b9882b12ba3444134872b0f7e255c4b78ee3083e31f463989510f5e25843cb8c93119a2ed4036806b00be01841508103016231160638965211e44c2571c82b12ba09a43df8957083e3f9247bc19903a520ae4b9895100e21ebc4b0896f05d6107c63e8c730f2e324c4668a99119e300447b895f056a418c12b882b12b606ac1c882a2905701c44158c7d18e61c7c12c8655188a256a565c3910f1123de4b9895100e21ebc4b0896f05d631f4639879720f2324a20fc96f18fa31cc4b9895100e21ebc4b087971926233454c88cf15be0b7420f895f11ee34e44ae48f798e61efc4ab805f00c20c2c18a87c91282256220fc2dd12de31f4639897312a201c43d789610f2e324c46a8ba30f7e255c02f8061083e257418583150f922b2c4ac441f86720b744b78c7d18e625cc4a880710f5e25843cb8c9311aa341441587bf12ae107c4ad8321072225643c486d30e06140c47b48f9807607ca47bc97312a201c43d7896111b21f5446a8ba30ece31f43cb88f707a6412c66b88f90705150e036806b00be151477a8104883f01c44b989510f5e096416e896f18fa31cc4b087971536324a038cc7d12a21e5c4b78c730f7e255c3238d1100be01844b886d50f762b8c3e4807105ba0fa4193831107e625644ae81b720f61cec12c895f1ac640bc86888cf0e2e25ac68e8c0115be3344766828b183e376421480930a8501c6030805f15c61f244a887bb12e21b5463e879712de31cc3df895712e6191c038806f00da01ac47b8ced076a0fec1b08d731ac6233c4668c01160e2b7c54c8bb50ee21de401287170e321c6c2eb85e30bca307c0d581b70372194c3e5895908521fc410f8cb512ca15e47a5895d18a21adc20f859909313d2e17282b9051201d404c4cb58f7e255c74f858f12ba32d48a14d738e761ce44ae8ebf12c9358e030805f15c61f2463e89510f2e25bc6398741228229aa676c06100be2b8c3e489510f7625c436a879712de31cc4b9806f00da0134025895f075a1d841b583fb0ee20ee4474895d17de1cec6b94ae392a21eec4b886d518fa1e5c4b78c730f7e255c4b9805f00c23b8c18e8f4b0e82233c5838d6312be1d8445487710bae176c60f836112ce33b45714d63876a358a7a5c7bf12ae25cc39d873912ba33064b280c7184532be2cc8544986702ac2a44bff844e1b2a5f0c7170ca525464b7868f12de31cc3df895712e601bc0368bff12e21b543cd89511dc630cc5f0831d12be1014201876106c20ee43b8895d11d21cec6024c338f7e255c771879b0daa31cc4b08c3312b20c043a58caf119e1c3c39d8b070ee2257485b830b19813b8e2ba857921c625940558f4a995f1e6c63986d5119e2c1c87d895f04d6233454c8c3312b20c043df8957195e0c2c4ae8ee31ffe1dba771cd111cf7307c3954d0b81560aa259ac523166932be3cd8c730daa233c58390fb12be09ac4668a99186625641808cc10e3632bc15a895c995f321c4b94c338f361b5463987bf12ae0c846858caf05d625741348e7b119e2c1c660870f0e2e44f46194e7b98e61efc4ab87410e7225ac4b281df018e0b5a657c7bf12ae342c3cd8caf0e95342e2c18e7b12c532be3df895706421e6c36a8c73119e23346008b07153243ec4af826b19821c3c6574cc198e61efc4ab877106c23f92657c7bf12ae0c8436a8c7300da01ac38b871b0caa06ac619895d057202c40558102986731444b5495192e21e6c36a8c730f7e255c4b9805f11ee01843e48c3312a225841ba8c4b12b232bc46788cd18022c1c56f8a99004a2a2402a81ab03721c3c38d85e30bca1f2c14487f1013201d415b895d12d60c546284caf98e61e6c62589590f7e255c3a58c93178215d4387873b12ca32bc8644c4b86ea06dc7e788e9004a2a24561870f11aa1d0a4a8c97300c2017c3e48c3312e21e6c63987bf12ae2f2c193831112b225744a8873b1f312f2e037806d009a012c869840492a32b7c5838c010daa31cc4b981b712a22f2c0124bff92de312c5ff8962996f23545d18aca97ff018402f8d0b0f922ffc4ac81b70f4a20ac63987bf12ae013402585990f061e1c369836119820f9c2bc895d12ca146c8978cb707492ffe4b9806100be342c3e48c330f4a20ac63987bf12ae01b40358bff062a257439d82590e86233c56f8ee30b322d742a28ef58a42146c06c4ee392e6018402f87c9186620ac63980931de92ffe4b9806100be342c3e48c330f4a20ac6398ee31f7225cc5ff864710563444026804b009e1e0c3c386f51f9a0e9413890c71f8f076c1694fb98126018402f87c912ba1cec12c8743119e2b7c77acef505113b8e3df895700da01ac2cc810c9a1725cc41587bf12ae01b45b4878712c20d8468589591a1f0c842cc8d0e9cf70c8403685751a1f02ac6da4d0b8f4a31cc3df895706022ec4649895312d61cec4b28e7b12b9312e4b787a512e620ac28285830f061e1c369836118962564660895b16d225841808703166e4242660c7a518e625cc61981b72122233c6008adf1f8d312e4b98647105625bc026804f0f061bd42c187a500be018462587c9186642444668a9912d625cc030805f0f9230cc4158787009a012c3c78fb9074a0d148aa4c4b92e620ac3c186d30b061e9463987bf12ae01b403583210156) (ReplayFast.packedGroup 6 0x1e32036c365127d01ae3d180548097012c4b5405f81560c84153404b80da014c4b487671a22017c03086a7105625cc035806f002a10e428f8c8f0f921cd4437896f0f360b2c4b2888505821cac02585470b3e432c13d8b930f19012e02989690d4e012c057853b219622844ae488592ca258c4b7858300c2017c0298969191e1f2468886a70cea06ac2a085490b3e024c865895d04b20b946d6828a8597012c16585410a92163c057486f910a4234437406f905601b402989690d4e3444030806f0ccb1184341406f80da20ac035884d12b6014c4b486a71a221534332895f12de01bc341495f9a5e0214395406f80da20ac03784450a9a19940ef895d00d621344ad896300a625a435387671a220134027879b0b0632a45e388d516ca141434d8471085219c42a486f7010a2ae2037c05312d21a9c688868480d7014c4b486a700de01ac0e090c092b7014c4b486a71a220184290851b109a25662308a7692af1cd41b5877091a30c6c151486f80a625a4030888510de152421c884d08c22b92437c05312d2012c437859b0a7a323c057486f80a625a4353804b16f62cfc19680ae905701b402989690d4e344402f806118162c4c21f90e708ae25bc2cc8675191e11444b2879b12ae06ac0e087c90e7230444268f0f0a42233c56f8af712be038613c872a80db256403680e10d3a25ba070c95900da014c4b48c0b0d3e258a036c96b00da25bc4ac805312d21d9c688804d009e20ac596895b01c23274468827310de09a421c8ca503a212ec37b867692b71e6c3968c1f0a361dbc4b288e90e7215e460240e18f361cb402f806112ce03842ed876f11d22fbc52b874b0e820c1417d83010e72255c4ad8961198225ca52bc05312d244cc52b4b2d80a625a402f80610ebe1d844b6896712be147445ac271105120ae036896f0f361cb44ac805312d2017c030895d0e760bbc3a188cf160e25cc45a87790ede0d843af876112da259c4af851d105220ac135896106ea1f224a8c1a103c522d6036896f0f361cb44ac895d05de1cec3a18c1f1a224124395482b876a09e413b90d10f2a21345968b2080db014c4b48d1112d61a8c6be806c8a9f153c63c47bf81262fec07a406d92b2014c4b48c0b12c601b44ab8585006e1e7c282847910da150e45b8702859b0a3c0f9406d80c2017c67887c90b36014c4b48c0b12c62214282806d12c225cc038c7b11ce501b63cf873506ea0bcc38188b7116a20b45838a8900aa1c6c60f91190a89014e02f806112e61efc4ab8071105601b43d687b112e2258467887c9059a23a4029807117021efc4ab832d19f21d6a166c06100be1efc4ab807119e21f244b9806d0f6225843d689710f2e20ac1668c731a2239ec02a405380a62562036c06100be25443e4806d12e220ac038888518e61efc4ab8647009a013c37d915117023a2c73987550eb225742a189610d1a0b74196825901260dd44ac8ff5223206dc38b8874970301c43df859b12ad2ad645a8c5a80db01c4442878706c20b34688872b105631cc3df895700be01844a887c900da14c4739875912c20b7419687ab20262562036c06100be25443e48071110a1e1c1b0882b18e61efc4ab8ab512b206dc349806d05ba0cac7e4896110a61eac1e9406d92a225cc0388885059a344439587870f7e255c036806b00be1d640818595011603647e6878e956b01c43df8957065a2e924a8c0710f7e33c44ab482b970201c220fc36521f6129449f42cd883e09b41668951053220ac0f18ab504d625b44b58b21167b107471c49518f7e255c038841f064a09bc166806d00d6017c081810d0b2a036220fc97300e21efc4ab841f0f5a2544739896095c70b840db8ecd167a345a4a8c41f00e222144b987ad0f0e013402583cf074a0d143c7441f80e225cc4b889510f62258436a841e92a325c403887bf12ae25cc36a841f12c20cac5e5441f80c2017c3e482cd12ba095c6398647009a0b7c3d18375083e257c13b81d7105625640db8287105e20b456188e90d260092415c0710f7e255c037806b065a447410f441f86ea1e8c166895d05be095c0388c730f7e255c037806b21f623a44168941050e25640d5832d043e085435581a103d10b360388c730f7e255c4b9864700de01ac02f804d00c2334c18c826904e209cc4b087c912be075c20f82cd042a2564887882d11d23a2c03889730f5a34cc4b8441f80e21efc4ab806d00d6166c08540718f7e255c4b780710e761ce44ae896b12ca031c20f88d10abb117458b441f8f7e255c4b780710e76257439c896512d644cc4a88c7d0f2e017c030841f05ba0c2c18a874b0f9232dc4ac441f8f7e255c4b780710e76257439c8965018e25ac3238d1100da01ac08582d712da164c0ef86bf0d06157455c407192e620ac4ae841f12de31f4639895100e21ebc4b08797192623345da87bf12ae3444036806b00be01845718103021a02c4063857512da25948478967188a1cac468886f09763292622c05f00c21efc4ab841f00da01ac571810d0aea25bc63e8c7312e6254403887af12c21e5c64988cd176a040c058882b188a2572571c97312a201c43d7896112de018402f8ae30f920bdc415895d083e31f46398797192623345da88cf15be1efc4ab8d1100da01ac0498c510e5614c428e851b0216259c4b280b118f715e48474c5184ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2852665c2a319960aa2691c51b0e4a348c3468a130d0a146c509868d0a42147c00c8725032e07744cd86970d4228445fbcbf713fd45d6392917383c21a12691d16b0a36148428f80190e86356450d8a13077e355c0f091711cca030c69151718e4a1e548b7c4f90d15348e1df8d22a2db0c446eb516b8a3645b44e482e522d626ca8b6c2dd0a36148428f80190e5245b44d982fb05ee266c4f781db07620b4a8b6c2dd0a36148428f80190e5245b416b82d31fd20ec405589ef22a20c044cd516d85ba065c0ed8a6d13360c044f7516b85ba0bac17889ef13020e148414c678e5e319a8b4c9b91342261c6878a04a2cf08cc1e95165825e01740b5839304420d5a8b1c7330e6a26da599c5a11bd62cca8b0c0a1195d42ce51486971341012e02590b2a10f012c84350998096426284fc04b213d429602590a4a143012c85040078096001a7d1c04b1f453e860258fa0971f012c5c74ef380963bca6a9c04b1aa539de0258e7696c3012c5b04bad80962eb26a8c04b1aa13b5e0258ed695c3012c5704e6d809639b2727c04b1c9d38c60258e309c43012c7104d6580963592007c04b001d0036025800c8023012c0084e538096394a655c04b195529960258a649697012c5a548238096208a578c04b15e1010602580408087012c021405d80960172556c04b15592a560258a949563012c558437f846e0dfa206c35d06ae05ac20644d38e5e2a3c14586590286134c3f2515f88aa1a228aec04b12d20034008800f00661a22656c3151959456e02585ed0bd201728aac58f0a8d4546394851f0a420a9c0df802ea29702ac0aa81571fca1ca42a25149860616043a54aef81562bba8a3c24703ad450e0258fa10f0a450612482a89e23012c0088f109a5b012c30186051a5944f60258cab0ded44ce392913189d213ac2a4512f809607347e8867509d2427a890c2eb0f421cb439d90790e85447629380d0a147012c8514aef80963f941538aef2233091c88ac15d0755443e12582490555441e31e863f112d43b66de896e9e2b012c3c7878d16e205cc78a4be58e7641e45f250e780962a543654f138096004478950e38f761e3286ec1511d692fae5f590d9810203426d2c1731b4943562f485d2a1a729143af8a26a1a31c5c38787070f4a319e3478c66a19728442fd8cb68523012c0068011052143260f6897aa18f012c007800d0022224a85fc6c9217e1b32860c6c90c76287a85fc6430451419602590650f0540fe81f8a40a16f0ca464c89c0a14f012c21f8f030ce219d46f884eb04920172848c4f5083a12f2840c017096e08aa824c6ab0d092c163568b04a05f033416d5013802a034a75ac1691d693f3635286849f93048c1ae4fc1844a1b2a7dfc4530ad53ef60f080649f7300fc8624fb785e226aa7d8c3c30f9123863f2881911c20ad27d7c16f01213e6605e80629e97077410d4f35935a09844d54f2389ba12fa78cc2df056d3c2e4f081b713293c060b783c49deb17542e6815102593b8e36a89e09d6b021c0964e9f935e26ac4bb89ad1d270ba467c4e7b82de39960258e649ce305bc3ca4e65801a395e0258f0a89b313bc26c85089c9703142b64e458312062c0a9803f021138960ac83ae9c2b012c0078011001a23226fac6d30d9238026f6c3bb1659377601f821e9b5b012c3048e53001e003482a8031005e0b6a6b1c72d1ac5352e3b08d4a92bb1cd44ae48a98e6622a265bc587196d32d61718cb49b4f09d46f64d8f8096053402e4d738e6e3ad237ec6fd21d9358e3cc91068dbf1cd436f4d4b8f3e3c624aec79d12b92b8e39b8ae29a8f1cdc85f4d3d8e664362454c79911512cbe3978b2e804f00840134d358ec234f2673c73919cd009639980249a671cb46d34d1d8e6e3f22688c2fb205d33e63d18f2299e3106c6ee4ced8e7a385266dc7271be9334e39b8d8e998f147c72b4cc18e62352a65bc30319b501b63d0806c80d71cd40354cb58e7a2aba5a7c735169d0f9e39883e680ab1cd402a4ca985e64202652c7371f7932763b08f0099271d847124c7d8e6e3eda639c51b1d3d31463b18f34988b103c7324413882639c260fc6a11c89304639e8e4a98171c946a349578ec2255a005c7370015250639b8940980b190c8534bdd88163efa5e5c2711f812f1e31b8e92974b13d48904b938cc64352496c1a5125924560cc89149703021c7d84b478c763eba59bc49d09e21282596c04b001e003400888a69627012c007800d0022234a584cb0912dd2b963558c1a94af1ab460d4973810e2d1a4b8c6c9147525be025800d0022003c545496d934a077c51a496b86320c544cd8739134925a60258d3492cf074433b496586323d82426c38b0f0d208621f854880c30c1c1dc82d280a71cd41ba804f85be2082026c2770e55012e025896d12d6014c688804d00c2013c53e86c90d9612f428e8ab9034a213413c822892c7146c3954961966e1d2a4aec2f706ea352c5ee405392ba014c4b48d11009619c24aec05312d225ac353895d0cd625b402989691a220134030804f0d961b2447a8199045209ac663882892bf108c25e495d80a625a46888677009725b402989690da61b8c025495b84e20efc16948b984d2031c18582d69143031c1888e6a910b004c057404b809625c2437c3b50f2920ae45c88ea859706ac33a42c18ec20dac7fa406f8f62) (ReplayFast.packedGroup 6 0xff41ff824f02ae01728e0c311177946fe1dd878ea37b029c15251bb83be0b5a8dcc06700ba04bc25c82550de209328dbc399072e01728dacd2f211a05648d9c4e900b946c6054805ca35f14748d6cbd90b9a048c259805ca3571ea4181906b82fa41aa8d4c7250da2469e4988eeaa34b14a48d1c52b114d46862bc80ea915b22b40f6859d0d75467e1e98a79050d466e18c8317008145fe2c68cb0a2f70e4c6d1516d8d6a165c18b875a9efb1cec4e74d239a2e25f417589789a2f0c0c17889c49a07262418189f699ef1e143c185f31f412fde0ef83b917661c9c60d4bed847a08b24b5c7ab0c49213e0e0867490831ecc73b482f8dca1a8c5b786852122067c36847e9837e0a8a07dc1c70ced03ae28d8a1b0a3603ac50c872d0a42147c00c872901f61e643f488e917de210441782dd109e27241dc82d305aa076c4cd82fb060a26cc4c080ab17b520be39f87430e96356450983b903c245b416947e98a3620bc42787e91391213e16e851b0a42147c00c872905ca0bc417789b31302266c0558a62905f146c0758a190e5a14745078d2313ba1d8c290851f00321ca439287e91ab2176c5998d7b19d633441b086d3136628440e386770a6e0aa23f4c0fb0a3603ac50c872d0a3a283c69185210a3e00646bd89dd0e521b5450885db166633ac1b089b3060e071c15140fb8a36348c4ee80eb143227bc4209121139203ec3ce872d0fd2340c41747e98a3635643f4882e9083146c290851f00321a3c34e8a11133607045fb482f8a36148428f8019142607840758a1913de1e7469189dd06ca1cb428e8a0f0ec61c943b886d30daa285450886c9036a045c7be47e98a3603ac50c89ef0f3a03ec69189dd06ca33da07dc51b0a42147c00c82f7060226cc4cd81bf0fd103ae28d80eb0f2e03ec73b86498f4e27ba07dc51b142903ae28d80eb13de286c3d78e77142903ae07d851b1a2e2844347917f0a3a283c69189dd0ec61cfc290851f003203ac4d987e9105e356450981e10c921d2c42080ab1fd20a748cd48418a361ca47e182a68c9323643ea86488fd3146c39487e8905f146c8bf8d1714221a3c3a188d90faa2e84691851b01f6277428e8a0f0ec645fc68b8a1101d626cc3948e47055214d43c48a951429192628d85210a3e0064394872503520f4c1b08e47055214d43c4823f152a08b2075c50f04b60d8c0758649230503ae17b868f06c6096c6ac882f036e266c5f682890126210442788cd0e9615d41ea817701d626044b58db514a920be1b1825b17da30aa07dc51b1a2e2844347917f1a462774290851f00321c940d5819901f626cc8cf89ef05ee30ac4178adf1586233c535871122f619528cfc51b233e32ac1ce824923421e128cfc51b01f6148428f8019032e345c394919f0f0e46863d78a1aa33f26cc0d58a110d1e0d8412383e703b227245d983b9143503ee28d85210a3e00640e18cab01f627bc5b48a1a81f7146c290851f003206fc4cd81c31956065c68b8a110d1e1cfc392830101f629ac3a58d590aea284c8cd8fa10542152c342919d88761afa8cdc51b0e52375c7e18fe481f706ac07d5183908a0cf28bec72903860e8415447e985ba0c0c15380ab130119265f7882d04b60bdc61586490fd1345e28d8d2313ba148428f801922fa071c4d981c113360bec0d5917f038a32ac8c1878906c2345c56f88cf0d3a1d2c509811714a945f628d917d23061c943c485330ced46663458685232f1a94230517d8a36460c28d87251a4627748bb89b322fa2fdc1cf89ef05ee0d8412d851d141e1d8c33b843f14aa1d2c8cac8cf2327210c19e517d8a3645dc4d985210a3e00643948725171e45f433b8673047a0e7421f81a913de0bdc346873f14aa1d2c4668a99230a27246ac9062a30b07840ed86bca2ff146c290851f00321cbc3988a111366071c8bbd17707420e8c8be51778e520aa4723853522d72e3c3c44d238a36148428f80190f4a348c396872f0e62286450889b30722071c7238b8f2319413e1ae816b025d391e39480ad0551348e28d8e471422348c46c87d5119a2a644678b0722d6148428f80190a3a283c394917f209e28643af9177230a1b4c3b88361232646543728a14a32b017437b822706ae0d745e583b5029a27246ac89ef0552418c4d9519380ae08841ab835d078204ba8c2c5210a36147c8c28018a3230e241c3805ca30b1c945ff8a14a2ef06ac0cb81990382071c4cd89b30d3a43ac4f783b506ae0d7c1b08389025e0f9c0b482db139143ae1ba83d2a09f45fc28d8e471422348c46c87d522d6148428f80190e5245dc82789ef230a0714655918321d546168c2918ca31f1a94584518d8e4a19dc220853323171e248c4c395230f0e4c02e51858a36460e3718a14a3031e1c3c18395171d35863928d6097ef146c3928bf6a2ff146c50d4bf78d1a1a6c5fb517d8e4a017471ecb8f1c79391e28d8a1b0a3645dc3928e4722f71b4c3658a149c8f146c8bb872922f6286428e852122fa0d5c1af83951c8e1e528bec51b22ee1ca48bd8a19209e27bc69188d90faa233454c88d51a0a233c444916b1742146c290851f00320f041df8d5913921a3c394864722d61474507850f081a0d743c4810f025e355457384a31ffe16dc2dc86170e0545ee69188cf160e146c28e8a0f22f31b546bd51778a36148428f8019044e)) (q (ReplayFast.packedGroup 6 0x235a5e2ca4b0e72286c7bc91ff017617e451c855d04fa447c8f089a9178a2314066856f16d627f458a8c36978b292c51c8f79223e47844d480bb0aba09a431e9153016205c48fd8a0d1cca13dc34582c7178e2524350898f0b12024c5fe87970f521e6c4fe8a45178a054c0c351fb81761ce45258a1b22a6158c0b88a390aba447c8f080410022383e2798e0ea2a7292c51c873914363de48ff911f23c226a42ae856f16d627f48fd8e0a986f263c0be87a90aea0c1450686a1006e329c59888d711b22fec3ea80f501e630dc8a951fb931e1ea42ba83050d1a1d2c46a8ba3162a47ea8a9c07522a5447e2ae8a4b223e0b3c51c81df24061a0c90bc63b147d480e4c787391436161c4d4830514721a343d2874b11aa2e8c58a868d1352263c8fdced51419447e5258f7914721ce450d855d131e09a4345863d118a033460382d7060e447c4fe5153941a263c65388d70fae2fec2ba893302fa32dc07a84cf028a454a88fc7a7242d41c6006801111893de65258a3903c202ec39c8a1b04d2484c22f856905b639ee0b9800e8177292c51c87391436447c7bc845f08ae283473d89a90d42292c51c873914363de422b8a0d0aba263c88f845f23f639ec4d48037241227f41818589088a480c499873b0e2a1c3c3a588cf11aa23644218ba316ca1f5490e847708f24864266921f077a27ac1a1833d017604f4838521f94721ce450d845f001d39ee73d8c06a43b0c0c2c4921b8e96235c5fd803702fa03ca90cd16703e947ee2ae8a4b131e447c39c8a1b14723de422f920913fa0c0c22b8a0d0b12117490188c5019a301c4d486a123f61d2a7bcd11f149628e439c8a1b242a4864462863d1ef1486652592131471485e8e789a89ef314947bc5215819a149c2b9521383c218fc3455211819a483e8f2868aa4170b3c345520394961ce450d8a3904d2482c90787250a4e480a907c573241b03348f2872aa417292c39c8a1b1472447c22f87a913fa48261db896904d20c1c73282d6a40f1e64522520588be48060078fbca23f292c51c8739143609a488f9201019a479439580cd23ca480e2928c65118948066ab857323ff149c29288c4a23f09a422e91fd05b6355c340911f118947f622f8cfd819e3992567d1f111a9292e52583c3159e33f240cc8190fc947ee46a803723e32e8c0f94cfd94960f0c2ae87391302284c8f0899b19fa28648f889ef0c92473e18291cea3f305c43ca51f187862dac0b88c8299fb292c1e18739142647842ae826919fa27bc5b583070192058c16991e503c200bc8f88361070a1e6439c898113360c1439f87050e1e1a746eb874b119e2c1c3b88b330da6285450791f789761b228f8c3fb04a209041514cfd8e72292c1e1855d13021cfc382870f0f3a47c42fc816d0c0a375c507817d0bb6188c44d8b07174e1dcc67e89dca3e3292c1e18794a3c309a41848d5c9f7b117422f800d00652d160f0863f1b82003a525ca4b0aba1ce47de8a13165a181c61189f50f52261c181817d0b0e09a48e789a106122d140ed91e108a6116450288a70d361d2c46c87d5014a0f541b082a4a3c347442b98527114d3ef65258c230aba1ce48f98fbd130227bc1818c0723c147be008800d001e00627ded1ef149647c43c591f508be47442b987250a4e3ef434551f5a2ba25bc33d87250ae547c63c68a4b04d247c416b82dd168a1ce461191f30aba181c78a8b13239e3fda8f9c7970c921e3430387a9162547c65b88968a3df2d541348a4b05aa0c2416e82db1846157439c879512d2181c4c089ef23c3473c4cd51d58c0e3992525ca4b23aa03348f051e38d3a26828e7c5870d3a473c4b54a4ba3c615744c380b104d20ee416282cf13ea1ea40be83030b0e47bc15282a3012603bc3ff8bfb10a6235c4b5874b1342073452551ef93ea0c0c1b0892907aa214c3ff8bef01e61d2c01a868d0d3a08744d051ed86ca33e44288b07166547ae10e821b23d3090412951e3a3aa03348f191e50d16479e22f8e64a3cb18fc31e802ea3c7475406682cf23c33ecc72b4bfd860a00dc3a58bfd01e1223e180888e96630c1401b8b30a3bf090412851dd8c7628528ebc6ad0d1147562ae87391426034c04582691c9f2ae450a455d84d21cfc1858e4f0aba475c0618e5723aa01940f0863f0d0a1a2c22a80ab23b20a9c0df86bea3b71e5c3c651d9838e0a9a8eac2690aba1ce48ea51d78aba393c18582690e720b5c0f0803123ab18f48e9c0eb0e55474672985250ae515762ae830b04d21ce45098ea707862cb43038eb2a39f2fa43a54e4f8aba0c2c1348739002602fc04f8c2305ae0b541e191cf142642b429380911c9e07ec15351cf8e7203ac04f80bf04d20c2c16b81df002609a464b89489c9f040c0a581888abb473c18582690e72286c51c8ea71172031c0ef81e10aba00c4293809f1dca0244022816b0206393c1e481850261157651c87391436031c2ae51cf861609a439c873f239e286c51c8ea71172031c1de8e6d162d473e1858269077e256c16a8ea7018602fc5098d5d03c225a4017845b0c7a377c3c78e0b0c0613dc8e7838507221eea8e7c30b1796305c0978057014e08ac15586c90cd6074a8e6ca39135227046478a30a39706840cd8218a39309bc13688c4a38f13ac3d991c508020ff40ab832b00ba08fc6b8835aa38b091412851c38652) (ReplayFast.packedGroup 6 0x3e3c3038609001a3e3c30386090f1e3c541df83b91f62158c17d90c7168a395c4b7915d162647cc3198c0b0d1a228c2ba850112813e3e7c78013242a1e541e18fbc9f1f3e3c3ca51a180620b6a7c7c3c3168a3ef47c780650c7a482c7364f8f9cae47d2797c36b12ae3b567c7833e9d5b3ab451b8ed5017626e415889a10e72284c04b87991e5e176c5be8a1ea05f09cc0314f2f8e2a1c3c1df83b913c627d41b590a91d313ab675680bb13720ac44d082fb0e72284c04b8c8313ea1a743d3902f077e278c74c885317de3cbc3a5502f9d5a40ba76ad1d31d5a025c76a8a37190627d48d0873914263cbc05d89b90562268417d869d0051474e75680971daa28dc64189f5017626e41b18ddf13c53b5604b8ead1daa025c75691d2a3bb1e6451b51d3a3421ce45098f2f017626e415889a105f61c3c3e688e917de478c3a551a18f361ea451b8c8313e9454e3f0880702293cbe2ba858723423cba756c73914263ab404b5095963e1e1c1cf8b8e9f7f031c18882d88563025c39c82b114263efc756c6091d593efe7df902f8f2a025a7dfc2b10e72284c7598987012e0ee44fa83bf13c602ec4dc83630e2a1c3c3d490a91e792f162c58fbe96432fbc653456387860042225c5471be202ba158c0970e722f14158844b04ea09cc00c8b2108b647bc2258273012e2f14158873904ea0064590841503be383c4ff869b01d6192439f83c30ac6260417e8ca711ae1f5c3ca85f90b3e3aec2eb85409643077c590844a9c1f1ab42288a8c8ac70c54707444b8e72025c5e282b123ba112a236c6ad22bd112e39c91d28563077c81782b1168a077c81782b1089611b41dc8fbd0ac61a2c34487250c7a4794346856f11a62c5c2ba82f70f4e0d8c45990950e9540be0ef8f778e4e3ca613a827317661a2a5e2c1df01761ce44d98f290e4e09d41398bc511753ca605d873901d62ae44dd4ed593ea0ee43ca4ead8c0e2cb2736c01108b247425aac6ad03be115c344464996aa0ee43244e0f8786030c16c4bb388ba00ca538c72714e1158e90a8607001911b6158844b1f7a0efc86386070d16485431e889288970b6c81791e5178a00ba158c3c308d9025e39c8a1b0a3602ec4e08a390e72286c04b89fd05ee112c2b180c7019e03344c791e51766077c0f08e6d12d226a402088c50ad6382c719868d1c1e283401b82b09767158c51c87391436033c8f38739143628e4908856294df0dd41ea45638e72286c225856d147215bc22e8ee70ac60b6c0b992048ac728e439c8a1b089615bc22e8ee70ada02ec04b873f03be078473688c502e605b416a809101420cda225c0bb1382025c4fe82f70f4a28e439c8a1b0e7e15d4225845d08ae15942b08ee7141a29bc4d486a10e96233c56f8bb303c239b4462856305aa163c19b456388ba3b9c38a87050ac605ac4f58ead01212ece2ba89c113fa0bdc22b8a0d13521a843a588d90faa117477385610aca0b6c2b18e9913d529be51c87391436112c22e8ee70ac2159405d89c1012e27f417b87a503be0b6c2b189eb06c60f4c1b187150e1e42a22b1c45f077a47d2225c0bb1382025c4fe87a514721ce450d844b0162031c0668563131e479453789a914e3077c3454a6f8aea0bdc5378a0d0d42486a537ca390e722a1c50d444b94721ce450d844b162a2832280cad90e95112e51c85750a0228c422589a903be06d451f444b8f4a1a5422545018e72286c58b8a39149626a43198739143615d405d89c1012e27f417b87a50d3a1d2c46a8ba30a023ca45064a4b8c6629c23a4c6a70d0d14064c78ed51351112e05d89c1036e1ce450d8b31199a263a0bcc45f076e480204bc7a50176270451c87391436025c00980cd04ea2c5488f8a0d13521a6c17d8179088a3ef46a083b7131e0b6c2c48ca7006e1a0433f88d516622d940db8477146210a47544179817627044d482fb0e72286c51c80cd162a283434d87a51266485458b856f0bf2263c2ba8178812f1e9405d89c1147224cc39c8a1b0e0a454c4c782fd012e09c477389eb08ba1d2458a856f0ae6140450685750bf2077c34d8ca71352233c46a88d70a0a00dc5988adf16ca1f5c23d8c310c42134422547498e72286c51c8ee708ba1c9c53745018e72286c51c80971dce117459040978176270439c8a1b1472454c4c782fd0f4a24cc3a48097162a15bc2b9911f141a15d42fc89a90d3605e6653803711aa235c2828b650fae3b44313862102f21344598844b836606dc7bb40978e9202ec4e08739143628e48a9898f05fa1e9449980b1019e2ecc4628407241e077c4b489a90082292c34e8a0d0b122ff465380371662025c04a88d5035a06cc3de87c116ca1f844328501089611e25d9ca390e9207849078a388e9302ec4e08739143628e48a9898f05fa1e94222845f08ba115c4628a0d03c218fc2c4869b0e9623545b2920317660b6c4d480b10aca00dc5fe874908ed480e1db896ea2a7031c58b831122a547ee3eb8626a2a711747738bd51189447e18791ba9ef30ec41ac4c378c7a2f1622e868a94972a1c2c58e0e8f7f115c0da42b18e221c142148439146206dc15881f08abb094420240bb8e721574525898f143628e405d8f79178a1efc0b98fbc8f7f15a460389a9060a115c50680370d42162422e91ff0ac2352413482db16d627f473687a902fa05b465380910f7e))) (q (q (ReplayFast.packedGroup 6 0x1dc52152578106495a941c7ab13f54a0671b8a3ca4ff1e7c522527d9c021dc293dc05900b60eaa1a4c34924e2003a93cc9f306ea26da93bc74f1c0d49ce93992758e5a1cd44de45618ac21182939ca410e6226fa938c17302d62f62937c7b70eb149b639b8658a4d71cbc32c52699c0228f2933c77113c20dac4db52658782003a931cd230e85498672d8742a4bf386c522525da1f627f292dc17302d6174292cc3c3001d0d261a48a3f0c8636fa893d25913d228bc89389bea4b3458c92a5257829a04b292ac00513d5492e52a8a090aee285a903d207148512ae3988004869314741a480670026180c54985cd1fe612ac27a810f025a05340a787892496493e247854497eb096c5fa4ae386d62b8a925c51d002e110c31c85450aea492c926924f24a71d343c6524f8d1a1cac12b826d04e61e343cb8a3d249e28d4928c72d1c69493e71b88cf108626e45fa89e2a49b1a2c0d0872aa4972cd44b1858f04e62f5a924c9a113c627d474c89b8a48f1f54922c9e313ea26e479e8986a4870ee487152418a4615aa91fcb4b0f1148f68db923b860e0a8a91cc077146948de3a092358e5a1cbc517503f863a3f9281ed03d207d48ce72e874a9a3f0c8c3f443498692347c25c8a3e9a3f0d2468f5231949228b278fcf1f148548b631f872aa3731e243c1838b0f71347e6028a3e869309dc1a4863921990d26301922d1a3e0ed413b80131fe614741a983490246173439584ab033a435c35a91b8a45f273c39e8a12a45b48b4255918aa45b1744915c3490f11347e3018d1ea4531e7c3d28a40a44f20dc4678e3513a6262c65a8a16a44b01dc4e9873d142d488e0758f02a44306d45964fc9a1463f2290fc169010e036290ec5ed1a5d43e629490f8a437073418d82aaa0e3003c838521980ee1e6436a8b2ea0a309ac82852158d9228fa2a7c883106e153a908c51d1fe6349c2e9520fa3920aa2905c73b0bd6290c172851d0e720d8477d844116961ee277dc73100ee15242a080930aea3bec144473b8bd6147476b87830dc62e3c0a781591fe6174c69385488e731e5c3d3879913fa2994522407780ee1cec39c520386c246dc3b9903da07a290a8dec05d236e46f27a5c1bf1e953df627391b69ab314442fd85790aa521fe0898c448e7335644eb920310fe35644eb8f7d2406415422f873901d615cc658858f17ae2ae44e852038c0e182482a487fa4060eec43f52058e5609b41378032a4071e544eb520183ba2e828ebc727054d1d2631981dd0e91475631986830d161a9c0f1515587761e52539c63b14e521fe39d80771efa35644eb887f0562271a43fc0771ab2146c43f4ead835607ba43fc0770e7621fc4e685830a0a275c6ac8f7d22aa3ab28e9c69b060225828aac45f20aa182422e84450c661a6c4e287a70e5642744e191550ada474c3a588cf11aa236456f8b650faa11c421491d50d4e264c74c89ab04de09b45d951d58c661a1433a89510356073461589aaa3a7163c69151558c1239c2756c6330d161a0c35381e312a22b7243fc0770e7627146ac87391d5a0b7417b83011a4621fc4d591550bae463e075858f2185455603b873b13261a6c3d38d590e721c443878d3d13aa03ac80ec58f1d0e02ac2a284e719563e847f0c1c905553ab62c1873b00ee141434d89c50f4e35647be87390e96235446b8d050fae03ac7568c750c5217e40be89790b1e3c562b5856d08be03147324ead8bae315436986d513aa274431d86cb0f1224b455c4e8781563c5a4b0c7a70b06258462a4e238d161a2431986be981718ec365487f938a0bdc691887f13552e8631986a70d0904460888e8695031e9c18083d290ff10a407580ab22a9207e22b91d68c93053c09842b1950e2c5405dc60923a9025e060809080ef1ce404b8ead18161924158899b017626cc17d87150e0a1a7403b87951bbe0ee41e189dd1fc227bc1b18853233e2fbc0db874b14222954269c633231d01de60587391d5a2a043698a150c761b2427b91ef18161ce443f8a11017626cc158899b036e1a7417d80970c0a283c0f78ead18161ce4540887f1422285431d86d30d92128c36c80bb13660ac44cd81b70bf21a7417d89170e2a1c4c38887050e1e207c5d18c0115be222446a828b050e134c2dc914d02861fbc03b487f95021b4c2fc87391816025c7568649017626cc39f87130e1e18cc5d08a19142a1b2425184f71e2a25a41e1860502e205b43c78a0f0f76176c5e985b113ba21fc4768cea97433ab43198ba10d4a1a140f08e2297432a0436985f90e72302c158899b0d3a025c32480bb13660bec4ff8a550e96235c46c87d70faa31d42eb8b1f0f122e844f74a818e7203ac6058739017626cc158899b0d3a0bec04b8ead0c922a043a588cf1802465c50891d3116e407462989fea32f1c443829196a03b18cc352872b04ea40728f9c77d02bd479e13a827312192a0639c80bb181626cc158899b1d5a15d452a80eb1cae28440db870505f61a743888a80a3a71ce41588c0b13361a7404b8ead0c9202ec4d982fb0e221c144558bef0e9615d452a80eb1cae28448cbc1b70ca93c5636986d5142a284431d81b50d921a1420e91969caf18cc35290a69c473ab431986a5056202ec21f8ea898173ab4158809701761cec39c8500968b388c4c645019f1e182430385010f1636b4393896e8a03) (ReplayFast.packedGroup 6 0x225c74c87610e6a12943b94e3593ce33ac4de4213851a0f742dd89210522197c2eb851d087e17b429f85390bd6456c9258e3524e63ec498286bd2452084c1dd8dc30e562e7613d8b2b173a0032109d2730d1a0f1478092d502ca04141098106a60b197c6de86a715724a7c4a8868a9f630f0c1dc81891b861cac96d8275057a3d3c7d891ef1e22431c016810d06c64b468d58ff69c6b0a341ee85bb0bd614fc148843f0a3a197c2738e350d7a4b9c8714e3596ce1a9c70f92051bf916ee29485ba8b8317043644de18e56387c137806292430f74148865f051a148c39585bb0a72456c2b6816f0112370c01745bb802a12ec96843e58f5627f21eeca3f07ba496c6f043dd947e0a348ad85eb0a7214fc148843f1bc205cc2dd866d0cbe139c2eb85ff0f16180c395929f12d21a2c71a8759260a0f741f2800f12414c1639582bd02e60f1271ac1730d1a492c91c86bd24524c149839273147638d4984c8cf160e28f497fd2ff13c94c1e97383c4a60b05cc2fc82ad25c609d449e8f1124e632e296fc26d04de35226f0c28d1bc2005429492dea60723ec52253018ee628f297fcceb13754bf60ad815d055137866f08a3ea5f7019c1e652e386124ab26f0c28d0522147432f8de125c54be64dc8ceb13c94bde4ee80b512f54b9e8db921aa5c71474967828d22b60a44336865f0e560f143c683ed07c609340d2822ea47b09a491e4a658f5e299296bc7ab13f1449e89392d38f321e844fc512793f61e9c5204ef786164ab26f0d2d325b61caa391c26f0e450a4696b8a7d25ae0a34148817322b6370c97384290d1a37843098dbd147137862f581730bae180c4a6800d218e385431588a30ec24b8a148d2e725ae0a342738f890522123428e853f0bd6456c2198ef724fe37846ad92f70d6a0f340b7816b1d92018c048826f224d4bde2f5915b0a3a175c34683cd02de05ac7648063012209bc91a927f257249fc52288cf160e386c3b78ddb1dc53786977928f1bc14bbe76492ec9b87088c00786431b85378694285d71bc14a9613492a4a5db05bc0b5806304ea024277bc28d25ae0a44219915b0bd614fc24692e709ce3e242eb8ef707760ee497692251bc336ec7648e15001a431c46388a30ec237844544ef78bd64bbc97b86b50d52456c2f5851d0bae3b243c687970e9e0f140b7816b00c602444a58257146e26e44f1836b19d61d8477b52f78bd6438a96acdd725aa27a450c89fb148226fc4c6836323554b566eb92d513ba27644bd89e7135a4bd61ba91aaa5ab375c912876125e61dcc96a8b07244e26f2979c36b06ca26ba978c09100c54bbe1e1924325db1aa46dd8b2ca5d7397470189f8a5d327845d389f28523139c23984430a3a17b42ea801505214b9e14684e71f124b9c0b985fd002239945808442a5cf0a342738f890a4614e42b552e58bfa39942b752e1a36e0a9296bca3f25c24b5a971c79f1a794b863018173250f00440079286a5af147414692d7002a4b7e20b92d0a5af1474967828d22b617ac29c853f0bda139c21484430926120492092d325ae1ad4354806f078a062412a890b25b61cac3228c9f0346069c0ce80d3049a2bf41d352db84e609d403252d7a4824a042eb868d25ae0ee491292cb0c5628cc35692d8a59748a4934923525964b6c46787411492194c56188eb0ede4b762bc8a18a5b749a488952d9a49a37f296bd243078948d691a8a2d0e66290296ac741119e2c1c3b98a1913f646ac4c652d3a59e349c00692d1957a1752967c06702d6349c2ea52cb945a34f452052718f663b1a92dc1732443180c0085113960e1dbc51e4abd82a20a460b5812c851b496c14682910cbe147455e86ca8693428c1544291852249c41469221257a496c1a492cb08e6444a910c34924b60a3456390f900ca49c491052cd85d61d0a889c6c90d9a1c941a985d2851b49c492d828d0cbe0d2421c91131c764b260069221806625a4910511397b2371409680572225493e5f48a809b8b14ac6e2800c851b496c938851d259200540068ff324ae493c14652c98692496c93882910a3a4b24965c43311894b2623985d3025a0164960d0d70d910a461a4925b24e214745498290851b0a349608442a58f14742e685cf08e6495c92752c58e621cbc4db52c3939a0bc44c252c180b642fa95fcac72566173295ec00d09ee436e29590daa5734a1452192a70e854ad68db8c0384de300a797c25b1e5d4a6628684faa4b728fc94c83490cbe4ae492d5289a36e0aa292dd25b25124ad295dc0a501460e9c126805c91f71e844fe4001800223ea95cc5290a56230a92dc0671a4e496a95bc25b06c60cfa485c105058a0432073c0e712154ad639585cf0b9a02349595299a5324ad41da8a3ea56b4a641a4921102564acc93892b507964a3400888c2a56b0efc51f52b39a4e105c0325299a53228fa958c65313994abe5d9856ea55b09a415352ab800a4a8e8b192a2a5533c2c4d652a793ae0b944e052a5860e2522951ca2f0e6e26fa950c5fd002200346a4529f89024a7620a8460a5330d24908816b25324a263019288a5370c841525299a42205ac92b851d0b9a136c20b924f08854a5e0ea824ca52b1aac6fe4a5d94ba274c16f89f894bb293c52e529384d22c72948c7a514854a3e3548a38a51b180c2e6928b8a5214ac032528980224a1e00688c2a50b)) (q (ReplayFast.packedGroup 6 0x190c9774f89878e17ac7c486b7091e3d9492b8ff3260b003c00688a6a5df02040174f899f120f1c2f582131b7a4c1435f92c7091e120497789530c254c4e19a8948a5eb180c7e04f89947e0f1c2f58f890c06349c2e98789029e3f021e3c51d078d244618d82a6891b0b9417e8978878f0f1c4889305091a28e25f0c1bd042912361e38911260a1adc240848d0f9e2f84835c60516592f861e38911260a4c4c52192390d6e10ec240848f08521a3497a85d70a7e456c2b58be1239241aa5f0d2292472290c51b92351e3e2f82835c1c925c641aa989c2130f292f8691b88cf18022c1c5f0506ba45248d40e482a9054e4a241b082dd0642498c6eb88cf160e4c4450c89fb20d62632988c7790ee61d847714be19bb6278436a8be111514c3e0938062a61b093c0d281bd034209341f98214a05f09d4817530b8daa255a982c6ad1c3b18ec23986c892230f1c10984290d7e1ae4247848125de387429f915b1222254e985879492231ae431d868d12a64b64462826f0d9608f44884e1d878e1afc35c848f09024bbc21d84290d1a4c1498589530a8a02940568e1d1d9201724a9d285245248d44a98a44a61718ec6de93078c0a25ba4a9c005148627844ca92a9135a2774771865705f62b6c4a95305878e1afc247843b25eb4b3c2a252ef9b7a15ac58a86011cc90f1e28e83c6a4cf49a49409237119e30045838a3d0ca6499a1e3d2ef078d4bc60e482a2a5df28fc97884e725de110a978d0371f114bbe3568a32878f0f1c51f52d984da48b2965cf89242249542a24c0b847a0aa21e3c6bf0902123c35c84290d1a0f1c97785d7250228ec03b92cb0c561cac60592d8a5df3e2490885450c0a495a975ca310e5e290a972ca2d0e6e26f296dc56f0102352279ac11d024e3cd402e52d18b9a49542e952cf8b9e4b1c6c780831e6b3b240314d319a623cd2950c72905b60b4c1858ff8a4ab05b492b5241930215f44bf4a4f949e29744d55061821a252c8308108a44f049c006521788e6110c27385cca3df06dc4df50378c0618149434fc1801a04b27c4c5cd258e36ee0338d2698174b6c139827500c64a1a148cd3f0ee50a364f489fb137e3cf44c642138426302c109828d1b760a4432f8fc122b50a466dd828d09ce0a441098f89088612343548a3907821f3c5964dbb851a0a441098dbb0cbe19b4358851d22b60f7474d4ee78a3a4b948bf4dbb851a139c148844319c71aa451942918522084c605c52914fa3f7420d8417147e14a491085d506a21caa485c9cd05ca26da164c2250d9d0a46109828d22b60a44485865f0591242e14682910bd6139c60587b522b614fc29c82131f12110c24986ad12160ecc1d88387049e338c51f82251f820934393820b06ba101490f810911f9338e8ad83870a3a28fc1128fc10c861c9c8728d489217456c28e890b147e3f043218727079605bc09492f0921717ac91a85ed0a3a0ef46dd818919c6242c6eb8a4313fa29144e08a1b25ea263a605c29104263b9c1d98c0b087e1af451f8dbd20e13b9e148828d22b614741098ee71816197c7e083cb1fbb05cc9674fb18e5609e413b8d4898170a34109915b05221ae451f822518153be609483ca9dcf14741388ee70cbe1caa773c2710d72370e90b872a9b770ef492085fd001e4a82671d15b04d6428c1a4823b03860d74199c12b114d0a46146915b0bd614fc2f685390426139c1df83b507820624199866d087e0d2493982910d4e14343dd9053249611946718dc30f9e00348f78b131cca1f2470a88c7005a3b9a671d2252496449c939868d14761d0491288cd153226e44e88a5d20b50a46199866d0cbe084c1da828d22b614741484333851a084c1da85ed078206241df915b0bd614fc28e853909ce10a47c48443246a124c24683c7066648a46dd8ce30d5a06f41058a33021a1f3c6eb8ff7001a47bc58987c91c2a4154171817d206e231a671cce3009a07526ddc23b048e09ac0e482a506ba0cd490f8b5c86670efc1e39225246a0f041da868d06923be49148ce30d5a28cc1128dc303d21f3c0068e651c2a041419988c68f9f180c6dd43338e4e18ac1999263042a233c4948c0106ba04ac3e788a299c748a4393862b244a48d434686b906622ae40868d2125d6338c6964ef987ba1ab47e08a329dcf0dd408292d099c749a43a188cf227628aa1eec3b505230954148872a878f17fc920434984d60d22164cfc1147d0a461a783450499084e14682910cbe0f7410983c71d360b222e0cee70e550f1e00b85bb1c7605cc00842c987ba0a4432f828d0b820a341ee82910cbe253410983dd0522197c336828d0bae1a3421f853f0a7217ac8ad920705920f1c97d83cd02de05946f0927319c61a9c12784630f6a15c4365924b138208f42028327244e2c1c4f58ceb1489338e93992851243481c92a42c996ce24849778dc307920c3c127872b04ea0b240168214924349cc903892124724952490cdbd25de00348638f1100ee0012109c3dd0522197c14685d719c624842dd82130d461ac435780450a3a17b429f85390bd6456c39582571f624b5477c83bb1b862e7277cc3c51e02059408290330f2e26e47ee8ef9146d3f764e1899513b225ec1708fdd17e225aa77cc76125e63be296acde1078a2fe63d88bf89f630f0c1dc8b6725b609cc13a8f4f218e3854979879f1176) (q (ReplayFast.packedGroup 6 0x1724a9d0db114d03861088213251e36f40708277044e003c094835e81c34a3c4a982110c76147407088c492a7084c4a9532584ee3592965c27911894a3e1088213242204a40959325147d47be8f789a695c709644e848f3844e0d7a20fc26b070a40fa108c211083e23cc57185eb0f061e243d992cb1a864a3c22152cb84222b8c2f587830e9a1e247d084db0a3a4b447b24ae391e6107c10892cb0d521aac239844309ce4ccc998875308521a34571847300b2139c1e3851d04260b5475a90d4a6671aa4239844300b2139c1e386ab0a3a4cc429e8753245a2522998c51d25a21512571ca3113d629144d489c115c6275a98fd2ef21594bd65228c0d981a27aa965c41f14714a0e28e92d12422349c0339256981b0014527c735138123ce1088e9b083f084410988f3083e1a8c35484730886139c28e92d1149e1512479c2110f5a2b8220fc213042223cc6068ce1083d2b8e36a8ae2981b14742398443242e016486a860525e9107e51b821111e6107a21eca29134227d44a089b8883f1ad420f89e3080228a44d089f5087a26e220fc51d083e11cc22186bb00b2139c93d8323078e4b44152441f880228dc35a851d13c6303429f9241145226844fa89cf0daa1ccc20f524184d20c34956872b240706744a44c0d891e147496585451c3e029445348f38422084c67082110a3a197c39586b111e630342eb89e3146e10044dc8ceb11de1f54924518584aa0932606c2110a3a197c358872b042623cc527851d0a8a278c51b92f3010a024c2008257134227d445389b905e609cc39a8289139e2b7c428893e949f1d343c748f39bde09b4453443d85e6334a200c79f25050f1e39485d31e622caa108c2110bd60f1a1e8c60100190f1e4798a4311e60f1c2008211245214fc353853909ce19b432f807707a210f48db920e87a301dc91486a70bae1a341e8927326690f4628e86a70d4a175c34683d125be1caa1e8d24b124201dc914851d148a1d0470d88cf160e0a449018dbd192e0f42479c3c70422197c1098a4f1476084c108840116fa0f1c32f86a5149e1a3464484e70bae19b4479927300ee48a49258741119e235c58387d725fe28645058d791975293e4a6879491e7147495a92d912a6230a200d241240e100243cd2b5251209b44634401946a4904108853909ce175c1e3866d0cbe084c346843f0d7a17b429f915b0f6a4c7c43c824f25ce49cc2008361148a48e43468e1b0ee623a45f787410e86384c16e92b91f7e369c8c2440188020ff419381871c7e019c47984630ae121e6490923910f24ccc3a087431c260b7452780c7181a3fb40834879a5c621e298fd239249624843a0931f119e4b9c5838a371c364cc43b9531fa49648e43a088cf160e28dc98f920f265d4cde67589c0a66b39743a19333919e2c1c522932f9c361dcc97989eaa48348a451a821304220f1c21f8b7d0a7e139c32f868d0d7a01dc2eb924b24824b9c9398741119e2c1c51b932f266326e41b589e2a65f1dcc996c76113c54c7e1b0823d0ee61b2c71b5241a4821cb451b52418f76492c03b85d70e82233c5839241129a1e4a982d2f3263e26b2920d281052228f2905c0c31cc9170616e810a895701dc21ec9eb09562702108c3c7042210f432f878908823e842e050eda3ce1caa2e0c51d13d6270412d920b0b82275a801d2411f3a16044ff4de992d2399416c4de189f2118a468d1b711a1021e043802e887b084421e8a3e9243290c2e2c72d148910f61e3865f087a43b434683c70cbe084449085c5087a1a9c109844110f21ed479a8de91db22f621e8c3d1199521e68018a42887b08442e28921078e197c109868d087a1af428e84411b7e3784982932c880321e41078400a60b147479a87b517b21b2c3958167034a08a41278400a34702a42a24de1a00628d221ec3c70cbe36fc10983c70cbe084449086b31bc21ed421e93051e6a37a4200818102ce01742e78ec923454cb6395800d23924caa6f0c2110b8a28dc3468de114852e16017803117094ca64e082f713f946168c28030a63709a418482a2924308441e3928526364ca43538441236e49cc490532b801e09ea994c2111471400e5228de1a00627aa1e8c26f1bc20f4298dc3a70b8a0f1c32f868d0a3a4334136826f1bc201941e8500393fa44844eb45c584220f1c32f851d0b8108461e3865f042608443c485c52652400c995814f26354cae2e785d30c06349a994c5c5078e08443c4865f0e564c5e49686ca8b8b084c29593170b8a4c963ca860326494c9e5098c79130d3e267c48a14a64b003c46145c5878e197c10986c90b8a1e52991c3db13e94c8608e805c8423084c8018210a63f0dd44ec531d801e229a1e8cf11218e3854589912120a9084628e821115260f1c21f865f04261cac3c787bb001e1b2c4a986bd263a00341e84e9d9d3a240a1e8c031005a09ec114824f07a14c765b38275061e3612108c3c7087e1474109921124ae151492b865f0e561e54595808d0bfe180c0a7814b0b3e322498e921f12de1af4193810304220fea98ecb6704e60c446c2531b96561caa1e3c51d078d4c6641c8844903320640dd53178426400a967c26113a53e2663c8988878f0f1c2f58f8900ce3cc469384b30f122d2c3c187b9078e17ac7c48f3108e6123c7b280671a4e12cc30292ce9f2f1cc47cb8742a62b) (ReplayFast.packedGroup 6 0x4be29e7cef3279d4f9e9218794a7071cb403b868d0d7a29540e5824f0e823b4c4679281160e1dcc3b783610da64f428d2c7bb147212549ae806727a6456c2eb851d0e5a01dc3468bc516fa1af492183ed07c6072c769928127a21b4c3b788e917de1d049c191a4a7a33b4c33b93d104994f9625c8954892b12543c68a38a7c727841b289f2a7c327844f9912113994f7e0b2816f02154ba68638b1327ba43ea68dcd1b25d14f76006800f0daa228a970c31b037e0aaa6f6c31b25c1125624a8a391bda1e529edc5ed0bd2317a963d2c727a537b66f687ba892b12545194fb98aea3ee46f24f2f8ec23cba24ac4b91472019c35b86b90a3a2a4c2ea85ed22b62cac92b812d0f76004c127879524860fa41f181e9054a4f6c1248215092a124c2a353db8a3a0384366854711b6125410a53d987824df403153d789ba17529eac7c906d6431a73ec7611cf92f665ec8bcd02d6495a9e9cbd924ae2f329e8c639045d4f3e31a86cb122a19da9d0c4b927414f361b291938ec2464a90ac00f0022228a2dfc5bf24294f2e5e68949054e070c8ad53c993e628444e693c313094f1e4fd89d514324f0c4c64c5f9f82004462f53c59dce12fa9e1c17d001138369798e0c8b93190425d85c8a6a3015c9a853c1852a38629dfc3bb0c0a1e4a49dc52912754ef6060802ea77702a49d253b9844a439455088c4a76f17ac28e87870f060e447d084e909be4ed69688bcca7673cb42a253b189b21b229d7c58712ed4eb64d682fd12f5439611290e4a757067c0f453a9825601929d3c5990a814e9628e8cae8487091c1218214a74727d417b89b89f9310a432b4daf824636bc7e450718a1212621e8d34f118a04ac1e88b9f076641c29d0c931235d025e28e812b04f2025a9cfd10f22b54e762bc8a12866714749c980ab26d20ccc8ad52dfa70e456a7bec5931d0e3df421992de9efb3a1c9c98f7d207d4e6e1728c34a733089c0d4539782a605541524d759aea4b7a9cac97b12fa2e9c4c653938b32430a199d10f06654e4613b835c9db305cc76c4c7184b61f9a2e8c5cd18e2174289ad135119d4e3e18d81c904294e3628e8540970b0c3c7e38da717094e2e1b182f707a54e264ee825b13653f1e1398fc6a6f309c41d8919126f1025e0508096a70f0e340e4826b05454e1603284bea70715d45308e12a70319049bfc4bb12614d2e4f18ba713e93ebe13c934b1f5e00327e4c26b1f9201721e8c12b04f24d2c5cf83d0a64b190c992537d84f24d2a8d7d15b235d4d3e32084bb269d3c4e0068f12a6f73e843c4537986b20d5c0919374a6ef02c4077493b8c8224ea26ac4d50ca54dd6112805ca6e712cc27648f7847623da9b8cbcd0b323cb29b7d20905a94db6180830312e94dae0528bcc9d833b040e788231e4d3b0637186351d823e828fbc635097647dc87c85d502a23bca9b4c59914c102fe05f802ea6cf15d45308dd6a63f09a433b82a70c6e18e498f53658cd61b9484f5363814e0aaa530c51d14c14d862b984870ad9446e56f8b0712ae446c57b413ba6ae456c09d51a58e821d0c2c18ce993620b944e348a7a34a33a445353518a3a02b49a84e7d86d639f29afc2fb060a25da9aec66906654d6e8c88f78a6b3233c583877114893de61388f78a6af456c5ec53559b1634ea9a9c3c116593eb67d6928ca1cb09e48725351a2b615229a7c44f084d4d3629485cf0b9a048c257805ca69704ac90a8ac6950b2a1403251bd863a46f2788c00d1e214276138909ca6931d043a5872d134e0c144c6534786f61dca965c5410a9202ac2cf45bd84d61474009812b158e02942de85e9039e0d2290acfd522b53eb625a80649dcf12d400845bd8baa1374851906c842718dc31c802e81c316f4109879501c10846294801102521752070c21101c216f4109851d22b63eb420b85c31faa3b9c39392ca9f5b147419985bd01c2456c2ea812b242a106c31d8faca5970894965534593f20dd44de5215859228fa199c5bd04261e54199501783920a9a199c3330423084420b841b24290cce0708213147e456c1998225154131de1a4826b047631da199d15b202e1c9c32183331fa9405e16482250b863f5480b835aa687160c5035341806600bc2b8533f86ca27aa773c5d51dce3f5413c92b2a597456c36785c31dce4b2c7ea533d8f5627da99dc23d0d9d4ce68c8835aa66b1eb43c745bd8b7a40dc51f528f9f9e23a22deca7d0b7948863eb8cba8b7b038410982110b7a16fc8ad8ee71faa09e44614ee784ee08841af45bd81c2084c10885bd24421c9c77386cea44316fc1af8ee7844a456a300c6030c0a00422fec5fd0c01296e2c68ee681c3038452d84170a521732300c6010021296e07084170a523cc49108a5aa35b10cc35f4a5b81c2105c20d8a5aa30f1e2421b918698ef428c1ab4a5b8b9228fa4a9ca5b05d60bbc4cb45c98a523cc46df801081c34a3c070851d0422084c8d693390b92254c99a45c981c2084c108928f235a4ce42e4895398ee254a2e4d28f0d924a3c0708213042246b499c85c906b209e44535339980a17244794c778e4e172463b4d7784ee35da99ad33909b64ce42e488f3202e0d7c112805d02b2229c99a92bca673174c1a686ce91e709dc479533582e202428d6d28f01c2147410891ad044a2b1c3658643114d4cce72e87429b7b17342e784db0246))))) (q (q (q (ReplayFast.packedGroup 6 0x139428451578e66455a778c7a71de1312e19c91648d330bcc6254133802604ca32fc5850d31197632f865ca39f1e948e74bfd8b122ff2598c6a116611e063c08802a03b0c8480e51b5a10e46d285dc38f217547b631d8b710f1a18244b748e1a04e23828abc6e122ad3bc69af8ef087a347fc1e84b9d8e522e726d7cdaf00b93ebe0958faea2cb1e8c8f645018a9a1402417c63f105d312e34b8c4a9abf409c6af4fb9860e50fa478c2df11e138de7dc8a548cc300b433042919c6e0a42099d16502652f961758be48d331eac34c53338bd64dc232ec6330cb9498e03b9332a4c301dc9a4506d84d641b2926c07724c547d603b92609f2f01dc7cb51ab8af246aa8e3c63f24992ff63508bfc966316245984c6780ee319a4b0c69b12c1458e73291f48f031e048e3514380b6450a6d6c6071b59358e03b8d62a1d301dc8744b2f80ee2cba69ac0771a6934ce03b8d329fa709ac7e94ddba2c6376a9eec01127b94f3e31a93ce914f50044534a85a5162a1263bc05b18ed4a0e29f9282a59b01dc966523780ee48da80ec51b2039486634792188583096c1604f1984b23c62454c0771151344603b8d109d8701dc7614cb980ee32e2668c07719a1323603b8c8c9aeb1ca46ba53bb8bda4eea7bec51b1ef94e6e03b939aa71f093c9c7534f8a524d3a95ed2bd158d16ee2dd90f897eb1d845fa4d1f84da347a6acc0771ab146d612591b4a2c314848b054358a362f127e6c6331f99463e2a6918ea27b13ac89e50d58a3a435285dc26921753e9e03b8fa6a25301dc894490587de2412787c0771e1d039603b80e497bf01dc5ef474780ee1d1a3a2c0770e891d0e03b87428e8301dc3a04a6b80ee29aaa01c3cf28694e3631c9402a52717ac9c64a5d84fa29728ecc3072525400e39f90028ac313e42b0507784da47621f5c4c907d53fe60b090768acf159c7fc4935882e24d2843c24b210d37761938ddca8971b8c776544983b647aaa23c3c318bd3b0631a86e31d8219caa22d327139d510e26f86f4a8833cf45f88cb4a87f073498d83f5043d50f685081cd287707a410d54398f6e1d5aa1bc1cd263542860e390a0a86b4dcc1748976a86724543675431864a3d82a17c63516cd50b624f84a11fae50ae9f98794a8532fc4a0c5427861a1d5aa0cc26105d22b029b9c2df05c625f296ac8ef0faa3a4a93bc24700b94926196875a8793019c1e451a5a49229e653c843ca2371eac4fa44958f5626ba199ca390666322c24a48a79dae17bc7d04475a6e64dea199c495146e28e4199935d0d62229c51989a1137250a44f1836b0f3e18d488d885108ea273c037893f13e911d623a9424914f0ccc519851d283a469431a88a6866728e424a8a3713c61a3451486d50f3e0ccc4dc895711d223ac4168d05284e1ad4502878d0f6231544fa4333946628e424a89e3146e0ccc35a832325aa506493b43338f3e28a439986d50d7626842cb8bf913ea43ec477878d0faa1d3c4b58333130d50a617082f3139e11d44fa5427945226e44d0843d19a611d417089cea84b147431a91a50e5609cc13a902f1e9e225c44988bb27a60bcc2eb915b00d206ac769542385c20be44bc48f191e2418a5a2c98d168a4096812891ca8430b84669541f89d61beaa0ec6390c1d4c7e031806518bd090e1368e070e56068c12152d58a3a4c7a93bc4950a3a387c19192770d6a4d4480b907100c600c401693d322b6072412192f105561e54393853b25a94c7e239921701c2173421b86fb0a7e443a80bd36b04de029480b915aa0e324ec87184668cc300cc03290708cbb198432e931ea83709a439590e3084a158c86e8ba8a83309a428e8e1f2822386435a92170f1a1d342a380a525de00c457e52f981ae024293bc49524ee1ad49298ba4a4ef148c24a86bb0b224d842b58d7521ba114c227878d0e561ec43a794170c864be493b5417a5de2522a0ac7a121f54856006921488eb1ec423a506181560c942cd9060a82716345d247eb902a1faa5d2c523174a15b2a08c30d1c3e09a4920872b215a1904977540f802a03425d2c56b174a43726a8c51d0bd6354224ac4950f4a28d22f7c6ed0bde1e0aa06c79b13a9502e17089bca1bb173486e85d4a81302d4a03c2ed0571125624a8a34a61f43e498785cea80b0eec7884ed584c21d841b28ed521f5500e37781c50ced5006411877b039e19da9ffcb8f0f1219dc12383a4a7fb28545608988a7f705f44c453f9839a4b8a9fbc5eb27a54fd64fb82eb13a1125624a8a32a7e7019c1e250e380ce005425a812d0ba93bc69c58ef107b1125624a90e30d721b8c31a935d0cee3b0479b52c79e4e173c123814f00b9438e963935d21c54dc69b8938ca7e3032c73252c7a58e125226ac4d109a93cd608e8f34a7df23643ea938aa7db072498d53eb82fa0c0c1ec52c78a3a17ac2e792c721f217349f4c11d09663cd654a8f34a5f349ec25f51f7835208fc11651a58a3a47da871c51d21c6456c9ab8bcd0b9a12cc6c750e383963b4a24aca371472438c8d2849514724d7497c8794a79f17b48ad8ef31da64e0e11d86caa5f314745ec83bb0bda17a49e78c5ea34b28e43c68a39092a4d7403393d322b617b42eb872d27ce01dc34687bb234a4e0c35992f911d22fbc3a0936724c14be697c8794a7a312e449852f98e5a0fb41f193cf25021dbc36993d1039e) (ReplayFast.packedGroup 6 0x4cb44d08a290d2634f2121d06b0f5a28dc25a89f504861fcc04d8333096a50aca8547f3a0d6026c19982430b2e1d6c16e87972a222984a82922f2a1e34c43f94e858a3a4d5c8ad93b294c3165c04d8333096a1474020942d09b217342f4850927e64022121c4b513ea026c19984b50486540c3ca851d27e60f140b593570396298431a86e70ce529860b58fdd1e4618dca524243a0d6010c04d87ad0f2e12d4a8182430f29230600a801704f63862121d5110a3a090c95183c502d6173c2eb94fd112b491c47747f393ba270c4bd95091359090e199851d06460f140b591eb26ae090c0f4409ba0d61eb43cb84b50bf217fc30186050136166c28a8a370fe627644f789c5135e2264924899705c2334c44a89f29133276428e89ed0a0a15dc7aa85d70a82151499884170142003c46947f38a2a166c3f99249234a2256357950a8fe714542cd851d14661fcc31a872b129a1514050932a8fe7145495189e30b36251c4e785151a6214743b0836527ba3b543f9810f1366174c86a82df1fea253486b8e848fe7251c2fc851d21f63b54476810f0fae174c86a85d7129a3fac321864121ae23042f3c0a10a8d14562cd851d218602ac192939f0b360c9453080e10eb5026e25a89f50a3a12d483587970f5a17e42ff8a33013618d44a68f490a2a27a44ea898d1432282c0be857b2832141444c86268a2b278c2ff8987139e3a4c42988392832284a04dc9f50b42544c4f489d5131a28640be857b28325104a269453107a09f428a87d70c46133c43e85e701361fcc44a5513aa22543c4f1454f91d22c1c5db854f1821543e4c3950f139d544677186d5130a2844a1489cc91cb239441b550f9d26214c4288839160e506487d950d8e662842a85c51d0b2e3d2421f90a70bd243bc2848496aa1302d40be94f8aa0f010ca4955058b2e2f9aa14d4291d25540e4c389a11426278c4e7942900d943ae8758e9ea88327a44fd89d5131a26fca208a18a1c343844ec82c1135d4386a7e8d3111d223bc41687d521c23a7a8d2d1a513c5540630283c4a9ff11cca7d86cca9fb383403589aca9f711cc5c986d0a0d753d4835501b8b36406a835d06b0f1953e615b8bf114dd4f8e14887750e664f8aa7bc43d13c54efe21c8ea90ea6112a943c5970d6a1d5225ac7b1277e12d4a7a8011001a25a40079287006606d2943d3bf250d2c2e3578b0aa3871cd48e144b5a77e1ec425a94f5001d12d63d884b529eb180c3c644b5a77e003425a4ffd8de2038225ad3bf0a3a53d43018065096a3ff477a54f5965a4efe3d893bea9e7276c34f8994a9e314a425d8ef4a9df00c434454ed8baa17340a890e2a9d718f43425483a90627daa74c9fb134e282c32f898ca9cf0c944a14d679ace1c0a5a2c9fb134e2d1450554e5a992536c00854e3a83e1b22a70c4f90d05537e518869114191f663ec835ea9bb286c4e089d7196a263aa6dc45b0d0553660cb8684a9af23bc3ea94d099ab04ac66a8ac69b9301646e454d58656250aa69c4f524254f5e110835c99ab4f5c66a54d187a627f2a67c9690d09533620e9294a99703540c68174a99300c40198686a98f1734341841d00652a0e22d8a82a98b1ecc5c654c384ee48b2a60c9b704b22732a5fc4511c1552f656385cd257e00cc01684d9093552ee3758788a9730c5c6e654b7883a1a0aa5acbb30d0552ce27a8682a96304a44b754af8c6e18e403254ad85b625cc1af54ab8e4a1b2aa54c24903ad529e31a82251de61b3a8d0d4a50ce2137c02e4213a90e09c468c863704264682a52c675049219c2a51c25905be470aa50c06728ad527e1968dd2a93b1ad45af549b80b2015c37d549989d61bda017c033005e15caa37c0c7063251baa43c63900993ce613b8f38a8ef148c2b5856d28ee114ca434b5f865a2d7aa4bc49f093a13842845495864a2d7aa49c6b1064650f2a42d48513ed52464b48afca91f25a48f5548d93b6265432f897aa917268434f8a04a9130c5c6b7548797023c8e2ea8f230b9d52169fd8ea10c4d520e50389890cbe268aa40c2df05ce2642a3fc1cb0cf151f627a85d4a8f717c44118b8f28f3072c33954778a4615ac2b6841d17021752a3ac24703b151ce12583ae9827031c609547182e23992a37c96905ad51b6017803105ad470e7ae87728f03470c3c0528b89724a2c2e94ffb8f623fea7b0c32b1ec15176252891ca69b0efc7e348c3958e4d3446140bd813e02f4048510ba1ca516c59650e5801e4994a2e4daf84d60e446d790e522f600c4031802f221536be4118acb0dd236baa35c6030c0a0032a34c05900ae1bdaa33c63504d6071c9cc5465a1460174091906ca13b0c9484e54638d620c8c897509d84d6428c85282a5039e029c02e50558cee03843394d1592d200447329055213a34527b6cf6d0c511f667ea822a83eb0dd448e403b8fb21f8401d81b303e93b5e30283c10f2121a643480548bdf1eb476b85ef231149b6204926ca8c3327c7a0545f8782517609488f328b71814a2b93d8a8b30f04589459d8b3a492635a9248a8af12ec10851098c824422a2ac6b11fa1514e0be82e9283230fc0045451816a328aa27c985139a513663c8ca128313b167628a30a87f04840af54018c0641aa9b8c98f18f2275a9a4c00d0022003c4604e8d85be013c14481b11d1942c635a90b0a3ff005400b827aa2cb)) (q (ReplayFast.packedGroup 6 0x26c25a851d0b36069c82c8df10c0a01147f690c483ab1eb437881d50f2a0f041ee915d0c7a0192740c09b096a147435591eb03ba3c4c0188e810c7a17b4a634f138a3a005413c812b27b2035c563853b01213a06018863d29ca0f0409494ca9a2b069c04d851d20b23454732cc811bd3252c5a34d158a3a151c04985410bae2de494984b5080249a406492a3147a27dc1218e03193f26ec3f9c25906ea3d720d3c0c9013612d428e859b20b201140d393df0f29069e8d290c48193026c28e8a47019218ec55c8f411a322a2c25d8e388193147404d8a4701920c6418b830d034e18cc3518f41277e53220d3c0c9013614740d384730fe6327c30186051a2a01647e090d49a2b18042214c9f88e64e8490b863d29da158c3958791057e1d3c34347f38a3a026c1568d190c7a485c30186051a29069e1868317063212d40d387f30ea253d464f85f90c0a2c4a64fd4f50a3a04ec3c8805b00ae511a3f9c51d0136291c0ea92930a82151c22585e9096a08bc12a86f12575069e1868319055a0efc13881a70ea253d476b8d14834f14742a0844b0b7e4df2064c51d0136291c0648043034e18cc3518c971e8253243ab84391d5237a49d941a78a3a026c06481a7148e12d43f984732506327c29c92110b9a4a344b98e81253a1d5c341878b1d1d327e3ad8f651ff91fce28e809b0192069c02184b50fe6399430186051d02327c3ab4e818c0a180c2fc86ab16273fdc5898f132692197c90a4e658a3a026c52384b524a61d5c3d686f11132095444b826926a2252ca0d946c912f0e9c49b813a8fe7026c28e875b0a8e225c3f986030c0a385ca48844a8193026c2cd8b7b0191291e139922c926f08bc94b489983be47aa44bc09b0a3a1d6c6f885470fe6112c134941b245a51b23f9c2751e82020433e82d6834f0efc68c82710c7e0b544b987d88193026c25a851d0b363a2c28a90590eb61e5c3d692690de203842a08df10a8e175c2f48093014203240d385f90c06181451e8b7925fe23b43eb87f313de22644d747f384260af44d98feb13610af617992de8427266c7f58998834f1e541e18ef518be3b9ca69938481930efc13885bf0f29026e28e809b019217fc57680cf1fea03242ff809b28260efc5be40c9813641ac3d68797096a1474064859722da084c0d387f328224a8c15e82dd06321d3c8cd889711462a4c25c85d7148e180c2ea810f126d291e95189fb134e28bc4f48e81137d251e12d919e926f26e449b89d913e624f66698996926f0dd498888e311de2c8c3ea8bf507aa05f44bd48a39fae525a44bc09b057a466c835874f06320324109916d0a3a069ca088f3b03aa165c2258e65093a005471642138b2e24dc357843f23362cdca8541a7813603248b6859720d61eb43cb84b50a3a0af418c830d042610cc0d392830a8a175c51b92ff11d221ae41694f6834f0efc68c82710c8a069c0d194ac884b25cc16d42bda0d6026c06485971f75084e04d94610192165c28e84250895032683587ad146e026c156906b0f2e12d428e8a330fe63cec064942f0c6a084c3958f4110d60c5c3a782bd29164efc7549009205e3d3c49e88971166006421493d50aee14148128ed090d703241098043013628cc31a8f410a3a1caca178f3b20d61fcc451886b0f16291c6c2486ba0d6522c28e86350e56095c04d8f41285e3cec3f982ad0f2e12d419994250eb610a421c85751e9e24f444b88b31126141476893cd10d5228e04d906b096a1ac46f493b3087200c48f540c98a3a026c5198f3b20d61fcc3cb84b528b6032418b8751061a41c43018605128e4cc44a68641001a228a96fc2c100aa27849478994a0e341ac3d6809b061a147479d831703aa1d44a2d8e6519e2485a732ce85096a147483587ad01361fcc1d3854708963cb47a085d50d821b1c8c240c9813641ac6f4906b0136147451987f328b64b7c3ad8f3b0f2e12d4a519477282204ec02d80570a1a41c423287cf114609d485680c91cc9228e44b88a3116622ec44988d305fe334aa3bd06b013614743f992df0eb6528c79d947704d2405c70c946ca947147490b853921f151de25a809b20d614743f9945b25be010c09d805b00ae143483884650f9e1e541e1948ea8b71474835809b0fe6166c18c92df0eb51fce15683bf1e7240243f9542d85e625d29d9c13b0396087c12286788277147409d4add84e62b72109c09b20d614742cd83190eb64d742a380a104264b7e6f4833284270efc1094fbb8eb637a46ef83329bd3180c3028c9f8f1637a2212c09b0a3a09a4186872b193e3eec0d18031084a079420d93510c02506c96f85cc9f770c341348afd1f760b4a9d4c37529454e8620a9216a73f166ca4f4f5d9eba015204dc09b21f714745198f3921f62cb4996c51d0c0612e49d085d50c824ea2995c00d002200b28d2c18902a6055c2a250fb80ce516a3f9d45b1a29150e12c94f88487271c4d589cd1326141436a8fcf0a85026e28e809b04861fcc5769413018a3fd65e28e648fe712d44fa824320d61eb428a89b9146e0dd43cb922f11e2273a121c09b066641ac3d68797096a1474121858d15da504c5c090dd28ee173c2eb8edb0fe628da76dc635214d1fce4fa858d0fe654149518a6111c623bc59187d513c639f474f4a61a9fa376c77147f389b21d6c020832f1db635d4214872b0c56) (ReplayFast.packedGroup 6 0x844070847318de1bc2108c13b005a1afc81b82110fe622062f58d208fe700b481b851d0b9a173c56384b59a4212bc395863f270a1e5426f922a895f09dc4864211a06e00b428e8015002e18f45418211002212bc76b83c10252173c3ec93570bd609ac3dd9191049e12d22ddc6330872521c2dd872a8d2f18f4a6d45bb84f2532209dc13b0a3a16ec2f585cf0b9a2b1c094915d0bdf52cc31f8fac8b7700b409d8d20896b120c2cf844a8907060c44042138d2a1a5c4cc40c986ea3e5a04dd1d3134500b604d80c9005a17fc543402d8192165c04d86a90eaa1eb43cb851d1cae251416e84b5042600b431d8ab90d061a142288455057e068401880851bde02242a385452546120c2eb894d0f2a25a40b28105288216ec36a951113e516ee2dd89d913de27144be8e0d016a3fc447445bb94c2238c4778b230faa3a7c1ba8dcb1cfa25ea016c213013603244a286a9096a16ec016942b22be0b0c3ca402d8b76032404d851d0b2e395c35487550f5a49a41098797128a12d42f784331e46489c016454f93aa28644d389e9131a50645f88624805b165c28e86a9128a395c3aa879724d217bc94185450bae10cc791854f1a4e0b740168ef50c7e48b452381a102c209b43438483020a27dca2092ff11de1f5487546659282266a2f7c2dd0b2e14742a085470bae17a40498509094242648cd80ff25464384a2042138192165c04d86a9128a1474a6182130b7617bc033845522be2c246ef8e0b03c61c9ca5e80652492080409580d7093a14fc04845ef8a3a3354016c5ef086600b401994968bdf14742a085e90cc2142422884968b77026c06486a90277180c302915c8193026c28e80c90bfe2bb48bf845f08ba04ec2a78ab90f2a02244928d4f001d153e86e84bf1e46016475a413b813617fc8bf845d08be163428e94c3042633546a440c9813612d428e80c90276084c2a7863b0f2a50ac2dd84610d06471c94a454f8276026c1c6c63b0c064c1a109c09b03ab147455c863b1e7209e49968a8b0c02515a09dc0c9013612d428e813b03aa18cc351872b04260e3421c854f285619922a7c6030cc90e3628e94a50cea456c149819b0a920af6042827a8427147404d86330e561a8ca6185ef190209e4a648439294a19c4754915b273e1524a3480ae83ab075409d809b0a3a0af41098243a742382c90b42138276075415e82430136180c302929d0d06084c86b921100b23f02121c1d508e604ec04d851d057a090c90b863d29b60842121c13b03aa0af428e809b298611cc301929d0426436c12142bd8e9e03847d186f084871a0c31e94ee842717a42f590d70de2038434141d583aa04ec064809b096a147412192930a82151c93486f10802175c8ad80930426145419680a1074e2de415e922d034a066c8c242bd84f61cac31e910711a6232415e88ba8427147412185410bd2151c6f881d50276032404d84b5042650ac1c6844b1e5a0054791438d8a3a0a54052872b245a18f498f42138a3a090c2a085d72526075409d80c9096a17e4301860504260c8c006844a842710049348b790425090e0ea813b019212d43a8878d2a021e3a0eac51d0136530c09d82dd019212d40ea838d252615042a392690802175c049854f0a2a0cb405092a30f1a078c3a78a3d13ee2de412187f329d622ea2a7c51d03aa0e342a085470126175c25a9293080249a409d82dd0192026c2a783232546232c4ea8a19141626344df8577196a30fc9e348cb919627da589c17b07a9232e64f89d08a9f0cbc64083dd814a2d1a1c6c13b0ea21e320eac51d0136530c09d82dd019212d40ea92930a82151c93484010bae024c1c6851501424a8c1ee878f24b62324301925b28b222ec3f988ca87bb1814301813b01361d3c8ae438d8a3a150404d84b516261aac191875508961e2c13c85be83ab1814301809b0ea645720d3c26b06920e3411d835c8277026c28e813b034e18cc3518b7b08721cac29c9211011a53240d08684834f04ec04d80c9096a147423981a70b3614e429e92111e62043c68a85cd0c064a740ea875715c23ff20eac04307ba2de400785f90aea1e5c3d6874d24d21a0c2a7872712924a8c0ea82431daa52344f04d158a3a04ec239809b034e14e4798859b008612d4a6192bf251a34520d3c7590eb61eb47fe413b8136147409d81a70c661a8ca5286710eae456c3d685490dee137c96841a78276026c06484b50a3a3994a1581a70d56225c7404f1382fa261244bc79502d63c8c2ea841d1c15069e732813b0a3a069c3ad85411be217a404d84b5019250ac28e8c5f0f2a05ac79185d5002e18f4a6641a79cca04ec0d3825597b21e520d3c13b0136399425a80c92856069c2f5853b24a609549e5872712a21a1212ac6f104aa225c00b863f0cc93a0625a80c9285614749ed93d284274a042a793e3042623b44f7922113d9084e9f188eb11da23bc68287d70faa084c62a89c700da276a732c4b50136069c732454fa9d228ba0eac9d913de27ec4e2897d135e3834171854e8277026c25a851d2986075431986a316f61cac64094a50b3609e4754915b0276010c7d68605291d07560d381d5096a026c732c0430c06181468ac3dd096a2c4e30286030bf22c4a1eec6ab291d075606481a700863454740851d0136399428e809b2986032409d878d0e9a3c4c0ea41a78192))) (q (q (ReplayFast.packedGroup 6 0x17a40e790e1009a0d2400780110a761982461d03714a62eec017843f0b7a14742e685cf179a04a4461805b009a4f12461cd8f09be230c5d2c1c7212d294e0168a3b206e3fc45dd802f1a4210ec851843304d609f481b846b005a14742f585cf1d6a2b2c2e69393257e36f46b88249097e13d46ef8ed51996294c5e291c7012607ac6eb8a4d0e962e9446b4d21a1d600b481b8d20a1d700b481b8bbb21d6293401793690a3a09ac13e846b0bd6173c75a839115963dec6208ddf0b9a35c4691944304924d9c049874b1996235c0f58ba597f62e92875c26b005a1474395863f0c7a348428e85eb159617349b584df27092a160088660809b00bc21f851d295e013454250e1878204a47ea4bbb977640dc2f58ff09777147481b85cf02461734563802f17764afc69384f5238e28ca004c17d05d2002286ac51d0b32151c05086050c0618040078660a0e31c2c3968a19131a37444ea502585fa3bea532c6a514c925364dc89f5129a278a804c73105153fd69bd8d550dea2cac76a42438bd64edc3c187870486092c37a4fbb9cb6334451e4f2f9cb6232c3a24ed5a6f63e848a04e2d883a38b2268c4d1099a18825cfcb9f146d3b4e22884269bfb18ac3954d51a4d231bc605848d1a6a2792605c68f136d2f9635c804109352eee28e854117762f325d2d1691426273c9e189f48487147421d84df2666174a09dc6d51e5d00be09d802d146a090c01787971aa12e7e4dc89e3261628a25becec90a3a12e4a7680650d9a38e4052891518151f3e0e78ed2805f37f47fa802f0f9d2cd65be878d07761eea017ced5048604ec199851d1c3e3eec5d2857513c628dc3b08b9f00ce2cd481285d722b617a429c8be5115200bc5144b9f9daa090c09d83330a3a387c7dd8ba5005a2cb45b88a93173e12e4a76900900ca1eec2f685e90a7214ec59593cf07d237b44a54fbb8a3a17ac9878fbaa0d7175c9655025848600b49f347cf805a492c09d8ed5048637f47fa87cf165a0ccc81293e722aa2f92829c6352949409628e85eb1d8243e490b92ca9ffb12e4573932c966b43e42e7846302d22cd2776c51d0b9e3cb45e64dfd9dda04ec7fa8243174a15d47fe83331daa00b46fe4eed9fea00b49258ffd0276090c1998ed51bfb4f9c6fe47cf84863b5409d851d152612e4a7685e908ca14343e74dfd940a26e44f18a371bfa273c34d876107ce0b9469981ab0da61b547768a2897cb278c5f289ce9ffb04ec12183331daa14742f585cf21f217349f48fba9feb3b5412191af1fae3fc60168d209faf17ac37583930f113eee28e85eb27ee43e490b8441258e512a7d6c7af1ced3e2e2f586050a3a4af479c8601121935466a8813b23b93d760e48218805f073ca0e94a50c6e4ad40174db1849e36c27a7cc03263d3b9e31c81c50ce53b5e5c7805d0f12091c3394ed5827628ca75ac7af1aa13a0605582aa9ccb23a45f787449c1b0c848974be593ea2f9451b4dfd93720dac51b4bd98d362812530cd551f15253612d836305ee3bea25ac7a525ad090ea00813b848604ec2ff8880848712d4319851d0e5604ec2ff802d16fa414c1218a610bda17a42f5894d0f761a9c5d081dd07763ef43414a6196fa18cc28e872b0bfe17342e78bd902d602348b18a830bdd090e2ff802d1a4217ac1214937945e26fc68889a6896b298409d84b50bfe14745be88971bfa117c34b856b242e15d45ec93f70bae24dc8ad4dfd8a3a17fc44b9162896b1a3425a8a610bd64a040169229027617fc378915b0bae14745be905327ce1eec1dd83e307d20fb48b1845f0ae615ac2ba858f0a762f5c8e382a512c608bc315824d035637f468aca3d1a2a48da530c02d096a17ac09d85ff1a4112d609d85ff0a3a173423982430bfe0952121c51d0bfe173c2e6802d158e04a477384b4827704ec1218881910225663c687950c7600b48ad85eb27a21eec1dd896e91031e5431d851d1526173c0b5896e84870e3409dca61048618cc28e872b110240dc09d8a650b9a17542f6915b011a2caca52806708724a74817895912a21a1a532c6332966349c3389469234129861218633110240dc09d802d0a3a17ac53285cd14c252cc69348c99a461d12121c881206e147412188c89a2b2ce497f4c9f8d36280a464c8c90bd6456c2eb802d2496220481b813b126f1e543c68797005a147437887bb24860eec1f183e907da08448ae8c9f126e3bd4032863f296524de009894b126d327e378923525023454a59862b0e4e18fc978822f049a06ac64f8dfd941228b453f8a409a2b48d428e8ef5202e28ec64fca3d25fe23a45f79237193e1d1266ac6911459256649f895900c5327e6748695121531be3478a2e927f18f431f8062912f019c44b4881a06e04ec28e893f0c661a9c39588810bda17a42f5894d805a14743ca9243129a254462f8b2b28fa388a440c93f150640dc4404bf1943227eca0c89d4950719a40704a618a3a173c96593d3023a4ffa4a6c06702d60f0c79185d5002e18f420e8dfc927f00b446485eb0d1a04ec94085d72452492c91a893f0e8228ea49fd2691197444c46748c98a3a40dc2e68473110304ec12a47f3945a29044d289e713a650844de41d593da271c49f89988277075409d42118c7a2a0c008413b805a147481b813b0c66521c440851d0e5609e42e78fad296104ee81b813b0a3a) (ReplayFast.packedGroup 6 0x300c97183610c0648dc4f38a411316274c4fc92d52621180e46788cd160e2a64988939517e227a2300d087228111fe28e8ffd1f5d11b61088033009a00bc28e846d0b164d3c70f934088db00bc108804d006601944ac85eb0bd2456c2eb802d0a3a4d9c87d83330b7a414c284847f22b617b49c0806308d2190c13681c30446125c5568c2c842300cc032804d12b2456c017851d042217bc199905308da17fe5e2858b27e215b2236c02d009a00cc03289590a3a00bc108846d0bd617bc2eb8a350b874f9c52692391bae49cc2e1413b809a17bc009802d24e6147406b8b9d0122043c2ff89bd13ce28b409d8a408bff34c43a088cf119a2c1c54c85ff1bb626b44ee897b196a270a2ffca19131a26fc4ea82fd158117be7fe945f001911b62cc85e684230134019806512b2456c236833320a61474108844b0aea00bc2c5802d00ca175c2f5803308da01344ac8a4d247249cc9f385c3137a29044e98a17131638d417180b515fd170e3a088cf119a2c1c54c85c31bb626b44ee897b13864eb455745c3943226344df89d505fa2aba23fcf111c2a431c90a8761115111b6026803300ca25647fe910a842300cc032804d12b217a48ad802f0a3a166423685bd0a1211fc72582108b7b019c25c8ef488ff0ccc284849708d243bc9bf446d809a00bc7fe90e528be2a12108c333005e14742cc8547092e128405080f729e215b423440658066013428e8a9321f2173c032936b04224f4c10bce1f00c50846026851d025209ac55c8b2c80cb00bc2de8033809a00bc01685ff0c0618140328211042e456c2f48509279e11b49b493670c0225a4007800d006606d423f446d842e11b40168065042217fc6eb85c28bab297452889bc8b8718143018d2d1c2a431c3e48ff727ba0bf469a446d8bd243540174217842201942ff804d005e00b428e821708da4e4c9a89367179a4b4425d84b309b238b402e87cf08ff1814301802f005a48d45268be51a5a25a40078e1526561d049c788cf160e4ba2236c21100ca1814301802f005a14742a085991a5a385486387c91fee4f5412d902484ab1acc4274243891a3edc4bb4217871a0132108c6050c06013487286012591019630286030bfe0134017802d0a3a17ac9498c410aea16647c592d1097612cc032821126a22a549bd421181263eb4108894d13ce27e44e98a1728a6262a108cf3b01c21cac3608789001a3f12070c0851219019631d896e809b00bc016804d0f2e48a439d8242809b019481b804d042e28cc017843f0876084401693e7005e10fc21d82110de2038494184330a3a09542f6853908da13642e18d2711961e4c3ca942b22be4acc24f872303f6078a236c51d0baa11b4093893f0c1e018a236c51d0baa00bc77a8fc11656004ca15915f1bda078a12ac5cd0f2a349c7ee83c50f1a17bc8db83e904de0a92108d2830a3a17ac2e785cd1b763fd2032c217009a40dc2368065005e1474108833326a21474a0e825522b617a40e794a50cf218dc8438f4e842329943528633283a3b4c6f794c880cb084423f85e908da013410b9351206e00b428e878d0f2a1eec1f483e30776381c62f90e300ca19146f7421188da013410b903708fe17a401693510a3a1e343ca87bb07760fa41f182111c0e4c7c80b894a88ff013481b825488db013481b85eb04a9085e0168a3b146611b481b802d27ce00b40178217087e1a1c2eb846d009a4a0481b8a871ae214e437880e1258a01dc94184290a3a225c58487950f1a18ac1e283e907de38dc6da847e8d0f28cc28e90370b9a085c69384f5005e2f14016846d27ce10fc37880e1258a01dc214804d0d0617bc31591611bae11fe6a8926688db28cc10b851d206e17ac2e68d27005e01349418f65091e11fc2ba93a51d6a10fc96286892856077c72e874513ca23643ea89f71de2268a10bd037005e00b423685bd22b612fc51a9037005e16f401685eb27ce40dc017846d0b7a17a48ad804d097e0ccca5286390bda147431b931f0e4e17ac01682170baa1e4c79184d9092e019c5e285990a764be210bd4a50c7212fc93985d70106151c2ba8687039619e4122878d0f2a1eec1f481e9042d1a1e72d93090e8912fe3528633294911b60168a3b005a34842f585d7009a40dc017851d08da2934199868709b2170c3c984bf092d1e4e27a841d1e451a1e2368d210bd6175c0269037005a14742ea86870106293425f85468d0f1474026903721ba1754016846d149a34842f592810bae00bc77a8abd166a05849f387931ae21eec25f8661089512fe2ba8d1488db40dc28e86870baa13640178a87005a34842f5804d25021bc42f4915b0bae232c11788c3002a12fc3c693e70f2a13d43dd8d7107da0f8c23686ad1b6e0932465c017097e13d48e348c3a06e147434385d5009a34842f5802d0bd24e1431e872b27ce09ea343c02d1a4217ac81b804d250248d493485d7005e147434380830a8e4f9c2ba85991196230a343cd210b8600bc81b8a87009a17ac94086f122b6175c016851d1dea24fc55e872b1da61e44817827b0f76066c0d08d710d5a093c98686871bba12242254d71a46a49a47978fbb2461348601790370b792eee5269237173f233c5838b9e94a705ac3ca48c3a46e1d142468c0a8cc30c9c6e345bd8a3a4e9c776404da06e2eec52985bd118600bc21f826b22b6)) (q (ReplayFast.packedGroup 6 0x3c7a61fccb50af630fc0044ef5a10e33da778c6ab0ead3bb605891ba9d6b05c43064e85843a086c12781d69ccb18cc60d4e4b88a210d424d4ded8b3237b271bc7270e52109a04fc09f121937b66f68327007e2f8a306c60d0032184a6f6cf7d1bd938d60c28db49bdb38d41348599064e02ac8a885471bda139c9c94e358b320c9c68780ab22a2060c2a3939301b2139c1378dec9c5b31fc91b4e15877647e26e3d1b71fc201726e2c1bf03b6086a6dec01501b136ee17e825f012a40226dbcb2f0e2e1dba6b8c0ad1ae2165c21f88331be2071c4624d71815a015c6b88db71b7636f415481c71b8a32ac4628df10cda1edc3aa48c58a3e23126e2c54b0a8a10e4462c521118936f6696898f1ae227f46db8dbb1b7a275c1748a0d015a015c02c83611f42428c0ae8bad148a27ac70d8d2f0e4a143c28f85210a3a098450d8a39118a289c560857f0d462c3c0e38837289a1e5c3398b0710861b4c19f85a70ee936f6056830d104e4ab4152866d02ba152a6ddcdb71ae227f4696898f015a01642ba858d02fa371c6de89d727f20c344d482a51b760bfc7d090a3144e396452289eb0bb6188c45287d519f136f66b88dc71b8a36f26e3c05700b21e5c9818fa119561e1a6e2cd2d131e23fc05a8d7113fa0ba40be85751b6e283402b80590a3a36ec19189a9006e03cc3fd8a99283227ac414948728c936ee6db8dbb26a22a0c6b894389b774d4405680591f463e846dd4dbd91fe16342ba8db71ae227f4696898f015a01645138e590a222fc462e8a450bae3e843c38dbb8ea20a926dbcd7113fa34b44c780ad00ae1ca413491c913ae10e49a885491be2289c655857511fe1444522930317e135c6696898f141a02b402b831f1c9a1ca413491c913ae10e49a885491be2289c2eb8cab0aea163447f851124fe39646ad80b5197633742ab4d51863e3932696d39f008a349e05683250b36452c0864d2187361ecc3c24d15865a4162684c8e3164639f266dc7d507b133563198a38993f286c47f908d0eb62dec9ae4c5f928a28e261dc9eb138215341b18bbb0f2e2b82616c26b054a4294056824900b9300e3748a3e97e315345138e590bb631725e2c633199d2eee4e094dd131e20e44298dca973f06943938cdb0d96137c3684b9d8e523bf23d0c3750f4241ba5bec7a306ea0f3c39a827d16664cbc5aec01913bd06860d087270d092cd636881a51c7102ee2b580bb0add2cb631a8ef30cee073c36484dd00b903de07b857096570bc43a24aff8d1e28c256cd39313092b0e8c7898e957b006451c4aaf8c661a9c3414a93806a11ea542c019147d2996174898a94c3073c3394a59a79a233a400c8cd153220024b7c69b224125663538fd0929b0efc3c8493f9502268a469c997060a25f2465c57d0e81231e3558c6891871cf469c48bb883a1182459c2e32385228e30a8986912f03148184893833e078a440c7950c760f0c4b7484f93a21fce69c89e48f9f272417289b2856f1f943e280b7056d1f2631f89488f2708ec115473b839a0c84151472383be2e82360c88d119e1d02343c69b0d3a2662307c17d12fd181631f8d088c0738247ca89a48bdf17bc66a8a088bff26848e789868bdf1a3c64f45c385d629622dec633233111fe130919488070a1c56c8744875b0ff42019191236e092c0aa83ac88db0bdc73287cc88d323a45f78740871b281434a8a2886671e1c5308782842f18ec58442119586084209dc79b145d049e8598742817b00fc5ae406383be457a026c22b179500ce2cc8fa8805f05f4434402d9a22264a00cc04d005a00649148fad09690066026802f005a1474019843f087600641c68469149a018c13780a5027617bc199821708fe019c093846d0b9e02f404885d70a72032c4518dd70c06010223fc00d1b8a2df48ad421788fe1bea09dc0130a3a17ac987813a80c700cc00c838d009a00bc219806308d2147410b8b2c88ff092c1248c028277029401785eb1f5a4dec7d09161031650fc54a401988fe0064017851d0bfe16f423f802d27ce16f4016802f006610fc23f8469149a006402686051bae170c6e285d70bda14fc09d45c3805a00cc017843f08fe11a402680190bde28d428e81270b9e175c2e14605809a17bc017802d0a3a166405087950f1a1eec1dd83e907de003408384b921b916f623f80190026013428e85eb261e371223fd46b003104b64c2899f123a27ca032c97b1876276200cc04d071a0064031c51d1ffa16f200cc02d005e00cc1c68469009a0064032945f146a018c59a847e80c71474026802f006610cc03280631e760064a2f838d08d200b42cc8e4b025911fe6eb843f177511b69909356825b0ccc21f9235149a1664451803f0fe62e7c8fa4065805e00cc1c6846900c900660178033071a10ec219804d0a3a17ac2e78f350a3a0e342f58eb50b9e00cc234802f087610cc21f804d005a04b402b812327763a142c58a4d2472375c00c8a35258a1d044668a991426261c4dc89cf13ea02d478c412d80ba3f5c0964469910201321c6c04d071a5002108c8d50e850196219931c80333eb479d88930032231c45988bb11a64b141b191aa80670134017802d0a3a00cc03285d722b617a42f5895904224da4236801504de02942a385750b1611fc1999053149a18043018b7d0a1211a45f24603a46a029413781c91bda) (q (ReplayFast.packedGroup 6 0x28bc34989a6a53b0b0c4a2519b8b2e1d6c8cd8e50a52f181c94ac6090019452e2cc8d0f0642452c7f64dbf88e61734798860d1b7e13a49f24ea786163a9a946c19703c54a0e8ad9392a5030c249c38cab1595499e3b1925b93fa00644f840638786018c00652539dd61b42706c321007e1acc0e68e0d214250f45a0826f086a5322722c03f1d62031c65681671c89492634a92438b061d02915c01924561b2c364822900b64242915c0190dca1b9c84890f6a44f456c9da444b8e5210e422552178af2188a90ac6b1211147c634f91f0a42314e433851f58f0619c48e4c4e716c146561e1800ca30b28444f9944f13c1436e9f9878e9b5f32ac29a917c961b04d40c5815e958f13a42a0422184422c343d6826b158e149c3958cd5158e47241108527161a1eb43d980a5010a353c92083ca958f2c343d68ac7143534a618682a4958f2c343d68ac71cb208848ca826b07224614513898f0a2215ec3cb8521014a0a94186875113ae15142eb8c5c958f088400a8013161a1eb43d9851d0bd62b1c86d936b1b5e34a28e4c221002609ac1c88bbf010631dc12e51998af6317277cc9891442274468fc57b0a2231724a5c685147110360b583ca844308845658b0d072210345c786ed015a30b482887510cde152a206c40d04422b2c13583911df246648e4894b00ba1bd4056822704b9252e586919509d213949498d1f0082252c3a784a0a3932c3456587ad147e2a5437480ad227147160568a94a3332c3413583910ea20a8c61681990dd208aa77ccb0d04422b2c3d687b3072242bc77c8c0318593f4e4c38c6114093be6135835d02d60c341e54d8f8a8215142748d8e881b08845658b0d0f5a1ecc135839100b6015c11f8c2d215e0d74827830d1df1088658687ad04d60e442f5840d195608ec11082a9121a14d4395863d14712c361c88787161a17ac8cc4b0d87221e143c384eb161a09ac00991c51aa601747e980832285471602b815b04b946661c887850f0e09ac206823f195546561c883252105413e1358391209d46163d687b313f9252e135839105460a944a588f7015a413e82790ae9a3f09ac1c883231a3e4bc41528c2d014a02b43748fd3025e05ac11590aea2f3163422b86a9150e41b67289496961b09ac1c887850f0e2c345c786ef02a24bf40e3906c915b1eb418f8d2107362da48bc839b1a420c7c3d688ad171e19ac9b15179a2f20ffc3c881571c7d45e61dd88fd238a10125acc7b116e22d6400651698f3e1ccc8bc4ee1a1fe3b847684a8f82fa16143144381a0122a3c0a182370701451638b871b198219548749009028608dc8a2516380b607428b0c24504a5457603b9062a2ab2a543c451418f4a3082892c1b71ae5444e3ea896a8fd709643f54011994230d2006c00f002200344864f118aea15f4788510b80ae089487351078a8e43ee2738d2ea1f309a48975039a07227a413089d4a06f15a434140cb84d209b45eb8bb30195408e2c683251a4e02ac81b8109021a1ecc81150eb8a7e0aa2872c0eb0a89438e18b8dd2a1c32d6c3a150dda10e057432084e7082e4cec02e50d58a3e10e42a490870ced431e18d9386a12f1d7c829506f8bf6414e4eb80191395352628d8d2f0a8e11042fb4b9d8a3637bca0e872b1a9210e45968b9ca083170c2c1874aa06f146c2cd8d270a2a3a1c86184e70bed40c67198610a05f015c2fb5025840226125f8c51117e1405e7218a44a01f28642ed8a0e9ffb13dc75a4f93931a269c4fd89d5144a282c50c817d040200dc05a8f929fef4cfc4fe4fdd9a724bdc15d4fc59bee283a7dbc981197a27ba7b6c3650ee93896297853d25d92aee7cf8abb00ce43626dccfd51c4a0d625c4c15502c2062259fd0a308763a1a065c1710ad502be042858d0eb60ca43db8b7e810b163428d8fb70f2e1eb43d98fdd0eb62d7c59f83171f8a032c7fb80af0bae17cc2f5877f010a1c9c31e863f21ae151c97792db15da117c3088da5171102162c6851b0e5636e4a70861102e215bc22e84430a8e02142254db98b1a146c8bf8aed08ba0224221844a971327f4506898f1382275c4f5817d0b0a14147b68c2e815f3fdc7ee8b5f1f6e1eb42c6875b062e3f140658043167e1ecc28d908d1a5e36e46f084150886016402d80af010a094c5c482189bc3146c2b7856b02e237826dcc1f91ffa110c86b8db89ffb016402d80af0026075a7fbcfdd16be3edc3d6858d0eb60c5c7e280cb00861ecc28d8ff70c66110421c8ffd1a5e403c0e581c100ba028c6a4500f887218cc28d8673171e1bbc0518c951a92094c8e54ffd99561deca3c4faf9f5e43627fbcfdd1f6e4234655877b28fd3fd613b93d69fe34bc402e4fdd8d563f167db87ad14713f0639b82889f773aec4ed4f339eca17ac7994f9f8b1a146c7cf4fb78b1a146c9438b7f0eb2406c35886ab06460c5c0408fb71f3f3e7c5764fb78b1a146c6f08faf80ce05c455d917e9bc343640688545002a207e2f984428103146c2a3844b010200545768de10add080605a873d0af6423a065d041162a2a1c04080cb1eca18447288201103d3ea63d38a6a8bcf166c29085e69f47166c08681090a96055c8074f958dae44927c5c6ab14713d3e0e7805c9e6b51344eb4f2f94864a4425544af84f212ba791c1b70d261b5468e4f1989c61c947a44f1181d61502561c5871586) (ReplayFast.packedGroup 6 0x175c2fa8a4500d2390c4a548c5a1c6275c3aa8797089623ec50689eb04b6191c3698ec51de6291439a836b12ae23a447688ef105a1f5c3ea88c50bda151404980a90512252e171898e91f7165c76d48c5948a4e7c4628dd31ade23fc2c68797202e396465d48c5931e27ac18b832913ae3a4c4fe444b93d618d428e851b118a39bc50d844b273e07044c7944b0ce619d452286d30a5e0dac4a5875b21c623a419489d7107250644fe444b93d61474737825b0c6a09f44d4844b148a1cd41b585510da623ec33a81ab129623a4416828705ba0be43ad859b131d252e522873524fe1dc247dc51b0a5e4d243ad45518c6a1542225d44b11ea358213cc27d146209e49ae88c511ca112c7628a44889709f49ae851d118a239451382dd0c6a1d7c2258313263214bc33a928d1295239611394aa889727f41ba86d311f6535c544427984fa0b745188635273e0c5c194898f13ae27f44728f39105209e44868439089619c447f8ec51de629145f885ed09763f6a472c9fd13ae18d428e851b118a286c6ad81c1016a512c3398a4521a61b4c39a837511f6239461a535d8c6a3ce44148ea904f24d6621c890ca69309f431a87550f2e1d9c3db83130652356c97a9319147223142dd8ea897e3289c3d1857b17e14d060b2816305b54cfe03383caa65f09ac1ae532d91d22fbc3a1532b8e4a149429193218d961b4426f84bca63f13d436845278a4e1494486531d8aa615642fd8df6a6331d543ad83e907e635da187c30f17794c4639290a3053a1514986c4e70a8d3dd6054815d0a892f8e2cd832517c53b862cd8ee09c87166c7218ee186563dd2721c59b0eaa1d9c3db4c9f8bae327c7214c5f8d3e1c0c3698ee0987f317c98689c122da275c35a85970eaa1ecc4fe80851ab6286c196898f26223d940498c3ea623286c05a82df04b2289c987cca304014c361918c5e8f231eb43c8440d86ba10341ab530b8f5627125b8cd550f091e465b88791252b0f04006479196e24a543c853038f564c0a984c977092a26bc98189b0a60f27f41f293038a0a2a3a97dc6b516e51e068c887b30f014be6051890ca5e309a477b82a51292070c1d5455f861a42840e692e904d242b441380d30abe2d9a974c269061a42b40b781e51f69061e9cb8186a5cf0bfc0f952e1844e4e42360c0770d813e467c88d7aa5bf148428f890d0e4a095621f8254a5b725cc069920982c6057a81bc451200710cc24b4f9d8ade40dc2b54f1ba006262c90485210a3e146c4868f9d038e28243528f1aa413400c4c585751cae28240658f9ca00715d490486a52006146c06552098aea482472b80cb20054b5e2a2860122794abe3398671039e110402e40cb8c6632546f780caa413148428f851b121a400c0e38f1aa38b00340f1916e8a5709240e941818d4e0602065c0cb0a5544c631d9253036941263478a1ca04f18ec26f90910d053fc6813891e9a5737ac3b8496992d21a0a60ac3b3001925a60fe868a920b2ecc345890512d1300e103840496ef263c17889d68a571ca413692ae8a5314ac294890c951709bca5a490582e634aa1efc63b296e38e20c0c633225d00c6018804b09d606045b48c02879b1ecc5bb41818062012c27484eb1516323c18d86d303020d8448281dd037e18fc02f86f120922ae428e86850d5a010c10a83f507be384c3c783cc951702942908548920b00c402584e9191e243428f8ab90de11be690491e0879b434c9039235148617bc9ac9236830300c418d82a5054602940df890d0062147c31e872a80970c6c72691b71fe100c618d872704da09bc01894c90302012c482843909d21be46e380ab05320f32482c04b0062060464786f0809700c40c0826f04da1c9ca64831b210a012c6478d5515161bd46e3824901562412545c7290e4e137c27583ad9da60eb2482c9050de9012e18d843909d2355437a8dc7049202ac1e6403186361a9c01884e91516012c6aa8dc70a7e2da451f404ba38a012a545c6ad0d4e13a42218cf10de100c635586ad0062137c27583ad84de09b43948727121a109c5d992ca80631a9c356826f04d209ac136831b236e00c43788d550dea24346e3824f0156010c9c7867f1c6e0eb45458a8509812a2e03392fb030e0fea1d6c7290e4e00643d784c11c661e32018d1b70d561ab4137826d0636012c05680ab152a0174021824f271e19fc0188e37096e00341d687b507761e5471f83fa875b10140b283ac9223434c4678b070ede29120c0c04b053209b40568a950156029431d831b2992060402e8905849e087c6c18042879b13a4219805d008630520c0c05b2051012e31d8181120a012c89883cc920b1ca4290851f122206fca6443cd8636443c97386fa80970c6c88786e300961ba46558b1d05564b84616872904de243448a8549086653ea0c0c31b221e06045458fad152a012c3748cab23b20aac0af8c2d040e0fec0b583cc83031ab435586a703020c6c0068a8b152a012c4828b1d02964b845d5826f121a12dc71c4a8b8d4e0c6c887863b283e1bec81484e9122215240df85210a3e2a2a0c0c31b221e06040c18a951b8e507c27492d58a96152428d859ea59304742e952c7a6320cf23e1c7c30e8d4afe00c8a0ea57b278c4fa89cf2832261a95dc7b1164d129650c8a0f201e26044d9899b0ebe34ec25281f4a56b2874349899ca567))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x28ca4786e70c6a1474a4b8def2945028e85a8635157a1474373948f292e3d048ad80191de61a8c7a4872b0b9e068413d812101464d5c2a2921d023a184a85ac019291e4a14371927f25ea1b9c28e8abd0dca1b8c85a94b103423252a58c6e7291e525c8ad851d157a3bcc31a890d0242028c9ab85490a8a10fc2b086829e833d0479d890ca8af4164a2b8b0ea95f006452145cf8972494c342411d9de604742e7856116dd52b67878986a7b74f6c4ed4da79b4e3f1c48654a3a83a2432a4bc51d097610e4913549188962702a47cef302461b9c28e915b0ba612eca46c4af1051413e0ad8cab0bd6029411d904ea26318ec49891308e931d248ea547f873600c43c2547d8e4e0b5c0d190aca8ef02ac5b4831d19ee443c6554147827e051c90b527780622562830c0a90bda1512811ccab0dd6088ca554be381560c942cd80451a4e32445f1816328ee331406c906104de11047f29277054d33168118cc4a8ef2f8c192859b1922058c2f38e8701b151c60558ef6a8df031c7cf51e588e633c460786c8880b477c20240c185ce030259fc26b167e3f92784cd5307262ac465587829aa71e1c2fa8d52998702a42a54bb38c761e349ee8f5f238a183427b8ae694b7166c58740c186ea0964661409781824792015c02b012e530c5d98a5a808f011c1434b47968e19ec060856e97ab4f9454249058bae3c222b4c319018e15a43948bd50a4d15a618c85951d6229d422f856902e62414393946e8ad3369c2b449058b2a29d422f8eb102e651bc1398275120905e60bc86828ad32ecc2b48d56a8db05cca67546b81564042a32c17b0c4d5186a868a18a8bf28c43998a44a8b700645224d018e4e34045a3545997920fb48f04e859ade3a120ebc6ab062e075a9b9d37312f226ac17a89c497770dd45dd506fa0de2722a2bc3290f6d34562cd8d148057148c2ca80c50055075e7d58bc90482075a545c72711fb09b454543fd880a0ff40b288fca89f15b47f68104a88f27f462a8a0ca87f17e432f543d862e4162a1cc0591aaa4dea2e8c50b1c5e019c2e84a638646298aa16c159048e0a841d253fd82422432750ca851d413f2e20a86829d4328fc40187ad1d421e3a76ec32d1de13a866c28a3f10061eb4519878d0f221e04110871b0e2e1c1c1df83c1001a13e45b78a21137627444fb933d14560b7c9a48edd140e3a84348901b134606dc8cf83610f0a1b4c7e58702a69328544c4934927f946063138cdd18f1200e7158a3c8f031eb44268803076a13ac3c05075a30232ac3779074a84b1eb48f6542185e6237c1ba8f2311d138c63d98e309f973f2c32a541b8e4a1a12a09c72515c95006a00897d285a25daa00d40105f20bd44cb5401935e0bfc4c853ff9e7a3a644ba53f793f626349818a0aa7e3003c2935259a4b2117c90953e989ee1b22596d3e50d461b8c2c6851b10524fa484680811be22cb29f4c6a30c6a10e47cf8089124a069436553e58dc60214a25858d0a361d6c41482930aa14dcea019373135d4bee97d87ad187d2c160ee8b04a7c7117470553dd8c761e3c3c681730c1a436c71d84f9242515fe4c389f50afe11ac88d8fd3114a1f5479e53db8b0a25ea70bc2d505a6385c00981e4a7b3003406183b71cd537862b5856f1bc205c49ebd0d90a8d4f562888a1ea7a7272428889caa393286c2888a269e6b27ac4c78f3513f93fe650891850a222872048c09112193d7e3c781730f193a264f5825b138136164f28763144132be8e48782973309ac1c8905106ba020c0a6904e84731e944c882fd12ea0b9472e8e5b05ba08e421ac019135108e603b89910e624f4c11c80c72382265400285011cd508e64ce807713221cc49e9899b0af217ec11c872704e209d41398d85132a1d8c0028b99134e176c9ea8cb911522fbc4cc899f0e8210d47af4b99a7a62e6211cc99d133617ec2bc807713221cc49e98e89113a4f544d38b99000a26541c5899d0bf615e446e823902ee3fe43119141011e020c2eb8caf13314f56474889d0bb61d7c311877319d605dc1b0823913293a262bc8077176e3a24847423984e20fec128823906ad4f4e1dc89a8a79f14d43c453cd8dc64dfc1f053cba89628ea9e3ca6926053dbe0be82e91edd4c66136931898bb17ec62e4aa78e1a1c1455353c58dc628ea9e1c63314694efe73a918496e30e8c5b84e619cc24eee00c89c0a76b1054705501f8c660c8c0e68959043e091480f4ecb814e3b2a8f8c2ff006e47c280fc1cd203d447683694970ad615c4033911ca40b117490253b38e1a1c1415a460f8c1e27b29d3d433296624d29d0d28d0d0931763d58c5ca72b05cc30653918d6231a29c7c0b5261d4e1e31c81d0a70b09b4137890ca49f493c3a55381814e0c2c152537fa1d61e229bec6ef14c141063d486a120814dae2d39302949711145255367960e1dd29b1cf4f05454d266508200a63309bc364841712191246358943d1ba619d424880429fb71aac5af4f6f9ede4c0a762c9150d99390e27c94709adf18fc34246678cce15224a5ca45144e405c6bd88c598864132225c44b11f628344f586470eaa1e5c46289a912961b4c7628ef3148a37c44ab869f085223a443687b70a0a3b844c785851da1252e462827d0aa123163aa8797089627ac31a90e313ae23143388673088210e40d581cb0382017448680a30a8a) (ReplayFast.packedGroup 6 0x236046890c811f023c486408981122432097c5211219020e041890c8117022c486407380e6243200ac015025d04d600a81348027004c097495f802604d2068c01301a1034e00980d2924b26844c38a0521fe27d247dccfd05a922564d38b3114151e8617f81ee8ebb26344d38bfd141519a622985930ae1157e2b8856f0c12181c9f8444b8dc628da1f6c03f14f50b0651285fb143109d63cb8b8b080100be06c86b1024218d425282c1005e2d7c2c6808121c610e47cf80af12c6405405d402f81b24e7c06c84a50d62048405186e30da60fb4a4490e30f2e15d401792bb148a396451385db089623b43eb86210a0a2812017c0d907da438c2ba94890f2e0b0431a8d19094a1ac409080a30dc61b4c56e872b04ea243421c8675035600bc50f855f0ac6282c4d8897f13da276c2ed82f500d1157e44d8b07146e176c56943ed81b2129409080a30dc61b4c1f685750abe10040178669143d00be50c89b3201e27fc4c089ef0a0a00ba334c5110bf651145db889d0ac6179c50545638bf6141482686270bb604722afc6e301460364194921524fe291472c83ed0aea04843698a27089623a45db8a1b23924dc2225ca4f1af50fb606c84a500860b0435881211de637c4337855f065242dc90a875d2876087c1fa83ed1aee112a2afc6e30146048420082c11de637c421c80d9094a5234a2093050abe272480789ff13023dbc4f7455f930e27d44e79429074f277c9ed897b0bb6144462e42c181b21294358812101461b9c77986e50dc61b4c31a851b0a42147c9cf890d038219d429785370a66438c6e9875506521e5c51b850f074e0b043af8a1e874f26d44d589b1136626bc4bb85db0b0a3172160d22f0086143c16083a7161a019c4af825323520862160c73515ce128c1608a8911d223b441c87d720c6272c4e389790bb64c0a160c9f10bb60b0213cc2792921129635892df11f5036606c8a38858327ec4f7875f0bf63e42146ce530ad5055617987a0823b27ec0be898c81b33bcc31a80d9023a258c28d858d04e609d46f884391249047606c811d0582166c25287290a42147c297890d02aa1d343a9828d0f1a1e3c7f4800f09ee0efc8d444a58582036409086351a321cac79d8275121a10e4754874d166a1e3c25b856285830364779863505821cac79d8df104ea4d62160c6e301b2125c09080a31de618d439485210a3e243416086690a6614dc3ad8319094a0efc6b244a5874e4b6c25283c316191296394879505b646a427b89348583036424b811d008a3bcc16080a906323e8a160c51f0a42036424b811d0242028c37186d30582055224bc7b116310b062908729080228dc14680d305820efc98289b90e6a225469542c18f1e1d3c735428d87861e3c3ca874f1c2d0556486812101463bcc37286e30da618d495d86750802500425281ab033228dc20086d1097a019c27b818b1bbe0e9c09a81550bae057c04985db034326d416089de82ab10040aa889b114a2c1c3ea8ad30519055620093f7261201a44ef897b0bf63eea08ec9650d5e165c21f80411fc623ea06cc12101463bcc3728635023a1ec406c86af1272165c21f832f1d5219d405481990a96421c0a892e10abe052c24b40d981463bcc372863501b2258c28d858d1be23e7c21c8089124a02ec0d2814ba1221b4206cca130dc63bcc0518121023a1e5c3d881a10b3602a491780450da6052c137810d0162487c3a780d9074e05540af88e90bae28dc569cdeb260a1dd206cd21f26ba148428f890d01b205bc4794155976e28142bb908f143d052e3718ef30146048408e87970f6206842cd80a90da605dc0ab81550296152c2a28669087214843ad890d05ba4b844dc8a37260a1cd469588ef0faa4c8a0d0c1a10949035656980d4894b12944f741a1946e06849ea85e70aee51145db889d10933f4c4fa45e7940225fc4e389ed0bb612462bd8c5c823b04743c7426f8152166c082411d9de6047458580450242028c371863504de12441da83bb001a1e342fc84f7166a1cac2878a371a622c2c3698deb0bce15d49ed8c990eaa0b74334884912ee15ec4d948498e6a39f41b58845109220b447782890eee024c566c5d70a95179ea228883176e210c44e85e7159a26d44bb879f0bb63aea566ce7d13c5179e4d88e7d13b51246585804504de3bcc08e812101461b8c3698401280240cc2ba8f93092226e498287351bde34aa248c63526a61e3427b84f915ce1b445e3890d069e2b32137cef3015201c42cd87550cd237c42f3854b0a3e2434843815102ae4b84780810482430484134863504de0c8c0e6939f092109be090826d04de243413582690e5228e405186e71de61b8c36980ad0872151c2a485750b36165c2c685d7210e055c2ae84010b9e3e4c6f58d2d11d227d47b689e28abb0c7c3d8855c8b9f380c4be899705da27120d0c5fb143d04860d081210c6a518c0f3946704f506860908a3903424d943a7831f0c6a436c13d878f1cf61e320d0c1a1024218d439586e30b9e0b7418f851b146e34b442989f513c633e44c34def91d234b641c8613a57a284a2e7c635214209ea2afc50909e650aa13dcdef1c3224320d0cef3286234b2090c6350e56518c37386e5061a4d9484f90a1215a022c2af890d213a108c87b411d8b1a146c5bf86691be1037e41c828f05da07c406f82b88147)) (q (ReplayFast.packedGroup 6 0x3dfe3f08f950372195a03cc0791efd424e27384429e831a9c55e4b7d935a03044f389c31a620b947cb4b5d81821e944f343a78632250a166d1ed0f1e0ee49ee40df89ee4e52060c0c116ba01044ca89e3059a037c4ec897b074e432497b89db260647c444f4b5d93c60b3406f89d9018225ec8648b7d010a27745ae872313852df606f89d9018225ec1d389ad219227a498287ab21262df269dd2df214d0b3606f83a7059a27a498289ad018225ec4ec82f521921eac5be88ef0faa0192166c2cd01be2764060897b219202144ee8b5d13860c5c16689e321f63bc2166c0c112f60e9c4d680df13b20bd40208d3b0599351631d8f409a770e9c95480c1132a26b44f0897b01be276417a8d3b1a8a419619d8fee9a8b278c0f0812f074e037c4528d4513ca18ec39582bf25061d6269dc9e31a7622944f2863b01be2764060897b2192278c981914f13b5351606f89d9018225ec864859720c934ee1d389ad01be276469d833b018225ec06f89d913c644048bc89da81bf037c3d98e7713c9037e4f18d4513c6037c35180c1074e010497b92db257627aa97bc6a30b2e10fc24e84a108aa450296dc9db1386278c06f86a313d203044bd90c90f3e27ac00c87b113be2dfc4ee904d19bb337410040df93c6037c6a2d05713d5037e4f083a713d226549548d45138634c43cf8693018225ec1d389ad05f227a436a873521c243243b788e9115620b48cb80df0515351684589ea81830e9c4f18d150b36030418c8e8b16f63514941c9ad13c226544ec90fb1a7727a487094208183278c68a8995074e26b486489c31a620b8469d8e7929aa1e5c4ec928313d243840608d65260a27840498047035620ca941c9e31a7645e673c90fb8f5a27aa69dcd3b0f2e39cc84cc7ab13b134ee69d8d4580e227aa69dc9db13c634544ca83a7135a270c1708d31219227646a289e921c2030498280471a7627840d588eb0d4618cc3398d0529e61b4c62d4d4593c634544f587ad13ca47b45d943a793c635141d38ee39a2a1016a738be2874f0e9c18f89d90646426416e8d45059b270c4bd89952192278c5ae89dd22f2276ca79803726060b3444e43a792f635144e190c913c625149ed83a70eb216344ee92f7080a27645aec9eb09222d72202c9e3128a276c7788995006e35144e182ed0eb216344ee910d13c227ac00c89df0402220c4458b07100a45a407980f113d205dc049839b080a0aaa1d3c9e312f635144e183a7132a426c2c689dd13d643244f1801920ae277c4ec84918a2212421d3c9e3128a276c4bd8d451386432434f89eb00321eb43d889e913b20e9c4ee93c70b1a2dec7714d4593c6351487d853704d24b6a87dc9e3061a2514648804312f6351413490c9054a4ab412390fb0aea163457e92830d56231c5e4945904a54a0e4ed8505048e10a44ca94f303a63b442208b65236e227c98189d8a1f70c349568269054a091c4a2909b16f6074c00b8afd21f6110a648c30d128a09a468a859b1d1602ac7f380450212349c64880c307ee06226a2c30d13c64a0c2cd8e8b0156209c2a58d450a8d4a0e4f182692506163457e812f25b72ae44f24afd861a09a40f08afca507278c186882717724a0c6a28547257b09a4523928f8e5618f40524d4584d204bc29a867d054a4ab46a2877f03864452941c827061a09a48468541025e19f457ec2d315fa49260b780d2a43b387c05251b58a3a0f1c20b8bcd0a82166c89b50c993d6175c4f1801913be176c4f487ad0f061e1c36991b513ba14442fd8e7913b643242cd897b249248744ec52498aee14144f187ab02fa189c753889f138634149138995062e3bc2913c69f0e0543264f1801913be176c4f487ad1cf2276c2eb87830f0e46d44ee85fb161e1d544f086ab132a48744ec93dd0cbe4324199521d9f5a279273cc5971cf146066be8552a2ef065c0e8514ba70a1caa8a2c6af184d450621f91650a12309c33c805b270d3c66250849d09e245942848f19184d447687c93f9214243fe31b80a4a0cb4c0c4ed4ef59aa63bd483250f7a51e2a226c2ca851b0943864f4925f003237aa2e8c1df0e720b6a23ad37b08ea016425985d0a16f4e141544be78b222f9c02086a908ae209c88e50b5a2ee071c09743718db20dc40dc8709152d237e7d48b3911bd427636a8db6a0c3067c3654e45862a164c7225041807e0c54819c6ad113100ee810803aa02b18f431f92ee9fd33bcc9574fa38b16429a7c9c0a50a913dbe0188fd09edb1634306467d8cfa0784799c12f0e550ade39e82b69e031cdc8a24e8d8e6e3a325a2c40116890f4600c83d0924b522c4924efd8a9a5112060c7370181011e39a80469d4f15ec8c04e7d8f564ffa1efc01707bd39ee3d58f6e90d31e8c4344e1780324ee2707c51d244d380e39690e095872b0c5214def82da294a236c72d08d903263ce80c89acb1cd49d44699a70a505a280c2ad0a011496396869884eb09d4914428d8a4a0a3267ecded229532660f5904098bb1d847b64c138a3a3cca5afc583228100262bd8008966b09cc6094b0d8af6514a56ec51d20c1298e1368a6295a709a49c04a7b8e5e4922527c51d250525961348ea6921b147c77e47399c1e479a290c0190e7104be28f812e814b0294486411f823e2432092c12512190336066890c813b027448640a181422432095c12b1219) (ReplayFast.packedGroup 6 0x348499a87ad0bf215d40b987570c1a0b7427c94e121b61a245b7862b0e4e18fc11081e31dba1f44389872127a60ad441e87d71fbe14444ff8981298e27ba7efc5751a4a260ca6389f08fa315d47ef870d27aa197439b8a1d0fa226129eaca110e6e26ca7efca150aea3f7c3e88d2513e2272c28287ab02fa3a9a7efc97d12f225dc39e82591fbe418a3e8d3d50fa222944458201138a271ca63c7ab18c14f564d789b1135612549ea47d18faa20fc65a89c5138e1eac0be8dcb0a0a0d8431387850f0e226c6cf85d711121f441ae54bd940e29a419994b7298652f44c454c394d227daa5ec333146652dc0218fab13461eac2c2850514660ccc01b82ff16221c9462488570c49312617f80370d3e05f42c2850517f621c43eb80f51da24c0c0498c4896231a7c3418445162152de18c87fca3d3286c8e48e591d4d3eae7d5831723d22f22534ca3314d2415c51f4a6986664d5453454b58cea065c75454b189f2322aa04c0a505494d5619587fc94d31e441998a69147d4aee50d89d71ab65022534cca1257629a29a4ca31194226da3c8c3330f222dfc3d88a3ea16312bc866479186661e445c14edf93ee281c98189889c7f146c2c68d2f26aa151a588c47903e72c440f9479186663a8451f89f700321e4419683250b2a268c4dd8d21147a38a40aa4d218f5a1d523c8ca3f267a27dc75089891dbe26ec6908a3d0f2238fc79e80c09a43262499e80191c52348276fc989267a27dc19189a30c4a38fe4c48a3f003228844fb8a3310a2215c58387d71c7e28f47149169260628ac7a28a069c7f28fc99e8a3306661eb464587551dbe17e42ba94849acf38a43e64d21937627dc3e68a6f85ea23bc3ea817d14dd347e2fd8d1e9a1b09ac28d8c9499c702c4087809099430c7c8444b718d3e1b7462d4333866628ca456c7ad115a0c8c5b48d2120360ff22aed29719150cce6718a3f19164a5c35486ab066615745f1833313a21a8c51586ab142a1cf44d189bb05c206dc12c82b510762e8c7f7455d99c628fc99a87ad1ebe322c19986ab0d4618342ae8a69950a26ec4d18a2113a20b8412c93488cbb26d44bb89ab040215fe6508ac087fb32ac84383fc8abb1eb41108b711a1a436c71f87870f0a157418f83fd848a0ff2199ca3f19c61eb47458ce30f5a4cd464583b90bf21a3419990b10d560c5c3ac85750afe33dc3698a0513ea446c5348fd28aff26e499a83bf0182322c94b83b90bf228142bf8a128667338c99a83bf0182322c3d69297077217e46b394b10cba0ccc4dc8a050a0a27d488d8a13130e39f40be8577244347ec42b433381821a8c75e8a11140626dc1998e7d0f56175c91088568cbb322c3d68f5f001a13e4186865d0d764904909812e8cbb197485a8b66a9631aa43578a289acf338c99a83bf01821eb41dc8d670d5252c42cb8bb8a96326e4a00873704b6268c4fb933d290706dc8cfc363233d359e6459335077217e4a414ce3950a28cc35192690d56338c6b38a3d134652c44c48071147d52c63cf8a2b296226ec17c8cd301823fec51f54b1940e28fc3cf873314423a845fc8e290ede23b43eb904d0b1a2852a51c20113a9525e10089c69acf28cc351926919c61a342008a3d1456281c6b38a20a8d727c42ed89fa9a4f0c942cd8d2728d54af63cf8d679ace45a2920d2bd24813a463518e90a60f4c1c5064ae995d2129a81ec3cf0e7e40f4397868f0e811c2627b800c846b0dec11a8708a9231ca42a0548f863a378aa44cf2d1b71519e31989f4975b43540e78bad0a8e0a9421c9384a1ab0a9c86a82aaa8c71cb4397873113f627cca1189aea4b717ec92d4d678a0a359aa29c5110d81450621f86af0b2e128424e84f1228150be41386bb285e2a12a27ce1f04f551062578c949a5309a46944b5b8e5a1e6c5ad8740a1ab1c9c86a9384a847508c9bfccab07424dfaa11d0b5284650ee5c780ad074615243378439216d508ea11941721fe19dc1508788a1ff18e487f5423a16a1524a0bc44126f54dfe2fa8cab171e073c9bf82a90e4e4e149ffc4390ced4dfe65581cf0bea2e3c29f93fe8ccf41d4135866719561dec0e7937f05524ffe33b938d21fd199e13590b515962e3c37680ad0692199c39553f18db22a5a9a3c5db268d29463988a5127e21cfc46485751c26375c28d858714d6261472b8986a7e30d8c46c87d527e2372c4bc53f194a201dc83c496780b61bb44b353dba52e1e329e3d3c7137a25dc4d791cf13214f1e197899113724f6c4d989c112ee26bc4a289b10d3e163400c89b516f61d644db87ad137e1b542ed93c6a7b726ac4d78977128a26c44e08019136a125428885fb27ab05f49dcc5051d4d4ea60e58218a40b29144fe8a31284226a233dc67b24094e5686c940f0886151a0a6c14d02d14e1e0ac835aa703005425753718e661b54a0a536f8a222882684d42312ee0bb44d54ceb9a1233aa44bd297286a225c0065365a77a513a9acc32128d5400e2279002a6ab139c86b535386163f9286fd0df0ee54bde0508108a5b7059c0064d978bc2365a672c45f19c94a0e2bb902aa3e3484c06682cf0c7a1a2a805c727201540ae28885db26aa154a1ffc31d236e029c81583fe812f45e42b780970d0545e63928a770a4d453e21d8546876f0edc00650fb84d24dba0b4d0fb02d2004a87dc08702d20052864c1c30551))) (q (q (ReplayFast.packedGroup 6 0x26a45188b250cbe1b547ad8568879327f419d89c100a6263c506802b1352088451f83c91462197c72c8a0d135227f4518865f0bf21a7c7ad85eb0ad21734369847308e90f2651f833b138218d43718d711d364aba19dca3f1352014c4c782f9141a00dc0158a1b0aee0f243e28a4510821b8c4fe83e50d0205f4439880506761f5407a9101050224723e2c3c90c6a26a4029898f05f2283401b87c50da61a04439833b0d3e28e435190fd0ce51a06029898f141a00ac50d857713521a7c2828ed10d0228e23e2c7350ece0f2431a827d0056286c506927f1296028c79b9054879326a4029898f141a00ac50d8a31164a06dc1e48a450e6e0be401b8577126649fc28286d520f6252c060809510e211ec23c8a390852111431d8791927642c204ac6d5036e1cdc17c88af11da22f441890450caa3b345b88d950e3e18bc21687e5051602543e24569941a26a44fe8791288d0f2642089fd2202197c4128f5b1891014e51c8569147e0f244eb8be3138214542cd802b1ab618ec13c86470e6e014c00280c10ffe1c44257872b025e089ca7f8cc321cd1ffe8858caa8e23147c2a2854101522a548c34569947e0f245f189c10a2a166c0158d5b143628344208a4525ea1cd47708a3114721b5431d894b219a12bc25d85690bfb17a44aa45698a3a18ec6df85408a2b1e5c51f931107c911de26e86c8879328e423b8a3f008a349c4fe94b70b360c6401585150e5204bc28f867d05a6484c23094d315ce0f2228ac9a9138209e40db863b05e634640608cfb128111de7458797296e166c0158a1b141a26a458d8a3f148a28e431d86a31462517c36a894b0a3a145456e8d451a32270470c91b524be30340db85d70e2229fa06cc0ab175900ae02280d90b2a146c23b802b0ad251bc666846f1d6237c427c8fed08c60edc00b81e51f7d11de3cb8ec707c900ae02280d90056291451c89a924e227f451f8cc51382275c12c82e10b2a09e439b81b708ee467c06044778c76146c2ca8fb11e7211748bf8b1702e24712079c0a9152900ae02280d9198a27044d489d705c2146c2ca8767147203cc4fe832b26aa2dec5a38a3f1462334c060802b1f6211748bf8b1702e233c481840f3879e28e43b3804501b233144e0859501e61edc58740f3879e1d9c02989d681e307cc76840d9935228344c780370b0a163428d80f108ee15bc8bf80b10bf203644fe817d01e61ffc44e831387ca308206cd17f0bf2146c2c6856f019e28342c28b1906261ecc3cb8b83147e291428280d916f618ec9098a3128be346406685fd0daa497c80b891281b32834282868d147e17e42c2854d13521aec06c8635193e346431080c1113a3d5443689c11da250bc21486110cee13dc76240f382fa0bfc079447781e2146c51c845d23ce370a078ca3901e2191c2c68b0f16f628fc5968279063e1eda078c51b0b1a3e1c078917f0ade05c486c910681e33e1c4d48b251462263c4eb82ed141a00dc2c28445157603c484685f30bd2291451385051a2645a2078c4450a361634506898f0b0a10a427384771a5e21cc5b28093100a227c07880f5016205f42b689fd0bf24dbc51f4abb888a146c2c68a0d131e16142eb908d1a5e10a42398abb082a024c23b8873100a03d40be89fd147e18ec7d892d11c62405a7c3d395276a175c7c3908ca72b146c2c6917f0ade05c49ca53b593522c944c789d705da146c2c68a0d006e16142228a3f0a0a11e44398b65100a227c51c930708ba110c2a3809301e202c42b685f926df3aec3cb93119cee49fa13cc9c114621a8c13c8b7a9d534ed4754529d81421512902c4392919466e0b580129ec309ac3219311014a0aa243ac26b04f6089c55692e080a727f45228735135228c490281b70daa1a4c38b887500a538a61ab83bd00192c2e58587d11ec21eda3e8cb0b12721edc18f83290082450207fc6af087e2e0c07f8f168f23312445e468188523a42199c3330f222852199ca3f0d021f44519833322be2744519936f0d02466c19690571c5227da836cfdf254538a600c89891c5241b28cdca33128a1f428afc063062e1ce46ae4681a986268c340936f0fa228cc1998ea11fbe539c515942113751a063408a3f00324dbc71489d1131241b600c849114411a069b783cf0ece1f4451986811d1f1edc73c46818fa228cc19986810786003494e915e8d0328cc3e88333074e01043c8878f0f2a52f4340919b1d691a0639382db1d1e1a043a8906ca97b1a0c342845103c2479c79953b980c647829b7c3330fa228f451f85971a413cd64c7857b1e693f7e5348fcc99bb322ca36933494d3165c72b843f025e065c5a047d18f222854534833314661e4451f94bd0fa2337451e4ef9910e34149138d15134d33765038a3314d228fc00c94bd06661e443e884011fbe27dc66e8a211df21cf44e84ef98aee006475085fb0bb6411c44e889b176e2c1c44485570aa6359c8b485b501621114087868916de1a0c70581a3136e1c94393809f012133767ef8a69066628cc3c88a3f297a1f44200801921b6179c77c89f1138a25f466e85629df33f7c5348a3f003252f43c8833314661f442008ef921b7282c4ea82c1131a04749dc4ef9947e0064510833314661e445348a3f297a1f4420080190bf6176c77c45638aee158a7efc791147e00649b78a148fa30064750873f1916) (ReplayFast.packedGroup 6 0x1b6c36989330416175c3b690170bca172428e87e50ce219dc5e6885f157a3d040d58d9b1a8a26a44eb803707ce263c05589c08417290c4908a0d017a235c3eb88d51746233c58385050b0628c431a8a45079e24cc65c862902ee07143b98361027e1f2c409817f0ce219dc0d5820b183e26a2105c20b180507162fc8635148a386c86991af20aa091c0e28e16819328c40648a4512424a4452187ef144e35ec4748bef017a283456685750af23c7c0758f7b1be217dc585864c959b290c9488921148a1fbc5138d7b11d22fbc05e8a0d146203245ef874114721a7408b84bf13524734585805d25be0bf45668df0961701647798a3e959b16644c747ef946215a44908a4325221fbc506869b0b062576282825e8fdf2b5c66a8c268ad3028c51f425fa2b21d02064c9212522290c21f8a0d0d3629142c18d9d0e8102f634d924280ab4a444fe80bd04be28344ae8acd00aa28c421f8a31148a24845218569119e2c1c064456997be0bdc18091cc819335ec5138a3f15ae18d4051867080ab4a4405e825f141a25745668a45124227f4521868f207a233c46c8b070faa50546bd89eb144e15a40648db700aa1de40d589c106c209ac21493690546263c16e8614819327f481e88d90faa23345da88d51a0a233c56f8b0718021a3c52289330bca178c58589c126520dd446f83710e361f9406487ef10be10bc0018dcb01312c2e2f185e50bae10a43478a0d00ee24cc9b4898f1ef60c0c0be8a1b22ae2bbe3f2885f085e1c0c30b85128ad3248452289fd148640f44678b07282a35ec51389eb164a28fc135856914712b365228921148615d42c38f1f131e146c5858a31159a10a421d8433164a4e149c985d716360b7459f8aee96371a3c5358b1b19a12c9634789fd13824ca446f8a6b16371c5c5624acd8d1e27f474389c12652237c535871b119e03245838093159a0152585c51b1cae28e24aec25f017a25745064ad78d4a2af24aeca450daa28c4369864d822e28e212fc0bd148a24844fe9291148611ac34d85830e82233c46b8b070fae2b5c5188b0b0da61b6c36e8a3f0c6a097c4e0864d20aa19dc80b893b19724c1c5d383611cb2263c4f5918f04d643aa326c5830d361d0446a8ba313fa06ac0e6864c84bf290c2c189210e82233c56f8b0708d6291449982f706ea24ec58d81ab15ee0a14143804f1b4225744f5809304be275c3f285d70fde147404c8545225a036c2cf4b1b9242290c2c18741119e2c1c522837520aa24ea585ca430b0602f449092910d361d0446a8d0508d6511a56bca430b0602f449092910d361d0446a8d05148a2a7636a8c5a94a342d49bf8c32817b02f43dc8ef5147d21f62248ea3085d19364d4830103dd099e31782670fcd02f656b89eb13fa1ee49488a4313823cbc9948e890e620d8c58588cf119a235c6008adf11121f5c6158289147e024c6a98e2114622a742358b1b017a17ac62093a5086629446a28a38817b290c4fe8b0b119a233c600888911ae1f5c56f8c2b0e620d8c144846b1636024c737864d017a17e47b88e588c9b290c2ba85871e3e15142a3898f21ba32ac2fa9087007e08f45519364817b289c235868f012624cc43e864d1436162c2a285470bae437465590870c4632dc11e8177131e2a8c9de80bc8c9b1a3c5da873100ee14443268d5896371a3c5da873100ee24cc287851d01d63d6c5138e6f0af2356443e864d9e1a1f9c20990210c9a16c42ec8f7e953b2b5c4f589fd1486270494893290f723a2458588cf15be30ac51f8e21146206c40dc873106c60a2446b87d7119a2ed403b8933141a160c58d851d01d63d6c51381411e1a3abc7558a9c963728343dc929115ae270452193291d1227ac4fe8b0b119e2b7c51f8e211aa6350c39883630512024c46b87d7162e2c6c2a48c410bae4c1c65c898f0b1e396258dc5390f062c663698960962f15142a390dd08852c2e39887450e863ea45e08a390aea160c3468a3101d618cc8538a0c95bb1ab451c4ad7947e1ee47844abb8e4e095c56b45258daa149201dc1b70d3a0bec53f803b27e129fe3f287dd1dd124ee86990170ee62912489c52902ba056496484bb012122be90582d490e702842a34805a66e27aa3e2c5eb0f111a0631a944b0dc63cda19dc6af16e500ae015833b147e18d43578b0b0dc6309a19dc33b14711036257872a86771a0401586a914620cec4e08737147e0f9431d89451ea2103439587c51ab600140608d83095d1f1687682bf20bd103651f863b00561aa40979173025e1ca40158a3f0c763d4419d868107ca1f1473c8a3113821cdc6ad80050182089c206877d0d951ffe1478fee8f8b1a04747802a8d0300ac3549355131e28fc4208a3f13520cec4e082f9146200ac522927f19a603044a28e7907d20fcc6bb812f147e18ec01586a90d061cac2fec451095d0cee0158a390bfa0cec18f89448bfb539c5f3433b805628e419d830d12890cee51c8a3f0056539c19d86a908ea15a631d90cc88eb52fc9c243c981563f942a3843b21450cee4c78a1b13ae27f472c91c917e23cd41108a4480a7138c24c402b80560cec4e08053079228e41e3ca3f0c7628345188a1b1082291493f945f0daa252c28e872b19024e1425d85fd1b7e4d441e340538676270402983c9947218cc3518a3f1ae23fa2029c3c9148a27f4029898f141a)) (q (ReplayFast.packedGroup 6 0x28fc28283130ea20c5c4eb91e907be172452243df9e122b82189ca39005628fc2cb8a0d0a0a166c4c7806913fa0f1c4e082f502fa0f94355804311fe16342ba8ef111321edc4eb8d5b016a47a461a8c3b107a3f5c8d787d706250f1e034802b14721aac2cb859b00860c8c4638f4b147e1edc097863b04420f7a034c02b14721aac2cb858d147e18ec03489c11ede0f1a034ca3900560ca43559085148a165c506859b0086263c47f858d04fa1cd40348a3129be3a1436a8c5b03be22dc4eb8d5b107202d412c82e3057101a60348a39147e18ec0158b8d0f2e0ca435590850b2e283447f85f11b5619ca2f8c6d30146252a034ca39147e18ec01583290d5642145228b8d0f2e165c506859b0086263c47f858d1792087c10e89d71ab606ac0cb80b5025e1b744e0873504b20b8c15c8837107a2b7c22987d7051627ac2f8809300d22f342dd8dbe8dbb28e42cb858d005607341e3464d8d624472189c5f906250f7e39583df270917c65139017209917262cd858d0f3e09f45dd89fc8ad31e6c51145218e46287a266c5051b3512aea70946c88a70dac12d9192885f0ca46e943d18f362cca11ac5271dc9082e996876e80d3006401580691a2a28e2034c019147200644c7820b146217ac52286d50056175c35580af143615ec03489fd0f6e05f46348e7913822834282886880d3082c00c802b150a18ec28e872b0d5602bc4c785eb24fe29148ad823513ae175c194824f128a010c1e3821f239627040d58249048e0b8c0348e1713d508d600c802b1f1608d21cece19014908d600c802b062e17ac8ad85e9046a1d5c0e4826911a21eda11ac20b003200ac542851d296e45b479d804303ae28e2105c019147200641058055003200ac31986b128f628fca2b80a32421082e3198019041608d413f802b0d623dba11ac235114d082e00c820b0bd6456c01287d100561ac419480431b61082e00c83d10056290c29080250956208c2f88235171e0e749c6820a87a300642f58d1500490da600c856884ff006401242358032335454188230dde3b9c00c84e720aa51ec9be8b61048e00ac3cb8a430956082e70b8a3e838b1f9408883690681046673789ea81d31664a4740c9950e2c540b880d0816709a491d407f8d1e2a72012ca4501921b54948805501d223546828a430d1e009462d8a0c804b291406486d52522248402a80e9119e2c1c6bd8a270a3a23345da8a9911aa341460088d914861a3c499846b004a09f40e2820b143608d438b871d0e3e18bc31688a90ee2175c2f285e32726263c13f86571abe10a442e88610a92201c8108049012602cc1b6811900fd09fe11988190fc20c140138863016611246734235943611ac36a8d7b144e1a3c03b89332432194c2149369131e08d445487710bca08cc1e8423583561c6c70d8a6d06360c1c95d89a88417147452286d50d1e162c10592190ca606ac21485410bae22a470d8a3f14da4d3c7b08fb08417162c28e8717115228e451f85d7162a3dec2a28e1f08664bba0e2ca430b0e3c7c7be898e804b11ac9488055019203a446b8bfb119a2ed454c88d5119e2b7c5838c01148a1b54521868f124224cc4e08399004a3c7c10589a91d9a344417d87170c5a08d436f8d86804b248452286d5160e27041cc846b1a0a3004521868f126600940db89a9147e071413f8a1a87330df42f2877884ff24cc34786d508d600940dc895713d635ec5138d0500ee0e6432983d10ef20a0413f842f099a097a217c1ab03d611ac68289330fca1c0c3ee885f007a10bc28985f90c3646bc07a824f131e2b746ee43d18bc62bba1ccc1b103721b544ab89eb12661c5c38f862d11521dc451c85e304fe006c15b89d6804b2cbc32b8db7004a18b42f285e306f6361a0e2ca450daa2c1c4e0895713d624846bd8a2715be3004521868f041607144c782fd1b2a28fc1cc8b2f0cae18ac2148a39160a0f421ccc1eb148a1b544e0895713d611ac6bd8a270d1e24cc1cc87170ca610a41e88643160a28e21ccc2fd00a21b5434788a90ee2178c14087e50e061f7430f90f4838b291436a8b071382255c4f58a4300ee0712105ca450daa2c1c4e0895713d6290c03b8587131e07161938ebf13ae4a9c6648b15147103a6521868f0c8e248491b8a6b14f615d42c38f1f141a263c7be89c125720bec7598ccd1352114c01f92db1959032651880c90da619340744053825e162c7438f7b0a8e37c402080a500ba113c02940ed9cd21bfc31440e9948628342c19291124202f446a8b650a0a1a6c02a87b50192291451f820b085211ec46b87d7119e28c431a86dd0db61b4c1e78933038a1db465c8629027e1f2c409817f006e03b407489a91eb60e6433986a714710e6656f8b070c6a06ac0e689c1100a0a2c12c8d1913ad071694880c9147e290c4908a0d017a233c5838a310c6a1b4c49d9055035629140648a3f12424a445218a0d017a233c583893b146201543da820b1506160c46a8b650a0a1a6c214847b15be18d436e86db0da624cc21c84410fde263c2e483990fb627043f185e51baa071465c47ef835600dc4d48fd1039607044e0805d05fa2bdc1f393fd13d64d6c4eb45c980aa4a44521898f007207ac1cc89c11e5e0f9c9bc89d6873318d418e93851fd20e647f2420b9486248450680bd11aa2d9428285830d3628c431a8a450dba) (ReplayFast.packedGroup 6 0x28746cd8485a16a4dfc2a480ad21fe4abc33b81cf038e017405284ed178e1214278850a9b37361c39889b506d21cbc50e937f282d0da66c387310e5e0da44da8a1d1b2b4dfc85a943a86d30da400c8d8d8e5e28c26c3c72d1b0e2892578d38515e1361e39f8019124110c626484309b0718dc31c809e9ae3391c056893a90434b7c41041b383660dec1f340a3837e028a2c0c9870b02284a6a7c9850b0228421d9ca8507661474a5084bb0c823cc48ad82250592092c81640fd947626ec17289d081f303f407c85469a8b42cc10549139c021dba2dfc76f11d220e4a6e43b3825216fc25793571faa0ecc00c8cfb00a916fe54284af0a3a05cc0b885bf12263cc2689c68b0d0a122c230491382520d647ea84b311e6244c02e4cfb803200aa201c48d0805339e294812b0ba5337650b8a430bf600645114cd59cb62694a0589d2998b0a8414e821e99874c0c4c04caf99561e22656c5d90b612c4e1b98b12994726cc28889b4993f07a48f542bb816a0bb415d4c5ba4b627ba109c2131c82267a621c1991545257e0b5895e98770b5c61d82d2987f0b5c92482d298770f0c0694c39a59e279a61ad38504d21a2c9f18951040607f41554c338da213dc9904c218d5a085a012cf7d00492d1e5a390e0983f4e1460f4b1d8306031408340e982d215ba012c0e9163a009260fc09f0549304e6f5877298071cfc9144be18e7e180c3a34b1d80320c7439f85990156107c5f882a7072e2c748db843b0a8e152c392908709ba50cc40192290e7e02ac18e859917e22c741cb91b70876151c0979077246a152c8438725054e107c26e94330bae0d845f08c131806233a609c73f0e8a3e9c9184c03960e4c025e6c599072d009618e873f0b3202ac5f88b1d0049293e34e899a872f2fc481f40e98b321bfc81f8c0305de0d848db838507360e5c4ea940d0e5a3df4055843b149e03a44e4906f0a96272c0bb85d707a2310c90b40e998060bbc1cd89d50e5a0e5c1c2836100ee3df40748a4f139202c44e58579179a423a606c01913ad1bfe9c287290b321bfa601c59917c22fc69c287290dff02ac37f4be19bda0c742cc80ab083e40fc15391b70876151c2a5872509d61374a1989a2979b220c58383d097931ebca3f40978d5a115c2c980969777226c3104b8d8f4a02f259ac31516692dce22791e688c713e4729846283973c140e58caa96e318e431b887296c309a40ef8309180e1a1480a82a4968f37ac3b18a24965b28444c28c39139917063a087430b823792592c3c106ae0d6408d8d77024a19045858a950d912c6ea4b89fe9617089c112812502362c26258805c960b42444aa4af783063e643304aef8da2409c36543f587ea2b9610e821f03ba451a252c8db29521b2a244c4a51a2a122256eca1905822754505873d0a0a3be42a94a83a2d2280a252c6ab0c762bbc82b840089131aac31d8aef20ae2b9434281dd15061a0c2228019094a122450c8a2513f60b044ea85110af62b84a2689bf15ba0302244c4a50d56415c31d8ae50d0a07745418019091227c45078fc5139650a40608af715ba26d257bc73d02fa150a56ec12f1901253e36a8a1c8913129435590570c762b9434184450d0a07745418aef00322b7424493d320de27144e485db02fa15ec311889d11362edc5838889263a16c438284a31af61b4c6594489894a1aac31d8aef20ae1a140ee8a830d06111400c894f13de51ac2fd820115c2220c5db89af160e227484d8cbb22d227b424489f2929f129417486ab20ae18ec5728683088a1a140ee8a8315de006456e85db1a3e253c57b8fb70bf21e5498189ff16120f04060922b28c2312a57bc5db1a3e1aac44d88a5160e1f543e68e9313660304191826b225e45a4508494f82fa0ba435585750b0a426c4ff89b320da0dd486f44a58d56415c31d8ae50d06111434281dd15062bbc00c8add12fa26044c18979131a17ec2ed873d15ee25dc8158d65250615d4049897f025e151c252845108aa10ec25e894e95ef25e439e89830a22176c2fd84450d56426c2ba931d11062edc583889d22d232ec4c2897f0913122480f4add95ba260c3af898c95bb2bdc3af8add13e20ba44e54af7943227ec16089d5016a15ec1748cec95c317ec5704aef8d0652c466e4ae18af6363256ec71b0e321c3c3af8a0f1f8a272c4c1857b19464c7256bca2513f627544c6849114312b3631d86850d0600643958e39204e42443658abd80b63baa541c63b0d064a5c7de8d4f0f29298694b8f14803b00747c0803c8a870b7c2a14281850203d24abc58b087e4b7c6f8494b8c7e21ca49dd37f0a92110421c8fa1216d24ce87f854891ff43fc33a48d1823e0172453c3090d664472434cb3d23cd218e02f81bf025d21761278be09047479c2199490900b09a41cd923a80c309a4030446f8a36166c759846f02ce46923f7c7ad195d1ed621c8a508edb10cc2a046818876152a110c6810c761b8c338944b04423b049d346ff8866151a36fc0bf01211b760d592188be318d453045c98e5a114c17d83c7919e1d0a189c269217109e6015802481470c6c53640698c6a028c56b8c26805700ac0348a3f14723454355943d20b2426c13c8755131e02bc4eb83290c8e1e5c4fe87b702fa30fc506850523d24a4c2398c1280d30f1c4e0859b131e01a44fe817d07ca165c506858d0056)))) (q (q (q (ReplayFast.packedGroup 6 0x179e28587350d1a128c68685970bce522c6db831f214204bc31983330d0a3fa4640805724a5179e285879f1a1a166c2c685970aea142c39a802b291636dc2f3948b0c660064346870b0e0a26644cd899d0ac617ec44e8bb72301179e31980190b3616342cb870b0bce09a457e8f328bcf1a7c2f389fe9b7b261c50f89cf0bb6347a6d0d3a10ce53436346875b0eaa1e5c28587350e1636846de8439291636dc4138325063e4e143db80191a1a179c4ff851b1572281a686c0190d3e14144cb8975133a264c0be85850bb618a468f88a513361f546868e93018136f6346875b0d1a522c5a08db71b2a0a7c2a34db793221a7c4d84da18d1a1cd46c68fdf1371142e2858a368fa31f4400c85f6841310fc27584e304123c12285c3691482142c5178da10b2e1a445054da1a546426c959450b86d229042858aa7954e2912601c24527512a9e1b48a41111f122451e45c58a9a436a285c9a70d1a1a7c7ef8a0a8937073484d8323191e14f486a43698e5a142c24d8a0b0d36142c39685c5131a0da44ea849b1416160c60182f10e96233454c93b313a91716396850b06d227543978a2f0e7e49cc05585c505ba0bbc6d090d48b8b142c396836913aa126c505858318061d2c55388cc86d3300c285872d0936282c2c1872f145e1cfc9398369094617144fd8db7015651c49fc81ab111e269a6dbc9fb0b06263408e83030e96235c3eb93030b4a2d7a6d8c51b01560c2c2c78bac92430c2488e45c58e7e49cc396872f145e09a41838e4d0eba17142209077025e152427590d503564fe44908269060e39346118061112a263405f8637178e28dc33f92ae8ebb3d3c91e45c58e5a1cbc517873f24e643fc055809304d21714611806101621d740ed8f3287ff015c02c85490a8e055c2cf91bd063a0ffc9c28dbd020536ae33b8f730cf1126e396872f0a1628bc39f9273093636dc6c6c43f1b2a151c87f90a68937142c3968c031b1a1cbc517873f24e60da42d085750b16166450c82c11b56229c4d38db1023a1a74020843f24c2233446b8bb50fae3564313844509fa126c6dbc6a5146d36c6396873f24e609a43978a2f060e39347798a3c9b571cb44c68a190e1a1c144ea907105e251426d0c1cd134d3656392812f038e19d2601c50b180503ee39280fb025d3636396850b0e5e28bc08b8a369a1f2ed46ac4ad9839a1acc782450b95b2142c677c4a3090b36549bf848492cf1a9c4b34cd98aea4dfc85a85410a8a11040568fa122d532dea168676994f1ebc58f87850be62d2a604c69b13612b6656c850b0e62128c67789ba95b31cc456c850a9643110437684ec95b31b8c4dd4a4982b20e92380c0a902bd142e397850b0bea128c5158a95196628a236fc17117ad16ae39789f30e7e4bac2d589850b5e32da2d5c51b258a1cbc39f901d133e180c1808589112e280a2c4c7a518ea160c66c450b8a161cbc2c492c48a171cbc962850b231e26144f985ab139a36346fd87a706061cfc38687050b5e2a6c3a545af8bde0ac452645ab8b561cbc4f9850b14624b141348963252e1cbc962918f130a0c0c39f87a702fa16bc2c58a030bde329c6048b5e8b5f1cbc28d85450ada405451445ab86d216bc39789f30a1616ac3c387970e5e0da42d285f90a161b7c5438a288dbf1cbc962918f130a0c0c39f8a030bde329c46b87d7260516ae39792c5231e26144f983030e7e1c34383836107223e844f08fa50f4e0cfc50185ef16422112285c3690b421cbc73a872f258a142c2c4cb691461142e2d592c5072209ac3978a110a160da42d0873f094627cc9758589130a1b7c4e68bcb182e0efc4b982d505b60c246c0812f1b3e2ae40f246df8e1a1c14175938e8b130e4413580ab25361624828812f11ee42bc997919b15ce35522d5d2c50e5e1cfc9758b6913e61e9c39792c50b563bd451545ab8e5e4b1439f92eb16d227cc28586d306d21df452485ab10a61c040558da08b571cbc4f98a11258a16843828bb717de423c0588ad90dbe26147fc83030b552b6639f8a030bde474c3a58a29133e0bac60389cc8dbf1cfc9c986ff0dbe218c301874a8e031cbc50889f3258a0da439f8853113a22dc56c872f0a0a280c4f992c50e0223345da8d59088a343c6d0d3eb1309343e9c986ff0e4a04bc15481970d1628a256cc62702ee05f44c287030bde343c30147018a0a1c04501874b22921b7c56c4d9b8dfe4a6a2c4c0ab27261524154929b181e092400b81d28a174b141b485a10e5e1cfc3c1878926f61e5c1cd89f30a16169473a918f1f4a26145018589060617bc66c9302987716642a545ab8e7e2edc5f7908f0e9602c45268c070c05142e3978a3106d21684285872f258a1e241cd89f306c21e0c3cb937b159627842d58729025e146c52486df1b36218c7fc830903b630ea6cdc73f133e180c92746df8e520c0c180898510c6267a2d5c72f258a1cfc2518d9b086e10ec9c28a030bde160c6ce8985015616ac3a582dd06020bac153899f139a06fc36f45ab86d21c3438388cf11ae210c3eb833f0b5631d26cec17d060641a46534d9ba58a1cbc2a0854909da15d405584fd130a05f4181922107a9361e32186ce8a174b143c483a315961cfc098816d02d61e5497543698e621cbc2518d8706d2142c00c8a310bd64eec242d37b08821212285c3691b0e1cc439784a3136a) (ReplayFast.packedGroup 6 0x4e3c4bb4c5d936e261433c80b5002125c609b87c51b7e166c4b8832f1b861d5a4b8c1370f8a04bca0d81970a621ca41538751107b3bd419947ef939a27144bc899320de197c4e347c58bce04da33cca1d204a2732300c6330cf204dc30087ef005519e609b86330ce218063718332826f0da409b92e524e618cc33c86008eeb37ec876467986d204dc972927327960da409b92e50c66128c33789708c034f14338436d9316285c0528fa10552074c29591431daa1f143cb85d7144633746eb8678826f04dc149c63b06d228ea09bc369026e0a4c39483ad06da0a649c284a30c0232ac11d82490d9e28ea300cfcb0a910eb69c28729094617cc21b83ac86db1a1409b8fa106d20a4c9c2836d055618049f18a168c030a4c1b4854d19ba0b7413489d304d6279c9c2870b0e0a34e441e881514860064511820113161bfc9258d071c150db61b4829304d2274c13589e7270a128c09b8485012602ac4c58601142e0db458689f88c031ca422e8e37086614f46f0436d815a0174149829501564e14394813709460db4018824f26f6087c29f8ed300850db61348950852704dc1b4872b025e0db41498fa10552391c29a93cf00ba08fc0d481dd03c2332c1ffcb6914850a4e1b6829306d21cac28d8a170a3a288c09784a3026e1214516870d0e0a13142f9868503ba067c0f089a51732274c4f383ff0a9602ac4c580b505da4c3a1ffc36913a6269428d8a170a3a288c097818f1256142c38687050e0e15d4298903505520a9c1b082dd066a34e42cc8837107620f466e8a0910862e8c40a833f19ae3abc088436d8e56536409742938e5604bca6c853706d204bc251813705523e842748d6f033e361c51d413786d21c343828707148248d431985af0da604dc149872b025e365429b81c721421104154834905ba37ec1b089e713a64b1c69c429386d227e431984a30e161c14394826b270a279c5e3843908ba111433a8a1705260a645d685490aea175c66e92d30aa6362c62e4137a46a18cc2d786d306d2290449584a30e161c1438383cf1ede1804394826b270a09a423a88fd13ce2f1c21c8a09008a285c22294a50cea383c1498299175a15242ba85d709d6337465e85f70aa6036c09b83ff11062edc3cb8b07113a1dd431184ff06da39a2300c72b025e365429b81c708824a222d7c6730ce2071c21c812f229516963008caa8a170da428585af1cb64f142d24cef8b1e298265eced31d9d169672d85af0a160da42d2868d278647d22d2ce5b0b5e0da49e183691cb616942d7868d094619cc590d433147516962d7850b0b4a32ac1b48e5b0bea128ca538a3a8cf3363465e45a58f2e0da472d8cef137a16bc285868d09463a143c4836123120e2ca578441164227e451186710cf213f439286370c7206ac2a48541012602842ba898b05ea05f414288310fae189c2d286289d0b16bc285868d09463a1431a943328953a161b48e5b147533be2d78cef0a15396e72d802a9cdf10e42574e5b8a1616bc710c7ad1c420cca729c841066538c6110833296f3166c2f3464d8a96151c655938d025d03fe07f91408b5f142c34683690b5e4b94718864d16f138c63468e310e1602149ea864d140614145148d150c0a261402181d7139a5314720c9f30f5605f40158ea7003239d2718c68d0e6e1a445b0c9b10c9b165c2f345af8a161a341b4864d0b5e285c5218019144617bc526860317922d849dc89d3172a0da450b898b016a27e41748d1f8e1a1c149874b9581560c842cc803f272645440844b6193f2175c2f98fa1096a2d845ca89d31a3e262a70dc63d1da5366e3948862972b02ac6cd45af86d2142c28d864d0d1a180c5ca85af0bde29342c58a87162a05c4341901518421c9c2a2854725ae001c2f9804b0f7131a66e18b7e8c9b1a34326859716f231a46e1c7ad0055193634685e79a4200aa285c68d0a161ccc2f39235254619344e68dc3064631a45c187fd28c2261439992350e6a4d2470bc7971ba61edc00c8df89b871ccc32689cd246a4a8c6e1831f064a26145bc879f14522f9ca308e17003237e46e94e178e6628c26e9c9f31a3e00ac00c8a1c9b871a343ad859716f1193691a92a30d1a209c2cb8b790e661a344138597296e010ca13830d145251647d545e78a161a342f392750c9a24842f38369134a370c6e94dfba2ea04ba6f2c45d178d370e1b485e70c9a142c93a868d087e365464b8a349b1b1c2c3828707113a226c5db88890aae338c2da464d8a16179c93a868d0c9a37746e185991b1937760558321039a43526e1c3690bce282434f89a48c9b0da42f389d30a1649d44c5864d134a370c6e9c69f1411370e17683690d1a1c343858d8d0b1615d450b8cdd0fa315fc63c464d8a16179c93a868d0c9a323c21c8dbf0bce1f442854dbf8c0a04ba3e8d275270a3252326c369146a179e2f3939f0fa2126c19195050c9a541a6dbc7a3233227042ed801913691f462f3850b1a1a1e7c9cf873512ee26bc4e08019136a176c3e889b30af6292a3e8c7350d1a27049cf858d1706438c6db89b1087e3dec4ab82090fa136de2c6851b0e6a00644da85db12ee26bc34693031372229431987d51f3a3a7c22e944094974e7c4bb817d0e161c144d98e611a3e188c4d5889d176e154c52589b89a1b0ca490a802a92734e7c194893900862e2c24d8fb92925)) (q (ReplayFast.packedGroup 6 0x1c2c38389d3045e175c2f985eb1956288c66e8201110622242da810f1fea069c097928e845f0da40eb80cb045e0ffc1b489d314860da44c589f905d21c343828019261e288a09ac22f03ae128c065836d026a08b61b489d31446279c2a6898b0e163374a2689f9045a26945e48a42845b0804445883f0e1a1c14a03413586d2075c25180cb06da288c117854d131604dc38282690cfa04d42eb85f319563e8466e908f176e22749f6827505a60c1c4fc817d096a188a09ac13523c2301c0b78480826b0da40eb80cb094612141b68269026e19f409a827505b60b4c2409341045a142c392812f03520a7c14d81c30a961e240af91b28a171cac80a85448903034c809829d825e02942a2427586d2075c06584a3090a0db413481370cfa04d413a82c502de37a40698f3284eb09a409b867d0196075c25182d704ea0a7209ac26912e6301c16d82d7026a0c1c4fc436d8bd64cc2117c54d06d2075c4c584a30196121409b80b1016a274c134867d180e0b6c16b830713f209d4117829d02d604d492b8f64853b121414e8725025e06a414f829b038632ac3c4854b0d7e13a424091310de90a76395863f0c7a0294048413582d6257c0988135025e01641b6422f86d2075c11742958c761b4213ac36903ae128c0658137045a08be1df8a42845b121447b826904ea0aa4056822d00ba08fc9e78ab90e5618fc117422d80b617cc8aa822c84eb0a747d085f3233a152a065c1d706d21c34383923501961ca409781c704ea0a54153928905520d2416e89f9224e0d844f390a907a509d61b49235015a14dc07d8ef31475032e1b481d7026e48d43528a090d4e269413a898b006e3c6c3868705192e032c4e98a1705da02d428580930fa5142e5d685450a8e0cd427384390cda21e213ac36903ae04dc91a86a70c6602ac21780d9063a449c13a89a513f2274c3838729025e071c6658361052a428c85589e6852b11042a584eb01f50366055829501b110be0558c9706160a5683b812e83af04dc25186a30d521aac0eb8295085e32445f1442f9bd210bc28d92410e564e1422e8e37086e4e52217c1f90eb21e5c6f4842f0b5e1d5c640854f13f510be5fc802a852b075c125cdc30eb107e69208afd025d075e09b874f107a0c94186831f026e1aac35486a30a161c2c20081d70e6626144e68a0303f251842828e4083f31ccc50189f3133e261428d876a83af04dc18f84010d460c9435586a90a1628bc4c689fb134e282c0eb851b0c9d075e09b86a9063e0c3419284010d461c2ca3081d70a3a17120ebc325131a04dc3548a0b0d461aac4d3831f13f628bc285864e826f142c09b81d703f2092c14a87550eb6209c84d879705ba0c7c192842f12e226344128be728b61802412c9a713f628bc505864f8a0a312445e88250e06193c88049718f2e1ccc4c2899f13e61d5c5f38a030ed7312428288bd10ae1c0c3b5812c8eaf1ccc4e689851c2e5182217c51d0a3651842178601a8c226344ea80b51a3e28922d7c51b28c214743cb870b21b610be39989851c2e273214ac24b03f2075c09b842f052a1ca4097941b0a62065c1534295826e075c0fc824b052a10be186831f079b100467d842e852b04dc2cb859b0086092c0fc81d70eae1e5c14a83cd0032328444c842f8b1a51842cd85970e1617143998df9130a374c4e642958496075c0fc81370eae1e5c9208de9190200ac2c694610b36165c2ba870b003232842e28733277d092e0fc81370c6616bc12582950e563204a0e93850872529433a82990a9244f4566802a852b14bc6ca424b826e07e431985af03ae128c3ad82750e5204bca0d8d95032e110429b83490552092c8d486f684eb1cac9c2829514cd07e60eb81f904ea00641e6c02b026d09d65128735136907e60eb92a30c661a14251813703ae07e49518633296a10e43ba81e3033e1b4419941f983ae04dc0fc80c125464e7c3198aa704ea1cd42ed8977079a146c2c687231f4610bc4d589b125e639ec4d743cd936615ec5258d0d135d07e60eb92a3026e4e7c0fc8bb70c66128c1e68aa70e6a26cc4bb82011356504c68c41f983ae4a8c3198137094622743008a6912e20f345b08dbf0b7619d40fc910d0f2e2a9c39a85db136241344d94b61894604dc0eb92a30c6652d42dd812f15ce0cca4b8c1d7254604dc300889d10a62d844b88a690e6a26c42ed8633296a10e43cf904d1366146c64a90ed12a125c60eb92a30c6604dc300885316c252d42148971018226fc5bc898d26aa100474c89fa96f3075c09b8a691416141428582f9006e16140784b61a546077c553939f0e6a343474f4b298f6200aa4b8c9a70e6a2642300c13703ae2f1495143cd8c66146c2c68de51f61075e09b860103ae0f344b88a4727aa370c3ab82dd197a31741efc3df1509291e5bf808517061ecc197497196f204da3e2c77b23462a52126c789049a32aa2f3c9b50e6e28721e6c1371b8620f2141c98113de31844ff41d7879a180409b94b71652075c920950500863eaa0ebc13718d204dc30094b7079a291c0eb8b29050626dc4d78e6112ee264432f8b6083af075c8b6804285071cdc59489f30f5652dc4c2899f0bce165c5018c49104a215c880828302590f366fd851b0a3a180409b87c50b3625c484283cd05ba4f5462e8cbd939a1cdc4d54c5d8e1a1c1462e8737136a) (ReplayFast.packedGroup 6 0xac3d68b4704fa4e7c3e9863526ba04bc4728227005e409c368404f8ed600ac3d68a2506ea09f43cb877513960b7c2a18983009e283c2ca949f133a202447488ef105a1f5488b806d07b6024c06081770b2a527c28d80ff1e2e3524a43804508724ef4137404f809e06b23e9c6a3143d06b63b5802b0f5a28942a18983273e05544ce404f835a23a4416854313061dd44e582590ed600ac3d68a250e6a246c2f185e5273e2674654804e835b150c4c1877513960b7c3b5802b0f5a28941ba87350f2e246c3b98b4f1baa178c9cf899d009e2eba04cd325025d013e3e587f104b20b7c1ba8735105a20e488b804f013206b400182b68a871dd44e5876b00561eb4512879701b605f43e98a0f1f8a1cf42a147d380561dac3d68a250eea272c16f83750e6a1e5c28d858d0fa61f5c40488e9105a445c02780930356151441985d726062802404c58d06ea1cd43b98d671512175c31a86d31a5e24344b186cb034a03823e9c2df06ea1cd447688310ee6241488b47758fa610e450f86330d461dd23e9c76b00561eb45128797143e1a8c74894b70da6260c5378a888ed700ac1998a1f0c6a1a8c255c4ab0f19037e3c780df0d9115863518ca1161e18cc5c58b6f199e158420a94b4895712ac3c7475387724cd239bc26b17a1193e3278a3a8de3006499c83571bde4e02327ca350f5e18463c6878f076a5014300c4f709f244c22e2c63329b219ca2d7c329242916962fd89828acf271c4bf89ff285227b2218c40b09922ba4218454f832e09ca29bc7b31ce514c64ea8735135514be7d78f9e8a5b29843db44f1931a1cd44bb448f9c3e0e72139c273187d0f7e05292e920250da621f849d094213c48778fe3214d032e1b4833307be032c247850b94521ccc51b448f86d2032c2518635005e1b22242d1950f1613ea240c071005510be2cd832501b10f7e1b4842f07be10966e18ef487bf0f7c0658424885f0ccc1b4442594521cdc4dc43df86d20f7c01543ffa05a18421efce2106d3032c1b48a34879b1ebc6538b8f0bea2aca0e5c6b31ed6255c5c781ca874b02ac655877f06d90c66097854885d336bc09742938c0e50d2125c51b1ecd08be31b80bf28f908b602d902e826f18d47f440cb86d204dc0658a3a83af159c6ab40cb86d204dc06592e50c6649cc25186e30d9104de06581370d461aac95181d7045a15d43a6858d0b364f541ef85e7066617ec1178f09278e1cdc7fc422f819604dc351822d0e9a4a8c1998f09059a00aa116c0cb026e1a8c951824b019604dc35184a32546075c3a7822d0e4e1ca435586a9045e0cbc1498d531e123dd454a933b074908be39492a30632479c13883331aa6350c58b8159226d08b609b86a301964a8c3a781d70d561aa4116867d066618ec6a98f0915723ccca3a8d430352088c8118a49227108b609b86a301964a8c3a781d70d561aa4197822d0a3e08bc3c18787181e152c0ac8a9506650a4e4dd8737145508be09792a320460cca116c72b245a18f44a580a103f3435c2f9854483af04dc35180cb1ca64a8a065c1370946032c0eb822d0d461aa43a9874d0d5616340fc822f052600ac9c287530d461aac6f4874d12a21a2c8df878d08b63db2149cde90e563544297852d0a62202415282a7236e23dc0158293155a1bc2149c4ed1c5e1e32117c22d026e1a8c35581d7019616340fc874d107a0f32116c0cb026e128c116851b0cf608bc3939385178e38dc91a853d086e3e8461a422f845a0da428d8292845b032c09b84a3045e121411687250e5204bc29882e90cfa37641d6c1bf25c50ba61b48a1703ae262c4e980b5045a147451180cb026e1c34382859f04021ab444589a5107e501a116c1d70196128c116853d07ba1cac9c28ed30b3d08b61b4822d04d20a4e55c8a3a845b075c0658137045a1ab42cf422d894608bc242813705261afc1b48a1703ae262c4e980b5045e032c2ba8137091e152462085d7195608b43bf8a23092209ac63b82a507d227e2149c369142e075c4c589d3016a128c1178485019615d409b93b719ee1afc24785490b4a09ac116422f826e48d40eb80cb0d4a167a0ebc0cb026e0da4383859b0156163c2cc8a171412075c52092350c6648a411789f905261ca4097851d0a5e071c5118e5501f60aa482386d306c24d9c44d42938196166c2c7859903ae0da409b92350d4e269421789d30c6608bc4fc82930156152421c914a852748d431983691482282466e8a170bae14b47f588a519021f5403689e6845f0da405584a3083e0c7486a866b1641075e09b80cb0b361664251848503ae1afc055822f05261ca41359385075a152420a8fa126f644c41b686f48527218c395422f8196166c14941d78946121405585f319563e841ff413584d24d4a065c1370946075c0658485026a02ac17490c30be632ac7d0822f17e20ffe35f836d86423f82117c2e903ae08ba174c13703ae032c2518485026a02ac3928729025e218c8be8cab0a961afc21d8fa100ba0aa4a1c81990da104d60eb813706d204d450b851b0cf615bc174826924190ba609b81d706d204d450b851b0cf6128c06584851bc2075c1b48135142e146c5438b1502e22f5c117c2930e5504d60eb854d1bae153406581d7026e0da409a826b072208bc33e8a4304eb0efc2128c16845f032c09a839104d615341b481d71316))) (q (q (ReplayFast.packedGroup 6 0x14d400240c58a3607e406287890a8215145a5843709b6028436781a50e55031628d81f91cee32ac1de877f049e179c29f80a108b20034062848302e642f42b8445988b235aa2f3c3270a363c5c58e85e7082a29d446045e7a77a003471d856c83f318d43208643014207e443941098bce0c9c01f822f152a18741de86170c8202849de81088c3b45547d28b4a8c2f0ef49d886171e2e042421993bc8c2f028422789188bcf21047d692851cee1e5c00285351ed618d4371843f0bea19dc47a90e68a6b4b14972422f815208ba250c39b00621e2223ec8410d1a128430185ef064e37b42cc847c894318d4371944b0ce211045a586cb1e4e08ec655447d807e1a3473b8841149a0fd423e84a1206e127c21d8455001a2bdc0c181dd10ba46c46da447d8a6a11f422a900722ca196a29ac4d90c761b448d386888a4b193404987310e4a14d433b87830f1206ac3cb83610a0f44d43a141338be632ac2f5918902663fd21decec919550e5e17d81b716a23e9a003c579000d0a2e3928544845f0c9c71a406b862a02fc16b40078e7e375c52a857501d6001c0358dcf17e208ba142c03f06423b2c9ac422f9c9e284a061ca191422286c8b492be80d7272412c82e500d6284403b87a5155101ae39880eb087e151c6f8809316e2429c359899b0f4a3b0c4678adf01862b5480440078f4a01ac4cd822f13de0c0439f8a551bae03ac1428dcf0e623b0c4678adf000e293c48b8575072e151c6f885410126141c50880c3077a3d8c655938d0142005431b8677035623d41238c2b0516277412b835c872f1e94035899b045e27bc180873f14aa375c07582851b9e1cc476188cf15be300452789170aea10a421f8a151422141c29281b71282439450c865913ba32ac315910a850b15d48618fc301b22fc40558fe51dee25242a3815d038610ec02e422f8e7e03ac6eb8a550aea08bc6e783970156453c8db422f845e284400387a500d6293c4cd80eb14aa15d417d81b71f4e233c6008adf050a175c2a28541012610a46a3428593361e9417d8fa7119e285456f81b701d60a1421991e71572284a142c27d0e5e03ac2a38df101260a2c142871b27120d8466883b11ef235dc50c9333002a020a117c73f1bae0c4400387a500d6266c0758a550aea10fc72b8f0301b2151c6f88dcf01261cc417d8ec3119e2b7c06183bd1ec632ac9c680a1045e005433b88dd03564e2414543bd887e28540348635045a19dc62181d081873bcc50a40078f4a01ac527899b0e7e375c2ba80c3000e0c440c1810b1bc600d46e7873105f62b3c761400781d629542ba80071cae284a003c9ef0e7e375c06187a500d6293c4cd80eb122e29542ba8a110a0e0ef46e790c31f862fc41e48de31fca151c9cb92f1210e1dfc00343bda252233c56f80eb0a4a250450c8a1513ba09c41de854522f632aa283d12911aa2e8c4678adf18021cbc180873f1bae036c52a846b012602ac6e781b706e20a2c142871f06e629fc36b8d1080d7295403586ad142501ae035873f1bae29542ba8507043901ae39f8dd714aa15d4054806b02ae439210ec21d0019141e39f8dd714aa00fc18a857527be030c2e88a1287db030c1f6421d807e0c54283805d166e10cc10e81db017e4bda10ec21b04820872283c43b0a0e12820face511d6a18340b3810a80d70c546da404f944207d44ce861713e200ac3d5806b144a1eb40278a1d1dea3c246a989b50bce03041b081b705e6251a30bc02b144201ac7d68a2480d72884015806b0f6207d44ce804f143a39cc4c18601136a0be483d8ffb0181180603787b119422fe47fd85970d761e3c1dd86011ed901ae3cf81f5133a27c403589830c4a07d44ce89f10eea013c50e86d510aa341462a8a010f3e1c0c28184fd0fa61c5c39988531156194c2148fcf136a21445838bb700d601043b38b470e321c3c510873f1236349440484990ef211142eb86170c3a154c8468a0e80d72094429877513e2013c50e86d50f3e209445b870318aa2804035861f0fa61da41eb48258ece1f4c5a3871713e2013c50e86d50e661dd40fa899d11563f3c32a89b5035609ac1928a5e80d727c40278a1d0daa23a403589b5064a250c50f47d383ea26740278a1d13e250844da8a210ece1f4c69380ab064a166c02287fd17e2124c7f382a71292152c47b819d15e51f4e0fa899d009e2874a1089b514421b543cf87330eea1cfc48d89830fa61c0c62a85031a4a20941b280c110122d5c4584825a8ba1dc2404c26b1c321ccc1b0837706f21f9442f8d5f03560a8c1548f61015a029443a919b1aed1f4e5ab88be8eeb07d402792b48b8f1ccc36a85c68ed742346978f9f23ca33c498a452fa11a14bc69746f7865a1ff2137c51b0b1a42346f885f683eb287c01584891441013e3b5804f165227c2027c73f009e26d40fa8a010d5e50c413780411a4a10fc78c449da94a19c4250849d17861bda24ec671094212743728f4c8a8718cc50f426f809e26d40fa9505140107d650f804f136a10bc4c1858508d6010c28283cf0c661a8c80f899d006e06b617f8b10809f1dac01587ad009e2d1c75081c1035a07d20e0c6350d62122401786730ce2070421c84af1e6507d64c1804f1d4218d413e876b00561eb45128797133a01040fa914110a62154500828f10da3414282858518bd06b60278ea10ed6) (ReplayFast.packedGroup 6 0x1dcc4758d050aa23f7c4e74551938a264c4e3869f18aa0ccc3698550917f166c69089d6917b24342a28541014202a422086391dad20ae4e789c70d221b544e290970ece22fc02780190a3a1edc4698979117a264c46389ab10562a2245ec505189222f438148d3a12e34545f18993284226aa45fc5050daa27143b385db22d223ac47683331a0a1f5c9139303208e264c4bc8f07065a122493748bb938a25e40be80191396176c98589cd22d223b43eb89cf056241bc6ff89c8911f29044ea8b2b131921e61348ab890bb18ec64048558882294240ed36d11a510d621a899c8f9b360c8eb428f85d61cc412c88cf15be0a2446c87d5119a2a6483e939b1b961f9403a8f468413161c9ce8583130e20c450241d19fde2074831415593ea05544c38e210032287c51b85db03a105564fa8019143e10bc9cf89b91342388451b875f0bb605520e8c019146e0a3c2ba857b0b0a284c5028e970a361d6c7a4843f1db63d648538df1045a17dc31c90ff293208240e88f04851f05f414786230c524c0c2fc83ff09fa3a0c502858d0a362bb48018f59214e18e4977428f8032287c3af889d1136227c147886d160e34143e689b9146618d4017914528aa28144d0850518bd20f62fd921690671e9436b850304bd20c67228b350a4d20be2c59222904f52242a2854709ce17dc0a88ac8818b146ca338fa28177110428d8019005e18d406280ba904b299ca4647c9a96622ea04fc63f0c7a027c3e442d185a20452411c9b31422266ca1089ee901325d462589968fff05544d047d396b200aa3d0d169145119e633c8a108f07122419947798d56164422b917901751dd68f683328edf1e54015476ba4b2117c29391f10ae51da655c879524b2149a231ca7508c63ac2399c45319e91a4e0a9818c81e303c4522465b824a0d62068c51b196215bc0b880d08cb3165c802461b96e2429a2ced3f92159047625e86cc81e328dc078811d0c360e9c2ce8a3d0c3b006431d86850d06115422888932641047630e87b113f6186c0788019009e263408e8be7143254142cb89a7104e275410091131115047607882b1131a286408e85d7147a18ec0788597137e186c00c804f0d0a1a0c2228ae113aa208c0f083330c9b04bc55c411d931a28642bd8019058218743d8811d13f6193430d80f10c462b5c44e915f051e269c0209141145e4acc8f787a08c9b28dc3cb861d9cf203c230dc0f10d5228da17cc19703c909be1df932481a30344a078698835b0ccc00c858d0a361dac116941f035a139c26e80810a8e07c63648e1f0c8202920d6c333003209bc86b91e481e328dc50580f1035a07c451e82f90bae28dc07881ad145e006431d848929d2479484682c083e3263400c804f0f6228f40f888870c350be651b82f91479186e3c7878d07724a5c4ea820114310be607881ad131a282c00c804f03e2221c44f93f70f622d647fd8a19059a528a0f8c489134e00dc5178691174607c430092e713f507c64d389bf23de0be40f840f181e201c44fd40f181e228da28fc51f1c7e190432180a08a3f479400c826f211a016c26e94e281e31eac1e78a0b0a0a3454078859b134e01145178b751a4e26fc8f78a3d0c76479430d87030da632cc365861d211a147a30ec63b003213742fb8b051be21a2c0cf812e8a3f18ec2a0854b025e147c054819f0446017434584ad08c1186e17987ff116d111e83081e2835b28dc078c61b134e282c34f8505035a26fc35186330c3a28643428577296a10a4223898d006e0be407844478d4618cc30e861b035a1a145058a190aee006402785110582269c34f8505137e24bc03887fd296e27ec20082dd13aa4a3439e86730da6315456e8ef9116e22f4223908f051e1f5c05b81ef02823aac77f461d835a26fc35186330c362dfc2c6851b0f623e744fd844508ba3ec4060836314c2269c505869f131a16145a241ad8d4618cc30d89a7141632844fd8505085e263401b85850359186e4478a3688b7005c22d91d4893309b488143ff829a0fbe2fc806f005505360a688e909320ffc72c804f0bf245a473a861b07dd05361ff8e59093217e4199814d0c3711f41ebc6350d462dbc6678da921221b2449886d1105e08a46ef81e28577330c4ff414d87fe396462d849903f2013c3af879f1cea1ccca1086d50d26398415d876f11d623bc68287d50e06186c1eb83d9029a0b9c83742bb893207e41ff804f0ebe316c73a94211cc220e43cf87670bae403c15d85c705ba0b9c17f906f0b4a324405587fd1a4e166c35d84930a950aee1ff849903f2396462d836106ca0534060906f04d61cf47f382bb0b49127621f85970939126624c847c8c2f053c0b445e78c6a00bc339414d86c20d9469480c1077e305c0a68ba889330ffc72c848907dd0ffe1ff876700321eda0fcc1f9133511f60fc8a1287ff33ec2fc878d1cb10fbe50a81f98bf604260158019009d041e18e8e8081ef3eb451c40c5a1221b22002c51b1cee3eb4420858f0f8a03dc0fc80051956442c0628f2e81ef39dc28d858f0f8a3eb4420810923720e2c65585eb077a089407b84af01424ef41ab83ef07d2041a07bc58f0a3610cc227864108b23c5c9d883ff01ee1262084c58f02123eb44f540059cee146c3e287971f5a21043c485410a8a46e41b083e307e62d2c049847d018a31cc2208b7d250a)) (q (ReplayFast.packedGroup 6 0x8be6f58717043a0b740278a231ad229b436e8a1c843b013c51189b505ee0bec17282fd133a260c4e589f1136a22dc10e86ad143d08762cc822f043a060c1f648b7809e272c4f88a230e5a280450f801b13be114c4678b8c911f1a6c46548318762373450f47cd8d6607343e690f91c1920ae0278a2301b215d42cc87410d422802410c069143d204e00387468f23013c511872f0d1e1e64966891b2242277c17580770f220dd44da826b0e5e1a3c3cc92cd119a2a64175807710263ffc668481380ee1cbc347879905d64b343c8837706f20dd41b088cd1532233c60082ad079e1b5415a871f04c6195426a8819035607ac6654791919a2a644678b070daa3ffc3b846898d6618d469d45bf8c2e0d5a290c04f1446160c29044bf809e288c34e84bf13391486500804f1446001c2c38831130513be0278a2327de013c51182f70e6229ac3a18a1d143e1a6c0348a00897f013c5118521209111d63e38812857b2804012898284ab09dc9cc40698d4a18cc613843f0da62d043c88fa3214e15d42cb8599058e323c12a82bd0dc601a477984bf09de4be44108475288248ac4b44475a1a611d225fc723058d0af63c882bd09de510215ec2c7087e323c12a86a50c66309c25f913d10420af42df44ef858e1a9421f8b4108a213bc0fd8688857b1ce415e45bf8f221caa23ad20724e6175c2f689110b7e223a163c6a50c661e448538599008210fc25f8b41184e13bc1638b8f1956152497c819b0e550b1e35286330f22429c2cc804109de10fc5a08c27105611d40e388b71fd202b42a4908702a20a940488685058e078a277c791087e1a943198c271c963b4c2779164916f1a9421f8b41038e1e4425f8633184e44f4a34854923423b4c052482b8d4a10fc25f882b16811e4621f84bf0d4a2d0496f8791105745dc7e645a58a3a143c0758745119a2ed42a98559016a16923f7c74518fe35623c8c43f025e071c5a042558c72095234fc12f0a82151421d92f900b912763198f6f1bba348a08bd0ff0ced03964e8809513a6045c4c980e50b32163c24e89c7139241bc34f89d51f5a2714354881511ae29ec5e089cd1bba26aa354c9c70032272c354889d116e1a7c4ea8fad138a272404a89d31ab2273c222863b0d0606d434681dd025e413462a8ab90bae1b4c3c0d3170f111aa600c89c9138e272c04a89d3176e2fbc6ac89cf14f611143a489cc8d3f00644e389cb012a15444e940e581ca273a2a8c72d0a63176c65c449d812a274c3d4940d1f5a2712072c979022e264c00c89cb0aea02544e9863b093a0ac435689c90d0607cc342844508a21e5c0ee8d59102a235c07289ab09574e1413d449d92f2045c4c98019139602544e989c70b3e47b43cb849d0d4e273453d88cf11b22c1c3ea916913aa3eb44e28d170c29127631d801927c61a0c342845f03ba00349908ad10452016c8488930865739bc55d41178656273400c89cb0aea02544e9869d022e1b4c37189d50e5a1e643a08405919e2c1c6bd41178032272c19589cd022e271c04a89d30d3a18d40f585750f4a1414202858f12f2392466f88d516ca3b442148dab03562cc2202c09513a61e944e3869d03d600644e589c9080a2edc40a889d11ae41343a08c9924a2175ca318b1f13a9101600c89c9139602544e98d59139e11142238e22822f02544e9869d03d615d42cc858b1c9241bc3d2874b119e23345838bb5080a045c4e74405812a274c36986e313aa41c46bd432b83d602544e9832b1f5a27144a98fa911b21f54202859912d625e2202c09503d6191c35f89cf003218ec6ec889315dd0cae04a89d30032272c2ba89d5212e085e2ed88a883e718ec2554095812a273a0f6cb830a3616340408547053e23fa04ac217138e0cac4c98095138a07cc0f689790a36312442b896a842f07b404a832b0d5207cc65f8be7065d07ce19581ed03e6275c04a840513aa1eb473c849d0fdd02564eb8095077633820f9c9d7012a4c2c3cb91be812b02543cb930b0f3e27544eb800d0f021e3427b84f92262274204ac217012a20ac73c4095842e271c29885510656264c0f68d09135607cc4e68cd301821a7c4bc8037120e1614282809510e21f5c76884790852111445d906f1d7627442ed863b0f22013a45dc58d0a364f5c2b7482b8f62275a0f9c9c70a6214140f689790b0a18cc351832b1326342434f80370d0a52d421481f308f515464ea87b31cee2742298c2170a621a8c65089d68a63085c19589d10c02275a10bc49d080a275419581ed042e1fbc4e8942513ad085e354821706651276351832b080a38c44ea4405865607b42e78041132625e43b384050d4618cc24e89c7006e16142828b10880b1d9c0f689cd105622ec747432b939e1e0c4eb41ed83da26ac29889c500e2275a0f6c1ed080a273a0f6c1ed06561d3c2cd85508a6307b4195874f0b3614c42a8d059139d14c60f6832b0e9e166c2988b7b139d14c64c989cd0aa214c44ea432b8b360cac3ad45518aa207b2298d097284107b6739930b0b3607b44d5901b13261d6416e8755117e27544e786a3139a32f40db89d11e1214c245fc9cf212e166c0f689ab2036264c73989c50eaa1a8ca1089cc8aa31eb44eb4531938a26ac4e18d31233d0cae606832d13260c944d5832b138a22fc4ea9097284227344e583750a62166c3aa87970bb6) (q (ReplayFast.packedGroup 6 0x111425f8ae71966277c36982bf144a1eec396807f1a6a0fa41f185a51fca26d215fca270632146c0d0878d0f2e090425f8ae712be32cc22281171396013c51180771f5a0afc4579023152a1df41e285a502ca1c0225fca270c86005c27a90912642118449a84dd033e01a4342800f090e152a120ca27022e272c321804f144601dc0da868303ba065c0cf868d133a1b2c36882ef09be1d2c4668a99056a34e412c89df136a09041a443198c862ae48e381a5263e2e7a15fc04f14460bac17882ef05ca27c44c1899d136a0e6c0df81068343013c5118583000e2a1c500400f8126190c0278a23143a1cbc00b8077022e272c12089df04c206843ca878f0bf230cc3cb819f22de1a2c3429297001e111472184610d1a283c0038d1302ce1ab424385c1133a23341cb8bb5136a1f0c2ad41a18c86005c0d0826d986605cc0cf916f001d068612089df022e272c049804f14461e343cb81a113e24fcc2778b9f136a02ac55c8983161a03aa0d0c78d0f2e045c4e5824113be0984049804f1446287439787af144a412403f86d50e86068446680ab04da2a644c18ab9158203aa120c643002e013c511932515ce089c1da926509ea30cc36589f10f1a06d40ee87bb133a473c54a80a91305075e9928a20822f013c120831913be09c41df84bf220a045c4c18311238220c44ad8e4309ee078409780bf192a18f434b91ad084d045e15f8a250f4e178c2f2831913be12fc08b89b504e20efc882899d009e15a403f8a2304824a5c003891b01b6232c50e8c9503ae04ba465cbdf119e2b7c5838051036e1f846dd902124311e9e0278a230632277c13883bf097e44144ce869d022e26d41209297000e0afc512856900fe2f7c46b87d7119e2c1c39685f918ea28041638a1d036e427225fc04f057e0c644ef83bf19110c66120833906320afc512804f1446090494b80070ad201fc5ef88cf08a626d413488cb0c7e355c0f082c3a2de3ad208bc269057e28941dc9105022d0afe16182410f4e0afc25f89df04e20b6c72181b524261a2c3ec863d010d12fe15f87a7009e288c3d48241252e13bc4da8269254212fa15fc8d1057e078446548d183c21e9c0278a230f52090494b8007141e17e403b88d1136a2f0427788cd13be2ed413882d50162390c2ab850f0cfa2ae470580870fb123460f081df04d204bc3958c971bd11e9e12083bf06331e2c1668a20858724044f84241809e288c18c81df133a090403f8301144a320c4f842418632077c4ce8ddf13be013c51188d1190627c43d384ef0d3a26d4134824111aa23645d187d50f2a07bc16181ab187a2a02468c31903be26740278a23144a1cb42b488d1119e0f243a148d1944a0c640f08ddf13be114c4da8269119704bc25fcab914410c666ef89df009e288c3d2831913e2320c0308a2524e626d403f8453119e12fc3a143199bbe277c0278a230f4a13bc4da8795232a288431d878d036a4f9c342845509ea32cc36886e30efa245498d86be8483013c51187a514d6090418c48c790021d0a3c8c791139522fe4668a9922b922ee64a8a1e863328040278a230d3629ac3a58743143a1cb466c8a248543428c2208677038e0a8418c476d87220c2461686e914411a7e097876d0d3d22de097876d053922be0278a230e5e1cc450e90b51369218e38880a08c2f185c1af4831862209c4457482b844a2c2c00684ad210223421e3c453078d1f0e0558fc48a9f283c4e5804f144601dc4c18fc519e63742226c04f144601dc1da8d3913bd09060348a1c845f024c5fe416387622dac85d81691521045e1838269079e01fc3b3804f144639342b481171306218c20f9471207e03646d881c710621d745a383610b3204bc220906b1c05045e0278a2300fe15a44ce811714021a8401b872d0b0e058c0d587c282c7013c5118307255a024c1178bfc822f013c511807f0ad21cb42c38745119e2c1c183826902c60a8c53692ad247a0d8421d8d2b0da6045c4a74163809e288c03f85690e5a161c3a288cf160e036c183816306260d848db8385182610ec2eb85491ef6153c097416390560a8406d830704d2393405282410eba11348ef8162889b11345e74241886604bc06d81d3048228843208163089a35aa0b1c30704d20edc1fd818702c643ea117c0b11846289a10ec12f172e0a7203fc21d009e288c03f899d060a0c0417789cb045e218e4f88983015651c4952882b832e0184513422f809e288c03f899d060227c418289830ad2087416e872d045e0d848db8385105602ac22088cf20ee2c1c0978c4f182520c64ce83c9809e1a74511422f843a013c511807f133a0bbc4e58269060a4d4c4c1407f809e15a410e8a23045e28041e489cb05e2260c6ee807f14391b760d58fc90a9101fe53d88d51a0a01fa1e4c22f140208740278a230e5a2e3434d88d51a0a2a7450e89210d4e287a117c04f144608741f68983060627c417889cb04d2012c26288a7143a161c117846b0ad21cb43b3891b0792277c82492370daa22a446785e518022c1c64987710fca0d8442f931b0356357a1f6cded050b16641428b948793087416e826b07da260c2cc886307910fb616e804f14460c0c17889f11062272a117c21d05ba013c5118deb045e001c2c38b3f130508be3b390d31bd608740278a23045e27c43dd82eb0606272c4c18cfd1299) (ReplayFast.packedGroup 6 0xf263218bfe84cb013c511805113e20bdc39887a917823c3c3a28743141e260c2c183c91402267404b8a1e807b0c2c1348fa115a64d8a007ca2704ca003c4da803d13be09ac2a1403d83fa272c2158a2500fe00f450e800f136a013c511805113e21ea41b2854f130602ac27f847f17bd153e3d485871d262fa45ef454383fa00f445d8a1c8a43162c7ac44ff809e288c2ba85831eb2280225fc72526fe1104499446d8c7218cc6c180bf06161672215c03d143a150c00789b5007a287421589df08da3e8437683a306c2013c511805113e21ea425f89830b0e0c0c0be9069009e288c02889f10f521d2c34692ae897f003c4da803d143a10ac4ef846d10aa3e82236c46d270a1ed44c18461133a07346b88b8f03ad11b60278a2300a227c43d4846d13061cec4ce83010d3a12fc3a5937f0ab512fe0278a2308da260c39d899d00a227c41808077119a2a649a98d391395121e4b29195018e181c334446d88c226740e693cd1441118602889f1009e473c511442b801e26d401e8a1d07330e44333432b91b21f5430a4265822e287a01ec03d143d098e055929a807b07f401e8a25144e01444f881170f2107f6230812e807b013c5118647001e26d4824872f00a227c43d48077007a18ac5b38a1f1442272c42e82eb259a41e44ef403d809e288c323800f136a4124397805113e200f417583010606272c4ce89830a42098c56d83e2807b013c5118647001e26d4824805113e21ea47d488cf11b230043ea803d139609a45b381fd0612098c4c1817d04ca419c1514265809e288c3239049035606740e4926b144232ac2148e191f25098ea3880ab035607249358cab188d07f6134805113e2013c511899d239e260ca3880ab0616480a0ddc3911796305c0dd88f720a237bc80041bb8eda4a0201ec00f0656095c131826104ca00f44ef40f580a227c40278a23012602ac4c18587121100f64da8391055a013c511805113e23ea446c87d511ae2fec4678c010c8e412439787a9123607f463386530356459c8288ccb012602ac0f589830376161c0be80f5102e206c3de87df085600f20fec1fd143d0cae0278a2300ee014455589f0801f289c50f800f009e288c02889f105ee045c4e5825910023ea20fec6d3144218ec55c910b0d960d2c657400f801e28940fe8a1d0dc62882120c78906c23bea0feca2704fa01444f8804f14461ea427789df001e289450f8117143a28840fbc63319661b2c11391d509ea424449a89671b51075e31b93fe82e73c243bd817283431e240b9cc1d044a32aa007c05113e2013c51187a9001e160c23685e50bc6013c511805113e21ea417b858317be0dd4513891b143e045c14789ca801f2884007805113e20dd40278a230f5213bc4ef82f70e6228040b988cf160e2b7c54486d30342237c50e41a1865620a20b9c04f144601444f887a91782121c507868d14e6287a028c1fd136a1704512804f0ad2288c03f8a1f00a206845ef88cf08a6277c4378a2680a3013c2e08a250ad201fc50f81fd136a0f3c511891b0bf209040b6817300a2289c08b86091396283c0038bdf119e233446b8453176a1f5c4ef81d7133a1a740d98a2111e647540f184451f9a3044500814116be13fc73441d79442287c02886a703fa26d42e08a25009e15a4511807f0482289c304800717be233c22989df119a2ed454c8a0f022e059c0b9816d0bf201dc47991d5174211142a9854f0a1e0c9c2dd8da9168246440fb4051944e28742e08a25009e15a43c28487119e07f44da8051036e07ac22989df119a2ed412085f9144601dc3048a0f000e075c90c84451e3901460fe89b50b82289402785690f0a121c467845313be235c3eb88cd176a2a6446a8d05160e300450e82410bf201fc50f8a230e6201dc48d899d0036272c12c8a270c12283c00380510daa0e6425f871721a2194c0d884d10a260ada25fc6d504b21cc44548d330bc60d843f28da510be12bc54e84071abe06c425f4785809e41245114241944e4a5c02785c1144a15a403f8a1f144607f44da80070c1618345ef811709f2233c46a84531a0a277c1da8241143a41240eb8a2118422a74500424189f2287c8ea82411441075e50f83b5022e075c0f181b514411bc631d81df1b820edc7949104847f0e2c3d783b5109a1e1465585f30bea08fc37847018f5e42522adc04f1446160c0038579105e28020fec1fd143d11361358828801f003c09742bd870a09ac15482a50636074a0fec5c1144a156c0278a2300fe1c0415e8bdf119a2a644e58a2703fa113415cd2970f2907f6510800f025e2ae4135938504ae18ec2e08a250ab6013c511807f0e020af45ef88cd1532272c03b8b3d226206d434184b1236e0ae47e2810703fa2542380ca1f022e289a2e0ca271f5a28822adc04f0f4a288a25fc72d041634cc2f28233056d0af60278a230b06161c15e4487809e288c396807f0e85061e134830712ca2dac1fd80cf030d11860078a20826717d409943e3809e288c3d280bd0e8228044109048878b2a543be8e46857f28044c1826d8a36225a007c00f143d09066bb88f302da088e0a78012801f190c00b8a2704821e543c78c33033e088c0da868522de4a5c25f84610b7a4a7c6598487001e152c3bd941e8483190c00b826d144e045c4e5804f144601dc0d0878d0f2e0c64394851b0482)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c84619933f079607020a6c347044e2a8c1d7834725c22ac41138643002e053c0a69473005630cc0e0d49b005e07041eb4347868e38641a786410da20d1c25b844da52a00aa1a3c3af025e053c0a68051009a12bca46840d0c760d1c363835d099e03c40158dc9097a13dc8ed844c899f0f2c0154347825e103431d948d095e0ebc0a7814d00a2013401583c1001a0f2c07883470f2e1e2c226c5db00a203c43af8095089a024c97780a1099e2bb44d789b31cc2328c6db8976889b0144078875f025e025404880b1089a48bc4dc8a9f13e911361498e3e868f0534028802b079603c43af83c1001a04bc206863b0c56523425783af029e013404a93db0f1a48bc279834706ba0894361844d0bae136c04880b101ae166c439875508521a342008d3d13e62a7c4db44db8bae03c4028875f012a024c20089b9099f35944fa444d80a203c43af812f09ae4dcc06b80910bb6024c97c805d09da10a429e875508021a3469e94c124f2470c4db434780560f2c1e084af075e04bc0a7804d068e1b34a39908725f2135c06b809087971eb478443af876a00aa1cbc12f050e035c2cd930d09ad0a1e2c69106829f053c392812f25c20e3c43a414f84d6386479c8c81089a48740a78287044a0d1c12e4287a65e1b3489990a2829f1b1c99790a309ba136c2a4414d809a006428e83b31e720f2c60a928b0bd2456c8c8822506ba1c9c9e8404d99f609c401583bf050e0c5c9a682d5029a1f640b48057029e01320a6c051072e03c40158ffb08020efc1388287062e0b549a6812f297245b470c81c1099e021c05f92ef029a305c1b084ff0a8a15d428585db0ebe0ebc3b944ff86c201443af85d702ba17dc27385470aea0ebc2858772875f23b43eb8848850f00ac1df933509fe04bc143802b077e3fec138822d0a8605741d78fb5175205a40f28ab90fb1150e1df82711796305c0a8816905b6079455c822a89ff0a1c0158ffb04e204cc11684ff075e305c6f7815100250ebe0ae83ae89ff00ac1df82711f6a13bc5d4428780560ccc137802b04e20ccc70c8287077e3fec0978f3309ae2ae441494112912209c69785490b2e435c0f28dc904e913be0cf86171b01135e097859b2539076612a94752976076212ac64304a9135626e8df2899f146c1388e191e720332247cb07111211fe2ed8d7b0e16032c2d84461a14630b2216c271157110ae7fd802a87d74cd401543e38c821b0c08f835c872f00ac143c7ad190d0996398874483fb03044f341f7985e3cac95b41efa1fe0afa0ddc02b148504662dc86190b6d045e655869e80ff218c8724051801e289a027c2f72075003e0078a1e804f133c31187e1028a0dcc144400f9236013c511805113e21ea400787070e2e1c6c01389b505ee01fc13288cf15be045c50e84ef0eca06ec4ce880d10f628843478c010232128c65986d307d6194a0ddc1b71a220e5c14381431f29046602889f1009e288c3d48027136a13bc03f800f0eca288408b8a1d0d1e0bdc13288cf18022b7c1b888d90faa1c5c383891b023206ec5008b130fc23e5426a842d09ad06ee31d8027136a09944668bb500a227c40278a230f5213bc4ef800f0e3201dc3568c2114e61a0c1e08a0f000e11147ec87948233009c4da826511b21f540278a2300a227c417b87a91236140c58987e0822f01444f8804f14461ea401389b509de277c03f8a2514421b8c50f811703ed03d61b0918907b613140bd87e0804f01fc512800f0e0e013c511805113e21ea40fe842b0bae4dfc01380ab0a76260c2c38303191a1d142fc88d717f603d405881190ada3f140dd848e8233009c03f8a25085632ac0078119147e413c1128b98804f289c51081fd004e277c1358ab9143d009e03f8a25085617cc7d08cab001e1c1c02889f1009e288c23f8a0f000e0f8c4668a99004e260c2309419133a4fb44e54027809e288c02889f10856003c383807f144a0f8c46a8ba326fe412465585f31f4228740fe836d133a0c0401384290a8e166450091d30ca207ba013c07f144a01444f8842b195617cc7d0836d133a013c5118301001e1c1c1f188d90faa233454c88cf18024dfc8248a1d0e2e1ea403b90e90ca606ac36b94710552272c9c28c59016e101c825802688ff07f40278a2308fe160c2c38a01112e260a23fc04f144601fc512842b26fe41242f98fa1143a003c38b870700a227c43d4807707c6233446b8a990fae11fc4c1901d0b1e3a1c21490e9035651c415489cb270a331c058895318b111fe03f8a25085617cc7d08cab0bae003c383805113e2013c5118c8d260611842fc8a01133a162c0e48d75055110ae0fe807f144a003c383804f144601444f887a908fe283c8c789830b0e0c0c0be874511b21f5427f8549057e10a42158af489ff02b40fe807f144a28848aa921d052e386223fc1fd00fe28940078707009e288c02889f10f5215e423f80ab015a260c181874511ae2fec07a8df7091e0e448aa8a3f0cce06ea247c269091e361223fc04f144615e40fe807f144a003c2a48429057e10ac565937b1b0a136c860442b943a003c38b8707009e288c36983e320922b1215fc54912761104337937a80ff287c0078e2b0c7601fc4da8deb03fa320203fc05113e20dd4007807f009e288c3d482bf0e0e2ec43a242bf801e1d9c869804f1446160c2c382bf000d) (ReplayFast.packedGroup 6 0x2c5a0aec0ab0b360c943fe8d27009a1bfc2498fe5054e44642a540d18ad61b7c2b7406d82ba01b402680c101e2088406889ff13de0ffc1a687a306ca26042c282831136229458387d526e22474508849b133503461a986ab0d46034428d924081a300ac11083530d560114693835301a21d3c3ba40d186a61aac28d858d0d4619ec06843538a360ccc31d88fd15710d4602680c110a6214441c888918b23ae42d84221a9ce2f9ca7380f100da013406089ef1302251473c806905ba0c343db8757043f0064625800e82bb0574199409f8e4e027a0aecdc3043d01b667d804d069a1534060805106660d4404a835309361a8c163822101e210042b38563113a22945db87d5040201b40ae4353866601341a9879703820f921a9c333084a0d4404a8333009a03040288763069a153407885db005612240e085cf0eae346c40488e911de2edc3ea820100db01b44be435186660d342a6826915fa19321a6cc911dc50d1e94b8f8e859309a44a483df2159087e02681c1005507c619981c1a3da4f720adc47d0177268450289870f56197c0e04081940a446c4d089f5009a030439f81bb02aa1aec514808110a621444168b07087a4dc4a4a80f1130e50fc6454081809a030474c8625137252544c3402f80322d6428d858d005e021410f852f045a02ec0a9941f02b614fc2fb808109ba07c20f6c6410d9102ee2c686b1017607b210fc085273e147a017c04d0a36163410f8635005e02ec4b18df10a8e19dc0cd8b9d1182038210fc58d0a361aec6908b830a3e054c19793c1243906660cc8792842b165c35783688383055451441a18c6636820c6c2591d1905ce4f7820112f905764ba82011335055e82b802a82a7163428d82870a8e110c20a9394829b188431185050c1d013602683328297296c197910c823b1a8c31d8ccf1b52224c0a540e98e4e0f8a06bc9f31422411c50140d5844a0d5c1ad8727095e0b24550841d01d1013608e9325025e053411280d70e4e12bc026858d01aa053c02e8df1082a0a34015414f89d62b1a06ac6c914fa12c46f8805c809b053406b8355069612bc1358727023a4c940a78225025e0134215815d0d9229f455b84b1083a12dc252805d001a37c42cb859b01aa06840b9860b02ea055c0a9854882e70144078875f008601343c787970ea21d34129821f1c16208c6de89f482bb053406b8355069612bc393811d264a053c097804d02ba00340e08415042a4cd40b98a950c1615240c6815301aa05d210ac0d7095e070420a814d02ba0034215835504d61c9c08e9325029e0894097804d068e15242a085970b36119c06a91370d2605d402c860b0f1e122410a86fa868f035c25781c1082a05340ae800d06aa09ac393811d264a053c112812f009a13ac092805d0b2e166c0ab846701aa05d4305878f0912507c10ac74d1d5107060a686c501ae12bc3938bc71c6e10cc26791e4831b166c388415d823a057427c876e82bb053436280d7095e1c9c08e9325029e2f1c71b8433086e05743b391e482bb03c499a860b253104962a08df309d611da06bc11d264a05340a78225025e013470c8f33105218ec363812506b2057426b80d7053a15042a2869f21ae1384977852f08ca06346e48ffb068e182c0e0418d823a4c94799863b009a057470c84d7029a089406b869f0a5e1194097854525de4be4414854121ae138409286c7029e4cd4420860b031a070627d81750019035e08e83eb023a4c9470c8125025e035c048921d085636e206bc58d023a4c940268e1902ba135c06b81710edd057608e812506b24c940978e19029a08940ae805d0382085404882871d6a1dba10ac14d023a4c940a78051044a32ac078875f024a0d642eb83611e6618ec0978e19009a085404a434787e20fdc3ac41c1823a4c940a6814f00a2089465580f10ebe04941ac815d00ba175c1b08f330c7604bc70c804d012a019c0e08215812648740508db91ff61e7c4dc898f04b222ca0e0c12f072e0242092c14d009a04749928f330c764eac363862b025e20a470c814f00a2089404a811f01060d34092805d04ba003414388db245e085465584e709c603c495183ff0a8e1d7c2ba85970b36010c23281c0842b04749928f330c7601340978e1901060534112811f00ba0a1c9178829069a097446d8125001a4eac36386c30c56053c028809509ae0a2c3c485490aea165c07892a309c20ffc02184650ebe070627d860b1ff61e3c3a88253042a208c9e385110fd63bf20a7c225076646bc8ad800d09ee3fcc67383552211053608e9325029a053c3938aa5095d053e70c812b06bd053608e9325029a053c70c808306bd053e0a7814d023a4c94097872704d612bc36884170a82166c89b8f2d270d053e0a6811d183207040a78a950bed053e9928c1d0d96428c8c491910e4e19040418db8829b053c0a681c189d61374366414d823a053c60c814c829f0474992812f0a8a15242cb920529fd053608e9325025e053420690e719e217dc2a4414d823a0174992812f0e4e18d48bd85f703810476026814d06a20d4c70c814f025e04ac0418f33023e20a41d781c1068e0f2c54a85f3267e04721a3c14d06a6053c09783511c32020c79988290382047c095844d0bee12b489986cc83830a2c2a4859729fd053e1d7814d06a63ce428e83511c32190c8cd86cb009a)) (q (ReplayFast.packedGroup 6 0x212062c02f010226cc06b804d010a34c439f81bb00321974057cd1513710216015808101ae00bc02680c10032003c3b18085015e01a4351814b0f2e1eb4078930507fe176c0d086d3091e214444d81d5209a07c44d940af810a0134060802f0102035c04a80af135e265c4f982e120f603c44fb87ad176502be042802f0102035c04a94810f5603144db8153015d0316017804d0182035c3d5809529020d8c1e98085009a030404080d710a2114c057c0f10f5a2ecc1994085805e013406089b913ea268488d8e9902aa29e2040c08113ea02143558783015d021604089f5005e26bc06b8095009a03044cb82e10056006404280f10802334c19989f31d7a18ec08e8682810b00ac04089f50f5a47b44fb40818b1a0314065808501021eaca4f822c810b03fc065851b0b1a031406b802f161e1a8c31987971f3a11740d6805103e203c40428a4716a622f4022853f195617d43bd8ee726c907c602680c10bb633aa0d6c01917aa1eda07fc0cb005e26e435180ff27ca0cca07fc02f0d4603fc06b93c70b1a146c2968b0e81ff031401789b101ae025402680851fb602bc07889770032003c98285db1cf5032e06b802f009a030407f89b9019602143558fdb01e24a8c0579373043e25da065c02f136e125406b80952902054c078873f0195054e02680c1005e1d8498285c681ff0314017804d01ae34c404a80c106c60b7c0d681530102267c07f8fc1012607c207fc04d01821cfc41688e926e203fa0f8c51b0b1a031406b802f009a38fc14385470886005c8ff8f3282a71eac06b809505be013406083630a361634062802f1a621cfc04280f125461d84229885119f22c4c0dd8019001e176c5998d6511d2238c00f8093105a2c8c143854702a62fd42218d150226101c7468a28835b03140f58081009a030439f87ab1d32214422980ff81e2032e0dd942506650316017804d01ae34c404a80c10056031406582b113ea520407f833b0f5626e45149483134103fe01780cb00560ac44fa804d0182006400787630f5a03c44dc85db0ffd032e02680c500564bec200802f01e24c1400c800f166623bc3ea86b50ef21bdc92240c5809a03040158019001e1d8c06b8095005e1c1438580cb01fe0214a4e86b501e24a8c27893730bb603141a88e9281ff00ac2c880d7005e06b45c18d21065e03fc95141ad805600bc357855d2545049602880190375035e06b802b024a4a5c8bf91fd15d90496015802f009a03044dc89f5223605541b181f1130e05f417a812522da06b45024125824a4c8a0f8c0d70a3607c4110422d805e26e402680c1248a214c428882d08a603c4042804101024504a7b41ad81ae11ac28d82210b1a021487181ac8443165423141f181ae52dc237848b1999035e06b8221005e26e488d81f0844345b468a8043044107c602680d722da00bc0f88043041a08844fa847d1fa6491c4524221862e1aac44c41f1a036345423e8a13140a14142bb802b009a030400c800f0f5a056e7ab80f081af00bc02680c101ae056c745879713ea00ac3d680f1137226840aa82f320f628a20adc0d713ea035c01789b901ae00ac4d0804101ae056c10a8987009a03041b1802f04420496435885281af00ac017804d0182006400780d7074e39e416394010f2e1eb407893050bb6376c47787d5025a049449e89ae824b0134060802f1bb623bc3ea9305024a264448e8976824b00bc02680c11bb623bc3ea8e7c81af01340608019001e1d8c017822d0d46049474587970f5a03c42ed8ddb104623b43eb904d01ae27b44d8942113310496116804d024a1ca4097867d04e61d3c0f84125845a1a8c00c804d066618ec55c8319059a38e43d6874d08e60492106c06d041a2602116cdfb045a0cca036c57700d908b600c804d0c762ae418c86830f9238e2110c7ab123908362c289fe82bb0064007406d8af625fa017c06d005e28ca05dcf1313e500be0ae806d005e541402080bb042a0834186822105921c941398197033e4ab462b80ad15590836036802f02ba541402080bb042a109402680c101e21d841ff802b0032003c2ed840114261444106889111d216c40658d1a841b013469640bb805e146c10680bb044300bc106950500da5042106c5970d5e3b6a05dc15d005e165c05d8121a70a35d422786df160102ee01785970a36387c45b8e19243a109405d8cfb045902ee026911504b900be2128401005e04840ae802b041a03c41ff806d017627d2106c0f10032003c2ed83ff009a03043b0806d06464e443ac8575044100be090806d0b1a2ee4017802a82431edc3cb80f102ba01b402680c10032003c090830d005e159c50985631a5a2272090c06d041a04842c6823c82431d6c09086bb039206fc09782970a8e151423984e7283e4b0214bc2990739048600c804d024218d40e3866d286604bc26a8540847b0064007879702ba01b42ba874d047a048431a81c70ce24c6413d423d81e20ffc2ed804d01821d84110420d81e2006400785db0f2e0134060876102ba01b410685750b1a1d341ff85e70443142c68d88ed0fae0532106c019009a083411082a30e4e1ca49c28cf102490886056804d24f60a5c1d58e19213e08f455180a4841b435415382ab0e5208820aec04d064a00ac69387fd0b3602ac2178b910f5a0574022820d14c60aac0978221a4f6) (ReplayFast.packedGroup 6 0x434a08ec011012a2d1c86980510ebe377c4ea8a41076a27ec175811b145e1c6c387878d153600443cb80510ebe29ac520411b812a031431a86c9168e434c08d83c1001a13d4028875f023a377c06091d5146d027604e80908237025408d90d2823b02548698b47018a18d494b86c909ee18341e0811b81fe0254869811d252e046a08ec09521a621bc5a3411b80220254028875f143229045a390d3018a18d436580c10d9220ac5b189bf01ae275417283b50e0e13dc003860d126a052c3a288cd176a08044c6811b069619dc33888f5040e120a08dc6351b4a0d8456a8cc081af0ed415682711bbe321c5e98dad1ff903160608095168e434c06b8ef30dca03141c4886f023609c494b935b1796369408f882b0c1a13e45e3411b8022025486980510ebe035c2258b47018a21bc9148ef301821c1c00889d514824a5c8ea8a19000e111427c8d590c1a205408d88d716c61d1417289be818b0254028875f01ae112c08e80c4824b3ef48ea411d8022290434d80691415031604a90d3168e03c400880510ebe290489389d5018a27ea078c3bf01fd035e00886d3012a01443af8a41168e434c63780d7077e377c643879701fe004404a90d3168e01443af8a410e2e1c3c0b18937061e4a5c05880071c5a032a06bc011012a01443af8a4118de28bc3698b4713aa03c408e800d01ae052c09282e505e226fc20f898c824b004404a80510ebe290438381251025052e0089228824b004438b8707119e3004329809500a21d7c5208a9711ae1f5c4668bb5153228644978b4721a61c6c387886f0582001c0b68d590a2613445b189bf036206e443e8141056d047604a8b4721a60426568800c81e30254028875f13aa03c486982b90da6035c008809500a21d7c50c8067148231bc0608b4721a6001c914923711aa23346828bb51ab2111451b863b10de1a0c8e286ad18a6282a06bc011012a01443af89d5148231bc06b40ff80223222078c011012a01443af8a4118de2d1c86983b501af27ec89380c4819700445208a19000e423a062c71b0e1e1c1c1758a9b2599030604a8b4715ce434c99283b501824b8420080510ebe0f2426f90a3137e0d844fd826f13aa1c3c47840c180220254028875f168e434c13789d514824c941da89fb05d62b9c00b82270c864c8427a83c90e361c3c38384010182112c3a490cf134d030604a949b23350256008827e810b18ec51b4071802228ea037c0110a36151c15282a9083606740e493bd019a0cd2036ce8709ce098c02f901d21464462017c01128c627e2015c59906d1004639f8011005e11ac015806d066606ec3d8806f20ae1584300406d821200440628071145201b4509802f0f3e176c462916880e301b45098511002200ac01785770a0a025423580cb0c8e10bc0388085130e522c4d080f10f3e176c826889d113621b44448ed1086216c204ac3ef0021021601580110f6602061cd937f0f0d01c63588938809b45bc006402b8022394c015879f01e100ae042801102ae020416e802f0022141402685371686035c684802b0ea60042026c06d012a00bc2358011009a030439f80f107fe06ec00c800f00e2176c106811c810301b404a802f009a030439f80810aea03fc07883ff0376006400785050bb604767a98dda81ff394c00840d78aea00bc0368011132207e42828e53009a0304078802b1eaa00642ed800e81030204036899b132200bc0fc8505086a00bc2bb804d0182056c0088841134502060088e5301ae01b401780cb009a030439f80f119a61b544d983ff03760064007848f0bb6020206bc06d012a004402680c1136e28ac42080f108a600ac441801900e2125c33c40afa52e2e6a04ac0111652004404286a3005e11ac5bf8b27012a356c2b0878c812b021400886a326aa2dfc5878575221a0b745938095009a34c467d80af01ae021400886a326aa2dfc88682dd164e02540268fdc81af004402680c1106e114c062ce5301e102be4d98e6119461f444bb408599f6004472980f10f3e03c403680510bb600bc02680c11372284c229808191364132036c081005500be017806d005600443d88e79142602065ac801080db004401787d313fd00be017802b21160042017c01109020254008802f00da394c2cb80110082025439e804d018215340788081042a00ac00c800f17f2176c3cf8ddb11d22edc10089868103004402680c1058e39e44a287970f620c7c955406d812a00bc39e804d018209844cc806d12fe02d41768cfb00a215fc847402f80220ca432c806d12fe02d401789b102121cf48478883160e00ac00883290cb2415c2d79089140645a445680f0805f00bc1008108805f222c41f8cb4802302bc04089ef010a25f42bd80d7012a02d401793730e7a26bc39f81bb0032003c008908e810b00ac042832d015e031432c89ec818b00640578085018a1eb476e89f4818b020405789ef0aee141462d802f135e013406080f1080251ac7aa40af810a020406280af1a2a284a057c0c50102013406080d70e7e06ec00c87ab001e02bc1b18095010a032c4c08dcb02fa214442b81f708a61f5c07887ad250e08344ff936b0505031606b8095015e0b7c02680c1018a20e446140c5805e013406080d7015e0d8c69880cb230502be05780c481970134060873f0ec60492057c0d7012a00bca01802f015e))) (q (q (ReplayFast.packedGroup 6 0x1276353849c8a6b1cd429a458d80b63b520a9c3c902a50afe85a82be88db18dc23645898b4217da009c5a1002500562d080148987168426144c18b42130225ec5a1097904c62d0813080a3174c02845878b9a0142095c12b00a116162f480508b0317b4028412382460142094c12900a115fe2e580508af717ac02844b98972014225dc4bb00a112ce25980508a5314a402845238a46014228ec51d00a115e639a8767010a36622bbc73506ea15be3b380850ee515a63b3808519a1055638f8154851f1ea4147411b8f3e046a2b3c72d1a89158e3938c3486a30d449e44561863252121fac46f16590fce1f983f48abb1d7c7c8455b88de46122abcb5d1f75019684c80648a9f446c922412d873a04b22a1c79f1a35059e396816682431bfc090449d924212721fec77b07f909d613882748a6f1ea46ce420b8e5a082a29ac75f268d14be44a829686e30bdc1b8452d86224f62290c6352455147e23294448a174f8410a44ff88ca4c9a148c79f05210276293809c891f1d7c24742bfa6fe0afa279c6a1222113c694b876880d7479c03544ef8d3616221e8c72d07a1136e204887c89af04bc43944d5a95a0882267c0211031069e02d81a688db4e1423644b58a9a20ba22cc64108b112c6319927689371ab49dc44978a363e8a24ac2711c51124e1848dc489171ebca3b44898e4e4c62241c31b1b8d100618a84008903146c290447d86421f3223bc227105511be6a7821488cf2d2416442778be63e92099c277026511962c0822088c71b9c2f8444da04604ba225c63312b1039e07382c8887b4b7414b4435981608f2218c7cf04b904ee09d8214885f31bc14b442ba75a07f2212d1dd0441106e9d7823c882f4fd4038440d99d20a0a11cc90b042903f69a18070817b4a9c0dd40639a0601c200cc23905bd003e72e83ff05ba018c17b82fd0e6225f44fa81df073a03f44f680bd119a2ed420089ef13fa00640078d59088a06d44fb4401818e103207ec03f2065018e99480fd136239741ff82dd13721ce435680631ab903f620b89b301fa39741ff8401258a1c8c9d14417935e0c0c4bb8e5d07fe0b7406393a3081b077c7bb91ba8803160c2a68e61137210044668b8c8803153472e807707fe0b745da84010aa6155c22280b105b2402c8dd44019946006499440fd9cba0ffc0ef93a2813b4ef404e4011802203f21ffc0110ba90fde0088cd487e3004429a43ef802233721f5c0110c9d0f8e00892d487bf004498943d78022184202ac01100a90f2e0088c388767004478d43af80222b0a1d5c0111e5d0e9e00885ee873b004425a439780222f921c4c0110c050da600893e686cb0044a02435f80224d121aac01125950d4e00892b886a30044918434d802229721a5c01124690cee0088cca866f0044939433580224892199c01124710cc60088e22865f0044925432d802225b2194c01121e50c960088f3e86470044704431f8022373a18cc0111c250c5e0088dd6861b00446ec42ed80220cd2170c011066d0b7e00889a48593004449542c7802227e2160c0110f710ade0088330853300444e9429780222902143c0110f750a0e0088a0884ff00442cf425d8022285a11ec011137908b6008898a8447004435e4221802228d210fc0110d6d08560088a2c840f004435f420380221ae20ffc011149907e631d90f083eb176c4df41f18022375c1f6924a83ab04bc052829d2126151a0d6c011224e28dc2ed934a834329ec4e341718a36387c00c830904d23864066921d01220b54152816b0c9105a63e4868282cf2c1c00c800f260a0f420b1d2970a4e3c943ca415b8a8a15242c58c0e81bf4f6c06f406d80da463a0abc00728a627ba0aac62d0c5e0ada08ec0111a46274c53289f88237316c5d38e6281e3004400c800f142e144466e8085148239542d840c5807e07d2060c08f0f2e321a047ca3d002209c400c83bf01820314277895b05ba023c9349235010a01c407880110032003c67f86030bb6082a060c011011e48d40608271077e0b6c0a5807105aa0b740ef86030e86233c58392690032003c6bd8a3c818309c41df82db0032030413883bf02aa0b6a069c8cd176a397a062c7d901a616fa060c19f018237bc1af408f877e09c406282db023a36045e58c171b3e066408d81e50c661cac33b8419011d046e06283bf0235055608d81e4823b031413883bf05aa321c1f980fe82370c3c07f40c5877e09c400c80c50c2e0d5a062c0c5077e09c400c80d38fb208ac02b8168818b377c1388019077e13bc4ad8171252e034c18880fe81830d5c111835e810b02145428802814310a489d4095895e196a042c011023a02548698b47018a021432086cb252e1b2427b860d02ce0f0411284b100ba1074028875f0182037c51b8683036a02846d283890f750286138834b03c6080c0ff83fb01fd021604a80510ebe03140428cb3146d021604a90d3168e031408e8085095e0554028875f252e28642fc80c10e321b1c27b860d1d6a0f040b38157023623345da8a37002229040288d59088a1a0c0da80a113aa2f4c3dd40a1802229041568dd103c6263410182050142040a08dc011023a0254869879700a21d7c5209297000e046c3838c6f0e81055e3c790d282ab0d7c36683c10e11021604a80510ebe03140608b47010a054e365882b0d91047604a811d0f2a) (ReplayFast.packedGroup 6 0x285422584d30bf6268c50383010661072e1df89e5077227dc4938071035e001c1ce815d14561cbc34786d90dae28543a085110bf6233c46a88cd11122e8c5da8c5106fe1f8c05887db180e268c18091cf066223e20d7d195252e1daa0d4c07d00e2000c13480df00fa1b4c0d7863f03c24b6416982e90f122b2c14d8bed035106be06f86d3000601f4653826923c204bc395809f0293268c4fb91cf1311051e1bf898081bf01f400180df0f1e46543c684f92426051a06fc0df07720a1a045c27301160b5a04fc63f0c7a09a418580bf2376027a06fc07d0572037c319926881bf000c03e80df03c2051e934812f192d03d6297898c81bf09a439592a10f2901f600186d3196618ec05c8c87077e054c5df807c817318ec3658cb304d2057439584f1084602e48ca8881097a2af495040b98c7632cc13494d304f501f6143836918464a5c7fe4003937203b44d7823d00ee240c0ae87a9001e01f406f89b1075210d44db80b90d1a1ab43a18991119e235446688d711b230045838d0517462ed43eb87d522d226fc0e581f51366001c288908f1ab211144dd863b036a335c7f781af00ea000c203862d0a26223432987630da626b40a98447055a479c1df835906c203d448e87f480eb35643d4807528ca1c0c55f8f9480eb356403b908f0f52140c22488650f821f8c03a807b02f617740a38148846b224c0f186cb0da2005c37484f7097907d64dc80df136202e41d480ed047a003c4d787a90d1a1d0c4668a990d5a01f403b84570a0226ac9e38593190a157a0e5c9b901be26c405c83a901da08f400789af0f521a343a188cd15321ab403e80770bf2398422b850113564f1c2c98c850ae102e64dc80df136202e40fa8e60817326e406f89b1075203b411e800f135e1ea40ae80b9135608d44d980070e8a233446b8bb50fae3564100844512ee0b4401f8599093e13f40e5862085a326e406f841b136108d64dc80df136207d653989ba817310d44db89b901be26c41d480ed047a003c4d787a90172233c3a29129063e2d544c840b99372037c03e80ed047a003c4d7815d111202e40e5c1f5137626e406f89b1075203b411e800f135e057431d8a7303961a0c4d988cd088a343a05cc2ad13620ea411e87a900ee32344bb82351366001c2888745119a235c5da87d7211e3564310883d02f611fc0018411081e02e43f385b30fee1d8c168447f8a221124432886710ee1fe405c807b0b66131c253423588ae318c11a44359372037c03489b0883718744dd43a980d20fc206fc9bb047a160c23580ed001e26bc3d4869b0e96235c3eb80df050e0ea473089610da626e431d80ed0a36258c3c085d719de4c221d4c0ed01be0a1c11e89af001e0cc62c187a90d361d2c27785d711b21f5446a8d05033f1bf462a40df847a160c07689af0f52003c34d874b11aa34144dc863b0f1a406406f407d81da08f40ae807d137e0a1c0cf89b118da15420cfc0ed047a003c0ae807d03ea26fc2b489b7050e26e435281f3137501f60cf89b901da26bc11e800f0e1a072c46789bb0c7623345da88890e42095c38d807712060574395896301d604bc0038e61211e35640c7807d088a311490985b91a62043c1e48ab125c1067e0cf8435136e26e407689af047a003c38681cb137618ec46c87d5119a2ed446a8d0504ae1ea403b890302ba160c395896301d604bc730908f031e3abc03e81438f7a050a0cfc9b9137618ec12b88290dc63584364806912c604bc0b48f85033e1a9c19841cb847a1ea43a28743171a3b0c18f84351362072c4c84143a096050a1bfc07718f5050e7ca8c54827f160c2828b5f0b4618a2077c6710cee1acc47a40ed81de0c7c11e859b01da2e344d8826d083503be11e859b01da2e344d887a50e8226e4034843481db167c11e80ed0836160c13689b081db16744df823d0f4a233c583815d0b3635ec36d808503ea1dcc11b88d70fae0f3c48180ef01da16842fc859d137e166c4678b07047a1e9464e886f135903be2d085f90b3a26fc042859b119e2c1c11e87a502ba07d43b983611af61b4c4dd847f136e18d42cf88d70fae2fec1d489ab05e20dfc64e8143027e26b431480ef076a35dc28280b10a4e26c49b08c2686ff05742ce81f5047a1e944df88cf160e166c6bd86db010a1dcc4668a99075226ac1e78077120634e41bf45a191ae1f5c0ae859d03ea08f43d289bf119e2c1c2cd8d7b0db602143b98237119a2a645f783a913560f3c03b89031a9a188c1bf8e6905e234e22cfc8d70fae23345da88cf160e2fbc1d489ab0b360f3c11e890302ba26cc0038e6104021e942ce8085137e07d46bd8d4d0ee608dc73343a98772166c11e859f0f4a26c41d485af086a26dc23f87410b421d0a23fc15d119e16745839169137d0ea611e87a50b360f3c481815d1366001c73085110b6e233c4668bef0b3a2c1c4448bb5010a26fc0fa85b11ab2353423f8773081e132c1bf84a70752352a2dbc23d0f4a166c3a0868d0d3a26e421a8e65132116be2cf89b11e8a26e22d0c41b05ba33340638b7305a9167e11e83b902ba16744df8d790aa116763d78e771375166e19b83cd07e110ae13e82fd0856114c4c642e78b860a6417382de813f18cc04f45978c7e45ca2cac02f24ce31c22c8c51b1bc10d4608e83508ac30e742b043f5866a0fd2090c58b0241)) (q (ReplayFast.packedGroup 6 0xb7426183ed01b6508c20b802f13e627f448789ef138a27b422b89d90d2a057405b82af119e235c93381570a2222243eb8eef18a220445af4417823a0b9c80e84d307da508c0d082eb119a275c5da86a9082d134e1f78c5b05d641ba261c3912105068617581a11399115e16389f314f627b2173c2e712a60b1a227c1e104e5101e15c8407088232ac91f43838e6219c433b868d0356141a17bc2592011021e1c18071145649a4397868f0e8223643ea86d302c60bdc1e98c6b00e2058c17b926914561cbc347874111b21f541e983d927160d849fd89e5182e0efc0998271025e37f439590e9146618f40db808713460c5416a438380e228ac36b86d9124e1f2c42583cf0e5e1a3c3a088d90faa233454c80771c02274420b83d3089e34e41c1444f84b20bdc397868f10021d02147c2f711b21f54589828e858b146c2c5827702420b147d081c9055206f694b81bc858b1bd422b41bd84ee162c28d856d0ad6113c97782c509a606f41f68fa1263639c45f542c58b16146c2b6856b089e4bbc13b87af098635d47d081c31c0e0cec16287948987162c28d856d00ae130a269c0570a364a5c2b684c384da3e6a25cc0e110b1115e02e8cab0a8a05643c444358866386a218c4dd09850b8e056844b0d4e323c220843900ba02940ee8c0284734e143f480a482031c9c32186412811025e39487e9025d0046008810107ee166404b80bd8d12129a04bc2e30376057405e82970202004404b823922d2238c42d826d01e201c42518cb3044102f61ff82e307d602f2008c01101790b9625c8c14802313e400842b98c662be2008c01107fe0b8c15c879705ca02f215cc0bd05c60a5c1ff8431076a10d411c86d502ba0ae41b2443585c608841ff80bd08620ed4171809707ee18cc353807119661e5494b816888630b8c14b80bd0862085421a83f70d4e0b8c11e81fd08a6226c0ae828302020fdc2ed904d04ba36fc677443585c60882218c2e3047a07f414b86d505061a442298ab4881b18ec1e486c9097212ec2598c15001a464404a421b8c76086a1fcc51b0b1e101c3538cab1179025e04b8100873f194c32b862f0466133a080c101048610d411e4097812e02f21b2c2970506052c1f7832f0a0a093e2ed848f1775025e1278097074e0b8c141823907fe0fac14b815d0da64af204bc01105c60ffc05e80970f5e0b9204bc2e305ba0ffc1fb824f017a040411c80970b320d9204bc23d04b20a5c0ae82e522d2238c01f83f9012e216c042815d07e2097419a80f10a22128c3f3862b12620884356912286cb00fc33080971c2a431204bc09704410b961eb822085c70b8c080424f8202093c171c2e509dd093e05e83ff07d61b4c0a582e3252e0ffc12783650f290b8e14b83ff0b3605746bd88ed0fae176c080823d05c608b41fb825d209a00ac141424f8da604041ff80bd00060b941f5810100060b9414b82e3045a0ffc2cd815d029635ec47687d7049e176c141904d04ba146c2c78a610441093e080800305ca019c2698220843712e43644101817a0a6422b840d13561cc45c688d70fae233c58385050f4a160c17e890707fe0f3c0ae8101010a27542ed8579169e35ec31486db1cd1040614c8457081a26ac3988b8d11ae1f5c08083ff0e021ebc2eb8c6d18e9040605e810107fe086c4ea87af1aa6004210dc15d053208e422b840d042f1d7c2c18216820304041b08457081a0a6411c89ab0e620ffc10f87a5171a233c583824f0716086c05780bc8437270c10d829908ae10344d58731171a235c3eb88cd176a233c44482fd07fe0f3c218906f16be275c0ae85111ab20dfc40784450b7200442519130820304044e7421b8ec6414a080c21b0472115c20682990b0600d41b0869513561cc412183f707fe1e945c68505119e23545838b65049e11ec5a584291b7e17cc2a481010a81093e0428d6d13a9086e1b0823907ee0ffc16e8ae5049e140c1cf851303ba18fc10d88db21ce0042289c3ff04720d84281838b073e08a44e8863b21cd140e22b840d053226ac398808513aa1e6436a877111d22fbc53d4457817a0a64121845709f30ffc7d6801088af057414c83f7135602144ea85db08ae08e4454826d000d13be00189c0898f166406c42fb84fa0bec00c44a780d228ca246c2fd130d11fe12e82fd130100ae3598069007e00aa22bc6b325be10fc14c80e50c361232223c0170c7a11742938426886b0b8c11641518c4e169c19f409d9d0e10e49c2851b0b1e3a1c86184e70b124bf40a881c70139108e15282a9039a0bb20fbc17d1e7a39ec0fb88570b4e47ea0b6d07502ba17d4099877f025e510422d81d7252a23d41ad801502da1e5220dc6391a6d103e31b84390ce1101e31986a728f10ea628e8d18863f04ac02840538a36162c21f8f7b174a37c49bf805300b6162201ec85500790b460cc932e855b05b409841f58b0e495402841cb8b322fca0d4c39104d6342a0b1c07d1465052603e8003252e0da494b8eb3252e1e548ca93db0da6037c641826902920c240d4877f1252258ca1a821f008633148f5849307c6058c20a864483531e2498d81c919550526641814900e105ae4c491cf1345037e94b826902ba146c70c8f3b243a033404887950ae605ac8ca83bf09ea04c402b90be80fb06a40d7800300fa037c03883c307721b4c0ae89f70396) (q (ReplayFast.packedGroup 6 0x2e4c1aa41a3947e1e24035943901d200f40d18219231e146c1ea8c0f082a164429e81a914650f5636983a7231e0c643a588d51a0a0f8c1ea8c5314090f5628d815d25b2029422384df09824fcc7d94219947e1e24035815d01d200f410c80ab07aa0d54394812f1b3645f46858207225635bc51943d58da62e4c2748c0f0dea10541b682070d0627dc50291d3134108661d3832f0e96235c3eb83d51429068e035878901d209ac20c918f0a36258c02181571726087c1f181a305da0cec703852a8347068c14f81bf193d068e8b08219034607a220cca3f0f1201ac074803d083205bc5194419874e0cbc3a588d717f6233c600826b0da60574145809306a21cbc20c8dfd227e0d5220cc3a70e96235c3eb841781d60f562fd856085a71a341d389210d0d0a2e13f82d282b71cbc51440e981d201c477a815b07221df414542a381560a8a145c1bb017208820f7c6d129a612f20adc3d501d201c413482c7037601ac0f7821504d238640ae8135045a05f43c491550da61bac37480ad05520a940ad81ab06123f0c1f782df071244ac47b81d30516190c27e896b10a622ac32b84290a961b4418684bd09ea0e5a1eac0e900e204d4134806b1c320f2c0f7c44d03dd0f2e3c49155181e02b41f14399826a4fb402082690b160a4c1a385090406401c64d853f2192191219fcfa1072242d43768441097e32dc2a4428b91ce189a13ac27517960efc6c08d9e837b09a413b89630b161bd40de828a82b7146c0ad42d387c6151420c8c0e82bf0aa415281bf05d903a60388ef500d600f416080e902be17cc226877b074a0b4c37f81ee85a7081c16782210c7605a2167ce870b1e110c162c4150519057e0558ef50496057c7d0877d05460b142a4848903dd0b163928d9b040e08840b4c169196507be55c822082bf02ac10a87890da6057c37f8599172a342c2a582df071206ac214865720ca22c20afc78922aa015c05581ef058a1ca49c2815f0a910b1605582631a16081c0e9912b002e303c2a4941b044107be0b7822081d301c477a82c102ba0a64163803d045a03a42eb8cab089a1dfc248825d03de04844b181510202072417641ef845a05f414193030317336c45241519c32487415440e980e23bd4160815d00d60a64163803d01d207f40a8818b0a36162c70f88b6831708b412e83170a220fbca26415182ba07f43b18299079608b40be8283063214140c5836107aa39ec428885710861f5c0a8418ba2aa1e2405683e3181e057e23984150a05047e5c0920917ad03a61c8826b15962c948aa86eb0dd211840c580ad05da057c1a481bf025e03a408f8d8f0a92258c219827e80df162c0378b1482130a4c08441a98a92055c2748c0f082a0174194910e82df02ac13581a904c6163489582071ade074a0abcb9307ba1522069c7870a36162c45b82c505da381a037c3dd00dd01ae9bf90b5057e07bc1cc80ad171e4dec3c48441196d00f616e80d304d200f40ab85f300d6207413982cf02de076c16980a485cf0b548fc9012859f0b74069803d00d6207413482cf1b4e0b4e70c8062859f00f4035881d01a6055c13b804305a617cc16e827304d21cac0f78347043e124c0ae83bf078605c417391eb09720b3c73640cf84e609a416a80cf001a3f1c10e80a50a7a159425442ff92fe0c0c4f642e784e6016413483ad0a9210dc0668da701224bb409842d3807a01ac4c7830313f90a762f9827f03b608720b7c16f04fe1512035c1570be6034c13482dd28e202ac09a829d04e606fc2a48437017e02445c4810303f601aa14ec1570be602ac151829c854f01dc28e80eb1eb60b5c0588e5f102a28c450688d714f50a8e21d8c3a853b055c42a80d328e209a405582dd1292067439580d302ae215413480ab05ba2524103859728e223dc02c8a33152a52aa0abc03d01a609a416e8fa1026a0a9415180ad00ba072440e403d81a60b1c01e8156848f09a4139872a807b00f411682ff05be4fe40e6943721fe02b471e8fa082af0b1c0698157053a0b7c17f822d28e202ac09a8599048e3e846558680853b055c06981bb093608820b7c2a50a9210ec7d0415781a609a416e82a705be09cc3958157013e08820abc0d303760a9c16f815d058e09a416e804302de0d1c0ab821f2892029470c807082df034c15382df065a0b7406981db04d207c465582d705a605bc809827f053909ce28d812f1b36076e0ed8272854f0b1c06981eb05fe081c1169471026a091c0e98597044107c61d093ec82af146c13482dd255a0a9412383911f420e8c655824b0a8a1524116843705fe0b7c1d68da7019a3894098809081a7034c0dd80d3054e0474173901d07da09746cd82c7073a02ac19a81f109a6508c0ae8e5f074e221c5db8d05113a13e411040d3823a0b9c1ce901d066a07c426983ed2846055c20b89fd13de115c069815c854f04741738d9b01560db465585490a0e3e8421b938501620b7415381bf0122043c1b0901d03e2134c26183ed2846097414183cb03fa0e740dd815d0ec60e9c19f82af108d141ea11811d05ce0fb46cd80ab06da32ac2a4847305ba130c7f287870f124e143cb84e9082a055c02e8d550a0744c4110436d87420db227cc28302ba41342eb8c550a921b4c70e8070855f141443887d7209a189c2eb81770a92040c2148a9282af0474173901d09a6) (ReplayFast.packedGroup 6 0xf4020815d00de09dc045802f862e00bc4e2874518fe05ca045c317176202ea037c0091f42022c02085f3067e0e441b080e9007a0c641d3874b119a2a640ae807700de146c70f821d01ca034c69c89d881a70c64014406f863201ba045c04100123e842f9833f07220d84074803d011609dc0ae8317017623345d88bb502e6274205dc8c914d61c2c50885fb0ab5022e1b089f706320e9c014406f8e9623643ea88cd176a0f4c0b989c48083068c51f400981d200f405d8009008202ac09a85990dfe0afc1548263035623dc045806f0bae32ac2fa82e90386151c55c8429086609b41c4815d000e1d2c46788cd11122ed40698a1306fe02c4048810f18521c5c3b190e913c1034e1c480070e9623545d18b25265e442c0c4921f0c5604148748035169a267a037c04101560afc05d86ff04c60e2415481ab0b3203a401e918f0f12152c00386d308521d2c03788d51f06267a020c0091dea02ec0698cab05d24dfc3bd80f904d24fb455c80410116037c395820302a208ec08f816b072e14e424f416ba1de13d4366411f89b21b3207cc00901a63bd43bd83bd0bea4dfc2f98cab017603a401e80f902de047c393938502420c5c87386c90476107415582ed184a07e20b1c97b0402277207cc00901a63bd43bd83bd0bea4dfc65580bb01d2024c29d80a50c824ec40b1910b01f204844b140f981f20aea0b1c64108a240dc873868b0d5a224a069c00901d21e248aa8f270dd202b404580d304d20aa41528e19061223dc29581630bfe27d20b1c64303de05720afc4bd0da1034e0049155015a1e243698f27017603a401e80d30a9210a4219938505522ae40d581ff00de28a2045c1a3001101be39782110cad01aea698294801302ec074806b001202ac2cc86ff07da342c0d5808b19560ba40e18dfd0a8e10a4219815f12c601bc322415f8712001c8748a2a81171bfc05582a30f12163437a4009947e01ac0ae80bb01d209f4004808b04d2058c15482a503560c241c4815f0bae32ac2f982e90e5637f41cc8317165e261486589f282bf01ac045800904d20a9418482a90f12163429586f522560674274854b061a28ca045c009147e01ac05d80e9007a034c0458cab0be606a408f93850866057c70d81ff02420c5c0ea415f85820572045c0d30f12022c2a440d38e52057c097408b887610cc37a9385023d002651f806b0176002465585f305d214fc29d80d3011628ca069c26927da1cac02083dd043d022e0ae83dd25b21cac052826b058210d2004ca3f00d602ec3c38789001206f40694009947e1e24035800903e228fc0048275011627d40b580e883e31e241348787061207c411c82470dea510c21082e709ca1212045c26907ba2d9c097801703c2022c14f91f6801328fc18b809300d60574074803d05762ed44e882ad07120022160c4c109ee50aa156ca3f017603a40358093057627440ae803d05821ab41568729270a10d434b84df09810b0604982bb176a0c5c0ae81ff00131d2c46b8bfb02e626240048a14855b0f74356872b025e0ab40ee8db285770c5c46687fb11921cbc1a842ad8a1e0c5c03b8bb513a20fd439785a4843f080c80341f983fe07563a588cd01f32a6430940bb81d200f405d85d70af632ac2f9937f01f21bac02a83a703aa02ac1b682cf040e0cbc3a588d70fae087c393816903f1087e074803d01764dfc02a83a701f217cc0ea82cf065e1d2c46b87d705d215ec2eb8ab903f328140f4d04d1425075602a80f9017632ac37583bd26fe07a413480df1c3209fc0ea41e983f200f405d831901d24dfc1d3874b11aa2e8c02180f919561bac1de82e9023e1c9c9c282ad0576087c0f48de71eba0bb415581ab12490aee9c2845d0ac50ab613f8a7d0a8d07e605d937f01f232ac37583bd05d214ec052864116ce0aec85e859082630ab4098857300ce07e207cc0bb26fe0ba42f98cab0bae03a401e82c101560db410380f91d0e163c221841527c615ac2fc85ab024e235c3eb8c75140903e605d937f00aa0b040558cab06da081c2f9850d074e0ba42fa857b0bae03a401e832f0e96233446b8bb50fae0f2c1ea80f90e4e0f1434140f9a5b202ac07c8fe487ab27dc5099047140903e639590d70c7a03e404882ad14a604c21e5c26b034e31dc8a1929507821e2c00a843109f60f162228d5914290b0605d80e9007a4dfc1d383190e96235c3eb85d71dbd0aee074803d01764dfc1d383190e96235c3eb857b0bae05342fd82bb18b50a2e1e08014823f0aa40e1811e8393111c260806709ee20d20d4d37f0be632ac099816e823f047c154416f84d60d2408fc1c907bd02ee05d91551e4e1e2405681a902de0f2c145811f0c822db20b7c0bb1e4e1e243698ef501d2463c0b78355025e0f146cd8197040e506c4d08a0523a627d20b7c0bb01d200f40d4918f02ba05bc50289f5142608662fd833082df3c9c3c48c0f082a11cc0b79130823f455405687891e4e0f2c14583e30c8210544b1811f23a106a605d81a385823bd205dc0e9007a28fc0358789074e068c134813506321d2c46b87d70352258c5c983e30ac21b4c1d38135063209a428d8dfd12c617e405d809b940e026c4fb40bb8126146c3a588d717f604d4184931b047206ac2108b2f0ae6261405d9376835303a401e806b074e0c643a588d70fae057420b82690e56))))) (q (q (q (ReplayFast.packedGroup 6 0x740758a0713ee00ce10c815c803b015400e806f008200cc1104041868e0102037c0710067015400e8109006627d4019801d00aa021c519858f0a9a3c2479c87c500fe32ac2fa85f30efe089406a806f252a116426b408780120fc40078033074e1d0c46c87d5114500ce02a801d068e007402a803300832ae42578ad108ba4a5c146858f106900ce004805500060fc4007801d19de0e9c3a188d70fae233454c856113a217e43ca929519ca4e6a00ec01d00aa03cc110803300e100760798055003a28545098033820617f455c401d806628a402a803303fe002400383f1001e1d140208717000603cc098815d119a2ed41bf80b100ee14442a9846b010e024413883bf05b63cec16a81e503d60c543a288d90faa235c3eb8bfb119e2b7c60089f5130e05ac1b8817d1066136c00e83db050243a2048c08700aa00cc0ff8009000e0fc40078745119e010438d8717119a2ed40ae8131000603cc46b87d71e1201dc2888553088a0dfc058851f0b321f1404891251ae6175c655877f02162682043ca33006701540ae80410e361c5c003807700120fc40078745119a2ed428881310aa6111400180f306fe02c446b87d7119e040c51589f70d1e05ac01989d104e20efc2e882d505c2268c2cc9124806728ac0ae851118023e242cc912513461ab40198429010e194a020c143145201540a181ff000e00241f8800f0e8a233c6008923000603cc098815d119a2ed41bf80770a22154c46b87d711122b7c235833918fa28cc02082711e76386403980770a22154c4fa8c4502d60dc42dc883322a501060ae8511111211ac020888d139e13fc05b859908262c0c04840418006057412b8259022e03942a280910081050e003807700120fc40078745119a2ed402a815d0a2204c42a98445000603cc0818a2b02ba1d144668bb506fe038c05880770a22154c467888908d631f40bb814313ed05de0ae82711a320efc6ab863d0fb201cc0878c450b71050e3a288cf15be30041b8815d11ae1f5c288807718fa1a3c4668bb506fe038c46a8d0508d62b8c360862d00e9042e0d5883d0c42089401f817709fa0934085820f093d040e0ae8103085a18ec0da8c25046904c6079805502ba17e42fd8a13142a040e55c8795095e10d425b929481e701540048003074e0cbc09882c705060fbc282822102e6050c079818b0c4d03ce038863b221632ac2168299157212bc79c825d02ee05f4116871102063e1420a86c901e61522081c63b036a0ca434181e3040a33b405881030a7a02a4584842682e7000c16e801105e60cb44ad414387de050c21680708287057412e8511042a0b2419a829902e6227444f88a5176e329468287d51cbe3abc05b814282e7057482685d720c620ec41c8d0510a6067a098c32f00aa0e9c19c8009000605741f8876700ee003c3a188cf119a235c6008adf176a1f5c098871b1d3a05cc0c489f313de27b44fb8f0106fe3abc5af8141036227d42168158831305cc00483f1001e01541d380030e86233454c80770662281c502842d20c6271a0b9c05502ba17e462d85fb13fe28540b98a1282ff1b5c62641738012003c55c863b0f2a258479c910b094a0d141a786d304a60932098c00907e2003c02a83a70e86235c3eb88cd176a233c03b832f0006057409889f313de27b462d851106fe3abc5af814118fa27d40ac842d13ed05664f7890f005e271406d80b708ea05fa098c009001e04c40ac833114050566004800f026205640b7c33114090566004805507e2003c1d38743119e23345da8131111201dc001815d02b209c42168d19077e18fc31e80730fb2043c50a85111ab20dfc63e85b901c60cc4622415980aa00241f8800f074e04c41978159000505ae0bd85dd10790566233874311ae1f5c4668bb5153205740ac89ff13923aac65c828f0bae0d8458c878882b301dc0ae8d59088a05640da8f3903c6418c35441598662281a098c00907e2003c02a80030bf20e9c6ef906f117e1d0a096cab923ce047e25d8434822f3c242eb8cab0efe16d4112810f06b9041679d88690e5503e62a484390cc643b2074c68d08361a1a05dc6872466498c2be8731136102e63198d1881233c240e587c5231501be23990d70d9d0106796804102b20e4c4428116808345549708057022d00f6464924d0d1e11ba014c26518121d2a004c0090f2e3bd499e4009807a03a40048fa107420e8c2f9833f00de02ac151918f00820e9c197874b119e3004014826928e20c2c0d58091016202e40758a1116ce1524315842924d502e61d3832f0e9623345da837f02b9024616a82d7078644ac0c481fb020500a6074803d00123e842f9833f00de0a8c1d3918f065e1d2c4668a99072201dc01489d91a722712014c03d01d200241b08fa10be60cfc014806e811705742fd833113b500a615183a7231e0cbc014406f80123e84037805502ba024413b808b068e28ca048c00900de01547d08391012227dc37480b913e90246004806f00aa0c5c7d085f3067e03a401e809101be02ec3a540df8712126c0ff40bb80120d8401e8bb08123002403783171f4217cc19f836101d200f41d3874b11b21f54048812d0e5e02ea069c0b106fd02ee540899b235625d2048c3090539022e28d826907460e4479d8e19243a1cac0668131012101be0048fa10be60cfc1c8836101d2) (ReplayFast.packedGroup 6 0x2b7c4468c2b0512146428b81b10f8e1fc403c803b06c641a2020c00b13ea00740048d310016003c03b8055000605741f881ff0e86233c46c8adf10861f54491804100fe1c6428c851701aa278a020c7170c5a278c4e7854f06c6036c589804080ff0574446876313c500ee1f8803a80f305ec03c403b83fe1d0a013c5111425002e004800f00ee007402a800302ba0fc4005891f13e627843b1825b06c6009c1a3800714221d1428885fb119e233456f888d176a30ac14481931ab23c342088630804f002402a8003001627cc00e89e106c600ec31d800f02ba0fc446089cd004e146c4b180b70112038458a83a7140601fc29b8984804f247c0038a110e8a17ec46b828f0fae17647a1400b80aa00ec004800f00ee0074001815d07e2002c1a380070e8a233c4668adf11122ed4073802713b227bc62d926704b6144403a8d5918fa223409784450c5a2ae48988a710946265c2dc85b106ce1764088402787e20d1c0038745119e2b7c31d800302ba009c2878511157204144ee8a710cc9009e1a38077000605741f880070e8a233c46a88cd18022b7c4218ba3176a039c1b880270ec6096c1b1826700e62232043c10514e101ce31687630d1e021a013c15d13ba01d46ac812f088a2ae453892a91fde2652005c05500760024007801d000605741f88d311182009c287871d0a32144428b8ab9016e03840448073121e27644f789c5162a1a3c535807f13da233c46688d712fa300456f8a990fae30c40bf813f001606e49f8400b80ee1f843de8aeb001501ce01d8009003a015446080270a1e2ae405b808901c2057428b85110a321c64698800f00060fc43478a6b119e233446c8adf10862a643ea80e700e62c5403f808b01ab0d8c6158f9703621ef43f683410b5a16a46468f8c80e701dc02cc9dd1a722722013c03b0012007402a88c11a6218ec0078077000605741f880270a36258c05b807301c2022458a83a70e86233454c807f06320164048c2b5138901663a188d90faa34c402c8763011718544bd407f9e2e207c12540598e86233c56f804f01ce210c03b8c7d111a18b48108091119e2b7c07389db00b240344b0405986e63e544b040278076002400e8055118234c40078077000605741f880070e8a119c46788cd11ae22245da87d700b202dc039802713b227bc62d92670b2a099c6ac908f18a218b4777815910ca2d7c2244027800e009a02cc009118218ec0ae812f01d63564222913100fe06d46128893046a439c3ca805927e612f2013c68f0e8a23345da88cf0c76057405b8073004e1c5c3b189dd1386022c6ac81630b3211146b98c251e1502de55c863b02ba06948e390e70da2016427a84bc804f01dc3a288cf111a18b463e868f15be013c421846702ba009c048c363010f0d044198110804f01dc3a288cf111a18b42338c7d0f8e202c8108adf009e235c3eb88cd176a22240ae89dd011617ec6ac816b08d6009c2098115023100ee004801d00aa00ec1a38a2b02ba000c04382b101f9021e00783f10e8a34c404389f70a2e14644678adf01ce23643ea89e513a20d8c5898dcb0319021e3a288cf15be039c46c87d51086361403b888d0c5a27944fb89d106c62c4c6e58041a56e044c0c6403b8012003c02a83f1000e1d144668bb5007628ac02080170c7e43b407580758c7e05746ac844518c901060978a150d1e00ec00483f1001e001c00e8055000627dc3a288cd176a05746ac84450bf614444678adf1b0a0cc450389e504b6250436089a31bfa1ab4546403b80120154001800f003a0fc40ae8d3114561a3c0038745119e2b7c07388cd176a22246c28077142a1444360862d0bf6423c4f289f713a231e405b8c5106c6063200ec00900aa007428d812f008200ec03a82c7042a0884001817304de4c9419a82990782308416f81b703a101d601d804108d60074097851b0a1e1c9402a800907e2003c00380eb0e8a233c4668c0111122a645da807504de28a402a801d01d6146c003800907e2003c3a288cd176a05746ac8009003a04bc01d80550e4a143c020846b01d6146c00383f1001e1d144678c011112233454c8bb500ea02440ff8923000605744fa89cf000e1d1446b87d7031e01dc46788cd153205ac5da908f0bf62b7c6008371088a222423580b70a3e31140438717195a0552048c13303ce0762043c599026607ac01f80870da630143c484d91c224622043c74511ae1f5c4668a99119e300403b865309a2238203ac009001e01dc113815d07e2439c137932507922b9c1ca92950da6128c97094b3021e1a342fd8d590b6616e42ec87170e36136c15a92b0807701c400e812f0a361c9402a815d00120fc4007800701d61d144668bb51ab2111401d868d03fe29dc1c4403b803a146c00480eb00aa143c09780410e4a28cc00383f1001e1d144668bb502ba35642228c6514560fc40ae8003000e003c3a288cd176a01dc84780e30bf6235c3eb88d517463414467846b031e01bc06d89d1016e021c4d189f71ab231142fd8adf180205ac1b88075007610242ec8e26810f1ab4302406f976a001c7c489d080830074097851b0e4a0104037822100fe3e14573406f803a04bc0208055074e1c94004815d07e2003c0758743119a2ed46ac844500fe27d4037815c80ff06d40ee82070d0501be2fd816e808301c4004800f00aa)) (q (ReplayFast.packedGroup 6 0x9944668b9b0bf228540ae851100dd00ee58d897e806f0c740c280a70219001601b8009000a0e6c9bf8f68806f001401b8009100a0c1c8ec839b015a28fc0808a9522aa4e0c65540379462275c01d89a905de14547d388d516ca233c600868f001200141cd80810af614743c486d31472021c4c78037147e038404886dd241d00de1d78a39135228c43478a0d040e055c2828036810f041c81f819b0a5500de01b8d7d08f1020651c8009000a0e6c0438081131d021e51889d7007626a417785151f4e23345da80050402286c075809b0242021a04dc9d7146200ec4d482ef0a2a3e9c4668bb50402286c0758005040e2a2c043ca3f0c76513a01dc005007600242bd84a1147100ee0028087007628e2043c00500120e6c040cbcd013628fa01dc9d71462263c5bb914d119a2ed41008a1b147e00241cd831b1a02025c70f84a10e5612ac2f985f508ba120c29d80d0800b020401d83ab04e2035447a800501e628fa040c03b000a1c8c51c403b947e145400889c10102001401d83aa810303bc002ca3f020a0024002851d016e0eac07b8087157100164e0873114621a3c28a8009010200140038741119a2ed450d81051ab20dfc22280b1015247041d540a98012042c07b4081947e041428a80a90756039c089851d010204b451c40818af609fc04041139382263c78788cd176a00240738a1b1ab20dfc22280b11472042e538911e820b28c434789c10e6214541a988cd1532004482e89d682071414347873104bd03e61db88fa81e71b8c00483e103ae11048f38b4b01ee2ae42268f2681df1b8c004840701ed03a60d582f681cf002437880f681c300241cd80ad0af6455206ac0090762410a05bc00907160ec446e82711aee410c23b812302562a540f640878e5218ec04340a980120ec41c58d77025e10b407b409b80120c741cd903f0156041c08080f701364e1470288f7040e382c37586cf15163e1204dc0091cee03dc1d284a08123147408f408d8d5a29ca045c4af08a23092040c51d0a82151423981f480334d7c00c407f81020022011c63b15161a0c342872b08be224c995402184d20c240c0401f8046007c0108d47120501d6233890280b31a3460d8388809f0bac4e38695139900ce31d8a56803b0b1c17a834d064a08b482082de801712cc2764009873a002c00e8033003a002400582c700aa016403a822102ba07f43b186e3047a019428d8347053233bc02740758dc60884039c06515a20f241a3812480b30074038404f86c60a0c282822d063207da01ac6a7057236fc2dd403380d2088200ec00b003a00cc03489f4806700744fa800900aa000c007801d13da160c13288cd153201dc00580330dc6019401d83471a620242019c9f7003b0024005801d087e00cc371863501de1b2a019c00b094e007600e800900aa000c0078059001600d43718055003a00240018731001e01cc019836300ca013c46787450e860c641fc868680cb18d43658cb302d23e1435381b511ea224c0eb91e70cf900ce004800f00aa007401a807300161b8c31a86cb1966000c398815d13b62e3401980eb13ba2ae41a3806523fe06942f984bd09ea4752039c00304ae34c412d84f100fd00d600e800900aa000c007803500b31cc45ec874311b21f5479089e2806b007400480550006003c03a80730016007400480550006003c02c8a0700aa0d1c00586330e56095c00480030e62003c2c18b8d0d36141446788d511b22b7c5b287d501160d8c6158289157606ac04984290ce611c423d86a7088a00d415b808d0bea14e480880d0811b092c73e408b803a2792032c8d90faa233c56f801d001201540018731001e1e241b082890126092c03240598c661cac398800704ca233c56f805921da10e455d836300ff276c01989dc80e7015400e80090006003c03980758a3604bc0758007178223345da807500b101ce0058633003a002402a8003001e1cac039834723fe281c369873100ee2e348e988cd153201fc4ca8d39132501fe3778cab171e1a9c55792970c0a3ef43c6879525f202340b291f280e718cc3778cab171e001c02c80f921da02a413f890c80b309944668a99140e01dc0198058803b002402a8003001e002c01d800b094e002c00480550006003c00e803b8c6a1b8c1e4910b025e32ac039401d946601540048003001e002c00e803b025e03ac8c685c501d204cc5e081ab0cda1e24466852506c22ed41f3807501c9007602a800b20ea1b4c3bd8b8f0dda00740979201013501ce31a86e30f120d848c484410a92024c1c1403b8c66000c39580b92882095c21c8241057205b200ec15d0172510421c845b121a152426080a9088e09fa005c00b0442002402a800300160b1c00e81fd06c6057403982dd00220bcc17a834705be0cb4116825d07de4104288832f00e218ec01d81b5108a11140828bb70aaa1ca4776407987de09740ae82df065a306c0da86ad088a0cbc6c9403b8006096c01d40738016002402a8003058e00740fe807310a23c82039c00900aa000c005801d03fa096c1638363009f210c01dc15d0ec60cf2005c00b1452002c01d89f48083096c75b81c4807701040058009001e007402a800302ba0fc40ff8743119e2b7c421892300f21d8c12d83630076013c31794f7041201ca03cc01d0016278a01dc00306c6096c03b815d07e2) (ReplayFast.packedGroup 6 0xac5ec84cd13fe17ec73340d58c8e163c05e8bd9099a281204ac15d0bb603b4008808b0296056c2ba80070b0602f428d8bd9138e1d0c0cd88cf0da62b7c07e8825291a024c07481d68083021400680ed0022052c0ad805900821d1202cc15d0bb603b404585750b0602f45ec89db06d6062a006c327010a057407683b91f8e016404a80c104e247046a080bf001a1e54320812f025902560378007012a00ac003814b02b62f640208740812b052c0ff8165119e2c1c2298079a2d2278202cc3b9018e2e147369297030637bc0ba4041919e114c4f1403f9d4a0312019c14b0116071401f803300e20e9c0ff82b10c76016419a4033807e022c0e2821500e204440ae823d0daa45a447488ab232e0b7c0e5828300820ccc019833480830ac4110403f838a05740458215022245a447488e3176e216c020868d074e0c8c0ff82b101e2128c03881f30c760414498803f0da101060458215038a044436a823d00f20b1c0c682df00e2041408886d502ba08840e091ed00820012043c4c908162ba45ee4079811601c4045816f042a08f40e2822102221b540ae916911d2021c47687d711c6216c5db88ab0bb60b2431d80d507de097407880051976128c49886d1024a131401f81b71e46357c1be8e7e807f09741eb863b02ba0b7c03c8c250d5a308414c84510c0a0eec1148201012a08b401f83f281ab0884088821502ba45a44748839068e0a6406a8283039745a44758d051539071604581ba837b176c004412d825a38ca004c009185100160028364813b001404e41b98012365a0d8c005085506b600281ac81e30014078408f800a023a060c005018103fe00280fe8197001406541a9800a526a0d1c0090acd030e00280c2833f0024489419d8012099a0cdc009041506560029118832700245ad40478012011a0c7c00523c9063600490f68317002470141898012470a0c2c0091ac905fe002842e82fb0014212417b8012150a0bbc00506d105ce002926082df00141a5416d800a49a20b5c00924f90596002923682c7001493d415b800a0cda0a5c0050295056600292b282af001481441458012358a0a1c005207104fe00488a8827700245a74133801234ca098c009151104b60028cf0824b00144aa411f80121f9a08cc005125d045e00485b4822b00242d84113800a2752088c005052d043600289fa821700144df4105800a0a1a081c005131903de0028a0a81eb001450c40f3800a28ba077c0090ee1039e0048776818b00144d340b7800a27a2045c003011628a2054c005145e0d2c09d8d7a811b0b94028408b800a000c042815d146e176c2b4407b80122c1c22987710f3a276200fc0090dc21dc41198654800700140a58005069602140ae801f00f618ec05480030d1a0e9c341808d088a001c3f78a108007001400480a9003e021403d863b02ba28bc2ed80031c06082c1b0836b24f21b4c4f0886f076a054c2fc83590aa2022c50140a9800a002400f808500f618ec0ae8a2f0bb6000c1a58389133e1d0c701820b0b92233c93c8df513c2222443784a30bf24a5c2d88511142101ee515801f810a057453588cf160e45a400f4041800a30841e080fe803f00143478a6b119e300456f801f010a000c1a580a90102010403d82b11416160c08140afa52e362203dc00514d623345da8a9902ba01dc50c8d59088a02ba020c009000a29ac4668bb511aa233c421868f02ba1b5c36c807b23da0ac41a38287141627541e78259016e1c7428b80c5008227a4070d29710dd03160d88194816f002412c858310862b7c03b8c7d0d8218b4325838102220d0a03dc00500121b4c65984a30c76057403b8a1900f614442fd8d590c96111444681b5184a09640ef86a8815300143478a6b119e300456f801f119a2ed454c80850006057403b89a723de28f431d80b71d9a031428d850113aa035467780a881ab332458a40c5800a235c3eb88cd176a286421e85fb1ab2134422284db0d0611ac10340b7800a000c51e863b23de05743698cb30d96128c03d850111261a143df820680f70014004888918021a3c03b8a19087a14442fd8d5918fa16c42dc85dd00f63e54810926d0f7902be00281b503be416c4ea40a9800a03d2053c0090db6177c105409b84360032048c6ad17ed021e1bd81b91a39021600282788103001451e407f80120df470181451f2d01be0028a36805b00145224009810a0016004800507d606ea002c087001200140168afb0da62da42eb87af079e01fc7d68cab010208c416e830700de024411f815b000e0e240ae8747119e233446b8c0111122ed43eb8ff10f4a278c50a85110bf60dfc62889d1016a399a048c00901020c1c57d8b691956092412282e907361ebc5cd92d91db2471439383dd0551021e0048005005a0c6c040c00915f62da424583fc80df002400287af0f1a4a5c002402d801200141e6802c809b1e943a2402d80120014480804d005a28ca026c0051f5a0022016c005000601bc004859b015e013401686d3194d00b617d800717c21e94040871f29820964016408185f620044e8404d80122e6c3d7815d0c763d7c11a804c80df00140378901001101be00280091f5a28cc0028009015e2e6c003806f064e02043568599018902060028009194e1b4c2cd87af074e3a543d2895c80df00440028003001202bc0038fad0f4a))) (q (q (ReplayFast.packedGroup 6 0x6c001800f011601a4006802b00ee010434d89c713b6114c41b9062808300ac0068003001e022c00d806900820e740ad80870e85010650689d712de27aa01cc3bf0081003601c801b00560dd4001800f011618cc1ce8069001a00645068a1b0afa04cc3698a3f085a2ffc097400d8006003c045801b00d200e41ce815b001a0124467872301750126001800f0116006c034802b06ea056c229807b0da601944f240398006003c045801b073a056c0348049119e00e43a1404988a6023c00c8049147d023e00d800313d606bc07f403f82ba021201cc7230d0d00ae001800f0116006c015869b00d227b2015c003001e00e401589c502b6000c1ce88c68057000c1ce800f02b61d0c46784530056276201cc00304b2271412d89d9001e00ae001808b003227f200dc22100de000c01f83ff0116006c4dc839d02b60dd44e78259011e1a345ec869d087e26842538039017a00ac31a85750596100a047ca39137200fc00d837500060ffc0ae8089873a176c0c5408782ce233a039c00300b304149ed403f807e0882020c00301fd00fe0378a39000626e4007808b00320e740ad89e308a6233c3a282090081006e00189f48033000c1ce808f003209bc097400380360044001823d011201cc3198059007e021c1f7811102ba176c0a58283065e001428286d300e23d5465981fd02a6035a043c07300d20222039c0890006052c00d80110222085436a805902ba176c8b488e911c623b4455885b0fae00fc12e800501e241340488111042a1b5411e82df0712021c766403f80360d1c00840298772441200dc00300e2025438980590112057400181110bb600cc0a5815b00d2006c1da886f264a00a403985f9025e0cd436994410aba128c6f2401b800600cc04480690506141404a871500b2057408885db029608f40fe8453003620dc44d904d04ba0d1c14c803f045a0c6431480dd0565025602c808902ba000c08885db0066052c03482830a0a02541da886f264a01cc2fc812f0da63bcc2479441113610e431085751be102560018033011201a4141850500b2057408885db029608f40fe825b08a6006c41b889b209a09741a38299007e08b418c8aeb0c510226001822080eb0e1c6d14059800606ea014c3b1013202e200dc25b06d60622006c9ff13ba1a6c1e3400380ee056c0a5801b021600a4008811304b2000c00390728007006c0858029022609640068011000601dc0ad8f4501ee2a6c5c6403f8a3633ba014c01b0216052c006802902060bf4787800311aa2e8c03480f702061c8c27980c48053003400d810b0232052c03b83cf02b6036c07080f70b062e3446788cd11ae2b7c5da87d7010a05741dc834701ea17ec8478b5f1d5605040588e69238202dc5c3803e8037052c006808501da038c00d8011012a0c6403a80fd0296006c00880e3001a02140768095063200a446b87d7119e114c58380030296056c0ae8d7b0da6176c319851b00b24bfc4bd855711821b2c41485f9034a0224290857280b3146c0ae9441290e01cc01a843903ae458c0e4401b81c60214076814b001a03a4070812d05f6006c02c412d800e052c01488d717f6000407e4109825e325207ec029119e2c1c09d815d02b606e446b87d7119a2ed422988890006176c6bd86d30db603f43f0880700fd03a604283470019038e04280ed029600341e780db01d20424008812d000e038a096c00d021203a406d8085029604b40088029119e2c1c076813b02ba056c0dc88d70fae114c03a83cf0bb635ec36d92971cd218a4282886f13b504b62ba851b14c10426006808501da0ee41a3810905f6077c8828b870e4e0b0c0bb4109801a02141a3800701d2036c076814b079e038e0ae815b0052233c58381b911ae1f5c4668bb508a6000c03b85db0a6a35ec36980fd0bf6423c0718e6681fb285403989dc81d30034070809580220252070c08501da003404882fb012b01a4001405985fa056c0d8847f12fe233c447404d8c660ea2020cec313410036006806e8073162c05e4019916a0302006c9b90072003400c82430116052c042815d0bb6273c4d0898709aa1a742e488cd0316278c5da8a3306c20ed41008d771426149c084804080730214076800d0032090c0a5807702b600e43a2907f139d00e6042800d0032090c0a5809500b10066006808501da00e400c808b02ba052c0ad85db009a0c5c3a288cf119a235c583888908a62ed45fd87d70a6a15e46bd80010db61f84403807f13ba285413880d581d620a203fc0770012423c09c883c809b0064045814b13421a742e489e314660126138863512c500e604280ed001a123404280ed02ba00340a5815b0bb600e418b804d119e2c1c229856f06c2278c1878973182d00e60458085077203b4006814b0a362e1431b84d5119e114c68c89e2801b01bc1e780db001a00e404280ed02ba0fdc0a5815b0bb6248c4e789a104b23b0c34e85c900fe235c05381b313c61f5c0708a131cd220f2020c22326b900e6006808500720ee418880c112b64c940f24039801a021407682fb07720574188814b02b600e40038745119e23342298bb513ba034c735403987722282006c06f00820214076815d001a0044045864703d6036c0a583cf02b6176c04a80750e8a233c46a88d7160e2d943eb81b91af614d436d80490fca21843ee803901aa) (ReplayFast.packedGroup 6 0xcc023803f006218cc008872d0da601f422580a513a21a1c4f289f704c229643a14047947e004401f80db0e5a00cc01880470d0e02ec3a1404780061a9c6478ddd039a04dc21c83b3015a011a06dc03f1fee000c3968011006200cc369844b0d0e1d0c46c87d5007e5342066c8e917de1d0c3a286871bba0eca023d385008e0aa2057c0030a921514336843915e100fe0018011006200cc25886870e5a052c3a188cf160e00fc0578003007e0044018803309621a1c396814b0e86233c5838d7b001a000c0198011006218cc258808500fa0294343872d02961d0c06e89d0814b32cc36580a511263e140da4037800615d401b83b280630044066815d0062036a06ec8cd153201dc3f940db874e38040a580d78bb6066a024c5e1009103360188a3e817b27b434a89f280e7000c184824680631cb4018879f00220e9c3a188cf160e024401f4031807e00cc31d80110e5a0e9c3cf8743119e2c1c0398031040e05a4057c6d31af500ee59d8ff08063000c03980330f3e00441d3803f0c7600c401d8cb30d9602f47c28d9b12d22ae449681068077000c01882690df2012c02d84ad0d9a24541149471007501ce00883a70e5a00cc3cf8743119e2c1c01f863b015e081c066868500e635ea066c0030c76165c0bc8b6b27c60332068c63b12c502be3cf800300661bc428d8011074e18ec39680770e86233c4668b07153202144b1808725b212ac12b845d015e039406840a58006146c31d92d910f21b2c2558893186d00460198069002100e6001815d0d4a18cc2318da91f9a1a0c775845508a2057a008c0a500221e7c01c800301b6035c05280110f3e1cb41f6803d119e2c1c69f816a81b702141588032814b0214019815d00221e7c39680670712029206bc003002202140ae879f0e5a037c05240d5919e2c1c04840c9820a47b201cc3891a7e00e205dc8cf160e02ea05cc6d508dd00460088069006501ce44986f280231e640018033010a0044012815d0e5a01cc1c48743119e2c1c05c80bd8e5a1d0c4668bb5119e2c1c6bd86d5130a284410089cc8173000c2c581210192146c45b8ab900a501ce042803300ce380415880b902b9019e00186ad0c7630943028451095500460068003093601f4039806103c209a41838c2301be0574158812f15721a6421a901300ce130402d814b2256004401c407382ba01cc0a580b9800e02e205dd25d13d502e6396840517bd022e1ce8d7a80a7175c0cf403b80060c240ed40398e5a1d0c59c816a806701bc00180b900761cb4045814b147205742ed803317b20c643a1819b119e235c3698b070fae0a4431a814d0236258c9c2840f0072075a019c003147205742ed80b900761cb40a5843f0066233c58380531af60a4413486d3017902e601d872d029628e40ae81ff014b4cb4048403b8006022c05c814b0e5a2f643a188d70fae23345da8a99119e2c1c05d8a3902ba01dc2ed8d7b07a21b4c1b080a501aa088c2079385109e18d44b181e900750356001921b039a0c6c0eb8238814b000ca1b80b30626088c0e3840f014902f607d88288173052c39680bb0066233c51c80bd00a500ce3a187450d1a00cc0034053800628e40ae872d0116052c5838d7b0da62b64029800717be23345da80b9142502f6001814b02ba09a41838c23114e3934058875d003a001c5ef88cd176a0dfc06a8a148177052c0ff872d0e86233c5838a390f42057205cc5110bf6147a047c0030296308c058800d0e5a05746bd837f0292030a045c06f029628e40ae872d011e022c5ec8743119e2c1c0d6408b81160256001843f015616647ac854b025e03ec8438498811f000c0a5872d012a2f643a188cf160e023c111831d011628e40ae800321421cb46bd83d10da60d842078c1e8133000c18e90a1025e09a4236872a812b000c18e808b098e000a045ca39011e052c3968127119e2c1c0ae8091012a022a049c0610126308a04ac0030e5a052c0ae802500c235ec3698e010a5a07940bb864327d1024e00180ab17b64a92048c5db02f5023e0018ddd00f628e40ae808b82961cb45ec8743119e2c1c3d0408780061cb48c78e870bae139c0cf90d7031d01ee1f6800280e7121c001406580060c2c1349471026a02ac0e38195215a04bc2a48439017d01261b780e6808f0d84099404180064abc33b8039839a088a019c003092e43fc240401d800612d4275805280372d9c001401980060c742c780d880230d84059400f8b0a3e92006c27d00070034001823d001e0c9416f801100360b1c17a822d08020074088801902ba1c8c10a86d50009006600681ba801f0034019801b00d20a0c0dd800f0c66006414c815d00060b1c11e8111073a176c2828577030a23b404987d7151e4134116825d0a36163c78b84391f61006600681bb0072003e006811100060d7c163823d073a1ccc0fe400d89de003403b8003001e022c00d806902b60e7407b869b0e86233454c801920b6044a01aca99005701dc0a140198006003c0ad839d001a022c00d806901ee1a6c3a188d90faa043401680191e4202da006c00d00560dd400d8003001e022c319839d00d2010401a868d0d0e1a6c6df85bb138e19d412c81ab1df6175c02340358082006c0248003001e022c034802b06ea0e740ad8743119e236458387d502621b4c0328035127d012603980848083)) (q (ReplayFast.packedGroup 6 0xa0a1cd0b0005050642e8002827f11b4001413b84c6000a09cc2a1000504de23e8002826b0af400141338302000a051c0a3000504c66ee8002825b0eb4001412b8e6e000a093c3130005048624c800282370a140014119914e000a059c0b30005045e6cd8002821743fc0014107826a000a07ed0d5000503e643a800281e72d8c00140ed9242000a074ca8b0005039609b800281c751c400140e19a02000a06ed2af0005036e225800281b3431c00140d5801a133a02fc05f0005033e9fc8002819b4a6c00140cba542000a063c349000502fe19d80028177428c00140b782ae000a058d0bb000502be84f8002815b429400140ab9c9a000a04fcd69000502665d580028127323c0014091860e000a047c0ad0005022e0558002810f09a400140798552000a039c2a500050196135800280c70e3c0014061870a000a02ec29b0005015e0e78002809f071c0014049839a000a023c1bf000500fe18d800280670c84001401d800600441ce800f04d60a141318361003900a60018011073a003c135828504c60e340794025800602ac109801107ca003c135830b28e204d44a488f706c2065c0c980bd054e175c3698e010a9211cc6c34021800602ac28e85992726151c2c08585086601741a481c30256069a00ec0bd009e04ca00cc0030d1a0e340ef809f0d090046001841f001f000c008800f0032207408e801d004202ea00ec00f003a0e740b7808502ba00a401283a701aa0592014c0030022003c00c811d103a0214012820d02e2018a012c0030022003c00c811d103a021424d80ba803b00640078011021a0c0c0814019801a000c008800f003a02dc4a98019010a0b74032809501b204d403e857506c20e7416980bc803b000c6ee8019800600641c48011001e254c13480b705ba02aca388949038644ac45c800f073a05bc042815d0122001c2344019803201ec008800f01a6013c28586d50022003c069816f010a05741ce808b019a23a200cc00300f6003c1348d9b28e204d40368163032a0d5486b8072801f000c00e80850052004400c8e49077209a406d872d02ba0b743cd8e4d001e1d7418c868700b61d0412888cf119a2c1c5da83d1004a0d840c3400f8006004400c802905ba392400e80db0f3609a472680690eba003c0038025102a235c0744025800600440148019010a392461180b102ba0dfc0a383051335007600e80110052006402380db010a01240ae401d802200a400c8047010a392406d815d05ba176c09f80070526037200cc0030052021400882dd004a006407180ab20ee007200cc003004a00a4042815d00220b74055809501b2006483b801d00ae0394177899b0bf6154200ec003025e02ac611806108da007404c80bf088202bc26e84270cfe0792012c029010a0044012803301c500960018029010a00cc01282130022015c0b7815d05ba1e6c2ed858302ca233c5838d7b033e15bc3698361040e021c0808169009500ce04980028053000c0148011006612746ee803e806700a400880332586033c008802900664b0c042808f01c2057415880498632031a019c003010a07ac0ae801105ba01dc6f680ab1b3600cc1d3814b000e059446688d7176a012407a80f7019617ec05882ae8093052c1d3800702ca233c5838c0102de02140ae80791506012450885fb0a610126001800d000e1b5409f80bd0092175c2ef835508520e7a047c0290022023c01f40cf80220384042815d000e031e2ed813e811f000c014808502ba37b4019806f0097001c0a581ff24a2233c5838a83042e28a2019c0031b3602142c78e8700660b149c2402980060214063801105ba0ee413480291c9a012c04793f9114e010487f853b019e09fa047c00304d20214014806f000603b40428269005205f400182690052023a079c3610179023e0ff800702ca233c4668b07176a023a076c085252e05da063c0850006308c0638007029609a40148ded17b202c40ae80771bba059446788cd160e2ed404780ca81d3478c0b9405793320bbc4e3401d800609a43ae80572379003e00e800e817b1cb43a08b3901dd010600193f904e643fc220814f0081013e02780bc81cf000c27184e106a9038e06282ef0225038608982f102050376001826901f1036e06283050205034e08682eb022503365f781a108ad02ee4c3830313e902de0868301018901b60368002808f267c1828984807f261c17889ce806b26a4182898e8067000c2c7804b2186139c74340318242000a008c14b002100ae001831b03010046008803300ee00c401a802b01ea011c07b857d0d361d2c4668a990286003400180f70afa1a6c3a588cd176a008403e803f018a474c08640478062004401a803300720202015c011008e03dc34d80330062160c3a588cd15320d1c015404780663d1401ac01101e629ac46680b7006600c402380110069011e00680f302de01dc03e804701ee1a543a188cd176a0d1c07a857d007e043405d91d3018902ee001815d0a22077c60380b10ab211140da8080808f0034001807d01e605bc0ae811900ee11ac24d80c502b23e9c46788d5119a23644448d05176a1f541a380f50a22067401f810d0e060f6428885fb1ab2187c08b887f022900fe001815d01a6308a018c02d00231e7c001803100221cb401980cd0176011c0ae803f0e5a022a05dc00d0006) (q (ReplayFast.packedGroup 6 0x240038103002a002c00780650002325403480eb025e004407b9201009e03040628113016a005c176839d045e03f2003c0150016003c0328001192a00240ae812f240200440608e49002e001c1b08088802f002c000800f00ca00543198963192a04bc00b8061076a36048b885bc8023019464a812f009e00a437280251de5000603780011465001e007800b002a030400482ed004e0574032809d017e023c027800702ae0a2c041400780ca35fa000c019002a0e740078065001618d44b18105190e00540ae872d000e1d044678889119a2ed446b87d700120474053802f002205145fd80010f96202c19580070012003c19c89810bb601fa00cc01d0012002c007809f002a00640608e4901e6043c396815d02961d0c4678889037a285200ec00b001e00541da812b0032018403289630216066403c4019876a18d403280611aee051a00ac02d0a2a007416e800b0012003c0328021004604cc724881d00320052011c01d05ba002c004800f0046207408e80490232033c0a980ad011e042c1b08441008219dc2ba80e2804700740058009001e027c01a4021801600240078023013e00840268e4880470b740058009001e207408e80490232033c0a980ad05fe042c1b084410b0a3c446c880bc8043003c16e800900ca018404f80731c92042c0118020802b0194015806101220ec405881270166009c5de804f23be4bbc11583fb06b6058400a401d947e1cb43a18a39119a2ed400e803b143600244c780190402275a00eca3900aa003c005801d081a1b4c3728ef3033600cc09185d7011900ee007806501a100ce05d806501320d5c0919374804f016c02b80ac804b023c06340238a463462010c00f00c20024059809107623de417c897305b1002e005800f0042008c00980808047002c016402180de002e0a5808502ba003c00580131c0203040048021023a035a010c00f010a002c00980c11c020574004801f1c92035a00fc06100ca00fc04b80e10e55004e0ae80650c7600a40a381a9264a03e41e08012803b0184294822725c215fc14a4019801e0194068863b0012051c11381e1089e01ac12a805d092900462f083790315002e0a58a33001e28e40ae800b02de00240088173119e23546008b071746248c00c881d0046068c07785df0bc20d8400e81ab145200244fa83770fca217c6af846b1249007603280bf077e35dc09781508033002c0078019147100460058a39001205bc00e881d003e28a42ba800908ca003c03289630a3618ac008401f803a002402c80b8803b003c00cc06500c20ed46bb8075025e074c0a8400b80160e74042800b0032008c0f5800f004a28a40b78009007a233c600892302ba04740cd85e10bbe233454c8b07003a284c23289f5139e05140aa401d82ba066c2f085df00ee195400f80d50322009c08f400b9466003c0328061007e028c0058e19029d00660078a3900b201944b1815d00c200fc05180ab01e604043228def002900460cd87430bae233c05085408017036409a4009801e0194004800b02fe007434e80190189002e0048011073a0084019803b001623546828703012a141407b403b82be01f401040338042002400780650da601bc3198c95011604bc07d853302720482005c00901ea0084008800b01a60e743a580950afa03da010c0090022043401980c5073a002c069816f0e8623643ea88d5001e2a041b08ba300ca0082019c009006600441ce800b01a605bc3a188d51a0a043403d8c5501ed00ce004800f0da605b4037802980ca18ec1e48146804b0efc07f401d803a07fa011c6d5145100765ec813723c5006601981328013006400e80950d0e057c03e80070116002400780650046064c1b081210211008e2ed815e803b057c00580110032254c396839d07121d0c4678b07003a35ea010cead028500760078011073a1cb4004800b0032254c1c48743119e2c1c00e800702be0194369816d0c76176c0c98361028623dc365401d8116092c28d814100a5006600580090022003c0328033026601b408d81170276001c1d38361017600740c9816d0bae176c00c84b30252014200cc6d3013605b2005c011020a003c64380548013008c00380110032002c4a9815b004202541118011073a1cb43a288cd176a233c4448b070116003c03285db1af615bc3698361081e04840978a1306fe338c00440218022008c00c800b073a001c39689530e8a23340ad88d70fae2ed44678889160e30040ff803b0e5a00441ce800f0672176c0618d7b001201fc2b785fb0a2204f44058237022a132c3e5400b8032022c01180070022003c03281310052033408d811700be011c369816d0176012c07384b30b0a058c00540198046001c083836100320084012800f020e018c1b08011073a025409f868704460374071c6d301790096011800703fe176c0c94021801e041c05d808b02ba1614010851d0a9211040124019801e041c05d836101c6022c011800700220124014812d0236045c00c816d0326175c2ed85490966058e21b831e82bf00440adc15d00a9008e008810527b60152001c0230005037e06f800282b30a8c0014097812e000a0abc2d1000503ee07d800282a3054400141018202000a0a9d4370005053e11c8002829b0b8c001409d8846000a03ec09d00050036006807c829312ac001414784f6) (ReplayFast.packedGroup 4 0x1800100e1000e0058009002200040058085000e05740048039000a002c00180c90109000e0058001000e0024042803902ba000c0024007801600240428039001e18ec369800d0149000e0038001001600240428039050614141eb800f008a05743cf83470006004c36986e51de61b9c3358037002a17e43ca83e9016e02ba00ac24f000d004e0058009010a00e4007863b014900260058085002600240038001001e081c042815d042a1b5400a80048013001c000800b010a057410a916911c6216c31d80170532006412e80f10012128c1168cb3024a13ac0ac40198062258a00bc00b0c76021c1a3801b02ee0b340a3878b03c2032a00ac00b01d20342007c00b0c76003c3538093155e181420a8148801f002c0008007010a019c1d38283042a057495e80070016000436986d501b60852005c0010441002600391691b160802003c11100030004003817f0d3a0054062400780160024003800100d21a1a005c00907120002004c01500020e9c00580df000e003c0ae872d0012004c00f82b11c020e7401e88cf160e000434780a88017002c00ac00f0092001c06d809309d2031c004806900860532005caff0001001e00091e300022f64003800f013e129c00380010d1a0024007806501ca018c047809d01da478a003c1ff0003))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h23 h48 h55 h56 h106 h112 h122 h123 h125
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u8 := (R u23 (R u7 Z286 7) 23)
  have u3 := (R u23 (R u7 Z293 7) 23)
  have u15 := (R u23 (R u7 Z295 7) 23)
  have u39 := (R u23 (R u7 Z297 7) 23)
  have u87 := (R u23 Z1110 23)
  have u24 := (R u55 (R u23 (R u7 Z1120 7) 23) 55)
  have u21 := (R u55 (R u23 (R u7 Z1126 7) 23) 55)
  have u19 := (R u55 (R u23 (R u7 Z1129 7) 23) 55)
  have u31 := (R u55 (R u23 (R u7 Z1130 7) 23) 55)
  have u42 := (R u106 Z2117 106)
  have u119 := (R u55 Z2806 55)
  have u53 := (R u56 (R u55 (R u23 Z2810 23) 55) 56)
  have u51 := (R u56 (R u55 (R u23 Z2813 23) 55) 56)
  have u63 := (R u56 (R u55 (R u23 Z2815 23) 55) 56)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3436,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z985,Z4104,Z985,Z985⟩,Z1637,Z2421⟩,⟨⟨(R u65 Z396 65),Z3716,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1286,Z1828,Z2636⟩,⟨⟨Z568,Z3906,Z568,Z568⟩,Z1393,(R u56 Z2023 56),(R u56 (R u55 Z2865 55) 56)⟩,⟨⟨Z768,Z4022,Z768,Z768⟩,Z1505,Z2233,Z3204⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3510,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1035,(R Z4135 u53 53),Z1035,Z1035⟩,(R u65 Z1682 65),(R u48 Z2456 48)⟩,⟨⟨(R u106 Z451 106),Z3762,(R u106 Z451 106),(R u106 Z451 106)⟩,Z1312,Z1851,Z2667⟩,⟨⟨Z613,Z3926,Z613,Z613⟩,Z1415,(R u121 (R u106 Z2100 106) 121),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z832 65),(R Z4042 u51 51),(R u65 Z832 65),(R u65 Z832 65)⟩,Z1525,Z2276,(R u56 Z3279 56)⟩⟩,⟨⟨⟨Z188,Z3589,Z188,Z188⟩,⟨(R u70 Z1095 70),Z4165,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u106 Z1736 106),(R u121 Z2531 121)⟩,⟨⟨Z504,Z3833,Z504,Z504⟩,Z1351,(R Z1902 u69 69),Z2732⟩,⟨⟨(R u6 Z648 6),Z3952,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1453 u21 21),(R (R u106 Z2164 106) u122 122),Z3073⟩,⟨⟨Z875,(R Z4062 u63 63),Z875,Z875⟩,Z1576,Z2307,Z3319⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3641,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 Z1229 57),Z1794,Z2571⟩,⟨⟨Z532,Z3871,Z532,Z532⟩,Z1377,(R u70 Z1944 70),Z2771⟩,⟨⟨(R u71 Z714 71),Z3990,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1481,Z2201,(R u57 Z3112 57)⟩,⟨⟨Z939,Z4083,Z939,Z939⟩,Z1616,Z2339,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3443,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z991,Z4110,Z991,Z991⟩,(R u1 Z1644 1),Z2427⟩,⟨⟨(R u65 Z408 65),Z3722,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1292,Z1834,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z577,Z3910,Z577,Z577⟩,Z1403,(R (R Z2061 u112 112) u120 120),(R u57 Z2916 57)⟩,⟨⟨(R Z789 u112 112),(R Z4027 u53 53),(R Z789 u112 112),(R Z789 u112 112)⟩,Z1510,Z2243,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3563,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z1051 u69 69) u87 87),(R Z4147 u51 51),(R (R Z1051 u69 69) u87 87),(R (R Z1051 u69 69) u87 87)⟩,Z1693,(R u48 Z2461 48)⟩,⟨⟨(R u106 Z460 106),Z3776,(R u106 Z460 106),(R u106 Z460 106)⟩,(R Z1320 u122 122),Z1879,Z2681⟩,⟨⟨Z622,(R Z3930 u53 53),Z622,Z622⟩,Z1419,(R u121 Z2107 121),(R u121 Z2944 121)⟩,⟨⟨Z840,(R Z4047 u63 63),Z840,Z840⟩,Z1530,Z2283,(R u48 Z3283 48)⟩⟩,⟨⟨⟨(R (R u6 (R Z264 u5 5) 6) u8 8),Z3596,(R (R u6 (R Z264 u5 5) 6) u8 8),(R (R u6 (R Z264 u5 5) 6) u8 8)⟩,(R u70 Z1102 70),(R (R (R Z1769 u3 3) u39 39) u51 51),Z2545⟩,⟨⟨Z512,Z3841,Z512,Z512⟩,Z1359,(R u6 Z1912 6),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z656,Z3962,Z656,Z656⟩,Z1457,(R (R u106 Z2168 106) u122 122),Z3077⟩,⟨⟨Z882,Z4067,Z882,Z882⟩,(R Z1584 u87 87),Z2317,Z3325⟩⟩,⟨⟨⟨(R (R u71 (R Z314 u69 69) 71) u87 87),Z3652,(R (R u71 (R Z314 u69 69) 71) u87 87),(R (R u71 (R Z314 u69 69) 71) u87 87)⟩,(R u121 Z1246 121),Z1798,Z2579⟩,⟨⟨Z538,Z3876,Z538,Z538⟩,Z1381,(R u70 Z1950 70),Z2787⟩,⟨⟨(R u71 Z723 71),Z4002,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1487,Z2214,Z3168⟩,⟨⟨(R Z950 u87 87),Z4088,(R Z950 u87 87),(R Z950 u87 87)⟩,Z1620,(R u106 Z2360 106),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3470,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z996,Z4125,Z996,Z996⟩,(R u1 Z1656 1),(R Z2432 u112 112)⟩,⟨⟨Z417,Z3737,Z417,Z417⟩,Z1296,Z1840,(R u56 Z2659 56)⟩,⟨⟨Z590,Z3914,Z590,Z590⟩,Z1407,(R u57 Z2076 57),(R u57 Z2920 57)⟩,⟨⟨(R u1 Z800 1),Z4032,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1514,Z2257,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3569,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1057,(R Z4152 u63 63),Z1057,Z1057⟩,(R Z1718 u42 42),(R (R Z2511 u51 51) u53 53)⟩,⟨⟨Z474,Z3783,Z474,Z474⟩,Z1332,Z1884,Z2688⟩,⟨⟨(R Z630 u69 69),Z3936,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1423,(R u106 Z2147 106),(R u57 Z2950 57)⟩,⟨⟨Z854,Z4051,Z854,Z854⟩,Z1561,Z2297,Z3297⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3615,(R u70 Z274 70),(R u70 Z274 70)⟩,(R (R Z1212 u87 87) u120 120),Z1775,Z2560⟩,⟨⟨Z521,Z3860,Z521,Z521⟩,Z1369,(R u6 Z1923 6),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R u70 Z668 70),Z3974,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1466,Z2188,Z3097⟩,⟨⟨Z892,(R Z4072 u53 53),Z892,Z892⟩,(R (R Z1608 u24 24) u31 31),(R Z2326 u125 125),Z3335⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3658,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u121 Z1255 121),Z1820,(R Z2588 u122 122)⟩,⟨⟨Z551,Z3881,Z551,Z551⟩,Z1385,(R u71 Z1991 71),(R Z2800 u120 120)⟩,⟨⟨(R u71 Z730 71),Z4012,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1492,(R Z2221 u123 123),Z3180⟩,⟨⟨(R Z975 u19 19),Z4093,(R Z975 u19 19),(R Z975 u19 19)⟩,Z1625,Z2365,Z3417⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3491,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1000,Z4130,Z1000,Z1000⟩,(R u65 Z1675 65),(R u48 Z2439 48)⟩,⟨⟨(R Z443 u42 42),Z3758,(R Z443 u42 42),(R Z443 u42 42)⟩,Z1303,Z1847,Z2663⟩,⟨⟨(R (R Z604 u5 5) u15 15),Z3920,(R (R Z604 u5 5) u15 15),(R (R Z604 u5 5) u15 15)⟩,Z1411,(R u57 Z2083 57),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z824 65),Z4036,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1519,(R u106 Z2264 106),(R u56 Z3275 56)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u8 8),Z3575,(R (R Z162 u3 3) u8 8),(R (R Z162 u3 3) u8 8)⟩,⟨(R u70 Z1086 70),(R (R Z4157 u51 51) u63 63),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u106 Z1727 106),(R u121 Z2523 121)⟩,⟨⟨(R (R Z495 u3 3) u15 15),Z3829,(R (R Z495 u3 3) u15 15),(R (R Z495 u3 3) u15 15)⟩,(R Z1346 u19 19),Z1892,(R Z2695 u120 120)⟩,⟨⟨(R u6 Z635 6),Z3944,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1428,(R u106 Z2154 106),(R u57 Z3002 57)⟩,⟨⟨Z863,(R Z4057 u51 51),Z863,Z863⟩,Z1567,Z2302,(R (R Z3315 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3619,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1220 57),Z1783,Z2565⟩,⟨⟨Z526,Z3864,Z526,Z526⟩,(R Z1373 u123 123),(R u70 Z1935 70),(R u56 Z2766 56)⟩,⟨⟨(R u70 Z676 70),Z3982,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1477 u125 125),Z2194,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z897,Z4077,Z897,Z897⟩,(R (R Z1612 u24 24) u31 31),(R u48 Z2331 48),Z3351⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3665,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u121 Z1261 121),Z1824,(R Z2593 u122 122)⟩,⟨⟨Z556,Z3902,Z556,Z556⟩,Z1389,(R u71 Z2002 71),Z2804⟩,⟨⟨(R u48 Z752 48),Z4017,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1497,(R u48 Z2229 48),Z3184⟩,⟨⟨Z979,Z4099,Z979,Z979⟩,Z1633,Z2382,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3437,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z986,Z4106,Z986,Z986⟩,Z1638,Z2422⟩,⟨⟨(R u65 Z399 65),Z3718,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1287,Z1829,(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z574,Z3907,Z574,Z574⟩,Z1394,(R u56 (R u48 Z2025 48) 56),(R u56 (R Z2885 u24 24) 56)⟩,⟨⟨Z771,Z4023,Z771,Z771⟩,Z1506,(R u48 Z2240 48),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3512,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1037,Z4137,Z1037,Z1037⟩,(R u65 Z1684 65),(R u48 Z2458 48)⟩,⟨⟨(R u106 Z454 106),Z3763,(R u106 Z454 106),(R u106 Z454 106)⟩,(R Z1317 u122 122),Z1852,Z2675⟩,⟨⟨Z616,(R Z3927 u51 51),Z616,Z616⟩,Z1416,(R u121 Z2102 121),(R u57 Z2929 57)⟩,⟨⟨(R u65 Z834 65),(R Z4043 u53 53),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1526,Z2277,(R u48 Z3280 48)⟩⟩,⟨⟨⟨Z189,Z3591,Z189,Z189⟩,⟨(R u70 Z1097 70),(R Z4166 u63 63),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1742,(R u121 Z2532 121)⟩,⟨⟨Z506,Z3835,Z506,Z506⟩,Z1353,(R Z1903 u69 69),Z2733⟩,⟨⟨(R u6 Z650 6),Z3954,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1454 u21 21) u31 31),(R u106 Z2165 106),Z3074⟩,⟨⟨Z876,Z4063,Z876,Z876⟩,Z1579,Z2311,Z3320⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3642,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u57 Z1231 57),Z1795,Z2573⟩,⟨⟨Z533,Z3873,Z533,Z533⟩,Z1378,(R u70 Z1946 70),Z2784⟩,⟨⟨(R u71 Z717 71),Z3992,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1482,Z2203,(R u57 Z3124 57)⟩,⟨⟨(R Z945 u87 87),(R Z4084 u51 51),(R Z945 u87 87),(R Z945 u87 87)⟩,Z1617,(R u48 Z2343 48),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3446,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z992,Z4111,Z992,Z992⟩,(R u1 Z1647 1),(R Z2429 u112 112)⟩,⟨⟨(R u65 Z409 65),Z3724,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1293,Z1835,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z578,Z3911,Z578,Z578⟩,Z1404,(R (R Z2062 u112 112) u120 120),(R u57 Z2917 57)⟩,⟨⟨(R Z790 u112 112),Z4029,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1511,(R u106 Z2251 106),Z3247⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3564,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z1053 u69 69) u87 87),(R Z4148 u53 53),(R (R Z1053 u69 69) u87 87),(R (R Z1053 u69 69) u87 87)⟩,Z1696,Z2488⟩,⟨⟨(R u106 Z463 106),Z3778,(R u106 Z463 106),(R u106 Z463 106)⟩,(R Z1321 u122 122),Z1880,Z2682⟩,⟨⟨Z625,Z3933,Z625,Z625⟩,Z1420,(R u121 Z2109 121),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z845,Z4048,Z845,Z845⟩,Z1531,Z2285,(R u56 (R u48 Z3284 48) 56)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3602,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1103 70),(R (R (R Z1772 u3 3) u39 39) u51 51),Z2548⟩,⟨⟨Z513,Z3854,Z513,Z513⟩,Z1360,(R u6 Z1915 6),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R u70 Z661 70),Z3966,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1459,(R (R u106 Z2169 106) u122 122),Z3078⟩,⟨⟨Z884,Z4068,Z884,Z884⟩,(R Z1585 u87 87),Z2320,Z3327⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3653,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u121 Z1249 121),Z1799,Z2580⟩,⟨⟨Z540,Z3877,Z540,Z540⟩,Z1382,(R u70 Z1951 70),Z2788⟩,⟨⟨(R u71 Z726 71),(R Z4004 u51 51),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1488,(R Z2217 u123 123),Z3176⟩,⟨⟨Z951,(R Z4089 u63 63),Z951,Z951⟩,Z1621,(R u106 Z2361 106),Z3410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3472,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z997,(R Z4126 u51 51),Z997,Z997⟩,(R u1 Z1659 1),(R Z2433 u112 112)⟩,⟨⟨Z421,Z3739,Z421,Z421⟩,Z1297,Z1841,(R u56 Z2660 56)⟩,⟨⟨Z599,Z3915,Z599,Z599⟩,Z1408,(R u57 Z2078 57),(R u57 Z2921 57)⟩,⟨⟨(R u1 Z802 1),Z4033,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1516,Z2258,(R (R Z3262 u119 119) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3570,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1074 6),(R (R Z4153 u51 51) u53 53),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u106 Z1721 106),(R u121 Z2516 121)⟩,⟨⟨Z478,Z3823,Z478,Z478⟩,(R (R Z1343 u19 19) u31 31),Z1886,Z2689⟩,⟨⟨(R Z631 u69 69),(R Z3937 u63 63),(R Z631 u69 69),(R Z631 u69 69)⟩,Z1424,(R u106 Z2148 106),(R u57 Z2951 57)⟩,⟨⟨Z856,Z4053,Z856,Z856⟩,Z1563,Z2298,Z3303⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3616,(R u70 Z275 70),(R u70 Z275 70)⟩,(R (R Z1213 u87 87) u120 120),Z1777,Z2562⟩,⟨⟨Z522,Z3861,Z522,Z522⟩,(R Z1370 u123 123),(R u6 Z1924 6),Z2753⟩,⟨⟨(R u70 Z670 70),Z3976,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1468,Z2191,Z3098⟩,⟨⟨Z894,Z4074,Z894,Z894⟩,(R (R Z1609 u24 24) u31 31),(R Z2327 u125 125),Z3337⟩⟩,⟨⟨⟨Z368,Z3660,Z368,Z368⟩,(R u121 Z1257 121),Z1821,(R Z2589 u122 122)⟩,⟨⟨Z552,Z3896,Z552,Z552⟩,Z1386,(R u71 Z1993 71),(R Z2801 u120 120)⟩,⟨⟨(R u71 Z732 71),(R Z4014 u63 63),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1493,(R Z2222 u123 123),Z3181⟩,⟨⟨(R (R Z976 u19 19) u24 24),Z4095,(R (R Z976 u19 19) u24 24),(R (R Z976 u19 19) u24 24)⟩,Z1626,(R u106 Z2372 106),Z3420⟩⟩⟩,⟨⟨⟨⟨Z35,Z3495,Z35,Z35⟩,⟨Z1001,(R Z4131 u63 63),Z1001,Z1001⟩,(R u65 Z1676 65),(R u48 Z2444 48)⟩,⟨⟨(R Z446 u42 42),Z3759,(R Z446 u42 42),(R Z446 u42 42)⟩,Z1306,Z1848,(R u56 Z2664 56)⟩,⟨⟨Z609,Z3921,Z609,Z609⟩,Z1412,(R u121 (R u106 Z2093 106) 121),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z826 65),Z4038,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1520,(R u106 Z2265 106),(R u48 Z3276 48)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),Z3577,(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨(R u70 Z1089 70),(R Z4159 u53 53),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u106 Z1730 106),(R u121 Z2525 121)⟩,⟨⟨(R (R Z500 u3 3) u15 15),Z3830,(R (R Z500 u3 3) u15 15),(R (R Z500 u3 3) u15 15)⟩,(R (R Z1347 u19 19) u31 31),Z1895,(R Z2696 u120 120)⟩,⟨⟨(R u6 Z638 6),Z3946,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1438,(R u106 Z2156 106),(R u57 Z3003 57)⟩,⟨⟨Z866,(R Z4058 u53 53),Z866,Z866⟩,Z1570,Z2303,(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3620,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1223 57),Z1784,Z2567⟩,⟨⟨Z527,Z3865,Z527,Z527⟩,(R Z1374 u123 123),(R u70 Z1938 70),(R u56 Z2767 56)⟩,⟨⟨(R u70 Z677 70),Z3984,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1478 u125 125),Z2195,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z926,Z4078,Z926,Z926⟩,(R Z1613 u24 24),(R u48 Z2332 48),Z3352⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3668,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1263,Z1825,Z2623⟩,⟨⟨Z560,Z3903,Z560,Z560⟩,Z1390,(R Z2005 u119 119),(R Z2805 u120 120)⟩,⟨⟨(R u48 Z755 48),Z4018,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1499,(R u48 Z2230 48),Z3198⟩,⟨⟨Z980,Z4100,Z980,Z980⟩,Z1634,(R u48 Z2383 48),Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3439,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z987,(R Z4107 u51 51),Z987,Z987⟩,Z1639,Z2424⟩,⟨⟨(R u65 Z402 65),Z3719,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1290,Z1831,(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z575,Z3908,Z575,Z575⟩,Z1395,(R u56 (R u48 Z2028 48) 56),(R u57 Z2914 57)⟩,⟨⟨Z777,Z4025,Z777,Z777⟩,Z1508,(R u48 Z2241 48),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3514,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1039,Z4138,Z1039,Z1039⟩,(R u65 Z1685 65),(R u48 Z2459 48)⟩,⟨⟨(R u106 Z457 106),Z3764,(R u106 Z457 106),(R u106 Z457 106)⟩,(R Z1318 u122 122),(R (R Z1874 u5 5) u39 39),Z2676⟩,⟨⟨Z618,(R Z3928 u51 51),Z618,Z618⟩,Z1417,(R u121 Z2104 121),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z835 65),Z4045,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1528,Z2278,(R u56 (R u48 Z3281 48) 56)⟩⟩,⟨⟨⟨Z190,Z3593,Z190,Z190⟩,⟨(R u70 Z1099 70),(R Z4167 u63 63),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1746,Z2537⟩,⟨⟨Z507,Z3837,Z507,Z507⟩,Z1354,Z1905,Z2736⟩,⟨⟨(R u6 Z651 6),Z3956,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1455,(R (R u106 Z2166 106) u122 122),Z3075⟩,⟨⟨Z878,Z4064,Z878,Z878⟩,(R Z1581 u87 87),Z2313,Z3321⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3644,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u57 Z1232 57),Z1796,Z2574⟩,⟨⟨Z534,Z3874,Z534,Z534⟩,Z1379,(R u70 Z1947 70),Z2785⟩,⟨⟨(R u71 Z720 71),Z3996,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1485,Z2205,(R (R Z3129 u53 53) u63 63)⟩,⟨⟨(R Z947 u87 87),(R Z4085 u53 53),(R Z947 u87 87),(R Z947 u87 87)⟩,Z1618,(R u48 Z2345 48),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3452,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z993,(R Z4112 u63 63),Z993,Z993⟩,(R u1 Z1649 1),(R Z2430 u112 112)⟩,⟨⟨(R u65 Z411 65),Z3733,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1294,Z1837,Z2647⟩,⟨⟨Z579,Z3912,Z579,Z579⟩,Z1405,(R (R Z2063 u112 112) u120 120),(R u57 Z2918 57)⟩,⟨⟨(R Z791 u112 112),Z4030,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1512,(R u106 Z2252 106),(R (R (R Z3258 u119 119) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3566,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1054 u69 69) u87 87),Z4150,(R (R Z1054 u69 69) u87 87),(R (R Z1054 u69 69) u87 87)⟩,Z1705,(R u57 Z2496 57)⟩,⟨⟨(R u106 Z466 106),Z3780,(R u106 Z466 106),(R u106 Z466 106)⟩,Z1322,Z1881,Z2683⟩,⟨⟨(R Z627 u69 69),Z3934,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1421,(R u106 Z2144 106),(R u57 Z2947 57)⟩,⟨⟨Z847,Z4049,Z847,Z847⟩,Z1532,Z2289,Z3291⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3613,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1105,Z1773,Z2551⟩,⟨⟨Z516,Z3858,Z516,Z516⟩,Z1362,(R u6 Z1918 6),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u70 Z664 70),(R Z3968 u51 51),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1462,Z2170,Z3095⟩,⟨⟨Z886,Z4070,Z886,Z886⟩,(R Z1586 u87 87),(R Z2323 u125 125),Z3331⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3654,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u121 Z1251 121),Z1812,Z2583⟩,⟨⟨Z544,Z3878,Z544,Z544⟩,Z1383,Z1952,Z2796⟩,⟨⟨(R u71 Z727 71),(R Z4006 u53 53),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1490,(R Z2219 u123 123),Z3178⟩,⟨⟨(R (R Z972 u19 19) u24 24),Z4090,(R (R Z972 u19 19) u24 24),(R (R Z972 u19 19) u24 24)⟩,Z1622,(R u106 Z2362 106),Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3483,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z998,(R Z4127 u53 53),Z998,Z998⟩,(R u65 Z1670 65),(R u48 Z2436 48)⟩,⟨⟨Z424,Z3749,Z424,Z424⟩,Z1298,Z1845,Z2661⟩,⟨⟨(R (R Z601 u5 5) u15 15),Z3916,(R (R Z601 u5 5) u15 15),(R (R Z601 u5 5) u15 15)⟩,Z1409,(R u57 Z2080 57),(R u57 Z2922 57)⟩,⟨⟨(R (R Z814 u19 19) u21 21),Z4034,(R (R Z814 u19 19) u21 21),(R (R Z814 u19 19) u21 21)⟩,Z1517,Z2259,(R (R (R Z3263 u119 119) u123 123) u125 125)⟩⟩,⟨⟨⟨Z141,Z3572,Z141,Z141⟩,⟨(R u6 Z1076 6),(R Z4155 u51 51),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1722,(R u121 Z2519 121)⟩,⟨⟨Z484,Z3827,Z484,Z484⟩,(R (R Z1344 u19 19) u31 31),Z1889,Z2693⟩,⟨⟨(R Z632 u69 69),(R Z3938 u63 63),(R Z632 u69 69),(R Z632 u69 69)⟩,Z1426,(R u106 Z2150 106),(R u57 Z2953 57)⟩,⟨⟨Z858,Z4054,Z858,Z858⟩,Z1564,Z2299,(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3617,(R u70 Z276 70),(R u70 Z276 70)⟩,(R (R Z1214 u87 87) u120 120),Z1778,Z2563⟩,⟨⟨Z524,Z3862,Z524,Z524⟩,(R Z1371 u123 123),(R u6 Z1925 6),(R u56 Z2764 56)⟩,⟨⟨(R u70 Z673 70),(R Z3978 u63 63),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1471,Z2192,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z895,Z4075,Z895,Z895⟩,(R Z1610 u31 31),(R Z2328 u125 125),Z3339⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3661,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 Z1258 121),Z1822,(R Z2591 u122 122)⟩,⟨⟨Z553,Z3898,Z553,Z553⟩,Z1387,(R u71 Z1997 71),(R Z2802 u120 120)⟩,⟨⟨Z735,Z4015,Z735,Z735⟩,Z1494,Z2223,Z3182⟩,⟨⟨(R Z977 u24 24),(R Z4096 u51 51),(R Z977 u24 24),(R Z977 u24 24)⟩,Z1628,(R u106 Z2374 106),Z3422⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3508,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1002,Z4133,Z1002,Z1002⟩,(R u65 Z1679 65),(R u48 Z2446 48)⟩,⟨⟨Z448,Z3760,Z448,Z448⟩,Z1307,Z1849,(R u56 Z2665 56)⟩,⟨⟨Z610,Z3922,Z610,Z610⟩,Z1413,(R u121 (R u106 Z2096 106) 121),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z828 65),Z4039,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1522,Z2269,Z3277⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),Z3578,(R (R Z164 u3 3) u8 8),(R (R Z164 u3 3) u8 8)⟩,⟨(R u70 Z1091 70),(R Z4160 u53 53),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1731,(R u121 Z2528 121)⟩,⟨⟨Z501,Z3831,Z501,Z501⟩,Z1349,(R Z1900 u69 69),(R Z2698 u120 120)⟩,⟨⟨(R u6 Z641 6),Z3948,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1450 u21 21) u31 31),(R u106 Z2158 106),(R u57 Z3015 57)⟩,⟨⟨Z872,Z4060,Z872,Z872⟩,Z1572,Z2304,Z3317⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3632,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u57 Z1225 57),Z1786,Z2568⟩,⟨⟨Z528,Z3866,Z528,Z528⟩,Z1375,(R u70 Z1940 70),(R u56 Z2768 56)⟩,⟨⟨(R u70 Z679 70),Z3986,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1479 u125 125),Z2198,(R Z3104 u122 122)⟩,⟨⟨Z928,Z4080,Z928,Z928⟩,Z1614,(R u48 Z2333 48),Z3353⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3670,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1269,Z1826,Z2624⟩,⟨⟨Z563,Z3904,Z563,Z563⟩,Z1391,Z2011,(R u56 (R u55 Z2861 55) 56)⟩,⟨⟨(R u48 Z758 48),Z4019,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1500,Z2231,Z3199⟩,⟨⟨Z981,(R Z4101 u63 63),Z981,Z981⟩,Z1635,Z2419,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3441,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z990,(R Z4108 u53 53),Z990,Z990⟩,Z1640,Z2425⟩,⟨⟨(R u65 Z405 65),Z3721,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1291,Z1833,(R Z2644 u123 123)⟩,⟨⟨Z576,Z3909,Z576,Z576⟩,Z1402,Z2038,(R u57 Z2915 57)⟩,⟨⟨(R Z787 u112 112),(R Z4026 u51 51),(R Z787 u112 112),(R Z787 u112 112)⟩,Z1509,(R u48 Z2242 48),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3515,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1048,(R Z4139 u63 63),Z1048,Z1048⟩,Z1687,(R u48 Z2460 48)⟩,⟨⟨Z459,Z3773,Z459,Z459⟩,(R Z1319 u122 122),(R (R (R Z1875 u5 5) u39 39) u53 53),Z2677⟩,⟨⟨Z619,(R Z3929 u53 53),Z619,Z619⟩,Z1418,(R u121 Z2106 121),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z837 65),Z4046,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1529,Z2280,(R u56 Z3282 56)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3595,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u70 Z1100 70),Z1748,Z2541⟩,⟨⟨Z510,Z3840,Z510,Z510⟩,Z1356,(R u6 Z1909 6),Z2745⟩,⟨⟨(R u6 Z653 6),Z3960,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1456,(R (R u106 Z2167 106) u122 122),Z3076⟩,⟨⟨Z880,Z4065,Z880,Z880⟩,(R Z1582 u87 87),Z2315,Z3323⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3651,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1234 57),Z1797,Z2577⟩,⟨⟨Z537,Z3875,Z537,Z537⟩,Z1380,(R u70 Z1949 70),Z2786⟩,⟨⟨(R u71 Z721 71),Z3998,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1486,Z2209,Z3158⟩,⟨⟨(R Z949 u87 87),Z4087,(R Z949 u87 87),(R Z949 u87 87)⟩,Z1619,(R Z2354 u42 42),Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3469,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z995,Z4123,Z995,Z995⟩,(R u1 Z1653 1),(R Z2431 u112 112)⟩,⟨⟨(R u65 Z412 65),Z3735,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1295,Z1839,(R u56 Z2658 56)⟩,⟨⟨Z580,Z3913,Z580,Z580⟩,Z1406,Z2064,(R u57 Z2919 57)⟩,⟨⟨Z792,(R Z4031 u63 63),Z792,Z792⟩,Z1513,(R u106 Z2253 106),(R (R (R Z3259 u119 119) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3568,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1056 u69 69) u87 87),Z4151,(R (R Z1056 u69 69) u87 87),(R (R Z1056 u69 69) u87 87)⟩,(R Z1715 u42 42),(R u57 Z2497 57)⟩,⟨⟨Z468,Z3782,Z468,Z468⟩,Z1325,Z1883,Z2687⟩,⟨⟨(R Z628 u69 69),Z3935,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1422,(R u106 Z2145 106),(R u57 Z2948 57)⟩,⟨⟨Z849,Z4050,Z849,Z849⟩,Z1533,Z2291,Z3294⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3614,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1200,Z1774,Z2559⟩,⟨⟨Z519,Z3859,Z519,Z519⟩,Z1365,(R u6 Z1920 6),(R Z2751 u125 125)⟩,⟨⟨(R u70 Z667 70),(R Z3970 u53 53),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1465,Z2185,Z3096⟩,⟨⟨Z889,(R Z4071 u51 51),Z889,Z889⟩,Z1587,(R Z2325 u125 125),Z3333⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3656,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 Z1252 121),Z1814,Z2586⟩,⟨⟨Z550,Z3879,Z550,Z550⟩,Z1384,(R u71 Z1988 71),Z2797⟩,⟨⟨(R u71 Z729 71),Z4010,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1491,(R Z2220 u123 123),Z3179⟩,⟨⟨(R (R Z973 u19 19) u24 24),Z4092,(R (R Z973 u19 19) u24 24),(R (R Z973 u19 19) u24 24)⟩,Z1623,Z2363,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3488,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z999,Z4129,Z999,Z999⟩,(R u65 Z1673 65),(R u48 Z2437 48)⟩,⟨⟨Z433,Z3756,Z433,Z433⟩,Z1301,Z1846,Z2662⟩,⟨⟨(R (R Z602 u5 5) u15 15),Z3919,(R (R Z602 u5 5) u15 15),(R (R Z602 u5 5) u15 15)⟩,Z1410,(R u57 Z2081 57),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z821 65),Z4035,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1518,(R u106 Z2263 106),Z3264⟩⟩,⟨⟨⟨Z161,Z3574,Z161,Z161⟩,⟨(R u6 Z1077 6),(R Z4156 u51 51),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u106 Z1724 106),(R u121 Z2522 121)⟩,⟨⟨Z490,Z3828,Z490,Z490⟩,(R Z1345 u31 31),Z1890,(R Z2694 u120 120)⟩,⟨⟨Z633,Z3942,Z633,Z633⟩,Z1427,(R u106 Z2152 106),(R u57 Z2955 57)⟩,⟨⟨Z860,Z4056,Z860,Z860⟩,Z1566,Z2301,(R (R Z3314 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3618,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1216,Z1780,Z2564⟩,⟨⟨Z525,Z3863,Z525,Z525⟩,(R Z1372 u123 123),Z1926,(R u56 Z2765 56)⟩,⟨⟨(R u70 Z674 70),Z3980,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1476 u125 125),Z2193,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z896,(R Z4076 u63 63),Z896,Z896⟩,(R (R Z1611 u24 24) u31 31),Z2329,Z3341⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3663,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u121 Z1260 121),Z1823,(R Z2592 u122 122)⟩,⟨⟨Z555,Z3900,Z555,Z555⟩,Z1388,(R u71 Z1999 71),(R Z2803 u120 120)⟩,⟨⟨Z739,Z4016,Z739,Z739⟩,Z1496,(R u48 Z2228 48),Z3183⟩,⟨⟨Z978,(R Z4097 u53 53),Z978,Z978⟩,Z1629,(R Z2379 u112 112),Z3424⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3509,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1003,(R Z4134 u51 51),Z1003,Z1003⟩,(R u65 Z1681 65),(R u48 Z2450 48)⟩,⟨⟨Z450,Z3761,Z450,Z450⟩,Z1309,Z1850,(R u56 Z2666 56)⟩,⟨⟨Z612,Z3925,Z612,Z612⟩,Z1414,(R u121 (R u106 Z2098 106) 121),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z830 65),Z4041,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1523,(R Z2274 u112 112),(R u56 (R u48 Z3278 48) 56)⟩⟩,⟨⟨⟨Z187,Z3579,Z187,Z187⟩,⟨(R u70 Z1093 70),(R (R Z4161 u53 53) u63 63),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u106 Z1733 106),(R u121 Z2529 121)⟩,⟨⟨Z503,Z3832,Z503,Z503⟩,Z1350,(R Z1901 u69 69),(R Z2699 u120 120)⟩,⟨⟨(R u6 Z647 6),Z3950,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1451 u31 31),(R u106 Z2161 106),Z3052⟩,⟨⟨Z873,Z4061,Z873,Z873⟩,Z1573,Z2306,Z3318⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3635,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u57 Z1226 57),Z1789,Z2570⟩,⟨⟨Z529,Z3868,Z529,Z529⟩,Z1376,(R u70 Z1941 70),Z2770⟩,⟨⟨Z682,Z3988,Z682,Z682⟩,(R Z1480 u125 125),Z2200,(R u57 Z3111 57)⟩,⟨⟨Z933,Z4081,Z933,Z933⟩,Z1615,Z2337,Z3357⟩⟩,⟨⟨⟨Z391,Z3672,Z391,Z391⟩,Z1280,Z1827,Z2630⟩,⟨⟨Z567,Z3905,Z567,Z567⟩,Z1392,(R u48 Z2022 48),(R u56 (R u55 Z2862 55) 56)⟩,⟨⟨(R (R Z760 u8 8) u15 15),Z4020,(R (R Z760 u8 8) u15 15),(R (R Z760 u8 8) u15 15)⟩,Z1502,Z2232,Z3200⟩,⟨⟨Z984,Z4103,Z984,Z984⟩,Z1636,Z2420,Z3434⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
