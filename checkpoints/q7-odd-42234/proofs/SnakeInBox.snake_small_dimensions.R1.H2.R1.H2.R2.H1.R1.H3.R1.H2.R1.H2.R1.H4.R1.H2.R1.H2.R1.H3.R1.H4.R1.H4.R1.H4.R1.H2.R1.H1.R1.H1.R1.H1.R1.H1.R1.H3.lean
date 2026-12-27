import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2409742 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3391869) (lf 548869) (lf 548869)) (lf 11611234469) (lf 14832771277) (lf 9298240007368016167084)) (node (node (lf 401425) (lf 16107044871) (lf 401425) (lf 401425)) (lf 93696104703966975552176150) (lf 122609976533143) (lf 8523800631)) (node (node (lf 6241361941) (lf 100067638165556) (lf 6241361941) (lf 6241361941)) (lf 106115557138605) (lf 9298154428528259072156) (lf 3227907)) (node (node (lf 88255274378863047984037892) (lf 126458065109076) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 5033746499) (lf 1603340847750594596) (lf 3490115))) (node (node (node (lf 565253) (lf 12214255621) (lf 565253) (lf 565253)) (lf 11879702695) (lf 16040730831) (lf 140203907735787)) (node (node (lf 46732801155093) (lf 14227767313) (lf 46732801155093) (lf 46732801155093)) (lf 35737953542169) (lf 6510288921) (lf 8255266875)) (node (node (lf 6375596059) (lf 12214403126) (lf 6375596059) (lf 6375596059)) (lf 34638576148511) (lf 123710025162911) (lf 3293453)) (node (node (lf 56628540137507) (lf 128657491050586) (lf 56628540137507) (lf 56628540137507)) (lf 97926090784102505085681668) (lf 130857454854310) (lf 3391829))) (node (node (node (lf 756683911430455428) (lf 15301910628) (lf 756683911430455428) (lf 756683911430455428)) (lf 106114751766697) (lf 1080978823360118928) (lf 9372022478413690945710)) (node (node (lf 100615582834835) (lf 17046683665) (lf 100615582834835) (lf 100615582834835)) (lf 106115288703129) (lf 1810525) (lf 2089087)) (node (node (lf 87046200935750735069642768) (lf 123157785346106) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 140200551866543) (lf 12986944728738600517712) (lf 3277089)) (node (node (lf 26940786663461) (lf 131956831289446) (lf 26940786663461) (lf 26940786663461)) (lf 127008023044291) (lf 129758144315562) (lf 3514795))) (node (node (node (lf 385041) (lf 12885426183) (lf 385041) (lf 385041)) (lf 11363464596172608782372) (lf 1531272257522401300) (lf 9445818464107210014896)) (node (node (lf 7969822190145161576596) (lf 138548666662936) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 68723839311931) (lf 139103322218715) (lf 141304359002305)) (node (node (lf 6644129827) (lf 138551351017536) (lf 6644129827) (lf 6644129827)) (lf 141300197744825) (lf 9445746397716005191840) (lf 3391797)) (node (lf 129204227498147) (lf 12175328513094859710530) (lf 68726792429613) (lf 3375473)))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 1335429) (lf 1335429)) (lf 12685025453) (lf 15906611405) (lf 1957999)) (node (node (lf 1450129) (lf 17046757502) (lf 1450129) (lf 1450129)) (lf 104465954168982) (lf 48934106603593) (lf 966712)) (node (node (lf 12684861595) (lf 116560312827956) (lf 12684861595) (lf 12684861595)) (lf 139101174472861) (lf 69825498701915) (lf 3416479)) (node (node (lf 99517413499043) (lf 139652204838996) (lf 99517413499043) (lf 99517413499043)) (lf 1614019) (lf 128108474179749) (lf 3211591))) (node (node (node (lf 1613957) (lf 12885991488) (lf 1613957) (lf 1613957)) (lf 12819226795) (lf 14966972615) (lf 132507192058063)) (node (node (lf 99516071190675) (lf 14630469649) (lf 99516071190675) (lf 99516071190675)) (lf 3825639449) (lf 123709622509721) (lf 1711436586065690684)) (node (node (lf 12819112095) (lf 123157516910646) (lf 12819112095) (lf 12819112095)) (lf 106115691405495) (lf 140202699612367) (lf 3244303)) (node (node (lf 100616656707747) (lf 125359358771296) (lf 100616656707747) (lf 100616656707747)) (lf 954875284410613892) (lf 128108608659625) (lf 3408215))) (node (node (node (lf 9887797121271134814212) (lf 16107044869) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8855234388183685070992) (lf 1745043) (lf 1657386792661942320)) (node (node (lf 118209782145171) (lf 100065759117336) (lf 118209782145171) (lf 118209782145171)) (lf 1531963) (lf 51133398294605) (lf 115457101795695841518534718)) (node (node (lf 106113677893785) (lf 131953878499386) (lf 106113677893785) (lf 106113677893785)) (lf 7084410014100092207262) (lf 141302345490653) (lf 3309861)) (node (node (lf 128104447402149) (lf 138554169589866) (lf 128104447402149) (lf 128104447402149)) (lf 44535120453701) (lf 68727060930667) (lf 3457381))) (node (node (node (lf 1302673) (lf 14227767303) (lf 1302673) (lf 1302673)) (lf 103916265447589) (lf 14832803989) (lf 9445818463007429755056)) (node (node (lf 50031738724379) (lf 102265856147496) (lf 50031738724379) (lf 50031738724379)) (lf 68723570860077) (lf 139103053766813) (lf 141304224686305)) (node (node (lf 11476983971) (lf 14630469704) (lf 11476983971) (lf 11476983971)) (lf 141300197728441) (lf 6913040483) (lf 3408183)) (node (lf 129205167022243) (lf 5436448843) (lf 139104127639781) (lf 3482023)))) (node (node (node (node (lf 1597575) (lf 3441023) (lf 1597575) (lf 1597575)) (lf 15906349229) (lf 6376005711) (lf 69826572574799)) (node (node (lf 1237139) (lf 11275477032) (lf 1237139) (lf 1237139)) (lf 1515577) (lf 6510288983) (lf 8523849851)) (node (node (lf 12684861589) (lf 125356405981236) (lf 12684861589) (lf 12684861589)) (lf 9298023808194401632412) (lf 69825364451407) (lf 3547567)) (node (node (lf 125905692598437) (lf 126458199326806) (lf 125905692598437) (lf 125905692598437)) (lf 1613893) (lf 129757741613220) (lf 3457353))) (node (node (node (lf 581639) (lf 14228168788) (lf 581639) (lf 581639)) (lf 16040583343) (lf 1712209) (lf 140203773485287)) (node (node (lf 117110136316053) (lf 15301640209) (lf 117110136316053) (lf 117110136316053)) (lf 3825541145) (lf 123159866671256) (lf 141304224653533)) (node (node (lf 14966579355) (lf 131953610063926) (lf 14966579355) (lf 14966579355)) (lf 106115691372719) (lf 8265145767599913156766) (lf 3227925)) (node (node (lf 127005875314855) (lf 138553498501216) (lf 127005875314855) (lf 127005875314855)) (lf 47833655337027) (lf 131957033566376) (lf 3359067))) (node (node (node (lf 1286277) (lf 1187975) (lf 1286277) (lf 1286277)) (lf 3557187619) (lf 1794243) (lf 132507192107185)) (node (node (lf 7896026205551422750854) (lf 116558433779736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 94905178124557991190806554) (lf 68725718605853) (lf 140203773386943)) (node (node (lf 8264866511433774596240) (lf 116561118134336) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738356260913) (lf 123709890961617) (lf 3195179)) (node (node (lf 8560118005452542083208) (lf 139654889193596) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12101460473106039095364) (lf 68726792478797) (lf 3424615))) (node (node (node (lf 1433735) (lf 14630469639) (lf 1433735) (lf 1433735)) (lf 101167217803412) (lf 52232775721031) (lf 811059)) (node (node (lf 120409073885339) (lf 117659019165736) (lf 120409073885339) (lf 120409073885339)) (lf 68723570810909) (lf 139103322218701) (lf 1157564759124345056)) (node (node (lf 29139809902627) (lf 15704342600) (lf 29139809902627) (lf 29139809902627)) (lf 7121298999747529801888) (lf 7181492323) (lf 3391803)) (node (lf 1417261) (lf 6241755205) (lf 139104396091621) (lf 3473779)))) (node (node (node (node (lf 873787397950718084) (lf 10201636888) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228243499) (lf 7449862223) (lf 61030076833839)) (node (node (lf 29139004465171) (lf 12885426193) (lf 29139004465171) (lf 29139004465171)) (lf 4362543159) (lf 5973385289) (lf 8523833451)) (node (node (lf 1302559) (lf 138550545711156) (lf 1302559) (lf 1302559)) (lf 35738356244511) (lf 105784551419033653416149022) (lf 3178765)) (node (node (lf 8412490009117514285188) (lf 139652339056726) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 55531042021443) (lf 13208400238163494748198) (lf 3178833))) (node (node (node (lf 1630343) (lf 14630821978) (lf 1630343) (lf 1630343)) (lf 91880723694654925561987088) (lf 132505178595533) (lf 140203773485231)) (node (node (lf 1237015) (lf 15704662122) (lf 1237015) (lf 1237015)) (lf 106115288719529) (lf 12765696389844770185242) (lf 140754468831420)) (node (node (lf 1318945) (lf 12482838586) (lf 1318945) (lf 1318945)) (lf 140200686117023) (lf 53332690051153) (lf 3195163)) (node (node (lf 127005875364007) (lf 131956697071716) (lf 127005875364007) (lf 127005875364007)) (lf 56630687883331) (lf 109412288176133265261609002) (lf 3318163))) (node (node (node (lf 1679517) (lf 12080701492) (lf 1679517) (lf 1679517)) (lf 3959840787) (lf 51133264076821) (lf 141303419347177)) (node (node (lf 119307280507029) (lf 125354526933016) (lf 119307280507029) (lf 119307280507029)) (lf 103366643761306) (lf 68725718556701) (lf 1153061708313116862)) (node (node (lf 2885984291) (lf 125357211287616) (lf 2885984291) (lf 2885984291)) (lf 11806208974138999439392) (lf 141302345441441) (lf 3211569)) (node (lf 58826892337187) (lf 58829979623499) (lf 62129722662957) (lf 3441003))) (node (node (node (lf 1695919) (lf 15301640199) (lf 1695919) (lf 1695919)) (lf 34638441930803) (lf 14564384967) (lf 974935)) (node (node (lf 1286173) (lf 126455112319016) (lf 1286173) (lf 1286173)) (lf 103916399665309) (lf 9298167940976811344076) (lf 3162371)) (node (node (lf 55528357437477) (lf 117661971955796) (lf 55528357437477) (lf 55528357437477)) (lf 9445602264933327044768) (lf 7181459491) (lf 3408193)) (node (lf 7315267629) (lf 13758980293) (lf 139104396091565) (lf 3449251))))) (node (node (node (node (node (lf 286739) (lf 3416479) (lf 286739) (lf 286739)) (lf 12684992683) (lf 15906513101) (lf 8855504637150434525356)) (node (node (lf 663569) (lf 16107233392) (lf 663569) (lf 663569)) (lf 101717107859607) (lf 999917878962077846) (lf 7986798679)) (node (node (lf 6241624093) (lf 102266661453876) (lf 6241624093) (lf 6241624093)) (lf 106115557138589) (lf 9298167940976408625308) (lf 3260675)) (node (node (lf 95119098552483) (lf 128657088397396) (lf 95119098552483) (lf 95119098552483)) (lf 11880144576919061954627) (lf 1603336999258325028) (lf 3195205))) (node (node (node (lf 1122437) (lf 12214902838) (lf 1122437) (lf 1122437)) (lf 12819243183) (lf 13893198023) (lf 132507192090831)) (node (node (lf 46732801187861) (lf 14228267092) (lf 46732801187861) (lf 46732801187861)) (lf 4362543157) (lf 5973286937) (lf 8255135803)) (node (node (lf 6375858207) (lf 116560447045686) (lf 6375858207) (lf 6375858207)) (lf 69823216705591) (lf 140202833862863) (lf 3326221)) (node (node (lf 56628540203047) (lf 131956025983066) (lf 56628540203047) (lf 56628540203047)) (lf 125907840311491) (lf 127558852591782) (lf 3424597))) (node (node (node (lf 237585) (lf 15435874309) (lf 237585) (lf 237585)) (lf 132504104607917) (lf 1761493) (lf 1974385)) (node (node (lf 100615985504407) (lf 17046839422) (lf 100615985504407) (lf 100615985504407)) (lf 101716973658265) (lf 53332555817045) (lf 14093884496544902529118)) (node (node (lf 106113677910169) (lf 125356808634426) (lf 106113677910169) (lf 106113677910169)) (lf 140200551866527) (lf 12986944728738600517664) (lf 3506467)) (node (node (lf 31339370061863) (lf 138553901154406) (lf 31339370061863) (lf 31339370061863)) (lf 127008023109831) (lf 130857655943338) (lf 3375461))) (node (node (node (lf 647185) (lf 12886007872) (lf 647185) (lf 647185)) (lf 11363464596172608782356) (lf 14832836821) (lf 8892402629997261095088)) (node (node (lf 7969822186296669536392) (lf 139648178307096) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33539064504365) (lf 123709890977949) (lf 141304358904033)) (node (node (lf 87650737709102135901454371) (lf 139650862661696) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115691323553) (lf 9445746397716005126304) (lf 3424565)) (node (lf 102816082649251) (lf 129207314784459) (lf 110016382146554406048989228) (lf 3408241)))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 1597573) (lf 1597573)) (lf 15906250925) (lf 8707854109071898132676) (lf 62129856929895)) (node (node (lf 1712273) (lf 10200743953) (lf 1712273) (lf 1712273)) (lf 101167352037526) (lf 5973401685) (lf 7919566904)) (node (node (lf 14832345243) (lf 117659824472116) (lf 14832345243) (lf 14832345243)) (lf 139100905971885) (lf 69825498701911) (lf 3449251)) (node (node (lf 125905692565667) (lf 119861129461846) (lf 125905692565667) (lf 125905692565667)) (lf 13624729795) (lf 129757943210180) (lf 3342663))) (node (node (node (lf 73735) (lf 589829) (lf 73735) (lf 73735)) (lf 16040452267) (lf 16040714439) (lf 132507192058031)) (node (node (lf 117110136283283) (lf 14630920282) (lf 117110136283283) (lf 117110136283283)) (lf 35737953443865) (lf 123709622493337) (lf 1711436586065559612)) (node (node (lf 14966595743) (lf 125356540198966) (lf 14966595743) (lf 14966595743)) (lf 106115691405487) (lf 140202699612319) (lf 3260687)) (node (node (lf 127004935774371) (lf 126458870415456) (lf 127004935774371) (lf 127004935774371)) (lf 1026932878448541828) (lf 132506789404841) (lf 3424599))) (node (node (node (lf 1286289) (lf 16107217008) (lf 1286289) (lf 1286289)) (lf 8855301943827497320592) (lf 1794263) (lf 1657386792527724592)) (node (node (lf 118209782210711) (lf 102264782405656) (lf 118209782210711) (lf 118209782210711)) (lf 94905178124558541550665770) (lf 68725718605909) (lf 141304358887647)) (node (node (lf 123708011454621) (lf 138550948364346) (lf 123708011454621) (lf 123708011454621)) (lf 9371810785588751483038) (lf 123710025212065) (lf 3227943)) (node (node (lf 128104447385737) (lf 139653681234026) (lf 128104447385737) (lf 128104447385737)) (lf 48933166964805) (lf 68726792478821) (lf 3506533))) (node (node (node (lf 1433745) (lf 14228185172) (lf 1433745) (lf 1433745)) (lf 103916265447573) (lf 121510599237829) (lf 1007735)) (node (node (lf 50031738740763) (lf 105564391079976) (lf 50031738740763) (lf 50031738740763)) (lf 68723570860061) (lf 123709890928845) (lf 141304224686273)) (node (node (lf 93469629776035) (lf 15033172040) (lf 93469629776035) (lf 93469629776035)) (lf 106115557105825) (lf 7181475939) (lf 3424567)) (node (lf 837765199746654370) (lf 6241755211) (lf 130307900350669) (lf 3359091)))) (node (node (node (node (lf 1335443) (lf 3473791) (lf 1335443) (lf 1335443)) (lf 1433647) (lf 7449747535) (lf 69826572574767)) (node (node (lf 1220629) (lf 12080783412) (lf 1220629) (lf 1220629)) (lf 35737953558581) (lf 5973401673) (lf 8389615723)) (node (node (lf 14832345237) (lf 126455917625396) (lf 14832345237) (lf 14832345237)) (lf 9298010295745849426076) (lf 69825364451359) (lf 3383707)) (node (node (lf 125906229469349) (lf 128657222615126) (lf 125906229469349) (lf 125906229469349)) (lf 46734143692867) (lf 1892455) (lf 3490121))) (node (node (node (lf 1122439) (lf 14362001413) (lf 1122439) (lf 1122439)) (lf 1450033) (lf 62128917192777) (lf 131407411994831)) (node (node (lf 117110136348821) (lf 15302008932) (lf 117110136348821) (lf 117110136348821)) (lf 106115288719541) (lf 1794139) (lf 141304224653501)) (node (node (lf 12819095703) (lf 138550679928886) (lf 12819095703) (lf 12819095703)) (lf 106115691372703) (lf 9371950412022486253726) (lf 3277077)) (node (node (lf 100617059360931) (lf 139653010145376) (lf 100617059360931) (lf 100617059360931)) (lf 56629748359235) (lf 1925227) (lf 3391835))) (node (node (node (lf 1417349) (lf 10200743943) (lf 1417349) (lf 1417349)) (lf 3557187603) (lf 1794195) (lf 141303419363561)) (node (node (lf 1253401) (lf 117657945423896) (lf 1253401) (lf 1253401)) (lf 105015911211163) (lf 68725987057749) (lf 140754603065566)) (node (node (lf 8265006124671624773776) (lf 117660629778496) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738222010417) (lf 141302345474265) (lf 3244331)) (node (lf 8560118009301034123400) (lf 12101460469257547055112) (lf 68726792478765) (lf 3457383))) (node (node (node (lf 1695879) (lf 14630838362) (lf 1695879) (lf 1695879)) (lf 103366241058964) (lf 12618104422856315822150) (lf 1666398940256026674)) (node (node (lf 120409073901723) (lf 119858042454056) (lf 120409073901723) (lf 120409073901723)) (lf 106115557187765) (lf 139103322218653) (lf 1157564759124345024)) (node (node (lf 55528088969251) (lf 16107044936) (lf 55528088969251) (lf 55528088969251)) (lf 9445602264933595545776) (lf 6913024067) (lf 3522875)) (node (lf 3020251173) (lf 7315497029) (lf 132507057823949) (lf 3506547)))) (node (node (node (node (lf 73733) (lf 11275378728) (lf 73733) (lf 73733)) (lf 4228243495) (lf 14027448523) (lf 69826438291535)) (node (node (lf 46732801122323) (lf 12886089792) (lf 46732801122323) (lf 46732801122323)) (lf 3825655849) (lf 5973385241) (lf 8523833435)) (node (node (lf 2214846491) (lf 139650057355316) (lf 2214846491) (lf 2214846491)) (lf 69823350956091) (lf 123710025195735) (lf 3195149)) (node (node (lf 8412526040113757855876) (lf 123159932829786) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 55530505183301) (lf 13208400242012120989734) (lf 3211601))) (node (node (node (lf 1122313) (lf 15033171973) (lf 1122313) (lf 1122313)) (lf 91882494649641645356941328) (lf 132506252353743) (lf 140203773452495)) (node (node (lf 47832446984211) (lf 16107044881) (lf 47832446984211) (lf 47832446984211)) (lf 106115288719513) (lf 122610379350171) (lf 140754468700348)) (node (node (lf 53330676293661) (lf 116560715481146) (lf 53330676293661) (lf 53330676293661)) (lf 105015911309487) (lf 53332690018385) (lf 3277083)) (node (node (lf 6715398561535624495238) (lf 138553766936676) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 56630687948871) (lf 131407546245291) (lf 3342687))) (node (node (node (lf 1679533) (lf 12214255623) (lf 1679533) (lf 1679533)) (lf 1482805) (lf 48933972254741) (lf 132507057660081)) (node (node (lf 119309428007063) (lf 126454038577176) (lf 119309428007063) (lf 119309428007063)) (lf 104466155389082) (lf 105180088500219139439820828) (lf 140203706269886)) (node (node (lf 6644080675) (lf 126456722931776) (lf 6644080675) (lf 6644080675)) (lf 106115691421873) (lf 141302345375905) (lf 3309873)) (node (lf 58827831877675) (lf 58829979639883) (lf 68727060930637) (lf 3457387))) (node (node (node (lf 927837191354318982) (lf 15435874311) (lf 927837191354318982) (lf 927837191354318982)) (lf 34638441930791) (lf 122610110881943) (lf 974903)) (node (node (lf 1946378261) (lf 128654135607336) (lf 1946378261) (lf 1946378261)) (lf 139100906021045) (lf 8265136760400524181660) (lf 3187075)) (node (node (lf 55528894308389) (lf 119860995244116) (lf 55528894308389) (lf 55528894308389)) (lf 9445602263833815416992) (lf 1876069) (lf 3440961)) (node (lf 4094009381) (lf 14832738507) (lf 139104127590605) (lf 3187075))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3441021) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218155) (lf 14832738501) (lf 9298240007368015970476)) (node (node (lf 1187977) (lf 16912539772) (lf 1187977) (lf 1187977)) (lf 105015642742935) (lf 1777753) (lf 7986798647)) (node (node (lf 10805813403) (lf 105565196386356) (lf 10805813403) (lf 10805813403)) (lf 139101174472885) (lf 1826911) (lf 3293443)) (node (node (lf 99517145063587) (lf 131955623329876) (lf 99517145063587) (lf 99517145063587)) (lf 13356277955) (lf 1603340847750348836) (lf 3293509))) (node (node (node (lf 1220741) (lf 12483338298) (lf 1220741) (lf 1220741)) (lf 16040468655) (lf 14966972619) (lf 132507192090799)) (node (node (lf 83417800140907063963435012) (lf 14362001425) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 31339638497305) (lf 123709622509781) (lf 2072701)) (node (node (lf 10805829787) (lf 117659958689846) (lf 10805829787) (lf 10805829787)) (lf 69823216705583) (lf 140202833862815) (lf 3162383)) (node (node (lf 88858040197222780681601030) (lf 138553095848026) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 125908377182403) (lf 130857387475110) (lf 3473749))) (node (node (node (lf 368657) (lf 15436128358) (lf 368657) (lf 368657)) (lf 132504104607913) (lf 1794261) (lf 1657386792662171728)) (node (node (lf 118208171548823) (lf 92369177608216) (lf 118208171548823) (lf 118208171548823)) (lf 106115288604825) (lf 68725987057755) (lf 14093884496544902529086)) (node (node (lf 123705863954585) (lf 126456320278586) (lf 123705863954585) (lf 123705863954585)) (lf 140200551833775) (lf 12986944727638820388896) (lf 3522851)) (node (node (lf 31339370061861) (lf 139653412798566) (lf 31339370061861) (lf 31339370061861)) (lf 963883583311200390) (lf 1941613) (lf 3391845))) (node (node (node (lf 385055) (lf 589831) (lf 385055) (lf 385055)) (lf 11363446580124630417428) (lf 14564368533) (lf 9445818464107209818288)) (node (node (lf 7969822190145161576584) (lf 98967321215016) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33539064504349) (lf 139103053766869) (lf 141304358904001)) (node (node (lf 11208532131) (lf 14227767368) (lf 11208532131) (lf 11208532131)) (lf 141300197744801) (lf 9445746397715736690848) (lf 3473717)) (node (lf 129204361715875) (lf 129207314800843) (lf 132507057873125) (lf 3441009)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (lf 12684992677) (lf 1695823) (lf 69826572574827)) (node (node (lf 1812111379) (lf 10201735192) (lf 1812111379) (lf 1812111379)) (lf 855785096552431766) (lf 48934106603545) (lf 7919566904)) (node (node (lf 12684894365) (lf 119858847760436) (lf 12684894365) (lf 12684894365)) (lf 139100905971869) (lf 69825364451415) (lf 3482023)) (node (node (lf 125906229436579) (lf 123159664394326) (lf 125906229436579) (lf 125906229436579)) (lf 1630403) (lf 129757943210148) (lf 3408201))) (node (node (node (lf 188423) (lf 1089608) (lf 188423) (lf 188423)) (lf 12819226791) (lf 16040845519) (lf 140203907735759)) (node (node (lf 99516339658901) (lf 15033171985) (lf 99516339658901) (lf 99516339658901)) (lf 4362543145) (lf 123159866687700) (lf 14020088513050138345532)) (node (node (lf 10671579287) (lf 126456051843126) (lf 10671579287) (lf 10671579287)) (lf 106115691405471) (lf 140202699579599) (lf 3326223)) (node (node (lf 100617059377319) (lf 128657893703776) (lf 100617059377319) (lf 100617059377319)) (lf 1026937276495052932) (lf 132506789388457) (lf 3473751))) (node (node (node (lf 1417361) (lf 16912523388) (lf 1417361) (lf 1417361)) (lf 3691421747) (lf 1761475) (lf 141303419363565)) (node (node (lf 6715326495144419672198) (lf 105563317338136) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 94905178124558541550665754) (lf 51133398294557) (lf 141304358887615)) (node (node (lf 123708011454617) (lf 139650460008506) (lf 123708011454617) (lf 123708011454617)) (lf 9371806279240076607646) (lf 123710025179297) (lf 3424553)) (node (node (lf 6789194545579406164104) (lf 138554572243056) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 48933703852103) (lf 59930565189709) (lf 3359079))) (node (node (node (lf 1695889) (lf 14362001415) (lf 1695889) (lf 1695889)) (lf 103366442524836) (lf 990910679573102740) (lf 974947)) (node (node (lf 50031738707987) (lf 11274879016) (lf 50031738707987) (lf 50031738707987)) (lf 68723839311925) (lf 139103322218709) (lf 141304224555201)) (node (node (lf 1351717) (lf 15301640264) (lf 1351717) (lf 1351717)) (lf 141300197728433) (lf 6778806339) (lf 3473719)) (node (lf 1053937981860438178) (lf 5436448837) (lf 139104127639757) (lf 3391859)))) (node (node (node (node (lf 1597587) (lf 1106053) (lf 1597587) (lf 1597587)) (lf 3288719399) (lf 5302214727) (lf 69826438324327)) (node (node (lf 29138736029715) (lf 12214255633) (lf 29138736029715) (lf 29138736029715)) (lf 3825655861) (lf 5973401625) (lf 8389615707)) (node (node (lf 14832607389) (lf 128654940913716) (lf 14832607389) (lf 14832607389)) (lf 1564735) (lf 69825364418639) (lf 3211529)) (node (node (lf 125906229502117) (lf 131955757547606) (lf 125906229502117) (lf 125906229502117)) (lf 55530236715075) (lf 13208400242012121219142) (lf 3162443))) (node (node (node (lf 1237127) (lf 14362386518) (lf 1237127) (lf 1237127)) (lf 62126769446959) (lf 101553310987325458780586000) (lf 131407411994799)) (node (node (lf 7822122132367603810436) (lf 15435874321) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 101717107974313) (lf 52233044189259) (lf 139104127525053)) (node (node (lf 14966579351) (lf 139650191573046) (lf 14966579351) (lf 14966579351)) (lf 140200686117047) (lf 1843297) (lf 3277079)) (node (node (lf 127005338427555) (lf 126459138850916) (lf 127005338427555) (lf 127005338427555)) (lf 56630151028807) (lf 59930565173291) (lf 3440987))) (node (node (node (lf 1679493) (lf 10201653272) (lf 1679493) (lf 1679493)) (lf 3959873587) (lf 1744981) (lf 132507192074449)) (node (node (lf 48930482233365) (lf 119856968712216) (lf 48930482233365) (lf 48930482233365)) (lf 104466222637226) (lf 68725987057693) (lf 140754603065534)) (node (node (lf 1335331) (lf 119859653066816) (lf 1335331) (lf 1335331)) (lf 11806208975238779568176) (lf 123709890896033) (lf 3309867)) (node (lf 1400875) (lf 12101460473106039078920) (lf 68727060930661) (lf 3359083))) (node (node (node (lf 1433759) (lf 15033171975) (lf 1433759) (lf 1433759)) (lf 846777897163456660) (lf 12618104422856315822102) (lf 1040503)) (node (node (lf 981871590655615122) (lf 123156577386536) (lf 981871590655615122) (lf 981871590655615122)) (lf 139101174472891) (lf 139103053717709) (lf 1157564759124213952)) (node (node (lf 55528894275619) (lf 16912449608) (lf 55528894275619) (lf 55528894275619)) (lf 9445602264933595545760) (lf 6913024035) (lf 3350935)) (node (lf 4094009387) (lf 7315628109) (lf 132507057823917) (lf 3539315)))) (node (node (node (node (lf 172037) (lf 12080021509) (lf 172037) (lf 172037)) (lf 7449468967) (lf 14027448519) (lf 69826438291503)) (node (node (lf 29139004497941) (lf 589841) (lf 29139004497941) (lf 29139004497941)) (lf 3825655833) (lf 6510288969) (lf 8523833403)) (node (node (lf 4228128799) (lf 102266795671606) (lf 4228128799) (lf 4228128799)) (lf 69823350956087) (lf 123710025162959) (lf 3244301)) (node (node (lf 1368103) (lf 125358956118106) (lf 1368103) (lf 1368103)) (lf 55531042054213) (lf 131407277777095) (lf 3342673))) (node (node (node (lf 79790579942186610048679940) (lf 15033475168) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 106114751783081) (lf 132506252353741) (lf 140203773452463)) (node (node (lf 47832447049751) (lf 16107315312) (lf 47832447049751) (lf 47832447049751)) (lf 101717107875993) (lf 14967070923) (lf 1153060608667254972)) (node (node (lf 53330676293657) (lf 117660227125306) (lf 53330676293657) (lf 53330676293657)) (lf 105015911309471) (lf 53332690018337) (lf 3178785)) (node (node (lf 8486285992611741450374) (lf 139653278580836) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 98530627489893313900199942) (lf 130857723322570) (lf 3408225))) (node (node (node (lf 918828892453732484) (lf 12214919222) (lf 918828892453732484) (lf 918828892453732484)) (lf 31339638579237) (lf 1531274456747122756) (lf 132506789224625)) (node (node (lf 6789122479188201341064) (lf 128653061865496) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1548349) (lf 123709890978005) (lf 141304359002353)) (node (node (lf 2886000675) (lf 128655746220096) (lf 2886000675) (lf 2886000675)) (lf 106115691421857) (lf 9445746397716005191888) (lf 3326257)) (node (lf 58827831861283) (lf 58829979607107) (lf 68727060930605) (lf 3342701))) (node (node (node (lf 139273) (lf 15436144742) (lf 139273) (lf 139273)) (lf 31339772698647) (lf 14967038103) (lf 8523800679)) (node (node (lf 6241361947) (lf 138549740404776) (lf 6241361947) (lf 6241361947)) (lf 139100906021037) (lf 9298167940976811344028) (lf 3195139)) (node (node (lf 55528894341157) (lf 123159530176596) (lf 55528894341157) (lf 55528894341157)) (lf 1597507) (lf 59930162520101) (lf 3522881)) (node (lf 7315234853) (lf 15906480331) (lf 139104127590573) (lf 3219847))))) (node (node (node (node (node (lf 1204357) (lf 3473789) (lf 1204357) (lf 1204357)) (lf 11879686309) (lf 15906480325) (lf 9298226494919463764140)) (node (node (lf 1319057) (lf 17046683655) (lf 1319057) (lf 1319057)) (lf 104465954168998) (lf 53332287348821) (lf 966744)) (node (node (lf 10537361557) (lf 12080185396) (lf 10537361557) (lf 10537361557)) (lf 139101174472877) (lf 53332690034775) (lf 3350935)) (node (node (lf 125905424130211) (lf 138552693194836) (lf 125905424130211) (lf 125905424130211)) (lf 13624713411) (lf 130307766132901) (lf 3162439))) (node (node (node (lf 1351813) (lf 12885426181) (lf 1351813) (lf 1351813)) (lf 11745452199) (lf 16040714443) (lf 140203907735783)) (node (node (lf 83418980732527781374738436) (lf 14362484822) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3825639465) (lf 119311441764505) (lf 1711436586065690716)) (node (node (lf 10805829783) (lf 119858981978166) (lf 10805829783) (lf 10805829783)) (lf 69823216705567) (lf 140202699612375) (lf 3211535)) (node (node (lf 96218610196643) (lf 139652607492186) (lf 96218610196643) (lf 96218610196643)) (lf 125908377247941) (lf 132506789404901) (lf 3490133))) (node (node (node (lf 630801) (lf 15704563818) (lf 630801) (lf 630801)) (lf 7084346957107568115856) (lf 1745091) (lf 1657386792662171696)) (node (node (lf 118209782161559) (lf 98966247473176) (lf 118209782161559) (lf 118209782161559)) (lf 864792845361676440) (lf 53332555816989) (lf 14093884496544902398014)) (node (node (lf 123708011454623) (lf 128655343566906) (lf 123708011454623) (lf 123708011454623)) (lf 140200551833759) (lf 123710025212121) (lf 3227941)) (node (node (lf 10920724719606218145800) (lf 131957099724906) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1035941177349128326) (lf 62129722712165) (lf 3424613))) (node (node (node (lf 9961593105864873607174) (lf 1105992) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11363464594523139899412) (lf 14832804037) (lf 9445818464106941382832)) (node (node (lf 7969822190145161560200) (lf 100066832859176) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 68723570860085) (lf 139103053766861) (lf 141304358772929)) (node (node (lf 11476967587) (lf 14362001480) (lf 11476967587) (lf 11476967587)) (lf 106115557171361) (lf 9445746396616225063072) (lf 3506485)) (node (lf 129205167055019) (lf 981897982156300482) (lf 139104396091627) (lf 3457393)))) (node (node (node (node (lf 1335431) (lf 3408255) (lf 1335431) (lf 1335431)) (lf 15906218149) (lf 5436465223) (lf 69826572574823)) (node (node (lf 10403111059) (lf 11274616849) (lf 10403111059) (lf 10403111059)) (lf 104465886920854) (lf 53332287348809) (lf 720952)) (node (node (lf 14832378013) (lf 123157382692916) (lf 14832378013) (lf 14832378013)) (lf 7084401006900703232156) (lf 52232909938719) (lf 3514795)) (node (node (lf 99517413531813) (lf 125358687682646) (lf 99517413531813) (lf 99517413531813)) (lf 1663171) (lf 127558718357668) (lf 3424585))) (node (node (node (lf 319495) (lf 14227767301) (lf 319495) (lf 319495)) (lf 16040452263) (lf 8781650092566125297862) (lf 140203907735727)) (node (node (lf 117108525703317) (lf 15033573472) (lf 117108525703317) (lf 117108525703317)) (lf 4362543129) (lf 119311374647448) (lf 1711436585126035516)) (node (node (lf 12819095707) (lf 128655075131446) (lf 12819095707) (lf 12819095707)) (lf 140200686117051) (lf 140202699579551) (lf 3178773)) (node (node (lf 127005338443943) (lf 131956428636256) (lf 127005338443943) (lf 127005338443943)) (lf 1630279) (lf 131957033582760) (lf 3490135))) (node (node (node (lf 1679505) (lf 17046741118) (lf 1679505) (lf 1679505)) (lf 3959857203) (lf 1761427) (lf 132507192107217)) (node (node (lf 7895918115861830975622) (lf 10201137176) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 94905178115550791936065562) (lf 68725718605901) (lf 141304358756543)) (node (node (lf 7084274890716363292816) (lf 12885491776) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1581121) (lf 123710025113761) (lf 3162411)) (node (node (lf 8560118009301034123428) (lf 139654083887216) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 48933703852101) (lf 59930565189677) (lf 3408231))) (node (node (node (lf 1302663) (lf 14362402902) (lf 1302663) (lf 1302663)) (lf 103366442524820) (lf 1761367) (lf 974899)) (node (node (lf 10404368998033204142098) (lf 116559507521576) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723570810925) (lf 123709890928797) (lf 141303419248833)) (node (node (lf 24741763391523) (lf 15435874376) (lf 24741763391523) (lf 24741763391523)) (lf 141300197728417) (lf 6778806307) (lf 3359035)) (node (lf 1053944579064430763) (lf 6241787981) (lf 139104127639725) (lf 3424627)))) (node (node (node (node (lf 1597603) (lf 1187973) (lf 1597603) (lf 1597603)) (lf 4228259887) (lf 6375989319) (lf 61030076833871)) (node (node (lf 46730922074131) (lf 12215001142) (lf 46730922074131) (lf 46730922074131)) (lf 35737953558569) (lf 6510288981) (lf 8389615675)) (node (node (lf 8117414157133615939732) (lf 131953475846196) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738356244535) (lf 69825364418591) (lf 3227913)) (node (node (lf 6641602578041397330052) (lf 138552827412566) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 55530505150531) (lf 13208400242012121219110) (lf 3342667))) (node (node (node (lf 1368199) (lf 14630469637) (lf 1368199) (lf 1368199)) (lf 62126769446953) (lf 101553901350691461298487312) (lf 140203773485263)) (node (node (lf 7822230220957683957892) (lf 15436226662) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 101717107974297) (lf 12765696389844770185290) (lf 140754468831452)) (node (node (lf 14966841503) (lf 105565599039546) (lf 14966841503) (lf 14966841503)) (lf 140200686117039) (lf 53332690051161) (lf 3162395)) (node (node (lf 127005875298467) (lf 128658162139236) (lf 127005875298467) (lf 127005875298467)) (lf 56630687899719) (lf 109412288176133265261609034) (lf 3277149))) (node (node (node (lf 1417373) (lf 11275395112) (lf 1417373) (lf 1417373)) (lf 3959840803) (lf 51133264076869) (lf 132507192074417)) (node (node (lf 84122774184073) (lf 123155503644696) (lf 84122774184073) (lf 84122774184073)) (lf 104466222637210) (lf 68725718556749) (lf 140754602934462)) (node (node (lf 2617548835) (lf 123158187999296) (lf 2617548835) (lf 2617548835)) (lf 11806208975238779568160) (lf 141302345441489) (lf 3178801)) (node (lf 58827026571307) (lf 1663051) (lf 62129722662989) (lf 3391851))) (node (node (node (lf 1695903) (lf 15033491552) (lf 1695903) (lf 1695903)) (lf 1499191) (lf 12618104419557713690646) (lf 974951)) (node (node (lf 981886983952621714) (lf 125355600674856) (lf 981886983952621714) (lf 981886983952621714)) (lf 103916399665325) (lf 139103053717661) (lf 1157563658807279808)) (node (node (lf 29140078370853) (lf 17046683720) (lf 29140078370853) (lf 29140078370853)) (lf 9445602264933595480224) (lf 7181459523) (lf 3375425)) (node (lf 7315234859) (lf 14027432139) (lf 139104396091597) (lf 3252619)))) (node (node (node (node (lf 303109) (lf 12080685108) (lf 303109) (lf 303109)) (lf 11879702699) (lf 14966989007) (lf 132507192090855)) (node (node (lf 46731190542357) (lf 1187912) (lf 46731190542357) (lf 46731190542357)) (lf 35737953542185) (lf 53332287234073) (lf 8255266907)) (node (node (lf 4228112411) (lf 105565330604086) (lf 4228112411) (lf 4228112411)) (lf 69823350956063) (lf 140202833862871) (lf 3260685)) (node (node (lf 56628540153895) (lf 126458467762266) (lf 56628540153895) (lf 56628540153895)) (lf 55531042086981) (lf 130857454854342) (lf 3375445))) (node (node (node (lf 684626317392527492) (lf 15301640197) (lf 684626317392527492) (lf 684626317392527492)) (lf 132504104607919) (lf 1008921229322190992) (lf 8855513644349823500462)) (node (node (lf 84022336846697872777953286) (lf 16912621692) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 106115288703145) (lf 14967070875) (lf 139104060407996)) (node (node (lf 87045020344130017658339344) (lf 119859250413626) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 140200551866551) (lf 53332555800657) (lf 3211553)) (node (node (lf 1384489) (lf 128658296356966) (lf 1384489) (lf 1384489)) (lf 127007486173379) (lf 130857723322538) (lf 3440993))) (node (node (node (lf 253969) (lf 12483354682) (lf 253969) (lf 253969)) (lf 31339638464533) (lf 1531274456747122708) (lf 9445818464107210014928)) (node (node (lf 7969714099905612644488) (lf 131951596797976) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35738222026805) (lf 123709890977997) (lf 141304359002337)) (node (node (lf 6644097059) (lf 131954281152576) (lf 6644097059) (lf 6644097059)) (lf 141300197744829) (lf 8302034753247350751392) (lf 3375413)) (node (lf 10994736874783114616866) (lf 12175256455500821782594) (lf 68726792429645) (lf 3285391))) (node (node (node (lf 270353) (lf 15704580202) (lf 270353) (lf 270353)) (lf 93696104730989123407855654) (lf 14430036119) (lf 8523800663)) (node (node (lf 2214830101) (lf 139649252048936) (lf 2214830101) (lf 2214830101)) (lf 139100906021021) (lf 9298167940976811278492) (lf 3219847)) (node (node (lf 88253503491431971867082756) (lf 125358553464916) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4765294659) (lf 1603340847750594628) (lf 3547567)) (node (lf 11879686315) (lf 14027432133) (lf 9298240007368016167116) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p2409742 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x140e581804f0096140c28d85008f531ea440187ec890f121c53c4b05810e021414882af01ca2232581c8a3114e21462458a7881a3021c042806910a2033c06882b701cd2c0633c8aff89161a3257ec39d08b92bee30686c295af129c56b4add81120214148829d15b92be60db85a495ef138435d4af58dba1ae23bec6dd0d6d1c46388877c95e718542ca49f993f21f1a578c67b112e19dc45b8291055a2244577c089010a06c40e64aed8c2a165a575c39b0afd2ba614d8a4295cf15ac2e6839f0afd2b96158868e95c715ac2e3857e8dfb1ff437e47278e4e019a570c2910d1d2b46044808705460a54568889a813b02741314adf8546093c16f82609453022c04486dd14511c6638c804895bb074c0d8889695b70e742bf4ad985521a3a37dc2af0d151be637d86f895af29e44534ad59512230a569c48514f12b4644b8acf866a0de2566c2ed0d552b2e05082628e1715fc3e3870b100a1a9a564c39d0afe1f2422e4ac783b6077425c84b701d203b41ee83d9141528e651c85808f2b1fec3ca428382ca0a0c1384a4d8dd62b1c51f85f714992b1e35d86b909ee29d253bc43d14ed2b1615c8ac38362074a51fc309147d2b0620183ff0b152afe22584430a012af615c828695732ae455dc4f10bf61ada55cca4f0d6e1ae42798a3e956f1b4c36b833907c5181e204805d09e6181a55ac40507512ace18486ba95630cd436b4aaf860a09ba556c2a70d1d2aae156868e95530ab434447d58c561f52553c49314f12a962498a2e94b3043c2048a58954709141b94aa1854628ba54fc1a905152a7633b86868f231fa43c84a9b841a017254cc6bb0d7209bc08985ec952f1a9c54aca370ffd2a4e51684728f571fe43d54a91943e1f0a547c843146220fa546c3b70b292a2e154868a951319d43434a5b8822296a520c2bf14812a1e11e8370950b0bcc13647bb853a290a396c7bb0e0f019c383872c95070b9c166461b8cfa186c3614a818be6017253fc3050d7529f633a86888e9b1fe43a64a7b94762872518c021003e28c253cc6790d0d29de2f9866894eb17dc52c4a73866a2912538c9f90ec529be4fc87a294db183c2b4859494d715a42cc4a6986520a22533c1b10b41299619f82d694c714b4530c63b0da5297e33a868a94bb08b403d4a5b88261b0a3b0c8030ec11f1640187c494b317e402e47378ff61cda52bc6c708321b1239cc7fd0e71295618282b306e9294e122837894a30b843554a4f8bfa0172526c4f50d6d292e401880094930cbc50247098e121f3a523c5090d8d29161598288948719ec3454a41848a0dea51fc30700b928f633b868c8f4f1184387c70f0f4d28ee23087c98f921fa43d247678f4e1f043b347a190061e8251cc70d0ec928de406880a946b175441f4a33898a1aaa518c5690b051d2e3fb874a8edf1c4c3b74a2f8cf21a323c9c70f0f2528b63d587f9102128ae1598a269453189c3334a27860a0dea512c6e114470c1435c4a21849e0b9c1304a1f901a1f3250ec39d0b05286e2b4858094330c0402e4a158d3e19ca508c58f0b1a101c2fa805c941f163c2c6840707510f8e21583e293cb18f4215807a93c707a42e149dd8ad6171c2dc47d58c5201ea3e9c6750d890f9640687d487c708c403d40f181e226b434f899b0cd6111422589e485a718b436e86d2825f1fa43e940f382da1642078c0f103d221dc41e812f13e603cc4cd869b13660b4c16b833f065e24a44ab83e5003211241f1470d8e1a1f221f2c44707c719ac4e989dc85a720f443b80f103d203cc4cd869513620f8c34d89b313e6263416989e30da90f8e41e887701e207a4079899b0d2a26c434d89b313e6263409785bb13c61ae2097c0f103d221dc41e8a1113621a544cd80f388a6114400c40f181e20b6443b88af01e626cc1f18a0f0b8616fc078883d025e26c434a899b07ca01ec509c34105b50f8e07989b301e20d0c16d412f85fe17b2079c0f1115e20f434889b101e60b6434889b105fe0f8a079c5c10bda0bfc16c40f1915e21dc41e80f1021204bc0798a09141e26cc34883e3136217b42e04a098b7e170c10883fd00b904be50980f1915e21dc41e8a0901e603c416a812f0b7e170c2f683e5136201ec3488a14941319ac4cd869b141226ca50bc2950d1128561a089b2825f04bc4578877107a08c403d8637084e26cc2e086910d3626c44cd80f10bd9284e4cd86951362284617a82fb12ae243c3358a0c87c722bc41e86910d3626c44cd82fd07c60172507c6390c6e01ea393c7270e37012437fc6ff0e35283615186888df31be40024a0b800a012437c87fb0e31282616a833f065e24a44fd895693c71b844f18956940f122c34345ef890a1a1a2f6c5ef0bda0172502c2f305ad280e34083230d89280617686a893ff001403386fd0ffa1c9a4fec72700cd27ee14c868893f31c2c40249f7870e16f24fac67b0d0d27ce226844f003127c60d585a293df12644b549ed8cee1a224f5c67b0d1127a6242868e93cf06c42d149e388de19e43448877107a0a4415682af054623d446b890f13c627964e9868693c7111c22480b1003227860c2827093bf19e434449dd85321a2a4edc91f055a239a4ecc9d9131a12744b349d98922124c4b549d79242124c49249d593aa247c151890093ab0a5414c890493a7274c4bc849112f9274e24b848b1319) (ReplayFast.packedGroup 6 0x25f437689870d2217543e9860110222eac32247858d022c6a0d1c6910c1e1a042cb85690baa286c53681a30c8a15fc35481fb08661e123edc7e90fb52ef64ec868a977712543454bad85220a545d647638ff21d8a3ebc8030fad04160828374977304c416b4b91887a158a52cc6b914b21aea405cb1b12c9146e28d806686db2e44491867b12ca202c5c889230cf60db450b4bb38a3e1b5a1b6c36d1722248c33d896505e60dd458d8bbb12f90db65c889230cf625941b689850dde2eca545c4d505e21aaa1b6cb91124619ec4b2836d10170b1415f88d11212128c545436d9722248c33d896506da2ef2378c10104c50db65c889230cf625941b68bbe8c0319ec3f287e10ff220343e8880b0d121f4c14a827b1212165c5cb897e86db2ee432186a50de22e44491867b12ca21ac418860106da1a2414a890913e62a140b382d4977f261c3768bb28e4301243dc8720977b2cbc4bc4601924619ec30089230cf60dc45ddc14d16c62342300c36f0c021a225dccb91124619ec4b286e717652ede3498bb58b921aa25d9cb1b12f92ec6262897a975f19842018666975b2e5c484412b82560de25d5c7f90f8e1f442bf83c914d92ea60a58376974f1a443544ba58ad225fa3c2c37f0f091bf637e80048f0b191c322823907da1d6c1d087b90f091bfe11c80490dfe1d623c1c7fd0f052e8e2e285d5130e0bd435c4ba182d20b525cfcb290c8d2e7634a84c50d4d2e6e304859e973307a416a4b9783262a125c9c5270db5285e50b8908964f2a1448447cd964e1f325c8c2b9050e06a45c88b93172b25e42498964972721ac41889f297230ae414381b1153a26025c7c6470d522e3652587e295030b6c16a810914111806148829512120bcc1b845f58bea2a022ffc5ff00b618025c5c2a3052a254419489228f0f1fec3c345978ad219f43078596971306c41434b8784aa0c8c1664b8594061b1418d891e970719e433d8924970306dc1474b7f80b2015c3014b7d89ee13d402e4b7b89e213cc02e436986d20d7c1434b7984e209b408880b496ef0ccc0618288962f251c170895c941f283c014858e959315a45644a91860a2c5a3f6c7ed0ce5297601b8a5c942b18bc1a086d48f530e7450a857f0e1a1fc239ac3470a5e1b5a392c5690ad626fa28dc7fb0e4913962ca8a910afd11ce33987a908e5138636d86d3065e1bda243c51b09c222bc51584e5090e228a05fc067017e1cac3ef8734963b093c1304a278dc20a445138b1d112d1f2622e87c90b051eb634187ac96eb1a443534b73846e192a5b8c5d5073a1a9c537845c8f471fe43d14b6f8c621b4a5b6c7f90f8d287e34885d514da287c353478f8ff21e3a5b5c08b0112171433286690c3e169c45c85cb116528ae51588a6969f22345a4c0c7112d28ae225851a8df70cd437d49f58d321b124efc6770ed51bee4fa88968a37140c0458087010a012c027851b13be228c27d85010aca154c37688c3113619d450388a70df61a24446829105322c140738a2b112d277e4ef84ed115e2d2459ac8a70cf22cd25a4c9df0a0613b44578b4f11862d2444f8b69893a1a3a3d6c4730b2a04bc3d64b6789222a7258bc2fb06912c3e2a486c293bf140c045851b010e012c02784ff0aca277c59688a7162e2c9444d88970dce2c3c461888d0cea1a1c251889e81a31bbc44d82a3162e03424efc44313be229a5b2c1ab0b412d8e251868696132c94584889696c30c541434b5f89461a3a5aec7e90fcd2d46451889f15a7126434340d181a2224a2a9c6df0ac9146e025804f16a22b4c45384a50a02154c24284a9111a146c3474b5b83262d662d4858e96af171c5aac56b0b01289e1488ad1144e224a394c72900cd2d4e2d3858a8a370abc14e82a91136225c28d889296a3012c027846309f52d3e44f8b4d8cea2c6a5a5c6090cc9290e521889696932c9458b8897168e226a56ec2b115ba22425a3c6e115612d1654e88b6968719ec4fd4b418d2617243534b3f912e2cf633d8a16967705b42c04b39911a02c416080e6966f1a5c17386aa966b124434340d185320abc5828897111a030405880d096670a645214a518d2e2942281c50316632cb44534b2f89261a1a596c6790d0e124c44f4b2b917218843324a2f892a28ba50fca1f0ffd2ca64058b27901a1f82592c087010a0a4414a829d112622342538b238162039a590ca950d552c7e52587bc8a07110c2814b1d8112021c3708ace963712743434b19886612742a04b17810e02141488299055e225c44680c7094e039258ac49d113d2c46555889a96070a443444503809e012c58185030a3e149c27d45038a0622bc4618b0711452bee34c8afa838307043234b078cea1dae24b86868e13067c33985970e121fb2389c8110ff21daa2a4c8110a8f1fe43e845039146230c58185031126151c2a4889b160e225c14a8b1088b719cc3f587130ebe1f0c132845b0b052c1e33a8b09160e2c3e04380851617031c15d80e49613021c042829105522c2a2a4c67511460a8c58745039606228c2a485471612140a589c0c711192c264618b09112e289c588c675161d289e044808705220a64513889a961f1a2c586c499113d2c2633a8087010a146c44d8b090df62c2e44680c701c91bee24d86fa96130a4415b8b078d16126c4464a2b8096205c06380c90169146e04480871455)) (q (ReplayFast.packedGroup 6 0x24d243fc13101e921f61d3859090ef08ac117816a836b06d42d2480380f210942e1880303d521ce34a8693134121be2b8867d15d921ae30585b6822f045c4e385cb1371219e34083230d8d218e013802504e1194e32986590b79217e34b86911299217609a80ce90b3216424e84a311ad21664b584a1119d00ce0428032822f17242ea89b681ef02bc08b844901ed215e4d484c513392136426898d092a235a42ac6950d2e24fa426c4910942234a423c7ef09221fe241cc07d098a1fba40bc039006e16920cbc167032d20560bd8a20901b09c4137820d03310a5e18b829706a9200e2de82050b85065e100819684ff1bac13f47fd8cee2cba3fdc6ed1571006642580188ff320d43fe47f790621fea3fac8290ff11fce41187f68fe321343fa47ef907a1fca3f6c84f0fe11fae42387ee8fbf20b43f647c1903e1faa3dcc8190fbd1ece42287c08eeb206c3dc436d904a1eca03ec8390ee901ee40b807a807f087c1b64033804600ca015c023007d006e03e802b003501ee40a807a8023004403d400f801e01ea006c00d00f5006644180188ffb21bc00c47fb90d600623fcc86300311fde42e80188feb221400c47f390ee00623f8c88900311fbe43f80188fdb219c00c47eb90b200623efc85500311f0643e80188f73215c00c47b390be00623bac873003101c6038801880df01bc00c40398072006201bc037003101ce0398018806b00d400c40498eea01223aec7750eb900163dc800480cf1f7c03347058fbe1c12381c7df0e051c063fb87008e8f1fdc3a347318fee1cc238bc7f70e2d1d463fe87508e9f1fec3a747438ff21d0a3d8c8030fd91ebe40187b28ee3200c3b8472b901a1caa3bfc80d0f611c7e3bf871e8ee71dfc3b943838f820e0a3c0c7c10f5d19ce3fa86728e8b1fcc33947438fde19ca395c7eb0ce51c8e3f8867287071e041c141638e86058a38fc74502c5019e395806680931c8c024471d8e3a0122382c71f0091001638280048e071c0c00247018e020012218c29d086127ce3508ac68f5315ac3d444e58ad213924f2c08714b1202e01c8ab690030aec5bb47e985222b4221ac491154108ee01c89e4827f020411d407f80fe04fa0a0c07f0281029e00e80a684731a7450141a5810208e20bfc01f02fd060600f8180805f00bc0d243bd80620ef21d0c021074100f604184348037006c01e4437810610da052c01d01491f563488a008f8f1a443e9436d81120db21e3c02915690f1601c83c4875b00e41e3404180520eb2019c033008110fe045843e8883022c22040b5804a02d205bc025016d09260448248848f0224123414f810e053a01fc033007d0546043815087c700e41f140cd806a0332067c035019d06ee01b81ba875300a41d4424b8112092a0cdc0270335054e0438152837b00dc0de43ab80520eaa0ccc0270331065e0138196886319ec5dd436d83fe092a13fc2f514b20dea0d1c36d0652248c19789890d0221ac451832b065a01ec13f81a3086209143ea85ab0cce10ec536443186da0ca4491832f13121a04581898504fe0db41948923065e262434088a31062202c4be87c708611f9e1e185a4886309fc1b6832912460cbc4c48681062a261c34889f30fa6203c40988030fd220043f38bab0baa1a2434386a70c8a0a7424284c10862234454cc14d0acd27ce0d1836d065e2624304832912461a0443588a306560cb403d89f312c9285e2b1855d029a12ba3e3ca1705ea2e5c54c86b90d762a145bf8409031e01720d1c1a304fe1f1c4be8af706da0ca4491832f1636262257bc36d0652248c5c5829d12122344179814d14811f462f386b88f8f1f1c4c0414982920dea3e3ca9d093a2592389c42d083e199a119c661084219a20d1c98104fe068c4be82330c030a444f6423393020db41978989130a183c18a8233130e0bd4389897f0ad2180440887f90f8e27b45c5890917462cec54246018fa61a6c57b897a84670db419789890c1e0ca449186910c0227b45c5829d175a2424468897f05e605342ea837b0466191a0d1c1a305220b14468878589421a3a0d1c981130a0db419789890c1e09fc19489230d020c540d1898705ea1c4c4bf856917461ae435d87850ff21f1c2c089ed02da2e2c5934785914620c43f288110c8e27d4119898306f6043c2f6471386da0cbc4c4832912462eb458d41a386da0cbc4c4860f0652248c18a834f037e228441786910fa61804408880f0ff2200c3e387d1100227b40d18bad12fd0f261e4864484ff09fc377880b12f909fe1b683610f0a0cbc4c4886b11460cac196807b0652248c18a8bbf0b522e5c5d68909049a2e6c389827e97372e6c389c3c312ca2a944bc427f8d02167c2d18633033a260c13f871313e92efe4c2836d06ca0ca4491832f13121a0443588a306560cb403d831512fe202c4be86ed130e1a442ea8965177e1f4c407881310061fa440087e70d0e1a9c32284850926130421889790a3a157a5dfc36d0652248c43588a306560cb403d832f13121e144b286810c1227ce43588310d0e124c4bc83c30b4a06ac4f9480b86da0ca4491832f13121a04405478586da0ca4491832f13121a043c28bab92fe2eb43444b1b8d021a223c2c36d0652248c19789890d021e143778a6d901625f23c2c9810ad20db41b0832912460cbc4c48681062a261430789650f0a) (q (ReplayFast.packedGroup 6 0x1c21b877509fe27b25acc823050e0a3c06382c690631b945ac44ff85220a9c40544378016002400384370f6619dc27f87f510621a1a5acc3350da920d619a884e9063208c15c800b0012001c242861b0ce2110c418461b890a002c0048007106a211c24a861b103113fe0048007001613fc3e084370f66284e15189ec89ff208c012802709770ad413844378052009c5ac440f881e10da03dc05100aa13fc25d852b0a52284c03d46938d262fca3acc5230eb12dde26586950d552d5e265845e8e2f1c5c00d4b558e8e060258fc48516650a4e14989ea9427079c50948638c1a27d228cc6c714ae146241cc83d00160024003886310712a8e5bb86a895370bbc5f5461b858a186a50fc6eb154520c650f88308c370094011861a90c7002c004800709a611143fb4823904619ec4314a318a4a1b5a431c8630d11287e24d87b89437121424c849d17f220f2431c291052a202e431881e8fdf191434383cd0b291f5617982d48f9b0894124478b8dc2202a3c4c6df0da51e0e37686ba8eb7148c16947598a4a01ea357c4990fbd15b62b6856f0df119c6012802317a50a5e11b82968b2f179c2de4539963e1aba1ccc39f0732282a285c72b0ffd11c60be8b5487730ee41dd89fe88af0c2c186805c87db1ae435b858d022a2a6a1e5c2d704060b6a1e4c1930b190e6e176829f02f60e6a1d0c56b180a2d5a1cdcb6d0ec61604130c67104c10dfe15b884c86a30cfc16a421b915e003c00687ee838b0bbc2f086a8838315bc12887b082af1a442ea85690cfa183c0ab86c5043607042ca84e5143e1f3c2a3802107e21f1452587e514361aa46018647020607ec39083510eb606940e289ec8383183c33e869102ae1b0c2b485d50736105c0e087e50fc62db4525857f0d4e0dfc1d08789077a11c434343a187e21e0c1d084570d0d0706348860f0cfa055c3618417073600c4362821b024615a42ea8c030c8a146c38387990f1607042bf870d100e1a9c1f785390079070620b837f07da0ef4285803c82af183c2b486910baa2044407881316da151c5258b5d143615fc518859703821a9c3548c030c8e07ec0ab83f1042a040c38d87210eb21d240d287d502fd0e6e307867d0ad21a442ea839b0d8620444098b6d16ba0f242bf439b8c1e19f42b485d50736300c3f28b6d0afe0f2c343439b8c1e19f42ea839b0c8a0f34343439b8062183c33e85690d2217543f287e30fc22db45258a37143615fc51886a70d521b140fd839b0206086c38d8c228437183c2ea821b042e165c3e686468ecf0b9c26582630ece117a615c2c1150930a62968c278c761b6a612c6e71765308e20b812313f9025604a825304c528664ce8a188b13161c2c4840a9843003c00880348c37053407345118a22186a60fc61f0b413076012802908d92d4e1d38b52983710f42b34c19829a0aec0734c178486199260ac14d06e9304e245847483e705640f981de9823056c0c04c0f84120922606c5d50c892eb60a682bb1759302e38787448e5b05342b045198e5a1462604c4230789301e27986ba96af05ec5ab4bf796362c0c59388ed00662eac5fb88f116162d8c4624bf7965e23b255ccab909e62fda602c70d0e45300e04180810c913006043808b1456158a5ffc69d064a2ff630986c4949f17ec5274bfb873a2b8a5fac5e9004e00a42c845038a062fd25fcc025005220c4276846c8a07021c04585030acd2c2e0a684a916152fde55c8bbf060e2dea5fac087011615925f9c5710f611326264845c97e30b7c5cd4bef89aa0bac3554bed85d22fae2ee86a88383165c2ea81c114352fa60fe86a897ab0e1c1fc83aa8e2f1c5c38e41418aee1c02033c067028105860b08bd497cf29c459b4acb854a2b2a5bbca7104c51d0616f8b768de30c6c36344c7898e03a425c406780ce1d02172c24f05ca1bc204ec24f05ca02725f2c1d50b7d2f8e17486a903ee0b2a5f0c327064a27f21fbc3f7087d2f7e449800d0022003c3e04bdd892226625edca4b166d2ec62698bb097b313142848b37152a1b1a5ebc4db0e0a1eda29bc5370d1527e64fc86a897ab16d40ef4bd3818e038a5e8c2a714f92a4e09787228a2b1454549861a979f15bc2b686fc979b18544d64bcb8ad62f2639587c30b01097e12f8a1c8a7b0d5c29e868a978f0e742c24bc5849e0b9405182629787004400680369783169c2c64bbf8bda1ae25ddc60d047105de153824f02ed2eb606380e0910b2c0c4428a8897572a8434448b5916a21ec3934b978aee1ec2593cb97164e246a5cbcb9711ea2c0c4874b97972e2a245d1c49d120d2e6e11b8354972f1a1c34482a711090b8e063828882ef0b8c0bb826084cb007400f8264971727cc1654b7f876e1eb25bbc237053e0d5259dc42b07892c9e58188fe96372ad43444b03854e1a2257bc0ed14152bb642788c31396258c568cab909ee13d42f68a3f0d7122ae4558011001a003c03e4ac78d3a1a8c4d34ab98d6e1aec18485ec90cf219c3d8880e956f264c3188990956b2ad415682a311c92ad647582a712092a86550829b054e2402550c8e5052a239a536c69d0d3624fa52cca5914da266c286898c94db1424285898a94b326cc4cc8507134d280e296852f002126a60f48a80933b02cc181826e9113222447382b11191222614e829b1189221647a849d11d9220e34386750cf6) (ReplayFast.packedGroup 6 0x2c544574ad58cea28ae06888af0d121a1c242849118391bce0b281988a070e2c1d644a58bce1ada068c0d1113d12362558b2281a32b54281848d1146129437982af17d60342379c4a50a061b8c53e88c2894b2b541a786f311862a9c24688a3114e129451546f38a062c1436086f295ab140c24688a3010a226c37388c315aa128c249888d114e2c2c44b8b2514f92b56281889b0dce2b52246cb0d0919308626c86aa891b2b542468c21114e12a45154c2194f212142458a2b8116021c4538a2b0a3e157a1ebc3d70b8a16f25f3c2b917112d3e0c68272891b2d3c33c888d091a1a1a5a7c88d09362cb4157889b15aa1b9c5f34b2d89361a3a20cc69705c21aa205ac44f016a09ca208c41108321912582c5030dbe2c12281c503090a2cb456a49e78b52279a596cbe70cf217bc2814b05918619d42f786ed11362cb44538a7d05322c141578b4e983b0a6458282af169e229a602c0c701b9300e3758a7e98031e8c22f4bfd8b562fe655588908e1717543854bf589262dfa595c08b011217142e58b2a97d712ac4464be7914e147c6004bd386f20cbc1894bc38cea28320e9c089010a06c415e81d2977f021c042806b00d201b407280df05860af40498bdf112e09341768aa2820f0ca45df810714092efe159826e96fb09143304b7b8cfa27d2568c27104da04445684b7984da2d6617b82f900b92bae138826d0b1a163c088840715a3084402e4217842e2ff22edc6a70d56176c175871890ff0b6c084887e8a4f149c1f342ff8812045402e42fd85fe13cc411881905fa1ae217fc6bb0d6e0bfc40c4ab98bda0c3435d45df8bbe2baa540c6e114c6293c50d852f14eb0ce436b4a4f8dc2293631e8a3f866e1b5250dc897001e003400887f28a7b1bac12286688a6f14f429b86aa8a7b2024388853c943302c41374a118042007c2c24a0b80921f742f14a098afa09824f2c09110b926a6446800f002200343dc484f850e0a2c09980ce90971b5c42e828e908f1a8c3d8430f809a012c19a833f061d001e0038a1888af001c22b4845800e3082420c007149d20f60038bbe9073001c56843ed800e0fb241ac007178520b600389a880e3001c038406f800e01ba01ac007006901ce0038072806f001c01b4039800e00e240bc007102d20a600389e484ff001c13f4825800e2df22fac0070be9208e0038b7a903f001c540481b800e2de2303c0070c0d20660038a749017001c52647fb800e1fea3f8c007147d1abe0038a1080bb001c02e461b800e28222f6c0070bd9137634d850d0d85129e1fc83e683d708040f54173860a043c35d407d821e054203dc6310b4900960038024804f1b7c35b40258dda2ae2011c17902e6282a00cc2b906522e22005c0cb0511002619a8c24800f208c0058009000e009c00c881f00460adc3dc849b092a1fdc22187f88047202c00cc02700320a442428823004a008c0058009000e0a8c15382a90fea206c40c8bd30c350066013800b0012001c35780070012002c01387f7104a1fc42428c1d1052137403e869509820064420807b0d4e20145b6882d094e206a416c17b0b0219b434444a79046002c0048007094d01ee0138007001600243fb80191082208c03d817b1036129e416849309461fe440c82bd094d01ee003800b00121fdc0138485183a20e43f588250fe201ec6014829801600240038828904b121460e800b0012001c41a407b8982006442086a50baa212c03d882517ce288203dc62110460cfc36a86db0dc601ea41cc485183a0064420800b0012001c2e587f1106b13b4414c443108d200e31886d48f831b7436a47758c9e158a3acc5ab14cd009e013868e8ce3032c1474539828e0de2253c823094e19c227fc50d08e9092e21d865e83a31a6c28686c680a71b7436b40278522208c0298023004e2a7442285390eb2206c0d881cd03a2088c2d5824b09fe1a1a3acc5391046002c0048007055a1a1c3fa8675106914e64118a9d108a0a440058009000e2e24144877505621a1c40c8679018e1fe227fc8230cee19d4422884f097f0cd45c444bd8ae615d43804437857601560638a6880a308b40de4029846e0bb45c74019904600a40058009000e009c21b877509fe2fac422858f0b4e164400c85c5097e014418a88390fe21f044278335067e20a441282370d2e0d543548a4b0ef10146014802717d621142c8858f105a002c00480070b4e10dc3ba805300aa01443ac86050f8218c442740518052009c5f588450b22163c2d380530016002402a80510a7220e40f586050f82170c42786db100612f41f34839905a002c0048007086e1dd43acc4ff143514e6411800b00f206e42d2828f08fe0f12028c0510052009c5f588450b22163c2d3843700a6002c004805505b60b5c29c860503da0bd417d8079044e16945ac83c48a73014416d84bf0052009c5f588450b2217142c7882d0016002400385a700322fd40f387f10f82213c36d85050eb220f441c853916311f060058009000e10dc3ba84ff14f901460058009000e10dc3ba84ff00a112fe5f58845004e00a42c7882d0016002400385a70b22208c21b877509fe009416e82730f822fe43f58bf50fe20bb417387f506da0ca416a82d70b76014602886db180501460288007097e21fa601ca7d109d2fe627f805300aa16cc3028a1b94361a3a5f5c00b0012)))) (q (q (ReplayFast.packedGroup 6 0xebc03d4a4386720cdc5ef4a2b84860dea20dc04b0cc2197c121843d10461fc435e43f788360fda514c1ad1579289e0ea85b893ef06e42d046c98f62203c36446f1952a1bc2272c39d076e1392285c50b0d4d230e025800d1089102e5d8897d0996266a020c041081522fe1a288b6917b14b445cc6370da522de31c86d4916b08c431f41178b8a16f408b48b382660f8a117c22f00db012c03648af809614bc501800f001a286c01b8035051d229e12d88a6877306fc1dc48a38d82228a05ac44301691ece250889288e3173c23844fd8cfa1eca27cc4f900b213f2453c1bf17ed0ee63608bf68047007c011403180620ee23b3c24f0ecd228e12d8bf6913f1a5c5f1489b8d2e2f62421c8431169225e34e8b8491270abc34748918cea1b0a378c69d0de1223634b8bee906b17cc5a948178d2e2fb2263c6a3098d1fa634f8b968f6715c4579430f8d2e0c3a37dc61516f5074633f81d089ff19fc27f45118d361442293c6791825140e34e8b8682c307dc0b044bf8846140a0f5c16703d50726025800f001a00443d940d18096003c00680110fe9022e025800d0022003c40b4087857a19e4478408580962972036c00f106901ae17a86ba80d319d4593404f85660cd4143404b8096227a026c013031a206a025c0d1115e127402580871135012e02580d1115e1274034804f117e02142e2806b009a22f2035c04f117e021406888af00d212743728b6b1689013e02780698392230a027ca2701a22da4457404d8b9222e4343806d009e19ec33b8679112e22dc45383350c621b6c2de89f70a4d012e02588b300d2162c035804d009e022c30280d1115e1274043868f1512226c51388c2891f0e3c1f3408b809622cc2e285e9011501a606888af00d2229c33c848f0d0d0e6e19f82868113031c15b828a80d7012c45985c50be2022a034c04b11660344457806b00d201b424e868f01122f7c1538687112219dc2d488b68113022422188a28117021445f408981a222bc24e808711361a3c34389df151219ec45b88c3112e12fc5898a72810f1a3c02588b305460ab444988910d0e064c57840859662022404588a301a222bc2698497073620143d186fb010a024c22f40858522012c4598087010a09c40c9889105620a6c4468c05112d0e6e06888af00d601a40368b9d089622aa044c39b0112022c5a8408980da01ac0348bdf009622cc0448085054e0a5415186771122225c44d88b70b522b1237dc0d1115e125c347449181620b0c138430f85ce1aa20e9c193057e09b20e4c0d1169a22ba045c0d1115e110c59a404b960a2b84045888d03a619ec44b8679114e031c33b88b703922b54461804b0dba15ec043808501ca0a2414586cd036216c423c859e83a72b5446181c900961b84187405582ce0662025c1c90116223406881d30c861bdc02582bb112e19ec248404b839203440e986430dee022c446804b092219ec33c889700aa229a248c06d00d601a437d849117bd012e036806b00d21bec5ef81c901a2074c32186f715aa230c0448087009a012c1898371066a2cfa37dc1c901a2074c32186f7160a1a1c045888d15aa230c33d8679112e229c0638a7283a722f456a88c303921b9444d81d3145507a60f485be83a7074c56a88c303921b9444d8677116e2c145fe41d395aa230c0e486e51136022c44686fb0cf619dc44b88b703a62c145fc46fb95aa230c0e486e5061f28ac44d41c98116223456a88c30112021c0e4830f160a1fa416086fb06f11fa6582889b17f2022c44682c3160a0e6c14c8897011622343438a9d0cf222dc45381b1086b031c145439b960a1a3a187c8bf15ba2b54461806b00d201b45ef87e9061e226c06888af07362244045888d0d1e28ac21a84850cd619ec4538b49177d0e6e1cd8805140227ae3358688861f2b54461806d00d601a45ef87e9011622344f582bb061d27ae0448087009a012c5e9837a8393072444f448783520a1a187c9eb112d072606888af15aa230c243849d039222445888a431125072656a88c301a222bc24e806b00d201b40e48a2917bd07260e488a301a222bc24e808b111a021c04282c301622b5c07341c9861e2b5446184870d6e171406888af093a22f4219839d162a224c385889b15221f2c3e287930fc60f4454e868f0d0e19141d788b715e218242d281c90b3d2a46045888d061e2b54461857b090e1adc2e28b1511260b0c026804f0c061aec035806915b62f1c2b4816d116e200c5778a90962b0344457849d16232b544618a298fd21a3a187c0d1115e2c5445b8ad5118628a444f849d0c4e16ac44886d5090e1aec1878a438e162c42187c06b00d201b45ef830f0fd2290a58ac0d1115e2c5454e4add95aa230c2ea8b2b1179022e04588b701a222bc53fc4a115391c2e3708a7e8117022c44f4281849a0a0224fc39d09a61c2a045cb210af6022c56e85b115aa230c24f8897164b0cd45f3449f81a222bc24f87ba95bb2b745af408b95aa230c04586e51643226c584c2af16bd022e56a88c30c4e0344457849f0116022433385ab15ca2242583c335157912fe14882b1055e224425f889a95ab01b4035806915aa2f7c33a849181a222bc343876b0d12121424888a31612229a56ac67515aa226c58388a30d0e03444578087010a12142508b38960f034458388ae961b2c843624b0581a2) (q (ReplayFast.packedGroup 6 0x171c18a8993156e2dec5c081e50db604d404540698886062c4c78467132a21fc49e8449088e1fe40b6816704d2242c034895305462b7c3b2870d0d1227b453e866d133216042e285c713262adc2df406984d2110c22484470ff2066c41284ed060e083c0c186b90dc201a20cdc44304d2112422387f902ca062c3da819b0d761b845df419b9216083459e819b124a2af419a8bbe8f6b110c43f893d04d2242c1278449088e1fe40b2816d0316263c222898b0d460a9c14a88f1124a2af419a89990cea1ed41af86b7107217145e589928f6b0cd44cc86750d761bb44ec868684d3110c22484470ff206240c2882511e209a44a9870b060a266453e82910562286446942698886112422387f9030a23c40c4882502ca062c23382ad0f6a2664344868f13da2e0c4c884f704d20a1c3c5c5b1116513de22186bb0dbe21341bf8a1888cf110c22484470ff2202c4a984670bee206427b878b1216115c59d86bb030a1b7447889990f6b19d4554478b8886062c4c784670bce17e42e2880b12a621fc22484470ff224f415189930ad61df43c5816d14722b7a3c5c16b03de21dc11487c117862662233c4431016254c22484470ff2119c41284690d66242c1518bc313322bd4101820d02d61df63448677170606dc4c846b383120c2c13944678886202c4a98445131621fc49e86a30892111c3fc877d0d6e266437486750636263452388110ec62aa447882c7141a242c23385fd85220abc2fdc2710162234a233c67517790b1e0b6818515be242a034c0691331062e2218449088e1fe4233818d1216061c47882a70316209443e818d1216061c47882a702ca161c4f689910b42168c2fd86751706266411d834717020a1c09a80c30f160b1a2fdcb0311e1119e2218445131621fc49e86a3114a21b44198b851216093c35984670b8a17c42fd85fd132a17a459c899310821aec4c886770c1615c4509872b0e86254c3f087b50fb21bb43708645153a16e44c68a590a7e27ca420c4430d66119c2fe8b8510fe112422387f9108205ac0d581b715422e72420c169108207ba233c6bf08ce1642420c07910ee0f142d246b3888621fc5c2890b0892111c3fc884100ae0c244a982a3172e17a43598a1313222ec40b581ef04522ee45dfca7d13312ee631e86d497630a8c0db8b9d97061a225cbc443170a242c420811506122e7243eca7d172d21062218b851216210443e8591060e119c5cec95305462f0c5cbc999004e2e364ec868e970f06dc0d485ae970b2e14185830d10f92e161398b3b08d2210435f4b3b816609ca43ec05d108221f217ec6e905f928ce2d08b3b0b4521fe51984430892111c3fc84450d121a3c33a8677170626644c8833f170206dc43f8b7b1186030c46984a312cd2dee31d86db0852169243fc33f03c62c5443f835096f3148c6134a8585762134373884a9467110c5428925052a28cc4854a858522110c22484470ff22a1448582a7054623c44a981a916d70ca41434a858522110c22484470ff22a141458287109e0ca4058895316922d6615688f0950b0a440b281a9150a2d4e47882ad12a528ce1488299053a254c46982f314310bfe25988551465012e02582fe95a3012c5684b5180962de217ec04b05f92bae0258aea8f17012c3c5402580960092003c04b000d115e0258456908b012c42248418096210241ec04b107920e6025883887db012c1f6482d809620b2007c04b001d0036025800c8023012c0084a038096280a13fc04b04fd209602588248beb012c2fa48238096208a40fc04b103d181e02586069033012c40c480b8096202a3fdc04b0ff51fc602587f08477012c11d46af80961aba015c04b00550f8e02583e280bb012c02e461b8096186a2f6c04b0bd92d3624c89669693111c2248271030a00d2563c2b701622b1a5a2c04b0056073259fc2bd05c52ce602588250c090f2602581930792163c2038ad0888315842b2840108812cd622780cc9663012c5ac4ac780962864138800714f3083408a831093d7084410782748eeb02b4160826e8c9b19343ba48b380960a2c2d188b30b4111ee2428a9d08f629e44c8447b890a2a744ad86430d4a2cc44e289eb08f61bdc56349eb890a12a44f54b31890a2a22563c485153a256c599892d158e1b5c1a38345039111ee5638485153a256c599892d0c861a94297851f08f6072437b83450daa08bc1474ac78a5a121454e86430d4a2b1c22184a9130226ac37b896f09a610cc36988bd0c1226fc595c5c916822e343224ac7890a2a744ad89eb9126236a4efc1371771274602584eb09de017235ac6b513a21a544d346b58d221a6c4d243fb87f62cac14889ea87f7012c35a8ab907f617b4279894109ee2cd449d43fb80961ad435c82fb15722cc4536894d0616208c4a0882508ae0fec2de8631128a277c49d436d8096003c006801106d91ad60258ab916622b1c3518b390616115c35a882510460fec4bd899b0b7a18c44ef899e9673012c3518ab9166220f4279899b09ee25ec59ac66b0ed52cc602584e709d2115c41e4ab980962ae435b4b2b80960bec41e86bb022609ba590c0c9051d2c5631e86da9627132c5ba4b1195e6231a582c1b700e52bce251890695e3185448a4aef853a2402570ca3703a12b763778b7c95af242c249890695ab05342b24ac58a462a4631686d294bb) (ReplayFast.packedGroup 6 0x6a401b40d78d721adc27a8456807f0a440c1828b118616941df87f9019e1684143833512a60a4415182ad121623c42d5818502d600fc13880d70399060e1a28b1482371854587886e80d31aec35b85f708ad001e221811b133229f4221811b133219d43438443031624940c1895303960cc422484470ff20ccc00783150522066c4ca811b133219d4222898b10fe24f43518485000e1ffc51b8a470d8e263428286ef087615742b28469029a0d74469826f05522bca003c443031624940c1895303960cc422484470ff20ccc00783150336265408d89990cea01a44cb887f127a11144c5800712160aa444d8b3711a6263426086ef08762a62003c443031624940c1895303960cc422484470ff20ccc0078291033626540348997088a262c43f893d0d4607844278a1905ba0da41ae80070d560bfc21c84c10ace26320f0c443031624941488449088e1fe40b281a904e223c405882b111a5072e221818b124a0a44224844703c21fe20cdc4430236266453e818312a6110c08d89990cea01a44cb8445131621fc49e86a30892111c3fc88a510da20cc148818b124a066c143884f062a0ccc198800f081a081448582e7049e228c44d898d029a12ac11a82cb03aa05ac0b681870396263c07385d501261aa45388266846b1a8c3b88773101e20245ff86c7102e1aac28984cf09a21c9a0e5c1870396263c459815713210816143828b088611244278643023626640348997088e1fe40588271169206344c781570f1626420cdc44303162494148811b133219d422484470ff205940d488f111460ac42fd890a8237110c22484470ff2046c0cd82910316249419a81e1850e0a240d488f1054e0ac448588d301620a0a0cdc6890d1e27b45c18991066a06dc542828683170a442218449088e1fe414a829d0536242c46988f101622782043c6e5010e18bc316800f067228c208dc44312a6060c4f6844312a6060c34484431706062c40287630235062e2218449088e1fe44c881b70316066c371899500d2265c4a9887f127a0b84222898b0d461aa45da85c513262adc2de8c090b49046e2218069132e254c0c18449088e1fe44c88b83036e19bc0c5819b0dc6265429a887f127a0b84222898b0d46229443688070ffe20243ed876f0e2207842d28967078a2d7c2068b79062a0d5c1aa82cd023608d4074806683c326445c181b70cda0b843048ab70b922e3c2dc823703aa23c4163816a8337110c4a981831719062e2218953030601a44cb887f0892111c3fc84450316066c4f689908337262c4a9893d05c2263417f87ff0efe1dbc26286a3114a21b4419859303361b5c369831504622adc31d800f068e24945c182550a6e2e2a0cdc953127a262c0cd853100f218ec21486d50b4a06dc1a4419b8a0a164c35188a510da20cc09a81370daa2e0455b892513e6095418b82ca8317110c4a9818300d2265c43f893d05c211144c586a30892111c3fc818b0b8a1aa440288090ec61c440cd81e1132a0a5c13489ed1326148c4c888030a4a09aa0f0c1830886112422387f90d1219dc5c181e11321060e2218449088e1fe415182ad121623c40c2818283c3189c0db85a50da6148c1e2419b8886112422387f913a211a41078205042205ac139890b05461df20c5c44300d2265c4a9887f127a0b84222898b0d46112422387f902aa229443688330316264c0f084c10d561ffc3bf819b0a0a148c29284b9096e003c07580ed07b60f7410989fe8337110c43f893d088a262c3518069132e254c22484470ff207840cd846309de13ac36b86d304620d1c007863b084226442b28a13029e2b1c48541e192a6062c4c98297132a0dfc36b86d3046218b40f0800e86ff148c292800f0c5e1b541a2819a852f254c1708bb5100a20243b1871104d2148c292800f04d61b545dc887713220b1c5ac89ec84d7003c0428345045224940b58297058e23c2134c9530dae1b4c11881e1001e18ec210847b0ab907861a38129124a2c7c2b0418b831618e431b800f0a4a1b5c1a3819b968624920c5c6d30b7e148c29280f783ca003a043c6d30daa04dc2918337001d01a62218069010e254c07b830504e602c423486bb0e161bb44cc884d151103de221808712a601a423389950316263c222898b10fe24f43518449088e1fe4485824f03360aa4153829511a623c4492880103522af40b5833503aa266433a8269132620e40f0836906ca209435f80f70bd909a62b5860d0e461f6c4ee419b888621fc49e890b049e021c4a9806908ce26540c5898f088a262c3518449088e1fe453e89990dc220e44c989ed1322293c0cd816b036e06ac5c183a111e1066e0f78307040a1ae2043c443010e26640cd8bc31215066e2218087133201a40c18a7c810f01a4221818b131e119c4ca8445131621fc49e86a30892111c3fc80871216060c3448677170626440db868f033602c4234884f04d613da0cdc48508861acc1398271104a115c1bf846d080e009a0c1c4430bf9021e3fc82a30efa05ac34481d505460b7c3be824f0cee2e0c4c8818302f6021c3bb868f090a066c18a8229068e0d5c00781390c761694214841d0aa62762043c99107ca1dbc1658315050e2e04043885d0db618244ee8ab683370a1c043884b0dbe21320c1c67713222e0c33681d505be093c56f87650ebe1c343b785810596))) (q (ReplayFast.packedGroup 6 0x241a21ac1b101220a5c277841d077e0f4c2d243e980fe19e41f4829105460aa423181b1086a2c1c4a9443583622c9421a88cc88c70fa415482a300fe19dc33c899112b6236c19a8b3e87d319dc23183e908d1119e1a3840f81860a321f4c3e9081d00e61e08038883b032c256440f836201fc048840d068a0f4c2d284ad0da20bda206c091051e2c8425683e100690fa60d8807f01220efc1a28b3f0d1e09d624d8499119d02461a3867080ff19d433c89990cee271413a81b700fe0a2c1488443131210e44bb407f8cea25dc33a8677138a19e44cc80cb04ea06dc23f83e9139e00fc48d84431312031c471849b0b4a02444de89e700fd0fa62d286290c56003a0b7c8e3055205ba1f0c3c10b490c06471828585522cb20f7c1b1057216ac4598be681230e7406380cb0122238c4e580a114762fea0ccc2230cc901fe57288fe807f19d401f807f11c60a1433c89990cee27140cc83c3060207ba17bc9e90905066633a807f007e238c0cc81ef92c60abc0b741998cea01fc01f88e3033201fc33a8679133219dc4e2828505660ccc1948301066200fc47f81b106a203242d2809105ee01cc0c28b4502d609040f7430186660214159833111860a2a142c675007e01fc4718677138a030447f8199856205be5af8976812318d431988c280ff02441a3807f01960a24148803f0cee0344221816f11b5049e3a3871c81a3032c1a38b81089a113c037407f81220d1c01f86770cf2234c4c880c111e203444cb807f0a4a2634158878480ff234c15886d70dbe01fa068c091068e19e433b8991018200fc0688953148a0acc09a8127050e0664180828506d3189c37286d8850b19e446988f105620da41bc86e700fd06661ba83710dca0da4103826c81a319e404883470cee264406088f1007e234c335819901a2141409885250a5621344c6898b027a13142a187bd14962944355893d05ba0b5a0ccc6790cee2644336866b0c12189c55b89950b9208dc5c7864705ba0b843f1893d0fae289c16a40d181220d1c36d40c1856a2e22048c03f0cf2024453980d111a6254c15780c081a303440cc8345012229cc01f851f050a0efc226844f0f721fd41e98483090a224a1e9c3c10786003401c43bf836e003c31d87e6850b110c33b88db12b626041578b2c829f04340a740d1812200fc33b80d114e6256c4d587b311b503460488a73007e19e40688284871f0044006800f0ff10d4615a829681a306641a280d10d9a022c10dc3c3089a113c58285a481a302440cc8345007e0d44145829101a21b4c31d844d04361e144d440d1812206645398345007e14b4501821b01a21ecc4d4435194c602120ccc09105120a44147803f03320d440dc8b7900d90d4633b88db0cee07665af896e833302441448291051e29cc01f86770cf207640cc81b900da14b4142c8d3131a1ecc4a941d981220a24148828f007e07640dc8c2700d9076633b819991b61e144d5418387a6103c1ea416f965a2602048c67702de02444b78677019206640c188f9056a0a1c0d4844d0069066633b803f11b60cd4584895a830700fc33b88db09462b920b7c091095a05bc2d283c30902060c461416f8122032414281b918522112048c03f0122033a060cb5f12cd01fe426868e807f19e415b83510182119c1c780c3018e12b4277884500fe01cc0db85a50852259c01f843902c7001c4bc40eb831a09c203fc38f0186030415b835108ce13bc42284ad0cf20664063893d01a60df41df847b0b4a024c058819d050a06c4478807f12a619e447882ad083a25e203fc34f0db619e44bc840d10da2294419866f0cda19ac28285230a5226344e9898b0986117c3cf87a10e1e1dfc3de84b9098e12dc2a0854301d603b41f4807f0e7a1cfc3ca86f90e360f840ec816f02c513be0dc8345050d11ee2338351071e030c25685a5036211ea256c63b0c7a230a23dc467071e0d442d282850db60adc1a88467071e030c063859f0b4a06e4060884508f6111c2948523084a107c557801709f209c4137880d0b1209aa23dc67911e2254c00382ad12f211a633c841d8872259a1c7c46701820d4415b867914e60a2c1448297036e0d1c01b80850c7611344a988f1055a0e3c003841d0a4611a220ec41d0da50e3e1a88a730cf2119c15b828b018206dc01b8289068e02141df844d12a60a5c47882ad0c7602c41c784690a461b4c217855b0aae00cc072446993a61a3a233c0c106a20adc33b867913220b8c0448335088626042268037035223e433b895b055a118e4b7843989321a3a060c6770cf20304227899081830adc060828b05120d441a38085015219e40d8863b089e001c019841d01c60374369854d0959107601980e301ba156425643518cee19d433c8999138a02240db82f7089e00da17bc6750cf211344cc41998cee19d433c81991332271404481b704eb113c22687ec83330adc19f839b05120b8c06180c1132206e45c481b700da00d41df863b06fe1b542cf85290a4610940cc82f705e60be417d80f50dee0b6c32981ec83330adc1a88a6501ea015c05681ed04ea16f42c3819886ff0cfc36d4369844209221abc2bb14d10b1e30a857117e90a5e0d8828a84d70c0c180805c84d31b7c5d942358cee19ec4964205856a2b420f0c1e1119a0a6446441e1855e0a7448f41cb8d421a7c49f418b909e) (q (ReplayFast.packedGroup 6 0x12c2033cb83012224a403384a901a9019e5c18483089a019c01a8455046a248408e892b01fe248448f84991556239a08ec67b0076024409d89230932019c5c18929123e0e7408e87cb0e1e1184347809305220a8c156890111ce113413881850fe504ee01d84431705047601d8b830cea19ec49a851f007e24c411a866d17f62b6c49785d50c621e2449940d5919207845af8920812319ec01d89210cf600ec48f8b83046a02444958443089e11343f980ff01aa239a07fc5a9030e283a06ac2ad16d1024601d867b123e2e0c33c8b69055a035404880071246130c2258926812300ec33d849d0cf2024457e808a8123127433d803b007e24c42198895104219b43d287a10e1a1e443de857f07aa15142eb85d9027604f438b407f8cf600ec01f89310cea24d45c182350cf218f40488b93124e01fc0d782131256248407f89290db6141424e843301aa04743df85410986022a08ecb6d0f1e2b8c1e88a5d125d03fe33d803b012219d449a82350c7a03fc5c1407f812219d433d803b126a08d431e8b8300fe247c08e851f0dce1b6208ec67b00762e0c33a8935046a01fc48f8a81126624a4490803b0cf619d449a8b83046a18f40488b93124e131401f89310cd61b6c2828b190f7a292c3d78b410d4e12dc1eb892e80ff19ec01d88e700fe19ec01d80910cea24d45dc823480ff19ec01d8675126a2484156807f0cf600ec01f834f012219d449a82350c7a2e0c37b80ff8a3e1b6a03fc6df00fd024633a867b007624d411a863d062a0cdc1a08229123e247404886cf023a239c156892101fe24cc3c4807e81ff19ec01d803f126219ac17081390ef2292c20c8bb501fd047633d803b124200ec33d8675126a08d431e80910d9e08b419b8341123a084c495823712661e24494803f126208a4219849d03b200ec11a811d0f961e4c1e883af0b49047633d803b007e24c4336811c846f19ec01d803f1262247c33685d5083220145b6857f03b22482109c5a90b41076633d803b0cf203520e4c0e915ed024633d803b0cea24d419b8229045a08d431e8b830b4216940488929038f147c3694139855a2e6a048c67b007608d449083af123e00fc49886790cda10cc24e8091055a239c2d4892b01aa0f443c687c5023b2b8c2bf80ff925e17142df40d5873a022e0038922807f19ec01d8675126a08d401f891f0dca189c369867b00762e0c33a8935046a189c01f891f0dca14bc2968a3f143501b6297806c807f00ec11a8b830cea19ec49a862701160244494851f007d024601d867b16d22482045c6750cf600ec49a82350c4e0ab447385ab01161682036c52d00d9022e01d867b055a239c11a81ab0b562e0c33a89350c4e167c227803880ff2da449440678076113c5c1403f8dc61b4a01dc679007e022c485807f00ce00ec313809111e203fc08e80d50da904761538345068e0e3c2918b8c81ff19e4048808b11e200ec03f80670c4e00fc48586d301ab1b8c09c40678392071c33c8091011623c44ca807f007600fc48582a710da2294337866b0a6a076416f8523071e084c0dc83450daa1b7c373899712a60bb411b82f7140200a4551880710122d74388868f16e60d541ac841301fe035408e806685ef17142e4899300f616f41c583c485bf19bc33586d30db60dfc3c486e7062a24f44cb89530e820b9c3bc8a4b0ee228045da82cb0b8a2f944c941d9868e149436d41c78cf2024404588f1132a00fc485803b00fe19dc33586090c7618f455b838f068e071c36b81c90dbe1b9c4cb89530b9200a20e4c67901160244478803f0272242a0e3c07f0cf2022c01d863d0c760e3c04888f1007e242c1538525171904e61538b8c811700ec048807f007e19ec09c852d01161b3c36588af036b06e4147840d090206d2045c1390a5a14bc0e386d5068a022a0e3c1390a5a18f436888ae8273113c09c81c70db610745c0844d006e0a3a0e3c345068e1b341df808b089a01ca09ccab10dae1b4c55a8347083a0f8c17b403b807619dc33c89910272270c0e3844b133d071e2658462827300ec23d803f0cee244c04888f9054e19e44c8807f0cde2d1c4ad81391382071c18a833f128a0b7c3a0877b0ec6098c347845908c5071e33b807f012223e401f8913054e19e44c8826908ce26aa09cc053068a072201dc67708d226ac23d803f1226024447c82a70cf2264403f866f0076270c13486df168e0c5419f834509de256c4a281c911b60b7c4e08bf10ef6110c263403b8cee11a44d5847b007e244c04888f9054e19e44c8807f0cde19ac27a89c10d1e12140ec88db018e13bc373895b05da2b3411b880510121d343b1871104c60d541ac8093062a04e414780df033a00ec0e341d9922623e415381d889eb11ec01f86771226024447c82a70cf2264403f86e309de076446d44ef818e12a42418bb30da60d1c1f144c78ec62b2c4c041c980a60b4c1a381c888d319dc234447f8c5e1f0223dc6790cee264403f851f135611a601f8913012223e4153846796d225ba1f4c8db09422b62048c677012219e44c883e908c7110c4c04163835a0a32048c3e900fe19e40488162886b0aa45af43d3857a119a048c1b101220f4c1df83450c7a2e042d2848116290f4e0d88091081a0d141e985a5068a113c31d801108861fda1f4c07f0cf200fc1f4890b0cee244c21a82910872) (ReplayFast.packedGroup 6 0x1c543cd801b03051e4e3778a408f230b140a6837a85e30bc46104055840201523a6c0290e991e3e13a88d1094625923c5c939093224ea102c20508261aca26cc2ad055e231226bc7db1025105e26c84d70e31104620884170fca151c27e40f38ec2292c1878a210b8a03ca3c4c907052a24823c2c909052a248a3bec68713d91dee173824f05951a1e15382b1118d119e014868708961114233455d8c5a1992271ca970d890dbe2ae836f0abd0e3e0078011001a0e3c24987de89bf137c27140ff895203fa3b3c32b0ecd12262448b7e8ef318543d6449d893a125c4f74777938623f44b082ad13d915562aa83768ee725bc24c89808ed70b5410f83728ecf08fc1bb47658536248a3afc0290d0e1d7c24ec965093a25f22f7c0290bde159a3afc6870ed627ba3a6c97715a626223a0c9db05320a6c475473f883e10b4332473d91f2185447d45d78c5e1b942eb472595f618345cf4429885210b42d2472380522b4a38bc6ef142d1bc637889848e231f5c2dc41e385e608d20d9c00f0366078a386c0290ed5078e0f1800e8df725bc2498990837306e414346f1939a134c4d746718ce2270a368c6f114a11b3e42f86aa8d9b11bc00345ed8bda128c24a8966896f00a425b46cb8b92191a047c8a3122d00d604780348637251418d895a8d7f246c15189628d670ad4136468b859e19ee165811f01dd07e632481f90c89155e2ab8979092a234233cc2cf059a08640ef45fd8d2e17f233bc6210db104160848104851f06cc1474675931a134c4bc417f824e05fa338c4d3135508ae2de822b0b8119be14a82a91191069e0d3816a8cdb1754187466b831e09b2329c15712bd0c7649b831d123917f617382ce8bf70c8c49145ed91a6124c46745d9928e0c6c4ae45d7847e19922cfc59f0c1e18344df459f938218544e3459d92560a544884593893a027a2c4c13311850f1e23583c689c7138c02e455b9306156c4c44587927624e434384891279156e37d898084e7044c08a82728a8b01dc2a245599312228c48445578936122c46945538dce2b522a6c2b704e115264f689c2833308c40cc454580f20d322a1c24308c51506495829d11b114de2a486fa8a57216404f45298052027c233c467172913e6249848b12c913de1fc8387075113d6605845c89c3228c48544c78546036225bc68708ce254455488ee8963261c5808996869301e41a4449f95e2244a240c935052a246a23dc2b3101911e6014868a88d326644e287fd12ed119e5038b4c88c71bac33244338052261c3b589b0883b261c5038996883325c424c89828827016402d831087830f0449a8685138910360148baa87b700a44bb8b2f1331078e0f1816a87af23c4554895287ab217c34e894a87a308c411485be878319f4340892c875f1bbc332436191fe2aa44b1435f868e0d14007435993b2027a1aac029164d0bde1278a8285db26044848a1312a10b7e159826c846f21340ec4235858228620ecc8890d1d075e4db8615136906ee39289b70ae226d20d7c91911fa00a4581419b97ba26ca0aac1a902d504f64c7899515c6264a09dc90b0ffa241a09cc9d3013d04760148b1a8233016402d831281ff1bbc56a40db85220366014868881ab1bb460387fa819b1bbc60d409f80521a1a04bc23d01230cc41bc403b861617e435c4029807619ec014407f8cca197c10f81ff0b5a091a033c8c9092a249201fc5ad079100e612c872a805300fc4988b8300fe19d449a80390052248c33c819a807314b42978a1a8053115433a8935007e24c45c1823500fe19ac03383c30782248450d849900520c541a183390252247448f80911252113c22584790072249c22086df12660b842658b7716e22024495871101fe04e44734029846a2e0c490803f126219d449a8097126600a436d8c250c1218c4494892f09a610cc5954029807e24c404b8933046a2e0c033892109320f0422a8675126a19ac48f844b124e113c36d84cb00721824318859d16e224bc49585c901fe283c473818d0052240204bc675126a2e0c11a82691502024449440678cea24d45c1823500ce2a0449980d509061134227844b006a249c04b80c5095a1b4c2d286db0dce0d841b281ab02ca0cbc1af8929123a09b424b8901154200cc3b3809301cd025e5c18675126a08d40338a811266035422589270996113c241844d006a055401f89310cda19ac42d889510422324066849b02320ce436d86090c6224bc2e48b41100a201c3d187db08be16e42db8097013e0f6c1ec83dd0dfa1be44fe81d70e31035601f8931170619d449a823500ce2a0449984550cda19ac24280d51256175406c88c90896249c22784cb0d4e20145b68c010b021a3c050816d0522206c48040d9895224a424f892081ab019c08e807f046a19d449a8b8301b2036c19c80d481b7033425680130b3e16942d481ba81b308d42428675126a2e0c03f80db018a0364256859f0b4a16a40dd80eb15421a3a08ec235090a00fc4988b830cea24d40338a811266115403f844b089a249c22787f3099604742548929124203fc21980330276286c19c86db0c1218c4595892e82772e0c2278675126a11343f9844b124e08d40338a81126600fc31d8a6318521694270836106be0d940b2891d04da03744808aa101261d9a08ec45501aa0ce450d8a630dce12c206ac455184a))))) (q (q (q (ReplayFast.packedGroup 6 0xbe41218819104622f22d1c5a311a122f618287358dda1af2123c523001908ae45e88bf0e6a003200bc0170455081e1038246907f2b0432f46258a4618923f3c42d0a611bf61ba837b04460922312c525001911de23b8744881f0af420746238c46189400643978dfa0e5c38d47b98b7e109c2e046338c661f9a2e1c44d08960ff62df85c307fa0f9a0b5c44f02d519ae03b80790695055e4b9897512da055c4b746358c1e13721a0c3430682003230ec61d064a1f4a2ddc6ef0f7116962b987b088cb0ce419b800c888f1b8c562414f86ba053a214c4430bd90f262d483c8878b284441f436f8c6618d4006432d865a00320e7c78f013d05ae226806e80e70afc2248073060a111c136407380e6101c204844916b6100c15f866b00e2005c0d5818504e212440b581cf0bfe16ec23284430b4a0f14214836f0a55073e2d58245039d19ae15f826f04da02ac223c18500e3111c037c06f00e101ce15f899d04d619aa038c07300e20032528c5ed013d29360d885ab183d18ae31586290019291e1e78644948b1bb43f8837494771b9c5264a3983fe0922518c2b705c528b60e88a2d09fd289e2c9894e8a5f14bc296800c922f0b04182837491730b145294779801a148c45c44898a1a12222f4c50d0ef10fb62f486b70b1610141f647f7868e00323b5c6bb09e620f22d1c39d119d140e519838d0b450e3e28f891686170c2c35c40278dbe009c4ee86b8851b1a7c5f941df839219e2008c50303ea077a006c00d013d003e19a828c801b003c008800d071e1fdc24c876a871f110c1c74a1b8926001a3e8c6eb0fa1285e08a8500941b0ffc2028562940f0c142f886eb0d71280e23388a8940326344cb84c5131526ee5ab846112ea0e744dd49ff92c2132c4a8489780f2091a0d6c1ad160d0c7644b831d0d8919ae335805c878324d44e283c1033e0a021dac3b3076a27fa4fac44d006e09b2205c40b134a26c4261898693e70a5421c45e3838209442f185790f6127be09a853093d3299c4f3833307c514c623385308f2b1e5402e49e58dca29024f0c421085a15924eec4f108ad276e5d1809e93af24a4386892293a7027c4e9829913ad274e4a9848b12a1273649989c1968625822e8c5d10ba61c723f5c011001a003c3f549bf90a225424d4c8eb056223324a0caa712c924fe4c1848b132524ae27c8b4d12f1245e5d982310da51ed601e81a50eba1e723d9c78f08f11e060a187b48bb718bc3de44778f0211da250c4a10f65105e40b84170bb519de372867692031c8c3c448f981de0b3a457ca9d115d080610081ec87a7064c161826c8477279c0d8821307a608ea109c1b1042522de06188b6817f24ec24b8940805b00b405f428f868a0a3a461c66f15de231a345c1d50d1522de15b82888e5b12ac39648b18df611e2457c95b166624b244dc03301b9224e54e89c2910b164c4ba429f853e231243fc6350b8521f60ff81ec87970f2c16d487792e618344b844d78d3216dc26b89f48b43168421585a29007200c4b7485f90be2382435c5710b711a4634886c7152a2e9a433c6911619138e34884e290bf236c46f815711b1194e329895a90bb163c107858a8143028413347fd8ffa2602393c83f10f222c439347a38f460b6232fc6690cbe089412347ad8196230a29bc53709f905460638a9e821b04340a846af8f5a26020cac057032a1aba056cb3116a209bc0ca80ad00b90f2e1e581ec90370d0c36b47ad8f5a2622329c65312b11fb634e825510cd029639780a482c70af40b147df94de1a9a3bac337116d1dae0068011001e1f7a3a3c4210da5117e38c871d0df21d1c04d826304ce0a7c0c040a38146117a2edc8170bb50eee34183ba836b0d140da43038a6a1fb208dc69902350be61818774820f0be408346e98dd200ec411806881ab1bb406a8abb0fe1176e34b85da8a2b1a0c40d43bb8776145231ec32b0ed50f5e01483d686c300a41b041b58c7a06d23f6c0291109046e33e811a8773096c1dc441b8dde106a3f0c5250fd91e5612087948a8717e42a145fd849e17f217bc69705ed025e15c809689df12a45d643658a3e13ba0b9c36502e5129e37287e087ab1b041ea447d88fa27921c3c387094d012e108804a909f17c435b484d811a19e2425c669046610fa359c1930d6521160c68aea8457063450741eb845607ac2e047ad8f5a25fa27ac569073a13d2420c409080219a23e4c39d0f912086107826c90372a4c546408f811e273a40ac7810e8920261ce826f04da024c0b68a7a806f059401b45fb8bf624ea401c9710c2a25da0ebc1d713791ff64c18615131112ee0c984ba869301dc1a447fb80ee01d431f47f98dce2ac23fac557013d1fce4a289390ffa24f23f6c6e714e91f962b8886a8b0f00a42c3441d805210723f0c62f066e1b623cdc6210bca1e6a3bdc6970ef51e6e1e885bf03d61642350c6a10f351f0618a86d88f7f0a9c40a47bd868a1b523dcc14b0ac51ed616283788943128424d897c8f67234424b88d688a7240c15488ca88a3083410481cc8317112c228845303151ebe15188c68f5b26140ab8986807300e437c47a591c600a45b189768633000c12b815905960b3c18c80ee8f4708a416b479b849e1caa3cac2bf031e073238ac93d049e242a2f0c245057e1bbc135837285d317841748ba68307253c24c89508037) (q (ReplayFast.packedGroup 6 0x161e412804b041601f2177c955098a2582130c2ef17d20982124caa712e5082619a82bb029a0a4c1ba820904921f343de455d814e000c426454b874a1642292c62510360032282c2310b1114060a3800c89cb15a41ce87a70c350ea64fb8366872f00cc58540ab965202aa1c7c38f0752027c24c8443072d08762cc821d0b29137615b8a18895b10ec23244a58dc6285423ec6250da50da6292836888cb1b942ae444f8cc208cc320424b8dde18ac125844e86d30ce41b4444f8c56003411f8660889b27c40b54431880210fa1d4caa707510fee04483bf836e05aa1d4c9930b96263a1cbc9830b9625fa1c7c9710b9625b21b6c331066600321b3c6250db1041e08382b3065229a45028035806a04b40094035806a04b400a43478dce2b3a134c1470a09091e4598286845f053437788b8816f04cc05b4225872e091c36f838f127a0cdc03a8079044a09a448e8a590f7a08bc14988cb092a0d1c2a586bb06ce0a1a1a3ca5508a611e2149c14d05760de2134c397048e293c4a286df071e24f43418347129203544a18337128e171c2b582930862232c0a6891706da240c11e8268844b0e5c06a8943048e293c4a286df071e24f4341834712920cdc4a385c70ad61fe436c891d044a11341b6c293029a245c1bc8903058a09a642f88e8848f0e5c06a834712921b7c1238625123a0db41d483fb127a09a41df86d287f7251c4a283471292182c34280d51286171c21888cb07f612ac49c84e512750fee0a680d512861b7c2b084c109da1e2c28043bf80ee24741f18421077e24f41fd8553089b10c446543fb9286251c2e384850f76232c0a684ab0ac6130428043bf923a0efc24284a90f76232a1dfc553166a120a1a3c6df068d0ea636f836d0c4a119436c83470c7d0db63128a610fc20db21cbc029126e0e5c1d489fb12390ea636f8029126e0d9446582af0d110e5e49c8aa712790a4e14f82930397119c0e5429f9296119c42a4293853e253436f802505250a7e53683970896161a149c93708ce21544a5829f123a0fec14989028407188425284f31046080c3b54397888a29b21afc33505720dca0c8ca770be21fc45e086bd0322208a1a3c6e908fe2474481880b127627cc49c411d837e0472176c5a913d22f9a14fc6df089222fc31286d6851f2f3c2c0857f02ea0e5a142c5710bd1054e34087ec81eb19f431a40cf8d3a1872055c67f09b901be055806e8193032403740a9815201ba00ac01501e9004e00980f4816f004c067406d91a223545bb88e0809b27fc4aa40378886113c0b5844d009a0a2c144828f006e0cd419f835f00da02dc4fa884505da2e1c1698412816f05ac026828b05120d7c1d48347089e0cd40d48443016e0a140a9889b053d0a16227844d006e05ac221844705090a7e250829e87530134144844f051605ac1af844d006e110c02c82ed941e0ea45c385910cb214b2142cb87141d01360b58443018e013406580c708fa05ac14286db090e12b417683bf12262bcc54e43bf85da0aa406c42ed91b61df4462428582d6110c19a8345077e0a1446388db14262332142c2ed050a241415780d891d7265c470849515391de637388bf048d112645f83470ef101c6224807091cb1c8c483485990b22a721f4c3e913550a7e14f847884430a1c110824691471c2c20486b881af02c438582c101ae27ac4124873973205aa2a6c0b10a99217e126817b17911eae19783748eb726ac5e689b28e8b27e42c2407d86f60dcc094807c8ca721cc3a289c8855701dc0a3852108810a9632989608543217c471429f8542233414f88c685430aac15282a111d50aae48282ab11c914b62968a908e8b1a7c4d240f782d603dc2e146398c6e18e4006473f86be0f0c57c461b849e1d122fdc82906f517be2fd89888a4f06ec0e587b08407080c30d447f8eb611fc2ed87f688ff11fc31280528a0b0ce41bb4501928a24e4564893a89ff2534127891a8397072c4a386a31341137e36b833900190f560a686ef06f50d6e2ed824686af08fc19b837881bb037447a859311d907463f386d481bb00a44728ab505222a8415480dd0dce07420ffc37106ae07fc16a43578492087c16a40dd918a0534472802901ba0d5c1bc837500520d5c10487cd06b61b5447f435b8052228a1abc33503a3228c47f40dd918a053404880dd03a212ac4e8824306f60de40258333001a10ec39f856483a323140a680dd060e024447785ef001a074405c80c711e20d5c02d805708ce14021abc48b060e23f426f88f306ae0dd416e811516ee0c4c40287ab09fe149c47f85050c5a0dfa1abc315066a28b447f4307860e208a0e8c8c5029a02442f7800d0876037426088e5005223f41ab837506f60c5419a8329048623fc47483d509be2cdc47987ff146e074436388f10a0a03fa1abc8fd118a053404885ef001a10ec06e84c100520b740258357062a0cd41ad88ff075e18244334357822a23140a6835706f117be46280dd029a0ccc0618a4506ea0de408a835784120d5a06ec14d012228ac2f7800d0666030c1ba8379041200cc06e811106af0d5c18945ef829a17ba515c14d0122291400685ef887617ba183c3071455297635e835b0e7d29160a68333148a13c42fb86b6812308fc048424795621f841234a59866a2d1c3f086d50a4608940064a53829a1bac160830506f6) (ReplayFast.packedGroup 6 0xc3c1fa8a9b176e010c3b88761049e096c58e826705220a9c154801d0202037438287210e3a1cec39987550aba026c3d88045062a077c4438481171212f44e241df864a0c9c0b088f8808b1dec17b804502c10726525869705ce0124355830f07ea2a6c5db80430ee21d841278b7709a2262441787050e4200a439987550772050458e826702b70aa42ae414194961a5c17386ab09a20c3c032c3f50086093c02f404994960124233806501b102ae34b82e7049e0b342fe821903e5019634b82e70d561a94151804d0886254c553894e80bf017c3d8404980ca012405586e701e61f8431b800c81570194024862505ce1a5c52580ab02821b9c23386ab0982109c39684430bda11e2024c76105ce093c34b8a4b00ca0124055814104c6099423380430ee2056c4e389a1061e1aac54d8b7707ea0b9421387050e421ccc3aa84430aba28bc4c9415b80ca1b9c3ba41418dce096c14882a70552037435581410c4a0cdc11e8379029a237445f866e8283130414a86e708ce096c558866f124e1cb45bb8784822b045421085628157119c02482e714962edc4d18881109200a4043ca4b0d2e0b9c18781c90d550126032846700861d84525869705ce093c321830f0d5617141fa815b015616cc2e9838f0052077c132826305ca174402487dd010e08ec0a0887116ee21a20a0c697049e07244bd809b02821ec211dc5d307ea1a5c2f1408780ca021c0ad41df8dc6096c14882a701ba09142d684ad0cc218bc00683390a7107261fa80430d2e0b9c12780830f61056e0e48a4b0d2e0b9c355830f07ea0194371864300861dc43b0824f00520a8c56f87b104ca098c17282611412056c38e8a0b0b661a4c2bb85b5071e0b2c1678315062e0234380887b10b6189c2d383a88393292c34b82e70d560c3c1fa85c500ca1b8c23380430ee2093c413886112aa00a43d881c9010625742df81d503be1f0416541df849e1a5c3b880650dc6292c187802903921ec431281df0da9020e34b85790ba6020a0efc5c5062a1dec1e885b512b90726310862712ba1a4c4ad4087810e01c2055c06508ce1d8412782c9015607244db80290f7e23ec29385ab06d2092a0e4c065024f1b8c31080f38daa0cdc23e40ab80ca1b8c3b082e704b603cc0b68b1d01561b8c09382a9029a23720cbc6210b7d049e12d82a7052a0aa406e892f11ba0cd445c40f380ca1b8c0798339066e003431284ad087618b412183630ac615944e88591078e13dc1c2842e81e7019437186a501e6129c33b86d90c5a1fac2c8858d0dc6051c50684670cae195413485630aca11ac50b40f380ca1b8c28f85230c4a18bc2eb823f0a9e0de4148859108ce0e1c2de8993154a25c2055c6210b7e065c040c5ad16f9019603284670ec2292c34b82e70d4a093c18786ab0b8a215c01480810156266c07985c91346049c510816d17821a4c4cf412788ce096c153829505460aa406e892705de23542d68245066a2df411987810c5e22aa08ec59312d103ce525869705ce1aac055808101b2119c4d086a5052a249c1158969154e2802055c46714961a5c17386ab0d4a102c16482ff0886280404acaa712d5020e3b887e90b6a020a040c0d905ce0b24525808105fe20ec43a86970d561344233802900ca215c18783f500861dc4127825b054e0a5415182a901ba24a44ab88d704761b944d589af0b4a2edc2ee87210f621d542ba81de81031a942338a4b0d2e0b9c355840b00ca215c12d899b01020a9c14a82a901ba249c46a823b0886267c5b38a008103292c34b846713362a2c41b86a505ce1aac205806510ae115418783f50b8a010c3b88761049e288413181fd0e421c7438c87550e621cdc04086e513462edc4d0855d012a03cc1d383a50d160f9a040ca4b0d2e266c545883705ce1aac18783f500861d8451081fd0e321cdc39087490d4a1dc412d82ef063204740c0406588ce292c34b82e70d4a0194040899b0d5602ac37284c705dd02ae23380650af6292c187838f0c4217143b886d5062a2f943bd408383920b3a040c46700ca15ec52582e705920c3c17f838f0c4202040418956810300a43b0869705ce093c1518080810720c459e8928810328243d8406594960b9c164830f0baa26bc17f89a280c715b43d84061838a17744dc405f83fa049c30d404783aa05a45b082ca808b019407740438ec20b9c12780830126011c021806100c6011402f80810e4e099c0148a4b0d2e02aa041ca4b05ce0b2404188a905fe22b4155829505460aa444a8899111613bc4528aa711390aae5258761008e010c0308063008a017c040872700521a5c1278a2101571ec42be830e81070fcc22288a08103280c525830f07e622842e28bdb09821314456861d01b20a8c44c88bb0102018c030805f008e010c0418045054e0a54154888f112a222c176884305561b9c460860f0156001a155c89d0956053439680970ace107c553800d0556229230ec0d9054e0a5415182a9111e225444c888b0b5a0914377829304660db21f9ca4b07e62cda30dc57d18210fce2658a0287e30fcc1f886ac8c171bb441c4605847e1bbc0a683d506f2012c0cc40518112014417145e9893225da2e5c2a711fd171e49a829b11fd162e2c5885d0c09162612b872a884f2684265898287cf16fc2e0842707cd02ae055864886770b5419e833b0019))) (q (ReplayFast.packedGroup 6 0x30aa0f9cba51301077e0c3815081bf0e7450e857f03fa05fa023c0df008e14620e4c04701be0a3a0e2c0df008e0e620bfc04702fd00b6023802c8383011c37f403981be00e2011c0df008e008a018c0470061064606f8bce8317037c380418781be1be20c0c0df008e27f20bbc0df008e1ca20b8c04701be146a0b0c0df008e1c1a0adc0470e390566023871a82a3011c38c40b7851602dc143411f8c4222fc22483668133026414f41018dca14b40804105860a1bf408f830a80271b9423382c105e629241978151020a050c00a8013015209ba0aac21f1471054617987aa82830fbc01e411f86f6082c37e40fd8a3a148400640df90ca03f422180de8203129c00640fd954e21b207dc2450b560642077c49d1511037e434872310c902ae373835b0411029e2ed852e81430af40a8409d8952154a04dc6150a6e0e0426b409990aa1a8c4d240958b1e0e14507408f89d60332046c6e3094a28543168524810f0b1460a40838dca0c1441489e480db00ac5614065898210245a5886680c710f4377835706721894006856308121192023c047013d017e248804d830a01c2023c0471139012618282de808f126424980071141011610b81a4808717a44c440058d2e0b9c127825b14961d843b8804300920194002816d003e011444389cf0052013447f85cb164e1efc0b88263137a024c023805f01f20b9404e8bc501f602642fa86ad11c6262416685fd029a12ac10c897700662f0406f8c19138a02e449a85a50782067c19087010eda0ed43a9812f02c2166202fc76105ce093c0248045009a172c47f87bf000a05dc0148065110e007c0218a4b0f421a5c02f806d0f62020c35684cb00c62622041c083141501b61f884cf00da26242f4845c80db172c031c977143611e202fc049008a119c4d3404784b601240228029009a2c9c29a876105ce093c2e58263000a23fc0b881770f7e221c00f80650086292c34b8963061e1aac1fa81010e0a282c3db8087008e136c2bb845e809b01340df805e80c30e44236404d8092019402289cf0ee21d84525869705ce093c12d86ab111a03f417289b3059a0aa435f8481062a023c471404594961a5c02281bf00da0132022ca4b0d2e0b9c02286ab0ec2096c55a8bd100c10136525869705ce01143558761037e017c17284d1054625542228950808f1a5c12787b0808b011c1a787710ec2292c34b82e7049e096c355804d00c6135417880fd05ca2f4416680dd062a091404d804512fa110c04a898c80c72f4402f404d94961a5c01483b9009a018c036c2f100bd018e03289a3088a2612030c2e500bf00a434b824f0086001400f8a4b05ce1aac18783f500bd0136002801f0281011e002801f00ca010c525869705ce00a418786ab07ea07f4233804710a6235404384d1141605ec0a04047855229f200ec14d07aa10ec11986670e26012c32640058ec2093c1738267003a2c7403280430ee2292c34b830f0d560fd408080050af6011c3828a0b0e761ccc01482a90f6216d416582cf023e023403180ee808f1d8412782e704ce292c34b86ab02021dc418781f7059e023444f811f008e132c077873908b202842698455062a174c0308b1d0522012402186a504b60a9c56f80dd013601340c5806c809b115418a86970d4a0b24053808f12c601342ec8861089629345f0895307760c6a053c4d308aa0c5434b86a5136626b443a8a4d17c219c459f83bb0ce9026e12d82a701ba0a5404d40478ec2093c17382670d2e1dc4525830f03ee0b3c046889f023e0c5400286ab0202018458e82910d4a096c16482a715be0a5415480dd014e1cbc39b80ef09660bfc023809b9252247c117866e808f011c46889510816023e12280458dde0a4a002c0290ec20b9c58e82a90d2e093c3d88a4b061e0e3c2d9876105ce099c355810107ea018400e8b1d00ca0124021877104b6011443c89bd14160a9c2ce81f7113e037452682cf136a02342ba85730e06001439d87330eaa077c031cb77014d0116525869705ce1aac080830f07ea00740218771049e07140e087050e421cec39987550aba19e4265804480c31d8412782e704ce007458e806500861dc452586970052220418786ab05520fd4080808f071e26e403085b30e0a1c8438c87330eaa157404d8062811f01941738761163a0aa446f829512622b7c4af824f04ce292c34b80490d4a1aac014825b011e024c1488771008e1bc4277899500ca0922023c071030e011c0aa406580861dc43b08a4b0d2e0b9c127830f0d562edc54d83f50156115403284d102b22c74133801d0e0a1c84399875502b50566014806514960b9c024869715361aac18783f50086134400f87210e92093c3d888a70c350196055845514961a5c17380490d560c3c1fa8a9b00861d8412d802903e6007c03281bf054e2c9c172853517ad01960f98a4b061e175434b82e70d5600a454d8bb70ee20192055c1c91496012418785d50d2e2a6c1738bb70d561dc401481f3030226241dc806580ca03f42fe80ab02b22d543a94065803e292c187869705ce0194355418183e6007c0148a4b061e175434b82e70d560fd454d8bb700861dc43b0824f05e2105c39087370e9e1d24055804504c60a9c0c0800302b219ea022ca4b0d2e0bc41878771049e026c3d880ef023e01120f9c02914961a5c17380490d56) (q (ReplayFast.packedGroup 6 0x214114807b10fe0e2c1fe40798c4201e408386e3024e111c1a08203038e03da079c56901e62a9207bc0d901ee2484553892481ef02640148299126e25644a7895304aa15a4079c3b709261ec410b407f925611e203cc62100f21b8c07980790dc618842f2810900fe10ec2de8467087a123a03cc3590c42047c03c807501ed047e29786210db617942de811f088613dc3cd411f83d205aa084c5e5032d041e371811e81e318943fc403588ce0cfc092803508ce049403c833f020e0b3201ac035021203c201ac3cb006a0a12092c33f01b60a22083c22701e3036c1cd4035879607b402b80348133026423386528133119c05d86950d6a03c431889c3013218e41a18125035e041c09681e6824b119c35a809901e218e41a180bb0d2a18c44e182d7025a0494098893301b20a4414c8295053a258448c88e106ea1b9c11a843283cf04c44998299052a25841798918835f119c05d86950d6a03c43188548820f119c05d86950d6a03c431889c3013218e41a18291020e24cc14480c3019623aa098c6010511041e14c829512c2292448c40f188ce026435a80f102620cfc1bf810703ce0a3a083c4670d6a026405d86950ef2041c0d781ad0a5e0d62098c46701761a5404c86b512660b7c17681f5001a0b9406c82951232292409886da83eb119c05d8695126608cc16f86b50daa1b6c0fa86e7138108ce119816a85db119c05d869512660b7c35a807905da14bc36d42ed80f2119c05d869512660b7c35a82e506b21b9c1b342e588ce02ec34a89cc851f1b5414786da81e3119c05d869501321ad4046888501e108ce23380bb0d2a026435a8233126620b416fc4670d6a026419780bb0d2a270216dc2af11c5087e10f837885a70b6c169420188ce02ea0b3c1670401094e40a8474821305a40848ba08317094c0c542db949e14ba169c6e1149e298426f40538dd60bd419780530daa277c3f341018dca0404297862f147d04063728a75020104d618287d0801f0cd4370800f026a0742167cb4f00e1079e0f3881e859b0cec084c10905b5052e32786510dde17dc40c87f109e6052c1bb8563046204dc216800c85971bbc5c881c285931bbc16487f109e210f42fb856306d61992164c6ef05620b2440c865b17510b2621e86ef0836070c32e855485631bbc13286bd0b762062155c32b06590a4e12282bf06e5083e3738a3b0fc203cc31d800c823b1bb40128a230282083c30340bb81b20a4405d811d055625ec1498955059223cc15888d5029a12ac0198b22859302ec155897b00be235404f84a312d10af60a684ab011e2c8c135879300650a4e15682af11e6017c46a406380c609aa05dc0bb1219047608e899a81770a4c22180ba85270aa446a8295124e0a9c47980a105250aae3918968853f09141ea429392f621444c540bb93162a9c4b44031817600c2147c6250ded0a1608482d484fb014c169810283a30744558426989b226a2131c43b087a1bbc2f0826b148204a40a580850f2907fe0a682b705e60ca41ba86ef03fd05261628148814302840b5424b8b3e1b04375824b04c6053440583070ffa0a4413442638b3e202c131427b8dd6288a131c6c10eb61c343fe424b8b3e1bac304827b0d7a1fc413182450cca10f4125427b8b3e1bac36088190612092c405826114a61ff439e849f054e09ea131c59f0dd61b042fb86bd060a127c181875b029a098c066424b8d82092a13dc6c104d310e440142658a86208a131c59f0c12098c41185510a85098e242859f0c1209942fb843d117a118c24f824504c50996242859f0dd61fc4529849f04c2098e556873c84c309143c8424b8eb6164c4014145828a030c0724249801a10ec28e80fe84771dfc25c41b5836a14ba0efc73f02d5076e1f2872b0b6e16e412b83dd07b2076c0ef41bd82ca06f2119c33f1059087e607837484331d0406c4109821200d210bc4770f9e09f4535421592e62a9c4ca420b88862762030c09300c107de308818083eb01e403a85308227044c186826e82ef2ae44ee883c805f05dc3a5802e83871fc439a41a5876e0a120b0c0b101d5057605882b701d703ac0384141860a1e0a03ec8190d7a2094121807c825f01c422181b70a05048e05882c3032609c208dc65f1096225c21f4103868a1fda04dc1a908a100f615782ad11b2017c47b4001813615c4307867d007a040c57d80010fb21f5c2a387e30fdd040e40888130a8e2d743f7409b8ae21a64307867d08221b0c408880f0a8e1f5c2ca84150fc900f634c860f0cfa026c01e8afb00021f6c3eb88070fc6027c35386450a760502000c12f03ee048c0bb874b02c21e5c0c086990c1e1f944358001100a201c2a38b5d10de29f4323827b02ba070c0174001974e1a9c08181f507d612d40ac800107bd00f6407881314961f5c5ae809f0d4e1f9432283eb0a7e00f204dc1f7025e1a64307867d0f321e7404d81710eba1b0c06c811b0e4a0c7c40781c314961f5c0d28ba703ea21aa0fbc12f0ae21a64307867d0d8a138c29b89ed09ae2044407881307d610542a38a4b0fae2d74437809f174e21ac32386450a7e07d41a981c3079a1ed204dc5710cfa1e1c0b881230a2e14dc04d83bc825f15c434c860f0cfa04bc4098863042e08640fb86ca825f183c5ae812f0c8e085443741fd80f20ae41b68a8683ef1c443f1418d831a) (ReplayFast.packedGroup 6 0x289438580d7044d003e02181b7001e043616a80d8801f009c021820b001e03c60d680f0801f009c5a386e1066a1b54216800f04561fec31f87e7023e08f404b810d06bd08ae01386e105720cd45a386d5085a08ac4f78288801f009c15c8b4705a606c400742ed89422a220dcc36d03710b7e4ec8132837b00b40de808885b302841ac404380861d7c021812085af27645444149855223720a0c8d10552242203ac1e30ebd01ae4a1893b15b624e2021c16700ea027c0218075137a273c04f80270dda00a41a784ed04522bb4035869f029223fc0a082d7123613fc1d0414180ea052447f80270dda13b4035894d069e2bb4114869f137a273c014893504aa0b640a681410742246a16cc0750f49052601380750c16027c242814911c6128c4bb42bd8932241a0a0c2df004d01d60b38075020b009401340758282009c03a82bd020a0e5c04f80750f1d041604f80270dda00a42ab814d057604142ac848b09c10af604f892b01421e3a10fc02703ea03f203ac141013e121401386ed09da08a416c82ed029a0aec221872d0ace107c1b682bd00ea087a176c2d701b20b9634380dc85b3110c04f84850bda052627680270dda052435b42d7804e0c1422184dd0bd9050616b8141004e1bb413982d885bf0b0408242d9911229f20a0c2d7004e1bb415f81411046082451142d7811629f2139c2c1029a04120f9c985093225ca0edc9830bde218a0a0c141004d05be0b7891a82cf0354013410b83e6211c49d406980d20bec0ed881904e6042c0b3417782ee13cc55c4271815209c20bcc56b0b9e05e42c0403b80d200ec05d429792a2125c4ab41db85f61ae207cc5710f520e74564857f04b213340ed87c28043171440c857f01f20082051c4cd014506964958983130225e40d2896481870a440c78ab5052e030c0b142c789322482151c935123627cc4bb428b853224d2111cb53137e0ab4111428791d20284465422390a223ba026c39f0991009e11180270e46253c5a1892101b20ab402680a111d9009e01389511686248c06c82ad055e23bc05088d084a30e4c1ee83b10705088e0138528831709440c540278886009c09681eb830a03620cbc915120e242c489850d058d063e0cb82af0f5d061615181968267022c23c412f8a0e14244cc4027804e036202dc1850265013646782af129d009e0138120807b258c15688fe804f063c02d82d7052213b4374804d05f606a42a680b102ba12ac02f86cd02da1bcc003846d04520a1c1c883f9080e07ac18a80270b6204bc0dd8223007a2562111c58308d22b843e141a985220b5c05b8268809b0b5c14884dd04da0134134418f85ae0a4422b84dd04de09b4059805d031e09a205bc44300e2017c0d480b6826706a4243828b039a04cc111834a85af078402f8740811f0534255808e852b069c4e5421195b22372105c08b01b107ee26587df13750386265850a803b16ac122814d053e1bbc1178add003a18ac282852101c10666375835d0a8a0d3435e8431033107de30981f68243082c04f40478242060402380ed03221d0a00fc57f0b0a15bc0fd801e81ff091440c86eb01fd06ae31981ab02d505260a685ff0dda0524301840305ad052612082110f21022e045829502921e242218aa712150526480878481ff0c240a4408b8f122a9c391808a81c3091407f84a9087a158407087f1157d0b5e37688230acd0b5612d82a701b90b3615488d2850b0aa44f641df899a03a40ef845c837306e43d68288840f18ac3ac89f7001a10ec1038662848f0adc05640398b1200e211dc483071a0eb210bc21706d908b618a822e843b09ac21e80fe838b15c41db847682070adc422805081a3040c06840bb817607120efc23b0f3d077619482d516d618f41b98ba110f90716142805c82cf0b643d18166836b1ae435b82850fe106862b581dd02ea068438f4103820618ec0ef40d1836a30a458a80d1001906de06c809f022224144ea8ab5055e231c0508ad6814f1b74053827c8223049c0db81c5022206dc3738365118e2bcc04f41c583ce06de0db86e7176604b20dbc1b7118603620dbca43066e18940a686e7025a12a44f086d28223242c04f86e7092a231c0a681c5012e03c2070c2c506f60444070413f836e091a016c089045a28c2001c599043a00bc001802c81e700a40794045808a04fa110c2b30441089e27682268003172400040538202014a0f4c6e103d10af62598532851f12cc27d40158966005205dc4e901750a1627380ba8467112c05d4229888a02ea032c40100c907263428708817b28440e44031817a00c20e8c33503a1089e3588586803b1bbc00e42178dd62972104c2111041080e014831c80a30adc02841c58dce08220bfc6ed060d008601081c4803f007c0bf41f5866228a2029c2fd00a507b616082bc83d30c1445140d78dc2035a0f3c6e506b506be2d489e8834f1b7423f414f8252053a0cbc94f13aa2ad448282a9119a0284553895282c718ac3ac407b824e0a8c03d4131814204b64858aa7120d049e4ed890e824b1a74363411f818e058a084c185034d01e603c835900f203de07b809e820f216446d40f78886127203dca2712ad01e631086e30daa023403c81270dc6041c310834900f6256c03c86210dc6049c083834900f624b414c80790c421b8c0e388b080f7119c5b781370c4a)))) (q (q (ReplayFast.packedGroup 6 0x1ba402140038006009c405800e8007010c013801d004a01b4001802100720b5401d803111fe23bc0518aff11e100ee001802100720b544bf89bd01462bfc4c740318006008401c82d5007600c44e580a3127e1a32018c24d00060b5400e80270d3e15ac02b8989105e028c029820f12f208944c0810b0ce6067c0d081c90ed21f3c14085990c3200c201dc00300720b5400e804100760a544974041804e26240f3892280771a7c00e8479093600ec17e8068807723240d388e2807306dc48d4021804209dc001840c8043000c01080dd11de10e4476402180060084488897f05aa10e44b64021803a0bf40104023858e248a010c0030042260c48a82d5087225c2010c01d004e00ec0a6869b0dda000c2b580690522022c16a809102fe20744848903009a00cc4838b0b073a242c28681df00421ea404085c501720b2c10b828880430e74013801d0ad6053406986ed04ae0964400800d0876158c21280210f861f2c387825108c200e405240218ad6009c0bc8ae70b06008401181c306fa0102034c01d004e0534376868f090a01340348923057602440bf856101fa24aa034c0570932093c49c404d857a242201dc00305ca1eca00ec0bb0006007401d8043004e01340518a2510320be411b404d804e010c01d8a07004e007401d849d0086013409a806d000601a447b88f511fe23ec47388e90a1215ac0a9406995d2275a026c027026a1bac034403b8076013202bc17b0ad6116c23c403b8006003c0518b26803b010c00e80270566015c01386eb0076300c13d811308120a3a02bc027060a1bac11a899d00f90076021804d014e0072026c9d9000600740db82d50d1d00760018b26803715bc2c040038052009c00180d5004e010c00185f10b5a14f412280b48007010c00e8027009a000c374808b101624ac34640038086013400d80fb034e04140dd897700da1ba400e8999008603ec4e283b70926272c06f81cb04ee06fc27f891b051a2a9428a80ef038a1f3c15486170a1e000a026c04300ae01e40138083009901e600e89d90266015e00d80270086091400e82b901ae266400d801d0086009c12282b901ae26f407d807f136604bc0cd8079037603bc02b8989020225da077c04301be072c07d89c509fe11cc1db897681af009c375827d066a04ac0e84079804e0914375880b026a01e407789891236188c1998781060101fe03680428037010c00d80d7004e0074374880b011601fa06bc04300361b04026801d05bd013601382450dd60c1415f8a41052605cc13f81291032066200dc0270086091400e82b90176037c06b81cb01f606ec07c8535125601b40d2804d136a26444a2896f0a1a04040cb80ff049e092c00d4101823a009a026c0bb01ae010c07d801d004e01b40d2892b03760ae4360810103ae092c30a8803023a0132080c0bb01ae010c07d801d004e01b40d2892b0376037c0e582b90202263c4c9893d12ce043c485811d860a2022087c6a108f213943e1825e820302ec06b804301f6007401380f900da06940dd80df03960ae4286848912721ba407fc1a50a6a06ec1228197049e006c11686c881f7009c15c82450b5603ea07cc0bb01f103ee01386eb01f61fc42fb88410d6d03ee01386eb0bf503e600e813880db009c375806c81df04142f38027048a1bac33283f70b2d037e01382b905ea0ca450f40d7803a041416b40bb804e202c02140818d361434129401d8052009c0218245014602ec00e85f10b5a14f404080b5804e1bac2f8884b0802213a040c0270dd616b41f685f1010203ec05a40bb804e1bac182882914810076021801d00af202c013401d8176015c00e80430146009c24e823301ae26cc48d89bd12ee26244e284c30ad21f2423c808b04ba10dc27a86a31299035e02b80ee8177010c051816f05da015e01380430176202c02b40bb804e053407f82c5095205fc06681c280af010c051805702dd028e080802680af08cc02b821f003a010c082878f014626040a08a3c8147009c3758245057201243c78535003607d4051800d059210ec13282b1029e158a051c0270dd60ae4051869b037600ac12281bf0c1211e405d8453049e096412b8911103a241c489839d01f217342e780d70f9e1f143d080df099a117206bc4fd10de0ecc0ce8187039a05440b684cd0f91028e01382f503b90136108891480371a6c0dd878f0f621cac3c687cf0f861e7c23c8a8f0176006c46c8911086a25b200dc643037e006c4838913143a21bc0b6819d1689006e3c7804d08e2028c1548159119e168c00d40bb8292245205ac027048a1bac0a5844f0a7a08c421e87f10aaa070a024c14706660de200ec0270086202c00e80430b56009c16982450092022c24e80b514be262205ac01d093a009c02182450b56012404582d314be0a8a036c1b50bf2206405d8ab2803b110c021801d004e09142d5804900ad007601380ff058a007202bc78f0265012615c80a100d9010e01380430dc2003c385811f00ae035408e84ed009202d4139855703b102d60138057001e0c14021870b01aa047427986e102ee083c612851f038e22d4210809d0169015e08f80270086003c0f483050e161b8410080d7051e015c08780db0df9035e021800f01b6035a08fc0270086003c0f48a25057e047c104805c823f009c021800f0e160afc08940d7804e) (q (ReplayFast.packedGroup 6 0x14c1ac40b7800a16ac0d888b30181014e002804b0076036402983fb04d1014e00280c106a2016c33585048097014c01d80d90522012c294405380760364148804b00a6027a025c1b90c52086a01dc04b007603643a081e1016a22bc011c1830532008a05ac05f000902be05a82990171029e14589628077012c06c807d007609a403b809d813a088a052c2ad11dd027600284dd0a9a057408e803e80ef00140168a31095201dc1a5403b807601c4294403b807601c606c829100e1020e16d896280e302dc002404d816a0ab402b403d86b2003606c8269001a08cc06c803d013e013406c8029017e0a5c36882ad0a1223d2025c0830102012c0388128812f236c14e892c812b001413585e10f26151411885008107020c528800500fa020c048c1ed0a51020e002807d0dde036414880290116020c44485c709520534019806581ca0314124823f06f60de416e826b062a0194066408b80fa036414880830116110c0488275013d0246491829d11a1022e00284a9029a08bc14f808b026e0d34135843d0c0a0332045c005043a0a7a041c07d088600e40e7407f91960a7448e407d81ee0d6203dc8f5053624a2038c0050932128c05181ed0149016e00282b503620d4405083e10056016c064406b817620fc08d40438f1e010c4954063889a064c04a4061871e1f145258069162e0184170894f12b225442b58ada80c3250c2b5806a80a700144ec81ed0bd9013e51a83c4809b132c0654045800a02842d7810280870534373851f095202743a38440808300140a682c10dce0cd41108346807f001425580b109ba11b407c8389075500d600284ab01620b040a680e700be00ca018c04f14e60014058828308f500be0ae8004803b00fc002401b800a091415f814d045e018c14f4019800a053416084a901c9003600281bd0a99002612d8005800a002406c808b156a04c40c7400983d60016002802f041e0022002c00500a600d2002c05307b6014c09680d90116014c00e802f001200a416a8041029a003401884ab042a0014114850d154e00644b689390baa0b9c348831517cd001600e8009003208540188277005e00a4419804d0e2a259c4c7800505ce175433687e3101e20143ff809f17fe2db43b1876f008a16cc114805d00861d44030807101d203ec0ba801a80c307c40be89d104ce01842c240718ea22db417380d5017a15bc097405d864e0382022c993027a1834523400d8b52007400c81b1042606bc4f3840f146616841c2836f001a047c07781fc805f082c004802f02220cd40228be705a90116004802f01a22e32020c2a9059a2a9c467402f86b200a459380d901160284295400980120264053802f050a0292017c009014e0434004802f006b01fc5538080805f002404c80a1011627b2004c05d003a0364148808b0012244c16a82a911b6053401a89c50dce1de419a8347005e021c04b82410c4a0d9c020807c806b002406c808b12260b5415488db0142020a004c0090276002402e80d90116027c01a839705c900d60508b10805f1de401a400981b2022c00482d5052200bc1948045153a13e42438070808b027c003892a805f036404583290522023a004c0d905aa022c02e802f001203c41ed400985aa0284154800911c500be10080d905520a9c16a807b011609dc1488029069e183c04880af0f9e1f8c407809f01be03d42888513127a033c4b381710eae01141e6802e808b07e40228648815f00143f940918c1e0a1c002880f0f8e0c54047c48702d500be2cd859502be00ba041c6fb151101ee04f801d0106110c03d4083932a124c4b9407b803a07ca02ec05d02660174083805d13da0fa202ec05d00f60434088407b86aa017616c820a8097164c041401d81b2007404580c30271007603d813901b2022c00e80dd0d0e0364045813900f600743778291029a00c404884ab011e00cc0738145015e18ac006805d0876090c60b856700960f5203dc0d900f6036409c808b03de0b5409341398272244c029813a827304e402980d905aa061452886ef048a0364045822f04c205341b6843b006212ac4f0856700960eba09cc05306b104d617584d10d9d04ce487891314fe231a083c2a9020d032e262897c80170cf4005407780ee1484065823a820306fc080412f81da03ea070c513024903565b685df0afe056c1ca818b01a9003e00780e08007000c00781fa808f003c023412b800612c2094c003112503ce00780f2808b003c022411f8006162a08ec00314f104660078744822b000c150411380060a92087c00302ad042e0078202820b000c357410180061dda07fc003040903ee007867881f3000c20940ef8006046206fc00f1121035e0078a5681ab003c3a140d3801e1f4a05dc0030de902e60018932816b000c4b040a780062462052c00311c1028e00189868133000c4e14083800626c2040c00312e901fe001899680fb000c1894079801e0b42036c003062101a600786a880af000c47e4053888600c2026c93d00322492024c49312d9010e007818103ee296c60640318062242406c808b02820b54050894112f1010608a863e807702840e7403996160284019403191ca14a404f80d90f1e022c05082d4804f000c20e40258c3e16ac010cb6502d500763778245057201240b1400f8132000e014800302ce0072001c003003a) (ReplayFast.packedGroup 6 0x2c019833f010a038c07e809309060f0c2158423020a012c08b84990005008e0048218800b00b4002401d8a9a001200cc0890009005e4068004802702c4002400f856e0012006c00d0002023403e400d800a0024000800d0026003c02680190b4e008c095801702d50066007800d0026015c0048100801f0034009800906c2000400680130012006400e800f0431008e00280b1106a2cc4167400f800a169c15b824715d617cc0078206803b001400680190b4e06540008013001201ac2f980db015900660068013001208640028201000200340098009056e091c0ae85f30a5201440de808905c6002c13681b302d20c5416e87b90032203c5258a7d16ee00f200cc0d30ab61c8c4014013800a0b0c00e400d8012003400980188043002400cc04d01b1004e0068009043201f40068201000e1d3400380190026027c00283fb1255004e0028007056e000401480130952014417180c7005a06f4005831501fa09b424182dd097e0f8c04f886713c61dcc30a84188033002400384cb002b00f406c4007800a000405884ab0a9a13740b68055041a0b7459889d108da001c1c88bd5080e17041c7809f02320122009c009096d003e19e88b6801b001402f874d013e001401c805f0012008c53e4009800a000417982c1001202b40c683d304de0164054800d0402004c524832f002a1f540a1815506e1003604f800500020bcc00483d3003207fc0f1800f131200ec53e4009800a002400081e3003207fc006809f001f126402380d8801b00ec06c4009800a00040f181a30012001400081e305e60034197875f0dce021a006c005001a00040f181a300520084265809f12561264012843712ee24844b6887712e20e3c06c84e30ad609e40074025800a00040f181a3001a0bcc4958499009606ac15588728043027c002800103c608cc4954019800a01d4000400d803200cc006809e8033001400082f305820a7c03a400d800a00040f182f3093a24ac0a686ef00321d9c0628248800300040e7800501b200340d48001804203641488025001a1d040158001006e088a015c0d9001a00843a0802f004b003406c8021004a00f404f872303060ab44764025800a008406c800d0e820a44058854d09ba20340c486f3023a022401f83588043003406c8039016a006e011809e801b000400d80d9001a222401081e7013e10a402140218a56003606c801b004200340274021800a008406c829102c1008600d800101b2008401280ab009d0096010801b01b2009403d870d00750096002800114e6031c1ac4021806a006c000802101b2011c2c9807a804300c4002401b803600840e7401b80360084000875f0086027a00dc0210002006c3af4021800a00840918024804302d40008021041e14aa010c02101b202d404b80610a82110c0158067013d00ae06c829d04aa233c07988d28043003403887f5000203641488335011d0036002800114e6031c020835880030364000802b04d21d04010800d0446014e1fd8004801b0364000802b0042088c06c8001005601343a0826900ee003201ec0a512a1008600280d9000200ac1348291016203ac00280d9000200ac13487410a9a137408e80b1009a0084148880d0b6200fc09f803c8057014c0e7800501b2000402981e10522016c0c984bb0d6603fc2a580b3005601bc04d806c80b7001406c800100a60784010805d01820d44335850500b6294202ec08302260abc08a4053816a036400080390046220a01cc0b5003f02842944001803e073c00f800101b200e4027c03b0e46011e476829b124100ee3b288ee8073027c01d8039003e24aa01dc75f003f009406c8291000200cc0908005029a1232000c03b0a5200ec00080118146002639180808003001401d8001001216a4031400980761d3404f8021007606fc1a7878b03e60044408880f10262db45258b5d0466002458984990baa25b2004c009102e013c4b2897f0baa2dd403482eb099e007c1e786450c96184c0e04011807600840f980530f1600a400881db083212645dd8920802300a4010803b03e6014c3c58bff0b66011c24c882b12da24842ea8255064608e4119805d001e2c4c0fb856f03221ffc3a880ed0ede004403c4047800201f40d58029004200ec0f980530f162ffc2378535105e17bc491897f024a034c06b82550baa1824119805d03ee019440287ff008e1dbc03c81d50b8501961748b75026a133c0ac405380e2073c038807d007214a2000c03b00a600040e7406180fe0362029c0a3010212640944001807614a406c807d0076014c14880610e9a008404f877303e6000420c4061800a12a40c9814d00c217ac2c883ff080a0e8c2af827101fa07940844061800a09ac0e940538076008408287230097043c4bb403b816a00962218a5080430364029804b0076029c010874103c202d44e94021800a03643a081e10b5602bc1488025016a0f24030880f021618240104053800a014c02580d900ca2224048807c80cb0014029804b0076036414885ab048a01f437780650056098c33386690c5602540398409028e12bc0664065800a1bbc12285ab03da08bc14f826b087a2ebc420862b026e1c5a029c005009603641488029011622242e3803300a603dc377814d09520192029c057053602e2025c0d900960a4401d8053016e02ec04e82688177))) (q (ReplayFast.packedGroup 2 0x5a001c027000202d40104001800e000c00280070002002442883d68007001c0048003005e0862001c0070006008a003c0b5000214a2002c0090029000e003807c8003000402980028003003400080450005000600080038886002400d80d8800308cc221807d09520034000800f0142006417180c7000a) (q (ReplayFast.packedGroup 1 0xe2218a51000300040018009015e0362001c001000600bc00840038002000c00080090032001400f804d13da0efc04c4005801e004c00e80b502ca) (ReplayFast.packedGroup 0 0x18001039d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2409742 : (runProg 6 (evenMask 217) (s2409742,get4 s2409742 0) p2409742).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  intro h52 h58 h60 h64 h100 h105 h125 h188
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2409742 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3874,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u70 Z1089 70),(R u70 Z1946 70),Z2801⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3971,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1346,Z2214,(R u57 Z3012 57)⟩,⟨⟨(R u6 Z651 6),Z4048,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1518,Z2380,Z3321⟩,⟨⟨Z868,Z4117,Z868,Z868⟩,(R u1 Z1653 1),(R (R Z2563 u52 52) u58 58),Z3629⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3909,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1142 71),(R u71 Z1994 71),Z2834⟩,⟨⟨Z437,Z3993,Z437,Z437⟩,Z1387,(R u60 Z2242 60),(R u57 Z3123 57)⟩,⟨⟨(R u7 Z701 7),(R Z4065 u100 100),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1546,Z2415,Z3378⟩,⟨⟨Z913,Z4135,Z913,Z913⟩,Z1715,(R (R Z2642 u113 113) u123 123),Z3708⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3926,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1200,(R Z2060 u100 100),Z2858⟩,⟨⟨Z503,Z4013,Z503,Z503⟩,Z1413,Z2329,Z3211⟩,⟨⟨Z761,Z4082,Z761,Z761⟩,Z1575,(R Z2456 u64 64),Z3472⟩,⟨⟨Z952,Z4154,Z952,Z952⟩,Z1786,(R (R Z2751 u113 113) u125 125),Z3763⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3953,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1291 u58 58),(R (R Z2141 u41 41) u58 58),Z2907⟩,⟨⟨Z576,Z4030,Z576,Z576⟩,Z1485,Z2358,Z3294⟩,⟨⟨(R u1 Z811 1),Z4100,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1620,Z2484,Z3564⟩,⟨Z1037,(R Z1875 u5 5),Z2771,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1097 70),(R u70 Z1951 70),Z2806⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3978,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1371 u89 89) u123 123),Z2225,(R (R (R u60 (R (R Z3074 u52 52) u58 58) 60) u64 64) u188 188)⟩,⟨⟨(R u70 Z667 70),Z4052,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1523,Z2385,Z3331⟩,⟨⟨Z876,Z4122,Z876,Z876⟩,(R u105 (R u65 Z1675 65) 105),Z2583,Z3644⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3914,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1150 71),(R u71 Z2002 71),Z2838⟩,⟨⟨Z450,Z3997,Z450,Z450⟩,(R u60 Z1391 60),Z2256,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u71 Z720 71),Z4069,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1561,Z2422,Z3385⟩,⟨⟨Z926,Z4140,Z926,Z926⟩,(R Z1741 u100 100),Z2677,Z3718⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3931,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1212,(R u121 (R u105 Z2100 105) 121),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z516,Z4017,Z516,Z516⟩,Z1428,Z2334,Z3237⟩,⟨⟨Z777,Z4086,Z777,Z777⟩,Z1581,Z2464,Z3495⟩,⟨⟨Z981,Z4160,Z981,Z981⟩,Z1800,Z2755,Z3780⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3957,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1306,(R u105 Z2150 105),Z2911⟩,⟨⟨Z590,Z4034,Z590,Z590⟩,Z1490,Z2365,Z3304⟩,⟨⟨(R u65 Z830 65),(R Z4104 u100 100),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1626,(R u57 Z2490 57),Z3574⟩,⟨Z1048,(R u6 Z1909 6),Z2784,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3883,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1103 70),(R u7 Z1967 7),Z2814⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3982,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,Z1375,(R u60 Z2229 60),(R u57 Z3106 57)⟩,⟨⟨(R u70 Z676 70),Z4056,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1531,Z2396,Z3339⟩,⟨⟨Z884,Z4126,Z884,Z884⟩,Z1693,(R (R Z2592 u113 113) u122 122),Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3918,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1156 71),Z2011,Z2843⟩,⟨⟨Z463,Z4001,Z463,Z463⟩,(R u60 Z1395 60),(R (R Z2275 u100 100) u124 124),Z3198⟩,⟨⟨(R u71 Z727 71),Z4073,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1565,Z2430,Z3415⟩,⟨⟨Z933,Z4145,Z933,Z933⟩,Z1748,(R (R Z2699 u100 100) u124 124),Z3733⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3942,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u57 Z1225 57),(R u121 (R u105 Z2107 105) 121),Z2889⟩,⟨⟨Z526,Z4021,Z526,Z526⟩,Z1454,Z2339,Z3257⟩,⟨⟨Z787,Z4091,Z787,Z787⟩,Z1589,Z2472,Z3519⟩,⟨⟨Z1001,Z4167,Z1001,Z1001⟩,(R Z1820 u52 52),Z2761,Z3787⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3961,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1319 u89 89) u122 122),Z2175,(R u57 Z2927 57)⟩,⟨⟨Z616,Z4038,Z616,Z616⟩,Z1500,Z2369,(R Z3311 u124 124)⟩,⟨⟨Z847,(R Z4108 u100 100),Z847,Z847⟩,Z1634,(R u57 Z2499 57),Z3591⟩,⟨Z1057,(R u6 Z1923 6),Z2790,Z3839⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3904,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1124 7),(R u7 Z1978 7),Z2819⟩,⟨⟨Z427,Z3989,Z427,Z427⟩,(R u60 Z1382 60),(R u60 Z2237 60),(R u57 Z3116 57)⟩,⟨⟨Z686,Z4061,Z686,Z686⟩,Z1537,Z2404,Z3372⟩,⟨⟨Z894,Z4131,Z894,Z894⟩,Z1701,(R Z2618 u52 52),Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3922,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1184,Z2040,Z2847⟩,⟨⟨Z474,Z4006,Z474,Z474⟩,Z1406,(R Z2299 u41 41),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z739,(R Z4078 u100 100),Z739,Z739⟩,Z1570,Z2437,Z3443⟩,⟨⟨Z942,Z4149,Z942,Z942⟩,Z1760,Z2722,Z3756⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3948,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1235 57),Z2130,Z2896⟩,⟨⟨Z557,Z4025,Z557,Z557⟩,(R (R Z1479 u89 89) u125 125),Z2348,(R Z3261 u125 125)⟩,⟨⟨(R u1 Z798 1),Z4095,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1613 u64 64),Z2480,Z3546⟩,⟨Z1011,Z1860,Z2766,Z3805⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3965,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1323,(R u105 Z2198 105),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z633,Z4042,Z633,Z633⟩,Z1513,Z2376,Z3317⟩,⟨⟨Z858,Z4113,Z858,Z858⟩,Z1638,(R u57 Z2506 57),Z3615⟩,⟨(R u6 Z1073 6),(R u70 Z1938 70),Z2794,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3875,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1091 70),(R u70 Z1947 70),Z2802⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3972,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1356,(R Z2221 u123 123),(R u57 Z3013 57)⟩,⟨⟨(R u6 Z653 6),Z4049,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1519,Z2381,Z3323⟩,⟨⟨Z872,Z4118,Z872,Z872⟩,(R Z1661 u41 41),(R (R Z2565 u52 52) u58 58),Z3633⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3910,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1144 71),(R u71 Z1997 71),Z2835⟩,⟨⟨Z440,Z3994,Z440,Z440⟩,(R u60 Z1388 60),(R u60 Z2243 60),(R u57 Z3124 57)⟩,⟨⟨(R u7 Z706 7),Z4066,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1547,Z2416,Z3380⟩,⟨⟨Z916,Z4136,Z916,Z916⟩,Z1725,(R (R Z2644 u113 113) u123 123),Z3710⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3927,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1204,(R u121 (R u105 Z2093 105) 121),Z2859⟩,⟨⟨Z506,Z4014,Z506,Z506⟩,Z1415,Z2330,(R Z3232 u64 64)⟩,⟨⟨Z771,Z4083,Z771,Z771⟩,Z1576,(R Z2458 u64 64),Z3485⟩,⟨⟨Z956,Z4156,Z956,Z956⟩,Z1789,(R (R Z2752 u113 113) u125 125),Z3775⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3954,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1292 u58 58),(R u105 Z2144 105),Z2908⟩,⟨⟨Z577,Z4031,Z577,Z577⟩,Z1486,Z2359,Z3298⟩,⟨⟨Z814,Z4101,Z814,Z814⟩,Z1621,Z2485,Z3566⟩,⟨Z1041,Z1886,Z2776,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1099 70),Z1952,Z2807⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3979,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1372 u89 89) u123 123),(R u60 Z2226 60),(R (R (R u60 (R Z3075 u58 58) 60) u64 64) u188 188)⟩,⟨⟨(R u70 Z668 70),Z4053,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1525,Z2388,Z3333⟩,⟨⟨Z878,Z4123,Z878,Z878⟩,(R u65 Z1679 65),(R (R Z2588 u113 113) u122 122),Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3915 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1152 71),(R u71 Z2003 71),Z2839⟩,⟨⟨Z457,Z3998,Z457,Z457⟩,Z1392,Z2262,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u71 Z721 71),Z4070,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1562,Z2424,Z3386⟩,⟨⟨Z928,Z4141,Z928,Z928⟩,(R Z1742 u100 100),Z2680,Z3719⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3932,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1213,(R u121 (R u105 Z2102 105) 121),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z519,Z4018,Z519,Z519⟩,Z1450,Z2335,Z3245⟩,⟨⟨Z781,Z4088,Z781,Z781⟩,Z1584,Z2465,Z3501⟩,⟨⟨Z993,Z4161,Z993,Z993⟩,Z1801,Z2758,Z3782⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3958,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1307,Z2154,(R u57 Z2919 57)⟩,⟨⟨Z596,Z4035,Z596,Z596⟩,Z1491,Z2366,Z3305⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4105 u100 100),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1627,(R u57 Z2493 57),Z3575⟩,⟨(R Z1051 u69 69),(R u6 Z1914 6),Z2785,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3884,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1110,(R u7 Z1968 7),Z2815⟩,⟨⟨Z421,Z3984,Z421,Z421⟩,Z1376,(R u60 Z2231 60),(R u57 Z3110 57)⟩,⟨⟨(R u70 Z677 70),Z4057,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1532,Z2398,Z3341⟩,⟨⟨Z886,Z4127,Z886,Z886⟩,Z1695,Z2594,Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3919,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1163,Z2028,Z2844⟩,⟨⟨Z466,Z4002,Z466,Z466⟩,Z1402,Z2276,Z3199⟩,⟨⟨(R u71 Z729 71),Z4075,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1566,Z2434,Z3417⟩,⟨⟨Z935,Z4146,Z935,Z935⟩,Z1749,Z2700,Z3735⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3943,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u57 Z1226 57),(R u121 (R u105 Z2109 105) 121),Z2890⟩,⟨⟨Z527,Z4022,Z527,Z527⟩,Z1468,Z2341,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z789,Z4092,Z789,Z789⟩,Z1598,Z2473,Z3521⟩,⟨Z1002,(R Z1823 u52 52),Z2762,Z3789⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3962,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1320 u89 89) u122 122),(R Z2191 u41 41),(R (R u57 (R Z2929 u41 41) 57) u58 58)⟩,⟨⟨Z622,Z4039,Z622,Z622⟩,Z1508,Z2371,(R Z3312 u124 124)⟩,⟨⟨Z849,(R Z4109 u100 100),Z849,Z849⟩,Z1635,(R u57 Z2502 57),Z3596⟩,⟨(R u6 Z1063 6),(R u6 Z1924 6),Z2791,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3906,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1127 7),(R u71 Z1988 71),Z2823⟩,⟨⟨Z431,Z3990,Z431,Z431⟩,(R u60 Z1384 60),(R u60 Z2239 60),(R u57 Z3117 57)⟩,⟨⟨(R u7 Z688 7),Z4062,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1538,Z2409,Z3373⟩,⟨⟨Z897,Z4132,Z897,Z897⟩,Z1705,(R Z2619 u52 52),Z3690⟩⟩,⟨⟨⟨Z141,Z3923,Z141,Z141⟩,Z1189,Z2045,Z2849⟩,⟨⟨Z490,Z4007,Z490,Z490⟩,Z1407,Z2306,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z755,Z4079,Z755,Z755⟩,Z1571,Z2440,Z3446⟩,⟨⟨Z945,Z4151,Z945,Z945⟩,Z1763,Z2730,Z3757⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3949,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1269,Z2132,Z2901⟩,⟨⟨Z563,Z4026,Z563,Z563⟩,(R (R Z1480 u89 89) u125 125),Z2351,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u1 Z802 1),Z4096,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1615,Z2481,Z3550⟩,⟨Z1013,Z1866,Z2767,Z3806⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3967,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1327,Z2203,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u6 Z638 6),Z4043,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1514,Z2377,Z3318⟩,⟨⟨Z860,Z4114,Z860,Z860⟩,Z1639,Z2541,Z3616⟩,⟨(R u6 Z1074 6),(R u70 Z1940 70),Z2796,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3876,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1093 70),(R u70 Z1949 70),Z2803⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3976,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1365,Z2223,(R u57 Z3014 57)⟩,⟨⟨(R u70 Z661 70),Z4050,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1520,Z2382,Z3325⟩,⟨⟨Z873,Z4119,Z873,Z873⟩,(R u65 Z1670 65),(R (R Z2567 u52 52) u58 58),Z3639⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3912,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1146 71),(R u71 Z1999 71),Z2836⟩,⟨⟨Z442,Z3995,Z442,Z442⟩,Z1389,Z2250,Z3158⟩,⟨⟨(R u71 Z714 71),Z4067,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1549,Z2418,Z3382⟩,⟨⟨Z919,Z4138,Z919,Z919⟩,Z1727,(R (R Z2646 u113 113) u123 123),Z3712⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3928,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1207,(R u121 (R u105 Z2096 105) 121),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z507,Z4015,Z507,Z507⟩,Z1418,Z2332,(R Z3233 u64 64)⟩,⟨⟨Z772,Z4084,Z772,Z772⟩,Z1578,(R Z2461 u64 64),Z3486⟩,⟨⟨Z962,Z4157,Z962,Z962⟩,(R Z1794 u100 100),Z2753,Z3776⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3955 u100 100),(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1293 u58 58),(R u105 Z2147 105),Z2909⟩,⟨⟨Z578,Z4032,Z578,Z578⟩,Z1487,Z2361,Z3299⟩,⟨⟨(R u65 Z821 65),(R Z4102 u100 100),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1623,Z2486,Z3568⟩,⟨Z1043,Z1892,Z2780,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1100 70),Z1958,Z2808⟩,⟨⟨(R u1 Z373 1),Z3980,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1373 u123 123),Z2227,(R (R u60 (R (R Z3076 u52 52) u58 58) 60) u188 188)⟩,⟨⟨(R u70 Z673 70),Z4054,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1526,Z2394,Z3335⟩,⟨⟨Z880,Z4124,Z880,Z880⟩,(R u105 (R u65 Z1681 65) 105),(R (R Z2589 u113 113) u122 122),Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3916 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1153 71),(R u71 Z2004 71),Z2840⟩,⟨⟨Z459,Z3999,Z459,Z459⟩,(R u60 Z1393 60),(R (R Z2270 u100 100) u124 124),(R Z3183 u58 58)⟩,⟨⟨(R u71 Z723 71),Z4071,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1563,Z2425,Z3390⟩,⟨⟨Z929,Z4142,Z929,Z929⟩,(R Z1743 u100 100),Z2686,Z3721⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3936,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u57 Z1220 57),(R u121 (R u105 Z2104 105) 121),Z2887⟩,⟨⟨Z521,Z4019,Z521,Z521⟩,Z1451,Z2336,Z3246⟩,⟨⟨Z784,Z4089,Z784,Z784⟩,Z1586,Z2468,Z3510⟩,⟨⟨Z998,Z4163,Z998,Z998⟩,Z1804,Z2759,Z3784⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3959,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R Z1317 u89 89) u122 122),(R Z2169 u122 122),(R u57 Z2920 57)⟩,⟨⟨Z599,(R Z4036 u100 100),Z599,Z599⟩,Z1494,Z2367,Z3306⟩,⟨⟨Z845,(R Z4106 u100 100),Z845,Z845⟩,Z1628,(R u57 Z2496 57),Z3577⟩,⟨(R Z1053 u69 69),(R u6 Z1918 6),Z2787,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3898,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1116 7),(R u7 Z1971 7),Z2817⟩,⟨⟨Z424,Z3985,Z424,Z424⟩,(R u60 Z1379 60),(R u60 Z2233 60),(R u57 Z3111 57)⟩,⟨⟨(R u70 Z679 70),Z4058,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1534,Z2399,Z3352⟩,⟨⟨Z889,Z4128,Z889,Z889⟩,Z1696,(R Z2615 u52 52),Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3920,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1172,Z2033,Z2845⟩,⟨⟨Z469,Z4003,Z469,Z469⟩,Z1403,Z2278,Z3204⟩,⟨⟨(R u71 Z730 71),Z4076,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1567,Z2435,Z3427⟩,⟨⟨Z937,Z4147,Z937,Z937⟩,Z1752,Z2707,Z3737⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3944,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u57 Z1229 57),Z2117,Z2891⟩,⟨⟨Z540,Z4023,Z540,Z540⟩,(R (R Z1476 u89 89) u125 125),Z2345,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z792,Z4093,Z792,Z792⟩,(R Z1609 u64 64),Z2476,Z3524⟩,⟨Z1004,(R Z1825 u52 52),Z2764,Z3801⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3963,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1321 u122 122),(R Z2193 u41 41),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R Z628 u69 69),Z4040,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1511,Z2372,(R Z3313 u124 124)⟩,⟨⟨Z854,(R Z4111 u100 100),Z854,Z854⟩,Z1636,(R u57 Z2503 57),Z3613⟩,⟨(R u6 Z1065 6),(R u6 Z1925 6),Z2792,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3907,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1129 7),(R u71 Z1991 71),Z2824⟩,⟨⟨Z433,(R Z3991 u100 100),Z433,Z433⟩,(R u60 Z1385 60),(R u60 Z2240 60),(R u57 Z3118 57)⟩,⟨⟨(R u7 Z694 7),Z4063,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1541,Z2413,Z3375⟩,⟨⟨Z898,Z4133,Z898,Z898⟩,Z1707,Z2626,Z3696⟩⟩,⟨⟨⟨Z162,Z3924,Z162,Z162⟩,Z1194,Z2051,Z2850⟩,⟨⟨Z493,Z4008,Z493,Z493⟩,Z1409,(R u105 Z2313 105),(R Z3208 u125 125)⟩,⟨⟨Z758,Z4080,Z758,Z758⟩,Z1572,Z2442,Z3469⟩,⟨⟨Z947,Z4152,Z947,Z947⟩,Z1768,(R (R Z2747 u113 113) u125 125),Z3759⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3950,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1271,(R (R Z2138 u41 41) u58 58),Z2904⟩,⟨⟨Z574,Z4027,Z574,Z574⟩,Z1481,Z2356,Z3292⟩,⟨⟨(R u1 Z804 1),Z4097,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1616,Z2482,Z3551⟩,⟨Z1022,Z1869,Z2768,Z3817⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3968,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1330,(R u105 Z2209 105),(R u57 Z3010 57)⟩,⟨⟨(R u6 Z642 6),Z4046,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1516,Z2378,Z3319⟩,⟨⟨Z863,Z4115,Z863,Z863⟩,Z1640,Z2548,Z3619⟩,⟨(R u6 Z1076 6),(R u70 Z1941 70),Z2797,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3877,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1095 70),(R u70 Z1950 70),Z2804⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3977,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1370 u89 89) u123 123),Z2224,(R (R (R u60 (R (R Z3073 u52 52) u58 58) 60) u64 64) u188 188)⟩,⟨⟨(R u70 Z664 70),(R Z4051 u100 100),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1522,Z2383,Z3328⟩,⟨⟨Z875,Z4121,Z875,Z875⟩,(R u65 Z1673 65),Z2580,Z3642⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3913,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1148 71),(R u71 Z2000 71),Z2837⟩,⟨⟨Z443,Z3996,Z443,Z443⟩,(R u60 Z1390 60),Z2253,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u71 Z717 71),Z4068,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1550,Z2420,Z3384⟩,⟨⟨Z925,Z4139,Z925,Z925⟩,Z1736,Z2674,Z3713⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3930,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1210,(R u121 (R u105 Z2098 105) 121),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z510,Z4016,Z510,Z510⟩,(R Z1427 u124 124),Z2333,(R Z3234 u64 64)⟩,⟨⟨Z775,Z4085,Z775,Z775⟩,Z1579,Z2462,Z3491⟩,⟨⟨(R Z976 u52 52),Z4158,(R Z976 u52 52),(R Z976 u52 52)⟩,(R Z1795 u100 100),Z2754,Z3778⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3956 u100 100),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1294 u58 58),(R u105 Z2148 105),Z2910⟩,⟨⟨Z579,Z4033,Z579,Z579⟩,Z1488,Z2363,Z3300⟩,⟨⟨(R u65 Z824 65),(R Z4103 u100 100),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1625,Z2487,Z3569⟩,⟨Z1045,(R Z1900 u69 69),Z2781,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3882,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1102 70),(R u7 Z1965 7),Z2811⟩,⟨⟨(R u65 Z405 65),Z3981,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1374 u89 89) u123 123),Z2228,(R (R (R u60 (R (R Z3078 u52 52) u58 58) 60) u64 64) u188 188)⟩,⟨⟨(R u70 Z674 70),Z4055,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1528,Z2395,Z3337⟩,⟨⟨Z882,Z4125,Z882,Z882⟩,(R u105 (R u65 Z1684 65) 105),(R (R Z2591 u113 113) u122 122),Z3654⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3917,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1155 71),Z2005,Z2841⟩,⟨⟨Z460,Z4000,Z460,Z460⟩,(R u60 Z1394 60),(R (R Z2273 u100 100) u124 124),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u71 Z726 71),Z4072,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1564,Z2427,Z3412⟩,⟨⟨Z931,Z4143,Z931,Z931⟩,Z1746,(R (R Z2698 u100 100) u124 124),Z3722⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3938,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u57 Z1223 57),(R u121 (R u105 Z2106 105) 121),Z2888⟩,⟨⟨Z522,(R Z4020 u100 100),Z522,Z522⟩,Z1453,Z2337,Z3247⟩,⟨⟨Z786,(R Z4090 u100 100),Z786,Z786⟩,Z1587,Z2470,Z3517⟩,⟨⟨Z999,Z4164,Z999,Z999⟩,Z1810,Z2760,Z3786⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3960,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1318 u89 89) u122 122),Z2170,(R u57 Z2922 57)⟩,⟨⟨(R Z602 u5 5),Z4037,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1499,Z2368,Z3310⟩,⟨⟨Z846,(R Z4107 u100 100),Z846,Z846⟩,Z1629,(R u57 Z2497 57),Z3589⟩,⟨(R Z1054 u69 69),(R u6 Z1920 6),Z2788,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3902,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1118 7),(R u7 Z1976 7),Z2818⟩,⟨⟨Z425,Z3986,Z425,Z425⟩,Z1380,(R u60 Z2235 60),(R u57 Z3112 57)⟩,⟨⟨Z682,Z4059,Z682,Z682⟩,Z1535,Z2401,Z3353⟩,⟨⟨Z892,Z4130,Z892,Z892⟩,Z1699,(R Z2616 u52 52),Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3921,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1181,Z2035,Z2846⟩,⟨⟨Z472,Z4004,Z472,Z472⟩,Z1404,(R Z2297 u41 41),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u71 Z732 71),Z4077,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1569,Z2436,Z3441⟩,⟨⟨Z939,Z4148,Z939,Z939⟩,Z1754,Z2721,Z3746⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3946,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1234 57),Z2128,Z2892⟩,⟨⟨Z555,Z4024,Z555,Z555⟩,(R (R Z1477 u89 89) u125 125),Z2346,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u1 Z795 1),Z4094,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1610 u64 64),Z2478,Z3545⟩,⟨Z1008,Z1852,Z2765,Z3803⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3964,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1322,(R Z2194 u41 41),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R Z632 u69 69),Z4041,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1512,Z2374,(R Z3316 u124 124)⟩,⟨⟨Z856,(R Z4112 u100 100),Z856,Z856⟩,Z1637,(R u57 Z2505 57),Z3614⟩,⟨(R u6 Z1067 6),(R u70 Z1935 70),Z2793,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3908,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1139 71),(R u71 Z1993 71),Z2833⟩,⟨⟨Z434,(R Z3992 u100 100),Z434,Z434⟩,Z1386,Z2241,(R u57 Z3122 57)⟩,⟨⟨(R u7 Z700 7),Z4064,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1544,Z2414,Z3376⟩,⟨⟨Z907,Z4134,Z907,Z907⟩,Z1710,(R (R Z2641 u113 113) u123 123),Z3707⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3925,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1198,(R Z2059 u100 100),Z2855⟩,⟨⟨Z495,Z4012,Z495,Z495⟩,Z1412,(R u105 Z2315 105),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z760,Z4081,Z760,Z760⟩,Z1573,Z2446,Z3470⟩,⟨⟨Z951,Z4153,Z951,Z951⟩,Z1784,(R (R Z2748 u113 113) u125 125),Z3760⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3952,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1283,(R (R Z2140 u41 41) u58 58),Z2906⟩,⟨⟨Z575,Z4028,Z575,Z575⟩,Z1482,Z2357,Z3293⟩,⟨⟨(R u1 Z808 1),Z4098,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1617,Z2483,Z3563⟩,⟨(R Z1027 u5 5),(R Z1874 u5 5),Z2770,Z3823⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3970,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1344,(R u105 Z2211 105),(R u57 Z3011 57)⟩,⟨⟨(R u6 Z644 6),Z4047,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1517,Z2379,Z3320⟩,⟨⟨Z866,Z4116,Z866,Z866⟩,(R u1 Z1644 1),(R (R Z2562 u52 52) u58 58),Z3620⟩,⟨(R u70 Z1086 70),(R u70 Z1944 70),Z2800,Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2409742 ok2409742)
