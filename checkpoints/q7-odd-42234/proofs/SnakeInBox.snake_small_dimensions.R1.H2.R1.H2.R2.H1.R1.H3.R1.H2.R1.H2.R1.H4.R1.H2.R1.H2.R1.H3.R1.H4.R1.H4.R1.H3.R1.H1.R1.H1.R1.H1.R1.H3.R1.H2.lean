import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1089632) (lf 286739) (lf 286739)) (lf 1053937981860438178) (lf 129206375243971) (lf 139104396091621)) (node (node (lf 1712273) (lf 15704342545) (lf 1712273) (lf 1712273)) (lf 1499191) (lf 1531274456545656852) (lf 1007707)) (node (node (lf 50031738724379) (lf 136351656640566) (lf 50031738724379) (lf 50031738724379)) (lf 33539064504365) (lf 1135028616763703452) (lf 3490073)) (node (node (lf 29139809902627) (lf 16912449632) (lf 29139809902627) (lf 29139809902627)) (lf 111063963566275) (lf 66527500754985) (lf 3375461))) (node (node (node (lf 303109) (lf 11275395112) (lf 303109) (lf 303109)) (lf 12684992677) (lf 7315628109) (lf 61030076833839)) (node (node (lf 99516339658901) (lf 119856968712216) (lf 99516339658901) (lf 99516339658901)) (lf 31339772813337) (lf 136903762043093) (lf 778303)) (node (node (lf 4093878293) (lf 117660629778496) (lf 4093878293) (lf 4093878293)) (lf 139100906021021) (lf 122610177982622) (lf 3195179)) (node (lf 6641602578041397330052) (lf 125908377247941) (lf 128108608430249) (lf 3285391))) (node (node (node (lf 79791760533807327459983364) (lf 15301927012) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040452263) (lf 14027448523) (lf 132507057856689)) (node (node (lf 84023517438318590189256710) (lf 11275075624) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 101717107974297) (lf 122610379350219) (lf 8121098337)) (node (node (lf 6375596059) (lf 131954818023496) (lf 6375596059) (lf 6375596059)) (lf 4228341807) (lf 59930162520133) (lf 3440955)) (node (lf 127004935774371) (lf 118210990497987) (lf 67627415085163) (lf 3416479))) (node (node (node (lf 1433745) (lf 12482723857) (lf 1433745) (lf 1433745)) (lf 3557187603) (lf 941365585509941392) (lf 2039991)) (node (node (lf 88520954929301) (lf 126455917625396) (lf 88520954929301) (lf 88520954929301)) (lf 7084382990303170461848) (lf 51133398294557) (lf 3178761)) (node (node (lf 106113677910173) (lf 128657222615126) (lf 106113677910173) (lf 106113677910173)) (lf 106115691421857) (lf 1892455) (lf 3473749)) (node (lf 8560118005452542083208) (lf 128107668906181) (lf 59930565189677) (lf 12080685108)))) (node (node (node (node (lf 1335429) (lf 15436128358) (lf 1335429) (lf 1335429)) (lf 7315234859) (lf 981897982156300482) (lf 139104396091565)) (node (node (lf 10403111059) (lf 16643981329) (lf 10403111059) (lf 10403111059)) (lf 11437260579666835947558) (lf 120960776315076) (lf 8255135803)) (node (node (lf 10404368998033204142098) (lf 116560715481146) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35738221977629) (lf 53332690034775) (lf 3277083)) (node (node (lf 55528357437477) (lf 136354743648356) (lf 55528357437477) (lf 55528357437477)) (lf 46734412161093) (lf 66527500738633) (lf 3506533))) (node (node (node (lf 1351813) (lf 12482723847) (lf 1351813) (lf 1351813)) (lf 7449485359) (lf 15906480331) (lf 7449927727)) (node (node (lf 6641530511650192507012) (lf 128653061865496) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 66524816023607) (lf 136903762043033) (lf 1024097)) (node (node (lf 12684861595) (lf 126456722931776) (lf 12684861595) (lf 12684861595)) (lf 139101174472877) (lf 53332555735073) (lf 3424565)) (node (lf 8412526040113757855876) (lf 8412670172895966150788) (lf 136904835899593) (lf 3424627))) (node (node (node (lf 7379382255801213173892) (lf 16107233392) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 106114751783081) (lf 16040714443) (lf 1085498367919587504)) (node (node (lf 100615985504407) (lf 131952670539816) (lf 100615985504407) (lf 100615985504407)) (lf 136902151184567) (lf 122060556427466) (lf 3162371)) (node (node (lf 10805829783) (lf 119860995244116) (lf 10805829783) (lf 10805829783)) (lf 106115691405487) (lf 13134568226422340206660) (lf 3350935)) (node (lf 8486322024707362447494) (lf 127008023044291) (lf 109412288176133265261609034) (lf 3441023))) (node (node (node (lf 1695879) (lf 13422362641) (lf 1695879) (lf 1695879)) (lf 31339638464533) (lf 5704933443) (lf 136354878636214)) (node (node (lf 101715631349909) (lf 138550545711156) (lf 101715631349909) (lf 101715631349909)) (lf 94905178115550791936065562) (lf 68725718556749) (lf 3195149)) (node (node (lf 864779649745649808) (lf 14630518874) (lf 864779649745649808) (lf 864779649745649808)) (lf 106115557105825) (lf 13208337187768711561254) (lf 3408215)) (node (lf 58827831877675) (lf 7969930299079227113608) (lf 68726792429645) (lf 12483338298)))) (node (node (node (node (lf 1597575) (lf 16107217008) (lf 1597575) (lf 1597575)) (lf 7315365933) (lf 1679437) (lf 9298240007368016167084)) (node (node (lf 46732801122323) (lf 92369177608216) (lf 46732801122323) (lf 46732801122323)) (lf 11437260579116744491030) (lf 1761367) (lf 139104127525053)) (node (node (lf 120409073885339) (lf 125356808634426) (lf 120409073885339) (lf 120409073885339)) (lf 106115557187765) (lf 53332690001951) (lf 3457315)) (node (node (lf 99517145063587) (lf 136354877866086) (lf 99517145063587) (lf 99517145063587)) (lf 117111478853827) (lf 132506789404901) (lf 3424615))) (node (node (node (lf 319495) (lf 13422878792) (lf 319495) (lf 319495)) (lf 7449600047) (lf 14832738501) (lf 132507192058063)) (node (node (lf 30238247673875) (lf 98967321215016) (lf 30238247673875) (lf 30238247673875)) (lf 35737953542185) (lf 136903761928345) (lf 991297)) (node (node (lf 14832378013) (lf 138551351017536) (lf 14832378013) (lf 14832378013)) (lf 7084401006900703232156) (lf 6778806339) (lf 3359031)) (node (lf 30239724216359) (lf 56629748359235) (lf 136905372803241) (lf 3252619))) (node (node (node (lf 1679505) (lf 16912539772) (lf 1679505) (lf 1679505)) (lf 132504104607917) (lf 8781650092566125297862) (lf 1085497268139327664)) (node (node (lf 7896026205551422750854) (lf 102266661453876) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136902151184565) (lf 120960977551514) (lf 3227907)) (node (node (lf 12819095707) (lf 128657088397396) (lf 12819095707) (lf 12819095707)) (lf 864796144299327662) (lf 13134568226422339960868) (lf 3408201)) (node (lf 89464347826474012186542088) (lf 12101532530700077023300) (lf 130857723322538) (lf 1187845))) (node (node (node (lf 927837191354318982) (lf 14362484822) (lf 927837191354318982) (lf 927837191354318982)) (lf 11363464594523139899412) (lf 5839151123) (lf 16712016057)) (node (node (lf 6789122479188201341064) (lf 116560447045686) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916399583387) (lf 139103053766869) (lf 3162383)) (node (node (lf 6644080675) (lf 131956025983066) (lf 6644080675) (lf 6644080675)) (lf 869299194305052832) (lf 1908841) (lf 3539287)) (node (lf 10994736874783114616866) (lf 8560262142083443753096) (lf 139104396091627) (lf 13422862408)))) (node (node (node (node (lf 873787397950718084) (lf 16912523388) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906218155) (lf 5436448837) (lf 62129856929895)) (node (node (lf 99516071190675) (lf 105563317338136) (lf 99516071190675) (lf 99516071190675)) (lf 855785096552431766) (lf 1540282755446358038) (lf 139104060407996)) (node (node (lf 981871590655615122) (lf 136351925076026) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399665325) (lf 6376054815) (lf 3408169)) (node (node (lf 99517413531813) (lf 138554169589866) (lf 99517413531813) (lf 99517413531813)) (lf 125908377182403) (lf 136905372803303) (lf 3359083))) (node (node (node (lf 1368199) (lf 14630838362) (lf 1368199) (lf 1368199)) (lf 16040468655) (lf 6375989323) (lf 1974385)) (node (node (lf 47832447000599) (lf 109962437656616) (lf 47832447000599) (lf 47832447000599)) (lf 66524279119913) (lf 104576584825608357357961290) (lf 8389599345)) (node (node (lf 1302559) (lf 13422559304) (lf 1302559) (lf 1302559)) (lf 35738356244535) (lf 6913024035) (lf 3506487)) (node (lf 56628540203047) (lf 56630687883331) (lf 9150666052579048063144) (lf 3506553))) (node (node (node (lf 918828892453732484) (lf 11275477032) (lf 918828892453732484) (lf 918828892453732484)) (lf 8855301943827497287824) (lf 114912858317001) (lf 679987)) (node (node (lf 10330428900450345598996) (lf 117659824472116) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 106115288604825) (lf 68725987057755) (lf 3482023)) (node (node (lf 14966841503) (lf 119861129461846) (lf 14966841503) (lf 14966841503)) (lf 860289795624386718) (lf 129757943210180) (lf 3342667)) (node (lf 128104984289445) (lf 128106595147973) (lf 62129722712165) (lf 10201636888))) (node (node (node (lf 663569) (lf 15301640209) (lf 663569) (lf 663569)) (lf 103366442524820) (lf 1531274456545771588) (lf 8389615723)) (node (node (lf 7969822190145161576584) (lf 125356540198966) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103366643761306) (lf 139103053717709) (lf 3211543)) (node (node (lf 11208532131) (lf 15435874400) (lf 11208532131) (lf 11208532131)) (lf 6644342851) (lf 57731273498665) (lf 3490139)) (node (lf 102816082649251) (lf 58829979607107) (lf 130307900350669) (lf 14362386518))))) (node (node (node (node (node (lf 548883) (lf 15301640197) (lf 548883) (lf 548883)) (lf 1053944579064430763) (lf 129207314784459) (lf 132507057823949)) (node (node (lf 1812111379) (lf 15704662122) (lf 1812111379) (lf 1812111379)) (lf 31339772796951) (lf 121510599237829) (lf 1007675)) (node (node (lf 50031738740763) (lf 138550679928886) (lf 50031738740763) (lf 50031738740763)) (lf 33539064504349) (lf 1135028616763637916) (lf 3522841)) (node (node (lf 55528088969251) (lf 126459138850916) (lf 55528088969251) (lf 55528088969251)) (lf 1613893) (lf 57731273269289) (lf 3391845))) (node (node (node (lf 565253) (lf 12080701492) (lf 565253) (lf 565253)) (lf 15906218149) (lf 14027432139) (lf 7449960527)) (node (node (lf 117108525703317) (lf 10201333784) (lf 117108525703317) (lf 117108525703317)) (lf 66524279136309) (lf 119311441764505) (lf 1720442135247568958)) (node (node (lf 6241361941) (lf 119859653066816) (lf 6241361941) (lf 6241361941)) (lf 106115557138605) (lf 122610177917086) (lf 3178801)) (node (lf 8412490009117514285188) (lf 7822338331541218279556) (lf 136905372803301) (lf 3482023))) (node (node (node (lf 79791760605864921497911300) (lf 15435874311) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040583343) (lf 14966989007) (lf 132507057660081)) (node (node (lf 87421443301523) (lf 125355600674856) (lf 87421443301523) (lf 87421443301523)) (lf 136901614297269) (lf 122610379350171) (lf 8121098305)) (node (node (lf 4228112407) (lf 136352864600136) (lf 4228112407) (lf 4228112407)) (lf 4228341791) (lf 59930162520101) (lf 3522875)) (node (lf 100617059377319) (lf 127007083520195) (lf 61030211084331) (lf 3359103))) (node (node (node (lf 1695889) (lf 12483436602) (lf 1695889) (lf 1695889)) (lf 3959873587) (lf 1080978823360118928) (lf 1892567)) (node (node (lf 101715094462613) (lf 128654940913716) (lf 101715094462613) (lf 101715094462613)) (lf 1531963) (lf 53332555767885) (lf 3211529)) (node (node (lf 106113677910169) (lf 131955757547606) (lf 106113677910169) (lf 106113677910169)) (lf 106115691389105) (lf 61029808365639) (lf 3490133)) (node (lf 8560118009301034123400) (lf 128106595131529) (lf 68727060930661) (lf 12214255621)))) (node (node (node (node (lf 1597573) (lf 15704342533) (lf 1597573) (lf 1597573)) (lf 4094042157) (lf 1053955576194228418) (lf 139104127590605)) (node (node (lf 84672462880915) (lf 16644186232) (lf 84672462880915) (lf 84672462880915)) (lf 11437260579666835947542) (lf 120960776315028) (lf 2072701)) (node (node (lf 120407194837147) (lf 117660227125306) (lf 120407194837147) (lf 120407194837147)) (lf 68723570810925) (lf 6510338139) (lf 3326235)) (node (node (lf 55528894308389) (lf 138553766936676) (lf 55528894308389) (lf 55528894308389)) (lf 55531042054213) (lf 66527500738601) (lf 3539301))) (node (node (node (lf 1613957) (lf 12885426183) (lf 1613957) (lf 1613957)) (lf 4228243499) (lf 14027432133) (lf 132507192090855)) (node (node (lf 7822122132367603810436) (lf 131951596797976) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 31339772715033) (lf 136903762026697) (lf 1024065)) (node (node (lf 14832345243) (lf 128655746220096) (lf 14832345243) (lf 14832345243)) (lf 139101174472861) (lf 12986944728738600452128) (lf 3473717)) (node (lf 1368103) (lf 8412670172896167501956) (lf 136904835899561) (lf 3473779))) (node (node (node (lf 7379454313395251101828) (lf 16643981319) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 132504104607919) (lf 14966972615) (lf 8892402629997261095088)) (node (node (lf 118208171548823) (lf 136350717116456) (lf 118208171548823) (lf 118208171548823)) (lf 136901614297241) (lf 999920078253801626) (lf 3187075)) (node (node (lf 12819112095) (lf 14227865684) (lf 12819112095) (lf 12819112095)) (lf 106115691405471) (lf 13134568226422340206628) (lf 3547567)) (node (lf 8486322024707295297670) (lf 8486466157489704943750) (lf 109412288176133265261609002) (lf 3473791))) (node (node (node (lf 1433759) (lf 13422960712) (lf 1433759) (lf 1433759)) (lf 11363464596172608782372) (lf 5704933395) (lf 2039929)) (node (node (lf 119307817394325) (lf 102266795671606) (lf 119307817394325) (lf 119307817394325)) (lf 94905178124557991190806554) (lf 68725718556701) (lf 3244301)) (node (node (lf 864779649611399312) (lf 125358956118106) (lf 864779649611399312) (lf 864779649611399312)) (lf 7121298999747529801888) (lf 13208364209916567142438) (lf 3424599)) (node (lf 58827831894059) (lf 8560226109437932765320) (lf 68726792429613) (lf 12885426181)))) (node (node (node (node (lf 1335443) (lf 16643981317) (lf 1335443) (lf 1335443)) (lf 11879686315) (lf 5167996997) (lf 8855504637150434525356)) (node (node (lf 29139004497941) (lf 98966247473176) (lf 29139004497941) (lf 29139004497941)) (lf 105015642742935) (lf 52232641470535) (lf 16980476124)) (node (node (lf 120409073901723) (lf 126456320278586) (lf 120409073901723) (lf 120409073901723)) (lf 106115557187757) (lf 6376087639) (lf 3522851)) (node (node (lf 125905424130211) (lf 138553901154406) (lf 125905424130211) (lf 125905424130211)) (lf 125907571876035) (lf 136904835916005) (lf 3457383))) (node (node (node (lf 581639) (lf 14228185172) (lf 581639) (lf 581639)) (lf 11879702699) (lf 15906480325) (lf 132507192058031)) (node (node (lf 47830433718291) (lf 100066832859176) (lf 47830433718291) (lf 47830433718291)) (lf 35737953542169) (lf 977398781112287384) (lf 925793)) (node (node (lf 12684861589) (lf 116561655005256) (lf 12684861589) (lf 12684861589)) (lf 9298010295745849426076) (lf 6778806307) (lf 3408183)) (node (lf 56628003282983) (lf 47834058006599) (lf 132506789159081) (lf 3375481))) (node (node (node (lf 1417373) (lf 10200743953) (lf 1417373) (lf 1417373)) (lf 132504104607913) (lf 1712209) (lf 1007699)) (node (node (lf 1253401) (lf 105565196386356) (lf 1253401) (lf 1253401)) (lf 101716973658265) (lf 122060489179290) (lf 3260675)) (node (node (lf 14966579355) (lf 131955623329876) (lf 14966579355) (lf 14966579355)) (lf 864796144299327646) (lf 130307766132933) (lf 3457353)) (node (lf 89464347826477860678565896) (lf 12101532526851584983048) (lf 129758144315562) (lf 1089553))) (node (node (node (lf 139273) (lf 14630920282) (lf 139273) (lf 139273)) (lf 11363464596172608667668) (lf 1744981) (lf 16711884985)) (node (node (lf 7969714099905612644488) (lf 117659958689846) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015911211163) (lf 121510733455517) (lf 3211535)) (node (node (lf 2886000675) (lf 136354072559706) (lf 2886000675) (lf 2886000675)) (lf 869299194036617376) (lf 62129454243941) (lf 3359067)) (node (lf 129204361732267) (lf 1663051) (lf 132507057873101) (lf 14227767301)))) (node (node (node (node (lf 1089541) (lf 1187975) (lf 1089541) (lf 1089541)) (lf 11879686309) (lf 6241787981) (lf 7584211051)) (node (node (lf 117108257235091) (lf 109961363914776) (lf 117108257235091) (lf 117108257235091)) (lf 1515577) (lf 1540278906820018198) (lf 139104060407996)) (node (node (lf 981886983952629915) (lf 138550948364346) (lf 981886983952629915) (lf 981886983952629915)) (lf 103916399665309) (lf 122610245099727) (lf 3457321)) (node (node (lf 125905692598437) (lf 136355548954736) (lf 125905692598437) (lf 125905692598437)) (lf 117111747322053) (lf 132506789404873) (lf 3391851))) (node (node (node (lf 1630343) (lf 786439) (lf 1630343) (lf 1630343)) (lf 12819226795) (lf 7449731147) (lf 7584211053)) (node (node (lf 47832446984211) (lf 116559507521576) (lf 47832446984211) (lf 47832446984211)) (lf 66524279119897) (lf 104576584825608357357961242) (lf 8389599329)) (node (node (lf 2214846491) (lf 125357748158536) (lf 2214846491) (lf 2214846491)) (lf 4362592315) (lf 7181459523) (lf 3522871)) (node (lf 88859811084653856798556166) (lf 56630687948871) (lf 8855486620552901755048) (lf 3187075))) (node (node (node (lf 647199) (lf 12080021521) (lf 647199) (lf 647199)) (lf 3691421747) (lf 132505178595533) (lf 1666398938913718322)) (node (node (lf 10330428896601853558792) (lf 119858847760436) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 136902151184553) (lf 53332555816989) (lf 3514795)) (node (node (lf 53330676293657) (lf 14362083414) (lf 53330676293657) (lf 53330676293657)) (lf 1581121) (lf 129757943210148) (lf 3375445)) (node (lf 6789194545579406164104) (lf 119311039013061) (lf 68727060930667) (lf 11274616837))) (node (node (node (lf 1187977) (lf 15302008932) (lf 1187977) (lf 1187977)) (lf 101167217803412) (lf 1531274456545771540) (lf 8389615707)) (node (node (lf 7969822190145161560200) (lf 126456051843126) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 104466155389082) (lf 139103053717661) (lf 3277079)) (node (node (lf 11476967587) (lf 15704342624) (lf 11476967587) (lf 11476967587)) (lf 6644392003) (lf 62129454243913) (lf 3342685)) (node (lf 129205167055019) (lf 12175256455500821782594) (lf 130307900350637) (lf 14630469637))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15301910628) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1053944579064422562) (lf 129207314800843) (lf 132507057823917)) (node (node (lf 10134659219) (lf 16107044881) (lf 10134659219) (lf 10134659219)) (lf 34638441930775) (lf 119311307415701) (lf 8255266907)) (node (node (lf 50031738707987) (lf 105565599039546) (lf 50031738707987) (lf 50031738707987)) (lf 68723570860085) (lf 1135028616360984732) (lf 3162395)) (node (node (lf 55528894275619) (lf 128658162139236) (lf 55528894275619) (lf 55528894275619)) (lf 46734143692867) (lf 62129454227529) (lf 3424613))) (node (node (node (lf 1122437) (lf 12214255623) (lf 1122437) (lf 1122437)) (lf 15906349229) (lf 13758980293) (lf 7449960495)) (node (node (lf 117110136316053) (lf 125354526933016) (lf 117110136316053) (lf 117110136316053)) (lf 35737953558569) (lf 136903762043081) (lf 1024121)) (node (node (lf 10805813403) (lf 12885688384) (lf 10805813403) (lf 10805813403)) (lf 106115557138589) (lf 122609909481630) (lf 3375413)) (node (lf 8412526037914533249156) (lf 8412634141899923931268) (lf 132506789388489) (lf 3359091))) (node (node (node (lf 110512261243017) (lf 15436144742) (lf 110512261243017) (lf 110512261243017)) (lf 35737416605737) (lf 16040730831) (lf 132506789224625)) (node (node (lf 100615582834835) (lf 126455112319016) (lf 100615582834835) (lf 100615582834835)) (lf 106115288719529) (lf 121510733373595) (lf 8120967233)) (node (node (lf 6375858207) (lf 138551887888456) (lf 6375858207) (lf 6375858207)) (lf 4228309023) (lf 59930430971941) (lf 3178813)) (node (lf 127005338443943) (lf 118211393167559) (lf 61030076801099) (lf 3383707))) (node (node (node (lf 1302663) (lf 12885426193) (lf 1302663) (lf 1302663)) (lf 3691405331) (lf 5839167571) (lf 1892535)) (node (node (lf 119307280507029) (lf 131953475846196) (lf 119307280507029) (lf 119307280507029)) (lf 94905178124558541550665770) (lf 68725987057749) (lf 3227913)) (node (node (lf 106113677893785) (lf 136353804124246) (lf 106113677893785) (lf 106113677893785)) (lf 106115691323553) (lf 13208364209916567371846) (lf 3539285)) (node (lf 8560118009301034107016) (lf 119311039013001) (lf 62129722662989) (lf 12214902838)))) (node (node (node (node (lf 1204359) (lf 15704563818) (lf 1204359) (lf 1204359)) (lf 7315267629) (lf 1053962173398221003) (lf 139104127590573)) (node (node (lf 1220629) (lf 16912449553) (lf 1220629) (lf 1220629)) (lf 11437233557518980268054) (lf 118761551593620) (lf 8389501021)) (node (node (lf 102814874558611) (lf 119859250413626) (lf 102814874558611) (lf 102814874558611)) (lf 68723570810909) (lf 53332690001999) (lf 3178785)) (node (node (lf 55528894341157) (lf 128658296356966) (lf 55528894341157) (lf 55528894341157)) (lf 55531042086981) (lf 57731139051561) (lf 3359079))) (node (node (node (lf 73735) (lf 12886007872) (lf 73735) (lf 73735)) (lf 4228243495) (lf 14832771277) (lf 132507192090831)) (node (node (lf 7822230220957683957892) (lf 136349643374616) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 66524279136297) (lf 119311307448473) (lf 991345)) (node (node (lf 10805813397) (lf 131954281152576) (lf 10805813397) (lf 10805813397)) (lf 139100905971885) (lf 6913040483) (lf 3506485)) (node (lf 30239321546787) (lf 1630279) (lf 128108474212521) (lf 3506547))) (node (node (node (lf 9887797121271134814212) (lf 16644104312) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 106114751766697) (lf 16040714439) (lf 1085498367919390896)) (node (node (lf 118209782161559) (lf 138549740404776) (lf 118209782161559) (lf 118209782161559)) (lf 106115288703145) (lf 122060556427418) (lf 3195139)) (node (node (lf 14966595743) (lf 125358553464916) (lf 14966595743) (lf 14966595743)) (lf 106115691372719) (lf 13134550210374361710628) (lf 3342663)) (node (lf 1384489) (lf 1646665) (lf 130307900137643) (lf 3539327))) (node (node (node (lf 1695903) (lf 14228267092) (lf 1695903) (lf 1695903)) (lf 11363464596172608782356) (lf 6107619411) (lf 206716307046456)) (node (node (lf 101715094446217) (lf 105565330604086) (lf 101715094446217) (lf 101715094446217)) (lf 105016045559979) (lf 105181121531399715726917660) (lf 3260685)) (node (node (lf 2617548835) (lf 126458467762266) (lf 2617548835) (lf 2617548835)) (lf 869299194305118384) (lf 16040927463) (lf 3473751)) (node (lf 58827831861283) (lf 8560262138234951729288) (lf 110016824881924623630434348) (lf 12885991488)))) (node (node (node (node (lf 1597587) (lf 16644087928) (lf 1597587) (lf 1597587)) (lf 11611234469) (lf 6241755211) (lf 9298226494919463764140)) (node (node (lf 46732801155093) (lf 100065759117336) (lf 46732801155093) (lf 46732801155093)) (lf 12819292327) (lf 52232641470487) (lf 16980476092)) (node (node (lf 120409073868947) (lf 128655343566906) (lf 120409073868947) (lf 120409073868947)) (lf 106115557187741) (lf 52232909938719) (lf 3211559)) (node (node (lf 99517413499043) (lf 131957099724906) (lf 99517413499043) (lf 99517413499043)) (lf 117111747289283) (lf 128108608659657) (lf 3506535))) (node (node (node (lf 1122439) (lf 14362001415) (lf 1122439) (lf 1122439)) (lf 11879702695) (lf 15906611405) (lf 1080995317645164718)) (node (node (lf 30238650343447) (lf 102265856147496) (lf 30238650343447) (lf 30238650343447)) (lf 66524816023605) (lf 1117012018962432152) (lf 925761)) (node (node (lf 14832345237) (lf 117661166649416) (lf 14832345237) (lf 14832345237)) (lf 9298023808193998979228) (lf 7181492323) (lf 3424567)) (node (lf 56628540153895) (lf 56630151028807) (lf 136904835670185) (lf 3408249))) (node (node (node (lf 1679517) (lf 10201735192) (lf 1679517) (lf 1679517)) (lf 7084346957107568115856) (lf 53331750412361) (lf 811091)) (node (node (lf 13745439023113) (lf 109963242962996) (lf 13745439023113) (lf 13745439023113)) (lf 136901614280873) (lf 1810525) (lf 3326211)) (node (node (lf 12819095703) (lf 136353669906516) (lf 12819095703) (lf 12819095703)) (lf 864796144299262110) (lf 128108474179749) (lf 3490121)) (node (lf 97318121824421) (lf 12101532530700077023240) (lf 130857655943338) (lf 1187973))) (node (node (node (lf 270353) (lf 786449) (lf 270353) (lf 270353)) (lf 103915996881045) (lf 46734814781461) (lf 136904768684216)) (node (node (lf 7969822190145161576596) (lf 119858981978166) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 104466222637226) (lf 139103053766861) (lf 3244303)) (node (node (lf 3422871587) (lf 138553095848026) (lf 3422871587) (lf 3422871587)) (lf 869298094524989600) (lf 66527500755045) (lf 3391835)) (node (lf 102815948431523) (lf 58829979623499) (lf 132507057873069) (lf 14228168788)))) (node (node (node (node (lf 73733) (lf 10200743943) (lf 73733) (lf 73733)) (lf 12685025453) (lf 7315529805) (lf 7584211047)) (node (node (lf 99516339626131) (lf 116558433779736) (lf 99516339626131) (lf 99516339626131)) (lf 35737953558581) (lf 1540282755446259734) (lf 909407)) (node (node (lf 1286173) (lf 109964048269376) (lf 1286173) (lf 1286173)) (lf 139100906021045) (lf 122610245099679) (lf 3522857)) (node (node (lf 125906229469349) (lf 138554572243056) (lf 125906229469349) (lf 125906229469349)) (lf 125907840344261) (lf 132506789404841) (lf 3457387))) (node (node (node (lf 1122313) (lf 1106016) (lf 1122313) (lf 1122313)) (lf 16040452267) (lf 6375989319) (lf 132507192107185)) (node (node (lf 47832447049751) (lf 117659019165736) (lf 47832447049751) (lf 47832447049751)) (lf 66524816023593) (lf 104576584816600607743361050) (lf 8389599297)) (node (node (lf 2080595991) (lf 126457259802696) (lf 2080595991) (lf 2080595991)) (lf 4362592311) (lf 7181459491) (lf 3359035)) (node (lf 96218610196643) (lf 98531217785703672605851654) (lf 9150666052579047833768) (lf 3219847))) (node (node (node (lf 9961593105864873607174) (lf 12080783412) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3959857203) (lf 132505178595529) (lf 2040039)) (node (node (lf 10330428900450345598984) (lf 12080382004) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 136902151184537) (lf 51133398294605) (lf 3547567)) (node (node (lf 87045020344130017658339344) (lf 125358687682646) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738356260913) (lf 127558718357668) (lf 3391829)) (node (lf 8560118009301034123428) (lf 128107132035269) (lf 68726792478821) (lf 11275378728))) (node (node (node (lf 1319057) (lf 15435874321) (lf 1319057) (lf 1319057)) (lf 103366241058964) (lf 1531270608053633044) (lf 8389615675)) (node (node (lf 1269787) (lf 128655075131446) (lf 1269787) (lf 1269787)) (lf 1548349) (lf 1135028616763703500) (lf 3375385)) (node (node (lf 93469629776035) (lf 16107044960) (lf 93469629776035) (lf 93469629776035)) (lf 13356277955) (lf 62129454243881) (lf 3440993)) (node (lf 129205167022243) (lf 12175328513094859710530) (lf 139104127639757) (lf 14630821978))))) (node (node (node (node (node (lf 1204357) (lf 15435874309) (lf 1204357) (lf 1204357)) (lf 4094009387) (lf 129207314768067) (lf 139104396091597)) (node (node (lf 10403094675) (lf 16107315312) (lf 10403094675) (lf 10403094675)) (lf 31339772698647) (lf 121510330671253) (lf 8255266875)) (node (node (lf 10404224882845128286226) (lf 109963645616186) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35738221977645) (lf 1826911) (lf 3244315)) (node (node (lf 29140078370853) (lf 131956697071716) (lf 29140078370853) (lf 29140078370853)) (lf 55531042021443) (lf 62129454227497) (lf 3457381))) (node (node (node (lf 1220741) (lf 12214919222) (lf 1220741) (lf 1220741)) (lf 8707709976289488486564) (lf 14832738507) (lf 7449927759)) (node (node (lf 117110136348821) (lf 126454038577176) (lf 117110136348821) (lf 117110136348821)) (lf 35737953558553) (lf 119311441666201) (lf 1024113)) (node (node (lf 10537361557) (lf 125357211287616) (lf 10537361557) (lf 10537361557)) (lf 139101174472885) (lf 6510338141) (lf 3391797)) (node (lf 8412526040113556504708) (lf 8412670170696942895236) (lf 132506789388457) (lf 3391859))) (node (node (node (lf 6198790635083801870468) (lf 16107044871) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 91882494649641645491191824) (lf 14966972619) (lf 1085498367919587536)) (node (node (lf 118207768879251) (lf 128654135607336) (lf 118207768879251) (lf 118207768879251)) (lf 106115288719513) (lf 122610245001371) (lf 7584096321)) (node (node (lf 10805829787) (lf 117661971955796) (lf 10805829787) (lf 10805829787)) (lf 106115691405495) (lf 57731139018789) (lf 3277117)) (node (lf 127005875298467) (lf 127007486189767) (lf 61030076801067) (lf 3408255))) (node (node (node (lf 1433735) (lf 12886089792) (lf 1433735) (lf 1433735)) (lf 1482805) (lf 6107603027) (lf 1761463)) (node (node (lf 101715094462601) (lf 136351522422836) (lf 101715094462601) (lf 101715094462601)) (lf 94905178124558541550665754) (lf 53332555767837) (lf 3178765)) (node (node (lf 725166411895472272) (lf 138552827412566) (lf 725166411895472272) (lf 725166411895472272)) (lf 106115557171377) (lf 13208364209916567371814) (lf 3359063)) (node (lf 1400875) (lf 8560262142083443769540) (lf 62129722662957) (lf 12482723845)))) (node (node (node (node (lf 1335431) (lf 16107044869) (lf 1335431) (lf 1335431)) (lf 7315234853) (lf 1053962173263995074) (lf 9298240007368016167116)) (node (node (lf 29138736029715) (lf 16912621692) (lf 29138736029715) (lf 29138736029715)) (lf 11437260579666835849238) (lf 120960574849172) (lf 14020088513050138345532)) (node (node (lf 120407060603027) (lf 12483035194) (lf 120407060603027) (lf 120407060603027)) (lf 95509714830349899919622172) (lf 6510338135) (lf 3211553)) (node (node (lf 95119098552483) (lf 131956831289446) (lf 95119098552483) (lf 95119098552483)) (lf 112713432342723) (lf 62129453998121) (lf 3408231))) (node (node (node (lf 188423) (lf 13422362631) (lf 188423) (lf 188423)) (lf 7449468967) (lf 15906513101) (lf 132507192090799)) (node (node (lf 1237015) (lf 138548666662936) (lf 1237015) (lf 1237015)) (lf 66524279136281) (lf 136903762026649) (lf 991329)) (node (node (lf 12684894365) (lf 136352327729216) (lf 12684894365) (lf 12684894365)) (lf 139100905971869) (lf 7181475939) (lf 3522869)) (node (lf 56627600613411) (lf 47833655337027) (lf 136905372803273) (lf 3539315))) (node (node (node (lf 1286289) (lf 16912449543) (lf 1286289) (lf 1286289)) (lf 132503030833321) (lf 16040845519) (lf 1085498367650955440)) (node (node (lf 7896026205551489900678) (lf 100067638165556) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 106115288703129) (lf 999920078253801626) (lf 3219847)) (node (node (lf 10671579287) (lf 126458065109076) (lf 10671579287) (lf 10671579287)) (lf 106115691372703) (lf 13134568224772871192612) (lf 3375433)) (node (lf 89464347826477860678582308) (lf 40136939708425) (lf 130857723322570) (lf 1089543))) (node (node (node (lf 1695919) (lf 14362001425) (lf 1695919) (lf 1695919)) (lf 11363446580124630417428) (lf 5839151171) (lf 16712016089)) (node (node (lf 119309428007061) (lf 109963377180726) (lf 119309428007061) (lf 119309428007061)) (lf 105016045559963) (lf 121510733455565) (lf 3326221)) (node (node (lf 2885984291) (lf 128657491050586) (lf 2885984291) (lf 2885984291)) (lf 869299194305118368) (lf 131407143297191) (lf 3490135)) (node (lf 10994520702001000833058) (lf 8560262142083443769480) (lf 132507057873125) (lf 13422362629)))) (node (node (node (node (lf 1597603) (lf 16912449541) (lf 1597603) (lf 1597603)) (lf 12684992683) (lf 7315497035) (lf 1957999)) (node (node (lf 46732801187861) (lf 102264782405656) (lf 46732801187861) (lf 46732801187861)) (lf 12819292311) (lf 1540282755446358086) (lf 16980345020)) (node (node (lf 837756402579759250) (lf 131953878499386) (lf 837756402579759250) (lf 837756402579759250)) (lf 139101174472891) (lf 6376054863) (lf 3375401)) (node (node (lf 125906229436579) (lf 136355146301546) (lf 125906229436579) (lf 125906229436579)) (lf 125907840311491) (lf 128108608659625) (lf 3539303))) (node (node (node (lf 1237127) (lf 14362402902) (lf 1237127) (lf 1237127)) (lf 12819243183) (lf 8707854109071898132676) (lf 1076488969238724782)) (node (node (lf 47830836387863) (lf 105564391079976) (lf 47830836387863) (lf 47830836387863)) (lf 31339638497305) (lf 1794139) (lf 794689)) (node (node (lf 14832607389) (lf 119860189937736) (lf 14832607389) (lf 14832607389)) (lf 1564735) (lf 6913024067) (lf 3473719)) (node (lf 56628540137507) (lf 56630687899719) (lf 9150666052579048063176) (lf 3449251))) (node (node (node (lf 1679533) (lf 11274616849) (lf 1679533) (lf 1679533)) (lf 8855234388183685070992) (lf 62128917192777) (lf 811059)) (node (node (lf 10330320810210796666888) (lf 116560312827956) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 136901614280857) (lf 53332555817045) (lf 3416479)) (node (node (lf 14966579351) (lf 138552693194836) (lf 14966579351) (lf 14966579351)) (lf 864796144030826654) (lf 130307497435301) (lf 3244363)) (node (lf 97318121808009) (lf 12101532530700077006856) (lf 1941613) (lf 10200743941))) (node (node (node (lf 401425) (lf 1187936) (lf 401425) (lf 401425)) (lf 103366442524836) (lf 51132995510293) (lf 1024123)) (node (node (lf 7969822186296669536392) (lf 12214599734) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 104466222637210) (lf 139103053766813) (lf 3260687)) (node (node (lf 87650737709102135901454371) (lf 15301640288) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 5570601027) (lf 57731273498697) (lf 3440987)) (node (lf 129205167038635) (lf 58829979639883) (lf 139104127639781) (lf 14362001413)))) (node (node (node (node (lf 172037) (lf 10201653272) (lf 172037) (lf 172037)) (lf 15906250925) (lf 7315497029) (lf 7449960551)) (node (node (lf 117110136283283) (lf 117657945423896) (lf 117110136283283) (lf 117110136283283)) (lf 31339772813353) (lf 999917878962077846) (lf 909375)) (node (node (lf 1946378261) (lf 116561118134336) (lf 1946378261) (lf 1946378261)) (lf 139100906021037) (lf 122610177982670) (lf 3162411)) (node (node (lf 125906229502117) (lf 138555109113976) (lf 125906229502117) (lf 125906229502117)) (lf 125908377215173) (lf 136904835915977) (lf 3342701))) (node (node (node (lf 40134926082057) (lf 15301640199) (lf 40134926082057) (lf 40134926082057)) (lf 12819226791) (lf 7449731143) (lf 132507192074417)) (node (node (lf 84022336846697872777953286) (lf 119858042454056) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 106115288719541) (lf 104576584825607806998102042) (lf 8389533793)) (node (node (lf 4228112411) (lf 128656283091016) (lf 4228112411) (lf 4228112411)) (lf 4228341815) (lf 1876069) (lf 3391803)) (node (lf 100616656707747) (lf 113812943986883) (lf 1925227) (lf 3391869))) (node (node (node (lf 1302673) (lf 12215001142) (lf 1302673) (lf 1302673)) (lf 3557187619) (lf 132505178579145) (lf 2040023)) (node (node (lf 10330428900450345582600) (lf 125356405981236) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 136901614182553) (lf 68725718605909) (lf 3383707)) (node (node (lf 87046201075363972919820304) (lf 126458199326806) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 106115691421881) (lf 129757741613220) (lf 3424597)) (node (lf 8560081976655523119240) (lf 114912455598217) (lf 59930565189709) (lf 12080021509))) (node (node (node (lf 1450129) (lf 15436226662) (lf 1450129) (lf 1450129)) (lf 846777897163456660) (lf 12544200348022960848916) (lf 1007723)) (node (node (lf 32437673631771) (lf 131953610063926) (lf 32437673631771) (lf 32437673631771)) (lf 35738222026805) (lf 995415378645057692) (lf 3408153)) (node (node (lf 1351717) (lf 16643981408) (lf 1351717) (lf 1351717)) (lf 13624713411) (lf 66527500755017) (lf 3514795)) (node (lf 837765199746654370) (lf 120410416455883) (lf 139104127639725) (lf 786437))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27ac3038a24942f1a5c34a84fb14a527fe296852f132218ac4cb49eb8656285a4e1c42f085615623fdc9d908111fde21883a28fe710c41d447e38cbe1fe443889590d661aa44b187db12cd1f463c3860b0c1a1f423efc6b3110d1f6e3c386090c0e1f463a980590f870cac34b47878d261a54194875281bf0adc01f80de8ed71dac49e858d11891dae2bb857911711d4e27b89c28e4f1124220864e8db70c9c13c46d9826210d451e456384a60db2165c24103c50a1e0de81e0850b1e8c3a9428384420162139ca370fae1f4400d8813050609cc33087e30d0619dc340867f0fce205c3fd880b050a1f7c14e87eb062e1a5c34a84f713650a163e8801b05ae0c7434b869504f204d44d94283902609cc14d86d90ae2198432f865d0fc61fdc4038287050a0a0c2b187df053e1f6c2d585b50596200a2b1c65d100e197c3fb8a370fae1b6c4f587f30ffe1194011801f0a1e11f43ad86df0ece1e943e184970cb6158c35146db8ae2008c00e84af096212a43f987ef0ffe1fdc5118a328db30a6c51b87d70cbe197433a87f7100e12bc2588a470fe61fbc3ff875b08ca0edc28786df0ece125a165c7ef0a5a0edc4ff8a650ad109ce40982730fbe28dc3eb8021003e197c3fb82cb0cc219743f1880704b609bc393872b0e5a1b5c36c86db0e321e1c3b18a470cea15c44ff88030b5216ac3f7876b0fb5288e3ae87610dae1b643a88787147e0f5a165c2cb05ba0b7c3f187eb0fb6197440381b5067a288a523c4af148d28fe5318a3e944f1f143c0476b804200740da858303a1115e3db876a84e7289c51b87d705ae008400e8a670fd629ac2b882730cc219744f587e3100e1fcc519875d0ec21b5c36c87190f0e27fc40185ab0fb606d40e84273946e1f5c16b8a6b095e12c43f987ef0ffe115c1394a6b8cea197425784b1100e1fcc3f787ff076e1194139850f14d3271c24b4a4f8f8a1d9a22bc75d0dae115c5274a678d6e1ffa4f5c7d1003602944f58279044209ea532c9ed0f01298e2b885990b46201c4ff880294c31824196869494a30edc2b24a37946e29444094a1d859a2872528c6af0ffd28e61888276946f2944513478d8f1a1f143a7454f88da142425d42738fa2008c010801f0036120426a84e5102e1a5c34982fd064e0cac19485d70fbe0164139860b08fa1cac40186550db21e1c2a744578ea21c640118021003a15c451c81d107ae1f6c22b8a3694bf0c7434c4a5d862e1a5a38ec60300b11b7636e871c94b71e042a64a599422279a4ffc023004227fa52bc6070ca12956300869494a7181c51e4a518172293e33087e2949b14b42b24a4b876e29262968568948f28cc3f94a458f061c62521c23f00e11d163a2830e94831f043934a39804600742b88a3907ae28fe22b880e8f071f043c14a3d8c12016251dc9b90e2d1c063bf87008e0b1eec3824a398b3216c440381b50fb528de2d8880e946b0c9c34b4a338046007c5174a3187420162517c46508f91c6e36c871a945b196c39287c50f4928ae18b82f69453183402c4a278cbe1fda512c4f90d251efe3e087be9447008400f825b04de0a24510c9b90e49287e36b878e943b094c1ba4a1b864e0b3413b472f8dba1cba50cc2db04a6078a50bc32900b1285623e8a138db61d8a508c47d141f1e1c3d18760941b09bc505c76314131dfc3964a078f821d72502c9d30e55280e3e287c294030ed42b249ff8a5a15324fec2e50e7b1b7c39e47558db61d524fdc5f70d2927e6351876b13ef1edc3e449f5864e0dd24f9c3270d2927c612e830504d527be39289ed8f8a1e324f5c48b091a09e409b89e9886201624f3c38b0a992796296854a93b3109c4ec49e38aba156c219860500b127862ae855b08660e8a4efc52f0bba17223ccc7c50f31277630c897893b71f1438b49d988521a4a086c10d0cfe25ea0dcc0bd017606e24ebc8a3012a23724e0c7370f271e8c3c941b9836e06e44d7c9af00091736046847a821b19dc4c0810d138217340fb88771002275c1908059084e1a4a4ebc677130204344e085cd0d29275608a84cc93a71b643c349d181720a2a4e7c38b08f127360da82889397228c2588938938f271c3b349c1821a07ec0fb8877107a20044e086770d0226044b48113022201c44d980590b9e13d422784c8938b26cc34a49c1821a07dc4e088771002134433b8981138a13dc02c49c98dae1c9c13649c78dbe1d6a4ddc005031a26ea4e2c4f509a1270e27a80588de70c844d9410d821a21dc40086771302270c17c867713020c8437949c38ba626cc19082f8821b21dc400810d025219dc37989811366174a086c8771002271408a810d12d20bd433d89c3130226cc2e849c5900220f443b82f502a2270c2e885d50852271400c89c70222101402c8071044608fc0be49c792d2046433d812b0d2e26024e2c4071381270e0a88877107a200412180710892174c33b8681130225a408889b293831a044b446f390ee200433b8681130225a418f840300b11ba637986cf809a1b3c37446c98d9200124dfc4070ba526f600289bb809a1b243dd86e693731f1439849b784320bd24dac78d0ac926ce2ff85fd00b126c61c58938935f017436687bd0de526b6379805c93571e943e287b293530dfc2e749a7813e12324d2c19104f5268e15a88ec93430aa447682b5119d0aa615182a911a5) (ReplayFast.packedGroup 6 0x1d0e3a587428e071d2c38147798efe1de23b7c77f0edd05de3d181768cb71ebc32d47a58f5a196a389c7a90cb51c463d2865a8ddf1eac32d41778e2205da376c71302ed0136377804c8dd71bac02646d58dda0132002c6d500091b4e36980048da31b440024b01886a016251bc687146d2a8e2c68aa2959f14b45674a3f8aee28fa36cc07d0db11ee615d87b8911712ac4454af985be2c02513c2df15f1091e2bc8a26818300bc060415d80ee091a03ac07502b9057e03a815e837700c40dd43bd80660ef2020c01d0081010e00e804293bf19e44ef4ae985a228e2570c2cd15d102060408ae08fef00ac3fb47f380561fca1e5c03b07950e9e01583a6809700d4025446181021182231c08108c502a601380a88157009c05540ad804e02b212bc07f04ad095603f825484b301fc12c4047806a011a0b5c07d02d5012601a804882cf01f40b340cf806e033a0e4c0390391034601b80d0874700ac1d141a9805206a20b4c07d02d1072e01c81ca875300ac1d443a580560e921d5c02b0755069e01481a6834700a40d141a5805206920d0c02903412bb603e8aec95fb009c57e440b884a102a512c02b14492cce0c8819904012c3e43687f51612094c58a8957161e2caa598c04501f12cbe20284c8965b11641f44b2b862e1b641ba4b298be21a52593c16506e92c9622784430c9d111632484450ca12c8e15089d08f3b1e8c3ce4b21808a03ea394c7b70e511e6e3e0879a963f04941b74b1d82560bda58dc15305ed2c6623689468db31a5436c86968de317cc2fa805880bb1bc402e4abb84320802186c3b7157508c6118822f0511024e049830d04d9136626c8948962f255c58ac6a912952c4e0a683729623096c05c82a1051a2a7c24e4b0f85b62c2c4aa4b0d8a5a2532585c6af12951b3636680049613254c583c6b312952c16359895296070c5c34a4b018b6a2bfe258867495fb021c09380ac95f701140784af9808a12c407c4af78172227257ac21505e92bce0fe82f495e30c441b74aef8cbe251a576c147024a059a575c46d12912ba60ce8a388e3b0e742ac46118bae1742302c6050e39183e30780570c212b9e131833f05cd2b96278869706a7133426482250252276402c435186a601ac1a84ae389f613e402c49e193c200ac2ae4ae1885e118251fc52d147d2b7e152826306720a2251ec46714791e9e3d3865a95bb06d43c88564948700e45214adb804e00ac24649cf88ce273a56cc25d04b623aa56ac18b15aa289a56bc52d0a5e263254ec12909a129ee53d8a9d0ecd291652281d08de31eec3784ad5940a09aa205c37f08152b3e2b28a650a912b36013813314a51bee32d8a9d092d1bde013802b091d02fe02e80bf0dee1e8437d4aab84ba09aa507c479141e15323c8c9c10511013e43b87df009e2adc278886d159a21ec55588770cba21fc26a87910a1e16bc54d886a956f223c55ac6a910ed222e2d7888a956715cc2a4475f8f6e1d7a3c2c7b70f092aae5558870955b14b42bc8ab6954314d430f8aac8e771d2c39d4a9585b20daa546c3b7150b125c2b289f78f261db2445c08100f6206c03183ef07e20e441e5404f809e29ca441c08100fe185c30f864d0be2220a027c877009e1adc4334791810201fc0308063156a2a84328404f809e21dc35988870cba2a14439850b0d02140c35189f70f21140e03f807d066e140c54a83728f231e44027888b10f6020403f887f0a5a2acc32885710b5e159443583b715192ace03f807d00c2018c34885f106ea18dc3388ab4950b020403f86170c9a2acc2f8887f0c3e220a281c07f00fa2a12027c04f00a2140a445c04f00a2140c56a8acf11152b565668a7695a70c7434a4acf959e221c360887695a310242e94acf959a29ce539888a959b1804504c08100fe168c3284763833a165c2ae475d8ec6282413646d78dae1d72565c5d915852b2605c82a70ece0cf454f828a93eb01fc03e82d113e92b1e4dc875a958b0bf434a4ac38a5e152a0dcc28b03720a2237ac6f500b92b062c8855893b7196c0e889db0f492afe05280fa957b186455dc5350ac92ae604683830919289e0c589e48e63289c3984aab955621da55bc18b0a992aae3578aaa956b020403f864e9567020403f85990c9d2ac62c98634955f02541374aad836a159a555c65f1115287e0da865b0ace287c3d34aa98f921cd63db8734954f1f24552c7b70f212a8e0c5826b140a279a550c5f10c6d1ee604a87b90cd92a7e3b7877f0e712a763b487c10f4d2a6e23283b70716125c4e3847894d329a454947678172126236fc75b01721b7c3b38498952f2a5c1364a9988ca11e254bca4f0e492a56164885e9527119423d46d78dae2a463da866c951f15d44d5c65b135619b2546c65f10e12a2e30f8564951301fc03e806100be0dcc543c66106b12a1619b833f06e20c5c4314a8381720ce41454a818bae1a4a53fc65d10fd29f6354888e94f71a1c131865a8d9b1ef436646e98dd2017253cc0b9093529de3ef8876936b1f144da4a75812609b2517c095145d29ce357887694e3187c2b346e78dce0132537c46514db025423d4a6b8b120e2c2a446cb94221522364c6cb0d91299e1db84968f731ee4509847a948f02541364a3f871628f62a48a0f08f128de0f481ed097612e4080810507f20fd44de4a2586fe10941d44a23942e)) (q (ReplayFast.packedGroup 6 0x302e1be83ca98131e3c2b34c07851627264e48732866b0bdc17d82170669301617b821705f52aee17b82f904762aea5f7c19d0ab52b2e2978bef1595300e32b826a98030e2c2338bff97de15225fec877001e00343d749bb830a26ea5fdc53304be1dd25fbc0330d9e2fda5fcc2cf14712fde21e8145135908b6145822d05192fd623783af0935023e047826104d928c6245848d026e28c25d7c00f002200da5b5c46709751f5e128864c84e7007c00e827316d62ebc3eb40f5858e03d25f9ca130f49291e1598a4697e30bf45554acb83162b2a505ca0b08f92fbe4e986ee97db062c0e84a298c1628a20e9c1d3031621e25f5c38907a12fa629a8774897f12fc25c8105020213744de4bab84ba0c0c5d54be7903e25aa5f2c5650caa125a5f1c1b5166d2f861bf842507492f7e2668bc3091d1b9637286ea97bb10942684bdb8ab6157c2d483a297b30adc5234bd78cc223fa5eac465092d2f4e2968712978b2f142644bd18bde15625e7c55f179b1ff42e94bc78b2218042ad44db89b62f1a5e5c9970a5e26225e4c1e705c92f1e08084ba978b054c2684bc3824e021c0544bc18bee1a6253ac25d060629d25dfc343068226b23f0c5eb0fc12d661318b58977b108c2304bbb90ba0034008800f0f51136627284d88877197c59c437b88760dec4d74bb98a5a15e42a64bb7801e1dfa5dac00f0f592ece12883729763187c4c84b518cc22d425d7c72d0e02036a5d6c39f0911060655587fb030226f25a1c29f168527f64fe87249757025c1384ba988d6024423d4ba78f261bba5d2c52d15452e8e2c1856a9743239430e88e0972713545c94b9f8d2e1a543068752973b143c5c0452992f2187c4bd43d78cbe256a117c46908d61b3206fc72d0e02284c395828513a6025401f838b045e037c29483d697371b940d7802d03a12e663ae8a92972f1c443c0854a83a701cc03b81d2845f0e2c2c684790caa279a114c229045e073a5cac3790ee92e4e17e86969723197c4b04b8f8cbe258a408c8050bee1804406861b10212e36297896089030e2c2404b8b89ee1f0a3fcc65f0ff12e2632f895c970f04f41454b858cba20225c1c4690a761c4a5c0c46509312dfe232871296fb09741818b7b812e09b25bcc011001a00e25a5c5910ab52b960c5855086a71a5c1a98692953b2d1c27a84f716951bde27886970d26089437b8ae5153a17dc3058059025204cc268848f088e102a54ec4f10d2e1a4c11286f715ca2a74099805913b213440438844953b089427886f70916123c2558433074a01641bf8a9c96ef0ae43fdc25d0ff511d6137865508ea1532506c095141a29b23cfc46908d61b2207ac0cd01e917b62f6804d0f3d2dd60c58ab98f0629042a68ab904dd2dce331897896e306cc0d789ae96df15742ac822303412db64e184608ff70c040c3c18704d511262fb844915c61a4a224c60d0d2a088410b855f0ba2174c1cc84490ff52dae00f802104dd2da63a08777146e0b925b3c5f70d261a542ac843116cb04dc27f4b63812a2d8626b847a96bf14d45464b5d85ba19d25adc29f13992d6619f828a96af1d9c47f4b5586860d043744b538cba24a25a8c65d11f52d3e08289bc969b2d1c27d84f9169726cc4f5869490e721cc008800d001e1d225a4c25d0ee92d1e3498697065626ca5a2c7750f8d2d0e33088f6968327641c0843308621a4a59fc4e3071a11e215ec52d0ee90ad659f82bd056a22c259fc8b70572234a59ecb3d055a0ae44674b3d91620a8c459481f85fe207a59dc6830d02243259ccb3912d2144c4ad4b398a16143c4ac4b3784c60a22225c44308960fba59ac0a7064a09e256ac0b9093929c647e85dd11f128ae0a6816690331bc42e745d580de111c2ea881903fd277633e8679122921462258447070121360ab80ce909314d4538433b86760cfc476484582a6045a420cad7107b17742a448398a5e15222edc5db132a17744c3452180d6149228fc52100da147a41bc06900ca1492419c9dd12f5012603d80488bc705dc39b45db8bb6178c4c24831891a04d4244421384261742411c013104520b602a81168ffb05ec3fe4827831627c2411c09f104309ec13c82210345207e12e82b11037062c13548198b9e08642ea47fd842a06823f0c18913c91f162bc8ad48033204400c47c18ff21f123dec7f50f811eee3f687bc8f6f1f943dd47b190321eda3d7c8010f611eb640a87ae8f571fc43d647a98fc21eaa3d3c7d90f511e8e40487a68f4320143d1477f8fba1e823a4c7fd0efd01c61a38a2a80971f543a44035804a00d2024c0250095011e012804680870094024402d80e600b2020c073008500b60168040808700b40214011802201c2007c00f00e1003600680708033212400c47c5906e00623e0c83300311ef641680188f77209c00c47b790a200623d8c83d00311ebe42680188f5b20c400c47ab904600623d4c81f00311e9e42280188f47210400c47a1904200623bfc83900311d2640d801880cf019c00c406580ca006201dc03b003100e601c8018806b00d400c406980d2006201bc037003101363a4804c800b1d24002470b8e921c2a36ac7a10da91b4e3d086d28da31ec436846e58f621b92390c7bd0e411c7e3dd871e8e271edc38947758f821e9a3b9c7c10ee91cfe3e0873e8e231f14388474b8f8a1dca376c74b0dd9) (q (ReplayFast.packedGroup 6 0x229a54ec95f17c6242a4f4c3e10fed001e00389e894d7001c607432d800e0cb2529c007175d28a60038a288bf3001c2fc49c5800e2712518c00716990a0e00382829447001c5184353800e0d4a50fc007173d285e0038a9c8f0f001c3c34a11800e2de2505c007168d1126003844880cf001c0334837800e20da40cc007103101960038064806f001c01b4069800e01a201cc007007100ee003803a8db3001c36c4a03800e2caa4f5c00715c5181600386048de3001c37849e3800e285a4dec00714a526ee0038a228fa3001c3e849b3800e27aa3edc0070fb51d4e0038752902b001c4f14059800e0162404c00713651bce00386f2900b0bf413847ed88660e923f4c4ad01e510262128408840b081411347e5842a07fa025c0070fda0c9c03387e500960b3412b821f0d29012e3f28327146a001c025827704f2086c09a8ae3158602aa3f2c3270d2e001c19387e900961f944e287ed0d2a28a421a8613044609da3f4c2d10fd21eb2400c46713551f963f68019064e1fe41ba82d10fca1eb23fcc32702621a5a3f6c3270fda182434a47ed864e1a5c00387ed059a012c193869514a6180409a81a304f91fd609881668fe304ac08c47ed864e1fb412982510d2a18040d182768fdb001c19386d906e91fa635787ae8fcb1b043d747dd865e1a5a3ecc135087b09e413e82d5034508a62328ac8831304d413c4183871a0e1c4dd4171893610f424c401b836608a42b3400b8312060c4de4009830a097c137400780160024003801b02e11f5623287d3812a1f123e7c5b10ce91f162c6838b142215423d4c3b70eff11b42848496848b09140c481ce8ebb0bfc12e87c482b711b40ad45518316154432b89e682b7144c24c40d982b603623a4c4650ee91b7e232849a8dab132422785ce8037198400d426584ca11ac3ba4679871629ac32a847c8a2f0c7413e44a38cf22fa2183c46709be11ea00dc01b0fda1adc4004187860e061a210c4a309190ece121835686130c245bd430f8a2e0ecc24b40b582920342015c6850a6a1e92014c5090ecd009e04a875d14dd00962338a6f0a261b7a00dc01b000e00240058c310f620c5c05a88150d2e00a457487a90fca00ac013830f004a1e9c246880109aa002c00480070fea1b5461b430f90020c3c3fc40df812a037a187c3170d2e13540048007001600a457487a9061e1f6425784b10fea20243f8430f8a1e096c0058009000e0a8405c86d50f7a10843a4868108da12643b487710e760a2c3b9830e8e8f0edc58846d58a1e271a30cc5af0ce915460c5858d1415151e041810689431e9432d877514261cbc3da847d04de151c33644218056009c614430f89760cdc07ec0fd05ed08c618786d50e8d006e00d8230875f10842a8437b875e26ba118c0070012002c0b8c7ad016b1abc400401b800e00240058c310f621fa43f286190f5220043bf87d50542287c3e0801b0f7a128456d401b8542142c341833f04c61f4c3e7801b09ae119c5368a0d0eb6280c4dc874b0e221a8c14584b902e208c405a80b106f51f563f288010efe142c3f4868304c61f643fc802508da12c4402477f8fca001c004800b18621ec440086190f521fa434182630faa1d2437b87f50efe0a8414f87d90ff21f74012850f08ca2be4402477f800e00240058c310f621f9440087d50e921bdc3fa86190f521fa4341826316021dfc04a87d90ff212c42878465100b1fc4015800b0012001c014865d0cde15743d18805076e203629686fa9013143c015800b0012001c01486970d2a1354404865d0aba308c3d1480988ca143c404880c96030024003800b18621ec43f28801004a1e9c61b8a1f8fd20cfc131850f160100960138025000e0b7432f80fb01ee058c068477f8012001c00586190f52098c61c87d90ff212c423287f10efe1ccc5038a4108f62e4c136477f90020b74004800700160cfc131802500520a2c14480af0356287c61d836903b61dfc0da8b8498771194287869709aa2a4c3ad8a4f14ce2e1261cc009000e002c30c87a9067e098c61d826d05fa1a5c26a8c3d14da30e43ad4c3d801600240038465186d30ee004800700160cfc1318725187326e414580b9186f197c3e04c359482209a619c6a7003130c6354880086bf09ec1af827c985f1cec1464acb817a12622c3c5871595287e013802505ba03c230cc02700520c9c13e441b8c3214d450f44198832106c54c4c2d83860d3414c4c2b83f61742614c4f1091d309e19e82888a83281c3ba854108f1309612981e481bf062c06f826e94170e2c4f3826f0caa282a299c5310a6626f255ec3b715792a5e2328095152e1d9a404c00b0012001c54d88090b321acc00c4c2395362012610c569016e2dc25afc38d070e26f24e3c46510231d9c4e38a6c901b15c40058009000e201440885930bee1e8c5af880c983f14d45424c1d888e1342580c7d50016002400380b905161ce43b78767170211b43de86f70e912b0e13c82770d2a1a5c0508223160117ee0c68ac28bf317ec2fc8058983706d429b828d01761b4260cc2d7182f029413c4c15893627dc2b4478d876e160c01f85690f1a0f52609c5af07e10cb6196832f00b127a634a8693065a0cbc4f442838d2a1a4c2ad81370505304639d865a981f1bdc27886970d260c7c190843300b12d8e2338b62981b119404a875d08f9) (ReplayFast.packedGroup 6 0xc6a5a3c04f168d2f8e0278be2800f013c0034a6b809e29aa196c04f065928a60278a288bf3013c2fc49c5809e2712518c04f14610a0e02782829447013c5114353809e0d4a50fc04f143d1bde02786f68f0f013c3c34a0b809e282a224c04f089120660278818801f013c007400d809e0032008c04f0021280e0278a0293d7013c4f54605809e1812378c04f0de12b360278acc93c7013c4f149bd809e26f24ddc04f13751f4602787d09367013c4d947db809e1f6a3a9c04f0ea520560278814808f013c0234043809e010a02cc04f00b1202602788088de7013c37947f185f20bd40a887f098db013c27984ef00b131ae0978c1697df013c1968695044609f25dac04f00222ed25dbc04f033a2fbc2ae8433175d2c6e4f689b913ee195c1464a4591ee06d44bc4319809e0c623a2c04f00222eda35ec12b14851aee35e86b90d7625f235ec97f0d7e266a21fc6b90d7a24b21aec1591635082e5228bb880370a7c0da85790a5a062c2a687810f1627b44dc86dd0e5e31442b48289051a006c0e7826b04de10fc0a1820b06ba048402e874498d31acc4c04c678a1e2b22632c6770d0225d2631c677133917fe02787dd18be31942fb85f10d2220242ff812b026a318c17c810d03fa10f463386c10d0225c2633c68112e507fe2e985cf047a07fa632c695063a318e3ee8c5f1675318611d81fe98bf013c27a84f7065a27123eec04f0fba1a4a580cb01133d317635788dc942f013c50b4bad809e180438e8282873f013c1cf8bad0ab215744188435044601624fbc1b50b0615a23e7c2db0f9d21c61db8871093b27dc24e4a43829e290a62dc15918b305442664c5782220be262ac57511c1314e30f88e28e3f16cc44142af855e233a2a3c71f0dcd050625e84b90282151a4d5c52f135531360aa808a987b175c2298646977b11045de4c2d867e098c1484b718bae28fa591c1c103c12a261c58a8895cf0cfc55ec775156f1f1c3514ab58c3e2b3a346c38b08ca14b4533868d0ed120f6297883c952f0e2c232852d076e15dc34687690f1e299c34e85648d1b1e0c50385490d1a11e2545c38b076e2a262bb8ace94ff119451f4a7d91a2098c4674a779222062c45a4a73853a0ac44594a5380a61412521c089022d28ee2bb857312812846027800d14a5136626c894b09be25a2504c4410846118a4faca2509a61324159c12b0862141206cc095056603620dcc4650df6196c1dd83b90e7606e24e4c9c913a127be027800f002200343d8488f8796222e1f683ef08560ea2443c04503c9220e02281e290c7013c43144bf8d1212fa20dc57d0835008615b802090f70a9c61e484184b621ea2fdc5bf108115462f085fa8a03013c093805889fb13f402a8500897f119c25f40df8b1a1542010c58d01bd002e010800a830700840c1487f80622dc243dc2a1152d1d76158875c830f0ac40c344db8d12136a2eac44f0ba921de29a8a8a8fc315e43f048718af62af2436c68315cd21ae1628c2c8fcb05ec3f247a3809e003c00680110f451eee027800f001a00443dd4867809e290a431c00f1421217619f8b36809f013c42e8a76809f29cc53b804f141221ea42fca0715312176027887b0c022ada42cc095054209b242ac0a50fbf0b4c13d4791985e1e5a281c5a30ce901fe14f818b15ca2814555407d82f6068a03dc2d3095a0294590406384b60a32027c04f14e501861678c16809f1974027405f851a28ec0e8404f8a0621ac03d886d189a219c43b887f0cbe21c428783b7009e12bc42a807f00fa018402f80630cc219cc42f837306ea2a2456a833706221dc45dd873b00a3096c591404f8a0621ac29f8c4d10ce01ec436865f10e20edc43b850f00c6017c292852d009e01fc03e806100a2198442f8489074a0dfc26488730d0211b440686fb10ba098c168886306220dd2281c07b10da21dc32e87df0cbe222a03dca7f189a219c030805f00c6220c55a888f13ea2eec03d88870ae6140c14d82c905b60b7442f885910aa06d412d818b13dd140e6268867156a223c03f807d0f2101ee031806100be31344338ab5111e27d45dd8503110601fc03e807b0f230dd418b8a8880f70a6c16482db10be216403d825b0af21e4462849ef955e27bc628488390ee220c53e4c518a5a159a627c1a902f9313635b8876910718744418886989719bc2444c498be21a4a623c50f13a22a7c56a4c4584b609b2621c46d0a26299a620c14309311466274838908f102de05b8519093130fe055827c987b0cf44e84c3b880e132261cc11505f106be0d786d0951b11945464c37822a1342618c263174d30a63ba873313a101ee03f807b035606d442c82db0b62078a611c3830ab1308607d80f9010a0342605c0a509150fc61f78c0b07e130761298648981f0c7417a4be583fa174a5d7c27b04ee04cc5d7431b84ee0c6618c831b00b12f8e13d82770ab615740998433175f089402c4b9f85ee0bec09b821700b12e164f68a4f170a125c24e86270caa11bc2388c20970b27b45278be496f70b5416b804696f310d409b8058969b0c7c34a4b478d2e1a4c19089bc8fbb1f744044161968e0dbc0b08058968f09441b647b790be003c00680110f6d2cae129865096031a94358893095c7307426647a790aa003c008800d0f4d203612d880c95b704cc0544ac3953a0a2414581b50172)))) (q (q (ReplayFast.packedGroup 6 0x98c232841a899708dc12181c70c9907e61d383ab002a20b20e3c3dd08560eaa054c0a918b6003c0e381f9198a132a0fcc55503f1132e0e380a918b6003c65182ef0d320d2411b8243002e132c66685958b5e193421583a48997071c65182ef0d3202a462d800f06922c020e3c0a918b6003c11d8867038e15540be4295928a26644c98967133a22bc48180b910e1071e662806b038e004c14a83e109162cbc65142958152102c00b82950749071e0548017038e313c2aa81f9001e044c0ac84cb0816100c0fe83a30ba216542d2863483f308fc0fc817c989f071c0548017075228941d3805709920564007886703f20d2464785b50b5e333452f8c4e999b32b44ce86b5126132b63538cac991f056400783491602316626882ef0d35071e0548c8f0aaa071c2058cc5001e05646628c59001d332e33b868312353316121823b0ba1071e0e38ccb02b23312665c4cb021633160078867047605f2647c0170752289414ac055038f071c105c15902a2132a0e3c013041502a605481c7052a0f84036801315c6122c597c127022d0a5603680a900de0d641aa81c7002633142aa83a1191e1994597851b088e113c2e783e315c60a5408b805304052cbe597806d00de0d64332801315c6045c330866700a6080c14a4cc991ba331e35988e4998b01b4054801700260e9402a811715c5327664e8cc38d5225da658c6a911b931a61f0848a838f02a4037806d002e31a42aa81c707fe2f6c1d185a519620d52056c0f701f204b40564cc18a6a159a65dc95308ca258a65ac9510a6a253a522ca451181071e63481c70d260f8e2d18cb6838f02a4634806d00de0d641aa855507c6132422785cf038e0e74658cc8f0d7532be48584651211071e00b83a3038e05f402b820287c701b40548c69002e004c2d283e3074531a6054806d144a004c00b83a907c70154105c11709a106a651284d0815301bc0548ae305e606a42aa85a70b2232ba0d4c3e315c60bbc34c80a9002e0cdc1c1857118d216bc2d88599074a015c2128be50992141c28d8cb502fe06a460c8661176232c44a2898b119a240c4578993036a0aac01f820a996332c465ccad70f0a2a942a68876996b16642d8806f197532c63e486a3194f1aa42944c9d95ae327243bc98512ba260c49d83b710ed32762a685fb11c6062c4634c6995c60bbc34c8ab4976319dc33f8998956b2ec455a899e97631a9435789808d832ec44cb44cf930a187c4c143e38152005c1f185af0b460e9a1f1c0a9002e31a42d285a70b220e8c02b842b07c602a463480170b4a0e8c21285910b4e155403786c1099e0bcc0be81c9068e2c0664e8b0098d302a400b83a9144a0e9c02b842b0b3616cc26483e38a36113c03783e3068e19a255ac6a912fd0f8e12a864c852b05f414a8668815301bc6538ae305e6197405485550b5632e2054cca7196a197457182ef0d32044417982e300260e0c658851b088e2f9455a83e107c616d41cd848b0152016255ac5710bb731a435385db131e26544c38963197a2ad2658cca7196a197457182ef0d32044417982e3002e004c1c184c907fe0e9402c865f07c20f8c2da848b015302a40ca8661197e1a9c6584cbf9316213c4468993119a240c474801b84b6006a658ccb1133932a64b3850f13010d96654895c84b3258c287897c815301bc036822704b20d8c1b2834715d230840544cb5994e01bc00b8cb50b5215542c985ab0746109465d4c1f92c6263c4ca8cbd0c3e307a65ec98f076e250265dc4d105e632e633081c902f932d66538017075228941d380570b3e16d465a4ad795ae261429a8982996b13441798cb50352297c65bccb318d331a44ce4cb580de32ba659c6a719631aa44be4caf82fa0a540e44cad8d5624b2653cca715c532ae4b2850f12fd32a62878976994f0bbc34c86ba994b09dc13e82d301551b0626483ff18e21a6235dc6bb133a267c360898098af0f6c21583a28a3b044432f84cd0a3a00345fe86af1769206602c84031031053e2e885f30de20c6462b4089829e022406847559326137c4b643d1876e11941e887550f490ca60c582b103a10b1e129859d03c501c63a9832909ee01c41a3811306da0dc4163816699472b8c20584d0994313c450f86930bee28a40948133193f2b8c268840b091d327635286ab125d326e54c847908ce256264cc05918fe3202591c1911645325e2188c7e84ff066413f4b4f82022d3a210c0a50841325651283ea99271a4c34b832b1451324612481da87930f2401d4c8f93661a6a646c2370c99322e1f984b89913101c0ff47c18022003400787c08d8b2484362895a990f10d402c4c85826a02aa06cc9c701722abc42084e509ce138c06c818d04612c7623286fa936f10d458e8371026226dc02c4b1d886a087c58e805897d70b6c1b6836f049a04c402c441988322faa641c59d165532060508278897b137c25e4c7f864a0c8c02c4c7d899a1324088840300b131ee3438685121931d64f18c750d2a1a4c63cc4f90659184e19382770d2a28d411184350c2531de34b869318eb181c1964a2d903e14b451641c7838e06fc2de4c7385f2054408c4315862a0c4c02c4c7186420c7c02c4c6f8d2e1a4c1908a288dd30fd43744161968e278c18f89ea809f013c0b04b79809e2de25bdc04f16f52e7e0278b9e975f013c5d7431b809e) (q (ReplayFast.packedGroup 6 0x259c4c98a671289263656c8a7c907b0cfc478415382a62772411c32115691d1e55386a28c37246c19f89028bab175419f861a816b03ec41180b501ed186e30d89108bab175447c461b907a24522eac8fd14e220e22dbcbe1074a10c42644447831623a2190c69305df13c43f941a5801a045a054c4c9088e01b42054089811210c40548a1f0baa268c19081a50aaa0e642d186610e8e014c177835716061412179c2f30c3a186c4c642f3931e187c4ca42ef86920bcc18f8ccc834b022455884f1196e02a450f85d501122ac43308c6d090e268c19080170b6233541ab831305de06941bec2d104f10bbe0448ab118da02a450f85d50cc2268c190837f06fa33541ab865f09e213cc00b80150b6e0bba558c0a9143e022421883ab0b5e1d1c0298b4d0a091d1e3a98cb68bab02242188a1f0c8a1d1c2aa85d48e8f02242188a1f0c8a2ac41d446458b4616bc1d242f3847608dc11342ef89a60bcc17782270c8a1d1a4d1c37f0ba633144d482f309a605644d149318f0e2f02361c99d0d8624c250fcab5015202244f4cb4d0ea51d1e113820b0c7e1144008432182b20c8228ecb8d12b90d460aa8a1083530c7c50f40a9811210c4054855506a233140d4851d0b4617565588bda880f243c47588b511a2241c489890b112e06d428787468353005c0d485d502b200421d9c48313d10e463fb85a5156a1f445e041a9802a101c0d4435187220d4432f815907652f0656e897d0d6a249256ec6b306ab1adc496435181520e440ac8351156a149403787d106a90d460548ab50cce0d42543c99b0d6625fa363c6b10d5a24b228ec0890b2602240548555086213542b887f717b616b42d286bb06a2199c36343518fa20d421c8c08907221472160c27d04ee0b040554a43826a290a28ec0890a3a2a1c558c4f1196d15b6036856c950f022428e84f10152168c55a451d81521554044843109aa15c43fb89e917b60f642d685a50d7613dc28e86c6948704dc13e46c78fa20ad61c1800714860ad4362c97f13361b1c49742b58d8a0ad436b4a4392a6252c363891e8daf1b5c54c49a3889e00422cfc2170ba502a605481590b3e0ecc32f859e8417090c64640a9811202a4278859f191e082a41bcc7f04f11a9635286b993021adc49846a58d561aa4492459f811202a42c9c4f11569082e044843117c2082c1d2451d8a3a199c24f840b02aa15b603783588a3b127c52184d2872300541bf81a8864301b40a8840b09a502a60448a250fe6005405483210722134a1d9c52500de2a1a1c8c15919a2056403785250cce1e1c1a84321811210c466783aa841700540d4c4d3015304ac0a88116811302a40448cdb03521554662832107220e6462d83a10766082c0348ab50b46164c31a85d103ee016428e8524876733144ea8c7d099a01a40fb82ef0ba2089c31f856d0c690c865e0831f06420bb402c84250ba50e460d483910b522ad21c8c391011206a46628a9d0b9e113c35c8ab4872302240d48555187613242018a9d17b620da1afc31904f906a666d83b30352316c66d859f06be082c04480a90d4a0e443d88ab50b5e30ca352cbe11345167e62d8cdb011202a461d89d518fa133426481f705de2f8434c85d100ce01a44f7859f0d49268e2e982f309a1167e2d7859f0c691ae62d18ab08bb71ec43d686b90031111e26484cd17c22774634435f998a0226044835f07671a64177831f06422f7402c435f87660f8c55a429598661ec2105c00d088e30da044c6930bb6082c1d98555066e15c44d1835900de102c55a85a30b2616ac2d480490ce219bc32f84c909a2141c4ee808906be03dc14a86a7132a245c4b188ff131e23244728cbd04ba14d430f829f15b920b646c88e511a2233c47188d7116220b44704a9d884a0dfc1d148378b4a1aea3c6c8f3153a22f22edc69319b1146e657890b0ece225a105c06d0816082a1d9c0a90352316c66d8ca3022a0bbc088869919be13241d983490a362ad42dbc3830ae2149441b844f08860e441ca80590cba1f5c2ed451b8a3600444f784538d521eba1d9c1a919b602a4651811519be132428382ef0d3204441798c5b066e0e0c4d18357076601bc11b806707220e5402c82270b6e2c0432e8ccd15ae05fc5d885710b6219340d28453183232e44b38903128a264c46688af036a1e3265cccb90d561f2466b4ce18c3e1a8a2dbc66307ba197c32685b699bf102c1bf806899b71a4c66d8cb694ef29dc4684c5398a6238266ec999120623a44b38993115e187c0288aa995521a8a567c3b7159d336e62d89a306b233560378243046e335266cc3510cc22c0266bc6a31256187c4944cd587ba1932669c9990c3e264a62cc2d304f10f761ee84cb885611820d4c1a9144a31642658cb69347198455a44cb815206a42658ab505c6289410581c7070615c42d785b10b320e9c1d5801100ae132428d844f0346141c3268255068e2ba465f868d8d521a344a546a58d4a2ed2265c1a9144a090c1a4823709a20bbc34c84ca85530aa4480829d125d0aa615489a28997071c3268ccc8353289410584cb035233463c3835483f31abc4be41a9944a082c0d481f9199f2ad4647c5af196d313e1db8b1c8d1b1aa449c897912ee1a344ad44cb8d26132a597c6830cfe2452265c4cb196d161e232858693bb021c597487193ba246c3438998905b) (ReplayFast.packedGroup 6 0x16561e083808aab04544ea8c0505ee134c6368137084e1412167c2cf1931114e0068bb487c718bc615431b880a18b42e7415d8912123c05284b480bb0174391815c8567187c542420580ae294a0d4c8c112f62a8447b40e385ee0be411d82008113022432e845281530b4441040898112038c15980a88113038c0d48a25015210c41d4831b07c6134c27b8753002a02242aa8117028e08142dc839113663342102c0e303522894054843107520c6c1f184d3002a13dc2aa811700d601b43a98205038e18dc3eb83908aab02a44f483e2893b066465243e381c606a418d89f4835302a407181a9056710c424e4205937e085c34a41a983520f8c00a80a9056613dc1bf831b09a6045c035806d0ea60e4c00b855508620e443ed89b30b7a18d4126820489830cb40774447917a257c4b088f3036a3302159c3e306fe0c6c05480e30566134a0d4c0e3063602a421884470b522a74269812b00b206a426044478b2a111c35d859581c60c6c05484310b4a2a74269812b00b206a407180a90862169454e831b09a61306095850487bb22ec0da88f081c71304071831b015210c42d18645002a16bc5f084f118da13cc04484d30b2a16dc08b806d00d60f7431b87d70d4916de3528251062a0dc41b682dd15d9165607185a30b5e2f8418d84d3015210c432284f118da02244d489bf156218b431f82170022051c1b886a48b2714b452844c7807600dc24f422784a20c54113431b815210c4229831b093b1274260c931196d12762d185af07550c6e22980a909e2127432f831a893b166465b431b815213c463684c101121a9465b852104a20c6c1ee85250fae053431b859f06e10c3618683b70939130e48388b9127a23bc361891c88a72ad43c3839083f31ab40fc44478fa21b1c362443f8fb60e42071c5930153038c1bf869301521322212c91b128a264c4b389811206255c1db850f04c62c721eccad707b102a60548cb687c325144ab88cd1316260401088ae874f0c4416883a687b31e14552854910ed0ece1d9883911c50ece41c8ae5118d0e9e17a823306d907d649f88c712c2238c4a887d5115102a6071837f074e336c2d785a3002a0ecc66d866f19b6038c1bf81f5074e168c05443b38756015442284d0874f1a4c3528cdb0b62168c07180170b5e0e9c1d5805703462ba42cc83830ae2197c17185070d1a198465f43a781c60dfc2688111072a336c04486a500b20c54128867106d90e6e49d894d12ba313c4c14391872224bc35b897e87231ac4357892486bf235c0c588ba86432e3444c42f188ca299a0facbc50daa2ac400840e399b61a4c07184c9084a191465b40e38d2632dc1908cdb0706038c34981f50cba15c42d185b105c6198465f8c9d0f0227b414ac6a912f62914424897883eb022419081f519b60e44178835f186e0a521c8c5a30b5e2f8461b84530f610cd6359897685f723f44b0884111510bc619082f105f6022419080e3084a131c5128be1062a0f84245813306690bee044832119b6038c2d482f1153a109426382fb062a07dc33783350266288a0facbe5098e07d21afc4c705ed0bc626882f10ba50c6e221844f0c9906be0d786ea856b111c466427d98d223ca0fac1fd05f5038e190808901c607d4218848718da0c6457a835e83eb2c043378b010cbe2c0419080e314be09f46058089091607d42db8be1196e029c51583a500ae2f14292806f089e16c4338859515e209520fac09f014e0e6c2d781f484fb15541d08671063507d618c805905ea07d414a40e3864202242b8839109aa10c41d987f30fee0c642aa83d90b5a16a42d282f704fa09dc5218115098602ac0718ae1087e127c15a40ef84fa03bc13b4391864202241c88c3714be1eb41d483a700aa2c042d7829516960c446664b4b85ea05ec4114b018642297c55a47ad864215543d685a315d2297c66647ad8aaa0c8452f87ad16961aea3d6c32101120e4452f87ad186e15542d283a300aa2c04570c31117f230fa3d6c32114be02241c88c37087e16f45708b008c6b173c5588634887f15541ce831906be0bd417b81110a0202ac0fa8bf9087e1eb21c8c425144a0c642aa82f505ee0d7c08a850103ee07d466f432187c60c841c84c8f9052218448888b51226006c47543918722323c1f18ce7196d33a619f88f68a4301bc2904ce78b5e2f846738644988f098c6234ce7886219bc538848a994331b43388ce7044209e2647c3e30722323c1d343e387c632841f183910b521fdc3494ce78ce209ea1f1c3e3072133965388ca3081601b44ee4c478556311a671c983118a24a440f88e0867324a419c88fa98670db41b882dd02cd2b7e6198966904709f413b82d701550e464118cdb156a13c41c846c3836a2b7a21fc43f0d85336e3498ab499b3246c48784e51211335e19e890499ab1aa44874cd1849a0dc236ac4050da9333e4af8767114d33164b087671151106e20d889085d3252c4ad88dd145e228a0f8c2e905ce08ac0f84b1f82522c7a65cc79313ed32361db89f698d323bc53388fa98b7253c4a38a67126530ce4ad84e5128d30661b6837105b22bb25eec26312012e3623287668a37146c4754085810a00da558c5cf047a174a15dc2a305762252553c96712ae23a451788ae82a7066413b40a98152328c0a9848a94fb241419e88ea94e313240a984d0943f))) (q (ReplayFast.packedGroup 6 0x4dc09a836f06ea03c42b6824b06a117ce0d78661040a0b4432f867513ea17cc258804703121bc42828c1b10ee117c1e583ea83130c940c445f38cbe0b4410284d5096e01242598c9900aa17cc2138c1b1562134c35e812501e202342fd8b17143e30c266fc583118530c64c08977121e19dc49c852d1861287e3f1846515261d6c52786a907af32a450f41af887e06bc37b83d69943238446b88df11b229fc46a4c5992b6009c4514b07924e2484476891f116e22640c58465053e28322f2c8c9122e263c4c388e5125a179462c477b89ea1d4c19682230d290f5e0d7843f07ae1f442d18bc087af10fc32f83d68b770dd42b6814b10cd0f5e1eb877b131a06bc21f85710b7616d42d88c35174e263461a8335160e2f0261ac917131e254c4c386830a5a32f22ddc77b035e10fc2dd85af186a0cd42c38a17178130d6650898e8b7706bc2dd8c350fb6336e4bc8cd18d6e24a2583c6390d1612dc50b82f3160e1acc666c7ff10ea24e4026895a8b0f2c1c59786b3125e230446e895b0b0e25ea65ec96304b232f458e4cc197e611e2650c77b035e10fc61a85af122e261c47288c919761a0c296825d0e221e043928247103e175c3c3892c986b06bc2dd877b0ae230d41a94c47917223543ae891c986b1f6c53b84d509ee1a744de8ac494ef249c35b89768d3b14b4602869d195e241c53b838b141d1a7634e89b592721adc48e469d8a5a0e2c6608a9915360edc3ad869d136930164a586b7123d2e9e35989788ef710fc0d787fb0ef62e165e08acf8ff629461688612944725444b08b9d12f51dee3bd81ae8ff729843a98c768e2f0a7c15b88948bcf14d45d38a508bcb288440f44718c3a261a20ec97b127214d461840cf819e022a026c4650716164c567878f0bce179402643d78cc210fa1eac00d180906be65b81af0bf50ad63548978835f10fc2d885a30b5e15c466583d71236205c427888d128a262c466852d1446197c4c08ca912ce0edc61a88e9056a097437d846f08e206bc45784af0cc2333448141af876e00fc15b8b850f021c5c392874f048e07443fd8a7507aa10740d74c35919a246c3308ca11206186c62388ae944710fc2d183d7131614b421f8ccb0b5e197c3308424816b029416b84af01690f5e21f85a3198610fc2d783d70cbe16c42b886a9118224e4487895b076e288c6588661148a23dc524829f186a1e3a511c8c10ae219846508a4511ee228c524833f1445333614f89f715732ae43c74a2381720aac5114ca1814a12bc6508c0a93d329e405c82ab13d21dc2660c8bd12422364158825d1545327e3b787a499230b4463f8a59871609e413b808d02fe2962579c17900710f5e21f85af15e61aa449c894b152e0f5a618c8c112b6252c47b83b708ca3242579c43f0b46330a41ec6a912f51ab635489388bf725e42eac6a9132512562878a9a809b281c0268a98888f125449a896712c2251c4ae8c9f0716111c53285fa892b2b5c43884950d5a30c430d8a510f1e1e4c3c185d50e9211941c58af30ddd1d2641e8908809b013423e449595ae21c43568c3114a212543c7891b12ae1d244814c31917224fc499890711de11946188aa0892b29443c787970f261cec3e586a3092a119454b877515e723e41318910892b242447883dd04c60a4424a86ee8d5b2bcc64e86ad0c3e11941db88c7192223f264fc61f12c1327630f893e95e7187c4a841238c162bca026c1230099325e14f88e69923098c5d389f68d7b132435e84d2991311ec543c097150d301e05d8091180d2dfe5bf896498d323144638535117622f446388b108ca28aa62fc98f18b324b447f86c31191313647888cf14da225261fc8df0a5a238260cc92d05fe239231fc63f0dd503e60a5815501f120de16688368e93098c3a441a59976306447f4147849a0daa092c147024a0692322c67d0c8930ae3a986091699306e378831a94571a1c5154c1984c61dd2039c87d00e621a2602c00f00221e82410cc0512750656247882104f606546364c0593062534178895c97fb244c4858907195e299a5fcc8c3124e1b0c47c4be585b20dca2dbc0530b6d2ed60508c58950f02440c1443f887e07e60fc8a86969713c434b8693063a0cb42198429169329c424749e58a5a27940c1854896031d4c126836c95eb1a0c5a44af389ea1a4a3bdcc5f0fb9054e0a9805889db10845428c9700c106f60de8c90809b01343bd84ec825f04b4097827895e30c5c1a48c1905ed2b8634d837502ca26f2542c4ad181521162f9884494bf096c33f852d03160a7c55084750f1d294e11d82f6945709743884a2584462eba511c79713d31cec14749e389e2278c6248693137a2b340948c9e938300445fe443f887e2ad223ac783148211d43ba4931859a06640ed492f921e097446e407989e21222039c07900e621bc1db83d48c2b10cc30a4877802e32223efc0990fbd21162018be48fef1554626800c8faf062402c47d58222134a3d6cbe515e6100c18a47458c4e0eec2b247238b6e016236ac00d0e891b1e18c82f705ea044436341b3836618a462846c783ee016203ec21500f91b1618b869a8d63187c49546ad9226187c48a468d813e123a338c79d0f9516de05385b68c8b0c1412e82e48c7f14e460d4635928a24cc27289388b7b25141db89668b7306d4550825b1382309a2dbcc6d091d) (q (ReplayFast.packedGroup 6 0x221a084c13b021103b62f7831a807b00f40768a1702f90bbe65d8963115609645ab41c9999e23ea0d7c19f0ab503b6330803d06a600f40d784f509ee03b4514828281db00f427a80ed035e072417782d70ef6130433a42ef931a2f0416e865f05de19d42f984b10d6630d20e4c03d01da2e1426a80ed007a06bc0be82ef0cbe0722177c7530f0e087c11184f513660b6c58085bb03b9072659785f3105a1acc4a98963115623fc12c89c682fb2f04076c03d035e1094091866101cf17c434a8c490ea6085c4df87eb0cbe087422283cb0c9218bc11082ef07ca2be425881c90cea0fb407380ed0ba605f4262808b00690f9662485f10d2a1d4c3fd898d0fd6197c10e822105fa13543ed83e50fa61f945398b0687cb19441f2829b0fc90f9633a83e503c9109633084248fcb30143e98c590d6e24840138898884b00f43ed87fb035e10941a987eb0246197c19ecaf90be62b5c25886750536263459787e50fce218448989091052242c48288eb0a1e0cf40dc47e5931a2cbc19d87e48fd713d427b8753137a1a5410e85268fcb2b5c57c84b10cea301414d85f30d6e24a43f5886510562484476850f037117ce2f98978884b197c21245278ca211142304425807a1fec4c687db035e1f9419d81230fb61fec335835309aa13dc3a989bd0d2a087411085270c92111431b824103ba0a6c602842508ca207649086b712b51f96487890b195e241444b8c6711d5149e3e9833b0a4d1f4e46e86b711a5149e6028b0714e6109435b846512b5109656b842511e223b4467889511fa0bfc40e442595ae1f9429384251242209c44c452791b2224c47187d313a1109656b827305fe214c2128527114d214e17f8961113e20765158725148d149e2128c071146214c40e88a9114a1a1c51581b90eb61c942938b7d1556060c54c47e5928e235c44e87e512a1048e09186010505209e49587e580a21f4e3438c108e4f1c14084457d95ee251a01ec65f007915ee2be85830af623222bec9410afa22e2387c41d033a07940f0824903951416484894f128e22744788749126622ec1ee80b9076e30b44f487370caa32e201ec03d196d10760cb8be2807b06bc01e86a5083a0b4443881890c0a14142188558883b198420e44eb95862242212c0950542272220eccb7083a259c48188e90d4a00f40d78ca91996186c21285ef0336156435e8383115e2a9c5638050884b186c4c9899919ba14d435e8424883b32dc352803d035e0a9c20e82b4854f26342f785590ab60e0c0bf819b0d7a0a9c44b890919b232bc46888eb05422832153c4eb19622c5435488f7054e228a37fc7cf04a60f6c32846bd89622d7220eccd5083a13ae354895a883b06bc01e86a5131a19dc58a846509d60b745ae84b10c6a094c354841c8c6b0d9426484cd153a1c9c2ac8b6d0c0a193c58f82430c6d13ae3548cb111ee25ec451833f09461ccc028440b84a60b6c1b284c9099a1c9c576840b06ea156409486048337066c274c5ef0ab2156c54e8bcc87a30b7c33a43338bde15642ad8a9d033e065c0ff419b8bde15642ad8a9d0336064c0ff42c995621f942e942a784c60c141508c0c8497098c1538a8282bf19844754151856e1f4a06bc29d0542226205bc93d0962229a01eccb7007a1a92054c22100b100f60548871007a0a6c16d82c90bf61af44c08977121e237446088f7148a209c19f8a21166d00f6054887106b606bc33a865f02a226043ff883b10ea25dc4a5890f12f219dc46e895b125e0c14296846515ea1c4437f87690f1e1d6c392824b09d613a419986350962228c1748095016e2f6413888c102fe06340c1825303ca1b3c059803d0e1e057c06b433388ca14b437789d3071615dc2c983d10a92185c61e424b91ba29bc54b89ca82a3197c2fd81af0cea02a443884b70cc21334264898d02a22b7c19984b10496205c427888d12ae262c65488e9115e240c30d852d19961c5e15081b88667092c43b41518cea27d438b84b104a62bb4393837506e604a40a8833310ce08840ee49f58d5221de4c5852d09cb332c212424b89ca092a438c1af05a2197c33a84cd099227d44388c7f080610a4211887693eb12cc055827918fe100c214845f10ef0ffc3238651047218da055c087024e02aa438c27901d627740a8836e8b9b19642e68278815302a435244958a5a0e2c660412591de23cc24a88f88153198409280a905a20b6c2fd85f30d7b197c35e45f392ee252c46e88c112f623dc223c57914bd02a60d780a904a60d9608b89f50a09045e21a85f2815306bc32f812515ae21c433084d5096e02a44c685fb0e2e111c3b58365073502a60d781250312141421a8427085a134c3238651047218dc03689dd022e004c0544125835e049412982db10ee27d609b813106e921de37885050be710b432841258cbe06bc33085f30bf6263426a84b7024a1c5c14d82dd0d7a26044a5890f11ba256c4518305004d1af612586a90d7a259a38bc661131a19d425888771302252c48788dd1182256c45183050e2e009a43bc24b0fc61aa435ec61b131a205c427888d1316240c4668ca911d214b466583e1853e06e2125c6a912ad04962f981af0cc2012409282dd04960d4665888e8849726341f082b5040b1aa461841258cc2081433a84b30496141460d8819084e18bc26986bd024a2bf4078424b82ca) (ReplayFast.packedGroup 6 0x263c4ca867f101e211c44288e50a1e07ec19e825b15f20f8446441fb8d6623fa08ac325142e32da06cc25b08ca1d9c3b4877114821c0c06c40ed864a19ac01e87d1062a2ba418882d1032e067c18c85a30cc20e9c07680e309ca045430189c30ab2191c1cb80690c6d03b60cf819701da0ccc2f781fb08061aa43d782ed1381100e3d882ed13dd0c5619283190fa219ac01e831508162c5c33085a308ca100c4bc88dd12f626044608a4511ee096c251829f0e661e3c03181a90172160c45186bd1271100e33086a90805102e19285a30fa2094c16d858708161af431a440388ca2ec44c988e919522664481825b0a6a1e943b783d70ece26da18ac5a30fa203b419985ef07c6156c20184e90ffa17541c983151872155435489c109a61eba2aac9ef0f62134e1a587ac8807168c12986ff16da194218cc3250fa232da0fdc39713461b1a0a7c1fd03f6053c316800f02260be4422831886bb119453442ed822a01b420184d304ea30e41ae82ec89a70454045884d0d21100e04c80c3011507ee31781fb029d0bb608a8c7d0aaa134c17684030fad1756301871c8ae7014c0cf881489cb0c6402c811101c510162d48afe86e7157c044855a8667168c5e84325978219ac01e86a518562d1a17dca8704d50b3e20287d51835081616a85ab176d00f601e85730fce25fa0afc2cd176d013e0f281e1046a072a01ec0b30ae608140af85fb0ae602cc167820502be00f4296853505f6262c4cc8cb705a2013a17dc0b30ae6081417d815f196d0bee66a8661016615cc10282cf0a6a14b432b8655007a12dc66185a30b0e0bec3f1895a85f7168c01e850705f62104199883c85f71aa447b88a3148a230419f82ab0ece2a7c144404f8bde03b42d185590a4a0ccc1ce815918fe013a167c20502be237438b88e90d7e2392102c20512f2238442985d4840b1f944298cb710a60bec3308853100a214c01e88610a0e11942728325007a1494227844310c2141c10285a3164a191c1288603059e0dca102c85310e216c42d7820490e3218401e88530a0e161c43b437388ca21c2192c86110a60b4401e8159029a19841b78373064a31fc4988805007a141c232888709cb240c272868307b226de42088ae9263168c3028559073a2a742188bc4910f094c01e850710ef11944388841040921c633e86a911ee0f644514861962e214e3e88a17159d207e3c789f68ff712c445247e591ba331c38bc7db06a115ce059857317811ab645288f904971d9c54f824a8ae71a943fd87d287b3098c64f876687a3175c32440b3816625fc3f380b30721066e2d883d082470f643e440b38fca02cc09189790336057c668419b8bf6048e091815f03360bee48782a78d52246a0cdc6550a5a14d40918cb70a0e1f6c40f819b10820a9c402419b8fb6099c2b985a3033620f44cc42a78fb6099c2b986610b460bec15388af1206186c3b38677953e014217dc999060a0bea2c3c2db04a62c942928159162515ce661898a82472f0429686a5024629da0afc7d1142e2b5a040c64f01021922059c0b312f2336c2ea87db02af1acc4c740b38fca02cc0af815707cb256c1d9c6b312c5055e0af8157122e1acc4874157876611940af850704ce12dc12e83e5196e1a2c3e88a170f0e2cbc2eb86ef13a619dc35989770ae6055c2c34677997a261c0ab824711910f9612e8465196e285c59787130eea1f243b4866105de0f9435186b319d10ece584815f8fb6141c1d9890b123632bc4848cd90cee057c44b884117fa1da43308ad90ee9057e4e3815e87671f6c2838717103e2104402825d0d5a0ecc4a246ad88ca097433e86fb076e1ab2420c2dd0962186240fc7db162d1c5e3ed8507162e198438b880592b61eae35489668e2f1c5c451898111ee0c14420471784ba1aa440b888d109e22bc30d89030d061c5a31dc81f14421b0a2b9c57312723334178838b0c761da43c18ab2867b261c51d833c816702cc5e04157896201142da844b0a4a055c0a68a268d3b0034008800f0f550cf64c3894107160bc454d833d0ed1039e4208b93138d02ce05980e712090cf63c1854909aa2a02073c6b7121d02ce3f2850704ce097460286a502462074059833d01ce24741d9c3b70d062c72073c465024609741d985b10cc2039c59786fb076e1adc49c43b385fe099c53b83b30ed6135434e433d824616bc33080e7067902ce40e86a504ba119442989251056219444c89270d062bd404a865b0e221da4397875b09321fdc5178a6f016613540c188050d2d214e232825d05fe1d7452387250d061c423aec6b711450ece3b582670d2631243ae85d70f02311c1c583b28ebb099c3498c490bae1d7463441238b46048a416cba913c911be2178462877311bc1dc86fa90531e7437747e5807a25fc3f287e78d661f9c55a482788be295a3fbc09709ce11ea3f5c09708f51f9e3ed899a8fcb00f41c845bb8b762c0a2c9c5a5175916162bb85928893119c22443e58c720f9206cc2a101b101362c2804c8ef71a145b44691822a1fda2dcc24915e101de0be8b0080bb01dc02e42b1856216e22ddc691136d131602b8bee898306d458d43a786920e9a0d9c5790365089e02b8226897b121c67244498cf612f2212c44916cd1026126893087cb158417942a984ce0aa21a9c2bf0db50c6e1bf840882fb08945bc413b85b2))))) (q (q (q (ReplayFast.packedGroup 6 0x6a408c80cd05b201140e38249047e076c204819100b200dc1c784010b29071e5088359078a0c4417c81f703fa016401b838f165906a616c80a102ca2c820a3c1c70702108c220840c818b06fc03d40c385b201ec06180c5028e06a405080e1037e0c9c16081d9052e0daa0dfc5b50f2106a6061807b0b6a16cc1a986ba828f03940a340c381ca030c0a3c0a5091a2a142188836818701ec2da85b301ca0b6402280c3184203842fc40c380f616d42d980e505b2030c0b18b210142055435d832706d6076465240c988ce11944ac408583220c9c652407b828e039416c8045010a01b406580c902c61c3c03d81a9002e223a0d4c0e505b202140b18b21028e03240228155009e09d41b740858b2e051c07282d9008a029404c80a101c206fc04281e107da0efc1e08a1101a209240d441bf802e064420e8287001e06fc1e2888a83c302141c78c7f00b20934149414781ca0b6402285a1038a051c50883c703c20264332866301a1051e2d082d9008a2c8c07280c302aa058c0328b21078602841f783ed085631fc0a38058838b071412481e28f5b0f1c3d5c45907d51e462d986ba8dff0b6436d40e581ca12c416c86db15690a4e13f81e306d60a4c0e5427f80de01ac12481e310ce0daa0f0c2d9008a2c841f783ed02ca10ac63f827f00b106fe01b80d1032206fc0f045f98db61aea2cbc2d90db62be455a439f85a22cd207dc5a909560e7a053c0a705ae12bc63580fa8a670954119823705e9109e0c58a0f0f8a024404b8532805311b401441ff8bf2157c0cf819703fe109c02c42d38b2e0b4a2fac6ff12a9084e2fa82130c911e1e0b18be48ed7290c411449b8ede126a0d1c1a312f10bee5038a4105f611e238bc13b0dbf05e40e5450d842a08021ddc3bb0a1900ce019802f0dbe20d2286c50d17a91bfe4a1838b13111b1e4a589b112ed1afe3c98a488a23144456546bd9412325205fc02f017d118e231893d0b12260a348c891049622ca31ac979129624e4178895a8bf7252c549895a8be709b445840e986e203a41b645878fea0dc20e9c85b03a6215a15dcbf912210aa615489a111cd0abe15d82af112515fe16c8b308adf0f0c1c04555808e0faa2a9c29f1201143e4a289671496262a274c95b0b0a25da1dcc5370771139632c82e6849f093c0cc81e489a7012407844638aea15fc49d42d385a62eda209c5530111102e0b18a948807265c4c485dd133d0f96296825b13ee062c55c409b813612321f1c9291132248448e88b7074623b21f0cce312250f5e535807887a313c45a5869714d62b6c24743ab87460edc32a8a7887470edc0da82ab01721e444fb41a193c22dbc0d0805707450c2e185891e874f04bc0b4439793b230da03ec07d05f10d9632e803c868b15bc325433d91be096c47c402180422492192c5b505be220a190c3b710190c6664e893c862b14d42e5430b92420c8447642e98ed60ba449d42ed92ba24ec4c188f9191a230a0fac1f513090ba666f8982859f04b41ba42b18086079214ec1fb0ab208b62148058844f096c42c41fb8aba088c2ac41c385422aba01ec65f007906a60e181e28347243c49288f70d8623020c7ca5305f1059e3288647047209520a7c9791182160c0d4402191da247444c88b7124e234c12d8020822b069c027410d87de0fb4215846281db317c48b40e785162d6466b40ab853a0a9445840938562265202ec433075500f601e895b064a01743ed87aa80bb00f41f2404d97e629b201ec325009a1f6c2fd8325009a1f6c58b805d064a0b44335803d062209e402683a715d21f6c076809312ee260429680e702ce25ec17c861f0bba02ac54588411271039e07689770cd600f4232832500ba2ba4026814f022a039c0d1876b1272015c648409388ca017419282d10cd600f41888279009a0e9c57480ed0fb604340b382f9015621040494167966601f2086c46505a20c443ed80e701271aa44c580931289039e168831104f22ba442080ab05f2039c03e40938a5a15dc52c405d864a01343ed805d0bf501de12d8b5080bb0174192804d0fb603b4335803d05c6198458b8bb115ae119403b88dd0ffe21d44bb897b130223dc30f85dd04b62a2c25186ef0cb61c4449c87330ed21e74397875b1082277c17488a308260a8405c876710b22744049822d09360c2c5fb405d864a01343ed805d0bf5039e3ed82530b620b6c2c38365059e31f4266805700a617d4189811307c619441ba886308c21c7c0b3405d809a0c943ed8b17009a198407683250fb618e41ad866b007a119407388dd021a20ec4bb898111ee14b412d87750e221c64399878f0f0204544608a45031615e414f81b30fc2073c1448745068a017208ac7db04a616c416d858706ca275461d87af18fa07f40c785f5044d039e026866101da0c943ed866b007a0b8c03bc6a908ca23a44c58817195214b403b8841128a0f5c1c585770ed232fc546878304a616c430b83d10a910136192804d10a632da03bc88d1206036445740718b762972026ccb7022a03b4192866b007a12dc3458787062e29745c58753043e01c4073897912961ffc43a897712fa20cc2f9804d05b601dc49c837506962be40b340e7960a0c94335803d14ba1e1c3a9821f00e22e2c08a80ed0a1e07ec16e86b311ca23fc07388aa83f70c5c56b836d06ea0cdc1a581670d66) (q (ReplayFast.packedGroup 6 0xb34032856f0462029413a80430cba1aec2ce8c2480cf0b3413c8277013e06440a9806580ca019a0a9c06908660b3460b84290ade10d42448279013e09dc0c883810792197425a4069859a2cd463f815280cf01a4033800c84630b3413c883702fa10cc24741e380aa0cb45da40df812a062c14f825b155e281406f41478b6212bc3308043028e078a114c6330c6200320dccb3b019203bc56c866b1672046c40e8c050cba035406b8273045220ac43289290a5a06e2114c2290eb9086644f88bd126a251c0a8895c842b0b0c168811a8423242c13188f283fb31b4542403198da2d22017c02f0062018c41241f78e421b3408281f083cb144c15941e18bee076e349855908620a0a0ecc94111562be446441d592462f9c45f41c78cbe03220e2c7350e2614b415d411b92ba249c3568910819f01b408d80ce837f01bc1ab41bd8716226a0d3c6b712f10596244848b08661402050c31d0d2e059405081a189e20d920b2c31d0d2a1a5c21a80c50026014c4e280591576021c262405380a61f62050c31d0d2a1a5c21a80c50fe208644f580590ed604d40bd843c81330c7416b8c1704ee09e41b280a10132059410a80590d2a10d434b4165863a31cc60740c5863a1a5434b89fb145218340958a43032e038a03ec2d1123a226416a88b7007e0b0c476829b061624843b6877101721c6c38180db011a031418e851702fe05944968a5500f9059648e858f03a206d45a940c586161dc439d889911da248405c8b591209012e48389351136092c477403584de09ac0908211046100663428be8802317dc5e7400f8a5a2a3a006c00d02ca114a006c011001e003401a80190d66270201dc25d145900d601a87bb0d6e270201ac8630022003c0068035015a00ec5dd804b13de1aa44e040ad8b62286201dc267001e004401d836510e6031405687c10a26069c0d083d4834f1f0434e800f002200343de89c109ae2a6c0d340ad818a1a740078011001a00ec3de836510e6119c36a8267006a28440de87a102a21e9c16e84a9015906f600780110343168c0d040c580760d94439800f002200343de86610f6e21044e085230f4e135c01287c1094a131a01dc6610f6e1b5414f800f0022003401d80350cba197c3d187c1036a06f434e85af108212ac1f680fb0f4e0e0c3d0818b0af203145dc41bd8cc21edc14f8583076e06a43d382dd095e19d41f285a307a906a60da829f04b602e41d58a9f00c5069e32e87a282f30bfc5d241658d5e27020a3c6df03c904ee1938a54823305f409b855f08620dfc2cf8058800719ec001808308922dac21c83fc80fb2d1c18e8695137a290c095807c821b256c232894a81c30cdc17a80ee81930384064894681df0cec53e40e9928a0e2c4c540e587161b2a070c0c915d5035647b86b711d9032e33f868112dd026e257809a818f0ec41da89ae818b096c3c0878b13721b74397806303a2035413740c3929a25ac26b8976810b13644ba898109ae255a027c2a304b616244004045982e31e4605403980b228a438e4037808a0b640e28253058e04ec4318163006e08841ba4037808a00dc12982d9058e04ec0e0803902c601643c3837502aa04cc078403980aa015c22f81a7073a18141a283ea806f0b640228037018a02142d081c51646030c02c804f04a60b1c09d80c710c6058c078809900720f0c57940c788be1eb431884330c95013e02780990b2d013e06380c50186016404282d9008a1684591804f0962038406583c30bb503861c785da8197031c04282d9008a1684591804f0962176c0278045010a168425687630d7a15ba063c0c50186016404282d9008a168459180e50dfe026402583c3071e0faa061c0850b42032a042c04f018e021416c86db01d60c9c077832705b207641ba4085818e0c9c062804f094e12b4258803705b20114061824d0492016437f8099010a012c07080ef03aa19a41a782988187031c16c86db018a04ec0cc805903220b6402281e3018e0c9c027809901d62bcc13f80c301c10396193842d085e1a62070c38f00220efc3d540c7809e12c455a40c383aa030c0e540c5806e0b64050816515f5030e1a7840a80f70b64022871703c500e616c8045049e016416c804504a6117c38f83eb071e00e2027c03705b2011407b81a90afe02640b1807b0186031c06280e1009e039402780c7006e15fc0b1804505b203dc05285a105a60714008888a81cb06fc1f883ed021a10ac1278058809f01ec0df80370afe011416c80f70132031c0b180c500760f0c008886b0492013c0f1827510ce03a2070c49f0782131a065c199049a04ea063caf900f600dc02282d901ee02643c886bb05b20114129845d03c604ec1f78179077e00e2061c07b008a030c0df844a818700dc2bf8163018503160c881bd001d030e292865f087e148a03dc07b006e011416c80f7013202940d48085009615fc0b183bf002221ac12483c10786030c43383250cd1030e01b857f008a0b6407b8099014a06a4042804b02c60efc0088249064e03a203dc04505b200dc07b8099014a06a4042804b064e01ec24e805880f70e3c1f683e90b661164237842d0d3100de16c804501ca01ec2d685b5087e030c27680c7035203141938085006e0f0436d827701c206640ec805906d60e3c065814707d1032e06180cb018e01ec2da843f01ca) (ReplayFast.packedGroup 6 0x197c0648b390cc2197404f82f705f2063c19b81e7001a0d2c065865d15ae198407987c90f8e1e14389879b067a01dc09b825b048e22ca09bc8e318a6172a03bc65d00ee2382079c65f1672197435180f30c3e336a079c92b0d6e25ea04fcad7165e263438987a50e22196c3e48a130ede1c9439d809f108203bc1f081a30d461adc358409f965e027a073c33f19c1033e26a815715f22cbc15d898d0e261e943e48a130ede027e626851b03920cfc6708cc480bb197c0648b390cba2b5c3308135026204ac0be84d5070601743f983db08ba0f7c00a80170cea014c04f80cf02ae066c0dc830a813f0dc4420809f05f22634597832519820cea067cad705c203cc05780d102aa2e7c4c680ef165e07143d287110f921dbc39286a31446187c1f04007868a1a4c34a82fd026e1974330865f019e001c2188059136631c410b8221043a263407786510c92111430b816713c6120c2438b390636072c33a85270ba60a6c1ef8b2f0c6e1a8c0ef806b0f920b840b487290e6a1fa41ab80af01cd059e218803d09fd033e32e86930d2a04dc19680570822276408b84f509f210b4323823905f627cc050816705aa19d406783a702d601b40758637059209ea067c66113e6197c32e8cdb01421a4c27a8b3b167227cc07786170d461f2427c80c9068a033c1088bd312b9033e22b875f05aa02844f9869309f213d40648b3913b21a5409b84d50932125c05783ad1682033c0468a931809033e11c827b059206440eb863700ca03c406742fb8c8e185c32f80c916720bf426a834506622c0c1b3825306d219d459d8661131a197c32e838f11c2253c4af8b51130621f442188c512260a7c5cc833f05f62ada1c7c661071e237c461891111f20a7c0da833f15522cda1c7c661131a197c29687a50e221dd4509876f0e4a1f1c3518749198211ec0198023070e02341c788d9117a21bc48588f3053e2df45d48180871f197c5ea8499075a02bc1bf88410aa90dfe26984b2866304dc0b3815706610cb63498695026e0bf402c832d136631c410e837e846b257c289896c838b263439481c507c1072e11a81cb0c6e005c568437f8c92185c330898d01de197c32e83450a4e0d4c27f8b39095619d4246829b011a2cec35187c90e521cd41bf8af901aa09b444988d310f623621bfc98d07c20d5c4e685f286af233c47c881b11650d4e32e89e300790d1630085a303b50cee484894711e232d41ec4325913a22a4453853519810c2e44988d311b6234446c88cf0a26092a11ac241046a1922178c5a50ba90b4e35788c082eb14e43ba81750ad106f60de889c85670c9c50582b313890a6605c82ab0ece2a7c5ac4119853204620d7c5a9035e00e419782c0859f056429242c7864e26f432082cf04f107fe3498b650d29031606285f70fba27ec003813703fd027604e8064835f18340d742c3889e1492160c2d71901095e1b78375046e095a15dc2d504f10ace1688188823317dc4fd8693026e0164110811917b50a662fe8693052f2764218801085271ea44a5428789361e92141c62d0c5e003213fc5790dd62e6c5af40398b5200e20dfc06d037d09de14f825b048e1cc44e6427584c6304459b42738d5225a2127c0a3026e122a07bc4af05ae029407b424d89320bcc4fc41e39282273c4c3415786ca13f405084d503c6093433085b10cbe0324127815712d2237447b895b04b608c457c865d127225e431a8a9b0ed225dc00c81e112f5055e127815703c6197c330827309aa0d9427e80a10d6e248446988ed138e2262139c24f06ca135427e80a102ae078c126865f019216c43308af90cba1adc490891d11a6248c47689291886096c54d87690032249c0f0892a849f055c602424d82ae2f0211fca07047e2a4c2eb8ac505f508fe3c18a07105908c646e895b1022228a015c97111fe263c4ca825b0055078e1b2843a82af0d9427e82db062e2c0c21a84ff02620dd4129815712d21acc4b8415786ca13f40508b0f0cba2c0c21a831717d60cdc1a382db09fe04c41ba825302ae119c0f1897d0d02237447b861d04b610ec35187c90f8e1c4c00c852d12f627ec4bb41e386ca10ec58781e306ca135427e80a10cba2c0c21a831717d60cdc1a382db09fe04c41ba825302ae08c43e484670d0208fc35186b30a5a2e8447f825b009908c63af8b63198d078e1b284fd160610d418b82db09fe04c41ba825303c61acc45541e3961e0d9426a84fd0cba2c0c21a831717d60cdc1a382db09fe04c41ba825302ae2be432f8b3903c61f241d98231153608fe34086a308e227ec17942318d6625020f1c4670142115c13e81e3046208ee46a82f111b108c6233825b0d021c4a0f1c52d0a6a20844fd8b910f5224fa0abc15712f10776279803c804b00f44a7896d004a135452e87548387096c0e141c1917625344a7852d0af2152a0cfc3a5134e01920aec55b0ab2067c1d0805882a725dc285896a813f318411d806986960032033c067013e01a40f18808813f0c9c1668253137a28740988ae080d30b3450d819d0c25019e19382cd00ce1b6c13b809d033a20244de861280cf0c9c166827900ce321451a4067859a01a42198429086a1a34033832704ee0644032856f07020f2432e815c80cf01a421984350d1a0b3403381c10322027c32e86ba813f167412981dc80cf019c03484330852))) (q (ReplayFast.packedGroup 6 0x22f431d895e8043006c0b0898d000e16641a985b1068a0084470891312da24a41f0833908da1a2417f87250e7a1d2c38882e515ae079c62485f10ba6135464540218036058400383530b62008447688cf116623ac47a846d0d1200ea010c345000e16c41a9801b02c200841db852d13ee22fc45a88b108da1a2419040218f1e2904010846d11b6075448640218f2a1dbc533401b800e16641a985af0b6215c41a280c90036251c4a689331176253c4788c5b036a0edc35f876c803700945a384d5000e16bc17183530192008406985990b6215c41a286390d1601ac41787ef1276235449a88b910d22474477893d1272096c14f81b5003614b41c6807f0e561c9439689d30e361e4c3888a13048e091462885c10fee17b203fc38d0316061c184826f047e024438c827e80d700945a384d5000e16bc2cc85b10ae20d140358803107e21e446f833d1186257447c89271306208414f83b70ed21db43b8835d140e290414287930e76025c20c81870c7e0bb2035c025168e135400385af05c60d4c06485990b6215c4345838b19361d6c3b08765149e274c142872f006609f4039806b14ce08ec00d88bc80d7001c531838b06a616642d8857111c224a4462825b15ca061c05585d7084e10440ff404b8d12012a012c345000e16c42cc8353019203bc59d81c50f921a8c30b874100d616bc02580250ae21a2c53b87d301aa0e2c4c68c8f064224a446280ab05fe2f241c58aa300fe184456b406b92ba242c46c8921117a00ec4af404b9276235448388b9123a00ec49e4025929a242445d894f11ae00ec48f4021800e16c42cc85af068a00840b080b70186207420380d51142092c4914021819201ac0258b47004a135406f80211266227445d894f0352235a010c0210d6e08c2025c0d70096247206bc11b01be263403580f31126227444b88911132229c06b817881e7263408d87670ed229041f0852d07460f8c34888b481bf233c45988f1112a0544477409f813e23d2061c40701aa037c45b80c31241037e06a898d103a11b4564875c818711b414c875d113102de40e846d00fb01f44b4409f92d624dc45f88db1142037c4a4408b93a6279a035c21911b1009646f894d12ba23e445280c3138d005e036806b0c6d001e00b8007137a009434b8acd065631dc5a385f10bae0d1432e86610cbe2cbc077808b13c6122c255848f05d20e0c09180f2811719844c6865d15ae03bc597865f007a03240b54017800e17c40128b47165e31dc330898d068a182434b8acd002e197456b865f007a032438987c9137a0cac07780f2802f197424584ab091e19cc25780430fda005c08a407d8d6e248a03bc08b00c900be468890b1222244c487890d120e14241904025804a001c4de81350c1227ac3a985f102fa197c01782530cc2055c077804701920d1432e82bb15ae059a017c345000e17c430487530cbe2ce44f580c9004a190c31e89bd026a04c4095817d09aa181c2eb865d0cc200bc13c8b7b05a219cc12a806f07e201f2017cad71672032426a8077016e19d409b829b008e027c3ba86ef0f4a3284174839b0e321ccc3b489d3142600bc5ff854b03a6322462d40b782d22ce456b80c901961dd43c780b711be238c45888e1119e15e455040b78eea1da405b894d104201343fd40b78dde274c05b835f038102de3d28a130dde274c5378cc10716064412380b68323224425888b882d323644a388bd12ba257c479844712c104de56b851f1672032426a8b9f0a66063c17c83630696080433a800d0026005c068840f06fe114425883ad01961bec09b4077931a0cf41718533031e0bdc17c833706c60d2c0f382010cea004c03b80d106fe12c40b4880b110223f4471897b12c222a406c8950826f23644a3889f0a3a0132092c8d70e92253c4a682771175038647d812511ed033e56b8abd073633041c5831880a7032c1748ad70eea1f1c02984cf02a61a8a029c6ef13a6152c029835e80bb244c4838a3f1211014e02e88e31162236c02988d480bb017446388910a5e013202ec18b141a2284454889b00a714bc2c68c00808f31ec48a868912dd009600389bd026a18244f58753068a05f426a86070bae1974330865f1672032402e802500a60b0413c82bb00fa005c02386730752304a012c05d0c9e185c003860913d61d4c32f80c9068a17c459c86610cba26f409a8131025605f426a86070bae033c0128137013e01bc22682f705f206fc1008375002e19cc1d483e6804b197c064865d15ae19840128637048608f40c7837101c22cbc0b3c98d02d5033e0648b39068a2b5c0ab80cf165e263438987a50f921dbc351827d067e2ff202ec0070c1227ac3a9865f01920d142f88b390cba2b5c33089bd026a04c4095817d09aa181c2eb805d02ce1184037807d004a055c597898d0ada080c389837101c21f2407940258cbe032432e8ad70cc200941ba8190804b197432f84d51942032459c8ad70cc2009416e8191837e2e7c597898d01de05ae5a280f2804b0a6c32f86610cba086417081f506e20cdc2b682f903ce05a45a88025114d05a633f861f0d4619c418a407d81420b0413c82bb0a0a085403e81a7147e012a0b3c0070c1227ac3a9865f01920d142f88b390cba2b5c33089bd026a04ac0be84d50bae1174067813700a60b0413c8017008e19cc1e583ec826f) (q (ReplayFast.packedGroup 6 0xf44b88af903b2198453988ff013306d4472825b0d02309c3998775003214b44ca8119130d0116248865d131e06bc4c3852d0132245c16b84b115f219840768733008a1a0c0d240938cc203ec4c38267125a0f3432e898f01a623fc57c81d90bca15e4049808181020c7c37989eb0d25020634b84fb138901fe197827880fb096c0c58b9680d7135c1c5858d1479017e2d882db0f9e094c255814700de020202ec8a3054223da029c37506da052c3fa403380660d92025c2d5134900ce01986f68077032c5d88b2f006706841b283d70d2e12bc638839707a100be63789eb0c1a2d32013c00717ad0096454841b114d00861fb86e8800f1984003401b84ba1e92003c02f06a6001c2d785b1009216641a2802700ba00940b0865f016a006c49b804b120d006e02e8025000e16c41a285af0092009c32f80b5003616640b083530ae200cc2898020804b00ec0128353000e16bc2d88345129a24cc4a488bb11e214b40298aee80bb00ec0128353000e16bc2d883450cbe26ec4a68933129222ec47889470a5a014e1db89f70f2a1dbc149403b804a001c2cc894f1376197c01280070b32253c01383530b5e16c40248345016a08d400d4027804a001c2cc8027007631d44a7403b804e31d401380a1004a001c2d785b1068a253449988bb11e22274484852d04c60e8c5774027804a001c2d785990b6215c4029802702c224cc45d894f11e2227446b835f07ba0adc01f825b00be197c2be4027805e0d4c00385990076238447d865f046a009a01dc98d00a600940178353000e16bc2d885710a5a00ec49989491176227446b890906be0f7415b803f0d12276a01dc0530a5a26340178353000e16bc2cc85b10cbe017445988f511d600ec467405d800e16bc32f80530a5a263401783530b62017445f88b9117a224445a83b701721a24143405d800e16bc32f80530a5a26340178353036a017449b8935120e235444d80b90d120a7c608828c80bb197c029852d131a017444983a311b1017600385990b5e197c029852d131a00bc1a985b10ae2062c14f805d1142225c01dc689007626ec1f1405d836a00fc1d181d112161a0c36e865a80a7001c2d785990b620d1446f88c31276260c47c88a50cbe06a44ae402580a6001c2cc866100ba00bc1a985af068a0094035865f05ba2ce403e8b030d26263426a80e11676009c470849511a901ae01280530cc20174239802f000e16bc2cc85b1068a01ac06f807f131a096c52e8b0311aa13545b8407f868a001c2d885990b5e00bc029806b004a14b4239866106a6027c340805d0eea01fc3c784d509ae282c0a78938804b014c3308353068a054c012407f868a001c2d7802f00a616c4239866106a6027c34087a51982284c363807f0a160092029c00700a60172035c98300d624f203fc473071606f449b8b6311a901f63038641136601ce36c837480bb001c2d789b506a601f402e8073014200bc1a980070b3215c432f866101562ce435b807e815723b44948921120a098c2968b3b0a26313a03fc97912b614b41db8a9b03ca13543ee897a80e70d1453b406b91c223140a888a680bb19841a9843b003500864b588bf11ea25b449188db04b606d41528021184d014e1688327058e1a52017c353005e071a023c96d08ce253a017c66102c20d4c00385af0b6201242cc8571068a26ec01784af0cbe00cc05a846d003625ac49b88bf11b623d44b68493053e0f92017c9bb02c20d4c00385af0b3216c42b88345005e197c019c92112ba24d447988bd12be242c361802118ea2362017c6590caa11b449b88bf114223d41d1896c804f006c4dd801b04b6001c2cc805301560d4c2d785b10ae20d14017802709aa282c03f87690066316a013c345000e16642d78353004a096c00d8053005e02ac2d88571008e01740138683141602da017cb3b067e00ba023c25b008e22ec5ad894e808f096c0198b3b0a8100ce12d87510ed201cc31a806b00660a7c4e6878d05120a2c403893d0a220c3c24b81b1035a02ec1bd4027868a001c2d885990b5e0d4c012825b0036014c26a80470156017434180c303fe10b4092833f004e0a7c45c88bd14fe2312013cb2905fa096c00385af0b6201242cc878d0516009c5cc80af011a13ac16e80f1019f0da40b182830c99011e2eb85f100ba011c061c33f016f033c092405386a6001c2d785990b620d1452e8b030b7613542eb85f10c820cdc501829b05ba014a055c0250036001c2d785990b621ccc39c8783140e1dbc0558a5d1606316c26a85d700d611e4123838b127902ae01280070e661e0c53187390ede1cdc1428a41140e166412d801b06a616bc2d88571068a01fc5058b2918b618d426a82fd00e62ff40358ba900661fdc59f847915ea0a7c1bc818080ff2b5c023877480d722e445e8a671189009600d834511be0cf447c8345000e16644c185b111860a7c0da802505120cdc19f8071122100961a280070b32260c4bb835312d616bc49d87390ede1ea45c4401b8cbe006a010c7370f261c6c39987830a5a06d44fb818b06520f3c5dc401b86a6001c2d785990b620d1400d8161131a008449d8935120e24dc49e84c308da1a242968c108043006c0b08353000e16642d88345004224444ae896b13062fe439c876f0f5225da010c01b02c2001c2cc85b10042242c46c892111e6) (ReplayFast.packedGroup 6 0x1a24518895508ce09740b7818b0af200b43888a5a805b062c0b783cd000e28c44aa863913661f6c0748467062e246412e841105fa16fc341802d12ca1c44392826b0aa626cc22f8007062e246412e82fd146225542f88bd904e222b404684a7019e03d2016c153000e246434185790316158412e8955102618e4345849108ca2dfc059871115ea1d0407487810e4a1da43c78513005a152c5d58bd904e206cc3a285ed012208245c082e5028602fa016c153036a144c34084670af2096c14f818b00fa1e943ba871114261dbc3bc87190e661c945c680ab039e2174135826f005a08340908477028105d62d98c1c82df001c4ff852d0a5e26444cb80f38b3617c460e80f2822b2ea405d811481d325c40038972813302144b3809912ae03a408c40418a122c4200ec153003a1b94020416b862e2ca20b4c25302d1057e2d3815e82d30b6438f41679386149a0adc3270db228720a9c15311121abc43a415390ea059c44680070d662212084c58b0cd903ce31585f10ba2173c3248647042608cc211825501bb26cc594408181021bda023c0470d162ad2047c52d12b901764258813135d01462d38c1c808f011c3558a41060a32cc354892500a225dc03a8aab168623042d886610152017203ac17f031605a4460405199661aac35489250ffe20ec023873f14820c142d1866101f602a432f88f71272228c4ad886d067e02e4150864500a227c453a808f02de1ce40bf87010ede05a40ad8bf511821b4401f870702120372023c3650cba09cc0238b1514821a9c354807500f203cc5eb407588ce137c4bb87bf060a19f434785d7140e168c0a940478f7e19f4182868b02d6201c4a7884312da01d4023868f0bba17a42f581670e7e290433e830504ba2bd45fd85310a862d3c0f88bab0a8d05ae33e825d0a5a071c3ba41698f9e16c416d8253095e12ac15841678d5221d20b0c3771729050637086e30e0a1b3c20b841f028211fa0a9cc2308f105465e2852509910526110813300b104fe31785d103e6206209ec231129504de503877507b2173418880a6824b02341c1819482471a940038bc08237030c3c7411997aa217c3b440e5812a039208ac75b149e056a087c07912e225f44b188e511fe19dc01440f78cba0bca079c305044d03c62c08019152103be1db8ad481db14b41c58a1500350316062811881cf1aa447b40e18cc202a42d8809281bf017c1b240d78c92111431b40d5885a1182069c2290c9503461a6834f0019032e13182ad002502de3138a00816b167460e40a9895e2d72031c06301861cca053c90f014e001c15340a78d66245a02dc185013e2fea001c4670cf612ec25c8003020e016c1fe40a5875e11e2051c261012209ba04fc6530caa196423a40878cfe039a032c08700c9026e28a80bd170102664ba89810a12259a03cc011115501d63aa894e808b246c4818967119a0a64457402f8bee17bc65b402b821e0192013c43506de0db4098821f00b1004e2c589aa8023034c32e804500260044254896300f2250401e897112fa14244a9898f09ae2a6c4c383b70efe1dbc23380270b56057c3308cb711ca10940154027928200f44b8850912a6263c26b8a9b130e009c0178c62804f23244c7857b06b6254c4a0803d12e2135c1db877f0ed2281c54c8389070a115c3be876d0f261dcc284835d08ce2214423880f16d612e40ba811f01061b24368870d0eae01d401383fd027e04f42df824c80eb016c22a80750a5501e656e897c805f00ec2ff8118804f1dcc2338b6b097205d404186d110fe1d5c37a856b0c420ff2008ccb7004e32dc00989530cba00f44b88467131e004433a829b05be0b5c16e88c9013224b2008c65d002600f44b88681196e254c23380451282263c2b8865f12c6310c2898c1f0ed2281c3b98bc11416135454c81e309720e0c2d580c507e60042009c97d00260d5200ac0a309e6122a009ccb705ba005433088ff0026239412d84af008a250432e898f0cbe28c4535867512c600ec4ca82f312e215c423685e6802b12bc02289410cba263c00a857b1966267403c8971005e197c5188963132a012e1db846d0a6a0792017c01500262394330865d00961ccc520802e809724b447f88c9053e263c0da825b184d00be659899d0026239433088ff002a232414f825b095e1234046826d04de30640c58917005e261a00ac66111fe004c47284af008a250432e898f091220c400a89870cbe32dc4b183b700f209644b8846d0d02203200ac5ab03f6321c2ac4013895e029424680450cc2024c00980a505ae12bc42a8c17009606640328395049e0162009c4af0026005404d87df18160674218819e8127029416b8049014e024c32f80b50742305c054827a812703dc16b84af157e052404d842101a101165eb8045012625c432e803d01f6261c05b88e5131e12c41e680d3013e0764061c25b0a5a0a7c2bc8b74813f011404989710cba00f405b88e504b603ec4c383cd131e034c399878f03b206d414f8579013d02de16e81fd014a0c8c13c40ab836a0a7c2bc8bec812719744c7804505ba10144c3852d012612c433a85710cc223fc06983cd03b20a7c0da825b0cbe258c340846d0eea1ccc3c7809f85121a7c6284093808a0b744728405196e0acc3094045995a2e3c4ce892d079a19744c780d30922011447280931976)))) (q (q (ReplayFast.packedGroup 6 0x945c6895b12b200145b1806511b1011e32e804715ae28c4586894e808f197c0068b390cba00e462d8cb50b52109201ccc9309f227ac4d9860d0d29009600380790cbe011c64984d5004a009e359895a804b11cc00380790f92115c32f800d1672197401281ff00aa015c01c86b30c690096003807901ce1974514860b005e183409a81310256009c16d82dd0049009e0be802f08e6115c3af865f001a2ce4330802706ea095c12481570b560d642b68155081a125c23c83ad07060e042ae819300ed019616889f3146a062451440478cba2e9c2968334800b023c4af4003940e28cc3b9851309be011c1838519022a025c002812d0eb21c240014063821602da01ec583007901264c38007131500ae01588cc807b0edc0da80b9055629e460a87710cae30ba019c52d0186207a015c967128a22bc0d488e8802b1d1c628400d8cba00f40158081196e048c02f803f006612bc16e80a9108200540248c1b0de204fc044800d0912058c07c8bb318d900fe46686a9118100ce32e865f007a00ac0408cb70246017c073866100661aa44ad8979148a228c05c82ab007e24e407d84ab0c3225dc168806311b900fe07382ab0cbe256c05c865d12f200f40158081196e048c02f8583076e00fc0d484c111ba1bf43a7839f05a2036c1e980f3024900ce091865f0cba00f40158081196e039c4c98967195222bc0da80b9055600cc4a2858301de06a43b688e90f260e7c079850e8067039c32e803d005602044c981b5196e03ec25580651316018c474402b8cbe197401e80e7006632dc09180ab0f9e00ac4c98ca919a626644668535036a024c08880fb00ca262c474857901863022088c993128a160c08840938cba264c07387cf119a06d433080a9108215c42d180930ace262c08d88e8805700cc32e865f196e048c05587cf007a039c33086a912b625e44608a45029e1e3c3cb873b00561a8408988a3015221042d18cc301c2030c46e411381720aac147402b829e1e4c3e5865d00561aa44bd852912f200cc65b803d18da048c12884ef03ba00ec07386a3010e0cdc0538b9f02260c4c619414f8d5219740198cb7024602ac3e788c112f200f43308295029e15e449c80fb12ed02ae019865d005632dc01e8c6d02460944277866f0ce612bc255852702fa014a015c03300561a9202ec15300b900860a980ab0041031e0558153018d0536055815316bd00d60a9803481b3054c06c40bf82a602fa005c0ab02a6002a0a4c0ab02a6060a0a3c0ab02a612fa0a1c0ab045d0506055879e8267054c0558b54800b02ac002412d81561b4a094c15301561dea090c0ab0da1042e05586c881eb02ac0a989ac81d302ac0a986f481bf054c36740b782a61b9a03ac15310fd00c60558153146d00ae32e803d006212242458ca30056022433a82d105ba2f0a015c65d007a00c4244848b097a0b8c6518383005600cc33085d70c1e05943e7822315d22f0c65f88410d5232c4074807512ed00c601580330cbe197401e866f0ce612ac65b80f5091e00c457184cd09a21484292814d02b22ef431b836f0c8e04cc112822c8063197c32e803d006600ac33784ab196e03d424784af0ce61984576810b178600c406f8113062202dc006837504a201641ff845b086d037e32f865d007a00cc015866f095632dc07a848f14e227745de80170c8d00c632f865d007a12bc019802b0cde12ac65b80f5091e2f0c339803100ae2892018c5d70cbe197401e84af006600ac33784ab196e03d42478bc30cc219cc576810b01be0ba40738059085200c42648a390a0e05fc07481119326259c4a28cd3133222bc05c830c81d30ba456b8cc301d20a5207acbe102a22f14264844305862c94323821f0c2900ae019865d007a198407d8cb70246168c05480f50ce600ac2478ca307422bb40858605102a016410d8526821704a4088810b163e0dd411b8358805703d43398033196e168c32f865d007a048c05484850ab207ec2ae86030c0a00ac0a48501025a2f7c57182cf06dd03d60198cb70b46197401e812301521224245867519460b445e140658d720b4430c402b8cba00f4636802b00ca134465184290e45019632f865d007a31b40b2866f0ce6107407a85b7091e0a74032815110a2132207ac3a10aae2eba015c65d007a0dcc0cb80f50826328c1cc802b02b903d6625855881bf16c43e780df05b6094c054814700860b2a073c66101ce240c00388ff0d6623da073c66101cd017e02f87cf05b6094c31784ab028d03ce2d1860502b903a6532854a819f2f7448c40b786920bd4119836a81671abc47b40ab8156212c357883a815720ec3598847000e1aa4427402d8be2001c4f988e7016602dc055802d0d2902de2f886950c5617c42e789d9136502ce2f889f3000e262434989fb03c226cc2d382968157001c2f889430d2a001c51889550716264429685f113e6239c31c831712321f6c12e80e908ce1a2405980ab04a61c444658781155902ce4d9842d141502ae0a98007062e246431c89b30fb603a43448a3112aa119c2f889f311ce097420882fd132215dc1c5852d0b7e204c425864d0c2e2bd4388865b0f1e1e043a180b70aca159c2a683b102da06345a781f7177e0b9a016c9b30be2001c22f8593131202ac4c8802d119616cc59540ab8c5603ca016c007062e246431c87db01d2) (q (ReplayFast.packedGroup 6 0x185c3118625016a0284003818b019a0c0c4fe8baa819b037c05b80f502821c4c32d87410e762e1c17540058f921f1c5c1873f04ca042c1728303016d00060418093067e19fc2978099000207b40c280cd08ce001407380b50151039e04980a1000e06b42f18b36800b185c11486a302721f243e387290e7e2eac00282ea819b0cfc32d8abd0dda02a430b81ad016a0282063c5d7019900562eb80970a7e02ac04780f301ee011c00180e7019a024c33f852f010e1f1c132873f0f922e0c5528729067e2af43e685e10bbe02640418447014203e40a0801f016e0c0c5d5886d044e0b942a280ff010207ac00a8a4d0356031c046816901d503e629781ed030a06dc37640e78a7e02ac04b852f0bc203cc2eb85df01ee000c023867f019a020c073801b157a284c3b78667013a026404483bb0fee04ca073c46501cd003633f846709ae1c4c55e877706820d0c00684b881ef097404180cd93e602a2057c0af019a2e7404440f38a7e023c055808501df26ec05440eb8106024c0628c4481d3199402340e78cce0222071c7730e7e136c08084e4811f025c04785d900fd00be342802e81c312dc27f405f89ee017a065c4f500bd00863428020808b1a1c065402f88ce011200fc01f005d00de2d080368047008c0a640cf89ae273a064c2d30141000e00186c08033000c00c402580060092062c0030551001e00180068187000c65540bd8006033a02ec00300b902ee0018bca815b000c2fa40ab8006100a054c0030721029e00181f88143000c465409d800625fa04cc0031025025e00189968127000c480408f8006266a046c003128502260018964810b000c4aa40838006239a040c003115901fe001898880f3000c55a405380a61a6a03bc3b708da1bea010c5cb00421722034c17b0a1900ce01981ee80cb029c48c403f807e0fea031c695104e26ca02fc96900061abc4b94057864e2ca202ac34900d1012612982cd06d900664aa84670031011e0018990808b0fd426e84b880870b64593404191c60254454403f82421d5a01ec8d5012a226a01dc083023e041a01cc46701c900ce39080f4805f024404b8062805704d403f402183d607a40104029937a1a6c4f5825100a5009e001899e804b265c47182a311f9003626d8020800f2cf44658c971201001639380b68007001435280050cbe2014006800518ca197c59c80e70cba001c133825b004a000c4c98981004e00bc45780290b7a010c0158041035602b465b402f930212bc258808512ae16f43598119163a02644ce83830a6a0ccc4cc4027800a000c0128007001a197c073865d004e251401488af108232da014c005130219744c9846d01ce096c0068c6500521da45038b6312ae03ec15e898a804f264c236826718ca2ce41e683b7101a262c017802b05b6009a017c2dd004f140c65b4003800e00140738003004e00bc01c8cb70d521f3c45188c1108202a449c85a3076e00ca01cc4af0d52228a019c03312ed00be00380e7054202e40138003004a11b412d80050cbe003459c86610cba32dc35484990ed21dc4251873b12f60a3402f8a44804f197415a4003800e0094073800d000a319432f865d004e0ad4236825b16720ee43548b150c6a24e43b48775094614e40014027801a00140428007004a11b407382670cbe2ce401388410d5204f2012c00d0049001e0068007004b25a400286a912e9001e0038005004a32da013c005196d009601285af05a211b4002865d005e0bc420e8573004e31fc02c837d013a0e4c5e88ca719a500be0068005004a0b4430c84ab010a210431c846d18ca197c59c80e70cba00e44c98981115e255c024802f005100e60068005010a0b44632865f1672039c32e86a9162a25e44518977171a00be29681370ed1009e006800505a218642558085108216bc632865f1672198410282f1083a15cc63f805906fa04bc04e808d024e0dbc1c9833717a21a8c07187c9008a1d7c35485fa804b0b44236800d000a319432f8b390cc2197401286a913262514533876d08ae1e4c3e480270b0a1a8c4c583370c36168c18882f70cea0df41b780eb15d9009e32f800d1672197400280250d52264c4a28a670eda1e4c16880e70c2e334c013803f0b0606d401e850f115e168c199802f01c219d44d48c570c8d009e32e80051326197c2de800d00be081404c4025800a197c0068b3901ce198432e898112f224e41db80250eda1dc43c9873b004e1a7c29486290c4e00e402f8205010a2c5454d8976807325e41db87ff007e29144fb86570a7214dc14880bd0176048407440278cba25e4002865f0cc213a4102803f148a2e8a012c93912f203bc31a80e11145001e1a8800581ce001c002825b04c6029c0508cc8800b001c006800500761a044b880251462009a012c007001a001434089711676028446d865d12da00ec0738027004a2974581804702ae175c4b58277117d009e35a8922800b00140914011825a1c22002c0070cbe00343308025000a0324008810f004e043c23686b312d1004601c8a31000e2942002c007004a001407b8a310cbe198432e80570f4a1dbc02a801105dd015e0068007004a001407b8a31008e197402a80070d16263c296804880ab18745d34047884a16ac062402581ce0cdc19f8071014d001632f800d1672039c32e8abd0d461f243af8457008e) (ReplayFast.packedGroup 6 0x23406185b3104e26cc2b18375066e0d1c0688abd00ca111412e89bd0ff2020a004c0930106001c33f8089010202e412d8085012a11943ba865b185203143b4872f004a0cfc0b8800904da081c01940178152029c129803d003a18042d381e1165601040268663002d01063008166807b056c054401d814e02a44dd803d161602a4053801d0086013401e86630cce010201fc4630d5e00fa020c0a90072001201ec663007a007405480a7008601340008097013a0104023404d8cce039a020c08500fe02a40538043011a02b42bb88390f12284c0678004807b029c331801d009a00f4054802d00822c2a026c0a900860012020c667007100fe4bb846711ba25e449c892f121e14b407688010dde09a404540398d021abc4bb88dd12f224e447b852d009d00760538663007200f400b86090152094c2d988271366007402c8696802f02a412985b3104e26cc0ba80d70d36005c1218586803b029c01c803d0b660f3401f8b0b0cc6029c33384670d022b5c0e68007008201bc00e8977114a0cf403a401d8aea25e447d801d114d010600384670d022b5c054866d0f6a1e0c3ba833d131a030462e826100f500fe0538039007a199c026403d8152094c2d9882701b900e633180b1007200f43338b0b18ba03cc3318463000e19b43da8783140e2b5c05480a7000a175c03d8041019a19fc132403d95ae026403f8083011a02140568001012e020402380030aee20e4072867f012a2a243c0878908d611a41da89ed0f32284c42485cb0b9212040b98415007d00e60588663007a2b5c03f8083011a02140008081008e15dc01c40b18152029c2f880050cc6029c054802d007b199c5858463000e19b43da8a070d02119c0588775067a00f446e80cf11a902c661f80df0a5a034a026c083010a02ec049809d01021a0412d8074803b025412d87a50cb6013450987010e5e138c273847d038606340a4801d0162036a079c6af12ed00f634080070166119c12d804f007a1282075c0050c1226f402c87c280ab02a418b805506e1038e054862b0be202d2069c977129a034c45240df92f2253c45380d389ae1ee2020c985127e010433c40cd91f2233c44a88ef012a19e2065c5c50b8e051c18082e480e30d1c03840c988ce2c62009c46d0025031641485ca8023281c0628ba9002101a663b831d15a626f4521812b00d103162338a070ee611ec01d8b6a816f31dc5308058810f062c34284670a5e19b400987b504be09843c18a070aa21534043802280ef119c5038a410ee62bd423e8aab005e0c0403b40ab8cda1b5c3da84d514822fc434d408788ce13843f5407b8bae26f42a58549023a0522037cc5511bd0116233804480db007c13740518112024c12d86fa804f25dc2c48938804b05146204021810a119c34285bf000202643778713157a1e743bb83430b9600842708030802b024c03280bd15cd001e0698007002a0312003c007018a029c06980ab01ce037c03680c5000e02ac06980a70196009c016802500a21a14064808304b6033406f806d0186031400380ab01a6029c0658027005a00940288685011211b4064808304b602d4047861715ce0192028c027005a094c05d85350b4e01440238ac1016e111403d84ca80db037c06280a700da00b403c406d8cc601b403780cb014e031406f802700ca001c12980d301560a6c043837506da058c06a408781be02740628027004a011c00180010192026406982fd000a0cfc29a867f0a16021c3e3873f0f36038c4368103004103561b0856d06b21a6c06a820a80df037c05380c5000e094c14d80cb1406009a036c007018a029c06980e7015500de01b806d00dd039e03d817481bf03241518c5c81a7031400380ab014e01e4021c2530085033600680468157032415780ab0105032647b86af012501ee0b485b304a6090403d8631006d01be2d9825300de1174069807a816f094c59580438c0e26f44d98042815f0ae406440778a7601da055c2a1010101de29e801e80eb135c233804c801b030c046807701110006000807f001a175c0538079003316440ed400d8152175c000807f0156033400680190bae005200cc097008e14d400180850cfe0274233850b09ae006455e8769014e01e4054815f04a6169c05b808301ae0194026833f0102024c057886a801b02a40068065012e011c29a8003019a021405585d700f202dc0024015800a01e2006c097013a02ac0668085008e000c050800d0bae005403c400d8a6a19fc04c84670a16135c389865b157a00343bb83430682083c1048b6b097204141fc83f700ea1bb402e40cd80be01e2019c22b0065017e05489bb014d016602f8058815702ac05440cb8d1601e2055c0790bae2c0c07b80648003175c29f80ab00020194063cb0301510166065805880d30be40c780688183094c2dc80d6816f19fc04e850b08ce135c55e8713066e02a43bb831701fa2daa047c317016a320c34d863101a9000629f80ab0bae000404e850b002b001405440018bae025c29f80ab011e03cc07b80150cca0002002c6950d26032c4d940018ac219fc2f085df0a5e02642eb8093067e031c0418001000a07ac2e18abd0d4611ac232814302821f243e386f90e2a02dc39487350e7e0c0c5be886d044e0a7c07f81bb01820a42002c0010106024c19f867f0a5e026405480050d46))) (q (ReplayFast.packedGroup 5 0x29c00482bf001a02a405b8a3513e600ac21a80e0801b02a41938061166a00a2004c0a7015226ec05380090c02006400e809d014e0024019808509ae199c044846d01061804063806504ba005c04b8b2f008e14d40068cc10b4a308a001c047000614d4010401d814e002433386af002e18040638033000a23044ad88dd125e25ec15c846d003703c400c8978802f02a400289fb18920a5c4d940098cce0022009c6af121e097405786af0d0625dc460894b0b16062c08487b50f06281c520809f17f61dd41378b7716fa028c2988023014a007a004c0a900e200f400b8009000a1abc5978977118225ec4ad88dd125e0ae40094017801202a405389bb0be205ac007c6af121e237412e8005015e1abc34189771182256c086894b0b16062c08480ab0f6a05841c68a4117f62ddc03640098152029c01680830176199c054800900e20192004c03d011211b404e850b014e02a401680970cfe0a0412e8af51456006c3b4875b0ef226ec04280210012135c03a8b9d0c4a188c048854f020602fa004c08908da02745b08084800b02a405380050c02169c595825300c60102002c009002e0014357895a800b029c004803d01e61a0400780a908da007429789bb0d5e252c00288f7014e00dc46e825b12ee001c00480a90eea12843da89d70cda010c16c8025004d00de0548253064e0b3450e80490ff2280c0a589bd004a0352007c009001e029c0718036801f02a405389bb01c617c402b80050012094c00b803d0192003c58786c5007216cc413844501c204c402a400f8d02001c4c6800f01e500f601980a6804b02a412985b3104e039c4d98052800b029c0128009000a00de3578978804b02a416282530b3a00da002c009002e00140538033003a00f42b880250d5e012c4ad403d814e02a41628253006f02a401b89b30c0e045c349403780e602a2019c0eb015100160538037015217c40198004806f02a41628317068e158a019c6810012029c33280a900ae017c01983cd0d5e00fc4a540338d02002405385f10cca02a402b805f058a094c0128445165603441b689b308be00fc49940258b661abc49c401d8d5e25ea004c0a9014e00b403f80bb00be007401280470126005c044808508ca029c054802d012e026404e80c30012185c05a804300ce02040418a7b01b1002600b80c3004a011c044808508ca029c054802d012e19fc000801500d200240218037011d009600b8089010a119405380a9005a025c33f80010ac2187c545808d018616cc00a80c100d2010c004401d80be021405380a9005a02ec03f80e901520b1400b808908ca029c01680970cfe0004129861f1516) (q (ReplayFast.packedGroup 4 0x2c0d68176800f02a40538001027602a40048001014e000c02b8033000a0b4c05980f30d5e252c4bd8045121d000e054805700d1000602f800d0152003c0068001010a020c004809304b6027404c8007012e19fc0088065067e029c300803309ae119c2858003178e2b040bf8383198211e403b853b0a7a1d6c3e3873d0e96032c35140038006025a008c001014e18040634001801a02a4000800f805a029a000c00d00fe021404180090126027400280a10132001c04b80bb014e00040328033067e19fc12d84d708ce142c66087a50e2609d40948a13035a0c0c1808ba900450006006800900fe025c05d8001013a00cc1718093010a020c00280a1088e011c33f825b09ae119c285806b19821e941c38a130ede1de423d84b909760fdc331808900a214441de803b0e161d32006c0a9014e26ec35780a7001a005c30080c7001226340198007000a23044a5897b08ce006a006c0a7015226ec05380330d5e00340538009000e00144bb87ff1182256c47b868111ba252c2c581090316021c12d87b50f6611d44bd8a4100b6293c2988c030be2026c17e800f0d36144c17184d5002100363578b731296119c46e800911ee096c4bb80051182062c2c586810ffe001c054835b0d1614b4388807d00261e0439282e30a9a0e3401a40098152) (ReplayFast.packedGroup 2 0xf2029c07780a7000602a409d80008007001c054800f000e02ec04b807f014e19fc0038085013a001405080090126026400080330006135c233850b017a019400a87130dde18943118777005e136c01884b909760fe4082810300ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h58 h63 h64 h112 h123 h127
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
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
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3924 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1053 u69 69),Z1884,Z2790⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4005,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1322,(R (R Z2143 u44 44) u58 58),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z590,Z4074,Z590,Z590⟩,Z1486,(R Z2378 u112 112),Z3437⟩,⟨⟨Z847,(R Z4145 u112 112),Z847,Z847⟩,(R (R Z1687 u105 105) u113 113),Z2656,Z3775⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3946,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1100 70),(R u6 Z1925 6),Z2819⟩,⟨⟨Z459,Z4023,Z459,Z459⟩,Z1378,Z2252,(R u64 (R u63 Z3221 63) 64)⟩,⟨⟨(R u6 Z650 6),Z4092,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1517,(R (R Z2431 u112 112) u127 127),Z3519⟩,⟨Z892,Z1736,Z2683,Z3823⟩⟩,⟨⟨⟨Z163,Z3966,Z163,Z163⟩,(R u71 Z1155 71),(R u71 Z1988 71),Z2898⟩,⟨⟨Z496,(R Z4040 u112 112),Z496,Z496⟩,Z1404,Z2304,(R u64 Z3281 64)⟩,⟨⟨(R u7 Z701 7),Z4109,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u63 Z1549 63),Z2547,Z3593⟩,⟨Z928,Z1774,Z2702,Z3875⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3987,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u57 Z1226 57),(R Z2059 u112 112),(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z554,Z4057,Z554,Z554⟩,Z1422,Z2336,Z3351⟩,⟨⟨Z768,Z4127,Z768,Z768⟩,Z1616,Z2594,Z3712⟩,⟨Z1001,Z1839,Z2760,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3928,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1067 6),(R Z1900 u69 69),Z2794⟩,⟨⟨(R u65 Z405 65),Z4009,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1344 u59 59),(R (R Z2164 u105 105) u122 122),(R u57 Z3124 57)⟩,⟨⟨(R Z602 u5 5),Z4079,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1493,Z2383,Z3446⟩,⟨⟨Z858,Z4150,Z858,Z858⟩,Z1704,Z2661,Z3782⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3951,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1120 7),(R u70 Z1941 70),(R u63 Z2824 63)⟩,⟨⟨Z468,Z4027,Z468,Z468⟩,Z1382,Z2259,(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨(R u70 Z667 70),Z4096,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1522,Z2450,Z3566⟩,⟨Z897,Z1744,Z2687,Z3837⟩⟩,⟨⟨⟨Z189,Z3972,Z189,Z189⟩,Z1194,(R u71 Z2000 71),(R Z2907 u128 128)⟩,⟨⟨Z506,Z4044,Z506,Z506⟩,Z1408,(R (R Z2323 u105 105) u125 125),Z3317⟩,⟨⟨(R u71 Z717 71),Z4114,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1562,(R Z2562 u58 58),Z3613⟩,⟨Z949,Z1786,Z2721,Z3883⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3991,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1283,(R u57 Z2072 57),(R (R u123 Z3050 123) u127 127)⟩,⟨⟨Z565,Z4061,Z565,Z565⟩,Z1453,Z2346,Z3373⟩,⟨⟨(R Z789 u112 112),(R Z4132 u112 112),(R Z789 u112 112),(R Z789 u112 112)⟩,Z1627,(R Z2618 u59 59),Z3718⟩,⟨Z1013,Z1847,Z2770,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3932,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1077 6),Z1905,Z2801⟩,⟨⟨Z431,Z4015,Z431,Z431⟩,(R Z1348 u59 59),Z2170,Z3204⟩,⟨⟨Z616,Z4083,Z616,Z616⟩,Z1508,Z2389,Z3483⟩,⟨⟨Z873,Z4155,Z873,Z873⟩,Z1721,Z2674,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3956,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1130 7),(R u70 Z1949 70),Z2838⟩,⟨⟨Z477,Z4032,Z477,Z477⟩,Z1386,Z2269,(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨(R u70 Z674 70),Z4100,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1528,(R u57 Z2496 57),Z3572⟩,⟨Z903,Z1749,Z2691,Z3854⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3976,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1204,Z2005,(R Z2911 u128 128)⟩,⟨⟨Z526,Z4049,Z526,Z526⟩,Z1414,(R (R Z2327 u105 105) u125 125),Z3321⟩,⟨⟨(R u71 Z726 71),Z4118,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1582 u127 127),(R Z2567 u58 58),Z3653⟩,⟨Z975,(R Z1820 u44 44),(R (R Z2748 u113 113) u125 125),Z3900⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3996,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1294 u58 58),(R u57 Z2080 57),(R u123 Z3087 123)⟩,⟨⟨Z574,Z4066,Z574,Z574⟩,Z1462,Z2361,Z3382⟩,⟨⟨(R u1 Z802 1),Z4136,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1637 u128 128),Z2647,Z3724⟩,⟨(R Z1027 u5 5),Z1851,Z2781,Z3916⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3936,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1093 70),(R u6 Z1918 6),Z2807⟩,⟨⟨Z450,Z4019,Z450,Z450⟩,(R Z1369 u89 89),(R (R Z2193 u44 44) u59 59),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R Z628 u69 69),Z4087,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1512,(R u63 Z2401 63),Z3509⟩,⟨⟨Z882,Z4160,Z882,Z882⟩,Z1727,Z2678,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3962,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1146 71),(R u7 Z1973 7),Z2859⟩,⟨⟨Z484,Z4036,Z484,Z484⟩,Z1390,Z2297,(R u64 Z3275 64)⟩,⟨⟨Z686,(R Z4105 u112 112),Z686,Z686⟩,Z1535,(R u57 Z2503 57),Z3578⟩,⟨Z916,Z1760,Z2695,Z3863⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3982,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1214,Z2038,(R u57 Z2928 57)⟩,⟨⟨(R Z550 u44 44),Z4053,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1418,Z2332,Z3335⟩,⟨⟨(R u71 Z732 71),Z4123,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1586 u127 127),(R (R Z2588 u113 113) u122 122),Z3670⟩,⟨Z990,Z1828,Z2754,Z3904⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4001,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1318 u89 89) u122 122),(R (R Z2138 u44 44) u58 58),(R u57 Z3110 57)⟩,⟨⟨Z578,Z4070,Z578,Z578⟩,(R (R Z1479 u89 89) u125 125),Z2372,Z3424⟩,⟨⟨(R u65 Z821 65),(R Z4141 u112 112),(R u65 Z821 65),(R u65 Z821 65)⟩,(R u1 Z1650 1),Z2651,Z3739⟩,⟨Z1041,Z1869,Z2785,Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3925,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1054 u69 69),Z1886,Z2791⟩,⟨⟨(R u1 Z373 1),Z4006,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1325,Z2154,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z596,Z4075,Z596,Z596⟩,Z1487,(R Z2379 u112 112),Z3439⟩,⟨⟨Z849,Z4147,Z849,Z849⟩,Z1693,Z2657,Z3776⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3948,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1102 70),(R u70 Z1935 70),(R u63 Z2820 63)⟩,⟨⟨Z460,(R Z4024 u112 112),Z460,Z460⟩,Z1379,Z2253,(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨(R u6 Z651 6),Z4093,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1518,(R (R Z2432 u112 112) u127 127),Z3545⟩,⟨Z894,Z1741,Z2684,Z3830⟩⟩,⟨⟨⟨Z164,Z3967,Z164,Z164⟩,(R u71 Z1156 71),(R u71 Z1993 71),Z2901⟩,⟨⟨Z501,Z4041,Z501,Z501⟩,Z1405,Z2306,(R u64 Z3282 64)⟩,⟨⟨(R u7 Z703 7),Z4110,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u63 Z1550 63),Z2548,Z3596⟩,⟨Z929,Z1775,Z2704,Z3880⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3988,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 Z1229 57),(R Z2061 u112 112),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z556,Z4058,Z556,Z556⟩,Z1428,Z2340,Z3352⟩,⟨⟨Z771,Z4128,Z771,Z771⟩,Z1618,Z2606,Z3713⟩,⟨Z1002,Z1841,Z2764,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3929,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1071 6),(R Z1901 u69 69),Z2796⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4010,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1345 u59 59),(R (R Z2166 u105 105) u122 122),Z3158⟩,⟨⟨Z610,Z4080,Z610,Z610⟩,Z1499,(R u63 Z2385 63),Z3449⟩,⟨⟨Z860,Z4151,Z860,Z860⟩,Z1707,Z2662,Z3783⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3953,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1124 7),(R u70 Z1944 70),Z2833⟩,⟨⟨Z469,Z4028,Z469,Z469⟩,Z1383,Z2263,(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨(R u70 Z668 70),Z4097,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1523,(R Z2457 u44 44),Z3568⟩,⟨Z898,Z1745,Z2688,Z3839⟩⟩,⟨⟨⟨Z190,Z3973,Z190,Z190⟩,Z1198,(R u71 Z2002 71),Z2908⟩,⟨⟨Z507,Z4045,Z507,Z507⟩,Z1411,(R Z2324 u105 105),Z3318⟩,⟨⟨(R u71 Z720 71),(R Z4115 u112 112),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1563,(R Z2563 u58 58),Z3620⟩,⟨Z950,Z1798,Z2722,Z3884⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3992,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1291 u58 58),(R u57 Z2074 57),Z3052⟩,⟨⟨Z566,Z4063,Z566,Z566⟩,Z1454,Z2348,Z3375⟩,⟨⟨(R Z791 u112 112),Z4133,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1634,(R Z2619 u59 59),Z3719⟩,⟨Z1019,Z1848,Z2771,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3933,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1086 70),(R u6 Z1912 6),Z2802⟩,⟨⟨Z433,Z4016,Z433,Z433⟩,Z1365,Z2181,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z622,Z4084,Z622,Z622⟩,Z1509,(R u63 Z2394 63),Z3486⟩,⟨⟨Z875,Z4156,Z875,Z875⟩,Z1722,Z2675,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3958,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1139 71),(R u70 Z1950 70),Z2839⟩,⟨⟨Z478,Z4033,Z478,Z478⟩,Z1387,(R Z2271 u112 112),(R u64 (R u63 Z3272 63) 64)⟩,⟨⟨(R u70 Z676 70),Z4102,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1532,(R u57 Z2497 57),Z3574⟩,⟨Z905,Z1751,Z2692,Z3858⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3979,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1207,Z2011,(R u57 Z2924 57)⟩,⟨⟨Z527,Z4050,Z527,Z527⟩,Z1415,(R (R Z2328 u105 105) u125 125),Z3323⟩,⟨⟨(R u71 Z727 71),Z4119,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1583 u127 127),Z2579,Z3656⟩,⟨Z977,(R Z1823 u44 44),(R (R Z2751 u113 113) u125 125),Z3901⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3998,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1295 u58 58),Z2117,(R u123 Z3088 123)⟩,⟨⟨Z575,Z4067,Z575,Z575⟩,Z1468,Z2362,Z3384⟩,⟨⟨(R u1 Z804 1),Z4137,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1638 u128 128),Z2648,Z3733⟩,⟨Z1034,Z1852,Z2782,Z3917⟩⟩⟩,⟨⟨⟨⟨Z35,Z3942,Z35,Z35⟩,(R u70 Z1095 70),(R u6 Z1920 6),(R u63 Z2808 63)⟩,⟨⟨Z451,Z4020,Z451,Z451⟩,Z1375,(R (R Z2194 u44 44) u59 59),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R Z630 u69 69),Z4088,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1513,Z2419,Z3512⟩,⟨⟨Z884,Z4162,Z884,Z884⟩,Z1730,Z2679,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3963 u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1150 71),(R u7 Z1974 7),(R u64 Z2861 64)⟩,⟨⟨Z490,Z4037,Z490,Z490⟩,Z1391,Z2299,(R u64 Z3276 64)⟩,⟨⟨(R u7 Z688 7),Z4106,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u63 Z1538 63),(R u57 Z2505 57),Z3579⟩,⟨Z921,Z1763,Z2696,Z3866⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3983,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u57 Z1220 57),Z2040,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z551 u44 44),Z4054,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1419,Z2333,Z3337⟩,⟨⟨Z758,(R Z4124 u112 112),Z758,Z758⟩,Z1587,(R (R Z2589 u113 113) u122 122),Z3707⟩,⟨Z998,Z1836,Z2755,Z3905⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4002,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1319 u89 89) u122 122),(R (R Z2140 u44 44) u58 58),(R u57 Z3111 57)⟩,⟨⟨Z579,Z4071,Z579,Z579⟩,(R (R Z1480 u89 89) u125 125),Z2374,Z3427⟩,⟨⟨(R u65 Z824 65),(R Z4142 u112 112),(R u65 Z824 65),(R u65 Z824 65)⟩,(R u1 Z1659 1),Z2653,Z3749⟩,⟨Z1045,(R Z1874 u5 5),Z2786,Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3926,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1056 u69 69),Z1892,Z2792⟩,⟨⟨(R u65 Z396 65),Z4007,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1328,Z2158,(R u57 Z3122 57)⟩,⟨⟨Z599,Z4077,Z599,Z599⟩,Z1488,(R Z2381 u112 112),Z3441⟩,⟨⟨Z854,Z4148,Z854,Z854⟩,Z1695,Z2659,Z3778⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3949,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1103 70),(R u70 Z1938 70),(R u63 Z2821 63)⟩,⟨⟨Z463,Z4025,Z463,Z463⟩,Z1380,Z2257,(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨(R u70 Z661 70),(R Z4094 u112 112),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1519,(R (R Z2433 u112 112) u127 127),Z3563⟩,⟨Z895,Z1742,Z2685,Z3833⟩⟩,⟨⟨⟨Z187,Z3968,Z187,Z187⟩,Z1174,(R u71 Z1994 71),Z2904⟩,⟨⟨Z503,Z4042,Z503,Z503⟩,Z1406,Z2311,(R u64 Z3283 64)⟩,⟨⟨(R u7 Z706 7),Z4111,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u63 Z1553 63),Z2554,Z3598⟩,⟨Z931,Z1777,Z2712,Z3881⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3989,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u57 Z1232 57),(R u57 Z2067 57),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z557,Z4059,Z557,Z557⟩,Z1450,Z2341,Z3353⟩,⟨⟨Z777,Z4129,Z777,Z777⟩,Z1621,(R Z2615 u59 59),Z3715⟩,⟨Z1003,Z1843,Z2765,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3930,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1073 6),(R Z1902 u69 69),Z2797⟩,⟨⟨Z421,Z4011,Z421,Z421⟩,(R Z1346 u59 59),(R (R Z2167 u105 105) u122 122),(R u64 Z3172 64)⟩,⟨⟨Z612,Z4081,Z612,Z612⟩,Z1500,Z2387,Z3469⟩,⟨⟨Z863,Z4153,Z863,Z863⟩,Z1710,Z2663,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3954,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1127 7),(R u70 Z1946 70),Z2835⟩,⟨⟨Z472,Z4029,Z472,Z472⟩,Z1384,Z2264,(R u64 (R u63 Z3269 63) 64)⟩,⟨⟨(R u70 Z670 70),Z4098,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1525,(R u57 Z2490 57),Z3569⟩,⟨Z900,Z1746,Z2689,Z3840⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3974,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1200,(R u71 Z2003 71),(R Z2909 u128 128)⟩,⟨⟨Z510,Z4046,Z510,Z510⟩,Z1412,(R (R Z2325 u105 105) u125 125),Z3319⟩,⟨⟨(R u71 Z721 71),Z4116,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1565,(R Z2565 u58 58),Z3651⟩,⟨Z951,Z1799,Z2736,Z3886⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3994,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1292 u58 58),(R u57 Z2076 57),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z567,Z4064,Z567,Z567⟩,Z1456,Z2353,Z3376⟩,⟨⟨(R u1 Z795 1),Z4134,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1635 u128 128),(R u123 Z2625 123),Z3721⟩,⟨Z1022,Z1849,Z2777,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3934,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1089 70),(R u6 Z1914 6),Z2804⟩,⟨⟨Z437,Z4017,Z437,Z437⟩,(R u123 Z1366 123),Z2183,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z625,Z4085,Z625,Z625⟩,Z1510,Z2395,Z3500⟩,⟨⟨Z876,Z4158,Z876,Z876⟩,Z1724,Z2676,Z3791⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3959,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1142 71),(R u70 Z1951 70),(R Z2857 u127 127)⟩,⟨⟨Z480,Z4034,Z480,Z480⟩,Z1388,(R Z2274 u112 112),(R u64 (R u63 Z3273 63) 64)⟩,⟨⟨(R u70 Z677 70),Z4103,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1533,(R u57 Z2499 57),Z3575⟩,⟨Z907,Z1752,Z2693,Z3859⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3980,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1210,Z2016,(R u57 Z2926 57)⟩,⟨⟨Z529,Z4051,Z529,Z529⟩,Z1416,Z2329,Z3327⟩,⟨⟨(R u71 Z729 71),Z4120,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1584 u127 127),Z2583,Z3658⟩,⟨Z978,(R Z1824 u44 44),(R (R Z2752 u113 113) u125 125),Z3902⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3999 u112 112),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1312,Z2126,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z576,Z4068,Z576,Z576⟩,(R (R Z1476 u89 89) u125 125),Z2363,Z3385⟩,⟨⟨(R u1 Z806 1),Z4138,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1639 u128 128),Z2649,Z3735⟩,⟨Z1035,Z1860,Z2783,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3943,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1097 70),(R u6 Z1921 6),(R u63 Z2811 63)⟩,⟨⟨Z453,Z4021,Z453,Z453⟩,Z1376,(R (R Z2195 u44 44) u59 59),(R u64 (R u63 Z3219 63) 64)⟩,⟨⟨Z633,Z4090,Z633,Z633⟩,Z1514,Z2421,Z3515⟩,⟨⟨Z886,Z4163,Z886,Z886⟩,Z1731,Z2680,Z3806⟩⟩,⟨⟨⟨Z141,(R Z3964 u112 112),Z141,Z141⟩,(R u71 Z1152 71),(R u7 Z1976 7),Z2889⟩,⟨⟨Z493,Z4038,Z493,Z493⟩,Z1393,Z2301,(R u64 Z3277 64)⟩,⟨⟨(R u7 Z697 7),Z4107,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u63 Z1541 63),(R u57 Z2506 57),Z3589⟩,⟨Z925,Z1769,Z2698,Z3868⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3984,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u57 Z1223 57),Z2043,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R Z552 u44 44),(R Z4055 u112 112),(R Z552 u44 44),(R Z552 u44 44)⟩,Z1420,Z2334,Z3339⟩,⟨⟨Z760,Z4125,Z760,Z760⟩,Z1589,(R (R Z2591 u113 113) u122 122),Z3708⟩,⟨Z999,Z1837,Z2758,Z3906⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4003,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2141 u44 44) u58 58),(R u57 Z3112 57)⟩,⟨⟨Z580,Z4072,Z580,Z580⟩,Z1481,(R Z2376 u112 112),Z3432⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4143 u112 112),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u65 Z1670 65),Z2654,Z3760⟩,⟨Z1048,(R Z1875 u5 5),Z2787,Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3927,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1065 6),Z1895,Z2793⟩,⟨⟨(R u65 Z399 65),Z4008,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1330,Z2161,(R u57 Z3123 57)⟩,⟨⟨(R Z601 u5 5),Z4078,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1492,Z2382,Z3445⟩,⟨⟨Z856,Z4149,Z856,Z856⟩,Z1701,Z2660,Z3780⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3950,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1105,(R u70 Z1940 70),(R u63 Z2823 63)⟩,⟨⟨Z466,Z4026,Z466,Z466⟩,Z1381,Z2258,(R u64 (R u63 Z3266 63) 64)⟩,⟨⟨(R u70 Z664 70),Z4095,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1520,(R u64 Z2438 64),Z3564⟩,⟨Z896,Z1743,Z2686,Z3835⟩⟩,⟨⟨⟨Z188,Z3971,Z188,Z188⟩,Z1187,(R u71 Z1999 71),(R Z2906 u128 128)⟩,⟨⟨Z504,Z4043,Z504,Z504⟩,Z1407,Z2317,(R u64 Z3284 64)⟩,⟨⟨(R u71 Z714 71),Z4113,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1561,Z2557,Z3602⟩,⟨Z939,Z1778,Z2713,Z3882⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3990,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1269,(R u57 Z2070 57),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z561,Z4060,Z561,Z561⟩,Z1451,Z2342,Z3372⟩,⟨⟨(R Z787 u112 112),Z4130,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1624,(R Z2616 u59 59),Z3716⟩,⟨Z1004,Z1846,Z2766,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3931,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1076 6),(R Z1903 u69 69),Z2800⟩,⟨⟨Z424,Z4012,Z424,Z424⟩,(R Z1347 u59 59),(R (R Z2168 u105 105) u122 122),(R Z3183 u58 58)⟩,⟨⟨Z613,(R Z4082 u112 112),Z613,Z613⟩,Z1505,(R u63 Z2388 63),Z3470⟩,⟨⟨Z872,Z4154,Z872,Z872⟩,Z1720,Z2666,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3955,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1129 7),(R u70 Z1947 70),Z2836⟩,⟨⟨Z474,Z4030,Z474,Z474⟩,Z1385,Z2265,(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨(R u70 Z673 70),Z4099,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1526,(R u57 Z2493 57),Z3570⟩,⟨Z902,Z1748,Z2690,Z3841⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3975,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1202,(R u71 Z2004 71),(R Z2910 u128 128)⟩,⟨⟨Z525,Z4048,Z525,Z525⟩,Z1413,(R Z2326 u125 125),Z3320⟩,⟨⟨(R u71 Z723 71),Z4117,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1566,(R Z2566 u58 58),Z3652⟩,⟨Z973,Z1803,(R (R Z2747 u113 113) u125 125),Z3897⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3995,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1293 u58 58),(R u57 Z2078 57),(R u123 Z3086 123)⟩,⟨⟨Z569,Z4065,Z569,Z569⟩,Z1457,Z2360,Z3380⟩,⟨⟨(R u1 Z798 1),Z4135,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1636 u128 128),Z2639,Z3722⟩,⟨(R Z1025 u5 5),Z1850,Z2780,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3935,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1091 70),(R u6 Z1915 6),Z2806⟩,⟨⟨Z440,Z4018,Z440,Z440⟩,(R u123 Z1367 123),(R (R Z2191 u44 44) u59 59),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R Z627 u69 69),Z4086,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1511,(R u63 Z2399 63),Z3508⟩,⟨⟨Z880,Z4159,Z880,Z880⟩,Z1725,Z2677,Z3792⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3960,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1144 71),Z1952,(R Z2858 u127 127)⟩,⟨⟨Z481,Z4035,Z481,Z481⟩,Z1389,Z2276,(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨(R u70 Z679 70),Z4104,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1534,(R u57 Z2502 57),Z3577⟩,⟨Z913,Z1754,Z2694,Z3861⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3981,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1212,Z2028,(R u57 Z2927 57)⟩,⟨⟨(R Z549 u44 44),Z4052,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1417,Z2330,Z3331⟩,⟨⟨(R u71 Z730 71),Z4121,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1585 u127 127),Z2586,Z3665⟩,⟨Z989,(R Z1825 u44 44),Z2753,Z3903⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4000 u112 112),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1317 u89 89) u122 122),Z2135,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z577,(R Z4069 u112 112),Z577,Z577⟩,(R (R Z1477 u89 89) u125 125),Z2365,Z3386⟩,⟨⟨Z814,(R Z4140 u112 112),Z814,Z814⟩,(R u1 Z1649 1),Z2650,Z3737⟩,⟨Z1039,Z1866,Z2784,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3944,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1099 70),(R u6 Z1924 6),(R u63 Z2817 63)⟩,⟨⟨Z457,Z4022,Z457,Z457⟩,Z1377,(R Z2218 u105 105),(R u64 (R u63 Z3220 63) 64)⟩,⟨⟨(R u6 Z638 6),Z4091,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1516,(R (R Z2429 u112 112) u127 127),Z3517⟩,⟨⟨Z889,Z4165,Z889,Z889⟩,Z1733,Z2681,Z3817⟩⟩,⟨⟨⟨Z161,Z3965,Z161,Z161⟩,(R u71 Z1153 71),(R u7 Z1977 7),Z2892⟩,⟨⟨Z495,Z4039,Z495,Z495⟩,Z1402,Z2302,(R u64 Z3278 64)⟩,⟨⟨(R u7 Z700 7),Z4108,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u63 Z1547 63),Z2541,Z3591⟩,⟨Z926,Z1773,Z2700,Z3874⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3986,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u57 Z1225 57),Z2049,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R Z553 u44 44),Z4056,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1421,Z2335,Z3341⟩,⟨⟨Z763,Z4126,Z763,Z763⟩,Z1614,(R (R Z2592 u113 113) u122 122),Z3710⟩,⟨Z1000,Z1838,Z2759,Z3907⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4004,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1321 u122 122),(R Z2142 u58 58),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z583,Z4073,Z583,Z583⟩,Z1482,(R Z2377 u112 112),Z3433⟩,⟨⟨Z845,(R Z4144 u112 112),Z845,Z845⟩,(R u65 Z1673 65),Z2655,Z3763⟩,⟨(R Z1051 u69 69),Z1880,Z2788,(R Z3923 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
