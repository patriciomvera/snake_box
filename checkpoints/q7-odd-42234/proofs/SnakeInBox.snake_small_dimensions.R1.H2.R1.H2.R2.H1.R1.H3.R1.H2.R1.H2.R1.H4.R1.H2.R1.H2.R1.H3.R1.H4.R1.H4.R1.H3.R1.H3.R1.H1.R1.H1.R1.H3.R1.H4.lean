import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2478987 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 958547) (lf 155653) (lf 155653)) (node (lf 11208532105) (lf 15301640209) (lf 11208532105) (lf 11208532105)) (lf 105015911309487) (lf 68725718556749)) (node (node (lf 1695903) (lf 16980598971) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 131953878499386) (lf 11879702695) (lf 11879702695)) (lf 56630151028807) (lf 15369789635)) (node (node (lf 7896026205551489900678) (lf 3244303) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 846777897163456660) (lf 136355548954736) (lf 846777897163456660) (lf 846777897163456660)) (lf 1053962173263995074) (lf 16175145191)) (node (node (lf 12819095707) (lf 15435874309) (lf 12819095707) (lf 12819095707)) (lf 103916399648923) (lf 4280059004650550607892) (lf 139104396091565))) (node (node (node (lf 303109) (lf 1728691) (lf 303109) (lf 303109)) (node (lf 828759099600830600) (lf 102264782405656) (lf 828759099600830600) (lf 828759099600830600)) (lf 106115691421881) (lf 69825364451359)) (node (node (lf 10403094675) (lf 139104127525053) (lf 10403094675) (lf 10403094675)) (node (lf 16174686383) (lf 117661166649416) (lf 16174686383) (lf 16174686383)) (lf 8486430125394151096454) (lf 4280131069392286416932)) (node (node (lf 6789122479188201341064) (lf 3227943) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 855785096552530070) (lf 15906611405) (lf 61030211084387)) (node (node (lf 12953329821) (lf 12080021511) (lf 12953329821) (lf 12953329821)) (lf 68723839311931) (lf 999917878962176150) (lf 61030076833839))) (node (node (node (lf 9739988966106397196292) (lf 8523800679) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129204227498147) (lf 109963242962996) (lf 129204227498147) (lf 129204227498147)) (lf 5033730115) (lf 140202699612319)) (node (node (lf 83417800140907063963435012) (lf 140204511707326) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282405043) (lf 16912449620) (lf 12282405043) (lf 12282405043)) (lf 128107132035271) (lf 4353900032388126785574)) (node (node (lf 102815008776339) (lf 3252619) (lf 102815008776339) (lf 102815008776339)) (lf 106115288719541) (lf 16040845519) (lf 9224444023324234301610)) (node (node (lf 55528894341157) (lf 15301640199) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021037) (lf 16711885015) (lf 131407411994799))) (node (node (node (lf 1679493) (lf 136904768684216) (lf 1679493) (lf 1679493)) (node (lf 11879686315) (lf 119858981978166) (lf 11879686315) (lf 11879686315)) (lf 55530505183301) (lf 122060556402848)) (node (node (lf 84022336846697872777953286) (lf 3162371) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339638464533) (lf 139652607492186) (lf 31339638464533) (lf 31339638464533)) (lf 8560262142083443753096) (lf 62129454243941)) (node (node (lf 14832378013) (lf 12080685108) (lf 14832378013) (lf 14832378013)) (lf 12953526425) (lf 5839167571) (lf 68726792429645)) (node (node (lf 56628540203047) (lf 12080021521) (lf 56628540203047) (lf 56628540203047)) (lf 69823350956091) (lf 122610245066955) (lf 132507192107185)))) (node (node (node (node (lf 1335429) (lf 974931) (lf 1335429) (lf 1335429)) (node (lf 15637815463) (lf 15704342545) (lf 15637815463) (lf 15637815463)) (lf 140200551866527) (lf 16980353243)) (node (node (lf 270353) (lf 16846250203) (lf 270353) (lf 270353)) (node (lf 12819226795) (lf 109964048269376) (lf 12819226795) (lf 12819226795)) (lf 98530627489893313900199942) (lf 15504007331)) (node (node (lf 3246879172297385738248) (lf 3162391) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 4353710855362368127014) (lf 139654620758136) (lf 4353710855362368127014) (lf 4353710855362368127014)) (lf 7315497035) (lf 136905372803301)) (node (node (lf 14966841503) (lf 16107044869) (lf 14966841503) (lf 14966841503)) (lf 105015911211163) (lf 1761367) (lf 9298240007368016167084))) (node (node (node (lf 1351813) (lf 8121131093) (lf 1351813) (lf 1351813)) (node (lf 1044936280432230536) (lf 117657945423896) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 106115691323553) (lf 14967070927)) (node (node (lf 12013723795) (lf 1139548160517701820) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607917) (lf 128656283091016) (lf 132504104607917) (lf 132504104607917)) (lf 1646665) (lf 128108474425509)) (node (node (lf 7969822190145161576584) (lf 3178809) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1515577) (lf 5302214727) (lf 4501501009324950700074)) (node (node (lf 3422871587) (lf 12482723847) (lf 3422871587) (lf 3422871587)) (lf 68723570860061) (lf 1777753) (lf 69826438291503))) (node (node (node (lf 237585) (lf 7986798647) (lf 237585) (lf 237585)) (node (lf 129205167055019) (lf 125356405981236) (lf 129205167055019) (lf 129205167055019)) (lf 15235326147) (lf 14967087321)) (node (node (lf 99516339658901) (lf 8523849849) (lf 99516339658901) (lf 99516339658901)) (node (lf 12550856883) (lf 126458199326806) (lf 12550856883) (lf 12550856883)) (lf 119311039013061) (lf 131407277777095)) (node (node (lf 837756402579759250) (lf 3211649) (lf 837756402579759250) (lf 837756402579759250)) (lf 12953526455) (lf 12396716465226540220432) (lf 62129722712165)) (node (node (lf 12148056227) (lf 15704342535) (lf 12148056227) (lf 12148056227)) (lf 139101174472885) (lf 136903762043033) (lf 140203773452463))) (node (node (node (lf 918828892453732484) (lf 8389615723) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11879686309) (lf 131953610063926) (lf 11879686309) (lf 11879686309)) (lf 125907571876035) (lf 1859683)) (node (node (lf 100615582834835) (lf 3227907) (lf 100615582834835) (lf 100615582834835)) (node (lf 4279896855820162596884) (lf 136354743648356) (lf 4279896855820162596884) (lf 4279896855820162596884)) (lf 12175256455500821782594) (lf 62129454243913)) (node (node (lf 1302559) (lf 12885426181) (lf 1302559) (lf 1302559)) (lf 9150449853405433594008) (lf 6107619411) (lf 139104396091627)) (node (node (lf 12282290339) (lf 12482723857) (lf 12282290339) (lf 12282290339)) (lf 69823216705591) (lf 120410684874907) (lf 132507057856721)))) (node (node (node (node (lf 1597575) (lf 811059) (lf 1597575) (lf 1597575)) (node (lf 11879620745) (lf 16643981329) (lf 11879620745) (lf 11879620745)) (lf 9371810785588751548590) (lf 16980353229)) (node (node (lf 1319057) (lf 8389566573) (lf 1319057) (lf 1319057)) (node (lf 16040583343) (lf 125357211287616) (lf 16040583343) (lf 16040583343)) (lf 118211393167559) (lf 1876069)) (node (node (lf 101715631349911) (lf 3162395) (lf 101715631349911) (lf 101715631349911)) (lf 4353710854812276670486) (lf 13758980293) (lf 16712016101)) (node (node (lf 10625473221738958618640) (lf 16912449541) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 9224227824150620029082) (lf 4353827965996922093590) (lf 9298240007367613317292))) (node (node (node (lf 188423) (lf 8389566517) (lf 188423) (lf 188423)) (node (lf 58827831894059) (lf 128653061865496) (lf 58827831894059) (lf 58827831894059)) (lf 7121298999747529801888) (lf 17114587351)) (node (node (lf 7748434236364146507923) (lf 8523604031) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 139651399532616) (lf 3691421747) (lf 3691421747)) (lf 3837319124235667931144) (lf 1062977070778040484)) (node (node (lf 50031738724379) (lf 3342667) (lf 50031738724379) (lf 50031738724379)) (lf 35737953558553) (lf 14027448519) (lf 131407546245291)) (node (node (lf 15235063971) (lf 13422362631) (lf 15235063971) (lf 15235063971)) (lf 68723570810909) (lf 66526426882121) (lf 132507192090799))) (node (node (node (lf 368669) (lf 8121032793) (lf 368669) (lf 368669)) (node (lf 1053944579064430763) (lf 136351522422836) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 14161633475) (lf 14967054497)) (node (node (lf 810733705035423876) (lf 8523817025) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12550824083) (lf 138552827412566) (lf 12550824083) (lf 12550824083)) (lf 119310502109321) (lf 131407143297191)) (node (node (lf 1286173) (lf 1106053) (lf 1286173) (lf 1286173)) (lf 16711622839) (lf 132505178595529) (lf 68726792478821)) (node (node (lf 125906229436579) (lf 16643981319) (lf 125906229436579) (lf 125906229436579)) (lf 139100905971869) (lf 136903761928345) (lf 9372026984762365821102))) (node (node (node (lf 9961593105864873607174) (lf 8523833435) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906218149) (lf 105565599039546) (lf 15906218149) (lf 15906218149)) (lf 8412634141899923931268) (lf 6778806307)) (node (node (lf 118209782161559) (lf 3211529) (lf 118209782161559) (lf 118209782161559)) (node (lf 101716973740197) (lf 131956831289446) (lf 101716973740197) (lf 101716973740197)) (lf 129206375243971) (lf 66527500738633)) (node (node (lf 6375596055) (lf 688133) (lf 6375596055) (lf 6375596055)) (lf 4501284810151336165402) (lf 14430134419) (lf 130307900350669)) (node (node (lf 15503646887) (lf 13422362641) (lf 15503646887) (lf 15503646887)) (lf 106115691405487) (lf 9224371956933029609626) (lf 1085498367919587504)))) (node (node (node (node (lf 873787397950718084) (lf 2056403) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15637717129) (lf 17046683665) (lf 15637717129) (lf 15637717129)) (lf 9371806279240076607646) (lf 52232909938767)) (node (node (lf 1812127763) (lf 4612235521360850026556) (lf 1812127763) (lf 1812127763)) (node (lf 11215908654132681342992) (lf 136352327729216) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 127007486173379) (lf 4280131071041755430980)) (node (node (lf 119307817394325) (lf 3178789) (lf 119307817394325) (lf 119307817394325)) (lf 105015642841255) (lf 14832771277) (lf 16175145161)) (node (node (lf 10805829785) (lf 1105937) (lf 10805829785) (lf 10805829785)) (lf 1548349) (lf 122610110881991) (lf 69826572574823))) (node (node (node (lf 1237127) (lf 8523817079) (lf 1237127) (lf 1237127)) (node (lf 96218878664867) (lf 139648178307096) (lf 96218878664867) (lf 96218878664867)) (lf 869299194036617376) (lf 122610245099727)) (node (node (lf 46732801122323) (lf 140204578824383) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959873587) (lf 15435874388) (lf 3959873587) (lf 3959873587)) (lf 119310502125765) (lf 1892455)) (node (node (lf 10404368998033204142098) (lf 3342685) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524816023605) (lf 14966972619) (lf 129207851638955)) (node (node (lf 15235113123) (lf 14362001415) (lf 15235113123) (lf 15235113123)) (lf 139101174472891) (lf 48933972287513) (lf 140203907735759))) (node (node (node (lf 1417361) (lf 16712007896) (lf 1417361) (lf 1417361)) (node (lf 4094009387) (lf 105565330604086) (lf 4094009387) (lf 4094009387)) (lf 46734143692867) (lf 14832771233)) (node (node (lf 47830836387863) (lf 8389533761) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339638579221) (lf 128657491050586) (lf 31339638579221) (lf 31339638579221)) (lf 7969930299079227113608) (lf 1044962122311188646)) (node (node (lf 12684861595) (lf 1187973) (lf 12684861595) (lf 12684861595)) (lf 136902151184565) (lf 16174948557) (lf 68726792478765)) (node (node (lf 125906229502117) (lf 17046683655) (lf 125906229502117) (lf 125906229502117)) (lf 9298023808193998979228) (lf 122610379350171) (lf 62129856946257))) (node (node (node (lf 1302663) (lf 8255135803) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 119859250413626) (lf 3154468903) (lf 3154468903)) (lf 1630279) (lf 7181459523)) (node (node (lf 118209782210711) (lf 3244301) (lf 118209782210711) (lf 118209782210711)) (node (lf 846777897163571364) (lf 131957099724906) (lf 846777897163571364) (lf 846777897163571364)) (lf 129207314768067) (lf 128108608659657)) (node (node (lf 10805829783) (lf 14630469637) (lf 10805829783) (lf 10805829783)) (lf 105016045559979) (lf 51133264076869) (lf 139104396091621)) (node (node (lf 127005875364007) (lf 14362001425) (lf 127005875364007) (lf 127005875364007)) (lf 106115691372703) (lf 51133398294605) (lf 1085497268139327664))))) (node (node (node (node (node (lf 286739) (lf 958515) (lf 286739) (lf 286739)) (node (lf 15637733541) (lf 15302008932) (lf 15637733541) (lf 15637733541)) (lf 105015911309471) (lf 68725718556701)) (node (node (lf 1695919) (lf 17114816747) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 136351925076026) (lf 12819243183) (lf 12819243183)) (lf 56630687899719) (lf 15369789603)) (node (node (lf 7896026205551422750854) (lf 3260687) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1499191) (lf 138554572243056) (lf 1499191) (lf 1499191)) (lf 1679437) (lf 136904835915977)) (node (node (lf 14966579355) (lf 15436128358) (lf 14966579355) (lf 14966579355)) (lf 103916399583387) (lf 4280040988602572242964) (lf 139104127590605))) (node (node (node (lf 565253) (lf 137454121795762) (lf 565253) (lf 565253)) (node (lf 1044936280432230564) (lf 105563317338136) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 106115691421873) (lf 69825364418639)) (node (node (lf 12013707411) (lf 139105000063196) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607919) (lf 119860189937736) (lf 132504104607919) (lf 132504104607919)) (lf 8486466154191170060422) (lf 4280131071041755185188)) (node (node (lf 7969714099905612644488) (lf 3309863) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 828762948696850582) (lf 8707854109071898132676) (lf 61030211084331)) (node (node (lf 12953329817) (lf 12080701492) (lf 12953329817) (lf 12953329817)) (lf 33539064504349) (lf 972895731106496662) (lf 69826438324303))) (node (node (node (lf 9740205138888510980100) (lf 8523800663) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129205167038635) (lf 12080283700) (lf 129205167038635) (lf 129205167038635)) (lf 13356277955) (lf 140202699579599)) (node (node (lf 86321931657363) (lf 140204511576254) (lf 86321931657363) (lf 86321931657363)) (node (lf 12550840499) (lf 17046683732) (lf 12550840499) (lf 12550840499)) (lf 114912455614601) (lf 4353927054535982366758)) (node (node (lf 120407194820755) (lf 3187075) (lf 120407194820755) (lf 120407194820755)) (lf 12416639157) (lf 8781650092566125297862) (lf 9224435015574619766954)) (node (node (lf 10773132750418740527108) (lf 15301927012) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 139100906021021) (lf 14564384921) (lf 140203773485263))) (node (node (node (lf 1417373) (lf 136904768684216) (lf 1417373) (lf 1417373)) (node (lf 11611234469) (lf 125356540198966) (lf 11611234469) (lf 11611234469)) (lf 55531042054213) (lf 122060556337312)) (node (node (lf 84023517438318590189256710) (lf 3187075) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 2213861519564692815892) (lf 126459138850916) (lf 2213861519564692815892) (lf 2213861519564692815892)) (lf 1663051) (lf 66527500755045)) (node (node (lf 12684861589) (lf 12214255621) (lf 12684861589) (lf 12684861589)) (lf 16711688377) (lf 6107603027) (lf 68726792429613)) (node (node (lf 10846928735012479320070) (lf 12080783412) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 69823350956087) (lf 122610245066907) (lf 132507192074449)))) (node (node (node (node (lf 1597573) (lf 974899) (lf 1597573) (lf 1597573)) (node (lf 12416508041) (lf 15704662122) (lf 12416508041) (lf 12416508041)) (lf 140200551833775) (lf 14832853149)) (node (node (lf 401425) (lf 16846250171) (lf 401425) (lf 401425)) (node (lf 16040452267) (lf 12885590080) (lf 16040452267) (lf 16040452267)) (lf 113812943986883) (lf 15772442819)) (node (node (lf 3246879176145877778440) (lf 3211543) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 4353710855362368126998) (lf 139654889193596) (lf 4353710855362368126998) (lf 4353710855362368126998)) (lf 5436448837) (lf 132506789388489)) (node (node (lf 8191210140627843104918) (lf 16107217008) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 102816351084699) (lf 48934106488855) (lf 8855504637150434525356))) (node (node (node (lf 1613957) (lf 8121131061) (lf 1613957) (lf 1613957)) (node (lf 1044936280432214152) (lf 119856968712216) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 106115557171361) (lf 17114587355)) (node (node (lf 14161207443) (lf 139104060407996) (lf 14161207443) (lf 14161207443)) (node (lf 16174817457) (lf 131954818023496) (lf 16174817457) (lf 16174817457)) (lf 44535120453701) (lf 128108474179749)) (node (node (lf 7969822190145161560200) (lf 3350935) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737953558581) (lf 6375989319) (lf 4501501008774590709802)) (node (node (lf 11208532131) (lf 12483354682) (lf 11208532131) (lf 11208532131)) (lf 35738221977629) (lf 48934106603593) (lf 132507192090855))) (node (node (node (lf 368657) (lf 7986667575) (lf 368657) (lf 368657)) (node (lf 129205167022243) (lf 126455917625396) (lf 129205167022243) (lf 129205167022243)) (lf 13624729795) (lf 14967087313)) (node (node (lf 702645114753925252) (lf 8523849841) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12282388643) (lf 128657222615126) (lf 12282388643) (lf 12282388643)) (lf 128107132035269) (lf 131407277777063)) (node (node (lf 981871590655615122) (lf 57349) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288719513) (lf 114912858317001) (lf 68727060930667)) (node (node (lf 15369281699) (lf 15704580202) (lf 15369281699) (lf 15369281699)) (lf 139101174472877) (lf 16711885001) (lf 9372026984762366017742))) (node (node (node (lf 253969) (lf 8389615707) (lf 253969) (lf 253969)) (node (lf 12685025453) (lf 136351656640566) (lf 12685025453) (lf 12685025453)) (lf 125907840311491) (lf 6913040483)) (node (node (lf 118207768879251) (lf 3293443) (lf 118207768879251) (lf 118207768879251)) (node (lf 4279914870218672078868) (lf 138553766936676) (lf 4279914870218672078868) (lf 4279914870218672078868)) (lf 113813212455107) (lf 66527500755017)) (node (node (lf 2214846487) (lf 12885991488) (lf 2214846487) (lf 2214846487)) (lf 1531963) (lf 5839151171) (lf 132507057873101)) (node (node (lf 15503515811) (lf 12483436602) (lf 15503515811) (lf 15503515811)) (lf 69823216705583) (lf 9224371956933029675210) (lf 132507057660081)))) (node (node (node (node (lf 1335443) (lf 679987) (lf 1335443) (lf 1335443)) (node (lf 15637815461) (lf 16644186232) (lf 15637815461) (lf 15637815461)) (lf 9371810785588751548574) (lf 16980353181)) (node (node (lf 1450129) (lf 8389501021) (lf 1450129) (lf 1450129)) (node (lf 8781505959783715651750) (lf 126456722931776) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127007486189767) (lf 59930430971973)) (node (node (lf 119307817394327) (lf 3178785) (lf 119307817394327) (lf 119307817394327)) (lf 105015777091763) (lf 14832738507) (lf 15638241481)) (node (node (lf 10625612834976808796176) (lf 16912523388) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 9224227824150619963546) (lf 4353854988144777674774) (lf 1957999))) (node (node (node (lf 319495) (lf 7852564565) (lf 319495) (lf 319495)) (node (lf 58827831861283) (lf 131951596797976) (lf 58827831861283) (lf 58827831861283)) (lf 869299194305118384) (lf 14967038111)) (node (node (lf 1220629) (lf 69826438225983) (lf 1220629) (lf 1220629)) (node (lf 3959857203) (lf 14362001492) (lf 3959857203) (lf 3959857203)) (lf 3837319128084159971336) (lf 1044961022799544484)) (node (node (lf 32437673615379) (lf 3178833) (lf 32437673615379) (lf 32437673615379)) (lf 66524816023607) (lf 14966989007) (lf 130307900137643)) (node (node (lf 11476983971) (lf 13422878792) (lf 11476983971) (lf 11476983971)) (lf 106115557187765) (lf 48934106505241) (lf 140203907735783))) (node (node (node (lf 630829) (lf 8121032761) (lf 630829) (lf 630829)) (node (lf 1053944578930204834) (lf 138550545711156) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 15235375299) (lf 14966988961)) (node (node (lf 1237015) (lf 8523751489) (lf 1237015) (lf 1237015)) (node (lf 6863008549520194945170) (lf 139652339056726) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 128106595131529) (lf 1071984270166999238)) (node (node (lf 6241361941) (lf 139269) (lf 6241361941) (lf 6241361941)) (lf 136901614297241) (lf 16174948559) (lf 59930565189709)) (node (node (lf 12148121765) (lf 16644104312) (lf 12148121765) (lf 12148121765)) (lf 7084401006900703232156) (lf 1117012018962432152) (lf 9372026984762097385646))) (node (node (node (lf 1302673) (lf 8523833403) (lf 1302673) (lf 1302673)) (node (lf 15906349229) (lf 109963645616186) (lf 15906349229) (lf 15906349229)) (lf 1026930679425286276) (lf 7181492323)) (node (node (lf 100615985488019) (lf 3227913) (lf 100615985488019) (lf 100615985488019)) (node (lf 103916265447589) (lf 136354877866086) (lf 103916265447589) (lf 103916265447589)) (lf 129207314784459) (lf 66528037642313)) (node (node (lf 6375858207) (lf 1089620) (lf 6375858207) (lf 6375858207)) (lf 4501275802401721630746) (lf 14698569923) (lf 130307900350637)) (node (node (lf 100617059360931) (lf 13422960712) (lf 100617059360931) (lf 100617059360931)) (lf 106115691405471) (lf 9224362949183415074970) (lf 8892402629997261095088)))) (node (node (node (node (lf 1089541) (lf 2056371) (lf 1089541) (lf 1089541)) (node (lf 12416589961) (lf 17046839422) (lf 12416589961) (lf 12416589961)) (lf 1581121) (lf 69825364451415)) (node (node (lf 3422740499) (lf 139105067180253) (lf 3422740499) (lf 3422740499)) (node (lf 106114751783085) (lf 138551351017536) (lf 106114751783085) (lf 106114751783085)) (lf 127008023044291) (lf 4280131071041755430948)) (node (node (lf 119307280490633) (lf 3195173) (lf 119307280490633) (lf 119307280490633)) (lf 105015642841239) (lf 15906513101) (lf 16712016073)) (node (node (lf 12953329823) (lf 1187975) (lf 12953329823) (lf 12953329823)) (lf 35738222026805) (lf 122609976631447) (lf 62129856897071))) (node (node (node (lf 1368199) (lf 8121147495) (lf 1368199) (lf 1368199)) (node (lf 102816082665643) (lf 100067638165556) (lf 102816082665643) (lf 102816082665643)) (lf 869298094524989600) (lf 140202699612375)) (node (node (lf 46731190542357) (lf 140204578693311) (lf 46731190542357) (lf 46731190542357)) (node (lf 3691405347) (lf 15704342612) (lf 3691405347) (lf 3691405347)) (lf 128106595147973) (lf 57731273252903)) (node (node (lf 120407194837147) (lf 3318163) (lf 120407194837147) (lf 120407194837147)) (lf 66524279119897) (lf 16040714443) (lf 9224444023324234498250)) (node (node (lf 8338730055520019054755) (lf 14362402902) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 103916399665325) (lf 66526426865689) (lf 140203907735727))) (node (node (node (lf 1679505) (lf 16712007864) (lf 1679505) (lf 1679505)) (node (lf 7315234859) (lf 109963377180726) (lf 7315234859) (lf 7315234859)) (lf 55530236715075) (lf 14564335777)) (node (node (lf 47832447000599) (lf 8121098305) (lf 47832447000599) (lf 47832447000599)) (node (lf 33538661834789) (lf 131956025983066) (lf 33538661834789) (lf 33538661834789)) (lf 8560226109437932765320) (lf 1071984270166769830)) (node (node (lf 14832345243) (lf 10200743941) (lf 14832345243) (lf 14832345243)) (lf 12416622745) (lf 16174948553) (lf 68727060930661)) (node (node (lf 8412526040113556504708) (lf 17046757502) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1564735) (lf 121510733439179) (lf 4169459615997977296944))) (node (node (node (lf 1433735) (lf 17114833147) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 125356808634426) (lf 4228243499) (lf 4228243499)) (lf 47833655337027) (lf 7181459491)) (node (node (lf 6715326495144419672198) (lf 3326221) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 846777897163571348) (lf 136355146301546) (lf 846777897163571348) (lf 846777897163571348)) (lf 981897982156300482) (lf 15638257893)) (node (node (lf 12819112095) (lf 14630821978) (lf 12819112095) (lf 12819112095)) (lf 105016045559963) (lf 48933972254741) (lf 132507057823949)) (node (node (lf 8486322024707295297670) (lf 14362484822) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200686117047) (lf 68725718605909) (lf 974965))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1007735) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12416589991) (lf 15435874321) (lf 12416589991) (lf 12416589991)) (lf 140200551866551) (lf 12839492372788972978204)) (node (node (lf 927837191354318982) (lf 17114816731) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16040468655) (lf 138550948364346) (lf 16040468655) (lf 16040468655)) (lf 56630687883331) (lf 15772475619)) (node (node (lf 1253401) (lf 3326223) (lf 1253401) (lf 1253401)) (node (lf 31339772698647) (lf 139654083887216) (lf 31339772698647) (lf 31339772698647)) (lf 5167996997) (lf 16712016103)) (node (node (lf 12819095703) (lf 15704342533) (lf 12819095703) (lf 12819095703)) (lf 105015911276715) (lf 4280059003001081724948) (lf 139104127590573))) (node (node (node (lf 1122437) (lf 8389599349) (lf 1122437) (lf 1122437)) (node (lf 1044931881714614408) (lf 109961363914776) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 106115691421857) (lf 69825364418591)) (node (node (lf 14161191059) (lf 139105000063164) (lf 14161191059) (lf 14161191059)) (node (lf 12953460909) (lf 125357748158536) (lf 12953460909) (lf 12953460909)) (lf 8486466157489772093574) (lf 130307766132963)) (node (node (lf 7969822190145161576596) (lf 3195179) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 855785096552431766) (lf 1695823) (lf 59930565173291)) (node (node (lf 7084274890716363292816) (lf 12214255623) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723570860085) (lf 999917878962077846) (lf 69826438324271))) (node (node (node (lf 13490135177) (lf 8523800631) (lf 13490135177) (lf 13490135177)) (node (lf 102816082649251) (lf 117659824472116) (lf 102816082649251) (lf 102816082649251)) (lf 13624713411) (lf 140202699579551)) (node (node (lf 99516071190675) (lf 140203706269886) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148170915) (lf 119861129461846) (lf 12148170915) (lf 12148170915)) (lf 128107668906183) (lf 4353927053985891008550)) (node (node (lf 120409073901723) (lf 3219847) (lf 120409073901723) (lf 120409073901723)) (lf 101717107974297) (lf 1712209) (lf 9224444022773874507946)) (node (node (lf 10773348923200854310916) (lf 15435874311) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 106115557138605) (lf 136903762043081) (lf 140203773485231))) (node (node (node (lf 1679517) (lf 2056315) (lf 1679517) (lf 1679517)) (node (lf 12684992683) (lf 126456051843126) (lf 12684992683) (lf 12684992683)) (lf 55531042086981) (lf 122060287901856)) (node (node (lf 84023517546408279781031942) (lf 3195139) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4279914871868140961828) (lf 128658162139236) (lf 4279914871868140961828) (lf 4279914871868140961828)) (lf 58829979623499) (lf 57731273498697)) (node (node (lf 14832345237) (lf 12214902838) (lf 14832345237) (lf 14832345237)) (lf 136902151184537) (lf 5704933443) (lf 110016824881924623227781164)) (node (node (lf 10847144907794593103878) (lf 12214255633) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 34638576148527) (lf 122610245001371) (lf 132507192074417)))) (node (node (node (node (lf 1204359) (lf 1007715) (lf 1204359) (lf 1204359)) (node (lf 15637880999) (lf 16107044881) (lf 15637880999) (lf 15637880999)) (lf 140200551833759) (lf 139103053766861)) (node (node (lf 663569) (lf 16846119099) (lf 663569) (lf 663569)) (node (lf 12819226791) (lf 117660629778496) (lf 12819226791) (lf 12819226791)) (lf 118210990497987) (lf 15772442787)) (node (node (lf 3246879176145877762056) (lf 3227927) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 4353683833214512447510) (lf 7315497029) (lf 16175145189)) (node (node (lf 1318945) (lf 16643981317) (lf 1318945) (lf 1318945)) (lf 7010609527555859234970) (lf 4353854988144777773126) (lf 9298240007368015970476))) (node (node (node (lf 1105927) (lf 8389566565) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 125354526933016) (lf 1400875) (lf 1400875)) (lf 106115557105825) (lf 14967070879)) (node (node (lf 12013756563) (lf 2089087) (lf 12013756563) (lf 12013756563)) (node (lf 8855301943827497320592) (lf 136352864600136) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 3837319128084159971396) (lf 130307497435301)) (node (node (lf 1269787) (lf 3227975) (lf 1269787) (lf 1269787)) (lf 31339772813337) (lf 7449862223) (lf 138004750246123)) (node (node (lf 11476967587) (lf 12885426183) (lf 11476967587) (lf 11476967587)) (lf 68723839311925) (lf 66526426882133) (lf 140203907735787))) (node (node (node (lf 630801) (lf 2039929) (lf 630801) (lf 630801)) (node (lf 837765199746654370) (lf 128654940913716) (lf 837765199746654370) (lf 837765199746654370)) (lf 14161600707) (lf 14967087265)) (node (node (lf 810731505810817156) (lf 8523849793) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12282388627) (lf 131955757547606) (lf 12282388627) (lf 12282388627)) (lf 114912455598217) (lf 128108608413863)) (node (node (lf 981886983952629915) (lf 1105925) (lf 981886983952629915) (lf 981886983952629915)) (lf 136902151184567) (lf 14027448525) (lf 62129722712141)) (node (node (lf 99517413499043) (lf 16107044871) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472861) (lf 14564270233) (lf 9372026984762366017710))) (node (node (node (lf 385041) (lf 8389615675) (lf 385041) (lf 385041)) (node (lf 15906250925) (lf 138550679928886) (lf 15906250925) (lf 15906250925)) (lf 125907840344261) (lf 7181475939)) (node (node (lf 100615985504407) (lf 3350935) (lf 100615985504407) (lf 100615985504407)) (node (lf 4279914871868140847124) (lf 139653278580836) (lf 4279914871868140847124) (lf 4279914871868140847124)) (lf 120410416455883) (lf 66528037642341)) (node (node (lf 2080595991) (lf 13422362629) (lf 2080595991) (lf 2080595991)) (lf 4501284810151336230954) (lf 14698602707) (lf 132507057873069)) (node (node (lf 12282355879) (lf 12885426193) (lf 12282355879) (lf 12282355879)) (lf 69823216705567) (lf 8191345281055680184474) (lf 132506789224625)))) (node (node (node (node (lf 1597587) (lf 4501537042519412064306) (lf 1597587) (lf 1597587)) (node (lf 12416491657) (lf 16912449553) (lf 12416491657) (lf 12416491657)) (lf 9371810785588751483038) (lf 1135028616763637916)) (node (node (lf 1712273) (lf 8389500989) (lf 1712273) (lf 1712273)) (node (lf 1450033) (lf 128655746220096) (lf 1450033) (lf 1450033)) (lf 127008023060679) (lf 57731139018789)) (node (node (lf 119309428007063) (lf 3211553) (lf 119309428007063) (lf 119309428007063)) (lf 105015777091751) (lf 15906480331) (lf 136905372803273)) (node (node (lf 10805829789) (lf 17046683653) (lf 10805829789) (lf 10805829789)) (lf 9224218816401005428890) (lf 4353854987594686316566) (lf 62129856929895))) (node (node (node (lf 581639) (lf 7852564533) (lf 581639) (lf 581639)) (node (lf 10994520702001000833058) (lf 136349643374616) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 869299194305118368) (lf 17114587343)) (node (node (lf 46730922074131) (lf 4686022498755334094910) (lf 46730922074131) (lf 46730922074131)) (node (lf 3557187619) (lf 14630469716) (lf 3557187619) (lf 3557187619)) (lf 3837319128084159954952) (lf 1062975421309026468)) (node (node (lf 50031738740763) (lf 3211601) (lf 50031738740763) (lf 50031738740763)) (lf 66524279136281) (lf 16040730831) (lf 131407411962059)) (node (node (lf 12013854883) (lf 688135) (lf 12013854883) (lf 12013854883)) (lf 106115557187757) (lf 66526426882073) (lf 132507192058063))) (node (node (node (lf 9887797121271134814212) (lf 4464643554372395663416) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1053944579064422562) (lf 139650057355316) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8338874188302428700867) (lf 14832836817)) (node (node (lf 30238247673875) (lf 8389599345) (lf 30238247673875) (lf 30238247673875)) (node (lf 1482805) (lf 125358956118106) (lf 1482805) (lf 1482805)) (lf 128107668971721) (lf 1071984270166999206)) (node (node (lf 10805813403) (lf 1187845) (lf 10805813403) (lf 10805813403)) (lf 12953526453) (lf 14027432137) (lf 59930565189677)) (node (node (lf 15369347237) (lf 16912449543) (lf 15369347237) (lf 15369347237)) (lf 9298023808194401632412) (lf 1794139) (lf 9372022478413690945710))) (node (node (node (lf 1433745) (lf 8255266907) (lf 1433745) (lf 1433745)) (node (lf 8707709976289488486564) (lf 12482936890) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1026932878448541828) (lf 6913024067)) (node (node (lf 118208171532435) (lf 3178765) (lf 118208171532435) (lf 118208171532435)) (node (lf 101716973625493) (lf 138553901154406) (lf 101716973625493) (lf 101716973625493)) (lf 120410416439491) (lf 132506789404901)) (node (node (lf 3468267126628559306774) (lf 14362001413) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 4501284809600976371738) (lf 14698569875) (lf 139104127639757)) (node (node (lf 127005338427555) (lf 688145) (lf 127005338427555) (lf 127005338427555)) (lf 140200686117051) (lf 9224371956382669815962) (lf 1085498367919390896)))) (node (node (node (node (lf 73733) (lf 1859795) (lf 73733) (lf 73733)) (node (lf 15637881009) (lf 98966247473176) (lf 15637881009) (lf 15637881009)) (lf 4362592317) (lf 52232909938719)) (node (node (lf 3025491222364862709779) (lf 139105067180221) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 132503030849709) (lf 139650862661696) (lf 132503030849709) (lf 132503030849709)) (lf 127008023109831) (lf 3984965149814424109092)) (node (node (lf 101715631349897) (lf 3227941) (lf 101715631349897) (lf 101715631349897)) (lf 105015642742935) (lf 14832738501) (lf 9150666052579048063176)) (node (node (lf 106113677893785) (lf 10200743943) (lf 106113677893785) (lf 106113677893785)) (lf 35738222026797) (lf 122609976533143) (lf 69826438324327))) (node (node (node (lf 1630343) (lf 8121147479) (lf 1630343) (lf 1630343)) (node (lf 129204361732267) (lf 102266661453876) (lf 129204361732267) (lf 129204361732267)) (lf 1597507) (lf 122610245099679)) (node (node (lf 46732801155093) (lf 140203773386943) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959840803) (lf 16107044948) (lf 3959840803) (lf 3959840803)) (lf 110514274869385) (lf 4353927054535982596166)) (node (node (lf 120407060603027) (lf 3342701) (lf 120407060603027) (lf 120407060603027)) (lf 66524816023577) (lf 14966972615) (lf 9224444023324234498218)) (node (node (lf 1351717) (lf 14630469639) (lf 1351717) (lf 1351717)) (lf 103916399665309) (lf 66526426767385) (lf 140203773485287))) (node (node (node (lf 1286277) (lf 16711876792) (lf 1286277) (lf 1286277)) (node (lf 7315234853) (lf 12214501430) (lf 7315234853) (lf 7315234853)) (lf 55531042021443) (lf 122060556402896)) (node (node (lf 47832446984211) (lf 1729451534465237056) (lf 47832446984211) (lf 47832446984211)) (node (lf 33538661834773) (lf 136354072559706) (lf 33538661834773) (lf 33538661834773)) (lf 8560262138234951729288) (lf 1071983720075411622)) (node (node (lf 10805813397) (lf 10201636888) (lf 10805813397) (lf 10805813397)) (lf 16711622837) (lf 8855378520966094717072) (lf 62129722662989)) (node (node (lf 1368103) (lf 10200743953) (lf 1368103) (lf 1368103)) (lf 35738356244535) (lf 121510733439131) (lf 132507192107241))) (node (node (node (lf 1695879) (lf 16980599019) (lf 1695879) (lf 1695879)) (node (lf 7449468967) (lf 126456320278586) (lf 7449468967) (lf 7449468967)) (lf 56629748359235) (lf 15504023779)) (node (node (lf 7895918115861830975622) (lf 3162383) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 828761849185206420) (lf 138554169589866) (lf 828761849185206420) (lf 828761849185206420)) (lf 1053955576194228418) (lf 136905372803303)) (node (node (lf 14966595743) (lf 15301640197) (lf 14966595743) (lf 14966595743)) (lf 138001528627387) (lf 4280059004650550607940) (lf 132507057823917)) (node (node (lf 11879637157) (lf 14630469649) (lf 11879637157) (lf 11879637157)) (lf 140200686117039) (lf 51133398294557) (lf 1007733))))) (node (node (node (node (node (lf 1204357) (lf 974947) (lf 1204357) (lf 1204357)) (node (lf 11879637129) (lf 15436226662) (lf 11879637129) (lf 11879637129)) (lf 140200551866543) (lf 14832853197)) (node (node (lf 139273) (lf 17114816699) (lf 139273) (lf 139273)) (node (lf 11745452199) (lf 139650460008506) (lf 11745452199) (lf 11745452199)) (lf 56630687948871) (lf 15504007363)) (node (node (lf 3246771085906328846344) (lf 3227925) (lf 3246771085906328846344) (lf 3246771085906328846344)) (node (lf 30239992635415) (lf 138555109113976) (lf 30239992635415) (lf 30239992635415)) (lf 6241755211) (lf 15638257865)) (node (node (lf 14966579351) (lf 15704563818) (lf 14966579351) (lf 14966579351)) (lf 105015911276699) (lf 4280059004650550493204) (lf 9298240007368016167116))) (node (node (node (lf 1220741) (lf 8121131109) (lf 1220741) (lf 1220741)) (node (lf 1044936279761125512) (lf 10201235480) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 106115691389089) (lf 14967070935)) (node (node (lf 10403111059) (lf 139104999932092) (lf 10403111059) (lf 10403111059)) (node (lf 16174686381) (lf 126457259802696) (lf 16174686381) (lf 16174686381)) (lf 8486466157489704943750) (lf 128108474425541)) (node (node (lf 7969822186296669536392) (lf 3326257) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 855784546461073558) (lf 5436465223) (lf 4501501009324950700106)) (node (node (lf 2617548835) (lf 12214919222) (lf 2617548835) (lf 2617548835)) (lf 68723570860077) (lf 999917328870719638) (lf 69826438291535))) (node (node (node (lf 7379382255801213173892) (lf 7986798679) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129204361715875) (lf 119858847760436) (lf 129204361715875) (lf 129204361715875)) (lf 14161584323) (lf 9371950412022486253726)) (node (node (lf 99516339626131) (lf 1148555359906676926) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170899) (lf 125358687682646) (lf 12148170899) (lf 12148170899)) (lf 119310502125705) (lf 128108608643271)) (node (node (lf 120409073868947) (lf 3178881) (lf 120409073868947) (lf 120409073868947)) (lf 136901614297269) (lf 12396576851988690042896) (lf 1941613)) (node (node (lf 11611185315) (lf 15436144742) (lf 11611185315) (lf 11611185315)) (lf 106115557138589) (lf 119311441666201) (lf 140203773452495))) (node (node (node (lf 1679533) (lf 8523849851) (lf 1679533) (lf 1679533)) (node (lf 15906218155) (lf 128655075131446) (lf 15906218155) (lf 15906218155)) (lf 112713432342723) (lf 120960776274080)) (node (node (lf 87421443301523) (lf 3219847) (lf 87421443301523) (lf 87421443301523)) (node (lf 4279914871868140961812) (lf 131956697071716) (lf 4279914871868140961812) (lf 4279914871868140961812)) (lf 58829979639883) (lf 66528037642343)) (node (node (lf 14832607389) (lf 12483338298) (lf 14832607389) (lf 14832607389)) (lf 16711622809) (lf 5704933395) (lf 132507057873125)) (node (node (lf 11745419427) (lf 12215001142) (lf 11745419427) (lf 11745419427)) (lf 34638576148511) (lf 138003676356763) (lf 132507191877809)))) (node (node (node (node (lf 1335431) (lf 811091) (lf 1335431) (lf 1335431)) (node (lf 12416589989) (lf 16107315312) (lf 12416589989) (lf 12416589989)) (lf 7084410014100092207262) (lf 139103053766813)) (node (node (lf 1187977) (lf 2072701) (lf 1187977) (lf 1187977)) (node (lf 16040452263) (lf 119859653066816) (lf 16040452263) (lf 16040452263)) (lf 127007083520195) (lf 8634112179769926238370)) (node (node (lf 88520954929301) (lf 3277079) (lf 88520954929301) (lf 88520954929301)) (lf 4353710855362368028694) (lf 14027432139) (lf 136904835899593)) (node (node (lf 35736342749209) (lf 16644087928) (lf 35736342749209) (lf 35736342749209)) (lf 9224227824150620029098) (lf 4353854988144777773078) (lf 9298226494919463764140))) (node (node (node (lf 73735) (lf 8389566549) (lf 73735) (lf 73735)) (node (lf 58827831877675) (lf 126454038577176) (lf 58827831877675) (lf 58827831877675)) (lf 106115288670369) (lf 14967038159)) (node (node (lf 14161240211) (lf 8523735135) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 138551887888456) (lf 1466419) (lf 1466419)) (lf 3246987285079943315464) (lf 1062977070778040516)) (node (node (lf 32437539397651) (lf 3162443) (lf 32437539397651) (lf 32437539397651)) (lf 66524279136309) (lf 14027448523) (lf 131407546245323)) (node (node (lf 12013838499) (lf 12886007872) (lf 12013838499) (lf 12013838499)) (lf 68723570810925) (lf 48934106603545) (lf 132507192090831))) (node (node (node (lf 237573) (lf 8121147481) (lf 237573) (lf 237573)) (node (lf 1053937981860438178) (lf 131953475846196) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15235342531) (lf 14967054545)) (node (node (lf 810733704834072708) (lf 8523817073) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12550824099) (lf 136353804124246) (lf 12550824099) (lf 12550824099)) (lf 128107668906181) (lf 131407143526599)) (node (node (lf 981886983818403986) (lf 1089543) (lf 981886983818403986) (lf 981886983818403986)) (lf 12416639129) (lf 14027448521) (lf 62129722712109)) (node (node (lf 125905692565667) (lf 16107233392) (lf 125905692565667) (lf 125905692565667)) (lf 139100905971885) (lf 16711884953) (lf 8855513644349823500462))) (node (node (node (lf 647185) (lf 8523833451) (lf 647185) (lf 647185)) (node (lf 12684992677) (lf 139650191573046) (lf 12684992677) (lf 12684992677)) (lf 918844288368394372) (lf 6778806339)) (node (node (lf 118208171548823) (lf 3178761) (lf 118208171548823) (lf 118208171548823)) (node (lf 103916265447603) (lf 128658296356966) (lf 103916265447603) (lf 103916265447603)) (lf 120410282221763) (lf 62129454227529)) (node (node (lf 4228112407) (lf 13422862408) (lf 4228112407) (lf 4228112407)) (lf 4501284810151336230938) (lf 14430134467) (lf 139104127639781)) (node (node (lf 15503581351) (lf 12886089792) (lf 15503581351) (lf 15503581351)) (lf 106115691405495) (lf 9224371956933029675162) (lf 1085498367919587536)))) (node (node (node (node (lf 1597603) (lf 2056419) (lf 1597603) (lf 1597603)) (node (lf 15637880997) (lf 16912621692) (lf 15637880997) (lf 15637880997)) (lf 9371810785588483047582) (lf 1826911)) (node (node (lf 1543675923) (lf 8389369917) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446957) (lf 131954281152576) (lf 62126769446957) (lf 62126769446957)) (lf 118211393151171) (lf 59930162274341)) (node (node (lf 88520954912905) (lf 3244321) (lf 88520954912905) (lf 88520954912905)) (lf 105015777091735) (lf 14027432133) (lf 16712081641)) (node (node (lf 106113677910169) (lf 17046741118) (lf 106113677910169) (lf 106113677910169)) (lf 9224227823600260169882) (lf 119311441748167) (lf 69826572574827))) (node (node (node (lf 1122439) (lf 7852433461) (lf 1122439) (lf 1122439)) (node (lf 10994736874783114616866) (lf 138548666662936) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 869299194305052832) (lf 17114587295)) (node (node (lf 46731190509587) (lf 140204578824415) (lf 46731190509587) (lf 46731190509587)) (node (lf 3557187603) (lf 15301640276) (lf 3557187603) (lf 3557187603)) (lf 114912455614661) (lf 1062977070777794724)) (node (node (lf 50031738707987) (lf 3342673) (lf 50031738707987) (lf 50031738707987)) (lf 35737953542169) (lf 13893198023) (lf 131407411765419)) (node (node (lf 12013887651) (lf 1106004) (lf 12013887651) (lf 12013887651)) (lf 106115557187741) (lf 66526426865737) (lf 132507192058031))) (node (node (node (lf 1286289) (lf 136904835801273) (lf 1286289) (lf 1286289)) (node (lf 1417261) (lf 102266795671606) (lf 1417261) (lf 1417261)) (lf 1613893) (lf 14832836769)) (node (node (lf 47830433718291) (lf 8389599297) (lf 47830433718291) (lf 47830433718291)) (node (lf 31339638579237) (lf 126458467762266) (lf 31339638579237) (lf 31339638579237)) (lf 8560262142083443769540) (lf 8781695141208057757862)) (node (node (lf 10537361557) (lf 1089553) (lf 10537361557) (lf 10537361557)) (lf 106115288703129) (lf 132505178579145) (lf 68726792478797)) (node (node (lf 15369412773) (lf 16912539772) (lf 15369412773) (lf 15369412773)) (lf 9298010295745849426076) (lf 122610379350219) (lf 1974385))) (node (node (node (lf 1695889) (lf 8255266875) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 117660227125306) (lf 1433647) (lf 1433647)) (lf 1026932878649892996) (lf 6913024035)) (node (node (lf 118209782145171) (lf 3195149) (lf 118209782145171) (lf 118209782145171)) (node (lf 103915996881045) (lf 139653412798566) (lf 103915996881045) (lf 103915996881045)) (lf 129207314800843) (lf 136904835916005)) (node (node (lf 10805829787) (lf 14362386518) (lf 10805829787) (lf 10805829787)) (lf 105016045559987) (lf 981902380672499858) (lf 139104127639725)) (node (node (lf 127005875298467) (lf 1187924) (lf 127005875298467) (lf 127005875298467)) (lf 106115691372719) (lf 1810525) (lf 1085498367650955440)))) (node (node (node (node (lf 172037) (lf 1859763) (lf 172037) (lf 172037)) (node (lf 15637815433) (lf 100065759117336) (lf 15637815433) (lf 15637815433)) (lf 2398355985748246003744) (lf 69825364451407)) (node (node (lf 10134659219) (lf 139105067049149) (lf 10134659219) (lf 10134659219)) (node (lf 12953460911) (lf 13422461000) (lf 12953460911) (lf 12953460911)) (lf 7896134315035445444742) (lf 4280113054993776934948)) (node (node (lf 119309428072601) (lf 3162407) (lf 119309428072601) (lf 119309428072601)) (lf 855785096552530086) (lf 15906480325) (lf 1925227)) (node (node (lf 10805813401) (lf 10201653272) (lf 10805813401) (lf 10805813401)) (lf 35738222026781) (lf 999917878962176198) (lf 61030076833871))) (node (node (node (lf 1122313) (lf 8121147447) (lf 1122313) (lf 1122313)) (node (lf 102815948431523) (lf 105565196386356) (lf 102815948431523) (lf 102815948431523)) (lf 4765294659) (lf 140202699612367)) (node (node (lf 46732801187861) (lf 140204511707358) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959840787) (lf 16643981396) (lf 3959840787) (lf 3959840787)) (lf 119311039013063) (lf 4353927054535982596134)) (node (node (lf 120409073885339) (lf 3285391) (lf 120409073885339) (lf 120409073885339)) (lf 11511308769138242404376) (lf 16040714439) (lf 8781713157805590528170)) (node (node (lf 55528894275619) (lf 14630838362) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021045) (lf 14564384969) (lf 131407411994831))) (node (node (node (lf 1417349) (lf 136904768684216) (lf 1417349) (lf 1417349)) (node (lf 7315365933) (lf 117659958689846) (lf 7315365933) (lf 7315365933)) (lf 46734412161093) (lf 999920078052524192)) (node (node (lf 47832447049751) (lf 1729450434685173824) (lf 47832447049751) (lf 47832447049751)) (node (lf 29140480991253) (lf 138553095848026) (lf 29140480991253) (lf 29140480991253)) (lf 8560262142083443769480) (lf 1908841)) (node (node (lf 12684894365) (lf 12080021509) (lf 12684894365) (lf 12684894365)) (lf 136901614280857) (lf 1728595) (lf 62129722662957)) (node (node (lf 56628540137507) (lf 10201735192) (lf 56628540137507) (lf 56628540137507)) (lf 35738356244511) (lf 121510733373595) (lf 132507192107217))) (node (node (node (lf 1433759) (lf 16980599003) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 128655343566906) (lf 11879702699) (lf 11879702699)) (lf 47834058006599) (lf 15772459235)) (node (node (lf 7896026202252887867526) (lf 3211535) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 846776247694688404) (lf 139653681234026) (lf 846776247694688404) (lf 846776247694688404)) (lf 1053962173398221003) (lf 132506789404873)) (node (node (lf 10671579287) (lf 15301910628) (lf 10671579287) (lf 10671579287)) (lf 103916399648939) (lf 3394597273064513765396) (lf 139104396091597)) (node (node (lf 12416508069) (lf 14630920282) (lf 12416508069) (lf 12416508069)) (lf 140200686117023) (lf 68725718605853) (lf 958563))))))
set_option maxRecDepth 524288 in
private def p2478987 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f6631784910b492f263da86d2978707dc1914bbf930a1d444be4b2384de01a24c4c35f10b525d60ee832292e30f8c18449638f5a22fa4afc4830d8125561af885c8b0f075c38686b0800325c44c68bc30002161c5ff49538f02252e1e788a492270f441e78c0281cb20f433986e7009f120c35e40018b0e25c44c68975122625544af833b009e254c00f801d0002252c086816b01c9257e19d882b003e00744688bd892ab25c44c6833b10562fb2489c971131a2efc4b18bc912d2034c4af897517ca0fec4ca8955129a0fe41fb808505820d04191801b03d22c8c46788c9131226442a982ab079218bc17c85a704062dbc3fb490983ae1c3433f87670d61039607281931212250c4894bc992e226345e18971131a0cf44ba8587003e00745e48bd9932a04340c6863117b220ec42a88db0dd626245f1896c979325c4468898c977f25c44c68bc301a6161c4b8898d12be2f244b4833512ea25544a68c5b132a2f6c4c8887b177e260431888bf11860a443e383ff01092efe1e4883f177e21525edcbc912d20cd441f8975003e0074086863110aa235436f898917b631744c04c5f86aa30225edc7b3118a22fc1fe881710322f6c36a4c5d831a0cd441f885511aa1bac4c4896d0ab62e6262dc58712e226344af8bc912d20cd400f801d021a063446788c91312264462cc3c918af0d545ee4c038efe01a25dfc355177d2f265e1833512ea007c00e88d1132a04345e48bd997b226025e4c335107e215446d86eb13122f244b64c0185860ecc17c490586aa0aac21848ed80e223b44824979874a0dba4b8c97901b6258c2c389711806257c41b8c00970f20c45c34c55903e1cf260ec56d18392ede4c08bb712f925e64ba85c112f1314e409858292f3034c2c3897512e221744bc883706ba257a628c4430941313e1a3885e92f3008c00f8978989b0efc4544c0f828e0e5a2c3cc0f0b0d312e3bd806898930f244534c47910e311631888c2976f008c0108bb698871dfc3fc4c418ef61fe261fc779114930f63bf8c1a98770fec5f24c398f3230de33586bc8d4719ac360469d8d3a1ffc3514c0587de301261ac1f10da9300e6018bfe98670d4442e4c318a7e1fda617c643185b1f1c45f4c2b892a1b4a5dfc6df0dd61b8c5df4c2983e22f1a613c28d0109309623c86bc984720dc5bf4c21868e217260fc35910b92fbe2df85a092f3160c5f7855f12f2307631385a08b0f161c4c64c1b8f0201a260cc36310b9305e38a8858982b12542d24c138f3a1b12608c2b90611303e2d489710b7225b4606c71b10b124464a1891098171c6c5e245878b7625c22bfc57f1002161a604c2ab0871301e1df8390980b0b241904c03868e216c4b888330e2225f2600c023003e2ff25ffc023003e25c45fec5610b052fee160834706412fe631c84f70be92fde3c2806897eb1c145f9c36310b52efe4b68bbf12f92fc63d988c097df008c00f8b9c97db008400f82b105d12fae44383f516692fa643f85ee97cf185c2d04be585820d041904be38b7e156c3324be18c6216825efc63d0b4d2f76155843a97b725544a68bdb0c8619140424bdb92aa25342d3849d0da202141ff88c497b318c446b88db132226245ebc87b179d2f5627c85f497a70d8c5e8c2ab04512f3e3d988be979b185c45a4bcb879601a25e4c18d0b7e156c332863111a226525e3c2c106860c8a5e2c35d10bd2f0e414897097830d540eb8222977f253400d81d705f2207c16382c50d6611a400c4bbd904e1a7a5ddc63b0b4d2ee624086bc976f19ac34f492192822482176c34d10b50b8e171880305d92ed61a0832297671ecc36d4bb1869a21725d7c6f710b12eb63b7887d114914b6243858d0a5a1af25d5c4790b192ea61ac885a974f170442c4ba5892a1b62496c94112592e8e41488549743211c2b48619090e16325cfc341172d2e762b1858297371ecc3fb4b998b7e18c43324b97879210ea5cac2c1068e0c8a5c9c5c117231bf442c4b8f90f62e361e488a4971720ac42a4b898f3e1af25c3c2b3074a0b925c2c83308c61a7a5c1c66b0d352e062e7885c96ff21d45bec56310292db62898b6c96f71acc358851f0efa01a25bcc6b30d62147c2374b6f8a7e2dba5bbc7c90a7e02125bac24b0e892dce0f587050db12dc63da808496df0a440424b6d8a2a228a5b5c821070217ba5b4c23b07252d9e344882296cb1ee445f4b638e921a625b0c0df01ba2d7e0ef81e116572cac0024b5d816616025adc4090c8a231a5acc391031217ba5abc1470bdd2d5623186ef0d312d4e06d830a96a3036c2c74b4f88c62d362d5857c967700140e08b3a969715d42b98018969318340344b4787862cda5a2c73d0e8a09cc28a806891ff0a340dd48f791fe239e02a88e711ed2d0e3ca86be91c323840024b418d1613e43a14b3f817202fc59ec00516770154470894311e92ce6376869a966f1ddc3ba8068966b0b0c1d98390966720ac1724b31903e2c72597c4950b3d2cb642386bc965701c4472894511fd2ca647f8070964f0ae440a4b258892111439d4b238ade15c400c4b2183d61b6258fc0f10b452c760f886d89637072417e4b1983ae1aca58bca4b0dce293a58ac33914b12c4e55c86e715792c465878a59067228ea587c32f066628fa586cb0d15d22bcc3708b00961b2c3457186e715cd2c3637186ed15e1) (ReplayFast.packedGroup 6 0x35561d984189a8727ec4fb86170bee350c1b389de9a971c3c4f985ab1a41350e6a18d4913c52d464258b509a8715846108d4b06be279c4ef80db0b5e163a080c0d313ee27ec2b086171a8627dc2fb86170202278c41b89fb1aaa277c6abc5af19a13556048808f00ae25646aa80e906a6033c0954d558122023c039899b0206027c1b3812a820302440478073133635546ab8a13184204041af812a9aaf034c6a989fa9aab034c4fd80731336027c0818c211426354e2d68d518ac220f42c74d4f9a82048a6a6c0b3017a0bec4f14d4b907a212c509834713cd35262d78d3e9a8f01cc02b80af02953516039899b015603f26a1ca13107a16b42c74d418166348269fc83719a134f604a80930f5a1da43fa4d3b88c615f2695ca0b198e257c3368d2a9a731d4434d4d378c56198a663c95f141619b434d8749141e1c5466389f29a6b15842be4d338f261af2698c093011e0d446564d098b963422696c575029134262d48d0899a719b43a4869a998f257c505866d19a61a6c5058095012601dc03a8747198e1bf43ea87f499a734b4679895f14160254049885b0dfa281c2418b830e8e1fd43c98cd29a5f1e4c45f4d2d92be282c33688571a57331c34d4d29869a279a693c3510645349626d84570b05348e1ae885a9a4315842c04d1f809e281a68ec561102933b636f86fd19da281a68dc1f70db934660fb86d89a2f21fc30488a69a2b17dc2c04d138ac6160259cc8271671344627e85f49a1f21ec4524d0d90f6228a666c827199933b62418cd58f3a1af2611c4630d41257e505866d037a257c5098cd5184633b2684c9f713e6158423185829847257c5098a0b19aa34244f78c2306ba278a685c8871181308e42b8329037a19b4049808f06a20d9c11289e713be0774158830d0612036c1ed83dd07c627ec4f58a1b110e27dc461863b184627fa684c95f14260d8c66a895f142606f4505866d19d9341e06d8cf585720c2a676c093011e088411581dd0dbe1c5c3828a0f1686281a66accd512be284c0de8a0b0cda342450787491a0e1fec67a89e7109627ec67686989a0f1c1450388471a0d34264af8a1319e6341e2e089fa99eb024c0478351045533564af8a13037a024c04786df19aa283c67989fb0b8a27cc3728a0704562e6c1a88a1b108a279a66ac6df0126023c37789f3045617141a88cf513f5257e2d48cd513de257c46b8a1692bf16a466a89ef104e06f4505866d0126023c6838d09140e1b8c42a8329067a277c11085c30b9a07744fd895f13e534264138d0910aa0ca41998d0113cd342636f86ed141e2e6c4688a1a9a0f20e441d883d1436281c4fd887b11b6283c3d98d058c6222fa680c093011e07c41104cd5837a282c049809119aa340441c883f1436340e4f3834919813406413866d012602440478d0106520d541a4885513c6279c36f86e30dda0ac41128a07141e07745cd830914360f6c1f48437077227aa680c0930122023c110822b03ba1b7c42a843b0792278c1978ce313ce286c0f88a0719ff1e7435f4cfd868210ea66ac1bd141619b4348805b00b2285c3c78093011e335441d883f140e279c0f88349044133564138cd5012a024c047885506522354110822b141e077438087f5140e1e4c35f446188c21a6267dc3dd061533e643f864699ef19b43a984650d31331e04a80930e8e1d246634cf59096279a679c843108e286c5038cf18dfa2e6a677c877164d33b62e289f308c627da675c881071d33a61aa89e299cf209c33687490dda1a62472c94511c923de47b807099cb0ac41854ce38126024419c832f199227ba5fec0bd17f9338641d885499bf20ec371885499bb077435f4cdb86720acc1cd8b32973702540498b9a99b307c41934cd78f661fd247ac8f500a9335604a80930dbe1bb46634cbf90de21dc65f8a1a99a719b404a80930e8e1d2450787f90f661b7c35e8a0699a31584667c0bd0b0133363788cb891c70cec5c548e191c62382665c4830b19330e049809110aa235c4648329066a330a664ccc113cd331e3fc8a0e998b1bb45074cc393de279c50d8cc187f610e265fc3f513d532f605e82e699771d4465cc4630d312fe6444856d17f132764118451193a176c4514cb78cda32d63a88698925f250c4974cb3888a144423a4cb18cd619b457987ab15f531062ac8c40815302a407d4caf869232b60f8822897970f345e54cab8a36145c3574ca98ada1852653c7b703ea1b52652c349063d327e64f8ca38c221e0c4514c9f97ee327a650c1a10c26198264fc8a3114a184c5e54c9d96da13ea64dc8bf11860ffc5b74bc9893a2f2264cc52100d2184c3c74c978a3a11ba64ac5c1158d324e2e585c11541324628e8474991f1edc3fb4c8d812202544fd85c10cc9322e56386e11591322602c805b012a1e3c3fc4c8198fa1e0c3c28c80990f260c4bf8c858cfa1aca641cc7d0f021dfc640cb4900d231fe1e688a698fb228c45283cb169112fe2d084bf0b4d31ee0bc8185086d2d263078b4898f314ec29787f698ef0ff463ac7bb118931ce1fd8c7190f6230a637c361034604a2636c5cd0cc931ae1e482fa98d3124c3694c678f661b4a632c7b716e1318e37f86d4974720f45d14c1b82c2148460d4c61855610ca62ec4690d65316e15087f698071fe414287ee97ff079c1134bed83d20c8a5edc8210641)) (q (ReplayFast.packedGroup 6 0x37446ae4cc38d52182450b88250d5222146ea8a0f020202540488665117e16a42df85c30f6627cc4ef8a0710761bac66147398e720e5a6eec0ad0291376e3de88be9bb319ac6ebc75b197137566e888d5142d374e1b084309ba318243544dcf85a6208a6e6c3bf081d34a669484389b9715a46c04dc98dc2210461c4dc78cfe222c4114db18dee1b526d5c31b1045369e04a80931b4d1aa635481011b17025404886649aa321ec45f4d4b8586208a6a3c07500ee19fc33e87ce9a8b1de404a80930e121fe2354c9ff0202015c02d85f70b521aa44fd8c8d0b7e170c50989f70c2a27cc4ef8db10ac62e7c6a28a031a8e352c5cd8d510f6633845034d518bee16a44fb85bf13e6170c4ef8db10202158c5cf8d451406352c5cd8d51141d356e33e81d70df61aca6a8c85511b636ac4f74d4b9436352c6a6c8cf141d352e41c8b9f012a024c3bc8db70ff1351e50989df173e36c44f98d4b1a8e21ec50d883910a9351e50989f31a8e352e36f86f31b16283a6a3c9df142636c45cf810110aa20e445f8a1a9a8b16a469d46a98b5227fc2fb85691aa2284c2e589f713e61aa45018d1f906634ea64ec7b30f7a283c505895f0dde334a354cd511426016c02b86150b9627cc2e789df13ee16a44ff81010d521fec3ff8803106e278c5cb89ef193a286c43d88bf11860f6c68f89e701b60cc41854d1f8f260d1c42d86df0dee347a64ec5690c362d444f3834710b61c244698a0e8d533544509805b00ae18542e789df13ee27fc2b485a90bee327450d861b19a2278c6ac8b9713be162403a80730bee0d1c160885b1a9602cc6a682fd113e0efc3548823082a35145fd4c9d9aa2284c2e789df00b6015c30a89f70b5217dc64e8d5b172f024c0488359172d327602d80571aa2284c30a887b020222fc2e789df13ee16242d4807500b201dc2fb8c9d13d633444f182c3077e22943bc876f0f9e19f44118d47072a093c6e2c013002e15da64ec87b0202230c2d4807500e617dc1b5840f193a34826dcc2b305cd327643d8101117e01d402c8077016602f44f1834705820bec17e885b1142074438486f70d52327412687430f9d35464ff810100ae016c6d88d510c36286c6dc86149b871c2c3fc4dc18cda1a6a6dfc6fb0d5d36e643d8db9117d36f66af86e7141d36ee1858b61061135c61948ce31ae2278a6dcc83d0b5236e42e689f3173636f41948ce313c635c44f38d9313de236c6dd8a0e9b7b27cc5cd8dbc920324040384db98b52277c5cf8d6b173e21ec41e8db9118536f641e88549b771e4c3d98d9b1a3d36e61ed83fb07ea279c6dacd0713d5359e24185909aa327fc6a88a1b10e2359c6d8883d0b52233c46888c9141e27bc50b8db51b6f1b7c42a4db5812a024c04887f91b1622843c9843707b622d26d7c6f50d5d359e6a88a1b0b5202540498091065236dc4fb8b9f13be17344f988cf11a2283c4f7843b11421fe43808d66973f0cf419a833b13de279c5cf89e29aa3015c02d8daf1b6a185436f85a90126023c5cd8d5f13ee27cc50785cd11b61b9c4ef89ef140e32bc4f380db1aa136be4ff85690b5204041948ce313c636dc43d8d7113ce364c45f89ef067a236c4ef8a0f0b9a36bc4f94db780ae016c30a4db59b6220f42d488549b670fec4624db1905227da6d7c7b31b5b332c5034dab907e31cc4f34da98ef2343a6afc09501261b7c6af4da78ef21fd25cdc6df0dd61bcc5038b9b141d344600a81471a2136963d688c69b4706f434d4da1812602441fd8d9f869a10e26cec3a51131366e3d987ad140e19cc5054d9990d222626cbc2c3072136561f789ea9b27024c0488cc09b231e546c7c6730d79363615882e49adb35944114101820218c46b64d8b812a024c3fb4d89812a024c37e87f69b0f1bdc3e94d858e8e1a626c1c5c510bd35e605e82e89adb286c08089f70bee192431389ff1ada284c42e885906ba278c6bc8a0306ce1c6c4ef89f31aff02f46bec5b908c615fa6bdc2b1102935e6387870913e6283c41b856311a627bc1b289df017a16e42c04d7588c61a726b6c5f713ee35b450d81010c4e27fc2b188711aea278c32488d113de35e44f3832f056235ec4ef8839105235f42db89f3119e283c6bf86ff0e16281c5018d818cd620526bfc0950126023c03b807509be1fe43fb84950ed21f526bec839012a024c04888550dbe233c50787f911420d8421d4d7b905235ea6bcc8290bee35e44ef8d7b8b76333a6bcc091011e35de078834b025135ce4148d729aeb35b450d809111a2233c4f78c59141d35ce2dd88549ae3024c048832906662e5c4f74d6f816616125cfc09301222e7a6b6c10100b6015c31386149ad735844f74ccb908e332a6b4c5611a75359e6a78a069acb004c00a868e998f1b7c6634d6388ae15f26a7c8471a8715846654d098dbe216c1b3835d1a12277c05e89e2820327dc4fd86490202350c6a78a1313de20a42d68d631ac3234446b8a1b1ac2285a6b1c091011e0ca419e812913bd358641e80950126215436f88db141e357e3fb87f90f661de450386e31405353e4fb89fb1a86284c2d68829020217dc02d80571a9e277c6af862b0c2a356c049809107920d5421d4d5f80ee01cc50d86470c1235764648a169993024c0488329066a33226a7c5ad105202440478d4e9a87350c42e4d5b99a2278a6accb5113cd) (ReplayFast.packedGroup 6 0x3a7e2ac86629837229460d88a691fb1dac3b6806880e323f40384e9d9c9e297461c8abf107e218454f8ac3110e311455985b11d3a0ca41aa8b8b14853a7661c8abf10c22a7c5618887188a2acc2d88e4f14ba20fc4fb89731d3a2b0446a8abd055610cc1d98a43065e2e2a74ec887077210cc1528e769d37099c1274d8f8906363a74cc0a105f53a5e30d8e958ad21632749c1650cbd3a4641083909d1f196c3fc4e8d8fe2146c3fb4c3998722fca745c17d087130e67278a5d1cfe2acc4258861153e1c443828717156e2ae455e84831d1630e45614e8b890619ac42588871a662302740c2b11096036c7404e7f86c639862e0885c988f1c4442f4b7195820ee421b855b1c9a066c6478b7090c3393c52e886106520d8c55f836106aa290c7308abd05561c645138c47158627dc4b9855b0ff239fc744c8c9158139fe1dc8c3d1cfb068421b4e619c9e2974430832906c62afc1b08a2706aa290c62388cf1585311e415883f1cc2311a472c8e50009315662a838e9cef38ac4534e6587722292724c32f10a921867278a5d1cca212c4308a271cee2afc72485b5066a215273bc71b10b539862da88549caf393c52e8a2708660ecc521832d1be610e40c6839901b61c6c73b8e7d1cfd2186730804512e617340d1812b1cae10d22e8c71b0ba22182743c1a308713a16127838e9d0711e43694e81865a0c3273fc2b1045606f41724e7d807e042a73dc0db144d39e602284e09caf027c72b4e778b52217a73ac1dd061919de42481df0cee1afa739c8190b4139c660e85a10ae2052a737c24b071d39b60de8b329cd711a43574e698ab61fe2732ce65157e311c7258ac2988f311c5594e678ada208a732cd831565398e0cd81450315398602281a31cbf17340944e53808a31ba727c34905920c7c0f88ab91c9e2afc72986df1cb6218455b86e50b962a7a729c3491c9e2afc72d8e53157a397638b885a9cb71c4442d4e5385920d24602831f03ba07c455c89f7136e07b47298ac31c862ada6c1c71b1b05396638d88609caf0ecc1db80ce9cab18bc2cf4e4f86920b2418f81ed180a26dc4fb8e4f1586394e44388c1118615040c380849ca315a455a4e4f8692392a726c55b0fed392e46788c9157a2b0415583b908653926413882b156e290c723c1d7180135b623686ae98970e5c1c7815916891e263be8c4a8f0f1e1c0338788815f02bc6b64e4591121cf2721c66b10821e6435f4e4183e20c7a71fc2b907d20dba71ece3d108a212c5694e3d94be210c5374e3b907a20fc52f4e3995ee210c5644e3783ee0c9a71ac06500c61e2a719c5eb04e605645b68068882720043fd8e308823104c03f84109a331a2468c4e3181b616cc2c84e2f893e14c429f87f29c5b100c5b74e2b8c22184c0344e2980ca019c1e94e2785fa0be40b180ca9c4b0fe407683209c4722144468a869c432b844438a789c3f212470ec67310292de65bc8e1b80561aca70cc66b197137361e48dcc9c2f19cc35f4e158572384e1ee83089c231c5c6914e0f83961ac2706c8330af9382e2b18d1e9c13331c5534e0790921af2613c03b184d38163dd84071181380e42488149c030a843dd87f69bff1c2435b4dfd881a230a6fdc717174d37e62b685ee9bef09ac1e94df585660ac452b4df3906e20d455b4df18dca1a626f7c1850b4d37b62b488149bd717bc2f8845109f937a6335866d15dd33be4258cee9bcf24fc54148fd928623f249fc2b31029244e22284fc921f25fc4898a489207374450b82f114261aa40808a071206286c44288d5117e1ecc50749039ba2285c17888c91425038603880e1120624fc4874de585660b926c9c3291ae2364c4f34de3880a0c9a6f0c8470b1934266848d2a85e31aa430482f09bbf20b44188a0313c637563848ba887170ac45a942f1942e32341c58a07108e1aa40808095012217dc4fb86650b52173c2e589df13e6120c6ef8a0f0dd2378435e86690ce6282c4448561012a024433285a90b9627cc6ea8a030e220bc26f0c7930f2a1e645058a1b111222fa6efca07108e15842418dd514061c2442d859101b60d444f34dd5905e34ea5a5c5db10450e2e080809501220e2c4f985cb0cc90e2e646810116961aa44448ddb1436182450b8dd50b1201d402c899b00ee12a41c587ab1196283a178c82f012a024433285cf13be216c4ac899b0b0215f405e845705e2278a1c5c68511121b4c24f80170ae613e43a285f5049a0e2c4114dd5991a17dc37b8703140627cc6e88a17105a27dc2b08b4e99a3158468f4b4b94162d2c36f86f70dfa1c0c5018a0f13e619b43a489f7198f20cc65c4b4b9696216264ec2c910452d2e3548609198e327433e8a03191a285c41685cb169627cc6688a0e998f32346ea89f6993b32346e88a17193a1bdc501882d198d32766e88a170d52040402c805b10b62d2c3c68ddf110a22fc64e882f13ed32764ac805b0b96327450186af0d6211bc22181ff0db132762e58c9d13e5377e02d80591ba21e345078a1700ea01dc3e886d3191a16244cd80770b9627dc4f9849f105e110c3578a0319a31bbc6954b4b90b6285c2d48c8d012a024c2fb87f70f66286c2e789f713be20bc66889e3119a0d644f742f18d660bc40e88b4b1045375637b8a031066331a6aec7950e4d330e196830a991b330c50981011919330e4fd8cc31436))) (q (q (ReplayFast.packedGroup 6 0x312a789ca670ea2298a788c18302953c3e145828f03753c360fa86dc9e17092c47e873c9e13020c29c8f078e8a272c1264f058dfe1b4a781c86d10d229fa780c03d0072168a77fc5b316a13bf629e84a69df721ac4348ad899ff19cc4208cfe9df30f841f48a589de73bcc77bcaff0ea22bb277ac18302913bce57f8eef15d932d66f48cb49de3255c4a18eef8cda1a6276fcedf15f21d445734e1b8052386a776c029004e0bf2775c68d1dd30b144114ee790da219c5434ee5830e03f2771c18702053b8634386d29dbf1d2c3ad8ae49dbb263c50980689db7001c00482d29db328ac06d8a609daf03dc1904dd990d621b453c4d1184c21cf2641c2d3007200ec1924c1380ca0522603c029004e0c024edc03d00761b724ebc73b13961e424e9c4f908a9273e387885e93971cec1338744938f20cc76c49c390663b5a4dfc82f1bb126ee4468d10936f16ac6a749b390fe320a4d7c841182500664c58018935725dc4dd49a792e626da4d1c96b135d267e4b289a69327264c4d9499b931e26aa4ccc9971345255e4c3899e92a325bc4cd494f92c226624a6c95d129925164c18944928725fc4a1494192ce250249dc97b127524ae4408c06810b2564042492792b224aa492c957124d00de0128036805b253c016401b80362492023c025008d010604380408087021c0214041805e0102021c02f008502164a8808480230044042400f801e0212006c00d010900664e78018937726ec00c49b7936e00624d7c9af0031269e4d380189367275c00c49ab93a600624d1c9db0031267e4e58018933726cc00c4999934600624a6c99f003125164e380189287270c00c49419356006249dc9bf003124ae4cd8018924f266400c407b80f6006203cc079003100f601e8018807700ec00c4037806e0062016c02d003124964a6801880fb01f400c40398072006202ac92b00a9247e4958926800b24ec00248e9928223a248ec941123924364a0890c920f250448348f3928223ca48dc945124923ee4a2891a91f3250c48f405591f60152475c8f900a90016475800491d323a40024b758d1a222c5ba4dbb909236ea76cc66d16fd33b64218cec9897222c6254ed78dca3862296c8470a592d860188b6096bf00cc5af4c1b8122306a717c03d1c5d02be05680ae9bb31ba46ec4d73867635ca688c5751a21326e01e8c9a98ab222c62a4ed5909638c2487c779121d32260498c8881cb1e540724c138ce6304a769c881114d3b4643d88a68ba30d9c2e84e438dc2390a716c03d1c5938de1658e369c4b0d2c7124c078586301a767c8831bb5329e3448ca699ef20cc67b4ce38652338a5bbc03d16ed038e01880e2832702240c941918112064214cc08b0531070e01081c2838b00840e241e5806607920f1c03303c5122601a84888a8f02342a34ecd90f62d925b9c68916e5010600e80408a9302342a44043803a010a060c01f01812dae40d8b6a9d970d646004e4786aa391a764c88312c5314601e8c50992f00ac64b4d318e0a34c2648c02b192102a601c80a8894f00f4253449f807a127a251c03d0945129601e84a4894300f42504473805611ca5adc88716b5157604a855c819b009c06640cb804e032a067c027019d069604881a4808f00dc0234b6f807a2dba07dc03901f503f601c80fc81ff00e407f41038072040a237c02b08dd034601380d0855b024c15641fb807607ea5a0c889168111d6015847488e300ac2384477805611da0edc02903b5244e28889129c43388c7104cb3805632ca763c5b516a13b161648e409d7b01140944e5789ee17aa632c54b09b1218643089b713ee0fc41f980851d7a395c1558c650e02154c3fb4ec3893a1b7275fc6630cba068c2e94ebd90c20fbc52e83f5158621144db89f707e20fcc04283db1572395c1558ebd06520d8c1b0842706aa2afc5138a4311920ac456085530616036c559862f0cc6199430985a91d7e2e2a75ece57055621841fa8ac313ee25cc72e8ebd157e23245608881077230f44524ec18906186c2b48de09d7f27dc4b986df0dc639943c48ab69d7b0edc0d0843a9cbb0d8c72e4ebb91020ee460d843a9d7313dc39d4ea7833a10ea752c5410a661fda732c7f10a6a1fe272bc86107ea2b0c4fb8973157a233c4658abf15820d8c44083b91c9621744538e2b0cae09b421d4e4b9102399261fc4f70d0a1efc39d4b71808a137a589c4f70a85218643082ab054a2af45898e4b13ee25cc46788d515862b0444383b91ced2c4e43082ab1d4d218658988610dbe27dc4b98bf3157e2dc454f86f3157a30fc56188c9158222041dc8c1b086d2dc643086df17e62afc58989b713ee395c56188cf11922dc455e4e57962626dc4fb88871a161f1c3e48ea4987f1ecc6854b139572218436f8e5717e62afc5898eb9158623245608881077230fa75cc9b713ee221c68587bb0f723a9646186370109395e7528a9f10c22adc3718abf06c6360c72b4eb788861b6275ac19b08713a9643086eb0dca3a92759c4950b7e135a758c04502553abe0ee84790db13ab60ea822a9caf174472b8ab29d570d8c754c5cb10c53a9e55e886115722c4c3708ea5957e2adc751c3631cb53a760ea86b09c9f055421a4e4b97ea2afa61cc46d0d6d21867278a5d10c22a7c61c8abf107e3a74725832906c20d545138a430b7a2e2a750c5691565) (ReplayFast.packedGroup 6 0x2c69f8b6b127541fe177805f00ba0b241a683d29a7f206c45088a705de25cc4bb856100160024003835106ce2594169894d20ea16bc4cb8cd18c362d42450c00b0012001c4508951169f172c60648a192e625dc003800b0012182449d88a119a225fc41985610bee2d3a668c9730ac2206c40f802b00160024030800700523f4c359870f0dee1c243b786df12de251400c89870b56120c33987951bc2185c30d899711860c4c7038964914325dc4b98007001600242fb881f00c200a442e85a90b9e172c4a6896f19a225fc7e988a1180e34fc4a74cd190ba16a4668507d8ad2332a83dc837102941e61ee9058a0ef1c0c24f50759036230c6a882910f26207c02f802b00160024030800700520b24204837712ca021445287c70f721f0c4a289870f1619cc359870f0dbe25bc2418e06a0e7206c838c3f5118541be372906d8cd62cb62418b2c9a6734cc45f506b8eb60062834c05f00ba0b0c1af83d5180d419e7d181c1037e02fc832c46508ba2cf2783c7bf1e0d418e0768120a0bb002c00480071db60bbc5c0905d129941860c0840ea0bf002400383c907720b4a82ecedb12ce2594157800b0012001c60383c912d60f74198905d20b218c44d5505d92ca3b6c60383c912d6259c1ee885b10ba0abc410887b001600240038d5111860a442078081030a416c4d585c50b4e1b24250505b866241664258b52a0af0694328817b118541563ca8b2c9b8307046e050538ee61dc4034505180ca018c3c7504f908e1642826c71509c1412e2418ed4a09312142438b2aa08f0f3c1e880689647229445186b102ce2c8a822c4830825410e2b085af1fb941062ad84dea07f110c253503d8ab6199a81dc3ad05c940e61c88265072d40de0bb865ea06b365c1ca82891d3540ce0eb86b0a0632044172502f82fa0692816c887080a0e3a815c671056a205259dc1bf16753d763428f5ca0530d1c18f50279936167a812c837074a0b9a811c3571801408632187c7118d407e0bf80faa03b07c41a88226a0371c4c02284dc968719cc5a14f079036207c7835019801e004401c5017834604aa80ac5bd153d404e3d586d4a02316f42d98acea01f199c215885ca01b158c70e500b8c221824354897317962a2a6d3c07700ea1f546d350098ab2199a803c1a3069604aa802c44308dd400e15487f4a003068c21a4f738c4e3dca7b6c5ad1ed9042605e81089eaf068c1a58f569fff0cdc65e4ffd8a5e15727fdc27307a53fe62258537093d3fde30988a69feb198433385330ab93fce43e8fe30ede0bc44514f438b963d0a7f8c22d06d93286793861319413fbe319862f1ecd32360488095191a198a5fbc78317ed3fb60d1834b08693fae7f18ad9130e32027f1cfe31fd319fc3b7802900561ad26c5cd8b0122025408086669aef068c2e18d769ee718247b94cd58ce63352650cf271ec60f2c715497b9942001c4bd86090ada3f945f4819b02913d8e43e8f629fcf00d40188590990321fc6404fe58c12189c3304fe390fa2eb41e68c9e9fc319b45b14fb38cfa3eca2fcc5f90af93f7e2d68abc9fbb02f42c14b2f8b7e2cba7dac2cb1f693f6e222851108e13f6624184ac9faf23cc475456b8ac615f223dc47b0ad53f5604b80e29e7f21f479f4fd38d621ad4387846e8ad715ac2c64fd1859a0b2c4d14fcf8cd220527e6cef50be53f2e29b84fc9f733ee42f54fc98ece1aba7e3c6690d7d3f162ba82cd10453f0e37a867d0ef21ac27e0cafb0cda2ba27dfc0d306153ef61658fbb8d1a208a7dcc1830be53ede0fc86dc9f6b07cc18f4fb38df230aa5edc0f117b63d4a79fc76f11510fb61cd836e84b7096c1b643eb87da0fac594416d85723cfa09cc9e3001a0044007894e813305b404c81389f63003c4cd4faf93ba042e069810a9f5b1c241764fab85521fe27d4c79d15e5000600f801d000204227d3c0f1024d3e9629887ee9f47159c05c85809f4319b45264f9f949e1e645254f9d949a1e5c5274f9b90fe229c452878516913e6623184b09f2f1bfc6154f958ce219bc4724f93836609325f3c0d317cd3e467ba8b3718f93e3e2b08ad29f1b2a741ee8a6e9f170e6c1734f8985960b344cc4f8781e23e162e384950b453e0e0fb849d1ecd3e06096836e98fb21fc63e4f7f8b8a3cb27bec3d3114d3dee54a8797152d3de63368aca9eef077467f4f7590fe183c63f4f738ada38ca7b8c5650cf220527b7c68d048239127b6c5610b1d0e8e15983a31ed702fc1734f6982fa10da7b3c011001a00ea284c7290a121caa7b2c67d0dea1ac2719c87f114e228c71985ee9ec72cdc4524f618a72244a7afc32905cd3d763d586d29eb71bdc6424f598aca159c4704f258b923c927abc0f102493d5650289c511ed3d4e07885a09ea306f466d4f4f8ef21fba7a6c34b1e9703c41904f498b060ba422b81bd19093d1e2b0858c9e8b19cc6774f438e1e21627a0c36510c53cfe1f4830a9e7b14fc24f4f3b8cfa1bdc3694f398cfa1aba79bc3ed07d623da79ac81f06413cce1a9885c9e63034c1904f2f826e2cf2796c70310b13cae336881493ff27fc008800d001e24ea794c87310f22b82793c87d1146229c1e68b369e4b0d9442e4f2396da115428f851d11453c86232857c9e3f21cc4388a789e3b08f43a04f1b8c8619140084f198a6614f426f4f179e02113c2d14f158496)) (q (ReplayFast.packedGroup 6 0x22fc4608189214e25fc85788d70dbe1b8c4c98983215a1b540f78084a173002c00480070ac2269a857c00b0012001c169899b10aa25cc31885ad12ed429e40f802b00521c34359509da14242744b54e1ba14225ac0058009000e0b4c4cd90af11420ca470d90a112d622840058009000e0b4c4cd805f00ba235c4c98d0f214e0bbc1bb83d29c37002c00380090f662514169899b107642d440f87dd0fbe386c4bf86e310aa002c004800705a6266c01580250b5213844b985b712dd42de26d8950a16b002c004800705a6266c40f802b00522094413899312fe1de435a50a1914242844cb905d0f761ee404283ff214d42ce4158814a0bb206c0058009000e22fc460818907b60c4c76d83fd12ca0d5c042894d0c8641744bb50a18016002400382d3133620e485088a1065200ac01280291192264c4b98829216a261c85987470ef225fc3368ccd10aa254436f86e30ab6136c4c182ab044a1b4472650b3903642ca85ac8a110361da4859c8a50692417a850c00b0012001c169899b0056009c01285a912e616dc2dd85ad12a225744d5855b09b2068c091859d0cc9427e3d58f969d17386c4bf48a18016002400389a71142206c85090b5132e427c76d88c111861eec3dc87e11d16021276dc3f507f63b6a84fd0a1216a265c85b90b3213d42de0058009000e0b4c4cd881b107e20ec4cf898307f62fc2859cd0f20be0fec853509fa16a265c84f90a10012001c00588a1129e0b4c4cd805f00ba42cc197899f05560b241fd83d7086542ce859800b0012001c1698b8b133542d60058009000e0b4c4cd8839214242cc450894f1056009401482ab21321c64110896f0b6e21540058009000e0b4c4cd832f0676267c4ae83191d0d42660128029213142ce01280290dbe4262858c55b09c142be4688996a15706240c18392a143002c004800705a6266c450896b103642744cb88d71326429c850895d215642b40428e0508163b6a856c6351d9942ae0138025033242a60c28120a14f206c46088c3214b1eec3dc90a38c6e0212850c81b214222fc76687bb010a10242068edaa143002c00480070c2e18c431a863712ee021483f840b133d427e0058009000e0b4c4cd881b12b200ac01380250b5216dc2dd85ad12a225744d5855b0256311431884d903322dbc45f509d8016002400382d31c0f23444cd48a18016002400382d3133622844cb8e0711a225aa84cc2ab0455381e0058009000e0b4c4cd88a1132e301c1e488c913252286450863111420b044b2800b0012001c169899b1036208440f88c3117e1e4c3d987bb0f721eb44a28085130e061433985a10b4e11e425084c51c3625fc3718e06914322840058009000e0b4c4cd82c112ca20fc40d82af004e00944bb9099118622fc3dd87b9010a0ffc0bd818512d60484199909b96a6253284cc97711420b044b28027004a001c771905d12ba049c84bc651024142563dd87b9010941760058009000e0b4c4cd883f055e036c19a830a91430b044b282c312ce301c0058009000e0b4c4cd881b07b60f741f489a3132e0f2446088c313261ecc3dd87b90f5a20944a28085130e1914320867312ee24ec2b48cee85a70b4c4508e1112c10b4e450896105a6002c004800720ba268c848c5c1183d417645089610582424460382c300ba017c20d83d520ba265c0058009000e424e4698018a12322841ae8960a11f19bc33888e091430b4c5d3908f0e3625bc169897308c61b7c0038009001622844c9883710361c144a2866b2116253405e85b90d321d1c45185f70afd422e2e4906986ce2172450c00b0012001c45090690e362542834c8a10e2e1c140058009000e00644b99069211625fa813c81b104218c4813508f8e2225fa7d3c027004a3e9a846c8cb0031422e4df8944a1130eb41734d3f86ce217a450cba705a7002c004800712ee0b4c4c98973105e34fc4a78e19129a41a44bf88a113161c5c42c85cb210f25bc2319042a0d3207c01580290e221aca450c009000e002c69f894f12e638644a680bd05a6264c41788a1055e41a4173507397ea260a834c0070016002416989931a7e253c1d28941075a268c1cc88cb132e41cc1fa83630c6e18d4219829f010938661b38b809a7f0b4c01380251a7e25742e7906906be405a69fc2af12ee0b044b280db1096228416189671a7e0d6467d896a9a7f001c004800b05a6264c161896710da0b044b28977055e216c42e85cb12e625bc2b08d3f12fe1bdc82589449a7f20bc2b08d3f0e0a260a69fc84b1b012286003800900160b4c4c9805f00ba0ca469f89610586301c1ea8c1f0b9625cc4b78e5b17ea38444bf88a1128934fe1948d3f1702257269fc0070012002c169899306520cb419b899f13460bb472d8bf50e361c5c4b9897f128a25bc450c9bf00310b4e4bb881b00be01740058009000e228445188a712e61d1c69f885b10ba1b7c2e785cb129a25bc169899f05820b244a783d3106e396c5fa897f1c322512842c66b0d31420e05e9079906e0b9a83ac4830ce64152169c81b114e0abc181905f12d60cc41698961058641e44b342d3860625cc0058009000e0b5483f82d30c2e2dac83a893b0c36265a83fc561210134fe69f8617103622844538007001241fc4b28973001625dc2b08367129a42062d78b509a7f001c004881b1142229c177907f05a6) (ReplayFast.packedGroup 6 0x41ca80bc66d0ce625fc5d7898288430d942104fcf8016002400385c10b9e172c4bb9087129925ee45d800b0012001c2b08563135624ec2e0862712f522ee0058009000e269a0a7c967022a259445d89611f9e053c4c74fcf822a23244cb48bb932e002c004800711763b1e464899a917742e44cb83e9057221140058009000e3064274c5c10b9e426c4bb4421804e009480b411592ca0b4c013800b0012001c014811520ba42dc4c98ec707b622ec1fa83fd07fe0214274896105fa108417f44e9800e002c004863f1276190c4bb8569109614f44b3886d057220c485c84e912ae3f3c78444e98572205418486690ce6077436e8982888311042744ec7822a23044b2800b0012001c82e90c91336185c16980270052221449d90cb12c20bf41ab894d0c6225dc2b48ec6a197221c02f805d216e0b541eb80070012002c4c9896520ba43244cd86170c6a18c431b808512ee25cc83f895d034610dc15190c4a193001c004800b0c2e18c485a8977129a41fc4d350b7822a417443d88c107fa0ffc31a8084a0bb04544b2800b0012001c82e8d51132541760048007001641744a790b721730cbc196898f216a257285bc88f118a0ff41ff808507ea259c0048007001641744a782b100ba018445f88852172266c85b895d034618540058009000e198c2a990c591aa006285bc2b1216d42f65a98976a173001c005800907ea259c85a894d216f301c4b950b586ca2e02857c819117d4176169802700520bf417f84211189409e36f802b00521bb43738c86862720ac197883f10a90456189811520170ffc76dc6371185301e05e9024829f0b4c013802921710456442805d000e221c0a788b710f60c4c1ff808100c2066c0c58c0701fe185433186610b9a04542ae87e70871301e003800b00122214441898710f6264c45b881700ba00ac030802912e6185433186610b8216fc4cd896f0aba1ecc3ef89450d6a19cc375897f0ea2331a2c5c3ff11850c4e4b2858b01061eec14587c50f920c4c76d800b00c213f4603800b0012001c81389a69db7261c82e8edb0016001c00489451092017c030900b0f1a431c4a78e1d106e269a805d05d1db6002c0038009128a212420d8e1d215e264c45290c71146253c41b900aa13b20ac70e505d85a6002c004800710d221dc4c990c91281409e0058009000e158c2b090b48627002c00380090f9225143e289870f76017c01580610052205c43d878d0d6a25fc18990268b17259402f802b0012018401480850f72150429f853b0a6a1f1c3e181fb049e4174603858b102e21ec84e458b801600240038019128a42dc4c3805f00c23b6c85e878d218e162c4a750b7805600940058009000e1b7c37490b68b17002c0038009128a19cc46188490f26002c004800707b63a8c4cd90c510560c2c35e885501a6162c2d485a5135543261fa83b9071d431e169802700520f2417f50c585a60ca41978eed12c142f6012800b0012001c01490af13262294461842308420882857c8490ce60b4c013802910d242bc4c78e1d1062258485cc35905f942be424882510293b6e0058009000e0ae476d83f51281301e189805d000e301a84ec78d0d69417604287c3130e00243e3800b000e25143dc853b0a82259402f805d00c225fc3c5905d0626301e4618c0707ea052282ec00b0012001c81388c307ea259c15c88771c3e20b441a8993171a2582813c8490ce6002c004800710ca21ec443899312ce20b45934edb85a6002c004800705720ac44a089611c370ecc1c743138016002400388850625301e2af800b0012001c2fa83139276158c4d342d380be002c0048061000e0b4c4cd83130032236c46789a3132e386c76d905d180e409c3c583fd07fe1f0c0424edb9c3625fc0058009000e0b4c4cd8313003225cc41488cf132e236c4d190af055e0b04164909d18e63b6c4b386310c5642f44bb893b2172417e43c88149c37002c004800705a6266c1898019119e265c46d89a3215e207c4ac802b00521acc7f1898720be0b046398edb0c6a18dc3c980850f92251470d871312a1417e0058009000e0b4c4cd8313003225cc41488cf132e236c4d190af10360abc4b2905f107e229c304893b0ac621d4603902707fa0ffc04287c71c3a2512813cc07103642bc004800b000e0b4c4cd83130032236c4d1905f114e233c4cb88c30c6a18dc3268085050a10da603c00b0012001c169899b06260064467899711b6268c40d8c071181386e339800b0012001c169899b10760c4c00c88cf132e236c4d190af1c36206c410895901ca1af44d58479204e18c462285a70b8631cc0c280a89db7206c76d88c0a187002c00480070bee1824860cd13127542fe4148d20a17b002c00480070cda19ac4ab87bd130542ee1bf824ca0bb42bc40d905f1149301e8578edb20be417460350b5935618ec49d50af80160024003831300320b4c4cd88d513253ff60d186610cc617347fe50a790360fd4850c62b11854276160800b0012001c169899b103620e441d883d132e260c4d58c731db6191432188c10f920212745c1ed07ee0c9270dc00b0012001c189801905a6266c40f86df0dda3a2a450c2490e790c4e0058009000e0b4c4cd881b1142386c84e8839107e265c4cf83131181427670d90a112d6228419490b50016002400382d31336206c40f909d132e)))) (q (q (q (ReplayFast.packedGroup 6 0x6a44c5408588161034042498782220b4c0058009000e236c46789a3132e21ec63983fb214618dc31888c1051e0c7c193834b01f90186088835100c125de43d811100ba354446182910f9e103429a8965834a1992030c00b0012001c4b280191d9e25140308fe9130e19cc42d885d0dbe1c3c4b785c112ed0186030896592ca04427adc85d0b82173c07e4ecf805600a47ad497792ee120c82a4c878b720422030c71100c12596384896186a2216a030c05f0056018401486b70d6619fc3c649598b5a269a487c11105a6009c014834105f913a608883490e1a42620d4c77920e504560d481a705c904461698959004e002c0048007005204544b5811112c23fcc4cd90d7131613a44bf82ff20e6243c84d44e992ca002c00480071fe6266c41f8ecf0b52432c41384e912ba1734643885489d32594003800900163fcc4cd8827107e3b3c2d490cb09d225bc4b3c6f110a913a67f9811112c204544b280070012002c4cd896b11ae264c8698967057213a441f8ecf219616fc85e45278a4e152259ec4591679435e0058009000e3fcc4cd811511b625aa86ad0a31189409e2b0904a9d9f409c3fd8965107e263c003800b0012212c4d58849130621144cb897300160024003863110b22e447968baf1d9e1b7c00c896f12fe261c23187491de1434e169802700520efc17f50d1910e231a274c007001600244b2811512d60f744a083e3132e221c274502782222584169802700520bf4813835d131d428e31a90a2a18321ec304862b0cc2230c0bd81a4a04f04444b082d3004e00a486582ff022a25ac4ac802b0016002400388d111ae236c4cb8993131643044b98e0710aa1b7c813897f121e1ada703c00b0012001c2dd85ad12ba26ac7038631212a3542865c11112c20b4c1948eeca187158c2fd8580a18320a44b94ff3822225847dfc2d3004e00a41ae82fc9dc7034c7714f7d8e021b5267dc2b1065633ea6abc8751029053e48e81c48223053c4ae811512d6002c00480071aae26ac2e181111326235c46c8f7c9c0f170c0138025033203bc0914111822a25ac4b28111132e0f8c42282b106563efc0a7895d000e002c0048d571356170c0138025024e04444cb80070016002408a896b029e25741b38e069efb3df44c74edb8522105a088c14f12ba001c00580091aae26ac2e1863110f6354446184e9052238644cd8edb218204440778ff30cc943062e18959004e009409185a503322dba76dc965107e053c4ae8007001600246ab89ab0b860ac408a896b0656009c0128fbf024d355e0a7895d0b12355c2e783671db513a608a896b12ca0b4c02e800b0012001c1ed83dd118623044a086350c6e18ac27450b18492101c1cb4f7d93163dae38b88589aaf25cc4b2884b029e257408a896b0656002c0048007133616b46ab85cd190e2e2a1d5c83707563daa643c96f005600a436f86f10dd6321a311c62308fe1632771c18d0245355e16a8115029e25742c4800b0012001c4cd896b11b6234446b898b132e264c7718199212a354443d805f00ba19346ab8f7c9dc7009c0128009000e00a409181031dc601fc0c28bd70cca23140fd87e30fce089284dc8d71325409e0058009000e409c378898b12a200ac012871921613b6e0138025000e049c095817902052fa6382885e829f001c0058009022a053c4cd8be90bee0b544b5805f00ba002c004800711b6234446b898b132e264c76883d31aaf21ec8568e05010a102476d4be980160024003814f133620ac4b980bd0b7643040038009001604544b5814f133625cc46b899310560b5402f805d10fe182446889970c56345c1e98d57135615b4622837b17d13fce29a80849e230eb44188cbc89d33c44042828b072d053e4b282b1022a25ac19588bb106e02f4173814f12ee3fcc45d85af017a20dc08a896b218613a27f9c0070012002c4c9811512d60eb4418896505620cac65e8972829f25cc0a785f7017a20dc4b282b1022a25ac19584e905cd3b2e388885889d3002c004800707320eb41cd89931da62502210c7152135053e2e088bb10b202f4388871b12fe35f44b7411592ca002c0048007005204544cb814f09d2263c765894f0562432c4c988810772229c2fb88bb1a2e108449d894d10e2158c6a489ab0b823fca867c5cb10b110862e78420a19b1c5443150cb89d2263c08a89971196262c1b190c98e2e4262274c14f05a6009c01484e912c20ecc17f50b98f4601c2274c115132e2324274509b805600942ad85bf09c141ce0158029216d13a60a7800b0012001c4c98881077213a44a68973017a16ec41589732186229a274c115132e002c004800706c2421c0a783b9004a002401482ab21323184110870107e207ea0a7c965022a259c0a784e920e625744cb800b0012001c4cd899303460024003800b218e253c19783e90572211401380250616034c1b08120a0e7002c0048007134e265c00380090016264c4cd8335218e253c1f482b9108a16ec1849073213542de38686b6a137002c00480071336265c843c8cf003141ce0ee802500520aac112905d8dbe2e2a274c0070012002c0a78993022a265c2748964a02f0fa44bdc2b920b113a600480070016431c4a7896710e60fa415c8845217225ec2748ff38012001c00590c7129e22ec41b8845102a0024003800b202e255c7f9897f0cd6) (ReplayFast.packedGroup 6 0x3c008800d12993e0e158832b06113dce410831f0646061407e4f678ffe40c27b1c79514993c9e17e80a519313c5e049808f044a215c1104cc59abe3312003c007208d3c560038fee9e17001c80c4bf7800e2fda780c00720a53bb60038f629dbb001c7b94b23800e2c8a719c0071c653aee0038f9a9cef001c7c84c7d800e31f2715c0071f05389e0038f669c0f001c7934d77800e3c2a692c0071e2901ee003807a80f3001c03c4039800e00e2641c007190501f6003807c8077001c01d4d0f800e3c0201ec0070079276e00389da9943001c78b4c1b800e306a3c4c0070f11327e0038e2a9897001c6254c81800e320247ec00711f932660038e26987b001c64c4bcb800e30f25dac007193d2eae0038bca9367001c4d94b49800e2d225bdc00716f501a60038068968b001c5a24b37800e2cda5a3c007168d2cee04a80911a6d015e02d805900ae3b7459d807700e601d44ff85690b5220ac2c48095011e174c4ef80bd1a4a338c41e905c967701dc039807513fe15a430b85a9107a2eaa4cbc16702b60e4a4c7c82720ce42fa4c5c6e920e9261e28884fa92ff099485d497382b205224b2c26304991b5e1aa86d6924f032c17f46d7800e259436b83c9124e25cc4bf881b114a14ac136852100d21e2c0b281d7060125fe003892705f209a4715497392ca1b5c1e488a7103621ec17c899904262fcc843899a92cb001c1e48079007600e403d896512e6229c40d8bb511c525ce003803b00720d544b982c1064525ce00383c906aa10ec49389731ec6259436b807900f6238c4528bf70a421e2c13883010346032a4b9c00712ca0f2403c807b124e018c4b7843b0682238c7158c4891c721ec471496f8792109c0b0815d114e25ae40d82fa92cb0f244aec35508651b5e1aa86d691c7220420c48bb82b6052a36bc007124e01e401d803900f60aac00383c91d7610cc21d86d7183630f440d815d05f51b5e68788a510360c8c20c468f8d0a1ef436e457786ba0bea295c0070eee249c59b887d000e0f4473b4421800e3282169c46508ba2cea088c6850f561b5a042c87b189101862ad86ff09b5017e2c8852b0b1d009e003803b00720abc15882b3133e378c4a04025837e0ad4174400b87f600261a48324800f001c004800b0222017c0128027132e01844cd898711a2262c4d1834921b5018601281110016002400380611346172c5d84061804e265c01288d3131600a638a90ce804f00a40128027131e01762e58f2c8053017c43d8111004a10842c4806105a601740058009000e009c4c785cb1e662ec486089650aee153c41180850d1e230446187c52145009e02f887b0222002c0048007130e00a44c589a318e60fec01340258012001c0058025134d00ae3788b8a804b25bc030897f0016002400388bb13361bc4210883d106600ac012832910a900a602f89870052262a012c05f0016002400388bb1336261c4c5802512d600a6468899710f642b40428c71004f429446040258016002400388bb133601844bf86f1084220f402f802b218e253c01288e31299009600480070016017c45d899b130e262c013802503460484088802500520aac110831d087122ee08888bb12ba243e2e78f3291770024003800b1f7e253c030897f08c610842b0883300563f7202fc00b0012001c088899300be25ac46b898f06a20024003800b1326017c4b588d7131e3bb44a7897311b2262c030897f105a1c5c7e7886280bf001c004800b1326044402f89971192263c1a690d880bf0444487834902220fec210858905a6017c02e8007064241cc1eb84351fda05e407e44218016002400389ab0012001c00581110842006445d898f1307170461948bb8016002400388d5130e264a210c02b022200940058009000e10844d18d77129a0d24864909913361b7c4c188bb07f6265c4648e07132522ee004800b000e10844d18111069222ec0128029055608840f690c913363e9c4c988c9132e425486a4fa78012002c0038421134604441a480252192266c4c190990dbe35dc4a6802b1c0f431c471894e9177044416983f901f20c82210c00b0012001c210899311ae22ea4bbc71710c51086210899711a222ee6fd898e884321ec62290ad010900ae088800b0012001c2d4802b12ba10844cd897713563e9c1a5896b11ae236c46889931316265c70388ba92ef002c0048007084225644cd4421805625742d48f33022100ae2d4811100160024003810512e616bc2dc85bb135625444c7802b084225dc5d889a292ef002c00480070032106c46c88d31326265c43d8631188a35444bb87c3010943a61fd8c44a1cf222c34287c1114143963de88c0a1c705fc07e50e18fbe198a86fc701186900ae381802b004a12542e284dc9dfb12842d3496580ba00ac012800b09b2129c77e808112c9437607c8326a1b71c6484c50d98016002400390c92119435e2e590cca1a70a0421c50cb8ad2432a042c0850221432e30d858ea17b154c3f7509b91de0102839c11105a610144438d0b063e230c14790a2a0ab10146854eed85a63bb280ec7052039260e08882d3107620e44c189971fe70fec7204fe98ac21642767c5eb0a821cea60ec283055913a61a580f1180906a607885c3183901860058009000e01844cd81a9132623544c588d709d2268a0d4c00b0012001c030899b130e)) (q (ReplayFast.packedGroup 6 0x27dc02b85cd13e620f4048808f1eda034c17983291ae2338c09089e713c60bdc68042f397362e8a02bca1313ee20a42d489df00ae2e7c177c9e3079235aa03acc8d00e601d403b8dd1167627fc2b480591426025404886630c2e362c2d48a071b7a32d44f985cd13ee277c4148b9f19c1016667c80950122374433186171b1616a42e085cb0b9e27ec4fb89f313be15845cb887b114e0bcc6d6839910f627cc02c8cf1141e340c6948a030dee0bbc42d4d2999e2283c4fb874716ab20cc5aa4d0393ee27cc3a3807500e601dc09c88371a062d545014d0393ee01dc03a8073027220dc4fd80590dee216c1948d030d66115c8214d0393ee01dc03a8073027202f40de82e285e7277c4f989f713f61d1c6818a030ede282c3398a0720fe34c44f342ef85e60bbc3598b79088e208a681c9f708c619b43358a0b140e34f48728a0f0dde277c34e81bd00ea01cc03b8d311e2e279c6e681dd1d0204e25cbcd8b13ee17044fd85610b9e277c2e589f319f202540488dd10cc6185c50d8d03140620cc2318d090ed2283c03a807300ee2e5c8218138972f2e5c46989ee9a13280c23188330e8e282c4af866d0d41340e4f989fb00b201d403b8d450ede1f4468190bb140e3cec36a849f10b6110c0ff86b29a071bdc85d8a0699f302540488dd10cc6362c03980771a06284c2e088a31a1a33e2681c07700ea01cc6e888ab1a06286c46889ef079204e40498095119e283c3fc86df114621fc4fb8a1b107202540488dd10cc6362c03980770c8e170c2df89df13e62e7c8294d039ba23432679c2fd013e3262676c44f09410836193820d0641335e0a38394998b232450d4cbf80ea01cc03b85fb0c5627fa65ac5b11995308e3a389c29207077436046a5905a32d22c6c44908e9018641986ef2149016e0a385f280b3362c02c806114261a1450382f1012a024461140599206285c40b806114260bc445180950122016402d858d0f1619f43528a0710b2308e4fb85c10b96173c33189fb13e6277c30b8561217516364818a17102e018450982f1114616343ee885913ee37ec4fd8d45140620cc684458d9b1601845098903142e308c50d8dfb13f633c45038093012a1fdc38a89f309061b7c40b88bf0c2e35146798a030b5234ac400858c9847240c50b806114263514501881705e2228c3a38669012a023c02d8cbf0d0e2e446c486fd12be1b3c4fb84751066136c61189f2997f01845098a0b115a19a404a809300ea01dc3ea87f70e2a27cc0808ced13f504062e08d8a80c3240c50b81011436233c50780610cfa19fc6d340618202286c4678a0f1b16240c50b88171406374445187470ed2257c4138669012a024c047869b0d421b7c37186f108ae1fdc50389f30d9e0182080c903142e335c50788db13de364c6c58c8d0b5220f40808a03104e331442a410199ae283c646883d11b627bc4818a17102e01d403980770cfa351c33f8a07117e230450581010c5632fc1fd8c4913fe279c09c85690562427266bc903142e205c66b87791ba2228a66bccd7140e240c50b8d5f1a7a205c5018dd1104e228c3a38d8b12be2e0a66bc093012a1ecc3fa87470cfa240c50b8d3d1abe362c50188270cd2257c34d4903812a024c02c805b111e34a450d8d030d0a19f43c789031426235466b8a0e9207340c35c867d1206280c6948a1b00ea01cc03b8d8b0b96323459d85a913ee27cc4ff856108c617ec7064d03940e34a450d88170cd2377c50988d7107627bc6c58c8d1a06277c2e689f713e61bac2418d33191a120c2b08d8b0b52185c6f04c8d93f618c46464d03999220ec04980911a06362c40b8d9511860f6c1fa8db49b2b27dc2b085a91b2943fe41d907d8dd621526efca071a52286c04a809100ea01cc03b82f11b162cec33185c10b9616a44ff861713f641f44f94d958c2e2d42694c669012a024c048807500e601dc43388c9119623345098a0f13de377c1788d8b0cc616a42e085cb0c2e27dc4fd89f30ac2210c87f8139102a0ac469482b1056636544f350ff8ac20d6442d86fd1b5943f60958129013e040a87dc4df207e138287cc34105f543de15587f0a1eb1c5c4b050f3877e0b0c1c750e591064392878c165192e43be00a80caa1db222c1258742a1ab0bf417c816321a943ae1dd83bd00d1436e162868321b30bf417c86b10d66058c28f90d584e601a247fc68d0e5e09c447f8c4aa1930b3c168899ea18f1c145e250c18cda20cc40a50bf8522106404087d0a17716cc66550a58e9232e284cc6830d694256290816700d141ce2f585ed111a05dc0aa814881eb156c37f89e7092a16fc75980f5212a41cc23a8cb30a3e42648528fa70c66197c0bc85a4a14b1ed4851c62f0a8542663db86db05021fca84ac0f513ce1bfc24a85bf0ab63acc8398c9081eb279c37f84950b7e156c759907309be19f47d98bc90db21edc7d386330b4a03d40f58036a0e7005c2b784491dc2167c36c87b71e29419e82e88810c26327c5e583c11149417644088a711460f0c5e550538b6e2e2a823c87d166e0f444534f679ece1a7a818c701203307bc36a4461905a1d842304fef90f630bc7e78fa71fdb19142c54fcf90f63efe3e483fd11813e9e4f3800f001a00444cf4f9b85561fe27c8cee5153623445854ee59192235c54e4e1395362a147098a6c815702ac772494d93be) (ReplayFast.packedGroup 6 0x453e1ff83fd027145363268436a2970aa421d51498c3622d28a3c1890cc5451602b87f10fde0aa42ac8c9f175622aa8a1c1850161284e3a385450fdd086e10d8a12a283270c520513f87d20ae4188513d8aba197289dc8cb149d44e602b8653034223f43fa513783da329289ac1eb044d44ce2e0859ea26307e436a512f87d222d2896c53d184d44ae24191298f3a30da47fc05709f213cc09f814700d223fc03d51278b56332a892c5fb1a69448e2d588430ac219ac24186e5199622bc35e5121890630da88fc5cb06c64332826d04d09be110c648511d8906446e3728c36a23328f415c8a3aa22f144c27e5115830a103a889c5f50bd6056c0a4511195021d6c53d510f814e0522886c057118640a445f510b8dca1b845555109949e290c52589bf1481441e02b800d1e153d8e5278f631495441607580cf0255440e4e18aaaa20303bc2d050f383da0c7a876c66b1a39438e0ee8a0aa187102c84e50b18c8642963e188bea13b1f14460504985221f3a821caaf0ba228da81fc5cb0e36135a818c057001e00440068992894f129c816c4dd09be145c23a502b91b22a2a814c18516dd4096022822aa03f01141144fa3851e35c27c9c0f90b4135c602b8d7080e70cc403946a58e3e1a921c5c32d071537063aa8dc099ab210466a4ed7859a3b5a3e6c05702ae01a23e5c7cb01061f325cdc6ef17350b4e01082d29edb00d48244f5585664092039c84300e5301e1598c069e2f20dc821498193023d524afc84312bd25c642289708717212c1c54f0d866e3c42311c8430c453c2641a902a9b8320d46e04ed38a823c22650c81d19413ade33680609d171edc8184e81911642c271fc82f2185389e42190ca804b20d40124e05906e3e8a1d1c8370745377e3448f0c9baf21cc71f4dd1910e38126dec88121e536de34690ec987f222461f4db586923a2a6d6c2c92059369e1438f9293df14dc4f7497f836e25fa4b2c1ad12c93686053901e9b37015c007800d002225126cac057001e003400889a298d331a46c54d9380ae1f1c5bb8c270db1363605390e29b17015c0068011001e276a6c4c187064d35e60f88af2984f015c6134d71801e389a4b3c3ad066e259a6b5c3b91da535a60de84570d6d35861a083fb063d357e1f48c109ab321fc7334d4d90620eb46a3c32b1b19351675b846e9a7b111c2374d33859e208a2cbc59710b134c61648405063d34ae16080f1068a0c8a694c8371af134262e384e09a0722344114d01837a2e1a67cc2b31c3933d61ad82fc99e3075c674c35505f1338e443882299a70f8c7c14cc9836a07ea662c0b3060132fe125873c977715b45dd4c8d83d20c7a644c013019d318e1ee8cf49747036c5cfc2b106192e6e4168dd6972f221445f4b5387f6329259dc6ed104e334a50dc7b318c5285e5d88f2501f5284e826903f09bd283e059810c941719ac35f4a07858240a2501c881193927de3af88f493e708ac11481ab03b527be22584a093cf15c441149df8ed2228a02bc05713ed1aa61d682b105cd117e13e8b288123186c665408f8fa6391202bc057142e023c0488a1b1192362c2e78a1285e305bc2c74101905e180422f857c812b0d4c42f409386660c3a048c08f00ae285c6c585cf1426024446a8a0e81230244646808f1b1617344f985a900ae285c41781010126281c37a8d691405024e080808f1b1617344f982f10125024602b8a17012a02442fb8cbf0cc5024e04980950fea1d1c4e1870d14050bc60478d8b0b9a27cc646848302021b7c2e78a13107a1e4c6cd86bc820332340478d8b0b9e284c41e85cd13e6025404987f70f261ecc6cd8a0709061bac35e408f80ae285c04981010b12362c1788a130ba623544648a0f1436023c50386ff0f663932047c9df00ae285c1788a131192286c46b89ef1992040441e85af105e36dc4ef8057142e0bc450988c91436235c4f78cc911aa283c6c581010b12174c41e85610b5e20bc04a80930122023c72687f90f5a322450586630d52221458e89e701b6164467084790d76136c18686ad056233a41154b1d87f6230a505c057142e0bc450988d5141e232450d80931b1604042c485d311ae27bc72687ad141621a404a87f90e8e20bc0488cbf117a10dc1cc889885e3362c080856113be16bc02b8a17012a024417885cb0cc627cc30b8b1d1436232c4668a0f13de1c5c6d68093012a1fdc3fc85610b5e1eac6848fad1ab12c7630b85610b5e35642b085af1b4227bc46c8a0f19e236b24fdc6f710b527ae2b9882293c70cc4158807292cf02f4171495f81b218942c742f386923902177c575028e22342f7410193f60bbc0808a1285df015c50b8c8d198901de4108571124d01ce1f18b5280b313e42f540579b1633e43a380591426015c50d8073173e277c2e689f313ee233c50787790ed2280c4af84630de21a72039c0591426015c50d88391b1616a403b8a0300e6209c4fd85bf12ce27ca03bc0591426015c50d8cf90ef23532039c09501223744331805700ee01cc2c4864710fe229c02c8a131b1616a4501882705de01645098a03012a02446e8866300ae01dc03985890c8e21fc4538a1b107233e46c58827073216a442a8d610dda27bc50783b90ed227ac4af8de480af374443d8057114d01d637d8b1c80af01d402c8a13191a374459d80950122198c30b8d8b0b52))) (q (q (ReplayFast.packedGroup 6 0x1f1c76141cd8c6220ec5498d9b2486169c92088190ae2235c57a8d510a6a48cc0e68c9f0cc6229c922c15f0349490e41d863116de354491e5241a42a169c2b88944a47f0044006800f135548f646b8af4a4770b048f2923986860c8291bc1f91c56169a91ac7b91f4513ae27585430a2e1152908c16504e2148403451e5a42203dc8f482c10c62479491790d1118a102c1fd83171e16154c6798d5124660bec13783d502be059c3315233a2ce489c331522f8f761ee478545278962149c25a51e5907647945789211245e47dc918c8d515e948be57883fb11b62a4a916c229044e09a4156522b881648a6160834321e5479690880f7243207c490f86dd093a1674883834323c9489e0b280caa43f1a243438038a43b1b540fc8c68a423484490e840b243d487641e921d151a20ec56492192446489646b8ad0a44721ec460521da42220f441d8ac905820d0490e921f8c6a441a908c83d10762b2490c92111b662a3290bc7070db5484641e883b15924864911520f8a62127a8f4c2c1107a0d14908920f23d2485c07680f124324874785921f00fa07dc344831f0dba0fec29e8a8d2447235c910cd5115a1487e90b80ed241e0b041a2921123d2487478592190d0e12640f886dca43b07e490dc40b063d48663e387c9220d485e8f48345058247fa90acf1b0ade169a8f4d20f107620f45648d2b242a15bc8f45215907620f45649211068a0b047a5840d0816366c32192138b863d4a907d211241e0d14160883b107a03a40628323064210346139215159215c432180b10b4e14fc909820105f948561a282c101d247fa909c12102aa2e5c0a65211907620e441e8ad315ee07c4695520f868a0b0441d8839107a483c5698af71e9634ac07881f903ee100c7159213133215bc90852139a560d141608f4b080607e471580f10ae248462e185a2a41f0d1416084051a620c847a580ed159207e46b887c70c6a434620290d0825f18b4097520d8f620a843f9520b86c2068c0924e498dc63922904c56110862052126c363086610d4152816100d106e643e87410e7606e412650b98f4a42e2903c34b180948161ff88c0a407374446087b9220d480606482faa3ff07c419151fd878e0f140344dbb8bde17ac09f84f300d119d640a86751b7547ee40c881d0e8a272c6d351f98ae615d44a251f790f631128fac83b107e29928f9c343058243528f8d1f114460ccc50f51f1867a0cd452c51ef94620cf454a502f8cce40bc32e51ed90ee21d453c51eb9ee647a60f4803aa3cf220441151e5881607e48b5881b063d478e0cc840d01da062a8f0c1cb0d65477e45388a323bb1dfc0034f3d8daa3cf436c4247848e003a8edc819215e23040c4863507fa003a0e6c821039a0f3c17f51d99032228a8ebc6dd0daa1be424f51d58f9223028e9c3b7076a01a28e8c6f918d1473e45491cd87860f0403451cb914e228c1e18bf6a393186c65a51c7847e0e3a8e2c82d106229228e1c7af0f62003284ac81d165d015e02b9094a1ab015c86a504780ae411a833c05720cd417602b905ca1b7015c86d442180ae1082003c057000d3c5602b8f149e17015c7854bf780ae2fda7f5c0571fd53c0602b8f009ddb015c7764fe380ae3f8a76ec0571db92c8e02b8b229c67015c7194ebb80ae3aea63ec05718f938ae02b8e2a9c0f015c7034d7780ae35da692c0571a49003e02b800e801b015c006401180ae004278dc0571e351e2602b87889c5b015c7164c9f80ae327a625c0571895320602b8c8091fb015c47e4c3d80ae30f25e5c05717952ed602b8bb49937015c64d4bab80ae2eaa4d9c05713652d2602b8b4896ef015c5bb4b7b80ae2dea023c057008d2dbe02b8b6e80d3015c0344b4580ae2d1259bc057166d2d1e02b8b4691770e541c781811175470637f87b5237f124c36d51bd80ae35c40068011001e00f436d51bb8f66286c3698493184d46e617e81c9007146de2d88d66a36b21ec43f8ae09a7319b469c51b384de076a8d8c3c905f6027c36b845508ee019406551af869e3d2a8d6c057000e22948d5c27105fd3ec602b80111f6146a6444873aa34f23047d18326a1b3015c0eb90d8a34b198433285190ab9468e4248d90a343015c3188887188a22fc2048b6f233f167c2d2919d8ae203ea875c05721d5466e0b383d4a33309cc1388300a32f167c2d385c701f540a602b83230db240a436a51958a7615b42fa8bbb0bd6056c887519391aa235c54b4be18b822f828c8d191161621ac570519190ce21c456f518f9606219c582518d80ae0034008852aa3171d0c39d828b0499462602b800f001a00444a0518380ae21948bf9183079e327a8c3c73b0e821a348c2c2890499460e02b886522fe184c776518180ae183430780071dd945fe02b9047114545f654a88d115f545ee7c88b06a2f329c44688a829cef015c73b497786c625da8bbc537089613ea097c05709e601a4305813b0bdd02de38286d4813b239c47280b7025e02725d2c707174945d607b8326a2e7072c787517185a20b3c4a7516f80fe020c8b6c49f002a03f28b5c7c9118d45a633086630b7e1572887c17f221d459e0ae81a4a2cb1bd436a51638922167a8b0c79d1499407e38c901ea2bf011487e515d866a28ea8adc8c914a545661558ea4a2af10342058138a2ab068c33251538c6a2d928a8c7190ff1) (ReplayFast.packedGroup 6 0x125490b5205907220fc0668a6f1c7647d43d9925514b2497440b8c2f118248141fe8fa6a4bb20fc0668e3b107229bc8fa925514b2497491d8c7707fe3e9c3808bc8a4bb20fc0668e3b107218c45375255819a47d471d8839107e29bc46b8a6d248318c45eb51d18cfa4742910c6450c8648840fc9241103e0b2c93686dca48307e419392550b3a377a910c2cd001a07e48ba5215859601e2903c0f10b8639cc2d28c45117e10345b750d181e20d2c1924fd190f620ee3dd88c0819b488441d80cd15713c6e205840d0021320e0f68324907b1c1c2478b3090170d3c93944978e0e46fa0e6c6351aa1033606681cd107620f424b8a45149607c4641880b0d12497c92a480b819a20f40e68497148a20ec52581f1101628fc7be8d3191b6293a641c1cd092e033441e8a451076292c16682cb129e126c92e480b8692320a24bc0cd039a20f424b832906720cec40581f11a622a3451483fb00163294939881b24322302698c1f11906288c078832324ba126c7e84c8383e234c41fd8ca51dae0b2c92e849b1905202e24b833b06720ca406681cd107620f45648a93145e0fec07892071dae46bc6da881b0596320c90a8f1b1935125e41d80cd244220f4564849701e228bc31890d115ea490405e880b0ff643a48448a92a483221c9205233853e0882868c83b107a2b240788a2f017a033440587fb18e62a4c8688f8b14f9434641d80cd107a2b2420291f6892f20ec91080cd107a2b2491984970ae2005431891e90b4212842e1853f145e35448688af52483301c53e44979076488441e8ac9019a202c3fd8497081a191492089450ade168493a8321235e0d245178a93017a47dc8448af4a4eb20f441d8ac9019a10341648a7d23ee170c57a9267980e28ba920c2cb03d2437224bc83b2442033440587fb24ce20f441d92211592033424b840b1b6a47dc91ed23d1525125e0088497242948ce41d9221019a202c3fd92332482499e4a282cb03d2002c1938323152610141a78a7d145e49861cd8cbca48320f441d9221159203342b8924124c219145f75261801a12449305241859a102c0f69174a46720f441d8ac90ade12342df85a2a37f1f1c8df522183e2033441e92212466490446288c1102e206c36e859d064d49060f89267064e206c622523383e2102c1fd840d24664904930925f1efa1b743e380111b2a236c00c525f881a102c919924124c2207c92f5221a4ea102c1fd840d151a48fc46b87c70c6a488293ac1f124ea2b343d98f7d102e230293ac1f111aa236c5688a8d10f631cc00588c10c6e4862939c40d24e303b41924f7d8f663df27aac0bd14e23d5454d526d893600f292ec821103e07c436e925d24cf03e490c5261a3d2190c006525f903a07c486e92550816490490f925d8c62169a92ad0dd064e45d490c921f101200e2928c5bb0b6e289286ec40d21b9033641e883915a60334928856f24c146c6929925c9f0f3e8c36c40758cfa01d25eec49d07f20fdc92a480989361b72066c83910762bdc41e8ad3039a499c4048b0511b62a748d880cd019e03c47c385c3034601940b285a10cce18bc2ae4809a4ce20e441d8af7107a2b4c0e688091f2246c406680cf0696068c0b18bdca36303dc1668d15869247fa427c3ef0721202641c8ac324ce02cc42788090ff6345441c8ac324ce20ec57b883d15a607340f8870124be3e24930899924da45d41a780d102ba058c455927123621b52938d25d21c149be0f883490e0249a2936cf89064603dc4cc526b81ee487a934d02905e5499e41c883b15ee07c40e68a55107a2b4c40588051586497c7c49261133203dc058917523fe04b41ed8349153a3e4446d8b0520ce0fb4543526190723e24561883b15ee07c441e8ad30d122e949308aed24cb1bec931c1cb16f1498641c883b15ee20f456981f10d122e94558884f039a295440487fb08c6498c0789260a4c720e441d8af7109e073452a88090ff647fc1a792619fba28e292fc83910762bdc0f8883d15a6005c343849b174a1b7436c8ab10df61c045768b0511b62a7492f85a724ba002292fc0f9249a3adc57f525991aa2c12927c2830fe946c640b88a6839b20ec41c883d039a2b4c57b91b1249e1674614524f907220ec0e68af723ca20e40e6883d15a646c40c4924f0c5e309a927c839039a46c492c925d10762bdc41e8ad30dba1a1c927525d83121504148925b801a00444cc5259a36220e441d81cd15ee20f456981f70d1230a48f2859d0dba494e2a081890522003a927c99901ee30a28f4c0f70ae2169a8d8d24f107220ec0e68af7107a2b4c8f482c124a60d0c0f88c2901ee487c5d290290df61c0458288db153a0f2492b82f9093a072436e89990a7615bc8d8525787f2309c160834107ee441c191525385822c2c7c888d506820fe41fb8b0524a6127492ac00f2481494e92985a7064615c42b781f71331494e07b831d2496487c36e52518ae215bc4cc524f9072073441d91e515ed49363e087bf220d492e3da87b7220d490e54e923991b62c120e6c2c1039a103492180f92471492648e88eaa48f191407c840d00fe38dc36892150b4e15c403c5243839a103441e883b23ca2b2291dc7b31189479616083431c81073641d883d23ca07346148ac8839b48ec20591e5187647a461481cca483126c24e800d007948ce0fb8689001e)) (q (ReplayFast.packedGroup 6 0x4b74991902aa64f2b1c992d05914594c8e96e8561264323645464f039e062a1443b8afca63b0ae498cc5611c3d4c5603f871926214b9e05380fd25ce04aa954c5730aea01ea7adc28d052201fc9879309102e221443f86dd26324c547ad92a90c2e189c98e84cf10ba4c7e2138666a63b1b7c962912911964c6e56192bd95622bdc4db8ad2a5534c3c65985ed25524c427adc87f110a206c22b86df08223d6c2678c2125793d6e146807f08e600541a88f5b06454c6643f888508ae4c54952d2a524b34964584931791962c0298ac29105064c3c3fa5313955216dc55d531188e611dc00a8c12a61f132c28b8476a61b1c6423b530b80ca019c1ea53098976110c23952bda57a4c1e5858b0311a62a6a95ed2fb25794be697c8a6f10922bda92cc8c924b14c0e9819305904a20c452845998b32127a981cb071056294a980caed161620b477952ef906a1a7a975cedf25de2baa7e6c0cd108a29aa128c251002e3f3444692eb0d061aac97e9301001e05140c485ed122613cc125846f0e7a1be438587d2a6030b3c14692ff848a06ea97ec4070812003a975cfcd04a2005c23a8cb308e6019428b84cf09a6197438d92eaa5f7232c96052ef95fa1d2458152eb8312003c200840707e2091461382cf111a004c8bd8c4d019e4b2c0dd82170c4e040c093902ea597223440e88a906f617ca779cef316154afe95f92ca9f9b005c00992eb102e20743538475196601947e685eaa5d70944977871325d54bde773887315094bd614882890e794bce412882f157d4bae12892ef0976005c22b847519664bb403292eb001e0a448d492f325ee377c38d88a325e94b2e9658b0aa5ef003c148887f0e364bda97cc841108a299297bc00f1bbe4bd66f492f1037a1b7c34f8aeb15da232457452f38026052431585eca5e34ad4575883315812d8e5758b0316c62bf2977c01708e611bc34186ab00ca1444975d2eb25db06240c085ed8bda20642f852eb801e309c9758289103606ea975c013001e309c0a482890be620840dd52e9881a102c00752e782ae0522972d2d5149d4b8e1598978a5ab292c5228a4d13162902128c01725aa0944276871308dd4b86093812902ba033a96cc0cd25b22b3a96ecabd0ac22b32968cabb0ce62ae2733c56d0b3d094673392d50102020c96e841925a218a412852dfa3fa4b4e1a082f8987f29dc2b08a7484a309440408017002630fc96d85f0987f020400b8013103222242f687cb0292019423784bb0996150a128c2cb0d561a0c0418017187e1be40fb846f0376019c12852d18102399c96a801700261c2c237806502924b4c040801300ca052496852dd9cce020400b80130c7e4b5c96dc14900ca055423784cf0996197a96cc0cd108e2bca96ace67010232cc009801708ea01940a492d4a5af221431f85f0a5ab4b44969c6290be14b4640c86290bd94b3e5728ac715c62a942418cd4a57b47147794e39a57a38e456952cd904a209c57552cb90ce21bc57e4d39905a34e28bdcee522f53ea67d48afaa5772b943ce8ae29ccf399c38692baa5932bec3528ae8a58b2abc9628b02a58f0d7417c5129960a2bc457c8ae7159a4b0c71c9128a58b2b4457e898b15e937865668af11bc24b0e5788483155538e64208e389bd337a4572867315c54b0658288cd152d4afe433886915fd399e31492bb2556399a95ec8471c714abe6db91cf8f96150a733ce670d561a0c8e782cf111a005c23792af0a2236dc2f887cb07121b2c0dd4e678d060b3c4468e66a57718a400b847308ea133c28b865ca57318a42f552b785f20bfc1ad80caa55b1a2469952a596062c1c57e8ce715d54a8e5678ac7159a339c56551cf8c7e473c9568711002e18fc23a8cb308e6145c95284cf25454ad6416882f156d4ace959884b10922b22959ca5f108e29928e7c88d256613b48e752b3911a17c41bd88a8a55b4ab431f888d185a1c4c1fa8405111a005c36f846f0a2236dc2f5856d25662c0c5838ad1155e2bd40728afca567464c9538af3155a2bec5808acf2563120c6c852af8d561a0c167888d002e11bc28885170be2150c1c484a30d9a06ea956c63f111a30b438e92ab89964aa6267865ca54f0334535884b159d4a9623a84730a2e12ec2a152a3a4a61972950c4c9253f145c237529d86520cbc1918fa6a5372d7c18452998a4246a294bc18502fe0e5a94ac28d082d44fe422913e98cf2bd42fd8ad68e83205c37e8c668e7f1d0440b873e9aef019403383d696af222c6bb4059911215cc02c43e78aea2d5a1f2c3e507ce2ca27fbc1d706aa0c025dacff7176941f6066833b20f94a4e2d185a10a7a33b2948c6330c5e496e007925aa51f145c28e8666a51b0a7c945c3f708714a261558701045148e64519239114d4a1e4198698907f209c670483991b6235454e8c8116150336066883f107148e66248007153a1dfc91c52858e1a1fba772cee524fb2a644668b08a4eb34d42be85631589480603491fd240148160e4913498db156c63651f58e1a43627f7c7bd24e938ee41182c5058e00f241cd20514d238ec41c8a6f23ea49f47f7928391aa29b2940c81f05f949fe33e86fb0da549f6902925514d1499633e9264a4f7074c18052798b3e168424e80ef220d49de31888c4a4eb220c463525f81d6169a92ec67d0df61b52797c1311e5d495646d8a58a42f) (ReplayFast.packedGroup 6 0x1c341c253a786ae0be29d2ca51017a15fa9bcc8c926f14cce0409332a6870d0c9a153a394ee036c51053a1a3fa3fda9cfc291117d4e761c280ad27371c4c64b5399905620a45215397884e199296fc2c125bd4e560dd807aa72716ec2d68a28a71b4e349c8d1931602236454c538f91aa2af45198d73149d4e3654d8b0711b62c0a9c3c2b91c3d175e2a08010870b0e1444480ad270e175c26981890a3a32442c680171da600429c3c38511124e1c056538b830a060403c82cd01614e261d283a1147d4e1e6598c91002a15cc60953858a3a11da9acd1fd05f5493e148924ea667020c20c53019aca304a8d8d2cd15d220b45834f3f95d22bec3528b06982709442fa4b638102060448985f4870b02b430480ad0a3a11dc648930f1966115c1c28c1303124cdc97886df1e3a1c5438193011bd22d8c6f492eb25e2232c34c8ae69e3b0a0c14887f524b1304e22b80ad0a3a32cc9878c9108ee133c1c292f10dbe3c7438a87031bd2304a78ec3851b0f1c6492c4c1396c64b04332842710b90e1600a82510ae6221431585f484a3056c0c08148815b02b44448c1323621a9c1288f3f07820f0c1bc80690a221d0a128c0ad111246c435392f504a20e1478e81891b0e1c3c7634d879e3a062460980ad111246c435392f5070a09449b493590a82361c7634f1d870a02b48d886a70d56304c02c8f1d09e64da47e9870b24b10e168d886a7182602b499988bd26b239142f083851b8d4cce60980ad23623c74994c71326d14b2e87582fea363304c056888904a232cc976805b1e3a4ca49ac88bd23621504008933325961d0c1bc88a8a66711cc03e899326664e0e38a87030fa54d6644491a90e7e20741c485f2a6530a44592807a9e3b22242f585ed103a0e243a14d878e12361a609c0ad1112304c35392f504a24ca40c48ed30022003478e870f0e1600649ac88a320614d660c4800d11aa3ec2994c0ad1112304c353825100b21c4c78e4e57911215d472b800ca62f060403c85750bdd3c769b48f1d08dd304e056825118254c465849317160d4aa653183351459304e4448cb325da134c60992e70bd63b4c2a0858d00ce461a609ccb31112304c00885f308ea207478ec0672315134e1488f1d230d02b6056888d1146134c388825109a61aac05692a926b24c44763888d07ce4ca49b0c88d07ce4d442f5531187ea4c42954c88d01060a2414192a91226016c2f9807b06f604fc2359360a703003429c805b911a15d402d53118c56101c446935907ce4d449888d952062235c7d840ad815a4dfe43f88a2a6fb294c9bdd07d146d4de65588a5515ee41f451c5377a6ee2b0441b8a52a6ef20c44178a42a6eb387c53e531d947a28ec5268a43263a292a9b9c5a70b3e17246d0537191922b045688af5155e32d62b08cb4a6df1c3492c536d8b4e167c2e18da09f9b03347e68b089d8f18a492d8011001a3b1c81840ad89a61c440564959802200344ac923ea6d71f446c553678b6216b454f4f9d9f3a2952056c0ad26ce49629b4c511088a11ba92cd25916162c1c4678b02a6cf1c34269536598a2169a056c4d304a24d6435380ad0ae615d49a8862b25b617b2056c8850c5602b29b1ca8314a20acc1b7536184ea01a2960d2c125f6236454e535f90522094560495b858233cc19140018002256a9aecabb15662a7c55c898b15794d6e5468a891526262c54b53598102244c97643ed85660fb29abc55d0cc54d56585884115e94d4e041840e815b208c2f785eb015a4d46489844500f94d3e93685a2a6870b0417e51c5a38a4d0a8b0d161149544ae5748afb155a2b3c8958af2a69b29b49a5ca5315a20e2c51b534994de0cbc52a534795da2b4c558912115ed4d163ce88b4a6872bac41a8a52a67b110c24f5339814e03f2964c8c925914cc657e879d15e93d6e5528ae515c62c564c58ac689a7134c58a888d11452c5658a84d319664bb41288f5b26624ce499e933726831c6c239533f801a006299ec88d19660f9c2f585732677264c8468998a67309442698b1526622234659871508e615cc22485f3070e208a998cf5b19664bb4998862924b60034818933391923ec2998c88d19660f9c2f593298ae6264c76389989eb74bc44468cb325da115c36f931100220034818895712861d447784b1589a622346598251255217cc0a38387265201ea587cb0f14d60cac54c4b0f961e2c522f3ca8b06662972269c2511eb6134c45185e6a63f0b0463545e799664bb498486df0bce106420a931f18264b9c95c531fa61e32cc2f988210ae615d4239803900764cc22f3ccb32622115c60985e6a62318fc2f592e78ae615d403e45e7a5ae17cc2f68011001a309c818881d117a255c4a186dd0d49134e7ad930f261232cc99981810bce4c4426784d31826150c40c85e70b3e22140c084150832206c38c87cb0d964c7c19180a720e64b9a609c011001a304c23a53339eb632cc99985eca66f18a40084b9b95da2b0c57f8ab116162c143368b9aa66b0acc9045333910a062420a841910364c3c3148011184e441c23993318646133c98f52a592e622a27adcf5b11464a92997c83310522ba2996d32d10e621bc53f532d950e21dc57f532b819a4cac5845315819a2bcc4208b08a54b01fc6598f5b04a24aa42f993110bd64c54315871b08ae4a92995c843159d4ca62248822a647))))) (q (q (q (q (ReplayFast.packedGroup 6 0x365c12281e704260a4a957c88d214147e607293fc9eb701ec03e807926d5039637d84cb1eb6133c9b4856d28424a842d486ab0aea208408c86df25b2039498191f91336253c01d803900f601f49a851f989961aac7ad84cf25424da4a10870d26d2132c2b684a3111a02b46cb862911864aba072c56d094650842ba881d20ce34340724f5b8df61aac2ba856d1042046426586df25b21c4c9b48f5b260650848fc899b134e253c01d8951007201ec03e89ab0b564d4694e8854a3f34da4265942108de145c6cb86290cb93d6e389846f0a2e15b425193690d5615d440e84cb20ce3434a1080e5a87e1f2c78e8d971336254407291f89b2f208440e94429a6f092c1cb4cf58f2630da42bcf5b15cd1f365488751152904669db8d97099e11cc37d8d97099e11cc35584cb015a1f3402d82c30232215c2e78c98823302b426587cd1b2e133c239846f00ca1aac03386a725421c3444693d30ba6128c02d892705860d6c67a811b02324d4469b899b12a22514072c019135603944ab4d37a84234dc3e58f1d2887003c0f392fea6a336dc9fc803b055a08826cbd35108e61c6c6cb54418bc60e5a6cbd35108e61c642659351111a31349878d9724b150860a29420a6a31c449a852ffa5fe003a493c2c30766408c4935351899622346268e4726a245eaa1fc88d1b6e01f48d4943da7f21f4a9a8c71308de145c6cbc62b0cb91f36161888d0a2232cc87586ab071e365c96581470f9a090c11f93509bbb206c6ee543b83f20c7a894c8cb225150de1f490588997132ca1b9340a8731e6436154378e22132a39ac735104550d65398a7d150229dc4c58a7ea8670bfc17c835f0195377641085f31f723772a18c88521414c1e4109306a73712842d2503795ea2b445578d8f15f9132e265939b206d4f0e0769106a71f4e3c5fe5193a3264f0a265d37f09954f4e2b686270bd54f3657a8afd0f3a4f32808d3d3202216d4550542f8ce63472a16cd71220e0c92a15c1ed06520c92a14c5752725509e0538038899740dc38684ca9f1b3e345434bdf8ada2f7a265c4cb24b1508e0c39422a84b09940dd542382fe17b27c7cf8f15855076316941d0bd9508631685eca83f194c21b541d82ee198a767c8891d9d506e6d085a69d9f13dc767423d847a506614d8274a72b091c9ca5417807200ec004541594aa0ce454e541385820d0c17c541182b2377295cc88909ee4ae29cace451f464e543e9540f95922d4451753ef96a228c29c9c821064e35c4a07803aa6532aac5198a6925863b52265c885015a132c32088c286e70dcc5678abf0b5e28d21b9d393156616d4513423786e60dbc13d8236a5b718ac9f74e4f82b2393a924ca5b19962992265c885206e18ac265857525b64ca42f844cb8c56221481b86a70bd617bc9b484cf0996197c0aa9248a81f20840f98326a81b19cc593540ba5e64d7c58352499bba208a0e1d2490385502654b83dd14d14ffe9ff8a5ca80f0ae453549db9b16377c4ed5405906a0b9a81bd03719224dfaa01c09f007150064138ab6a7ff0f7454553fd8e0e11ca9fdc35505f94fe639d828b0e854fde197833b143d42360069031001e423492d53f5847a01ec9f9c1e703752ff65688ac114a62ff451b53e3838e06ea90ac2cd242940de9e493e3103215d4648847508e64c3c6598065099e40dc9f8c62b24b13c2e785933983da0c7c193834f26714fbe46393e70bd54f8e9e493e2a7db074c17c53eb919629a29f4c8cb152d4f8e9f19258a7cf14ec48953e58c52003a9f1c885192232cc31585eaa7c32bb44138b08a7bf29c41f18a569a1f168c04f8d0ea7bb1a341238e449edf1a341208742828704ec0a180691ede01e29edcad115ea332c55753d987ba29b288ccdf522314f5e190831f007207cc88350378be240dc0a453d587d229729e9ca290b6228929e8c7b70bad3c2e0068f0b1ae20c9a9e7ca8507d229b29e6caaf15ea013c5684cb791922ba465b8afaa79746c477953c98e3211ca238cfdb08e214742f553b9950a0f8454d4b63903608322ebc2a30fe90e26006814886ef324432e425187ba2a42056c0ad0a3a094444693b90ae61114224838916c6175c3558376a78f2bc45558acd14d24b748258a32a78b4f143cc879715dd4f16578879d15f1175e2eb80ad0a3a4cde38d84769e3b18a42a14d038e121c5423845d7a772175c3558251111a15cc1c48b6308921114056851d06ef182c0348823070e0ddc2fa9337164b0a2414182748baf09449dc8d03071311242228573111a1d0c97a8b25071217d40c485d69a0702b43048251111a4ee42b98b63261e11242228f1d0ae6223468153c39606236c54d4f1d9e3a101c31f8010a783298c1978a48a77f090c3a14d038bea0e1c6814f1d831218a478e801096c706245b14f799ef22b1a9dec6a710454eee31d93bb16de22fa9ddc63b1ccd4b2e16192caa77302b49dbd39b19214ed644692f5048639143a184f70fa54ebe0c29106a73b48fc1c5894c98270be418082c701950e162b98889002a13e46094251870a1c449d7939d04a202b43049259031218a4325924f00214ece46888cf152d4ec63058068a75f18ac12853a9958215845685307858a0b1c6874251870a02b49ce80150ae611149d4871104a14b06960930684a309442fa93ad910a21fc92c53ab85fe0be41a280caa753) (ReplayFast.packedGroup 6 0x4ece2b091b6a76320841cb50c9859243229d6c4a10b3d4eae3d882491c894e3e30393b0a65f170c8aa4efd93de169a737c011220e3bf26c3c4f70f5e46a2681c3f11de116368f4858d0b4d31d62e181a30cc1179613783d88b1b1a043418038815b15cc00881450be9016e056805b265e14742f240ad80b6182402d851d265e11dc38d80ad110a361a056d32f00b6147423a8573002a11dc267930f1966340c2fa860b275602b402d851d265e11d42b98d031b0e311496c860b00d232cc2fa92f108ee133c987858d08ae1b7c0a293bf1bd231d4975938d23a64554152843306e60d549c78e6e98eb4bfc63a8010a75705240bb8664a72b2a641d68a509b0f016c28e932f1b0e11da9c1c081270305e48d253719df23e329b0ce2528594d6e88785a6a65f02b4a18932ea68f223441085dd20714d060668af3109229aa997c711265d4cde87582c328654cbe02d860926dd4c3632c8436a6074f6454252ff8f72231296dc03d00721692957c2a923a609d2681c05b0a3a340c99b87111a054a968e983929b1f211c6c75243a5d637a434c4f619be6290c4198a489a07016c3048d029d9f0b049d54d03a7e2016c28e870d2619132e9979401157d016e02d80150ae6111422484cb1d9e340c83986630e224c3a767c87f115217cc7dc8823070225ca681c0ad2862340c02d844508923b3c26586170c4e1c4438d92f125d6115c36f8705263637a47b051c78a821f42895c6290c5a004281bd35b15293f6e55e8acd14d241fc5194f618d324b3a77ac38f04fe10ca778c2a3086d3b3e444808e9a071c5c2654cb797be2a842dc8a2897bf16ac2d78a248997016c2658bdf088a15cc9d685ea97bf016c2228573099617ac43f8885002e01649b085ed002a41cc22180ad08ae1b7c8bd86630cc2340c28b87ed0b5225cc8fe843928464c0c1948bdf26561c34779930310aa32dc5834ec790360d0c17d4e8185560d242184d03886e1fb433144cb80b611142b980150996340c43f85f31f724a92681d3f11a061c649f888851112189c38684570e0246c499586df1de637a489588c927991aae9b886aa9a074fc4265805b088a15cc00a80ad0be63ee477a89730c560554681917a9cdf1a645744dc7957e15845674da5903644da128c25114f5340e31484370546004262ac735161225fe580894f91a62a6239ad3b324851aae5798aad157e26dc56746a791a22a245458a8d196a2a4a265c4cb00b6112444684450ae617cc1c188a88997016c2228449111a023c2b985f3027e3ee400b80ad27e218ac8bd8ec70546132c9e885170ca6474c21b44cb899618ac313932b002e3b1c9f8917b0546185c36f930f0fea1e4c3538467268e4dc489546a7a61a4fc2265c62b002e1aac235806922f63b1c8e984ca8bcb1c1c23b44cb84765062238ca6b07c62a621c1c3811045039629985410fe9023e2b98fb91d9e4fe4008405b87060394265888d00b61c4438d847080b7132c02d888d01ca023c7b085f307020e0c9de93408233299c565907f1461016e047838301ca132c4468119015a22a402d9361287e0b3c8e3405b911a3d847dc871700b60b3c9f2405b9ec2016c22b86df12ae253c4c9801910621d2c3888ef0811f0e0c07284cb111a02b42f2808f07ce17ac2f78dbb25b62dac0a2826f0d4e1cd446346a78a22340c27b84cb0d4e1a3497f93948d4f1444681933a811f132c44688a3015a25fc2f29431015a132c7378d330d4e02b42658e6f0706039444685390e723f6c381808f10451a9e05684cb1cde0e0c07286a70dee3b3c0478dc68bcb0e0c07284cb111a02b41bf897f115217941f385eb1b7601ec03e824318aa50c43e993830dee3f6a2f2c0ad286225fc05684cb111a0dfc2f28d3380b64cea2f2c88d0bca0e44168933a92ff1c5c1c1c0e5099622340568d33070625fc6d28dbb25b60ed49c64da5911a228c9f8497f911a22ac8509258870734cc07284cb111a02b481b83831b764b6c1da8da522f50e0e05684cb01ca34cc81b888d1cde25fc659805b0be63ee403d83830e7e228c3d68ec692ff02b426580e51a6640dc44686a7114625fc740917b0a22474a81bc88d06fe22ac81b83e71336264c4648da5133140de446837f206e016c7dc807b0c563b1a81bc88d06fe17941c8839305a2092439b80791a163b1a737c88d1b6e179469b4739903e22342f2873886ff0b3c737408f85a20dfc03d808e9d0322342f983830e8525fe07286a71d9e132c3d686411d0239149ee807b12fe371a69bc2cf1a6d3a0632082d1028e3a049c04d338996223445184cb111a0394a228f610be604fc7dc9443276e4abc98a93fd059e34cc05686df22f618a4313800f048a0a8c1c783b500d2145c3fa87930e324d1c89588c9206d5116a2184cb1a660394446871908e1510e95784cb111a228c92c53e5871e09149f245d78f76175a957c4cb01ca02b49574d3381ca132c44686a71a664ff2a1fc88d0bd617bc288813f00d14ff607284cb111a4d847b0805b1f7201ec31588a31d8d4f260a28396a76f1bec9fe52db81ca132c44692db1b754d461688822a5ff1a2497f81f5001d4b6e1e088a8a55f223496d40e581ca4d0438880e4a3f32bc44658af69e3b3c5c51740e58996223445180e5279247e4072930919664c3c2ba881d099602b4957933b287e1f2ca108f1d211a)) (q (ReplayFast.packedGroup 6 0x2ba4579931507762ab4155948908c6448c0238a35159e16e42b686a715061aac9e992b90bde27bc4788a51017a341c0d0935a9a0f0acc1d28f5f087523c615593dd28fe315ca418c270342525403446ab85561a9ca448a350bee4e941c2d38f0556182c47e8e5728fe315ca4a8385291600ea353c8890d4e01646dd876d11e11a9e305938f11fa520447843bba7ba4edc3ee87e50f5e1ec49288fb1159e066c21d843718da0ca41ed947907f228d45418d0714d5013e1dd89b3009e189c30b87190d4d0eee02786170c4e1c6435541438ac22972027c14310fe013c1dd8719114621fc3f48df917950eee43f87811145050e02788390996232498a917b15ea2bac560866b0776050c8c393310e322abca2e8e9920e601946bb85591d7e198c2b68c750336011c9be8515223617b423c935aa6fb0d542ac8719155e0aac36f805b0a461fd42768fa30442470e0de8b84a0e7118c36f806923fa0684529866320fa15147ec8a3718ea2b4274cc71928ba2abc155883915d62bd426586df291228dc8e181a100d2156475f949b0ada0684155835508664df428a85ed20e6377474c537d8ab2016c29187f5249e13b43ea51c3855610ec194883ea30f050c46483bb10722bac57a8ac122f6013c36f888927ba01649be8069155e51740d08df908c619842a287e90fc6461c0ac85ef0ada4f328c3d17b055606844449489086e174c8c3856d289604bc6c3414391920eec41c8aeb15ea2b048bd804f09961b7c03381430e322abca248463238647f4529907d146e31d4568937b9d7e15147ec51c3955e2bf4154949d15e9050e033883915d62bd456084cb0dbe22243b6805926fa2abc11e944908c6294c9bd82652386066c33187e31c8a050c40e85eea3872abc02c876d1112018c57a8d87132615d48e192b90bde400c250910f0a8a169c9e6cfd915a14dee154948926f54df626a93b703361ebc3d890308777232457a917b009e20e4265888d07ce1c641558aaf28920eeca4f94a10ab23afc331856d27a6066c9e6851509da264c3fa9031059e0914148838f18ea0ecc9be54a1911a01a409f8df91bd614bc2f6549f911a0f9c9ee80591b7601a48e98993104204fc1258394877745ec4648719155e5124155804f10722bd426583b5291228dc1dd949ba0fa294a027c609009e185c4648af51582189c56889b70e322abaa4cd1d307e210da027c60910721c64a4c84cb11924c5436f917b15ea2bac5578ac10c0e4e3c15594490cd6118ca4d8afd2662527c8fe8a5320fa28dc0278e4915a206a4536549f955e5276a448047146e41f45298f772929526e557944905562bd42fb949b14a641f451b8361034610e41c293ad1a6a2b429d6c56d0b8606a499993aca937182c47e82ab271e181ca3791fd18ae0e1472b948b1325526646487190c1220e4265917b15ea2abc3058607271e0aaca2491d32912011c51b907d14a651bc1aa81d3292a0fbc1f8830103f6525e00980caa92b0d540e98220a92721cc49f54178692323476b9416a92329dc1598a44991b0b2c646548f811a021c4fc8483096551c68e99470a91b07b46b8446188c2203c080547fa7ba51be155835523fa10ca9eec55928dd24d63b6947e91e3090c4448cd71cae266a1ddc88d07ce018c16183bb03a64ada293c8f1126a01042934df9a71e1974331819f02aa37e42e94d878d1a361c9ee800e998b06f466253dd8f624f7272bc1c7048209d211ec1d3054e018c033835523fa520ca44823d0602395c065548b833619648e187f4a9130d84a43c1a30875521634584f91395520e0cd8c56a87f04fc444938f284650fa9dec4f31b6d450e16893bd22860032a40c8890d1613e46c393ab015951fe1dd82a70486074c13a547d800e229aa3bc88928f92fe6444814705a24ef45fc83970c7a09240064d258d1a0b3c69252518ab6189c2df925128ee19943d8819b1f6151f66db837f09e6474aa3dc2d1277951e61f883f31f6151de3d7855109222c4aa3ac40308023ec2a39c007115151c64448391071e04fca38546f8ed6016ca3753d786820b04248848d24ae3b5c9eb49d38d16274a9dbc55b276e1db480153b780d206849db5471848601a2a37c76b09e6181c291546d806a00cc360546b88ca1d8434c546990fe18248ef5467834631b2a32c3b91155518e0bb946182aa06929b7c55b0b7e1972928c55b0b7e189c801938f0cb920e641c887f26dd40569289015144d517e92b8320a8bb16a49c786610cba06842ac8068a8b729cc2db8a74a8b347cc985941292ff29f43ce8a7e90734dbc4bf8b0910725154582497fa6de3204a2a873512fd515e040862d1bd551563bc93e4a8a703a401c545181920c02262c5a7098a1682733c56d1cce16844f785eb0bea182c887544f94820cbc52d544d94860cbc52e544b8ada23249c78627132604f42f744b191da24dc258419383260432a24c5b71581142e1d282b306d912c625884b30a161522a23c625116951162db8a5ca88716dc521543f9b7617b44108733072950ce2718726909f0b24427447188e22c22a11c15f0cc5506631f8b64a8032abc2418ad0a7fb1ee43fa53f187822d229f2c60911454f662018401001d335e1688cd6a7a315cc9e6c5ef0bd604fc2778068a77b051c1f39039271d4ede9c784d58cc61354330520186ae48027d8c00d1f61) (ReplayFast.packedGroup 6 0x502c4e9915f2779533654088d515094ef657c88d515f9457e91886df277a1c4ca6688d515d64e94536883f06520cd48af8a36a99b2b345348abd15ce16b441f8329066a28cc8afc5cd0346457a4e9d4a513a548c69188af0a77b033433993bd11aa2b449588aaea77b03345668a69157a4b7496185ad0b2233869de8ce0a6332bec98c8af30ce62c1c36f87190e1a2ab457491b10ea232e455f54cb9b3a294298ccb0715f62bcc5418f03009e22149c88b1d14d60ae455f940b29524c6456754a9910a52a445f499b90ee0fb46ae812d1335532606e830aa53320742ed929913ad531e1fe83ff1f61531696c94c39a3a2b3aa60c785039e1ad2a5fca8b147e34a451154bd8a7613f2a5dc1d7268552e600b86811b9d38ce4428609295e529471985751a2e230c4b994b9209138ce3048e32a97314ec2f654b7952a0ccc533535381024d4aa5ac081002a13d40a485f4a967056403441778c121354a5787c30f8a05dc2f694b18e5e3432a57c609215e38caa56cd9507ba3e9aa55c1d3282552a68ca90491889529e29f853b08aa01f2a52c08100fe1f3aa50cf010e5e182ca504eb9910a1f0c75c54a3a71e04bc2f554a1827617b28cac8850a7e46526aec6731ab905560aa86a69dfb230c1488efca93f13dc4eb549da85a03b4160820ca0d70034007906b1285526e1aa81c906014d661aa9358a53313cc94c548f87fa0ffc818548b854a10c2a3fc0650a421a9aa3ccac115a23524529545d8816230a1c4c5ef0cc605de0bb81550711512e0bd840ea893144c2fa53dd82720e948c453cd8f5a1d9c9e5450b90da142a9e5c67f25ea1cf44b286b4a77b0c1436053b78f5a35429d6c88528314dee36f88c3117e0ffc9bd52038592480a9d2cac10b5a2b429bfca05291e27c2901c4052406469a9bec00f0022250a91cc60924714dee3c987bb1b36003c0068011247e25448908942a6f32ae45599121153d4d6e04080830f72103c46252399aa21f746864d2d8c5622142b68c451a5a18ec9dd94190f7616fc73751a98816230277ec40d206118ee31d8885030a06042fa84c51df93f96315860b1dbb06843314de786c210e25cbc7ad172d023e34584f9011d2d2e3468e45235206dc5a54d2d910a18ec45f49d387fe190446248398ae6274a0c8c0eb0071013e36f93151072013c38e8d2d10fe379c58487350c123f9491c8a391dba295419d8ad30b6a2e2a0b5c16b0321379e02788391bce2b9c4678ae89bcf34b441c804f0e3a4c549ad8af31602234c54c8edd159e19ac43f86091892294441a842115f621bc55f85611bce18246b5535b90fe1b7c46787351fca18245198c49149e0cec55e85bb17154b2633592c8a6732cdc307887f168e229a964cb8305a61a6266bc24319ad3f961b080450c12068c2e68c6f09aa3f94314862d21fa4a3488352af8c1a228a928c26f04d60882919ca930672292a8f5c66b1b45461e1aa83c90c1a2d240e982a5292a4b7c17c82c503f60a342194c1386aa0f245a4860f03a6304a8c0c5cd06b603240cf8eb0a27321fc8c0917e9ed30fdc99c493983ce48ca302c0551272181274cc5730aea47aa672c32f19c9361e12581ba9a5b013c92c4cb58672287263ac15d02be0bea1f3cabd11962b0211ecacd11962b42027c04f0e322ac411e861716122bdc3138ad3196a2b0a11ece99136608f21c2c8ab087606745e5423d870a013c5618b0b1d3220e45768af727c22c2436f8719156216dc231823d07ce31d49bd8ad287cf2b0c55885b726f108f6027883915da3a641c28b0915ee19ac9f08ac315da1c6455884630dbe3334779874727ba08f48fe80690342315a1c2c04f15860f9c74c883915da2bdc9f08b090bee0e1452a8719156216dc231907d1472361c15587190dbe4e3c0d1948904ca09cc6968ef29b0f2b0c69a8ad2870b013c56183e71d3220e457686df0c0e4e3c8fe82a90e325224558804708c60e149e543e7809e2b0c41c8e991ed20f9c6c34f69809e20e474c8607271e3da45618d8795da1b7c38c8ab108c64f2a1f3c88d07ce361c02c91d313321dac9de4f69876a22343b682432902335c95781c713313a668bd887f1d32182483988a29d33345c8bd4d87911a0f9c02c899904960b3c1bf8395030204fc47e8d8687770b3c1ca404fa62a013c57983bb1d3226cc30b887f153218247af8a8310e60f844ef934522f93a6674c83bb0c123da4839c7e928462f2a7b4c60926fd3d7e304905c9d33345c1dd4e5783123da26fcc3e111692d0614483908777013c57983bb0c2e189c5678719155a26dc55f48f18bee22621ddc04f160e20e457486df0e322ab41dd88f1157d266e27185ec877745ec41c804f15d20eec38c82ab155a2bcc44493dd157e448c567856d1bf2068c0d0819b0856109447e80691b0e09945a0899b29163b5c9e985ef1b423bf26fcc04f15e620e4574917b07761c645568abf22462b3c2b693dd23a622246fc93d30bde27bc0ac935a9bf3013c579883915d245ec1dd8719155a2afc8918acf27ba474c8fe8a510bee182c9c788fd04ca34b46bf8a349a5b2d041558361275a10e2683c2a30f6244e21ddc04f077620e45748b07157e1b7c38c8aad11e3118c96446ab84e24352353c5eb1a5a17c21ddc04f157e2bcc1dd86170c4e2b3c4db871915590eee444804f157e2c1c8bd88392362))) (q (q (ReplayFast.packedGroup 6 0x18ea120c1530e3606bc44286df04822bac5578ad11a5e41b2120c25d04824acc7189119035e22140a986df09462b9c55b8a7b154a298c5248ac709060e946c88ae529b22a44195943126a622fc3e2840f02f646942e790831459128e0d7888504ba1b7c25184c529ca40aa262cd2f0989128e12092b3035e221445f8793094629dc733d11d14e5128e36f825d1c6206bc44282412566446443684a2962b21b487644a3a38a22fc3c984c50cd641aca758d1d29ad09060d7888502a6097436f8b1d048250c445f871b036f1e4c0db840d0816128c5738aa5158e120c4238d9115ca1f0c78d92e9001a250a251c7930946539426245dba0de29ca262cacd20da2aaa251cab3108e4de2120c88502a615b412084c50b8a0e26886859e848315b444294a91186430c858840d1cdd06be12092f902a61c6c12e81af0ada399c899888908f20e2457585db155d0e2697c94e90712232ca77911b15610e265828aab278a446a0d7c24102a61c6c12e86df071222242518607035d09060a9871b04ba1b7c12083890b822ec496045db8bb6446a1c4cb151625090612e888907123a64120938e962b38e40e393c51dd62b945738b1515493bae11e88cb15564b0c88d4e9982a61c6c444838929be06be23b81ae894738c48e2825d02a61b7c2518b130dbe2d2c5668b05157a2b9c8918aaa9697539c33594e0894715b42f785eb13de4dca1c4c05902a61c6c12e84a316964b041a8890f1d32537c2f792b90aba0e2403f8f68969701642b685eb104627bc34685a723d200e20d7c25d02a61b7c0d792eb0e36399c0e3831911962c4a18ccabd22062b9a0e3ceeb15d906be12e815325820d8c18c938f04ba054c38d92c1054a071c0d7868d10ba173c32b8047087610e492887d3851a07ea2edcb030f322c2a0d7c1530e3609749c782a5104621742e78657008e10ec21c827324a24bd40d781fa838f4e3c40e88210aea15cc94c85db2676071c7b793f504da09cc3e9933308664b020dbcaeb155e41b456841af836e06bc5a581b50e8614ec11082850fa50c6612e831925812c4e5818aeb155e2c2c568879920d9128e16582cd2675090640e88210aea15cc99d81e904824f8a18cc15306a21c6c12e86df271e399c30582a51c72217448786550cae011c74c928d087210eca5a83f924a2128c84681dd06322c4c41187931f8d44268848a48a9f314843c85479a8f228daa7bca5529eb2b0c5698d49147153ce6a48a329dd31a0c77454b5911220e4a5a84a4a9e3230c45f9353209153be9e2879515fd53ae55d94eb153d53b6007933ea9d7262c5594e3182a61c44718435f86be4b3e2e78c469c6338c496793018ada054c12e88850e3618ee46194a9117e18ec85882911cdd4b3e718825d02a642449604ef388c62ac2718c1530dbe38c45758ad1259e221445f87931de54b3e575825d1606054c36f8b0b0f323bce836871b155d38c612e81530dbe38c45c08ef315da1c6c96751298b9630825c0c153110a50c445f94a5209232ec29a853b06ba2e0442e912926a647f47f280690d4e0a9432b843aa2530b0474c8823260217aa779ce3104ba054c36f871b22523bae9788ac31562118c7794e3182a622247758ab7158e211c2b094eb286222fc3e287c326b2298c38d835d154a2e042418e31145953ae12e94e995ce539e4658aec9dd722240a9825d0dbe1c6c1ae8eeb28622e0445f87930f8a1f0c9ac92b329c64f1c9bc94e5937e236454454e38b160044007800d003225444df89a6a6b310347d1910717293bae12e92c104ba537471c81530e364bc436f8eeb0cd64d64a70c75b11962b0c65c8ab0a6b319ac58292dd14d20ae4a694eeb86ba2224160890f1d323bac411868b2676537c96f935903a6031c03454df9112019403384f30c0e528c35354dda9aa2a1aa6dd38714d9523e46188bf0f86523aa6cc8c3117e0ff41ff87c326fb00349be54d7959a2a844df8ab2a0d7230c45f83fd07fe1f0c006800f002241ac4a889c3134d53564658a80a9a721cc40a54d1a2322052a67c5cf12a94f562d585b3144d33162318b85198a160a8e1d1c305f14dee0d5803aa6332b0454588cd15854c4e00a80faa59b4f5453a4e678b82399a95dcad30f3a2b2a957c5f71a9145868b08a54a4732aa43ce8ab0a2bf4aec57650c595761e745614cbb8102019430384ed0d4d097638b815282ef4bc46f48aef19762bd20a9c04f110a054c12e93b70c1205dc38e90a18ede228a5cbc7c3298d2d86134826f086d0976027888504ba4e340a98b97218a531c850409d857219ac2b0869908ca117435e86bf0cee121c0f08b61013a2ca2862c04f02a609745cb8885271a4284696c3fd07fe523c007800d002243125cbc885214909760a98b97009d054e0a9804f04ba38ca67bc783255d0976027923902a74c648af804f02a61c3496687191a5a033436f8abb15de2bf4565931315522b942b088d70906533c53391b70d460c1442a4153a632457c38692cd1bd21c640278d2d0dbe17549bd8aeb15a2264450a8ac1274a2abc2318561177a15f42c1869919ee09740a9860499772b8c55c8cbb154d533e4428b1d28ba230ca0c840d1b294dee98c88d722be1c349668de90e321b7c9bd8a91151232ec545537ba632457c0278d2d0e321c34066888528324dea8afd319009e22149c694a9163a) (ReplayFast.packedGroup 6 0x57c0ac86630aa637aaa3fc87f1d761de473d88a30d022d24137826b1bfe4a843fc546187363ffa73dc87f19ee1de459145db9cf62aca08ec5db0239506686d81d70456089c14f81faa7ff145435753f583ae504a86dc1d121b506de28e86ae823b06dc751811ca7c74f8c56153dd8cfe1d9c75593dd0d5d4f8e5218a5d259a0e2c51353dd92ee0aac26487f8a6e7295478b8a3889470fa41c541b782a606dc5608ad10ac2128c5688af5219e4c044c49121955e448453644a3836e294c9bb8ac102a62a6c542839b258634fc51b41b7823a06dc251937325814f1e2e58c0aa6e7054c993d0cf13124c04023932183ae0d7486d822b044e0a840fd44a382a64c0470884a2836f06dc99092c0812b173c04a53259c3a29fa990c1b7023a054c42d83510945455e33194610bd9128e0a988590b9650c444288bf052253c4207867f29421abc3589369094506de9bb811d21ea054c0db90cf1c724464990915714fa2ae45498a4b27123ffc69f8a2ea64344645598a77151a29149c48fff1a7e28a294cc32d210547a688d83311439455e88c885b10b20ca42e78eab22ae29c45458a23147e4e248415157a2323b9c8ab8a87147a295c4f18a20a2af4e248ab91e914763ffc50f51e98ac2416c8c3ce1d1461455e5218a5d144e036c67d4ec984d21fe20dbc153110a50c476488bf10b250643dd85cb0b9e06dc20692e922ae3c6c9ee894d1b2a00344d380271ffd06de2078181036e20742ba857324c601e2890d04b146d3be61cd92c29d57222433f87671c631abc358936903aa072c8c54e23837a351a509d3f9094725943a141b78bde17d428984fd094652e208ec5db036e2bac5608af525e2054c5688561023a284c7558aaf0dca086c5894a13908e2bac3358885291e2ea458e8f0329a104760db8ac115a24bc40a98e2325822b445758af5023a2abc10dc5ab108e284a08ec5cb10c6047410d4e23836e2bd45758153110a22fc3c988590b962d2e8378aae962b15b42e085a12266221488641b7836e176e2e091e8836f3be49788153036e176c5718eab158e2a942418ae70dd2211c5a58d91110a536457245db836e3be40a98b1514fa5354a6e8a771c4622fc75587930bb52c5658a8ab9036e38c4553846302a644847a0c5cf1e8144865648ab902a628bc78b8ba914952c560db815305da06dc77c92f102a644848858b1510c60d949e38b4b110a50c445f83fd272e14d4a714b15a2164acc335886d02a6173c9e388cb230e221445f8793175244649bc8b15137e324a890c1b71c63054c75541b7836e2a4477c88d915cd06de77c8153036e29f4a6a94dd14ee388c45f879320de433c53941b79df238c494c8ef92242442c77c92c1110a50c40db88bea6030d1c42d5121a532448477c8153260234fe2e78d3ea60353949e352999df24a64718ce3115e14b0e1598ffea533172c0a9929906a2217a94ccef925324c845665299a56619ac2e5912125e2054c5e2856110da5342890cef9205740ac55e4ef9a2420d8c0a98ba722420d448908ef9187e295c1b38a7714fa054c510904b14e6172c2ad821b0cca2214a1888bf283205ec3dd91889df344841948ef91526299456483dd057241641b38a2e9df3448477c8a9114c60f7415c836706524c9a826c5cf26493be677c91e8823b156c636865d023a41328f4c15310b1086e2ad86650cba05849c781a5010201fc10d87f90fee1db43ea4ef9a5664bc489091e902a616a42e585cf22223be45468a5f07420ae47ff835d14893be697885a90b9621b42e791110cd60ca496191871df24a62961c32925e250c41ed9299a4a20d7488c5251a0b2284c52d51e986c629d40a988590b82173c1a89102a3bb218c2e785cb008e4712747c2ab045208ac0d591b303b610ec1388e8ea38b0aac114822b035607ec147828d0fee196c21c51879f1e2c9c537514188c63c5a890c15310b5416e1ee905aa23b28ec50e8f751489446e195832d144544465128a131451440e5458a2727fe2974559905b8572416a876ca7d14ea29ec5399111138541ae51f904f951a35245114fc78dca1a927bac2b900e53dce137806899330b042ba85731ee64dec64c4a138cd6118c37291211fb21a643c98a1282af02840ab80ca9ed30acc7864d7f951235fc5114f319a92288278ecaed1f1e34ec5584eeb8a4214643fc4e999496290c8a08a4886330c645784e6f94921d245264d2f815e128e00a8575297a17d20a9c15310fe128c3048d1719ee228c3b78bf70be305640af8deb0be214bc3314c13953e20dc52044d590fe3aec67b80068947054c43f84a30c12345c451907304e61a9c71483d30f1605640af85f10cc613dc26a855c8d4f345c304887f1eea2eac5b6851b283a1a9a5c0c5f71af9128e0a9825d90fe182468b88a3000e145428d941d28fd046e1ae887f18fa312460991871692255408d9198835f09c48cc8e6f05f105de8ee88a682a7054c38881af1702292c697888502a62ae412e86df15c650c445f871b154e128c2318ac91d321f0c0bb4e99917e0a446cd817b234a173c78e4b8182a61c445c04e6f8146032a5c0cd2f110a06bc57a825d15e24c04a188b81117e0a443e18d9b07fe38c646c8a929a5f06bc12e863ba3f22bd20d7c1530e2206ba262cf31209d09061ed9058835f09740a981af04821c6c251c56d110a)) (q (ReplayFast.packedGroup 6 0xb5471483d302be4aeca838b4f0aba199c2e793cb29fe21cca7853cb85664f2aa7fc83729fd541e5458ac3157a21cc1f087991169534e3748b2ca57721fc30488a3056638e422f87691be64cb4a698d1d15a62a3495d8df8aa07172c81e54d395162b0c8628df8a19b0acc06b862b1c72185c16a9377219a4f8ca818ad116161584a69550385aa18ac30b90cd27c64ddc1598e3910da540c68e950595a6232c566550385aa43349f193772a021c5c43683a5056638e488f95031a3a28a45638fad2532297aa81c04705aa1a4474754ff9c720acc68e53e395860f9c55994ff156e3eb43848f4127c553fe88f94ff2a031c5c7a054ff8d22011c38b8e8f86c63a3c4bb50cd85aa4ddc98c90cd29fb2b4ca7dca8d119a2b42866d0cd29f626dc2e88aaea9f726dca7d88cd0ba22a22a7dc5d11561433696082b3219a2a6c6b48a36a19b0acc1d289b729e223345448a230b9602f41738329219953c654e8fff147153be92d88cd1b29300e38a855b180553ae5488fff14590976150825ca9d3233456054e5990239dc6f4509d936e2a924b9c3fd213902be2f980af12e53fae00680111fd551fe1ed8c10a8d70034008800f12a14f2e5468fff14514bd619b8a1e9ffb0d9c72d4feb801e269a75cc795157535a61cd8ffe933719fc3b392f48d4f296c10d8a6288bf1c24a3f885885d71c5c69f425d8e2e1fc206bc5d502a604745798a830566266c06b86690cd619cc5748afb1fd6222458383a504ba496458e8a6b05d6068c22f86610cc601642e692a10d5e1dc47fe855d0bd6133629a90ae88bf182c9c78f011d72531c5b086b085d72afc94c8a3484bb19ac3398afb15d21d9c54185d51fd62c1c1d282b3157e0974a338eaa84bb20dc51a80bd05ce0bac19481bd05561adc11587f9099a011a06bc99b023a035c5748c8104b90f9615281d5204904ce41b80bd1e2e35a417540d793360474541815301ae03763538c7c81af1a441598acf157e158441b8af313a24b64508898d160e21b41d280d716024c44586875b110a51ac3af869911322c74301857914d6239c964852d07ca037418881e125c604cc59440d7957e20dc567856104362ab4a33855b146a0dcc05e8f171a920b9c17584650bee180c19481bd0d2a117c155866301ae08ac0c6803f020d266e9e5860910fe047454c8acf157e054c4cd8ae9263e228c580876f11a638cc584499b8c122a0c1cd82b315e65394580899b11a62bec58494110f261f143e1906d1f622ab4a738fff1469539e2e681990cc1266e580860915062bcc38f87491c66266c1f08b08a9cb18241cd82b304362ab42ad8fff0cba173451a53cb823a2bcc0a9825d0cd219ac3398ae915f622248bd93cb2719538e301858096e317342ad8b70a9c320dc47a88eb11c2247405c81c505d54f2e3b387ad118a1fbc39d93cb0ab64da212ec11d157e20dc96c8a83160e21b412e43ed87be0fb2621c5571885537e05f85808ebf1d7c0e08b82813b20cc04e498f8b5a263a8a1c88d228550fe914943ea9b31d9c9425221a20e488264cc56d193139262058e4891ff209c47f53d1911a4f42a6bc88d28f541f6415907ca9a31f5ca6850c39106430a8bfc87d22fd45d616691749947254c64f91de976b2ed46518baa9b171ef444188bf0c561a1431a88c10312309c36e8d8b05121d1497a851522ed4a6e423830b01be037494d409d9096027233ac84b0ce941b6377906c9fb316ac7ec498f8046263a964c835259142ce06690b2843720cc10d54c9909653228a1c1472285414e0669052a93b20dc690543f86b6527294ec063287d2ff69bb8bfca44335c494e507380ae41ca77ac3f11de94236008908c9c931f2491048ff90923922399c73311fd46b603391ac9ecf20d47b349e39096278a81ac2c320693ffe41b8ffea407221c901535985224d62696cd2d23254ece42393b2a8d720b4a3540ad911a02b298bc189262d4eee44293baa85315cca145265802e499283ec5bd20f936ee4458dba825f2224097518d801e46328ddc6ff237546de06691b69ae703346b94ce5819a339266bc88b19ad52561529494a9a31ae4a7753bf91164efa2c6c81d0b19530e3c09002a5c721b497151e38c6e478a4efc87d13bd346e3448d1aa51b0d24946483f8dc620fa7abc5c31ead481e3189206a2e71a0c8b950b1910642c20b6c84502d9530643d8c9a9c5707e47154b578d1a2d5aa57c0cd171552860668854a6e30dac9b851e9883647a258ac6271629515634194c0a82318aca574cf790fe33da6d2c3f71b494c7e43f945486ff222c1bf4d37911634da587c2d5161d4bee1a0931ea023213480852f7915a4bea2ccc53d0b314a463189290989b220462644418a0a11021c0c381282145c645692f68b370b0c8b840ab8b3602aa4c3c445130d015e139805688bf14b450889d1131a06f40df81c111ce23d415588e1204a121451a86c10d7a164406c845ea04b0d8481247a18f42078470b548f881a462212ec2b3298504760a9811d291e528473b887f0c12097468b88a31c522cdc0ac815f10b217b433185cb09ee1572718c67f0ede38c2086c03f0219503ea078a64a9732b4c5438a39153a52d682d8a6ea94304742f8c87f0c12097468b88a304e61a9c71485f107a5523e08e887f291e18244ef548f823a26cca34887f0c12345c4518e291796) (ReplayFast.packedGroup 6 0x54b61f7834d191954ae75191429357076499b4839a71e36ea252d33b0d1613e402c860708ee275c41c94a70949254657b8ad3156241bc576494592ae254400c89451356266424186e919a94e4e410939327b20d44a6a53939a6e00e49c955298d6609c43575143930a4b020e3caf7038e442c5764b1395ea2bac8858b12a25343345374b1396262bd2890cad122422bd2807cfbb028a535c69b80789f7701fc040900e9413051444694210bde515c9b4881d27fd261644686091a2e44a46b583c3239a146c5b686630cba50842e781a491ef26144e48a0911ed25f64be89c1140223da3c6c5210f192fe601e80390b4d17162e2888d0ada167c2d08491091a3eec2b692db28062fe41f89142aa4f294c53682b114a629b451b9525865a34a2a72c0f106a653947a55523882a50b2a90c2a12a3f07b4114550d95ea2bac335950c96832d041ca551d8ea22932a8dc0f9220d546615082289aff2a446bf8a3e9f770b3c7dd550d8dca2e12a81c56d0b3e1684a8184912a19545e2b6859f0b4227bca7f551585623c32a89c71106ba2d22a88cb95184e2fea72cc3511cb1543e1a88e5aaa1b368488bc5f5222e17baa85c4dd089240b2879c2c9080243caa84ca6314ce1d24534550783aa1adaa81c56d0b3e168422594ff9b4217d2a7ec40108064232606c5c518190f6613983d897db03c45f65339a67244a2a72cc270645535601c803b064552e65498a4b1e1a28baa49cdd1275a458491f542f83ae4b1a8b0c88d22c14fc63bd8d6ca7df0194031878ca7d7018c0ec8b7aa7c71c441ae90d8a1931ad402d86b09bc735c400891071f4e43246f15327a072093a98ec2c9063d47763848fc8a2c3190420488c2a27733dc8e64d278592349a894c88d11464fc4452511f8c063482807c4f9015939de4338d7a93d71a2c4f54dc989f2092c03c463b823a18b4314903f023618ac6e4863b023639dc11e90cd05720f9c978886d1c72403c68e50d38b562aaa866d3eb14d939de08d92f110da38e47c78e7687cf0f9c5614dc9823a18b43148dc9207f0d645d882c124ae0c7c32890d3285937261ac8dc89f3f26dc52d4e7795da29bc3358b269b931c5c8ee4d07815e04743158a5510e637246408a53227602bc640937714862914525811d0c5638e47d68d07223250bc5264dc9823a18ac52a8873148a292c057861714923d846e48a4f1f3e232c8368a53148239dc2e58bb1263937265218a451496540488f8bdf1a9e2902057c11d0c5602bc51e8a71150e372426a90cc9b9304743158a8714ea29f453b861714f644a443f94690c12228c54088a70f32001c837851f0a3637245398479207d44a653e8a77150a53749e58c998e2a3262057d161015e135408e862b22524b0298dc711206544a638493269933172c5e249cf8b96273a057d161023a18ac0578a9315ee326457a946911a62bc264cc11d0c56233457b40afa2c204743158e390c2e4f8ca34860922fe4cb489493c5263621fc30488a7000e2db48bf811d0c5a0d1c4878c99015d4c6e9b888b4a2534c6c89485d129714f8e08e862b27c653f2436c86d10e62c2a9f1c11d0c564b049f1811d0c56185c87a949329aa29b483f93ef146d53562b088cd14b226dc5448715131242045115493a9724fbe38b8988a7c704743158a8b15864f8ca3488d315794f8e08e862b2631458608e862b1c7228fc08e862b14aa0f84439861727ba294c30488b514aa45844ef8f9ea7bb233451f4b9791862e5c45f4b4983ae436c4a9c22b044e0a040fd4177910a254c5a481771a193f2633f8fc8a2e34fbc53350c5945a2d4453150a1864a427618f907b859a03f2755c1d719e5320e15187670f621fc24bfc2b320f513161a78c8281af035c4bf84c49a0f1c249ee4c0391121824850497f8c5618a4316861712fe53946018af523f2366c5648ab90c2e54041518a2f20fe29941a68fad07ee37a468384389807539416a866b0ce64f8c6018c7d1d563a8c807c66b15d6232c5734eabaa02403c7d687091d560462807d09d158d31f62e583631cb1300e16a94e527c619ac5698aed1e8631f24bfc62b12fe21fc30488a3218a300c5788af711a62a4a601c66b0ce6300c807876f15f2234c54a500f8cd6403a862c45f13be37a2807ca9111a62b9a601caed0ede2bfa4bfc62b12fe2bdc54988cd15e925fe315866b0ce625fc60192c098fb26dc5584c0398fa300c3848eab218931f65768aff0e123aaa4bfc62b0c5218b496086730cd619a44bf8c7d201e1d9c862cafd119a2a52807c5cb0e2a218c2ad87f9041e1ac263ec66b18072bac4668a9092ff496c5768aff0ece300a262c0d70c56131455c8ac90ac238e441b8a7d29262bda262c0d70c5618a43168617218a29dc54394ff098a18246408e7718fa345c53d897f175641bc28d900f14e5131653a8837231230fc53b82d522e2535453984830b5648241579119069a0fdc26254d5950a447ca6a54ff950e29d416a8a71257621fc30488a3114e09cc1e9815f27962a1ca8188d315014f2e4db8a72a57729c4866c8cd1509431606b862b1c7218a430b82b3219a21fc30488a3114e4aec6408e7713662eac6f9932d0a3643148078d1d15422b345638eb71595403e2e5900ea18b4cb471c8ac3218a4f2c2e5935ca7972ec496688b4a57721fc30488a3114e09cc1cc82b31c72)))) (q (q (q (ReplayFast.packedGroup 6 0x47342aa902e96d72a347e28a58966b1a04341807c87b34fbc1ec423b85a2303a055c84d015608ec06b811d015e071c30b8dd50c7629dc53e93cb14e908ee055888d04762f7c16183b306b20bec59a83ef2a02011c38b8b6a966b0ecc59a84350346055a6a7c5530c521fdc1548429271e198a683c2a9271e198c217885a97bf02ac11d8bdf19931c5c7478d3f008d2f7e7d687091e82011c5b5c363238a25da5b4cd8d072d282632a885890af2a4c5468a8920de2a42353cad115ea2d2c575423b81561c5c69f80470476185c314862d0d4e0a8442b835d10c608a4327828f0fed215e055906721ea1c5c69f823b0c2e18a431686a70542011c42b8a0907b63b6c3fb8545204e33245b4934b211a23345498a8904362a425b4ca5f17be3a42504c2a10c5a18a438b906710b2193c3fb87f91f46179411282cf12a309c40ed46a7a47e51ac7f58d9b17be353a11dc0ab0e2e34fc02390f5141201fc150823b06ba08a4115929503ce074ca6b807b04bb4e3c9e8423b81562824150807f0e2e34fc02390f510ae419c71c823b07b63b6c94a825d0fee3a3411282290a8a06f41388329271e1e3c6dd855f10b2413457b8ac315622bb452a84630dca19ac977423b81562824150807f01061c5c69f804721ea215c833885910b60ca45b4813f28c625441ec823b1f4643841128271271d08ee44687f70a8a195411d838f05260abc0ee93190d4e2dac57b8ad315622bb423186e51fb12dae71c94fb12e325c418680db14452546150807f01061c5c69f80471c7209743c98fa30bca089415781bd12a253ec5b58cc9a9d22a2a5b5c6a725e2549ca5f83e31f3d1a9e52f86a714c92da64468b6b19924e3c02b8b689993223411d93b10bdd2dae1508717111a09743fc828b0bca19545b583928bcb01fc041888d05163e8c1cb838f044a04fc2f24a098156384405587171a7e011c87a9067111a372420b8a090aa6341c305938f054e3994133827107b20894664838e9b9302ac38b888d01020514785817b1b921f547b591090cc61fbc3fb826d271d44262ac865528ad37260558f0b02f60f6c38b8d3f21ea215c833888d1c7237243b688fd271e528c94e86610abe151442d8329193a41362d492f1209a3a4652f8a5d14ca296c531848308c61b942564dc981563c2c7dd80ab0e2e34fc87a885720ce223442c885b06523a44153820f040a4e3ca5182ef28424c5c40e88211b9206ea748c3db028a223471c87f90caa17bc2af8e91193b2b4c5378c9d14a93a469788e91209b4d2c8268ab9156e290c3358e76a09b4134846ca8d148a5454514504d8b523e7c1588a1d1482292c81fc0db1acd3e7ea5c85a9209a49448884e919d2229b2785c14501021c5c69f90f5111a535c80780ff0faa062c42c86570cb65074a2b85150fdd27ae14187f690af02ac833950f10ae185c3848d3f008e544c3168629141227ac8138d3326ee38e4785881110263e7c52e8e7714853e7e7cf82b127b93e7e52f8f9f14c9409e5618ad314de41fc51c4f0ba57e4ddc6998f0b119a2a2a785ce391d223c2c4668a8c9f8b41fc5114f0b8ac241fc8c38a2e9d23233452c4d33953629b41f1934c93d71d9c33f93aa90af543c055885713d6020c20b85530e1234fc683860b271e1e241538e649a0f22343319463034a17bc0af8e9093d702ac42b950f13d508ee177824504764f4403d4b13a47e51ac7f58d9b1f4e409c4a649eb93d61c244468d3f008e544c50482a118822c4c305813f1bd52c4e15087090f1201a412e81d51f460892504cd95247e496c7d3894d13c604e24f5d1dd0ece4da4a408c9708de156432e85cf22ad215e384808100fe216442b8a090faa182c32a87890fdd215e8ee8fbb201e4da464b92ec8157213405580d7023a02bc314862d038e40fc42b863b023625165438a8111962a1242bc84d01ae02bc0e389eb043f011ca8941c79a0e28f2055c1c70c5218b4055821f0c9a181c304938f211a0a6e14d9498843f071c314862d0156215c30b8d6b128a42341f3912907e22c4c95e823d0ac2087c840952e843f3d041b281a30b9e43f410f843893d71c447a049459d4602aa42bcbb107de0d343288439263a0a04a1640ab81561824960437f8cfe090c78087428157071c30b837f0156251470c885726ba04647ed8eb71542296c83f8a2486ff4ce496040aba5820dfc0e3888d114e228c48791cd0a2a02aa39cc2c906a2349c613832081570b243168629111a02ac2f9837b1e150dfe16481c70c5222344f5933929fa0dfc39c868d1a6532761c58a38928b327496040ab8ae615d4055942927b2251264ec88d2276229a1bfc1c70c5a18a444682c9193a3f144f585e32725071e4c2837f2a564bac0e38b1311960c6266bc3630e220a940ea8f41008e08aa252d5290d5e14540344427a5a22cb454f437fa2862614a95842716262234303938f23a6335c1bf83f307e24234884881d0d1a1292884c88d276a527c3a387930632232c4a8437fa71e335c446837f268e1292213c9852a562c4c8a182ef00b24cec167952d225244241ed83f307e2423427b85ed16ea0dec3c9853512a2198c0d1842702ae54bc17d823d07162904524906f1495442617780592676092c34682cf07ce2c4ca38947718960dfc28d879307320ecc32e89510b9e54bc884929985624a62a97c8cb1465) (ReplayFast.packedGroup 6 0x4204510438196d62a2a143c7470d5e4baa13fc7c10e8900ee01e803b00f636ec36d86850fa108ee3d991bc81af035c52441b3880e475208dc0ab0e0a02b4a18888d015618ac6168b1510b621642e7835d0c7502b644680ab015a06cc34386890d0a046c0a281890701046e11d80ad0c52046a11dc2871cba02ac05682870dfa26ec31489eb1332003411d827f191d266614380ab03663d7c34486871332268c4668992850f02ac38280ab03661a143448687015a189c31490cf093e0a1c6138dfb0db50a1e4d591bd0db601ec143823a9357471c145823b00f506ce056862d03650e0603f807905a2305a0d9c0ab015a0e0437e89ab03652826653800e93570bbc4d5800f141126ae3db82a3191e3a343299498870302b4316838087072fd40554381870202b405587050c52396442b8b130c522f7c504438181561c14056888d01560bbc9b58e5908ee0e044109440870302ac44692ad015602b41778e5926d611dc11d89cf10ae06cc01e844b070210dc3288858870306cc44691d30c0e0e0c2f941b3815a02ac0d986fd05de0e04653862d001d178e54d83e314d90e0605581b3015a18b437e82ef1cb20e046dd800d08ee08ea1c0c6fd05de00443db89cf13761fda177c53d0a821b4a0d9c0ad111a02ac17792c11bd60e0400b82cf16ce35642f18c9d00fe062469b87d1036641dc4d5438181564b046f583810ae64ce47ad4381a58202b4316838099af2c1457686ef15610e0699c80ab1bd6479c7ad888d0c12345c8e6838109de17ca64ec00f048a0e5c72c82910e06127c6ef4c17a64e0e5a5efc88d0f8209243a2823b09f200f2504c62d225600346dd49cf850a0a0436a49bb8c9e21624c2caed12e33adc5584477850e0a2c36a43158c922162177c0ad015614f42a087050da502b605580ad08ee397437e885b130a1a143448687103a0c54177807b00f253bc4c94315911a0204041807d28f6105c18a83171a4d11de0558bf5228502b605580ad08ee1bf43da85530e721fdc3f7826d271e198c32e85ed0b9e341ca314839958e298c1c58a2c88ef02ac3828477015602b432bc1eb0d4d17964e78abc88ef02ac05691430e0a4b9c44680ab0e7217ac2fa8607271e051c03e849908aa31f466b8476823b1a8416f881481af2adc64c94ea815b223405580d70dfa17940568013002e329c0078145222e15b442c85cb023902b605580d70bca1bf474782ef1b7634bc12e8607015a474c154883900220fcc63d8e62815b02ac06b86fd0bca3a3c1778dbb04ba34bc41c80ad0896195a41cc6fd053a282464746578156035c37e8e8f0bca0bbc6978c17130a22346a588570db205140ee8823055e0b2442d88591c7a0bac194865717be03fc0c583db193a53ec466897114b1179637e888d0f563d7442f883904ba15b42f2485f84861db439e40d781562fd406b45e590b2172c24f40d781561c1476280ab0ada26ec00b80d7166a127c2e5885f130a0d7416781eb016e1f441428f0f1bf608542f24ec59d8a26ee05587051375305e93691329377035c0558e8f166a0bbc01e8d2f0896181c056807f1cb2450c126d1d30499035e05587050156261406b89bb1cb20fcc96049d7896e197a4ddd00f1625035e0558705130a02ac74780d7107226ec4468e5929ae305c6dd877309f200443e089d6937702ac747888d1f764d4403c42ef911a051c4dd82ee8da31b443f94ec5859e22345b380aa9d2308fc1ca49bba89226ea747c5730aea36ea72cc857184e2dbc36a4dfb85221f426f5c57505a2479a6ddc03b007a1b62697c88d0bd617bc0a28857089600f25fcc011001e2fe2692c6870d122fe264cca490562298a60bd4d7201e439c008800f007a276a59ac6d90da60a3c3e84b139a4a1f0400749db9f0e276a4e7c797157506ce44686d503ea06cc9e491bc9357223436e89db03664f224a2c3511d89215e36c8fa30da50476382849f16e604722eec67d093e17745bc47398a7614dc36946a78daa14fc36c45dda6f61b621c3c5ed1bd614449ff411d893e00ec36c40ab969e02ac315811d110a22fc3c994310812101c58a83870bba4eb4a49946b26fa41bc6cd45dd815618ac08e8985070e221445f8793286210248388b151c32177435387c30a7614d48ab86070c164e3c69781d3266d1a9e204840728d64df46cd906f247d1776442862b117e1e4c31d87c325d6215c35388d906310f668f492f4870f02ac315811d28622c541c383d9275a1c2469f863a870f02ac315811d286210242028407110a41c445f8b15299e2c4c29d853522ae0e1c303860b271e15d44d543d9815618ac08e8985286210244429071117e2c5476585cf0c761f0c29d853522ae4e3c1c388210ae64b9c2ee8c97039e08fc84c83d907290e1e2fa8147070e2cd4411463b8812101c1ed8139273a378a2e8c5310cc9071e8e984348237046c0e345c5a4722a9a0e3d1070e71046e1a890f281af019c3038dba815f0d9c97040ab8156189c2e0811d111a02bc7928bb12a2e1714a8140af815637ec055862722860472055c84d0156174406b80af038e0d6408d8c99139e18ec4a245d18ba231f4055423b911a08ea2e8c0ab0b96305c2e84dc982f619924f5cedb13d6105a699c6730e512f7e6998b0a8ba317440558bdf258117462e880aa981f172c72c4bdf911a172c30488a70786)) (q (ReplayFast.packedGroup 6 0xae46978bd120b252844a686eb28ce51aaa16c3db247a36545388a5902f60ae4a20885323e2363ca165441a0b2528451186eb285b31b45444bd186522f42a14c6eb15114c7e3158885163a19046ca4177910a18ac46180dd111e05dc45f4feb9fd6402c5454927966618ac44291612796249c2b68c45117e282c5b793bb0a762eee5dd85c329fd249e315888520e22ccc06e92f32842249c734d3ad2721249e46a931f22c222146cd923f1fd6378c008800d001e36542d6801907ea429c60b813f124e04e419794a111fe1b7c375937d28d61e241558e68924f0ecc4938263071d508646b80dca83b1d5c3ac88eaa7971014461531fa2c218ac442863f11860044006800f07ea235c4d14957802200340078956a443235454b508d91ae2a5206ecb330c56221406e856d188a22fc5fc8a0b16de14ec9dd9195177617d42e184051b41037606e8afd211a2bd49108f03263e4eb43158885150a2b04568856128164e3458e94daa63f03749108a851666502c846862b15ea2b449d2888520621904536931f27964ffe8058a9aa7970ccc82d94a1146e1bac0cc8c6d155d4c7e4e9938ca4430374599916120624eb4315888520e24e32846c62b110a18fc45f88c302ef1ecc69640dd966618ac44294110c12230c9d88b6f01ba2eec9e9853b220d03769d88b330c56221406e908d1c6642b498f81771b363fac91f8011001e132c9be81390b5a0524371882124425282846c60928220dec82e87ce81bb4ec4315863f17ae0034008800f0032236c6ca908d01b90dee315888511861824a08853b25ae0dec68b53b18c562214461860903024bb45b69456966718ac4428b3327964ec458053cb99c2221431587d727964e329eed3871505403e3398885071e0ecc6bd8a5099c318ac44294110522230a599c8850c5651749e4939f25b2403c0a993dd111e4bcc46a88d727fe2ccc3dd8c77118a2a5452c8a8b151a0a0c33985ad0fee156c54486eb090633849d94b338c5622149e493dd111e23549ff900f25e6054ca2e939f010629a455e8acd271a34b42d688c5050a0a3c599941d29420d5419a8439034628caa0ecbc116192cce54082b922ae293c1978b33295e4a640de9077247228ca9ffcaf118ee48f29eec8850c564f24807815328ba4e7c9ee93ff283a1eec63b9411118a29b49d28a9b05060ccc3fb855b155e1baca0594a0a83b18ac7198b02a7ff2bd457887bb28214f7680788850c5651749e4939f01061f5c46d8e331536502c9188d2d14da4e9437388c5050a528419483350872068c51b53d1aa4e2b029cfd39f18894f2e1fe88c2a7931f2445f500f8c5622148074e3b8cfa38ea6fec1971bcd20ee1fe883a8c8322143208dfca76b1eec8d450c1a5ba2a0457c8ae710ee430295ed2bd15994ec63dd88bea22f1c1469151138896127a0a4c00d222e444c006814909f94eae82c8a8ca48f440c53a50dda48e43723bec77d0fe54e7633e86f50da54e4e0f58f7c97f315b44428185030214dc5dd4a0b801a2fe23cdc79b14154dee52f832f14894dae534832f149d4cfe0eb86b683a30744747426384c6093a505c1e114153c6e20692e91e364cfa7f4c2c11fd1202e03a81f12132202c5bb509983e249727f4c0ed21313e1e01a80311fd226e232bc6890cad3d7e7af8b0115ce1bc45554f5f9f0e3d7c5565351955a118c574534b802a4d2a8b2c67d22c93e1e3768f86a69712348cb5347808a2d2299dcb7b267307540345337808a0d6c114439d873a239a993c8771e55475e33e91d6a63b1bdc33e8856a6332f1c09c53178062038297ec4330872474c8fe827302be0f5a97ad027154e4b9e3788ae2a5a32d4451a52bd909629a2956c66d19dd4a7615c884b10294a561cc8d469d8b1c1c7624f9f914e3e7c4515251a0ee2a9c3798af0a0eb2acc55e8a9f20ea2ae266ec6e319ba08928dfc1f1237d14de29b85f4a473011411251e79b361ecc37f86daa3c30d3c0229520a3bb011487d4ca7994e2a4a8d5c0572355471e5758c3715e92e8e5688a3714a629b419d8ba2a38b2c3c5888a50a30f1c4c8f0515da7ee457450e50f383aa088a29bc5370896445a75ed4a521e513be1b08ebc8293019427780790291338e33e8ce2a2af2c0c52783a515013eee7dd8a7c9a6708b469951438d121b5241ccafd0cda2baa128ca6304a220e289dca4f0dda2922894c6870d1201ea888c707044544261fe87c5118943ce0c088c6a1cf33b462886aea1330d14190508d910a41c283bc6e70dd62aaa756c2a51d59413615381d30455073e34181cf0d61409e37186eb154940665fb8069115209bc358500f880e230a7fdc2a7045609c43f94fd9859e003c12292fd071d3f161ad90d89f77292c1d28af49f3f38d47fd49138cfa1ce448986af27de12927c3c6f315493d7e3778ae89eb72c0c3768aea9e4b1a1c34480789ba7065c6e94f0f95f62ba43a88b069e1707bc92e4ee3891e135a762c1ef0db5398e2258ee09bd7127c3694ddf8d0e208a6acc40b23a92d9e1658b669a9702cc7714d2f801a004401b4d27a95a4622683ca6920b62b32653ca2f159229f482d8a648c7f221431f8c2c84771bf411d4c9d8f8240625efc49f10ad2dae0f88351162740a472049eb947a29c452b89e3144126ae39c844b10ad266653a8a7314f629fc2318eee8c7729dc53a8c3f14ae) (ReplayFast.packedGroup 6 0x32cc49c91072146190c8aa50a38f96428a592c6430b3d14be2e690a7091603c407381030e36013c3898045002e12342b789530a5e136423391fd00d2074ca4a8b2503f5429e1b080c9033a3ac2297d30f08aa143c29784fe92a7122c2b7848d01de03c42e68045103e11249a584d90a66309ca4a85552401137624580ef01d617341b0804509ba152c24684d90aaa254a821cb0115e62d0c57d49538b9a0d844a98eb1033a3f924a9c3610192043c853454ba60e00e40e48939220e124426c854b23fa0be226ec48b01de03c407580e70b9a0d8402284dd021e06744a991071fca119c01c81c91271254e0418953002e119c0fd8ecfa92a01a24a9d3072371137624581030e264c2407785cd06c2011475880c9214e119ca0181c91272441c317895289170d8482180ed09ba0324087848b0a9e155488383f7214d122e02283610b9a040c82180e909ba0324087848b0e361c6492c915507f618d4a1f448b8792129c767940303a6084c034843108ce495c2458c6489bb17341b084dca08717341b080452086068c87e404f81ba013a821c1030b9a0d840228197030e3ac4064904309824552821c185214e410ca0184670aaa1362821c185214e061c389801712a53fae2b185611589254e2aa84d91922197a253c1c9058a0f2495b410381ce17341b080450206020407780ed2832254c00b84a692a7040c2e68361032e3ac402280e70192020407790fb01da254c0e9855500d1040e2e68361020613760d18eb08207039c2e68361008a0314064810f1f72500c7f584dd091612348838103053e547a7dcc0170392436c5ff800f1f7212448164feba806119c8fe8069054a410a073c5cd06c20114383920520c2039c88384931fd6137c26e80c5280614d4234950b186a30ac08140e78e0e0d8402292050b9a039c0c2819700f23ac424780c909be137428b90a7a3fa522c034506183de0a7c1145043a01e08a4218831d03f5403e041807f053e08a461384309fd70d840228eb109be13740ce85171fcb47f493d80689f7300e40818f2b839207a41134f1b9036205c72081f120513c0e33e86f90d5d3bf65768ac30c564a1a779c8a30a36199a73cc5350a821992734cf9119461cd2719c56315c1353e4528d33914634be30880069a231c1442c4ce18b4203bc5054cbb8cfa1bdc35391d6962b17ec6a4496388f23b520dac1b51036208440f86a70daa1f043978fb9001d244e3368885856242ca31fca8d0b5a2a2a315cac31de62bb21c3d351157d0376442862b01ba02ac08d8d8b286217c45e793c90c7e22fc1c38efd263e236478d438792c60374055863f110a18ac9e48bcf0236362c2f8943120c2244c37b83869227221431580dd01562f3c4b1891320562c5408d8d8b0be22e5c65d92bd14d20ae48604cbb81ba046c31580ab1b1617c49788885179e258c4898b1526462e5c78188d9152a2a3452c8a9117a3212c15c8f2a92270374a1888850c5602ac9e4896312252e5e5428a8111b229c24b1c38301b9249e52c8a2305724eaa489c11b20c218fc6c585f1179e2c5454d8869124e0e1e5d7867d12260e1c2e585f50c0e4e3c2b9846f2a51249e5428a6d15a22b045818afd15d63adc82d904290d32b0436f86f70e064bc4975883915d632e455740dd8c56221406e90a5124e221431580dd172e22fc4618a990f8a1eb47d8886912c62c1a198c3311469258e46c8b00924f03743158885214a221431580dd17a232ec06e88850c56249c4b1938c9977258c3159109110a402c1bd4bf98eda34443f84bd1910a18ac06e89270fae34b44614bbb84da09cc21b4b3383b21ac2493c62b110a4edc67088c310d20dec46d84211b2921a6304941129624bb2320c54f1cf10dee00894ec82ef441c6b8931882ab1bec81940dd82aa03740bb93ad160105de0aa863f010218ac44287d702ee15b462288bf29524eec29d853f27962eea0bbc0dd02aa1f5c0bb8b070c5622141bd8b1d27210dee06e8abf159e15840aa863f25b22bec3eb8177160e21a4a058af30ce629ac1bd87d701ba05540bb8b0727222afc56785610c7e4b6457d874b10d2502c579879507ea429c699900e86f72c9c54141778c7e18ac1bd8e3282ab0374599862b110a3ec40aa8bf91889055606e8b331f624584541864114d60ae49d88f03254e2afc567856128162bec0aa8e1d15e5055606e8b331f624ec4583862b110a22fc80587b32721054e1598ffe81bb18ac442892702ee03748ca88be81bb249c31581770c7e054c65d8bd102aa037446a8acc9977055406e89d391ae2a320aac9270c5605dc31f815313a605545e8c7b91a9e23120aac8850c56274c58e892702ee18fc0a98cbb01ba223c97988d52462533496e8a6905722f441978335149e28cc8fe948902aa0a949c74bd1957a16b4442862b163a29a406694a1161a41dc2a78fe500d20a940ea902514661aee06d830d0d7616420aac62b110a055445f49d382ee39a406e41558a6a14ec040862b110a4b5c0aa866282ef2ccc315888502ee15b46228bf9141505de06e8b33110a05dc4ab900b211905de5999421263e05dc5e8923f14be2a344e9923f03360ffc55982ab18be37f421b8a4514520e6494c4bd1924e18ac0bb81531666508498f80dd25e6221444788bf11863fac3c987cf07b616b4a16900b231235c40078d9b1f4e))) (q (q (ReplayFast.packedGroup 6 0x48fc06e89ff0ad204e438a923f220e54447d39117212502be057813907bf0d7442e40af8022003c0068037220e0b541ef80af12990f7e38a923f01ba27fc2b4930710ba21641a8871b0e0a3e9c959946b207e366a0c7c883117d05d609a818f07be187406c8174a40751ac75b89a6a127412c6cd4bd3801e00340088149003200f46b8868f263a1b644ab89430cd2018238ac5c10e292cfe1fd83248e2b003c008800d007a441c2d286310e2a30646ca471580220034007925b212605260a4871528d50eb676a894c82931c5c0a489ff0022003c00683ad1286269c23188330ac64c1c708813910b60d9c7ee894c8293003c008800d17a6480c7d3803d1ae2037405580ad24b61b6c7ae86d91a4e4cb44228793102e20745e68148875b003c008800d0952480c01e8037167e1c241d6932102710eb60078011001a00f459f80ab13fe1c244d38bd305aa0eb42fb85fb13261de482e88ab114638a440b846f0d5d0eb60078011001a269c01e8b3f015627fc2b192031f4e1c245e98d95260e0eb44c993198ef24a5641b857d08ae1abc35b8817037a4a5445243ad801e004400689a70e122f4c6ca83ad24063e9c1588fff10b2173c4a64bd39ae20044007800d006e2f4a984cec113fd2f4e38b8bd28e2b003c008800d007a00dc38a52039cba003c008800d134e480c1a89308a61f1c245d347158b961c52901d1071ae22e5409c8d95121e2534008800f001a480c0138d6912814c26008800f001a535416495228d5320c419586a8a60f003c0068011260e269a820c57b05d11c5638a9040a60f25642d48859260e1c6ca3553078b52256442e85b906ce25324acc5a90022003c0068fb1260e00644ac92db119e4a424accfb1001e2562983cfb1001e00440069307134e16dc38c946aa60f3ec40078011001a4c1ca3585b7134d4c1e2d4800f0022003401e80372081328665086d8a5e705dc4cf52ed80f201f403d88d111ae496c4c992d78ef2343260ac5bf18294ade52988d5149d0e4e28b851d0cc50e361c9881b07193ee62e3804506b603bc0758fb9007949ee36f8a930dc61bac54893471511497e16090d89c27384c54282b914d9349638087b31a4a127424d925f24d703bc0758a090071497e38087b30b4239cc40e8571118e4e4c03c8e589a4b1b4c40e925f1a4948162ce818710ad475e1778857030e168a8dec0bb0b011d7616082c5015249b43ae51b98e0a0b04614926b16d545d67c28f9701de492a8b9c075093607c437d867d0d4e42648ba8dbb059638dc8b9951aa32f29c446d88d71502328c54251958cba19947b6c16103492e263d080df25363db45c4405b80ae059c34586b50d621474222805b00d21854132887d0e85458653780dd14c141c64439070873b0e7c1ce50c1a382441a6f5ce631e4a1ce46f54f258d123c94894807d2379429e15c89c6a1472b1c4198ab29f1f3e3c847c0dd1ad93fae23192749f2b28dc7ba8ad08bb729745598ac30bb6389c55a4d6d9ada3fac5594f8d9f1a4dc49ef4f139e2629b277bcc1127460c3a76ccef716153a4656a8adf0ea22b62729ced915893946557846315d535b67f58e5098a71bf46914bc5953617ec5454bbda6e230425a9c9cf191d2cfe9ce87b5263927de31985c10b41265638b8bc4929318c432e48dd83da2d4a3aec1870b3d1a76437887115b119c61678e9088c34fb403441a995da20d416a84a9143227644ca8ac30c56118458486f10b6e52849a4833b147206a42c1867105c202fc05c8bbd1aea423c3ae89f683532b0c7c7856303522b82338c5b7106a1bc4a508e53083627644ca85830afa0b8405c8bbd1aea3e54449894911b9118623084a905aa35b46648a9c88c3429c254862b15862bb441a8a1913b226545828cd718a62c2c230875b0d321a7440786710cde070459f858298a72b0c5768eb715fe12a4315883508422a748518e1918a5429e56185b9147216a483450a395da2b0c20d8e5316120e641d6839b16162a1c4408d6d160a3adc57f83c120c3229c811c777193d394e16a86f10b6e5054a574d6d9ada12a43158ac315da20d420d82eb18a728e4a7880bd0b72314a6b6c3ad07362c2c8338a86996707640344c6583e22e92240c47d09022caa244c0d3061910fe21f848892a70cbc49cc6f120a50f0644088a511460f0464f46d18e0a216a2a5c6850e0a2daa297c833198913c625c846e89bb1ce427e44a78452089c15281da891719f461a807507f22dba233c06917ee35b2146c04506c241841559289204a35c40cb828d04de10ea146c045009e0aac1b09289204a07ac146819700d237f421d818502c60482146c06500ce155c0ed846d0f121b4426d4103903e208422a40e7818a1b5a027c5cd1ca6173424580eb01e203bc853804f094e00e4246856f232e1734073848b214e013c07584a7007212341e480ef01e201140819107053e5222081c0830a6607ec26c949508ce01a2027c4dd0a5e122c07780eb01ce040c38d804f0b9a429c0a580f106c201142a5893918ca0a7c1468221292a0724034803908ce13c4246895308a93196883841909220ecc161888b072a090c12580690072119c632493981de03c407583610ade00e40e48939204610622a5c3fd2162441a297c4dd0b9a040c073848b0e2603bc075871906c201143c3852f0072152c0e4930f2612) (ReplayFast.packedGroup 6 0x18d4852499f817a38fa4c9c94d10f647dc318939f176a4d4c4abd44b2349253644083c117ee184c1e188a692871ac435781ff0a3a35124a0c67f0ede21f445186af1257147459149259106230245dc87d0e2a37d436b839908423ffc94c8a588fcb103400646d790fa229c3098eec8ceb186c4db44538e7e2d143fa84530aa613ea2cdc9df193e21f43b488a504ca18243d690ad10fa343439e873f0c221a2c27d45779d722af2295d0c5158d136e9a988c10a82230a1d6c46314490dee1bd811b07590dee1df8881114a229c29082c300260dec7768069206a02848d643ad877e220445288a70a420b0c45d826700d20dee0b28576862728b46638a2682ef2a845128a9f2102296a09cc97321623fb4381402d90f60034167802d1fb100f634682470e7900de318939e805b21ec06e8245080e0f0c0a583968033343469788a4801b003c008800d0032269a013c6fb09b5006e37894ae8033006492d80dd13fe002c6ca80af1f620044007800d003617dc2fd899310f6236c016837b02720ce49768011001e00344a180af1f624c1c01e8d7113be34344ab87470cda333441f91e728d5006e0058d950022003400780190036267c0bb80af1f62441c6b88bc7260e00dc46b88db13260dec2959291247e52746a480b3129a0d3c84b92e08037006c00c925b01ba27fc2b180af1f62002c6ca9307001e0044006803d06060ccc013840f11ae236c4c991f706f621ec91f8ca316a204e44a68313128652bc36f86f116e251aa189c8d713261de43869294805b36540578fb10022003c00688d711b6264c651837a804f02bc7d8800b1b2a1b5c46b9030803702bc7d8800b1b2a0044007800d075a264c46d837b20ce185c0078011001a0eb44c9800b1b2a02bc7d888db06f6006492d887b194604e42958303004e0ce45eb8d9b01ba27fc2b188290626249400d802d1282103c43c8c45247e186433a452b8032496c008800f001a009c0058d95015e3ec419c887b105200dc6b8899f1bc6250445f839b1ffe0b944a681bd069e089c3f2822086270f6c00c925b01ba002c008800f001a0eb44c9887b0b360c4c0bb8d26862704e4008800f001a0c4c495852b0296056c626459b801e004400683ad1326166c36b89408e2b2d1c1e046d7815e3ec40058d9511b6419c1bd459b8032496c008800f001a009c0058d9507b6441c6b894ad07360c941a7894d1ffe269a1d6c00b1b2a02bc46b8fb086270044007800d0272166c60b814b00c60ef47424019815e3ec400588d11b29002e1d680af1f624c1c8838011001e35c40068019247e0c4ca3589db1b361bac0058019247e0c4ca3580af1f62276c6cd86eb075a4c1c008800f001a1b5c96d85c3129a528483e833525e51b5e00c923f115a276c6cd871506f60c4ca3580af1f621b5c2e18651129a41f409c817718ae355462f46d793b6366c00c923f062651ac0578fb10022003c0068037220e31bc4a6907d02721b5c464903093b71c541bd82ab003248fc0078011001a00f401b91071ae21c049448ca113b608941aa881d0cfa076c50582710c9e1fe238ac0af1f62006491f831328d61bcc1d693070022003c00691071ae21c54005d25b2522002c96d8fa70b86253449dc33529411c5605788cf1f610eb60578fb10022003c00688251056264c36b8138862702bc7d8800f0022003401e8037220e16fc2d29291210e05262ad871909bd00660578fb1260e0044007800d220e35c40a4925b00163e9c1898019075a04e419794af015e3ec40078011001a00f46b886df0dda1b9c9be8d9b09b719f436c43ad801e00340088019015e3ec436b88d520610c4e0a4925b01ba27fc2b491071ae2002c7d38011001e003401b82ab09b61c64380946b1b36120c189813906aa08841d683550346522417b81208627136c0578fb10dbe052492d91071ae2002c7d393070625136e155814924b603744ff8569220e35c40058fa7015e3ec40078011001a00f401b8229044a0d541b0894d01b6136ca3591b71766366a26dc55b09b61fe43568950829322b40578fb10022003c00687151276264c21081490faa421c6e6c2ab0e3239320a4c00f002200340a4493b815e23247d84715801e00440068715029337340a4893a82231c040884dcd815e3ec40078011001a00f401b8d710ad2233c464837b13261c041558f5d20ce1b5c36c8caf12ae250409c86691f4e20ac6774715a8d64c1c6cd9309029302bc7d88011001e003446788c906f626cc4c940af8022003c006814900321c5491f803b1b3602bc92d88d311961e646ca89930842255c3398c7d29a651aa5e9c87b17692d1e5a390608e07037401d800f001a00440a48019220e0b54a8887031b2a23644c9887b1a9e463474d87cf1182103c6e6859b1176229a381d1072a223e9c38a923f01ba27fc2b4803b1b36211c9838c1f216a172c4a6903f28d500ee008800f001a00ec92d870310b2172c4d38bd328d51c0e01d925b001e00440068149003200f46b8868f12ae4c744a18703240500ee0078011001a05244568705007502be38a923f0022003c00680dd13fe02bc2e785cb134e2534a359093162a264c43d931f1b361c145e9531f801e004400689a728d61c5491f81490032211c37484831b22255c7189141128538c6388876f078238c2849c0af0b9651ac2e7894d0e2a)) (q (ReplayFast.packedGroup 6 0x3f663b585590fdd3ee63428fb924b21eac38086d51f7249648bd87ab16121c0487b88fd03420aac3fb85531d1a3e5c58581dd03de00347e28a871fb23e5c3d5870121ee23f41e3934914aa0aac74681a10fee154c0f7800d1f8a2a1c0ee8a6f019a51fc4728fed9472301c5614fd994de0aac0669483086e4d24a3f4fc5a3a60fcc21b4fb98d0a21f47dc87ab0e022fe464f89de9f63068c7d84fb99612108439a4fb18b9a13ba7d3c5b729413e5e0f887011b293db62e78b909e972afc2fd8adc9e0b1edc3da800c9ddb198c330855b0ba53ae630d8ade9d0b0faca238b289be72eac21a4d9b89263c126cac6852025349e439887915a603745624be78cda19ac5188d8b145d2ef65c48df31a4e2ef45f388d31465349e78f8d6d1bea20525f3c66d0cd62ef45178a310dfa2e443b489df0f5619543f74bbda0fe22ec7bc4b899be637d452e8a59143e518452b49a394fa2a4c532905b145d1126224801700ce147c8c5452b868e14aa4b4c8192201214e1a28f4a85ef0bbc902416d8f663e5a04bca5910ca0bdc51f882b012e1cd47c8906710fa21fc5388a95151e25a4548866d02da2a342b4929c82db365404b85c31f2221f454a896915221cd48338f8d14e22a7417b8a3f10a6296440c881710ca03340b680d30b42185c45a879d152645d45448953151525a604b8f9110fa2a5439a90671f1a29c454e8d9514b2214c40c80cd13462a342e1896917ce05b24d1c87f151e21f454a8a9d0c3625a654e8a5910ca2ef445a81dd0f261e748b28a92812f365417b8a3f10562964429884d10f6221c54d938d14e23a1454680970c6e18d44b48a93170e06f44d18a911a4e2e220a4c5cd008a0522693c457109a349a5c4c8170d661b7c38593672941268e51f863f11fd25a600688171d15025e52c885305ee28fc6ca887b109a4e344438883152a3a1454680cd26b63ae446283db012e2a4c4438a71102e30440ee8f7c812f219452c82f7147e0ac44158d95109a21ec9c68883152a25a44f6885301ba2a3c54d888714e24e247428a8d26b63ae446283db1b36206c40c8817019a19cc18481dd022a33945c382e725c60db404b80df037a02cc096822d037602c44d1843d16be2e244288ba09d731e4c3d987bb15260034339819918da2a243758b2c9b37213443d938d110e4d6c06e8a8f14b20bdc51f8d951d0a2a342b480d31b361ecc3dd8a93001a066463691b71511366e0698a5905ee366c51f4e859032170c31885a101a603ac077922f1b3723141ed8ce49b2b36544438a7110f62a6c51182f7147e214c6038a8a9ae3156c6b84d95944636542dd8a8a9b2b296417b8a3f14462a747c8873520ce3e341c58a8d10fa2a54538885310322194066816d01a636542df85a10b46185c24a934515253656511885315123a145498d9b1b2a2a42742c0471512288c52c88531f221cd48338a71153a0bdc51f8f8d07162a340b680d3019a2ef40ee884d06d220aca5090671032205c36f86f10daa1b643538a910f6e126c00682270ef21abc31981d50b42327c2788e291155378e40d8c75034936ee7b6865c9ae318c46dd89490cca01fc7b64d258b6a528217bcd2505ee288c52c8817109a35c406e887b110e220c5478a9b271a29c441287190ab638046dd8a8d0b6a15a46f18a9103ae1acc22b8a8b178a15f26f1c0dd151e2a342b492ad152936ee2ad8887103216fc318935b0b4219940bc800c9ae3349417b8a2310a6296440b80cd0e6a3e448338d3914e23e3454882b927562a2c2dd8bbd107e07745d28a929a4b0bdc5118853102e2a242de8d250e6a3e446b88d398ef2161a692c2f714462a242de884d10f64e3454488171a4a1b7c37886eb15222a4c8198d5b0f661dec80286d29a4b21ec54d882510a6528217bc85305ee34e45448d25151534e640b884d01ba21ec4418a8f15364e3454a88250b9a156c6f18c09008a1c6454884e115162f143a884570ac615f4428869885ef1cd47c88a8b14b2419c5388a9d10a603341ad8bbd02da07740698d251512011438c85cd2302413409382271796327c17b88aa9a4b20a440d88170b6e528436f8d3890a729648f88b1110a61cd47c8946920ce2a3c53882b91a4934e63788fc51521349643e8a951036205c06687351516271c6dd485390a62c44443887b15360ca46928d389bc7206c40b86730cda2a4c54886fb1f8934968f885c31a4934e64418a9501ba2a3c40d8d3905fa02cc545863f1c7d34e60de81d71a722a42692cb1123e20ca454d88251036206440b80cd15163e4406e863111062a3c2cf8e73152a2f142b1847901d603bc6928a9324f619cc6c88a970d8248bc0ee88c5222a0a8480f8a890b6e34ec6ddca910e1a3f12692c6311a4a48826d3c48d1f71366e54e8d9b11922a6a6cdca9d102e233c54b87790b0e41f451f4d958b7a20fa6b8ca91104e355637894a09a4f2a6c5458a99151a18fc69a85fb1a4e45ea6a2c87310f22a74693c0dd151d3336205840d237e0032650cda70e8930261ad80450e26075c7e290db1692321416384691b752ece84c917303e201d45b781850646126c90a4b47910603745a3873d0e7646140339176968f220c06e87710ee645dc8c28744968b157c40a4a0b8c8a190c00649ff806200cc5cf89a491cb0d8460442379236239409b823693b7402c4b989a7801a) (q (ReplayFast.packedGroup 6 0x5449648ac0a45f489c62b8410a44f0b0c1ca48678ece4ad43d687ab0ed21d9c39687b10f5e003490c922102f606043f087dd0e62219c91792270822315c5438411065229541b08feca44f1da43b3872d0f621cc43d587dd0fc21eb43d7800d030205ec3979219244248bc1f983bb072a07ec16182d112a2489c03c522f887610441dd839503f60b0c4a8822290cf1eb43d5876911fa1d9c396872f0f621ebc0069219244206043f087dd0e62219c20883bb072a07ec161922b85a2254403c922710b645ea913d17b10b20d9c1128047098e1344081486782f606243f083f30876489c91588670fbe1d1c464836314a20e9444c85f71db948ae46483631505489e0bd8c56a4430fe487a917aa43305ec0c4921780ae4382902c73d0a761d0a761c7bf1d85480e39e87450a2a13ea77ec5710ade01e2721c189001934be1a48c04882b0204041841496632cc48ff4b958e0a1c5c388835d172a0e044a5d17f1a5e1b5a1c0c0ab0b9e1b7c1bd85a920da390c77e8381193e184c43d83cf035e252a836cae7154a2b8c4c58ae49dfb37a42c480ab0b9e1b7c1bd85a91c860e046868747198e4d721c0cefd070229bc530867514c93bf62c4935c870337a42c48d6d106633141e4838115b62b5ca68906c870337a42c48efd24060e0433a94351eea28ba77ecaf7160a53445964e438b1235b455191d714b52e5638280ab0b9e1c441ae85a906060b043818efd19e6080c5ca8e4315493bf638285890e221c0c71c82c101561c5c36f837b06ba2fec19183db04064b1c003861122fe37a49968efd278a480c45a4efd960a2bb457f87491df9480e30d93c515b6485c5514b958b121c140558d6d0e2e1c441ae895b172a074c0698c9f22fe480c902861b278a2b6c90bcad7242b41b456a52058b1238e46b38af6a407162471c858e9c871c1438b85a915562a9c5518a5b1562390c71381dd01a62e52381c71706ba479c31a863724561c0a8f3c87b1a9e173c58e8d5111864d643e185351c6a415c3318057237d475e512837b14e62d4430d8ab120b621ec5448d4f010a276c1e491bf8c22424a3cdc8490f35279e16889e6835306a455851ad872a0e3c0c08416a2a738d44525097985e425c8a3c409080e003284bcc2f11864754322800c967b270c64a40bb8562549205ac82f0ac616e471f857d020202ec05a8b3c97ab15cc5ea43bb9116092c1dd502d87fe0ff400650119032454a783c425248937ee93e8b06966f1a1c24d87c1a3ae167a2d9d011159e28d42d98aac84030dcc59b87910f820802699ca330b762af23e0c5710ade01e440e870716411d7664f865d22fe228c10ac51b0f1508063c88373166e16a42d1859f030e18bc3188201001a487c07d875d20623edc37f87c11bf650ec1a08c5484031e4438385a9166e0dcc3c8859f0b46061c00a809f212e3c1c1639015206240b440b9147042a080417d9217243234cc92c5147802a2cdc1b987910b52167c2d18187202a40b48188685102e027c84b80a7058e33cc17f93fb0416491490b8541243200346fd828b072e451c003938ca28f019c2aa930b2153327c3335097a02a1bfc7829031205a1b6c105820125013c1e1b985a9166e168c3c8859f030e3c1c80ac67d0df240c2783c0130f222cdc2d4901504e23c1c383878b0a3e146c26b5015a02a0dcc2d48b370b46027c16380130b3e061c3c88f070e0e38d43c39031034a205c17f80571de6001a818c2ef10ad4056163801306aa039c78387871e4f1bec84b4f0786e616a459b85a30b3e061c342924d0dba07bc78a475d8eba451a650c8211e4d31d634287bd19421a3a59bc373092a1e4680a8a35157e16e45564777830e43f21c2c3f3071d08461f9800c82bb019403183c701923fdc3c840e786aa0f240ae838501ce1dd459b8777033a0324900830129360b0c1638079087610d414f8213042242a4783438587920d541558bcb18ae05841c2410fa4da1b746f78c2681cf0d540ae80e7079240c463a82c103e230a48f292fb2826043c81490bf842610ea818c3c9010a148468a81651fee38d268ac069054a522263ac15d07920d5463a86fb1c6a345440d82c3189214847f28069054a10ec2198117032e4ccc61394949a2b31d41aa815d07920be4109948881cf207c343868901ce31aa63ac15d1a2a09c40eb878b0a4231d440b8c489a2b0f241aa830105f2032440d8c490a4201a4152822b022e10ea63ac3c906aa09c40eb8c750f1614846b5415d87920d540ae82c718d60be4063809f04e22cdc5e580691a2a14840428c491ad6205c8188c7598ea42fc219829f03fa45d636a86a70fa142fe0bd93331cb131d621d843503fa42fc36a415d87920d540ae919912d6327c624415d8792032c913815d208e31d462b86fb1c6931d61e48355208e312440b881b12d643640658e3518ea315a818c87f210e3f340eb84cb0dbe1c1c8ba903115da46364678ae6a06340548189185a942460651c833514dd45d65748a6b15f62b7455f90a71505451e41082c5269d441e2ba857300f1440653490a5866a28ca6f7c1891bdd3c1e342800d13563c1a84bc67d21b1424e71a81af0f15421e3828ba8a0c3066c8a38434a07f1e5c5805031919e209c534893b14652cee59d8adaa0271c04155822280f7495c8f2407980f201ea03ec0db1c4d01ee03e807b0019) (ReplayFast.packedGroup 6 0x87c4698ea3147d104e156883708be29147fe8a1d0b5e4ddc40087112a1e250451d894d082629545a886170c3617c4523441388be0ab441b9377129a543c51d8711128229147fe8a1d0b5e087c3eb880110f6216472d8ea30b96136c6098b510c2e104c6a888c308f241240138b730cfa07fc5bc86b3002a111c6e74dc5893638ea4c4cdc51dd113566a78c3107a22fda10fc2ad106620bc41488371002087c5808a4f15ce2c0c26a8f8915b62c1428c8acd0c3637844c49301146642045344de1959a1bdc38790d31bc114663888ba688bf1c44691438194d22d44566421f843e0ab44198f6110523844574421f855a20bc414845f160e4ddc73482ad105e4ddc4148b0718a61c241c08989043d117e6d782ad105220dc5288f43055a20dc4148a5108be291c38487791826146440b8e2110b6250c7e9c5191cba1c2442d8779102e1abc3588881115638a4237844303fe009a28cc7090ef2228c4528fd3175614647cd4fd38ef2229483387791146059c3848e2907a62c8c1378681192e37fa710c837149621ec52a8829106e29443848675174e29126d7cca3102e34e2163c67d1b5d0b1616282c700f10ab6156939926be21342658e211f122b0a710c2ad1c42233c55e4e21855a4e64710881f109a132c69c935e9c430ab442684cb26be4e647108f899f120f3c1e88bf71f153886156935f27322b0c71083c9190138861569399158621342658cf11c413e2643d8c30819303247c44f8b993e34327c4c34505f538861568c8191a22a2a618c8a5114e1e1464f4b3391b62af2063c0c700f112de3c28b3286bf12dc94f42ad957e0d7c1568abd1862314c9bb4c31957e0ab455e8e5d157e0d7c1568abd20ce1bf45d38f6d21ea491a4abc6351c411fee43d805d23ee17043188037212e30bc2ed8956855b2afc3fd8ba718624ddc7b0894d157e30c47b082ad1ffa543c9234c31957e1fec69147fd82ae0bea3fdcabf0e0a0d7a156c7d7157e0d7c1568abb0ff61ff46188ac30f2e3e245598f8b0dee2ea417693771902253455a92cd22913e2e55f835f210e3d827c4cabf1f1242447b04f89957e0d7c37b8ba698632afc1568ea906be30c455f4ea9a5e23d8443d94cf06b20f2404291bf171930c637b8ba917a64dda3ffc0d31c4d0d7e1af8abe8bb721ec62285c10c62103442e8d51062e119e5b785a487034ddc978870926010d7e1af8f611c220ab42ed835f25e23d841ae8d23278e21741c084668bb70d7c7b090f5278e308455c8ab7157a1b8454f82ad157215dc3ff84678b822aca1afd50f1e861c4455c8ffd06be2e9c559435f944e2a7c8228a5c855b119c618937725e219fc15690eb06be0d7498d93e303ae1c448f98c4700ae09cc780882110361acc5bc815926d2110c2f985db0b9e13422edc5a918ea17042e785da86bf30c49bb8e6925e10ab661892f126ee0d7c1568e698b960d74623435f98624bc41af93769c5b32cc17c42ad98624bc433f9377008e38b473482c11d521bdc1ae931b03ae421c64e822b0ee60ab2754d2f12a264dda734cc3126ee50bc9784e2d98624bc433f93770ece161a268c7111692311c35984d1008d30c62338b451ec2001c36b4b4590fa19fc3b78bad1146059c034826f00b63f4a233c46718622d147b0887d1c612d165a28c3088cf119c33f8775a78e3d82233cc310eea21f4032806708ce353c7b044678e1e119a618d2f126ee19fc6184e218c6e00323ffc7ff165930c63b8931a968b1dd443e8d4e85a30b4403c449f893e483c61844a78e022bb47cb81f115fe19b42538f891cd2295441a80e906a20d3c5848a39019a2d141938e21243e03dc7548a87265a0acc7164ea983e21c042538f89168a0c9c7cb8e6914aa03a41a8834f1472388490f80f324961b6c07b80a70d12205c60b9039054245bc0ed82250986323a710cf89064e034c58480cd0db21b5423c8f0501f205fc0c38ad30b6a3aa42c8855f0ad22b8471085369d532c240668aed106a2bfc33682b310ee38b67c78814968b129c7c48e6901d20d2454e835116120ca45768a55106a3e5c57f866d03e21c041ed8ea90db21b543538e591c5a2a1c99682b307362d1466d82e7037a02cc9c58ff103752d1615980cd16893aa62538f891cd203a41a48a9d06522bb452a883503e21c0440e86891d5247047c5800d0542156c6474f8ba716100c0598a8705663e2a754c4a71f1239a4074834f14720d44584832915da295441a8ab10b7a3552074c1f10e0239048ff81852052492c90f86890db603dc0748ea9241e011c7fd81db044d3aa60f887010db6470400682a12a42444426189510fe539a62538f8903e21c041a18c2923ca314c78d818520522c24925921f0db603a4734928900f6124c02344a783e21c0434384a706860b0481491e4894f1c040f886870db2126c569848f15621b54782801715da29542538a9d21ea2c242d88b090de23aa279ec34f24e1129e0f8870105560d2425383f92026011c8d98dd29d5320d419c94a090cf005c3448f3c8fbb1ebc3d8800c8e6305ec0bc83268e5b1c1c1a88ea88823233454740d58ece23f43b487470e5a1ec439887af0f561f743f0872f0f5a00340c0817b24324884433922f01aa10441dd839503f648aa06ac17b087603541b18b0681ab0f6c5758af514da294c1b08a3719ca035437189d5142a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f48f98ad915ae1e541e149e79c6621d4577894d1aca2b944f38acb23be1e4c8378b4f1551477e719869d10ca3544460908b880e255a6d6c3951682093a1e1ce3310ea2b5c4a68d6515aa279c562906f169e2a8a053c2c9080a4f2c4608541294a1f3c8d3828b1b5a0e5c1e180a702951a7634e8aff10ea2b820d4c1a914a9365e0dd8efd10420d4c5f64571a11606ee2e08c19037508e655e88cb1585079e5198a4f180e2a020ddcba70ae218bc319800d0b823bf44108819103a1c4438b81e723be217410b81bb1b2e091c11c8c9f1f3d15c65d3923f130617042b8856f0e2e48842d2938301f5477e8ef92c0a48f4fa454d523f8b8234426ddce790a6a36ea915d22b245f05ec8d2522ba34a3fc40d25221894214c40409194a3bf15bc77e881908ce165c8ef85c10c6200dc45f922b25d214fc910522b8c62468488a9353273548862d2831710b948663358cc6a3e72b6c43a8af896cb190c5b251e990ea2b7a8efc81918893d565458a231eaa28fa8edc7c30f8a0032811d2e9093a346a2cbcefd0e0a165c5b94a17949e408c52444678ae23bf440c900b188a170431891db142e119a8e5c68324c546fe8f4911b147d45fe44091ca974b07ac5d249e79102279a638c87b18e1454e41a893ea29716a42c0513d914642063088baa977b306c21d4b8982260c9207ec71701f9114e56a8563156d083e132826b08a503f642c85cf10b21704014820f10f603f47088b8914aa2b4c51c8ac30c563c5a5c4ce11041e21fc6b68859027216a442d8329110221ec07e8bf321ea44647c69081124e2ef45c48ab324c229da5c4cd6d227a186c5a88b88a27b2984a1b8a78977b21ec71e888110fe289c5168a291456186c5de50d5810201fc3ea4c71a15a31c49da87e49fa31a1c4d540b1816201e2107cfd110b2435482e820f0ed217046b685f10c5a02ac31489bb18b73c1462d800c9fa3083c5e590d5114e0f3482e90f51fa21da442c82eb23be0e6407e85c1265a04e471e9119102a3e8406b866d152a28c47ff8aba9fa343541078bcb114e057c7e85111906a20527e8cfd121c222fa7e8c95713763802638cfd112ae31c2493c92714e1435610787810ed203f461e50d390ea34e27d0cfa11491428e46081891aa1425e1ff84369fa729f453989c314e939ee3c988b481e72a1c1598a54807303cc01c4e33a3da29fc43c8ad89bff38cc5614d3982722052264c3e92689083e45188a502ce2164308806904d619543fc40fd8e121de407e84c9102e216c45188a502ce09ac034851d041e37fa495c92b1145132607e87090ef21ac4107885a81fb1de438487f90fe2132403f87bb05220a3c7e98e7b0d5e1ac465581bd1646206c4408d3910b6216419485a9174e173c32a81391ada4a844558015073203f4193911905ca420652a8a1d148e29146688a3a9fa71de43848fd30ff113263bc87090ff213247e9c81710b2195445144c98ef21c2473287f10ff225043578cab164621ec69c88590faa132432a8fd2a08b0a3c14087f0a047290475b8a428d932f8431890af0d9216927f8d1a500ca058489e4ee991863aa61ff800c9cd31c2c9f84e3b8a4209c447e87890f1d38869da87fa9bc309b464f4dcf85460ff421c4d0f90f6328a62ccc9f0796452a4c9c8ab084603924a7c2a325150b865c282e10b051fee58e900b0ff51ab61fd887b18e6402c4608635099f0a1400644cb8346316225dc1a30b9a199a1d6c3ad144d0ab635886b7102e1a0464b88a8843f0d6ca2841398976087c1568829027220dc528940b09963e2458484cf0d5a1ad40ec8c9f129d1ab609c82ad105220dc52884cb03ae0ab441481390996502c41b8a510f06001c7c48b09043e234c6188a9910360d5486a44bb82720ab441486ad281612ec64f821f106e29442658f891612253e4698a9910670f2445546ad82720ab4414821f106e2944a0584cb1f122c243c186ad000e234c54c8bb50eeb206c67444bb8976133e1568829106e04e4528940b0996087c7c48b09102e1dd225dc139055a20a441b8a512816132c1e7878511560ab4414883702722944a0584cb096e0f3c0ec821f1f122c24419881b05f212ec1ab894e89770ab44148139099620dc52881d928160f3c40d82ff016620642fb806308ae43c406584690976133c0098d0f06e615fa419c2ad105220dc09c8a512816132c10f8f8916121dd65da894e8827353c02b917e8273104c156883302721dd4552480187a2454a295c5cb183d04e620982ad10663d8497884a90272428c2958a9117522e5460f452b88263d84978821f055a20cc4698aed10f6353c295902322fd14ae20982ad1066087c09c90a309521f5c8368413055a20cc10f88d315da4bc429586171aa221ec461813921463d84a678a2d06f629ec616935920b6298a295c4131ec2533c97882ad0272428c2d584a910662004295885d172a216a3fdc635001904e62098f612122104c156883302722bb410f88d3152104e620982ad10664bc409c85db14c504e6209821f25e23d8409c87fb132621ec1bd87d70606304e26d91f70c6241246a847fb8fae1fea4c9c413055a20cc7b092f110f6162410f87d7192a353c318875d04e61b5a09cc41325e221ec7b0821f0fae04e47544413843e1f5c22f93770826304c387cba70b82176c387899298270ab441b845f14aa) (ReplayFast.packedGroup 6 0x25cc45f88c30f860ffc0574773a566503c924858f1996036c512472f9106430c20689a687030e0451946a7910617a42048407134d17a644188c311821f144ab45e195262a345118a5920962a222bac45724e9134633f857505820d740eb92cf09a115d633f93e2848f319c55c41f5993a279a0daced7191a01e209ec86d1dce2a12097c1cb27e500ee2d085a70b7e1282007cb930ee64e3c4448f010cfe003c00a8575027a17bc95c86270c5a02ac37b805d17bd003e3b9938f111219fc007807900b213e489580ab0dee11dc13f400f801e1dcc9c78ba111123c0433f813b01561bdc0da88230bd200ec3df91fb0d4d003e3b9938f1e0219fc097856d01561bdc12385ed09ee1cbc6f58db11e7607d42e581ab001e32140ca89d6848f222431686290bc200ee01d824704fd04be3b9938f111217cc2f792b9025e1cbc313800d015607d600b81f519752e8608d8b9381ba1dbc3b3925896e734dc9298b7485a30b3c1684b6788d23b8a58dc1a30b9a197a4f3c00d0f7e31a2401c5bf17b1027e1578803149e31ac1e482f91636021458284211066279c53481d7013d2c6e15788031636293a401c2b305622a0453480cb87de22041dc8d6b1396229204fcabd055e0be41388af9102620444018ae71c6a1e2c28d809f0196068c25d866715563d7c2d48cc4813f0abc04f91ff178e2bc45868f7696370f244fbc2f903a6327a4f3c2af05720ac45408a4f077222046358c49114a484417c42fd93ce47f418f8c3b085a0a044ab87fb23ca32340fe88c50726205c40c8883294a3e8ca53809f05f9279e18f843303fa0be24e7c063176a2fdc0ea8713102e1ac24e5c521086a10cc0b0826d00d126ae34289cb18e9265e1e480e711490c1e43d80850a422292070c67d0df6039c819409b902216ac24188470ac626dc5d08591165a1b0430e809b060e09f407049858cc2199c31a855c901b2c0c435918f01ba2b6a17bc66b22a503ae075921e837703345808b051082210c4228af1159a29a40dd810f86a603c4087882117863bf2087c3530b923d4c58f849d05ee0624087881f29c90bde76b8984821f172458f849d1ea60624a728b6f05960b3408741bb960a21145348843159a2104578880d019a2c0417b89970376273c33e86f7135603e44fb49ab9cb21a9c177831d246d265e582884514d2210c56680cd16021b362e08c2085ef2c144218acd019a2c042e086cd160a210c566884115e220340668b01218e06ec4e7859f0b4619f437b82f68d9b2c144228a6910822bc40668b01132e26ac62786cd140d26ae58289ab139f03345808b0510862b3440681bb108a29a4420811d15e126ae4228a6910862b34420917315e1265e5828843159a03342e08b00930b49b42ce8e3690cf062472c480d90ce2bc4423880d1599219e0668b010b9603347968b00901b03346068b008d3b06f480e46579e0a1b6a056c70506a202b21ecd1bf143e28ec19b8a5883b70d9c5f4407380e60d9c05585cf17d101ce34e8e5d015601cc5c9869c823b1c141a88f1b1b062d9c02380ada03a047465640738cae02ac38280dd015a02dc0168985008e01cc1a881f1203a32b4433811d84d2076a039d119023a2a2c0398ac2823b047451f8a55223a28f208ecf8d1c7a047451c862b1e2e2b4a08ed1190272203408e8a8b00e72acc513807314b9047688c899707b23c345188a25145a28a4844866d0ea2118c2b0811c932f296488d8926930b1a7405585cb172120364068a3692ab1b5410287f6901b2a145688a9b1eea29b23e8c6ef250d1a7605580dd016e2fd4960459985de166459a4657a22e02aa05bc60901fa02ac06e80ad10fe02dc2e78baf10ba25541b28f9e8be32c1409c8cd715da18ac7f045dd95fe261458241d186a22fa205bc1d1002a02ac43f88a30bba1bdc33e8cf717ee137405b45dd81fa02ac06e8383015a21fc88b8f9e897b3adc53941d181562fd405589970d3a0374056887f101a1bdc25e8bf71bba406445486b11046074471444bd8156203437b899701ba02b425e82ef0be112f6055869d101a12f400b80ab0dee21fc9e9805d0bb912f637b899710fe12f205bc0fd01561bdc43f80dd016e12f674785f302b23aea05bc6f7002e472c0e5865703d62dcc8c380b7097a1f444e78224901b03f406e80ad10fe20347cf49978d0e1a2403c480d8d3a03f405580dd015a21fc4d580cb1bba20344cb49ab80ca38d4a39499780f215cc6ef480d86ba2c6a34ec87f114603f4055887f01ba145434e86f70f1609cc453469d8d3a398c79284dc8d3b14ec3e894bd00fe44a44d5402d805a037408d932c805b2194719869d049a00b4402880d23aa255a406c8651c661a74126802d211620164618c2d27920f0e204800c849b3bec8f48afc805b38cc4a683c30d3a219407e8e33014e299c126837b149a0f0470c8e35005a28c41ed8409080e069400681cd1cf217041c58aca878738cc34e887510ca2ad44a680fd014e298412683c11c3238d451583c3118647dc30b907f15890f0e515837b148e0f6c2048407034a00340e68e790716040e2e08ac4805b38cc43280fd0d3a2bbc1e191f3101a201446188c10a821e4ca52800d005a0a2c03c899722fe229c5728e35239a1b840a58b6d0a3e0e5c6128102932f015c4cb814b071909366b58e4b07ea148412643c393ce)) (q (ReplayFast.packedGroup 6 0x377466785a912ed3776848835914ee435c33a8a72999f333c51e4b49969e02ac53c8a7514f629cc5a48ddd21da2a1443d8e191442379c2fb88a308ce34b482388bb1479379e7058a749bbb29cc2d485b920d228825a4ca7b169216a47b54b49815629e453a80fd150a17ec7058a729427284c8644b3f8e262d2231dc5b9017a2e72233c0dd14f221ec18a84671f9e00dc1fe8a7d14ee15a431d8a83216a230c51086172176266663e8a728c770c5443d8467006e0ff403f80830c76266452b86ad23523e8c64d928d0c9a229c215909d167d326e0d1834b0871266618a84671f9e21ec01b8a771bba2a045da83fd1936288414f852a8c7721ec18a8bb508ce3f3c01b8a771bba2a041fe8b1d118a295c1428ebd0a57068c6f3446790f60c545da8a7f1bba2a043fd895714ae18ec53e89990f2a119c5418e6714ee47dc29588be9ccf29fc53e8ddd15021e54424887b176a29ec3a48c9b14423a3c2e68e669d1f21ec5da8a7b22aa153c7e9452b94f6020452b8a7f16de14d42958a771d1e455475eca21193716d464d4e8f94f629fc3a485a9193628842e68fd2993729ec4138a7d0dc224ea295c52b0b7e29cc75b8a748a5745548cf446790f62ed453d90b51186288464d83db0a5629dc2e08467164914ae837838b14e614ac51e4ddd81fa3774541499990f61c3e4ab902d118518ee4ab8c2d2016462218aca71062a2a0c2ed870f14ee266431d4b2397ee2c8a4ccca8314e221ec6518c710ab628f4587899912ae360e38c8e00933321ec6518a3d105631c452b855b01ba29e42b48bd714ea29f42d68d83294220fc2e686df14f619742fb93188e1f176c43d863123ee00dc2df870f18e2156c6e4840e8e1f2a0418a8ebd150518ee46d8a808bb70c54541887b232e29c443d8a3d067212f42ed88db19da2a022edcd5912ae30b4a4788c2897b29d45398a7d0dd6414a18aca7101ba29e443d80fd062a29ec7c4870f14ee3d0c2b48a73097a34344538bf70f060e640af89850b9e28842ed8a7d2176185c6a888c30cc614d482445db947a288453a8fff0dee19f41578b6b1be912f618a8a7b1f1228f43878a770bee29d47fe8f30862b03f45408a7f0bb6354431d831514ea1c6c25e463b8bb6488c6a88957081618c430b887b0d2203f47cf94cf0c75176e07e869110f61e4c7478e350bb63e7c4538007299e146c81785cb0b82415c5398a770cc641bc4ab88bd23aa29f22edce8f0d2203f429080570bb628f4a67835d2125176e07e8a8114fe1d2434882d50bb6295c88c89988bb729d42fb85da9d1f21ec4518d4f0bee28f453a8e8f14ae176e48785db1442352453b4e8f90f6353c51e80fd150229fc3a4869105622666747805d14e61bbc4cc4e8f81ba29e453a8563027229fc9ba8e339d763a3c6a9cd531c653aee542813d01ba3762747cebb150e10847474ebb9d7621949f28f1e9d77108475d4ebd91b629c275dca710ed22a044698a871d1f03746ec8a8510ca083c5409183147a29c469688db1506386451088bb14e9083e06e87690f5a277c3098c9f0c22083c36b4e8583e205041934d2b9dfa34ac90981ed1e2939de1fd8e63869210ca72bc2ab0ab61c646e687f90ed21de43c08bcb187a002e76e81a10a82395c21b829100150ab671b82ac9c9731043bc8bab1eca38de45581d5193d37ae5979095174a3bf26efc63301de30526eec87b194631c488c8a3d01ba29e45e98a7514f6377c8f68ddc9bbf108453f4ddd8ac636c633690b29b0729d443d841b232e31c488c8a3d18e2360c30b86310c75360e06e8a790ac620ac0668bd71aa229f43d68e332649359637d848b05e5354e06e932c9a5b1cbc8618cf792ae230a676c87b17ae1c043d98bf109b6428c318895710ce309c70086870db6156c9074cdd88364aec8bc88d301fa2a02491c92303c9335e343868928051b1e3638cec998b066c3314cbb9032205c24a85bf0f8131d68b7832698d70d2478d4c678272160444c8ac0989f20c481d4c25906242224ccc1391331300e4218e8497db19ac66e4bdf906239da053c0dd014d1dce2c48772974703345d144c990de13220c1c1831d792f6615894c893571ef44d54b37802e472a387c0fd0e1d2c46a158b1090a70b2c5f6475f8dc21d7a064c2c1019115be2b78b368f371b843cd47a190921e8241ec2c110a50b3660180b6828320f4067c2cb019d01e60a0807881ef03dc03c40c3818601e2062c0c500f1051e0a380788147028c03c40a5814a01e2050c0a100f1033e1668078802b0054067414b802a052a07fc01501fd004e009814a81f7004c07d4bc3978a2a3a049c0cd012508e63b78767038e2c1c11c92592162220c6968c4484731dbc3b38b03038e2c1c57a86e715a208e451b85b523261dc45368335174304e4a5042398ede071c58387671e02464c9d2823914da1dc692c84d1a186220c3fd423982722c0c57a86e729420cbc0ae92b681bf187406f8d52838f1d9c3b78f01001e134428c87110ee2543c69f81c71106276c2f486a707b20f6c7aa934d11b2079c81541c7a5820d8c0d08b93038e2e8411c41c796164d341ed81c7279d2e86a8285fb29ee232ca798a4e97272b6c56f88cb15c1279e70c8a3293af2aac4d3c0bd0b7238fa436c1a11fe9178e2f18b0a8c8b2a3c2b18a8a815f220c4b987bf2162191405747bf9106) (ReplayFast.packedGroup 6 0x21ec07e88c3159a192437484d5114e228c52283990e8e4a6452f80a72922331c64a8bb51ffe2a32610c5c118422b44668c87b18eb475467b4c218b822acc06e8ac50b962a8409c85a90bf62cf47f58c94967b201418a85cf0b8228a455989fb0652301c88b8a4489ab170426a8e11159902d605a8b3c89ab445c2f485c115962acc2e58aa115923084568887b09aa3adc64a4c218b82172c55085e915962acc3a589c317ff117c64a41a590ba38647f891a506c606921a9c35303f231d47db4805910e06ce40281b312ad2efe2e08bb0934f1c1461a458f8d0e03da1e1c3c311850aee44782bb1e1e3b7c4d3802919a103662b4861d01b2163a4acc48d092201142d48da7024e04a4062819903922ffc4ac4b97808a3cac2ad85cd16e2138422180c528a6049a5c8c6331f25269e44780b51e1e0aee15d8e6684771b0413e86bc816b223c7fa8e9119ba17ec31e89a71e2621240168bbf0272158c76b8b911dc6280411d8de913822b943ac80b4934f269c7f085c11a2d269e7998c21172e223c7fa8e911722269c66e4fe1911e3f847488ff5847602aa7f0c569111e3f84789863d09063b7c1758ed517213f8687a8ede9f4b255c8384f7598fa3322771c5b91a3d224615587518ab6454231ec23b0ea10aee4478ee31e1e232476c80dd1d223b7c3a382bb07fa175c63b855b0c2e18c43298cd11a2e4a3447285b10ad23c4c5a88b9085771d1c76f888f1dc63c3c4648ed905563cc4448823b001a066c1ff8dfd08722e4419482bb0ab633442de863d29410aee4478edf05563b8c787874711923b64798800d03360ffc21c832912ae224415d86650b525282798c55327f93cb61aa82ab07f638846d282c1198229f418f819b2469346e2d6883e8f9b16d441f423b9dbe223c11d8f131a363c3c37e8f2d0f663b6444a88cd0f9a314c7a08cdd172e4a645c84f2d911e346c7878f2d062a3b7c37e87470fde314c2ad8cdd02362e5c6688e911e62269c5c84f31911e346c7878f6d1dbd3cb676f888f1a363c3c7968f6d17213cb64478d1b1e1e3b7c6298b9719ba08ec7898f0d865a301a77dc8871ba23af64ab88be9a37346c733c8d70f99346e4478edf1a361ecc4648ed89c5f066c3f385591f89346e68d8edf0e8e43da715c6371d792f762d894a084773b7c3a38f0d09523dd45ee823b0e02437c1558fd30d0e38ba66cc8431d2d1d062fd8d2084773cc47ba8edf0e8e223c66c83fb081a102c3e6800d1df61bf411d8fa50e81336676f8bf11eea3b7c40b90de97bb3f8424d80cf17ba38ac07c8cd89c572f747f0849b019e3b7c71583270e02399a5eecfe117ba1f34447849d1fea00342068f2c9feb3dd476f874705061fc468dc7011dbd1b7668d80f7063a1a1c36e4fe19dbe3dd47e9c70103e21b6a7bbc5bd29413dd67ba83510da13dd64478edf0f663b644648f0e9e631f344478f2d919a3b62792c68728a630a2786cf0d19a13c7e7828c270db53c3676f888f0e8e3b9c1a487cd06a23bee46b8f0e9dcf07c48e081410dfe39048ff8185001a3c1414195211d8a130c3f9463da04e4b9a31cc63d0c7200325e7c7f11cca1f523a8cae30ea22bba11dc6fd1ab21ecc5e78bf10fde1034299823a9dc7397476f42bb8dbe3e6a05ac815057602d276bc2eb1dbd3a3e78290bd1d1d3af61ff923a9d1f3c1400682a30fe1399e24d849d01f2282407b4de78c660032075cb210b46167c07780eb20612c8640e8b211df9377624d849d24d5359e2e6903c9a2f2b2c3a88ac699bb2aec3a88ab699a32aa43a88aa4999f0fdc1fc800c987f0b04a2f4c0f81061ee453e4b97aa3a29225c8ca310ea228b25b5d1fd086a10cc0d08b49855201a253ec957118929e637f85510fdd05fe53c817f002529e6a13817f029529d60cd909694e745542eb8956947b0a9c8a849eb8b862c7a3d3c7a71771259e38090f6921f16b4a5746e183462392209d02d1416230a18ac90f0826295c37083150b82074208ed1b90239176e1a88bb2862b29d45398a770b5630fc09c83150bb634ec53d45db8826543c52b40958e0a2dac4b3809505960b0402380ac88271b843828413175229d469f8a21174e29dc18a8c0e882727ac69f8a21060629d45d38a77274616bc42c85cb0bb62a1c53c887d0dae22ec2098a3c94f302dc7138a7893d72e5c4f58b910dc127ae2e78a75062a1b845108c530b82333a2edc6e11b16176a18ac31514e9259e0a0854a8d3b19b48e143158dc2445c3708705062a2e9c53b4315862a29c45fa86e0862b21642e78a21121e29cc2d58561147a106c19b869d150a216c1a88a572232420c1cc86d71a2e0c5453c8cd1150d1a76510841b008e17ec53c80dd150e27ac51e86e10d3a259a487c05d0dc31b847a180ab14f229d43708b4914e229f466e8a871306243c18a8a21150a2e5c2fd8709174e4c04667ca77181f352451e4a7d9c3229f42e08ecb0dc129f652b8a2114e629d42dc8a7d109202ac53c856314ee4e8c6b34b499d461b824c1c72f0bd11b863708a5701562d245438a7d14f229d46078a730cea260c53b499999ba29c2370ca7d015629e45a48e1906062884543884114ea04e453d8cdd14e2333ca6e8a85084229fc4cc86e12232271a370ca7b15021b8453a85630cd642441ac83c914ee14bc60f85cb23ad26662dc8998999f158c07e8a850bf6))) (q (q (ReplayFast.packedGroup 6 0x2b2469380612566297c05a8a45065a301c568887b05ee32545da8041151902d62e0800115922acc06e8ac50b962a844568f8f016a2b4443d80fd1f12353c5668c9519161d1c90c40b58b5217ec68f8bfe80c317040008ac91566172c550898300c22b44a8780b480c3170404e8353062a000455985cf14520fec546804126023e243814041948a52446b4400186a602742e585cf00020fec4c1840b12ae010443d80fd1aa21e4ca87835110b6479c36f8f9f01b217dc0c78de9165a2bbc578806115c5063e5128d49148103662138ab880830274000898307f60d4c2e085cb005a0c54a8790f50272037481b92c507420104123863c8083010446c8aaa808301048378da70aed0106572898b15cd00061a98315013a0f6c45685c11f1e04e42e585cf0b52037402087730c2e101c2f082b908be3a8c8df934d1346440c0c7800101b2277451586190bf64a6c22c857c8bc3117c3888ea307b2345a203c353013a172c43d80fd1aa22ed426d8e312091063e82d85e0808317044568f8f0b96173c0208aa515c6298c8258a2c808317041a983150b96173c2d4818f080e03f43eb88ad1f1e03740208a2514b6416c72e8a8880834acc7f387730cd604e424186e50b2208ec9bf852d1ca605c448084b111e6010452e865114d901062418ed50081101e07e88ad1f1e04e406e8aa71572091c69d418f8b820d4c04e83db115a3e3c09c85cb0b9e16a426a818f154e2ae45178a650dde118c4d1838b0ee6292c30b8ba90f7e2e54921418f86a60c5406e85a90b82173c2e588ad1f1e4acc09c84d52216101c15c87730c2e19ac0c7905f1545063e837898b0f26063c32444078cd6297452d8463090612b483787d9198d0d4e04e88ad0b823e3c2e585cf110e20142038409080a255c00688bf0f721354353880510d237a41a9809d0812101c006888712ae22fc3dc8793080a0f6c2e585cf01ba1bf4836896306f60f043a38e9912da2ae4a698a9e92db2d54512838b14b5258e5a58af490d30d4c04e8405100a22b42e08f8f0b96173c4a691208dfb17049598ac515662b2c52f8ad106f625345228c950bd30ac44e344d5a6522b321a9c09d0812101c006888712ae22fc3dc8793080a1a9c40283db0b96173c2e08353159a2bc45198aab14d20e2c83792e508be2b9a1a9c5cb100a170404e83f50812101c006888712ae22fc3dc86a711b240da18ccab915762a7c3749074813b22b42e08f8f0b96173c2d485e909aa027444388051a16308446194a50c2e255c31a828b0ee6221c1648b69234d027626a85e9005a22b42e08f8f0272172c2e785a901ba0c5418c8353111e027437e886912c6091c7dd950f0c79258e96a884712c6223c01683a512da2aa454f8a250e9617ec05e8c6692db211c4b684831b222fcca878e6692c72a8c4b6896297e7364455d496d8dde1ba4a878ae290d30c544568f8f256621a406c896d0dd22fca4b6c0d912da2fce5258a07a4ce2ae24b6d2b10c91258e56b92b115b121a6959888f0fae0c5401688ad1f1e04e406e832907b2396c6f48edf20da1dcc96a8617074a231444c8bf30f26091c36f9379165a17ec55146fd813a0d4c18c85cf0da20d1e447832917ea23647aa40d994822a7c6038a24813b03642d485c1013a0d4c06e9117068d19462fd8fea868f223c09c8ab9048e3fac22f8ae281b302742e59117154d02761a983190fae0c5426a85e9115a17047c781390b96173c2d480dd0d72211c1a38fe70ee6185c46287930c921d2c4c5896d13e22a7c5518a2514b617ec06c8d9908be348c1d3906d0dbe0272324caa91462412c53343478b9e281c980834705822fec1018cf286a70c643eb85e90b82172c1a992c509aa0d4c18c85e9115a17047c785cb0b9e16a443d92231186185c4ab86490ca20a14147877310f61f5c5038d9f2a1e3e7a1a9c3190fae0c5426a85e9115a17047c785cb0b9e31d440b881b10f62abc51b8353118a1bf453682b910d233744b186d899bb216c1948a3714da036c4258e748dfb0d4442d86cb063d0d4e2e78c7510f628dc40d881709aa22b42e08f8f0b9616a430b8957116e2d44536835328750c6626a85e9115a17047c785cb0b9e16a406e86fd06322bc40f38cd11605079e5198abd062a00b409c8ed713f61bdc66e83291022079c980835914d2502482c4ed795b617ec5558feb15cd3a468ab889899bb2af418a813913f61bdc19481e7260229a495e8b268633172c5558abd0bd2135435c8cdd1d224bac18c4e9190f6230c30b89b699bb13542e585cf146622b42e08f8f1556120c76a950f14d11bf618a85e90b96173c07e86fd19ba2bf45778aa9157628c4733870910b60ca46038e111499399e6d38ae499bb337437e85cf09aa0c5406e8ad71cce292c07e824715ea17a401681391d222a4c1d0863d0e124c044d1463d8c7a2262748cab90b962a9c07e8af51752375436f8de915c618f46634e6781fa399a37ec7b317e229f446286fd102e193c5a94e6795ea2ae458a8a2e99bb13542f4802d0b8243d466e4da78576270a66ec673108e22b47c7813919ba205268bca6d143e29746038d231475337670891189843221c6e88cf689ab17042f485cb15422acc26a8c21159202d42e78a290b52337422f8a4499bb03744cf8ac489ab17a42e08acb18422b2433985cf14522acc2e58aa115a2) (ReplayFast.packedGroup 6 0x250402e41a9937e06a25f0cba71f1d26fe88b8aed15622bdc372866b137e2b4c2e08f6b160a017442e8ac315620d741b3835114aa28e466388bb0eb62c2a4dfc62b158626fc1758e1126e526fe57b884715622b0c0558dff15da2c1402e89bf16161bf44a58a8714aa3ca417b4b9b8b86371a5b4c1a3290e2d662a98e650fee3a9490b4b55865e296437093f696970aac64d40b181ee02c2595c63122122caa324c64913461f1ca634b3d91061ef44d14b2b910642c43874b1d82ce14d43314aef9e1629f24d3c9a713a12b9663b87b9031e43824b4c5c312d12b2e4e8898d16552aee56e88d7151d269e46b89ac9347230445f83fd12ad25c68468afa92db38ac7474963902e230a4b0c70d21ed219e1a583fb18ee2c74462881b0f724d82177c2ef10cd250e1b18c46924f22b442081bb25f22b8c7d68a9291e72af47ff89e691b3232c45bc001143121a636f94ae900b0cbc19d89e513ba1f4615583fb1935025634280948f2f0a8c0d194870872015c927477380ce018c30a4715a8764f0c190463d84de058c03445f193ce2af456d8b1515990bd65198d07152d031e33f82f5018e3c0435845dd8aaa11b427045d1a87a1cea1b2c19b1f890bb61c784030802003202ecac300ba2c2c176871115fe1c6c2f842eda19e17744a683150ee62e9c5698a9d1a7e28e4a8794b480bb174402e82ed0e222e9c7a094f517522952176c5d115fe2c145768c7d12e101762e885fb112e2b84055811b00ba1bdc4fd82ed1e822ea419491191472420c52a405d8bf62b84055805d0e290106020888f0c7a0d94000877395fe31f475185f080830d9400087730fa21e4c69f805d008e2fd4020879714dd0106000836516161f4469f8a39116e2b4c54e880506f60102402c36500022a743e88773161634fc51c885b065201745618aff1f3a0ac484185f10736253418a47bf999a47923cbd01d134e07c41a88cad103e0c7c1348c1c86cb22b41b289e703761e5c58180b7100a1efc5348869116e2b3406d90ca916f1f445d348698fa216a442c47bf8fa225823cbc3650fa24bdc45782ed1c322e9c7ed45e597524bda1b2c79706ca1efc57e436586ca234c7bd4365816e20143cb87d110b60bb442c83650b5217944348ba7159521a62b1861b22e120d607b85a2900b2b6c3cb8ad88fb31d2466347d18e0a1dca3dfc8cb0f7d1f16a688af68ee71f149e28773000253423e2d3c500022c123dfc00115fd1dce0008af68e2b037405b8b9a8e07213492c46fd90fa1c522edc6f71e7104762ed811c8d9321343718fb915ed1a9e3538b410bde17cc29c800c8d4f05145ac46518e0e32b2324cfbf19ed18f62e8938c8bc3221c6d645d1911e04622bbc483151115c65ee8a8c89ab18c48b444539f0a171c07790150b3d109e50e8a43080f16eca5041b3910206ca123c957078506964298d2a82330004960402d87360b9c6318d4b083d00060008ecb005902d6318859f0ba24692016c00110b21c5c1238001016a217401688b711062d3c70c94a506c636ec0d240b5969e00b400080b50f661f243e38c7512ae003406bc081245d02d6016800110b202d4461829101ae1ee43f18dc90019035e000885d169e00b470c8363245602046dd40b592ae3864000885d06a2185c01687c50f762d3c06b80b5211e04620bbc14b05a104669ae84d502ee3adc08c41e785224eba06bcb4f000200b45d3809d0c62035c3e487c70d924e0400640d7800200b45d3809d10ba18c41ae857117c244cc29f910d034a220ca52409d8c621eec3dc87e3001a19940bd81791ce63112016c09d01ae091c1a9800110b22d3c01681e7080e2b24318857117c223140c293530e2e0692203c247005a079c5a78aa701ae299406e8ad7000221641a985690e2e38642138a2f0c2e3bfa016c00110ba0d8c0008859005a1c5c5a78a4101ae28ec06e8a4706a6000470c8a1d084e185c3188a450ad23bfa016c0b5169e000442c80d7080e091c1a980dd0e2e386421386170c6235b495988350cd60c5406e845314c200b440a44538cd620d4229800110ba0ca41ee8577154241645124577906a19ac2bb8d271c0515de06e911110f23bfc51544539a8a380c52c4427918a4d4c915440786a6035c88c4353910e342c84588be868f22fc8d48956862721ec0e690a323520032123c0011a2102d605a81e7800230620c7c19b001902d605a80d7800230ca05ac13901ba2b5405a802d805a21e43538e32816b02d4531809d1932035c40286a715c637a470140d7813a29245488001062a0e6c834809d01ad02d606e8452813b00041ef4041a0b60c52000c001222e000404e8041081610344ab800d0f8e30b440b89a6808302d41a98001013a0f6c2e085cb0b9e063c0208a5f14ba296c51d914114c5010688c831517ea46fc493905900822aca0c7c8ad0b823e3c09c85cb0b9e16a406e8a2b144e28b41d6818f0afa28cc2fd80fd146d063e0008d8b0b96173c5128a2d17ce28c4377874906250366231866d0fa102d60008d8b06a602741ed88ad0b823e3c2e585cf0b5203744fd80b517ea4d4c06c934d167a0d1c0f340d98cfa1bdc3d98f7d1e7607fc99e8c84816b000433e86f713f60d4c04e85cb10f603f45da93531cb2219c0bd80610cc6327c3c2894280c332ac2ae400186a60c5445685c11f1e173c0008ab31452)) (q (ReplayFast.packedGroup 6 0x23da402c08b26fd114e0438a11116e27b446c8a0d12ee16a4155871706c601ac036804b00de0124026808b1302000469f8c7d0b8228644ee89f1008e04e44fa80ab13f208ac4fe91230bf6280469081d7017a2782045c08714221c14691808b142a22dc46c89ed141a3a8c7ba408b8116021c50880fd17ea283446989ec81173374043c04b009a01ac036806f0092021c4be808b0dda28343788ce513e10ab625d86131a29022e1568a0d119e286446a8a1510f6236c4f6804b009a01ac036806f0092021c4be808b13460a3c6a242ad80960134035806d00de0124043897d19ca349c4f84087810e34ec50641ab892a114a043c9f50e1a021c1558c41035623246338a150ef22eac15641ab810e0aac386808b143206ac50281ef0f6638ac50d87f68357021c50c8c5d13e216dc414880521fd021e386808b010e27b446888d7143228543bc9067208a3e2c67681cf03f5023640e8efd03561ac2045c9f51ad2286404589f1141e280469d8a0d011a021c4f28805048e27a461082ab17a62f0450a89e1180e27746d6c1a306c21b84a448dcf16b23aa26b4c08b13e227d45078a011a76283404688d1119227b450a82ab176a1de46208817175638dc3584d4b8aa63a9432e408d811627c4025804d00d601b40378049011a1c344be8d2793ea283e41385b7141d0236046808b109a283469d871c811b1c0450688cf11aa286450a808d0f8e073250dc55300191c3e43d892b1e05125e0cc86668117022c502870718ce286424b808d141a156c50d87b31c02205c75e408d91aa236c50a89ed10f63f3c387408b811601bc036806b009a0124046804b18ce28646728a0d11aa236c69d86e7142a27b44be887b13461e4c6a289731a4d351650c887b13461e4c805808b00de01b4035804d00920234025800d0f86349e6a288f699cb319c50c808713ca201412389e91842317638c855b1c02255c6e6889105561ee4006819b14ea015c3314247910e3bec6e887b9048d2ffe1558bfe85f31c4c0eb82f9103e31741624c6791a2232446789ed142a2834619c8911cae1dfc5d54c2193da349c4f0839b18cd2ffe1b0901e97b7034c6724bb38bf6358a085c3612001021e04389ed11a2235c46d8a19142a31c4506408982822c4a043c0890216278440294af00d601b4025806f009201345ff8bdb010e371c4c08713069237246198a0d142a0aac62088911a964bf2043c089010e27e45ff834913e2011c5d98a0503e201d49448479141a37246104bdb8112021c4fc8bff07ca27c45d98a0500ea1bec23c848b18422d2c6e48a0c97671bac2418c2087cb068c1a485cd0e263ec40228eb107ca03b42ee806902c60594807800d0a9e3c6458d40899ad2021e1a48bb3142a352c5ed8087103643a473a4087900a021c0448321235e3eba5edcbb3142a352c5ed8ede9a970fec73a4bb380d601b4025806f009201345ff83491766260408589e1100a2f4c5da8fe31432206447b8c3319aa52bc23c8d4b13d62772619cbff1b921bac50689f10ef222425ffc10b13c22014037806d00d60134024804b12fa36b45ed94af0de21b8c4f8814114092f6e74c8bdb06363ec45ff4bdb9d3216a41658c3313f20d240788bdb21a236d478a4dad869236b476a8ed7141a3b7c4fc85b513ba068c6dd4edfa35e3a6276bcb4b1d313b566d683fb199e28644678a0d0aa63b54317854113f237342d889f09dab16a48aa8e989b5b012c026806b00da01bc024897d0216278440294af107e37243788a05141a27c40f882f32382333a085c3431b5a042a73bccf30b3e072477e4a0f900a3552085c9dd1cee201404380890216280450794ba8217277473b8805010e02240858e77100a01bc036806b009a01240258c29107e260273bce771d33352c4ee4e779ad206961a181a4988f075c6b04805865220144f2832f066a0ccc4f089dd13da068c62382ab0dc226fc8fe83c9142a399c73ac8c91431399e2ac8dcf07fe255c00686630a424ff2623ca0d1cce286446a8d3b142a0f24210887b060e200468a4805865220144ee833b067a27844f68c47141a0b047338a1907f639d417e8e769ceb0f2446a8a149ccf233c5064c479e5a39146234e5d8f6a01ea729c70d188139161558d610792074c67e8e31993e06845e588329c070fec46e8a7c9b931bcc37686e713e228045028dc782823592402c3291b5a278419c89ed034636ec50682ab0dc2521c4028ccf1432154c4648a1517561dfc62c89930cc536b669389ed034636b45068dbb919e235450c8a150d5a33026d6cd2713da315c79683c9188d367e389925e9b3321f46964d69986627e26b0c2c107924b4a6a7c2c11ac1352e2dd89f49a8b1d243ed4d3b91aa236c4678a1513da2f4c50c48b7919a22da695c8d3116d349e46b8a1511a2236c50c8d0f1419345e727817e9a0f1d9c7e486850f56391439f851122ee3d7266ec8b71421322e1328c9e98cf022c04483dd083d2ffe5ff89f0988f28644648a14986716b44fa4c21810e02342594bff8b6e27d25fdcadf19b22b425f9c2c121f12f9e342909e97c3066c32c89fb8fba1fd24dfc357290d06a6152806880bb2d3c0d4871117c22ac442c8d3f2a1e170451c8a6f15a601744fd904b15ed01760d4950f14de1c4469f8a3900ba2c2c561832906ba0d8c52a8a9d05623c4202ec71101fa) (ReplayFast.packedGroup 6 0x2a4c4e18a8a8b97501c54144d78e32135a2d7c81702d907d6383868503e9165e877940283b7068c2e381db20790bb61768eba832f065c077812480632d94018458f83221682259cfdf15990c3e00b918a861b18c433041db8ab645543cb81098c5e379a019c1a31acd00c663b800c805f00cc4e8803113b200bc4824093892a1c1c1a48c65166234642c7404d8c663c12017c9b50066274401889d90126271446788c9139a275461989b1006a00bc4e0403585561c04725402f806627442db802f006a076a018c4b3137226d401989d10126271401780350c6237ac4d885b700621b7c37d8f99138100c601989d1136a024c4e284b3137218c46f589b10b6e0c3c4d0802f006a00c440e8efd24ca4e4c4e08f5f1f3100c604989c50062126c3188deb136200cc4e8804d133a0cec084404d8c62170c2d0804d03221f240f79142821300cc4e885b7061900c601989d1012627143188deb136216dc01780311642167c2e1899d06760422187c4b31372024c4e2830f092a1c1c5908631165d03ae38384950b8e03aa187c9b5096626e42cb80dd137a158c09c803313a226c42db830f0af9165e06e89bd012627142fb85fb13aa18c48fb887b11464f24617947d001a146c0bd8662896726d401989d1019a2012187c093138a115c2318d5b1381076e3788f9880670c3c4d8803318fa26b2019c4b3134a0c3c4d881db0002172c4ec803318162682019c9b9109600cc66944b381262714187872d13610c3e0ed89b9136a00044ec88430b5d0c3601780310211076e18681db133a024c4e28f7f136200bc01891170b2e04744d083d9190e26d2186c09317ea27120edc093138a17240ed4093812620a404985d713720c3418789c10dca30344d8430f8bae26e4049830d0dbe26d4017803110b6216419485a90b92267422f810913410c362eb89b9012651b433585191381024e4e880cd0bae26e425989d910220c3c4ce80930e821b141b089a50bae26e4019803113fe0c344d082b90d8626a23a0c5d713721d044e48673019a1ae436289a5065e26840278117204e51b2362c0f10fb2219a049c9ad061e26744e888110bae26e425989d9006600c49038247134a26a41ee8092861f175c4dc89d10966276418780cd006600d4622927711061e4c4e486730d890c3e4e888b70966276440885d713720f6c18789a5081a102c505800d1d9a269c4ea430f93a212cc4ec8811105a03340198031061d22de25989d9102220b40668033006222dc1ed83fb061e269245bc5d713721d044e48673006600d493b87930d89190e32192fe8e83220c3d68740905b0cd419d833d134a268479689ac902312cc4ec85d71372273446d89ad102223548fb89d490231b9c2eb89b9006a0fec81689a52162468c4e447d99b6a282a3a0d0b1205a2302361c88707660b0c8388ef5141512ce3a088b7134a12cc4ce83350fb2270401980350d861bac4d8882d0e1a22b43b3894111223e42361c0cd006600c401a86c110220c32259c8b7134a033435c8033006212cc36186eb0dc626c44e0804511b20c3c1ed83e30dc226b246cc9a506520cbc59f89a08d8703340198035135e1a8c36189c913821e4ca6c44b38a8a156c4d886eb005e00d446c84b2916f175c4dc88b711ee26064298efc91ef23dc2eb89b9116e25f6317921291ef175c4dc88b70b862e4447b800c920b23444d64853869e214a47bc8cf11a227344d68ccf0546326a46cc5b7136922de4ce88b71342233c46488d1139a27544d68c3320fa26c245bc8cf119223444e689d51c8a26b23e9c5a91ca9045e0eb835505561c3486d822b0446211c7fb941305f21f4c02381171209211e1aa870d03ae0aac11590db23fa0f1c3bd8b7b0d6e1a04940846d018a011a3a0c74113991f660668033006a1f623a0c0cd0e8120b64d789c89053210400089d8900b162440245d78bae26f42b48847006200d441489d10b2a186c000805c8baf175c4e88829908e16244da88058b5a3e1a3ecc6e30d451d0601980350dce50e22ebc6b9015516be2c485ab1f0d140e9d294a085071bfc5a98c8f102e0a0c5f844539aa62bcc9ee8afa86df0b040f891e5068630a48148cd705f50bb66ec887915bd08de9b38aa10b6e2aca0dcc07f01020bb48d640af8ed221f411b836f015e06e4452436f8ed221f445287ab0ed21a1443e873b16da2eaa11bc0fd15d21c344a040af81fa1da443e8aad114a069c15580ae834f15645d540af809203f41dc8a830fae2eac4d9808b10f22afc43e8769171a2944159850307322bcc37284630cd61c7c4c689d1015e1fd458493150f261e9c35e86bf25de11f40d381c11e5e08dc1f5836e83732eac3b485570e323e6a057c3cb17560ee43b4887d0f5a175c5b681b881172b6c07e8adc810f3ae4568406f845208ac0f591b280db01b46698a23151a2a2c5e18d4880db297c50f8a5d14c202f42d7874080d71acc2218b78809b282c93c404b905a1804790401d809200747eb80428093021c5088453142a03f45068d2b13da0d8c0248e6113f10126035806d009601bc024804d011626040438a1108a6285407e8a0d1a5627b40578a1918fa27c41c189fd0cea27d2057c0871422114c50a80fd141a34ac4f6836310b61c6c4f8806b00da012c0378049009a022c4c08e5b12fa19ac42e85a90dbe201405789f50fb2)))) (q (q (q (ReplayFast.packedGroup 6 0xb3454542cb952228b49578d6a810f01f45a780871cfe01f45a78087070635b403e8b4f062a021c16583190002386402e83591d4629245168ac70946298a1acc07d169e021c1658ea306b10e4645a83db0ffe0c821accbb10b522d3c0008383011601745528ac701222fd45714319983e2ea48488ea3172a2b1a165c383011610841658c1f175242441ac83c91ada0c648488ba90dbe307c1e4835908420b045ca869115423de48e18ab286331b7c2d4869106322a847bc852f15650c660008e3d0dbe16a409c80fd0082017418a88731c32186c8b883810cda1d2445a8319259a008c08e83ac86331a444398699116a0fa4a8442cb862a0b2c166c42101fa2af41b18bf510ba170418c42cb80020e0c04585630d2203f4210805d10e60d8c5fa885d1bd2170471c91530d22046650b8a4c810f38645118087059a02ac05b9139151628fc04a88ba810f021c08c845f152107460ec8c9e823b21cc393872909ce1394118822f023a20442fe91bc823b21cc1f588b50c42212a08cc94b023a2a52043ce1901fa2a5c5448047010e2a5408c8315147e0acc000808b1446017454881390c8a2a2c05e85b903a22e9c42d8a8d0652186c85d8f49152507463888a90823b03f454b8a8902331bbc3a4810f8cda331c5454087947e288c000805d062a21cc36b8e29168a19145458a911176021c549884105ed01f603e802900fa31f408c40ad8ffe26b203cc079072101f670c8ac113fa022c2b185e31ca22abc09c8a370b7201f47ee8a52810f152c16580ac80fb021c03e82c10a9600044fe808b16162abc5608a370b722bd403e8ec10d9a2b42043c9fd15822abc0008b0b021e2b44043811d222e27fa08ecaaf1582043c56885ab00022c2c4fe80870bc6022c2b1807d1ca24f6c5fe85cf03a1043e000807d155e178c5758b0b132a294c6cb811d021e172458f935515ea4cc423c86e5238d047603e85e3158239445578a37023a16e44a2499580fa17045df899493fb178c03e80ab012a01ca03ec07d140227f42d48a6d00022c2c2e08a0515be046c18a8f9517ea2a6a502ca3714da2b4406d80011c4e2c2a03eca0113fa29b405585c100fa2b42500c5cf13f927fe4db8af493fb38642f18ac11ca228dc55785b91a2227f45298c19132b265408c49fd9582251605e894480fb2b04000808b155e28dc2dc807d16152516560813901562e7404549438a7a0c8c0c48c268bc73a8c08c89fd1d460004585894307b64ee44a285e2928727f47b68c531286543c9a649fd93fa16a476549fd928600040558b0b1e862bd4a008bfa92874c3c2e0800112864b0224cc49924fd111634084450d5d06de3bd81b693f3003c4448a129237246c42549f582b205fa4d2c0b9017e2692491c88727950016002892293e30ffc6fe484f952e0ccc53441278322049a426c349028207c4934471b9512234455845578e32155c2704649844e09a4114453995ba2a3c55d88d115be31c457043658e322e5a1a8c7f50aa615641b2800c869b0d3460283ef1a2e213a045c08b151e19241a841038002234c02e408b86a221340458ab5020617dc29c8ad506c6216c703871b15b2104675b8aa286a3000402e8adf156a232c56d871705d6348c5158a47017a104456285c112ee218c547835113e11046000805d15be27d45518c7d082127d655a800100ba2b7c29c8ad511962b6c1758a2b0e2e348c8a08a4693e31aa45304103956a040c70c8a2a820727c4523835d13ea2b7c42d93c710ba2e5408149f593e2291c4fa8e1115b527d644787d700022e4a4f8c0bd0a722b544f88d7d154527c66a48c0d158926ae4228f828a73000402e8539151e26ac4668ade935714e454786498002017442688d3011514e64268ea315b9114e1618e1a8307220c29c417790f61924210887b114e22940bb83f507f629ac06e8add02722afc2b1845282ef2bec579867301ba148464f861323ee099c5dd81391ada2b3c0bb864d08ce31cc6778a6a82ef21ec06e92a5071e060c0bb45399bb643941fa94c70a7214f44d5492182ca0f4417d41e3908624840f149ed8dea341a4f4cbab115527963bf88aa93c3206c8b3817b02f20c824eec3e9229124b6496884293b3020403f84a1002e07ea4eac189225922a61e480e711512746031877d04d22dea4e6ccb325bd1f9620587e493932f2478291310019271634687428a5314a46ae49b1808226c24e0c6810d0603124dcc2c9137200324ded0eb168126e62018c16936b2bec526832f14cd26ce092820b024526c681f8afa935b210487183229353223488381470be5269e3ac87571009269645b880481374854551404980922b2a017c02f0092026a1cec04907392686024802f18051206017804909012676017804920c9070e02481c2931f0124a0e490580924a6a480c049262d23de017804929c11816024860491eb012401792c88963012401784b091db00bc0248f2e91d700bc02490b885a700bc02482d291d30124017898e91cf00bc7ac43eb805e01241f548e1809200bc79b4005805e001246cc02f11d122de01788e0909700bc0248b28908700bc024890080e301240178070905b00bc02488ec80ab012402a4829809223aa408c04911cd201602488f48fb301245af474190e24522397c7bb24ed1cb637f8cba8d8b30f433146c38f5a430c3978a7c8baf) (ReplayFast.packedGroup 6 0xf0e42980f11dfa36d408492128247022c56e833b14560cbc5308339151e068c0458add11aa23249468adb02462b821b4c2ab290d0d4e38981d706fe497c60442cf81162b7446b906715bd0b164408d2d06a6029c46187c912ad048e4ab88668243022c56e85b70b762a8c0278a2a81872b5406e8aec814b04e437c805d16122b0c52a915d014a04847c780c2824329bc158805d1f9a1be433e8fb3092a15b436c81dd051e18e424485a6818729bc51c8a55017a017458485bb056245747a440a594aa2b0c51c80bd00ba2c242dd8a6f0562457409c86f91bfe3d22051c2cf1b0d009e37c867d01ba0bbc2ed80a30f6622e46c9818507fe102409080271632075c819898908da11a41628823014a0bfc003827327de0f52013c67d0df20bbc0518d93030a048420483ff02f60a443d983db018600041b483c302460774013922d098e130c33243c3959a2b3c46d8a8c8247048c5198a690716293a091d2a707b23bdc92a8a6a82432e9424a8efd0b4d030e05186f90cfa364c06e82ef117206140bd80450df219f4a7385cd0bba048c0b28b230c29028e33e86f905de30ac92e86d31e1647440f5848f030a05ec0518821014a030c1e180450241030e24786f90cfa2c640eb903306be12e417f80570cbd028e78591d102f61be433e86d3091e0bbc0518b1906be12e433240a39e1647440bd81850df219f4369848f24ba07ac61582ef01ba0f0c05185e308da0d7c25c89b30186185432f45e3a4ba1be433e8f0b23a206140bd8c2b0786011464281ff1cbd028e022848f03d61be433e887b1046028c090c121136607fc25c8c8487870bbc6a883ff07b210241ed80011eaa4d3446b83c28bb71be433e87bd03ea4974369840903d62d1a2e7cf0522c917261fb8436863b0c74814438386aa0e0a2dcc1cb0df644d22bac7ab0fe5152e155843318ae43dc0bd8f048a331bac6c7450d801e0102273c71f0ce63f049ce8af289cb1e2480144a390f24c14a65445f8272226477280dd1e95053e0a7882887d7154c2ac946f23fa315c0bd81a1184e3b3a1f1c5b70ef2355456a43df8b7e0f7a186c5c303460c321efc4950dfe34642b78efd10690f0e5358a3515062afc7868a508707075c819925f21b21acc28f881b058a4e8423490ef0886011c8789419045622a477082ab27de1ef4843925886ff2704940437b85461f8453e436787fa0ffc006842300ae4ff21b1c81b13450d7644886e10ba50d661548fc4869b0d847534319868215642a98ccf16d50be65e583cd01290baea618c9e838f4f143c981c7047b1dfc2ac82ab0fe9071e9e281039756025615594888123222c1bf407387c626aa014cab31d822a7a007c00100ba233401480950122003c97b888f00e608f41758bc31afd02560078091000201744658029012a01cc11e8cc90be2293a04ac0290b82003c04882bb00020174465809506c62fa204ad0910b8237a41b18cc910c62aac57386df198d024628c800100ba233475192f71d96173c511888f105e00a454494fb0122314c51f80bd0e12216c19485ab0ac2543c52c82b11e9102462d5856101562a4c048808a80b3293405e8a30801f000402e88cb00520164007808b012a040ca6781c7196e0be46ea8aab23f23b04a8242f98052040ca6781c7196e0164348800100ba232c4668095124e003c045888f151253ec549861b1a85071e28c8058820700a402c800f0116000402e88cb02061c245278e1913ae28ca081c059012a071c014800f011617ec33f882f10b21abc2d485c10ae902560148059001e022c2fd800100ba233437b8baf0b9e170404a8ea320d50256000805d18a61792036c73922250166000805d119a00a4447882f047a0be434280950e0a34fc3688bf510b24bdc51f85c10f563d744aa8d95020626ec32a920f03ba016403642f98002017446680290156022c2b185fb06320d9c1b18a8915220be468f4319847a000402e88cd0052223c18c8cc90e2e2a245488a9310c6448c2e094fa863302ac04585fb0ac6000402e88cb005238645198aab1dc62b9a11ec00100ba232c014888f06ba384488b885d15562b9c8fc85c1224608f217cca230b722a22166c81d25250b2e006862f232906ee0cc80ed0251046e00685530c5e4cba08cc0150321043e286857c820700045d390f51c7900a6014888f0002017463e88cd248d03f64438dd116ca282c1e140d99c92282a05bd023093a3bf436e85a6801f02ac33e800e810f0be46ad846d23f9003e08d800f13f24da42ed4041810e040c08c8001010e036418a807d01fa293c4a580410b820f7a020c0fd016e022c02081bb00ba0f84439810e8233021c081808701b20c541cd82b300fa03f4479410fa2922b3206cc08700fa2d3c000805d01fa0dec37e811b129a04e4045811911a62b9c4f38aab157a118c31d408780fa2d3c07e80870dfa0f044a6874701b20b2c5448a97152a2a44377810e8597220408d83b9069903661e087470dfa25341bd80fd01b20b2c158811881b329a45338a6314b6036452e42cb80020174422811b01161bf44a6837b059a0b2c52689c714910b2e4a686fd059a000402e88450236022c1e087471c320b2c18c8a89144a35ac2fb83631a92324c42e431981fa0c6436f86ef10b60d8c54b42cb929a386454882cb192a306218cccc7138e37a45fa8a94859b)) (q (ReplayFast.packedGroup 6 0x3ba2220c68503e23b0c66782f30012033c07c924d1011104e43e90b112e6104a167c887006300c441d8a0a8063162c0184121819a20fc371832912ea385a04dc1590025022e0458add01362a3c46d8120855b260490942998ab616fc8ca4121824229842558ada82432b6c0908a4701362a3c0458add11ae234456f8d0f15c104860458add01362a3c1818adb156a048446b88d115be2b848da9067053216b42dd85b7158a28ac55191f7006e512c636429982422f5c56b808b15ba026c5478333295e23fc3758ad515461de42ad8a3d1f1501c6038909b096106a647d81c48243026c547808b15ba04841568441158a026c547808b15ba141453083330352291c4158299154616c4a5088d70dd62b7c56b82cf19d90a664ab8299055906a6045809b055a343c0d44505855a12ae04d808b0a710ab61568ada8883026c547808b15ba18c409043d993ea0e5a156c08b15ba026c46d8a8e8533156c6c142858de22f720d4cabb15bd04864688ae08137022c56e82ad15b606a414c82ad15b6026c0458add0242291c415863112ae2b143e48ad70dce0f64366809b0532255c14288bd0a550f6604d829912ae0a1445e8121148e022c56e832906761b4421c42998d660f6457082ad15b6026c0458add11aa2b7c37b91db0e0a026c1ec8ae1055a1acc0458add15b6235456f86f723b62b645e98ad50242291c6398a6115ae1e4c20d874901162b7437380cd0f3630dc29487490dce20ac3af8ce71aba11042828931125e247c49982990fb612ac2a34705a0e2354a37bc42129491ace1ec8ae1055a2b6c0458add0be246d4359463986960b2438a43d98c720ab604d82ad00160f6456f400b8fbe1f843bf8bcb1756184c00545e5852210460c4854100190f6604d82ad0fc2022c56e88c915c21eec3dc8957001a2b9402b8a74855b0ab44488aa2855b0f641568adf0bca0484523808b15ba0cbc19d8a6114562d2c0d18411199e264c1f145e595aa0484523808b15ba1bc44158fa715690f8e74f89e8855b022c56e8ad50de2179404d87b3055a2b5a1ecc09b01162b741ec86eb15ae1ecc01a83e315c10f660458add0242291c41583d915be00d456b907d1456068c55a85b729420ca462c86ef93d21b761558e5287b3026c0458add055a2b5c3d985e4855b0f6404d8121148e022c56e94af119241f42d88ae114562b1431887bb0f7200348168969118508f62ad870b0fdd026e11e8adf055a2b6c04d8121148e022c56e86dd0ab62a8c37b86f10dde2b5237bc3d901162b74a5788c90b622b8493b8ac48ddf08f456f82ad15b61b742ad8aa30136022c56e86eb15ae23245778ae08dbb0ab456d823d15be0f6404d808b15ba048452386e10556373451587f7154616f443446d1834628aa2f2c8c915c108f604d82ad15b6191411e86d10bca194c3f584368da308f41568adb01360bac4558bcb03420aac21b423d855a2b6c11e8baa8c8b19145d586110ab21dfc331842d0fe9191626385e517961fac73e45e58ab245144f487ed2619131e17588ab1dba2f2a156c4c715be026c0458add119e2b848da88c08353233c5704123975637cc21981a10351026e0458add0242291c04d8123065e0cec56f8a6114560fec6678ae1055a1b42208c613193e18441e58d14855b0aac2a982f90fe9026e0458add01362b8415683e391922b7a156c6450242291c0458add055a0f8c56d87f50fee0bac5e586df0342199c2d494ae87c7026c2f28ae0855b026c57085e515b62ad40908a4701162b74415855b15460f8c2db8869228908461f88210813719141ff83fd12ae00342088bd310f6108468285f115b22b1456b86dd15b61e54156854f01350ab643d85f115ae34145628bd315aa0fec53083db0242291c3778c9f0c2241bc1c583cb15460ab451546ef87fa255c33184251da11b7643d85531e621fdc1759073114d10460458add0242291c4158adf0dba104479887f70dbe52842d486650cba068429086148dbb022c56e855311aa2b6a368c8cf15b51916211808b15ba0aac56d86450d67235456f46458c7246d44538de1114918e656d85e58116233c56e4411898e2b6a090c41115b60aac31c8ad701162b7409088c915c2104456d87b30bc918e62088adb01162b7409088c915c219143dd87b9205a00340cd8c5e8bcb022c56e812107b2209431c85e5294119162088adb01162b7409088c915c21acc1ff8645055618e43fa874708222b6c35c808b15ba04844648ae1022e2b543358c5d1546209465c8ab48d67104456d808b15ba04844648ae107b2209453e927705462b1431c86b30d9b349451546b386ae068c6e746458aa6156400691fd18ee0ff4151941e8c770aac4ae46398dbe104456d87f71d1a39348fe89bf008e0faa2f8cfbf2016178c4d1436390360d8c7df900b0bc71f1c00644c78116235456e408786aa021a208c08b15ba2354090cadf08422b642618ad5098e35842f18ab508222ad4090808b15ba1bb45308827009e24ec51545e582422ad22f1cadf098e0f2456d87751945131e56f84c3037a2b542108ad901162b742638b3a8bb710845c68c4904e230f2263c3c918ae074c71844c3976a206c25cc1d7079233a2244c55509750f66091832901162b7446a88c915762b6c5708f2d14c20cd451581a30dc20aac62b83d59cce47f2091c123148d) (ReplayFast.packedGroup 6 0x30d4227881f01d124be52985d906722a6a25fc5a70a6212fc250492781e20d3c19149258d021a0c07b445f9606233c2ec40018002117a48fc0011f510d76000835c8947000425144e78002139a48dc001136923ee00091c482ef00040bb41838002060a2e5c0010b950126000804891e700045cd48c1800225c245ec00118a922ee0008fc0917300044ac477180021dc204fc001013d22a60008dfa90d30004776486780023ee2431c0011ebd16ce00085b28f2300043c842018002080242ec00120850e1e000838690b700047874859800251d241dc001298920d600094c6905f00049a04471800211c2413c00127292036000938c8fff000475f47ed80023f323f0c001161d1f6e00092588f9b000498a47c980024c423d6c00126551e6e00093628eeb00049f0437380020dca3b9c00127211d7e00092a68e73000496c473780024a8a399c0011dc91c760008d788e2f00048bd4705800245f2369c00119611b16000898c8d87000454c46a780022bea347c00114d5190e0008b008bb3000458345d380022ab22cdc001159d165e00085d28ae7000455f457180022942255c001146911860008af28823000438e439580022ba213fc001161909761128361008d01b603686d2841f03346e5407d8f5a220c2cd88c1048e1eb412786c326a604f4000807d049e48f4579413d910603743428ddb0312255c61382890d1e09fc225920280fb000412787ad11063414361813d0d7209748a3820f072a156c03e8a6b159e2a64541905b07ce28d21ecc8d7152101f6127825d228e220c107807d150a0ed646b8a7080fb1eb41278883041e34141da87ad027a1b0c12783db04ba451c441820f072a34142ad86b907b2104454883e700f9105e38c91dc88230ae42ad86b90666235c82c83e7146d0f661ec8a6c87cf1c6402285cd21f50e564418d0507290ed64e98ad0826304c440243958002037404591b100224a9c1da8395000246c481383e70ae22a221f3c001204e46c49128bdd11ae2aba1dac001076a29b453583d991ae29621dac0012362004495380dd01160ed41998a7115222a3415c8dca876b000406e808b2362004495383958b962b3c6e58ae8866300048f88a6b06622a62176c00114d64b44567425d8f5a220c31a88be849f1eb444189a2849b00045568abf13862ba20bfc237294104f6441867f0f5a1d9c39d80dd250a154c4c3813d1336003420493cc827b1eb4492409b80023cfa047c001048e023c697938c811f1014164888701ba023c1ec838e811f0b2406e8887080a023c04d828b20a9026e60b824f00c605fa047c4050592221c06e808f048a026a047d297011d026e4ab8922811f0e3c04d83968023004412680dd257d01e6168807880230004008808b10d646440478b070f5a20348ed886511b64ffa047c011011e04f41768d0b2321082e4ab8fee827b000400882ed23220fd49c6408f80220bb412391908023219406e813d0022051404782d1028e092c346820b0e8a312c230873309ee08449ec84168417000406e813d002205143ee9258811f037409e8011028a219404780010d16037492c825d0fba217a047c00101ba219409e8011027e176404740118022037409e886505a2082c1ca83bb0486441c9c786a68417000406e917b0416037409e83b523a613cc5ba83e68417000406e813d05a2219410584f70e6e0e5c108917a8417037409e8865041617d42f691070496271402b83ba8417219406e813d05a2082c5b983e7a71e26a2105c24320720e5414882730e86207420885f48023037409e886509f215cc5ea85f3271e52142a0868b04864efc139838d21560a44008408f811e23f492c41ff80022c1c09c8303146e2a6c19e80ab15ea12ac38c855b03fe0f9c6c187b9001907fe0008b07019a02ac57a807f081a29f43c986371186206c4b1871903fe01fc2058a3718ba156c38c82470c6e103446180dd0cca198c2df85f70ee6082c5688ac12336352452994131d8e05940e4859684171034461881b01ba0c84193818b040a056c775861483ff00045838179032a1cc419081ff040a082c5bd8bed15d5170693b86430a1b1eec00644b18c620d2415583fb198231dc321818e8817011438c80dd0ab617344ab86650cba13840b0851d0c290f9e5368139153628dc19e84b124ee102c20687e50aa60b2c2d485bf07cd12c654d8a37067a29b41a381390d86091c54284ab0ab6360c3fb87ef12ae29f4153840d158212c477c8a528963205c1a18d9f1bc61b12255cad10b6a0f9e87f8aae81571ecc3808c35102e0d1a03ec0011532288c8f887cc80bb07c40a0867d1625010640e81e70b4e113c36784a080031c145fa8000801f12c42554001815601742e0807d0082223c00087d7001d01f6286870512ee2af202ec50d1572022c000805d0a1a2acc03e8ec11c324f5203ecb4f0a1a2a7a007c07d001e0f9a38ac747198d1c4606e808a8e1304d41b847058082003c3828a8a84c71e4c70b41ad835a098a382c0010082233402e4235923608d237bc8491af51b462a085350cbd1b368ed8eda81471a3405146b3810201fc4dc4315862a2a0a2c5c05d161109d6153827488c31a3465f40c98582001c06484608a8f0d141608007019238b229cc9c1297514ae248800c8a531a249c94505856e2362258cfcf141512ae43d8fcf185a))) (q (q (ReplayFast.packedGroup 6 0x1bac5ee49eb848e279e2138a3f13b734c42b849438ae2109c46d8a3e8b9f099439e4427928626544a1842717a6173a4a1c4270ebb0fec710875d0e6b0d241558da5031e10e2213c5710e6a250c4c9842718ba290437886eb1492292c3d98aee93271b848ae49438e6a15c45278943084e276c8ae89d70b8631140d1896914fa39e4006494393262f4c4ca47358ae20ff41ff914f1286457421389e7149e1cd44c986f30f8e474452049e78dbe453c3dc855305561fda4a1c3fd12ae453c0d189430aa6198c1b380949287453c1fe8957128629040d18571149e1bcc4ed85c31cf242bc05a49db93b6109a4a1c54f0b9a4552213c4271286279c5274943928618c41ff914f13d629042df88030a9e1244997919d164927ae2b89443027252842b84427827215c44f58a450c6227d48a78553265e109a4facc5d148204e42b886e11eee28724f5cc5d148204e45ee857093cf29143eb81390ae226545e9899313b652842d68a4293b71f5c4ca8421149a21ec2f88f6314962f4c7d08e6f1492264c52281390ae203348ae89db229e1a645968d9108ae290423c85cd008a153c26c49db8ae245740d18329132a21ec2f88421024621242e692e493af0ff414f87d28b9f264c09c857107f6275c52285cf29422654194887b06261ab43fd900b19360a3c85045cf8ae216d450e81a3251a173c3fd49d787f6250e8fb89948fa70ca4743915c8ebb0fec60745cf8b52206c6d28e25001a068c73c8e02824b0d8421d81630249100661385ce87a3071c45a436f903620640788b1f12863d4a18bc8190fa5017637f82c106460c7c8e08317030a335c00682fb08023b9c02e877f261501761a18f9700ba3b9c8cc80690f1e0f441b7453d90fe328a262c5bf021200342488e76814f033451f84c511f60cec5498a23014e2a3414482ad01e2191c54a86170c62189c5888875153a0f6c9a240a791f628fc19d8a23014e0ca43ae8a890b9a14f420587169203067c305865e8ebb23ec2628a93147e029c09c80cd0eba240403e8c71048e2a540088cf914e1240651f833b1446029c47d84c5152615dc2d88a9d19b223ec51f833b098a2a4c0538a230aee1c5c375860912012696304887f001a154c331819f1796228a480c717153a33544ef8a948ebb158454540038d8208ec0f18003120115de23c80dd029215dc546464782120ab2016c2b100590bf61a082fc8c2b328c3ae454b8b7e35c224cc7010a950c6e6388cec835f018c0d74317862e0c6a202c7c709310b1620282c48123018c04845d58baa191a2f9c5d50c29004e2ea8012829717540a545018baa140227fc5d509fd13ee2ea84fa829b17540a6408b8be6022a2f5c5eb011517be2f7808a828f051c04544f589ea022a307c60f0115177e2ef808a827704ec045413f827e022a0a2c14501151836306808a8c5b18b404546298c52022a313c6270115182e305808a8c13182404546078c0e022a27bc4f7011513b6276808a89f313e404544f389e6022a446d107011515b62b6808a90ff21fc0454889911a022a195c889011500b6195802c906f20dc7a448b986b622e217ec2c105f9152e1aa854a90ef21dc9c349a18d22369a436c06510d9267643989a081d3033c07448498c223bca0d7c273035d13c622184f0908b2e8c2ec47a7908a2f7a18ec70d26750c6e18d831c803f007c4d2438586722d520dcc3850371035e0c480d6899321043d34365868a0d92146c8490991070e383828c8047008c4ce40218042070a320c5cd0c8126d61fb913681930d140644027936a009a31ccccf0c710b1683382c48f7f1c1c3df484d8e0e2132404c6871011274e4228d5e9397220c4ed49c5868230fa4e0c7b514f10c1e1e48306937f015c4e549bb8df22d9a097c683025d26e63da8d9a936b1c1c66645118686497a224c511089126ce1aa8fe489171bec24549ad8e32478214dc067053526ae3428c9c90bf222c42f40f587be03d22f2c34f0bc90d4e1ad835293531ecc8b2484f909e190a38dc71b0ba525a631989688d931b242c547718ee220324d1cd330c85266e5e58e3a90cf01f443341558cfa05524cad2b70ae1264e89d8570931b4dec2cd463f8c7e1b0a4c4d23d08c1261e919846093033d6c2ec4977a74a17624bad4cd062925ce918846092e352dc353495da77a1a9a4acd44f0ba525569e08394928b51342b9493ba8b60c52499d3490b15214ea0a858a8e8b47bc3534735962e15c21afc44306bd025e04b86c28bc705ec783453788d2406a06ec8531dfa27aa053c4c5246628fc19d8a230272033447d91930e6a21ec69680dd240e2a540538d5308ce35b467c44c591f60ca4262865123261cd443d83471ab2178a262c32911f628fc19d8a2303762a242f28a8d0b6207c406680ed1e7a49cc0c4818123fe1cd4a0a882110363e5c3808b3108f214dc74b808a837701142e681bb09891946782844e898b07c402284c48bcb03c44298efd0bc917b62f6808a898b050438391ff098a548486045e583e247fc192881f019e126c40485e50b4d17d62fa808a8a7b1c648f080450376156c5b8800d0a7e14f43f78f4f1ff619743b48c3c898b07c40a086510c923074720428981e2214c77e921313d604240f684c5124e0a24148881f1036033c2258744926328fc46b892e88171c648f0840a889f1c040f88fd324ba) (ReplayFast.packedGroup 6 0x203c47d814f0e221a9c2c587ed025a15cc09c869100e625342ec40738ae20ac4361886f0d8a1d643ab882700e61aa47b88115017e23da407c14f0e2204b43a387170c1231320a7c12d029e1764407894d1285203e096814f20ce1762399c261053a46b2395cd0300191c862ad8dc286eb0ec405f9078829f0dd42cd874b05761c340a7888f025a1d1c390867d071a2f2400687170e4b1c34155819b18823f12390c74b05761c340a7812d0e8e1ccc155889118822f3c8e98d03141e068499c43758e960aec0a787ed0b1615cc3538875025a186c1ba87210ae2391c23888b48e43186c2fd88cd1a9222d436184ab085f0f6c3704375829e1fb42c585730576158c353887502721a3c3a3891f0e42055412dcd7b0ae1053e3a58247025b15cc09c86a70e8e354c2e5814f11da096c42d812d0e2225b42b18a18825b1a9c12d85d90eae1d642e583151aa615cc09c868f0d8a162c3f683e902da1fb42c5825b0bb2172c18a8d530d1e1a9c0968d390e4a0fa444a836c825b096c2ec885b029e23b42b9868f0e8e15842cd8627146a205c40d812d06ea203c395870b047a4f9c217480f8e8e1c34357472b8c4e0dd434793690e1a10ba271d1fd0ab24cba217c627062a162c1f486b109c6068c18e8607188217b4216842f02ae237c17d857089c70e4c03482a916c21fc41488bce86eb1bd41638e8f03360e4c18e412d8ae615842cd8627101e096c2ec885b029e23b42e583151aa61a9c362874702a2182c76e89a70ab6239c09686f5058e3a3c9b4813b0bd904b635382330d1e162c1f4891f09c617b4096837489c7138c3954a358ae61a3c2c587ed04b6176442d88ed029e172c3a38a350ac2166c313855f148e17d42f786070c1601a422582a90b4e167c63d85c30caa4c4ca5e9002948f15842cd86270abe1a3c52380650342182c33085eb0b86112ca0d4a47862a0fa446f910f0ae2169c6e28116946b15cc2b0859b0abe0c541f48d5307323e04313831507d217d42f7860723fa112c2b889478b4e251c2cf4a17865a12aa4a3c5c301a6330c255444b88963f2a46fc315025a4b8a12dc14f11da172c6a9857302721d1c12d88bb0a122df44f545098fda1d7c1e5c87b0061097e1e58f8a84b7223c0a788ed0fae106c2e583151aa615cc09c868f0d4e1b143a38bd313d6162c3f6856307d2237c12d816d04be1c9440a425f87d20dd409b850884b7097c12d48df97a6162c3c9891f0dea4512284c6c50a12237c33c867b116e251a476c3150d1e053c4a1874b0bb22f4c2c58573176a21fc3f686a70c86172c6a981390d8a23b2509c67b003d23b61f4874d0e9e05b62b18f71102a19ec39288ed06e9053e35387470d86284c47d816d12861d2c32185d90e9e1d3445e8a170d220c542b8839b0d1e0f742b981390d8a24742308db9182202fc0ef814f1a8d285e3f6882f123b183c7c5416d942623ec2b883150d8615cc09c86a70e8e285c42d85d90e2e2474417875f0f6619f437a89a902da4e743f881fd00d524763ac869107361a3c1ee86c51f0607744d4846103be36e405f891d1a99285e3a38a17145721fc30488a2943b06fc6a34a178b96354c2b981390d4e158c50b8a1988c220bc70e4a178ae6158c2e58d5302720c6c3f68815062a1b0c509857107361a3c1ee85cb1aa61a9c50ac72506d9284e2e58d530ae604e4509885b1176250c687853d0fda2df2509c5cb0ae604e4353874703ae284c7b28461105e19cc6d7871716fe1c42509c74b0bb23e2445e498f81b6318a48ec1c5123a263a508d04b08c1283e04a870d055625840238bcf051e08924b6c6f512d928366f6859a941720bc40a479f816e1e7a01cc67d0df609ec84c81f100ea1abc3e3844316ee1f940678039064d11de2fa85ef0a2613721cbc2d1111200345048477072d281660384aa940322342f547f383e245d212ec2ab04ba404a3dbc6fb0cfa1eb43f6848b891607c44e480f900110e3637d867d0f6e07bc15086db0fe60d7c357428b8e1a22243fc8bcf0fe20a44145838d071e04fc40f8cab063927fe153877c91d70e641cd93f50ae11a0e2b9813911d509ee3418e0e846b09ec11a49fd9316166a307c67d0df63a72306c60f0c190e5e0a3839693f30ac418a808f0d1d18363068068835b489c5a081ac90134794614870103e2105407c81e71412202407b49eb90fe2294451860d1755279e40d88a293b7239c40a48eb90de2df23f0c5710652113c3f0470990de1c8c38488ea9357172c40a40d9890a3d1a05bc7e50f8e036405b49438d4e190c3a48394918f1d1c0aa47bd8d123c923cfc0d92042231c8b590dd00191d2e353874b0c851c3e3cf8427147e15c44a18a4f048e235c18d8a52841726ac10541cd8df219f4387413d8f7a073409e90e48f3f15c42138a3f0f3e01f4698479f8ae2109c51f89eb084e28fc3cf89e713b627e45208a49149615c443d855b107e1c6470085a912ae199432e8c1b193e015c51e49e78ae2109c47d893118e2279a4fcc4a9084e28fc2b889fd13f21e7c52485711496510c41f49f991f60cf46388a1d240e4b924f5c8d714a51e7e4f389eb13f227fa13ac6730f3e2ee212ac70d054e073c3f8825503aa09d212ac28b04a927fe21389fd94a615c446b8a3e93f3109c3bc8da925ae3e2c714861304d609bc3868751063a1adc340846e93eb)) (q (ReplayFast.packedGroup 6 0x43c060813104ae162c039871100c61f9446287bb001a258c2b9859b0bee1d1c034815b23c612ac6a485870ae1018e03380630be5095e08780c1026207de2ec800903a723343614175919a1762098c5730b36158409c80090d8601cc3538c710c12327c3088613129a162c3d68875062a186c1f081310ae20e6c1598a151aad04c62b9859b0ac2328c2a381d9102e0dcc4768b7a818315cc087859b0ac204e42fb80090d8601cc35386c510b60e5445d8c710c121d4c3aa858b0f5a21d430d8d5720ce0c541f082b3057e0af445a87230f4a1e8c06083710e1204c2060c561073e0e7441480231096241c2c281750181043e2b9813900121b0c03986a70d8a1d1c087885b072a31c430486110ea61d542c5887509fe04cc3e681d31032419c65183150ae20f840b6c2b302d9074e63886090c2213fc0998c9f03a62e4486a865503e70a9c3fa41d3a42615cc3048563072a17dc14c85d3029f1e4468f41338ae618242b18c9f027217dc1ef8387270a04cc067814f24261e442be414f903a206477e88a503ee09bca124133802e1a1c24d8efd08a9043e03987470266327c087860f001a03e464f8c710faa08f40a787f50caa2e442d2844d0941053e13582691862205c40c93650d69043e0398c710b160024361894d062a0f8464f82570ae618242b186a710ea223c34881390bee1f5c03f8277029e1f3448f81d30b52043a0e9cc7100fe053c3e682770b16327c30485f70e8e074c90980f110423bf40f985a528aa0d7c92741d38d86253418a83e104ae15cc2b1888f0d2204e43eb91950ab61e44087c8b50c3e1884416893d021e1d92099c0730012074c00681330e2d07ce19381f3051e0a0477e85a10caa1fd20e9c74700e600240e9864d0bb21b0c07c82eb0be6147438b87e512c6230c5b186ae85d706540ad818b081a0ab6466858a83a7019c03185f30e221c5a0a7c67d0dea2722099c7e50e5d00260048572825b2cb42cd4009801201cc3a3813303a622ac2ec812d0cc60c642a98571199e10d4194834b0956053c6038314825b04cc3a381d31156216c0048073033604b415683fb07ee10a43868bce855b0684175865d055a0d72175c1a10ab201a41548e6283a704cc00480730d4e17dc1758609193e0aa42458659098e398c0cd8f0518e21f343c981a30956162c1ed8ccf16de0c5c2b881d31ac10c5e2b18875027202f445a861b0b02166c18b8c1a89170bac64f82a90c12158c03985f7026604e4004843719fa10ec66785710696154c2558665017a452a175c13300e61d1c42d848b05d61bd47478ccf03363a02245c85b0266002403987470916174c32284b10e1a0aac3fc8bcf0cb21722322c4610b3616ac322870d1f351936303860b00d119162ac85530cb2333c21b82a90fce01a46d9860b1d82162a245c74711210eae26f853f21f504ce00480730e8e04cc1d5908110b6059c156442b933e15c2156c2ad06921c3444886dd008e3ab403443ab80e604cc1d5842b0c8a19f42454645885604cc00480730e8e12c415683490556148e44880472a422f3a215c70d075701cc09980090e8e216c1ca8c7107720f245d583e31aa60c542b885590336068c2f1842b085a197432285bf1e0a011c23087cd191a0bdc8d98efd0ac6088443f83ab1f4504ce00487470266154c329864d0ffe198c42d94670bc610b45d58c430c8a4aac29d85228ca71d1c09986530e1a420442d465385563992175c5530e8e1ed417587ef0dea216a31cc1670dea3d940db8f728267166c2b9856102650dae0cd8f04826701cc004836b12463cb418a81330ae10dae2cd800900e61d1c1b5857107920c648fe885b0c9a18e42d4915506e5193633187ff085a370a31cc58b0c0e147430d82c711da31043f782a30fa90dae2c5859b001201cc099831523a60dac25592af029d0dae2ac8639034631b423086630ba619d4303413385aa166c1cc8073199e00243a3836b0566193442d81330956068c1a58c9b129e0aa400683d701da393c0c541338e1a04ca326cbab0ab218441ae865c801301cc35387470012216c1ca88bb18e2162c4378653194615cc2b887350b361eb42b0864d0772454c18a464d9156327c326864b05d60aa42a08ccf086d1cd608483f7054644f48a688aa8ca7194c15580e48ca7333c39a40098e1a01cc3a3896d001223dc00682a30ff2194c946496d8aa615043f748f78c6e43544b040098cfa3a3c177818703e20022476c6f50e16118466585d2875714ec2f5414f8e8e5194039885b28ca023c1648d650e1a0aac4da8bce825b1bd474740a182960282039c12d00e60eac723814e8eaf181c3058b4911d9053e039812d029e22241d58bb50bb21d2c3a387570c0e182c8e9806905521c34476ce650ff2084498644a5a6d21292473c889028a18b40cd85ef0ada21a246fc5530c52198a3abc747025a01cc1d5814f11122ed42ec874b0eb21a3c2b887110d4e1fb42b98139112a1d5a3acc5710d1e0cb438682ab0956399410886e08eaf0ac44448bb50bb21d5c3ac87110b1621bc94c82e70956068c4078d7b0ac223cc2cd86270cc1203e33c8a12875701cc0a7812d0e8e216c304946480e71a9c0a787110b1621bc3f6857302721a3c3a386c3101e15c447d82b100e6216c1ca88bb0c121d4c3aa88ab07320eac15886c5100a28744ed40738d1e) (ReplayFast.packedGroup 6 0xc4c32185d308c21ba409640b18092250c3a585d900e61d1c0878207025e02c406886c722e61f2c2508c51002e113435a82170426080c0ea8a03064a094c07c8293001903468b990e68163043c35385bf091a033c06880b1103a24945c8948d064d034624a846108f206dc2c540b18b7e1abc23688bd019e2ed44f58f4d13d2253440c8c9f0c262e4425b81cf029a0344058412f8e8e01cc0248943025e044e2df8112825f081c02480730e9617644a186430d4e043c2c580dd025e1b0c5da834910363694a8d8320825f174c03a84610dd212ac67f81dd026215c40a9831505920c9c07c8925001a04bc501415391d6054a103c04900e61d2c2ec810f199e22f2098c1d70686256a089c71304f63bf42d189251cd603da087c7e523ed012603987470012012409882550226043c103820d03fa205c40d821d0b7e0a043f285c101f209dc2d342818aa61ee494242778fca314419386b504061aba10ecb91129217042a987e4841b01cc0048049026209540898747023e1c5a104c5bf0ba5081e08f86310e2d043e3a380730012012409882550226047c38b82070262166c0878460840f04c42cd874700e6002402482550226047c2ec86c3040e0c541d081d30b161c440fe88170e1a161c35786b10ae24ddc22b81bd05660b9419b84ab0816174c2b985ab2249081e08f808f0e2d081644481470bdd07f646183470f721f92096ccd50b15047e3618c71129a162c3e688a31aa60c5448f887f07c204b4455894d1aa631c42c5891f023e15cc09c83150732279c3619213095607f410286630ab2001c9618570840b31c432d92450bc6435407c820d1e9d07f69098b91248a1982096d1490b35047e638858b0d86253418a83e10f9a2f32089c25502621184024800900e61d1c42d8c711156162c08f8573025a18a42a0862f040a044a096c55301060204638858b0cc61974922897d0b9a2694089c59b0cea174a072c9e718e2328c62684150aa6020c1a1831f064204b45e780e50406044a096c3430aa608240fe896d02274d0c331865d0226278208fc7470092216c4f388ab00e631c4098811f001a1f5409680070ab21fd43f7821d04122f1c0c2831e825b04c43a3885b023e01cc63887d5025a08162ad87190fdd04b6098807310b631c408f800d0b16247c3a3804913ce1a9c1ca88ab08c2002436185d30dca04b410290671c5108161358399239a01a40a78277032a058c2558205040e418a096c747001204c442d804911560e5423085d30dca01cc638811f0faa162c48f86a7073219cc36187f50ab247340a784ab0c8e04b208fc13100e6216c638858b123e1d1c02489e711560e5423080090d4e047c134c1ed000e0d0c2ac924f063d047e0f68747023e174c13488ab0732279c361906704ef19cc0a784ab124e04b20a7c571062a0acc7ff8572823f01fc4f388ab18e2156c927814f0fea0a3c08f414f8ab6493c03f89e7115631c4140811f823e053c2ea85bf064e199c078924484d31b942e982a10ea109563a380090092206403981f7048b228c38b412f90423bf4122812e83ef206480893b50fca33da098c13110b601cc0f987b30b1604c40fb41f981f218cc69e85a709e219820f9c67d21bd061e37a867d1e0a4e748988c69200905e678290de826304c42b9414f90fe228a098c0490e8e22ac03986b9026209bc135871d0ea21c041118225069e011a098c7470092279c00488ab026201cc1cc86c3029e15648e68007062a05e42b881871c82079c22741878566061a0bcc57105661b0c0bc8323030f0d3c0becfff095505e635c871c829f1d1c02489e700e6053c3fa87f91e0a1b2c3988663031236220a7c74700120124455813100e607c4150800d029e05e40be8189030e199c79e81f282f3198c32e817902f606640f9ce850b2d053e0f8810901f2198c61481950e620b241e9411f8cc61974922811f171104c62a987b50e021fba024c7470092154c0988c9f029e1ed40f9415b969a166a0a7c1310c1215cc2b18139193e1a9c0ad858b10de11843e6867320ce0c540a783cf02d324fc2b8414f8e8e01cc02481310d4e07e40ad858b0c12002436185f7193e15cc3e6891f04d2186c2cd816920ce158c0a782550729053e2e98573114a20644be814e84d3095c130d0670629095e4378df883f31a9c230867302b6162c48f87cd026218242b98563193e04e4437804900121b0c3a3861701ca355c130826b055e22d41ed83e119d60c52098c15b026106de36f8cd482eb352425541698102200c078829882b701242a980730e8e31c43dc928510b5030637a8ec91ec90126060864b0c2e002436186a70e8e01243138631021218cc43a858b0262327c14e87f50f263c143e6815a8263002438b4049818201cc0db804918e2255c3d9885b03f24592024c6a700e6002436180c10c2e04e40ba8875036e15cc2cd85610c961d1c2c587ad0baa05a40c481f7026222ec6ab9067062a0f8415982bf057a15c47f488b506e61e4c3d287a30fde012437f847b0ba506de060864b00121b0c0db81758e2218240ba858a836f1a9c23087390ae6166c30b80090d861d1c43a810f0b16175448f90d50fde19d42e9870b10b6056e8338df90629043e2b985610c2e01cc3a38c7112ae216c3dd823d224e174a060c0730182095c2c587e512c6043c38681b6821f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x500c2478536813302c404c832f0e1e29540ac82028227171c0228207043a04ac006811302c6403a0acc70f14aa1de48ad40998e8e02c447d857105620cb425581cd0fda08a43bc87890ef61d9c00893770bb2067448d80950732015c0ac88990132185c33090e1128a23cc2fd85ed0896139c40a40998e8e08a43bc85d926ee0734499832911f605b42b880b105620cb43f687890ef61d9c00882ab095606740a9891b012a0e6444c88e504220c540a886c5116a0a344a2850b0f4a08bc1198dd70bf61804402891111f202640f28310845308a40e687da845302c42b8832d095605b447d832917ee1e0c1e682290c26522414f800d20c206147d8855c845323ec3c183290245087607782078b8e13ba0e6c8fb039a1de410341cd91f605b441a8329039a0aac3bd92fc839b23ec0b68835016215c419684ab06520732109c0450e2634220e6c1a3087226fc14f800d12ae539c331851b0ab905b63a380b111f605b40e6871102721c3c197832d0956081c00885d90c6a068c10689450bf6084c46283f5042f367418a42138c6a1f0c29a878d0cc5083615282732911081e5fb83cd02ed080e467936a83ab0114389854f0b9a3ac478c8e92839b05b40e68bf70fb5074659b888c839b23ec0b6832900ca1f6c0418081176a238c091416d816223ec19482ab0e1a05b42b8832d16d212aa0b6c8fb05560ca45b4915c82a70f6c1f4843123a60c52058c8fb06521a3c8ae80b102a629a4155870d02da29bc4f881b70ef21dec97e83fd16d200320dbc2ab21ee399428641a78cfa2f220b6c68f02da22b40a98a6911f60aac3478a3b22ba0ca41c281a3025a521a0a9c0b10d1e23ec46a88cf14da2f4c537414d8c9a22340a1c4f7023318a42f540cf8b8615ba058c68f019e4dac0a988fb023229b434780cf26d602c44aa915d0652068c0989489086a0a941fa8c9f2232050c52b41198d1e033c9b5888f0231033e058868f22ba23ec194836881631a3c51d915d11f602c453483850346033c499816d025b2eac1e683b9179642042ac9333249e390c1f140cfa2ba23ec0d189d712ae40b42a983670cc502c605880cf0fae10440a688fa81631a3c4aa812d01624dac94188fb0772446452b9081028706dc532866b0286069c4c641438d1e28ec41580cd028620520dbc87910e645820d3c68f22ba23ec1868153919e24ca058c68f22ba23ec0a981a70161054e47d82ab0d1e28ec8ae8a6d070a068c5ac902d119224ca096c68f22ba23ec0d1868f11f60ca4096829f03de088c8d981b10fa6053e03f80831cb104b6096803f019e256434789550de223ec194814f13260aac5ac800d1c5606244998153036e198c2a2894508c612d20dbc68f18b205b64648a6c82d30aac99785c30ab216843308125175632a20a9d4450d1d053e47d868f26d6053634788d5119e29b4537813190f617c2096c68f11f60ca403782ab08464dac08c88cf19a229ba094c1290eee198208cd2830d1d044e6448118819f1a3c8ae88fb0d1e04b419480cf02261554091928326d504b68ae80cf022623ec2e68329026204b44994131a2ba23ec4eb895722a904b62e681a308720a9485490cc82271734194804511f6068c0958c6f030a43f4089814d09b204b43178109184e0a7c9478130829b23ec19485550a9e003414f8c27026308a4110863d217d04b62e680451636137c26c81650e2600546484113808a173419488fb034631bc0c290fd092216740068c27053e08a42608664819f457447d899328ce05244ea8bfe81630aac7cd877f17962eac1a64073827e022a024cd7b0d1d00e63e28b04800f15cc353804912861d2c2ec80730e8e001c2cd85610072118439c80b10b16033c440887f062a044c0968571106607446b0412d90de19cc2b0897e8227162c30d86430f2a053a06ec61b04ad033e3a3804912861d2c2ec80070b36158401c873901622ed445e40b18d4e118433981390e220f042338f8910ea05a201cc74700e601244a1874b0bb2001c01c80b10cfa01d437d933d0d5d02c633e81cd0df23c0c59a86b108da11a423c80cf04f602c443f888d104502c60e687ad0b16166c30d80b1199e27a464f8f4716c2068c1b940b18b16037432140398092250c0398747010600e4024874b0bb202c43a383c1062902c63538049025a162c4d880070f5a02c42a785250b36190c3a585d9128604c4089858b0c861d343a7874710fe186c0a685711066053e12b86c2829b162c30d886f0d8a22d445e88e1097617f40ba41318d4e11843398049025a162c4d8886f000e1eb42cd856102721d2c2ec894300e6182430886130c36095c36189cd02d104b6058800702721a9c02486430e9a1d3c4a1874b0bb21b143a38711078218d4233887b1f12230c0e688750ae20f6c39c816c81631d1c03980491286020c3218007007202c2089cbb501bb234c36140d18c1221fc50040398cfa00e437d87f28163166c2e986a713161182003c04912861d2c2ec80730d4e1d1c058862f01a2163403a80dd0956044c0968a030b3e169c09887cb000e4da435a81cb03aa03dc64f84eb13d222f2098d1f710f636aa003c0490e9617643a387cb0a86153432a88ab13d20e64003814f0d8504b63178efd002e072c35a9369192e04b469e412f827217dc6898608825b145c68691ce81a311e424e853f0922) (ReplayFast.packedGroup 6 0x67447d8329034622441b486e10ba604b49bb80b10bee193413789450b5634d422b90b7070d02c60ac88fb043a06740db8711013222442e98933026e1d7c2cd87d7020a02c40f0896721ee258423086df12aa120c351866b04760c14264828d0b5615ca146c0710c4a164a0f0c15911f60874194819d06d2068c0db87110dc204b40f091d3266600441ed8099112224cc09b875f0f260a4445a800d0c2e060433086630bda23cc3f19369051a19a436986af07290a360ac88fb043a0ca40ce8369034606dc38886e1025a15c49bb8011026e1d7c6bd80b083c3181c6bb88df042106de47d821d055605640ce8329036e17640d183690dc22eac733812c836f05640db831503c219a410e81590132067447d832906d21b843ac837906fa084490288ba83c305640588571056204dc3af883110d628320dbc159026e166c47d819d013202c42b882b1043a1d7c418886b036e24cc30d856907d222d43c98dcd12ce43dc4b085d308c21b7c4aa84830cd61b041828594836f0aac03e89f1036e1c3445d8a0c826f23ec10e81590ae2067409b813900fa0b3c0188009062a354c43d85d9074a22642fb830c826f0a4c47d821d055602c40ac8571056202640ce832912661fb414680af002217640b4846106d21b841cc83db063e255419087f50ab2154c8e98137053e189c2b684a1128d04de2e986e50cd615c418a83db0b120ac408281370ae20c5426486c50f36142c09a822d03c21cfc3d484fb108610f448687d901c644fa09bc13712f10c862e186e106d20aac3ee87af03ce18cc1f981970b4a4cbc6bb863d13b21f8c111431f8b861b840d1816905561c344b08c8316d21f740f38109032e1694092801509410a7e19584f90d161cea146c21d0132067447d8329051a05a638082ab03460da437090f716d23c140f3863302d10a36499891b10de056410e88fb001202c42b8819d08c20a7c18a831f10620e940d185c3051a185c4788660863f08740ac8099033a23ec2ec81a304360c5e09686e086230e1c6f8429f91f608741558099033a068c37085c304220fc473c8350852723ec10e819d0652076a10ec159033a23ec194821d05260a7c2c582eb8e2201140d185cd1d620bac09490fd02ca17cc31b855522a90bae2e681a31d620c340b28206853f056414985d91196190a103c5c7008a4414103429391f6067404c821d04bf086c84084bb0aaa2eaa10ec099033a23ec149825f0fda08740d1821b17560ee414f894505d60c7c48d83110cfa0c5a18fcfe310fa112423942eb8fda23ec14f89450842026448d82eb06210c5e37d82eb08d60e4c2cc928e853f23ec04c89ea8487090c9df82110bbe4a9210ec15904be1fb44998293016202640ce88fb065208745d583b9062a0fa4840831510e6190c23087990ba61ba418b850f0a9a0a7c2cd84831b222cb4353866910fa174214fc1a3062a21cc2e191a50c2e042414f843907a221f4269431783462f34331421d843a0a4a188c159016215c415889c712a90bae33e8dbe84bf0a4c04c88fb033a097c10d429382b2174c32188fb0fb60bac48d829305d6246c0ce88fb02b2068c3ed85d30c860ca418a8311086a10e46bb82a5053e01a453e895702ce0c5c9ab431182b20bac48d819d11f61f6c2e98643106a0c4418bc6350f8e14d4230932f13f90c460ac87db11f60bac0ce83170fb605642ec88fb106a15c4175891b033a1c442e9864301620ac42988311061a25142cd875f138e262c1ca927f08c10c4600383110e210c5e41a86350bb2001c0d187110cc60c462fb84a285d723ec4e587da8527221c1fa85f1188a27f4230428f910e0fd462241e18cee1afc35e81e1090107962e181e4850317ec2b942778cfa07442f593690d5d072e0e581eb0445028e0e581eb0145094e2e1810904a5095630b861b0b36170c129cefd019e163a114c88b09ee02446db814c8257068c2e6812a843b02640ce88fb0437522445582a5193d080e195873b10be13cc03441e5821233820acc0b1065e1c3c52a8159040506c60ea811282b3067447d83290556521c058832f0e1e29540ce88fb1326068c096915a8133067405888fb02b20be404c832f0e1e03568ad8a548133079447d819d02b20be42ec832901320aac4aa8f6103461b84a43820d00ae25140a785a911e603541eb82110afa17ec46f40d5833a0ca447d809912aa05640f282ab039a0be43709487041a25140a785c30b3616a402b81a30ba6414406a81b10cc615143f489f3043600fc23084af0d0a3a0a0d8c6170c9e26dc3fb870108c1053e155948700ae083437081a3039a174c17c8f610e8e402433086670f1e474c0c485530fd2093c20c8c27044646cc0d8814f08c219ac6f841e58652067404c815911f60aac1c381cd808a1c644f9827104550676058915d142e15c20c1c3870d3105660c18099033a218c0ac89551ec21d1c47d87db041a327c1c386991c0e22ea0c1c8fb039a1d7c3888099033a05640588571056225543a38945138e1a9c0c1824d08c10736388809902b202c42b882b112aa23ec4a281cd001e20bc4e384130d4d07364e58786833b0ca447d8099033a01140d185cd041a05b4595842129f204a20cec159013223ec2e6816d08421f220b6c1a30f0e08343c5851b21510566058832f26d61c3c4678a548257011475884ef0b72)) (q (ReplayFast.packedGroup 6 0x37443780f50ef2419c21488a30b9621fc2b181350847387423041358ef20374455839920ce0c5409c8fc31b5e06f46f2857081eb00ac45d858b0d4e21bc2b987ed117a04e41e885cb01ea166c5be843081eb172c4378d1c805722f4015813510fa328c04c80f5089206a422a8af720ce113a0d4c87d19461da4833867f175a228c0d48e290846327a02dc74309f609bc02d4455917a00ac09a887d19461da44688a8b1522296451f89531512156c38c8a3d241a327c084936e889b21f43b487ab0d0a1cf40d4c9df19161b5a09ac02b0b121fb445e813907a23e346a980f50892113454e8ac314de2bfc5438af706660ae46088c6303be113c3488daf14aa0e6c66d81351ffe36e41b68fd5045e06a4485444f958622f409c8aed087a20fc55885a90b76156c38c8a390292011424688b909c211d46488410889b113401580f508920f446a987ed027223445458a9514e22a4c2b1940c889b234452c44498c12104e2b6862703c103d61e88f8d00561fb445e813901ea2a745618a6f150e11245768fc31b5e06f420944498666318c60880d303ba10f455886ff092a30543198656887b16dc6aa40f581ea1de437a867d058e10f449540f58892026422680f514c6297451d893914b5113604c88d113322a2c5488a3f12a6304454481dd0dfe125432b86d90c664252026cdeb009a06e2224cca3087b234404b443190fe14f4304856d0c4e0d7c2f7841108964db2208ce2913c900ae45e802b10fa1da4651841120ce19fc5d688a31c52327c3048265084709bc902874300b613ea208c8bd005621f4651809908222b0c5768ad314aa1b244874411917a00ac43e8ca301322344548863f082222f43b481390f56528436f86f10fde156c38d42458d0a1eac3b4885f193e22ac8e687011fb100ae45e813900561de48338f8d084610a41228ac315a629bc5438af70b5a0ae482c8a390e1a5284375871b0ab608f402285cd0755091621188bd0056419c6a98f8d0ef21fb44688705151a025c54982450f3a22d430d8608885336bc04c4423917a00ac83387791f861bd433e82c7037a24ac04b88d1150e36bc209ccdb14a903063bc85a906e608dc2ad823d01823c1464f849680571fb445e8139005637a41e88d5308223e3c5378b27150d10464688a910c7e025c5498ca30dc60264a578a3e87db2b4c68d8af6805722f401587ed02720f446a983ed15da3e3c5698a6f15fe2f4454343ed8dfe156c4688097194628fc1f1813911a21c144388a8b152229642b1866d1af50f8e43f8609114e228c5e5815f11be198c3168c5a87a3419c45e4305828a18b42f74129993e04a2015c305013208dc38d802b15da006c52a402b81321fb44688a91005628fa182c8bd1946025c38d88d1060a0ccc537408d8b7e3ecc37c84950cfa1b643e08b351dfa0234040880301f61e145fb8c9f033e1b421e7c6c3066e0a2425543cd8512288a1cfc28914710e762b686270b3d0226342870703e202221a6c5730b3615841b9834c871315b459741b9892a3b140848dea829719b459c40c5877e0b0c4408c9f0c1246ac0dc814b018a0d1a1c2cfdd09550df6316800c86f321cc71943718ac611942fc43678cfa1bec84c917305221fca1afc6270c120d762b685ea869b257c2554347a92e055c81a4205911a0812128c251107e329a19cca551ea23f0a196c0b328090c9e15a8504826b21e409a83ec864b11e467a40b1816205143ee43238ad24722142cab1050a2bb2190c0a7067a32d218fc339014d0c3643c8e32860b23445768775050a2b4a17fc7bf04fd0bd61a18f1a85e311fc30c8e94859f2a045198a6912f62b3214ed409150108fe55886f115d906e6440823f0ce206e4009414b802e40d40a5807f1d3606e208cc4f502310a4e17a8a80851b0e242d0423b944a0cf4544422391925284529833b146d0886978858b15622bb457f8ed90de23bba0b9c17305e1006643d801880b301642c1421d8ae6158c869415b8d1e22b43f6912f062904ce2b9811d9386174a06ec11d08c21c0438f82230442047423086090ae6158c64f8781027218442fb80dd0c96156c2a985d3070e13fc099815a81bb1c7c1118221043a0c5408e8461193e1e0430886090ff21fbc15487930f6a1b0c27f80dd053a042409940dd915a166c3d680dc844704742308c9f0f02183a110c11d08c2327c3c0860f043a172c45687ed0c1215cc2b1813910de1c7c45d8814843b327c3c083c0823b327c3c086090d7221043ce81030d8604742ad821d20ce1b0c18a85cb04ae0acc30b861b0ae2166c1e788a50b7e20645c88f532329087642086730d06182208ec8410ce618242b98563027221bc40a8c9f0f02419c15785d30f3a21043048573193e1c7c00383150b96095c15986170c3615c42cd83cf114a205c40c921313860e540ec86b521e20bfa081c4610f3a210438f80070ce61b1408184ab1866087430481390ae61e442b19067023a0c5210ec21d0ef21bba10ec1390ba60e54372871f000e19cc0c141038ce621bc08185730272068c3bf8611201220cca3285c30ae20c5499a859a83c321fc45188a704e617ac2f78b6d296506de2898500833b1c3499f41598c0e19348fe82a90eda2f8421d41378442088c38c8046825b0cac2798742816304fc14f8b57028d02660db8711026e05642cd821d0132) (ReplayFast.packedGroup 6 0x174a064c02b0192047c7c480770ae60e5400c874708c2270c2e9802b1f1221ec4a58ca31002047c1898019035251743e7854f030e327c02b94aa835318d44ab87e5245103263af807700561c442b9856310f604e46518f891296200435388bb014221d44d54077819201dc0d481e18b5200ac43d91f7240e043c01b840d0f22153c1654077929600ac7c481a9019216a4015887b1946006431891f71a0a00dc4008615051a0284139827109b6103c03b90491bbe035a0d4c0c9005621ec31f8ca3166606562d688db1599049e16083431e4d03260158f89019a00ac43d8139194600643a3894b100204840bc812706260b0408f94a504fe032446d8a951526270c54494a106522d0c0ee921b12ae00342a78187193e184435541878cba198c2e69056819300ac43d8ca3129605e4093811f04fe0c4ca52812100321d1c09c8a9715e2270c55594a1067a28cc2e680450192019c28d851f0c2a138426c863516de50fa0bcca9111b62b9a093c02b0e2221ec651894b024220040508467019a049c46d8a95026b429c52c4127805621ec651894b100202842338019019a04e454b8a69109e0a746088c6303ba528406986df04fe218c63a81270f1609b41389239052618c460a412780ce146c28f8c1d1d664cdc1494121957a236c545411f862621ec63a87c70fc9028600c887b0e220efc16188a7193e099c8d58dbd244e102400980a081e306f46f240ed83ba4592053c7bd21bd01d643e876f11462eb40b3867f0e7a1cec1328b6d00d100be44083bf114900ae09c88bd005600bc361858b0ae6029c43e807519460e542b880ed07a20c54159839b01e20a240be40f190fa328c2b8831505660de4230866b107503b643e8ca30ae21b0c122831507c20acc09a40a7805e162c361802b117a1a9c06e80a70b52047c3e6891f01da0f4418a80f10c2e186c32e86610b36156c3c89213033e2f2c8ec40ed8ae604e40768260823f029c017858b117a1a9c06e802b023e0f7c2f28790823f16a42b9859b06e616ac2e9855b0dfe199c0cc819f1e0a2f2c3f740a7805e162c35388bd01ba001c2b986c3005604e41e88315014e1f34230891f01da03c430b861b0b364dbc2e989c3072a1de48ec811e81e3095c35340ed8d4e1184339891f10de001c43f853d0ae203b4a19835e81db0acc230867310de20ea053c02f07a20c542c588bd0d4e03742b9802b0272029c2b180ed05aa104407883df02420e543bc8fc3058e061c455826f03f206541e9412187be174c23185e5070903c601786c30ae6158c2c583e110de22f401581390f5a166c30d80f1072a39ec0f940f185664c9a076c02f005622f417a8570814f00bc2c588bd0d4e037420980a6818315b40f040a7917a08b4015402f805600bc0538ac3018216b42dd839f15a5030601780a7117a01d457686c910fa328c4298ba0814f00bc0158c81014e16ec46883cd0c7d029e45e802f00ea21f465180a711a20db2053c8bd00563e5c01740758ed206a4515402f805622f403a8ac3005e1de407685ad0b6e16ec0538ad31562030451c40ed80ea2b0c45e802f0ef2419c5438a9d005604e4076885301e629541cd80f115ee36e405994af0e1a09ec66d94f10dd606f41a78ab10d6e156c11e84690b9a011409383aa81e301d445e802f20ce2a1c54e833901db22f46d7802f80ea2b0c01588bd01da2bdc01785a90b5a16ec5698a3920ce03c4429844e81e30d14651402f80ea2bb40768af70dc62bfc3368ac3153a033401588bd027204846a980f10a7a158c41f833d147206941b28ad3156200bc40a412180ea2bb40768af7117a220465180f190a620fa076c0750056129c45e40e5816604ba053c5ad0b6e2b4c1ef8ab080eb00ac45e80e50ef201d44688a8b014e18fc2db85bb1512288c060c55b0e1608f407887f921aa200c26740a791a222f407290670ef200ac03a8a931b5e28fc05394af0dd62a243a882a70542156c11e8c9f0faa22ac2a094231bed01d683387791f861bd433e82c71b5e06f40bc892b103621fc07680c111a229c451f82b300ea2a344b494be80eb336423c807481831bd43bc867d058e24ac40c85a917220302072c02b117a0c8421888d115162a545488a930dc6039451f80a7295e33542dd8577144503965458ca301ca16a431f85bb068a288a072cca310320b045498a950f3a2a2c2b18a91015a2a3441f832906de2a4c548883f0652328c16086e3152a2a2c6f48a890a5e227444f80e5024209a4a8d40ad8dc61e7441f8329015911ae4d6864686df06942ad85bf1722378c16586672452226c9274345907a0d141b744558ac617f4a6f4029846e00a455c44318c12104c45e853d064204e44688a911526029c31f8cde86db2a4454980a7107d0c8645e802b0642419c6a9836d11a22a2c54a8a91147e29c42b184298cda0f8e15990b286db22f401582f599461c0417a43218c12104c116c1f10e02182443f88a307c6156c3ef87eb21be1b6c07ac687093d03b6194832123fe03b4328402b917a1fb4015858b08e203d443e8769045a228c0d48608845b1a3c43e8ca30ae20ac42b98139072a04d4230866b20ce0c541bc822d0ac6454a116c68f10fa328c2b882b1089220ea09ac87d194615c43b486c30f561a14122873d062a0de4116839b06d903d601585730b161fb445e81390d4e))) (q (q (ReplayFast.packedGroup 6 0x6413f8139005a027604c94a0805b0064009805301ae233c534802d066a013c5194053802621fc3048c488033004c00c8053013a2b4c2108b0515da1bb452a8ac302722bfc3368749295e0ca419d81f114721a64315814b014217dc4744077949e01dc57c40a180261c1c244804504be19243c5409da31a014c00c88cf25ba293c03b807515f101de00980410692027a03ac4210025016e2b18ea080a7014c00c80990272233c0bc8aec80a700640098b0515ce29a496e8a4f056201042108af8808321bc6d840198026014c00c8d610bb6205c426401980a6004c09c80cd009e0104017801900b62bb48c086ed10a9016e467801880a7004c21083c910c6014c6b08341058206f402d88cf15862bfc5768ab10e9235d202dc863157a2b9c57c869d1555014e0098421079204e402085f7005e014c4678f1d1585014e4318abd15ce2be496e8019155619b41ab852e805f184c0098421018a00ba020c01301ce20ca016cb05159a2aac7608af0805702647b094a0803329a48528b0514d22a041f482ce802700ac00c870f002600b42d4805300fa36a496b8779021e059c8338467193e18440208df704de1b0c2b9868f0e423f0c2e9882f0b5633ec2cd80d3059a0c72020c0130056014c6d492d702ce1de401685a9003221ec8338c9f00ee37dc1378721046e18c48fb8d05008202745bd405380561c4402d8573022a014a02dc053014200b2029c013003200ac43d87111862014c714805b023e014c03a8461005615cc00c870f10f61c4409c86a70ce6304c0d9411f80a6004c00c802b10f61c446188e2900b6014c03a802b005a21ec609819480eb0064009802b10f630c4714802d0b5219f463a891d17ee015c0af8661130a1be41774053929a004a016c02b00321c3c0168053021e1a3c388801325ae17dc6d483990ef215cc36181390e1a01d2029c05300561c440168573022b1b0c00980190e1e21ec09c894d1862047c6cc8315061a0e6423086a7056619cc09e920702f9014e0098019005621ec388894d186238a402d802d0056004c4a683150e220c3400c870f0ae6158c09c86a700a611844178cf880a700b434786c30056004c4a6831510f630c41cc80191c521c44186870f0132190c2b986c50d2204e448e84db17ee015c0a8815f09aa166c3af812100a60f745ec8e150562351c08a8b7d0cf222dc48c81c482431b141ee8bd91c2a33ec1c582b10ac60b9c08a88150cf2203c46c8297122e05ac20f410f98e200aa03ac5630afa115c71186b6805b00ac009802d1b524b5c0b3877900321c3c18f894d193e37dc13794af0dbe2dec3fc86b70d02156c64b402d821e0064015870f063e04e40168a93152e1b9ca50402d805600b408780190e1e03340098711027225346cc830d08ce0acc090856311b62bc470e8af8805b043c00c802b0e1e0c7c009887b0272253461891190732048446d8a6915020a74016405b8ede19fc03a8d0d1f161f0c132805a805b033470a929903ba28cca5782e50dbe49440de92390b9a011414a802c821f004c33e802b10f630c408792d70ef218e2087c02b10f631d4009894d003230c408f84db0cfa1c3c18f891d17ee015c0af94af0dbe0bbc331802700c103260df82e4802700ac00c870f0272004c2b9839501920b146388d99023e0c546a9827f11760acc41d802b1b32001c08f8c71062652942b98631240e043c29a8cc70412465209ec2b3107503260158711002615cc2b1839500321c3c09c868f0562032409e86fd08c220bc1868d8083671a3c15885630ebe355a064c02b0e22004c353887511760064387868f056215cc2b181391416004c45d8007003200ac3888573072a1c3c43d813918ea06cc26d80c90c62341492081e7182a174c4318cc681930c5435388751176158c3af893e802700ac00c870f063e004c638811f04fe52bc050c1e10329004e015887b0e2203242d4801300fa065431891f71a0a42c414686cd1dfa05ec42486d7002e198427d8c9f00ae3dba009c0c90b520284015887b002607e431891f71a0a00dc26d828d2092103c88a8efd02f6169400b86650ab612820fcc0a1019216a411b8373032a156c20b8077a15a00aa009c5a9005621ec3889067032a18c48fb8d0500ee468414691471dfa14d473c83c11292067c64f8057002619c20cac63f032a0482064c0a1003200ac387831f027207e403e80c883f3028400c802b0e1e0c7c43d81f90c6247dc6828037045a136c207904902f652bc5f192f4845b00ac0fc80a100321c3c18f813901fa03220fcc0a1003200ac387831f03f2419c12894af0dbe4bd402285cd0ab638041d5841714fa020420741f9863e035e09c80c984fe5282050c02b10f631d40d99353019216a405086311a0a00dc92081e7081e305406b40a18192006401581b3014216b409e84670e1e0c7c09c863f073636e42bd831b0e6d07ce43194a0819300ac050813d0366006418d870f063e04e40648a91152e05e637694a0819305e438787112232236c2b18d531b622be2050ca8b005606cc18d8b32803300ac7c4801880ef52945ad401980ee0e54064802b0ae621ec00c91f71a0a00dc3a380a105821e7c903810f081a118429a82cb0b7e0472050c077005621ec4a58ca31002028435380c91a0a190c01b91f70c620e542b984db222a412460a81879d6e) (ReplayFast.packedGroup 6 0x1c0401c8c1081bb00b40098c33011a0aac38080d70132003c7b080dd022b10f455840dd811a00b4073801305561c0461980d7089a037422440e780260be41b0816881bb1e4406e40bb842210da01cc0bb03ba00e206ec8710ac603740738a41110a296a073c0991ec210f206ecf610cda0166554846300b10236009802d05561c0461980d7089a3d841ca83871176023206bc3490bca011c656408d8026003c2c5802d089a1a9c06e800918660264347905d062a0fa4042c701182207743508039837a0972016c01300720f240168bb5103633c2016c03900c209fc00c8013129622ec1ca8461079205dc2c5805310e226c435380070c86162409c802d062a04cc25485bf01ae056c34c87291b22187c310843f046224b2030c01306aa0f2407389971066206c4fb40398032004c2b88039176a3f8c4a6886510fe1a9c18a82b3027215cc2b1842300720064009894d062a2ed443f8fe3005e15c41b38099011a018425586fb056615cc3c88563008101860098bb50b86045403040398026108400c802f0d4e0e543218573010a3adc2e985bf0071021600c8573005e162c353886f11763d842b8868f05622df4224402f802615c4388887b17a601d487483950d4e1a3c2f485728033004c00c802f060e2e3c1aa808500d208340d74085802600640178085171e0d544df83fd07fe00341fa83c910f624840b2881f1fee526c71a8ed323b63542017c01300322f4c009801910f600bc1fd87fb0d5a43a4090d00b11ba36d464d907a805f004c00c887b024201d409185a9005e31143188d0507fe530414685a5209239e477e81a301f5048e00c827f013252bc3874121803204c400940918cfe090c27b8090823f112c0394113867628c2087ca270676290a059c0b31365027e2fb85ee8033033400980190b52027c582810f176a3f8c40c8aff158616ec2d685b714722b4c55881a3009e06ac57b86e71b2211e42cf862f06c2044a087c09f003216a456185bb147216dc55880a58026097c210816c813f027c00c80a500262ed440d8fe3136a043c1f28647046d043e2d4837300721e42067cabd0b6e2aaa04fc0190b5202940098bb51036033c04f81a306c2043c08a86670cc2018429981138e26044a08ac0132102226c10d406180260d840d18bb51036033c40b86670cc221b42998bf70aba018494786b504324414637410f80260d840d185a9046e273c0228128813f027c00c403981ca00e4009834901261f2c062865d0c22048c66784910a86167c22881b681cb004c1a4810907ee26d46d28db5036a048c40f88210b3a3c8a062c0130692153c2aa80c4807321fc01c40d780260f2416094ab136a327c0848833042a1972062cccf0245029603a8019119e16a40098abd134616dc0b6825f1555027e46789a2807318241af8627073a1974287844a805f16a40098237018a0dca00cc013027200645da8fe3129a21fc017809f15862c1457f8a8715ee00e42b186e7014a035c52a94a101420cec5698a390a320f9455840a590ee29ba04fc019005e02940098fe3176a21fc43288cf00260d2409c80cd157a2be4578809f2019038630d839081af130c00940a5802600647f1802f176a206c40c8865129a029406780992232035c07088cf278a03345348af107d20c2c45a94af01a6185c5f7907681c3233c54040d7919e293a067c4b9002502960098019176a21fc7f1894d10ca00bc9e280cd119e29a456689dd150101de3799052805f004c00c8bb510363594017801300322c1409c8077013252843798ab1014a02761b0812a805f004c00c8bb510363594017801300322ed443f894d1fc6023404e88cf05aa02646fa8abd0ac62e8436f9265106e02cc05e8a330b86033c0c8920a813b0064467809c80ef01dc00c409d949e01de0708012805f004c00c8bb5103635940174041817a20da017c01300322ed443f805b102e253409c88cf14d22b34540802f065e528436f89d31d5e3362017c013176a21fc40d8acd149e186c1e4802f1066327c1c081d9274d00be00987850f0648041c0401980ea00640098041005e2c145768aff00ee2bdc04e8a55107e028619d83c3147102763a480131ac206f40a54077805e2bb45828aff0cda1bb45618041003204e403b8a5529420cec2f28a3880ef2bb400983c906820b048e18093156100be8c688cf0082006409c8013019a2af457c886f0cda00bc5788077149e20fc19d83c3146501de00980530682158c04f8814805f2be43368abd027200bc527809d00ee157c2b18627165e218ca57409d86761794519402f80264bec6b080b3037a176c017869b025e1d1c419404180822bb45828aff0dda29bc09c809d15860334029802d214e2a1a020c8cf008237a413f8ae715e2028404c883e814329a455e80130792014c2b1883f06aa0cd42978a33009e2aaa020c8cf003204e455e8a6915f2028404c8a4f056201042af85630c4e2cbc0f9404180822b9a050cabd00260f244cb80e706aa25ac0728832805f1b7c65d8862805b004c0178d6a8033004c210801904fe004c0168ad315da2bdc01c8aff20de2ac40508a55107e0cec06b8a3881432c143a4906f156204e400980a123d63582050c04f230900b601680a1119e2b9c96e807681af1734062c16d04bd0286016801900a60b044678ae7159a2bc40568af8805b)) (q (ReplayFast.packedGroup 6 0x1584255839506e6001c35388bb005a41644598b50815f002c05780cb9d122b0a060c8c915d902be04680af10ce023405787ab11920302062c32b0f561a1437f855b1c9a3f645fc82a300d219340d08edd11be0df2060c00b0182030e6e687168183002c1b98e5117f902be0568011015e23245768aff1f1e244c53740af80160044536883927522212056c00b01a902964648a54811b018403a40898c06008a03ac00b0e2d018615583490246194202fc889028a239c81c864c806b0aac3808cae80531bfc15581f1109a0d246e681230d9e195a008c00b0021006e33680e680330844006819b0869004e1a581da801f1a9c23086730439002e009800f00161eb409887388017004c00c801b17a6002a00dc019001e004c00d8c330052017c04c80350b362b4c52281310119017e0098c330996011c0444035805200640098c330036003c04c803500be018483381310e1e446403a808d846e014a03ac3950d4e271c2b9406181323d84142858a80bf004c61980af049e219c02f8128806b00a400c801b001e1c44061807520ce29547c78034805300640098c330036003c1a4806118e201d457b8de90b162b4c3ba8aed15621b8c2d880dd0ad200a40468ac28053003c0148ad280b318740014053a5ea2e2a01acaff0cda29bc158858b1aa642ca014c01900a6354c2b480f31029006e00c9067005200640098c33115a017c02380890132003c2d9803500b22b1c522801b1541022600983c91946315c31d896f07d6066c5e5924f11c5016602c861b0ad201d46a98019002630cc00788ad0052017c2d98f61223220548b8866d2189017e02f801280b3037400c4029806a004c00c82ab001e0d2402980751aa601846f48c3325ea08dc06e805b005201645718ac9154e186c0468089038e044a046c0a50025016601a807500320184007801318660374014805b046e4bd46f48139069222b4046915f038e1e742e280a500b1023601a807500320184007801318660374014805b046e4bd46f480531aa60d240468ac714ee2a8417b8a45014b0f24297408d806a01d400c8061001e004c61980dd005208dc0298d530692186c33a8aa9154a022416080ac811300a41558113085e22d2030c01306920aac3808c6b002601845d5877f1dd6228a030cbbd0025014e009834907720fbc630403580260064007859b015e1a9c45d886f027215cc2b080530d1e00d4230806104b5017e0d183170129014e00c801305560d2401a84610e3a1c048098c6b132e03a4328801707f246cc21940358026006405786b9020500660098019006a014c5e9858a80a700d400780190b36004c02986a7136221bc02f868f176a253443f89dd0629017e00c803500260d2402f84610df63c6c5da405f8032004c01a8c470ae2014c353867300be253418a82b30439017e009803510fe2ed2029c0351fc6004a01ac019001e004c02980350b1621ec1fd86ad02421fea01ac019001e166c1ca8643006a11843cc8075000e41bc2e986a710de004c0298349060619ac13f80c501960c5402f8609097636443948487046608c41a681e310b9017e437800f0b36004c1a4821d055e0acc2b8804f06e60382029c019072a00d413f800f0b3601d400386a700a6162c00c868f00be15c415880990c8611843ca866b002604e42b98d910d32121423286771b82007ca02839902ed017e00c8013079205da029c019001e166c03a83950c8600d423086a70f2a41bc2e9866b011a1a9c003868f001e166c255837301b6017c865805280bf1a3c2b88099005900d600780190b36004c098858b006a0d2406581f106f2017c383884d0112050434489b1194a0f6c66784930db614ec2a0914901a100d601a805f011b1734052405f803201847b0886300ea001c45d8183072900d600c868f00c2026400981310b1615c41ca800f00ea001c35388bb136200b6437859b0956036c158857306e602f42b090590e5205cc1f4805f004a501412c823480570e1c78b400f805600b404680350056004c00787ed08820d9a046c02b00260aac28480c10f9a1c0404980d6806b00ac0668395100e004c016800f0fda1104049800710c6174c6638572805b004c3e6882f10f643a2015c02d01820234015800b80261c344a0877912c200d4005408d80260f241aa863b18ae25bc60d8bcb103627dc455402f9ec20e542e9838700121a9c23086e51ddd00ae016802b0026068c17c83610b86316480489e8805700b40098c33011a03040158129005d039619d883e81830f2c009402f805e162a015c02b01ca04ac30480c0825700ac009808d005a30cc03a81030f2204ac55b8ab9021e20fa095c01305560d240818c3302274bd46f487911ec252845db811302562b8c5168a4920fa2a92095c7d7025629045258b8519fe06f40ee813682571e441b88dc108aa0cec4088a25075a149a089c113149900ae046802d002630cc03a802b0205002e00982ab00162f3c7cd82910ab22eac98689e88207004c08186a6825329545588a3920fa2bda091c19b07f210e2015d2f50f2200aa06ec0dd0025039e2b1888481bb21fc4f587811796183463f408d805a039c00982ab0e0230cc06b80991ec202343c880dd156e355454f40dd805a004c61980e705561c0406b8099001e03745768a63145a29248338a7b07d200b40098c330073) (ReplayFast.packedGroup 6 0xac415a82b70d1e1c5c00984ab017a160ca71802305a60ebc171403f8bee17ec01f4051801611842ec859b0ac21c5c02880b106ea23d43b18053816223d40298895019102c605c8e05112e5012029c8f50046224c2be40518016176436282b5056e014c22e832701620144061c76311e902c6232845d1052007c88f40538ac23c5c25580330bee3832015c00b003600ac55b8ac115721b8c02980cb158602c40618791046e18c446b8a8b265e1b842a9902c8187002c97894a08163290c18f80990fa2043a02ac055100a24dc45b854908b611f42564053801600ac56080cb1586235c62e8a8a8057002c00880cd00364bc4015871100fa158c6f48053102a002c3878c990566023c53d40538016006c015807d1bd21c3c97880b125ea000c15d80530f2208dc90380fd013224ec34c83a50af636e2029c70f00fa000c46b92f51ae60aec6f480c31c12270c54481a300a60ca404c82ab1981014e38780cd00a5030e51289a1145d000e00592f51bd21c442b180cd155e2bd457e85b712a641f45368a37240e4f6c13a8ad12802187400191b68163002c00d802b01621b8c62e89888163002c015807d01620aec38885fb0ab61c3c9788d73018616a4068863101fa4dbc3328063187a0354903946703324d6c06dc5c1249e003206ac0111b3a2882068c00b0b5201f42ad871106e6235c31f84bb14e6018c61e40c38e1e35cc46b80d101865282068cc5d144502c6005855b00561c44387801b15ea1b8c05886310b7e4dbc33281611ae617cc51b851d008a155a058c00b005602c497885028163002c62e892e8057002c01580da814304fc47e80b0807f189c9b7402b801602b400d802b007e0354068871711922ac42db883f0142026206ac00b25ea4bc45858aaf0b6e1c5ca57822306520264042c1a3129e191a01fd2f5019a08dc01f80d10cd623245698f8f1562120c4db907d276614b447f8171000500fe0058b0b27522abc57a8ad1199622bc837402b80160044978801b015a00ac01f80d511922bdc335871728ce004c313808514dd0356005801115ea19ac38b94670026189c53680858ac61bda01fc0ad0056030c00d8085007d03464648af681870c7ca33814917fe2754370408591920fb201fc00b005600fc194892f06d200cc02b8890807f002c00d8af512ee20fa015c0ad003600fc464800b146e002c2dd802a807f2bdc51c86e31ae500ae0728af48037002c00892f1010a17642b8857300361c4403e824701a9006e0058085072a006c01585c301d60e1c2f2871706c2053c0b4402b801602142c585730ae217642cd8561007e16ac2e9802b0d1e030c3d58dcd119a18fa061c00b0bb222ec3d3408da0821a82015c0850ae6166c01f85ab0ba600ac00d406f904e000201fc00b002202142b9859b0ac21eb42c58571072a176400d808d0186174c1c38f9701321a3c158803f0d8630943d38c4f1e1219bc0e080d0807f1c042b882b10f56068c1558361012a3f640a987f700de151401f8309095e077423c811081a3012c00f40c3811a002c3d580c281830044904408d8016021445d85730b3615842c585710bb202343d3868e810b002c00d92f1010a1c3c3d980c101d2034454f8ab70de22f7455992070c62170c93b8d0502422972068c01b010a03a438780c10f66034408985a90b6e08dc903863124ee341452d81219ce60f6c5ed40d180164bc40688aea82271c3c06087b311ae044c54885f11c56205ca5786df0daa0aac1b086e116d2309a089c00b0e1e235c07480c125e21c0421e8a890be238ac15583610dc2205c5b48e5881d31ecc03e86ff0b9a156c14187f70fde255c1368c3d0cb9032e0058e88810b002c06580e901c202b4060808481cf189c2b685a08183040c18f408581d2030400580e90576033400d92f101ce1c04089871711920aac1b086e115fe18ac5378b6907b608443368085150d044e46484a681cf002c073801a81d3006c00580e9125e040e030809881d3002c57592f101a2002c073c1490926070c38b402b869e00aa06ec00b22b500ae01481ba8037002c00892f100561c44387807d048e006c2ec857301ab001c18a85fb1b39006e005802b01aa1ecc387801b156e2b0408788d7151652bc6e686f1153d03563d983730f221cb4682401b80221c442b1824700fa1c3c06a80ab0132446406e8a2d1462006c50f40dd8022158c6038a7b1b6229fa06ac00b002220e4016c3e3150900ae005802d0ae615c425580bd0bb200ac046868f0d521b0c06a85a90f221bfc2ad856f1d6611d428f889081ab002c01685730ae212ac05e85d9011a1a3c35486c3072a00ac97880d50ba60e1c2c1855f0ac6189c78683151702222415587010bd617bc4738c791fa228240a340d58dfe12542df855b073a3acc2b18bb2805b002c065800b01b600ac06a802d01320374070c8c910cd03760058be725e2034206ac00b01aa036e0608aea81ab02b4016802b0022002c06a8aff14de19b415890b30abe158c3138b2f0c56088206ac0991192004400592f114da20e415890b30abe158c3138b2f01a310f455740af8c4e0e22016c00b005602b4065800b07be129c01688c915d500b6464800b25e228dc557833b087900ae3d6808d013202bc2b885730956162c2cd868f13c61b0c01687ab1b9a00aa05dc3b7017500b615885730b36)))) (q (q (q (ReplayFast.packedGroup 6 0x17641ca85710ae6190c3ad801f0f9209fc38885fb005e02643b88066805f00442b987110ac611843358571005e20bc024402f80161764321875b0ee200740478315074a501405f8042805b0d8c011c3fb05e5007e008800b00060e542ec80130c861d6c2b9857125e21f6c3b987110be217ec44382168007002c00980031582235455e40038016004c406800b0026000c57588d515cd000e005801f0e221c3c00992f1004600b419480990676260c04783fb25d6000c2fd80d50346326c9468435054a255c53e83d7002b2c743e74003801600b404c801f0e1e0ca41fd8c8d13060cec0118a370006068c7d8804528a6173421a900702c60052016c00b0022004c011801f0e221c3c978802d0bf62354578883f096618c4595907125d63a42016c01100161c442b180cd25e22bd4335802d1af629b2016c01100162bd433587110ac61dc4047802c80570ca47f980988047002c0088013003e2cf42f888870e22158c38789750852257200fc01300161c0a00dc349006a011c0f8865107f23cf2009c00b003600ac1ca85710ae61184009801f0652026401185d3070e1e4437285ab0b3602141e7809a8047002c008801f013200ac1ca801b08c219ac2b9857125e2008c01786c3066e12ac235883a805f007c04c8329002616a438c805111223734155837300a6048c4a882710fba323461e8d4b199d008e005855b003e026400985a900560e5400d84610cd615c497882d7005e1b0c19b84ab0e32011427084570d42102c011858a805f00ac2b882b3062a0abc00f8099002616a438c802e803f006c0158461003e01f4003824d0016004403e80070bb23174037401f8016004c015839500361f3400f87170ae6174c2d5859b0f2216a42b8803f0dc202541ed8399065a482c7ab80d306161a3a01fc2b305620c54274868e803f002c00d801300560e54230866b0ae615c4978801f007e01d444880550e8e1a540464055801600ac00d83950ab6004c2d485730ae217649788891055601441b984ab017a0ba40de80530d1e01542b186270cba199429080570c9a182c0cd8267280a0e9418a888901124e5c10883f1026e200c07d81fa81130e3c95280a91ce1015600585730ae202f42ec9299112e1612029c2ab1b9a0d24091813703da07a47d181091dfa458a01fc00b0ab600ac2c5801b0f9a004c2d4839508c2176401f8457119a1b0c6e6832509ad00fe005803f0e2e01460288890807f002c00f802b00360e5423085730ae2176425580bd007e3094361403f801619ac9788d851121007e005802b00360e549788013003e1b7c2b882b10d1e0acc18a82af0b16008c00580110b521764037802f87de22446e682ab069232944df81231a963e8a011c00b0bb21d1c44881d2803f15c400f80110016118401185730af217645c182db1131008e00582b5056e15cc2bd85d90ec61a5c01183b105c5007e2b884610cd6007c158868f005e4bbc3e684610cd606f438c804502920d3c1138479120500be00588130ae617641b9803f0b09007e16f92ee8027002c01583950036118433585730ae24bc400985d3070e1b940298055003e0ca404c82e10abe15842b1859b0c4e484c25583370d8600bc155832b02463ef43ee80890eda1dac0a68ccf25f9022631387f5053e03dc25f405580fa001c4e1401f80161184372866b0bb21b143eb87cd0b1601542b38565003e2e140df88d9011207040648601105102261d89404803f002c3eb86c50bb2162c02a85630ac2166c31385650ace157c05e84ab11e63d4c34789c3017a02fc3b187611022007c48581df173e0c240b780e280ab1b943358d1f06ea1a642c186010ec602e42648b85037e0152029c6e50cd6014c16b869e80a715cc40985830dca0b7c16e8f668027002c008802b072a006c2b985710bb24bc4009871100fa17ec00380530132019e047821680a7002c03e801d000e176438885fb0ac6156c1ba8053017a010c25586df0b9a01146b184e080a7002c3888e3f0bb1010e23080b911e9007600582b313f1004e005801b005611842b98571072a4bc43e680130652026400e80b10abe15842b1859b0b7e189c5c8839d01ce3d4c2468491095603dc00683371f6a0fdc36140258022205200ec00b0ab612a4230866b0ae61764362881305660ad415b82d705b2007436f80250ec61a8422e88b711de24a422b804300a61b0c19b84ab0b9a11ac320841680a70c54181832908360fbc155833f0872063408380d31a5d009600584610cd6176401286930b05009635080890b01007600582d7056e0ad433585730bb21a7c00e80c300450076005881305b2538c2ec4013801600ac1ca85710bb24bc401280cb00160094015801b072a15cc009858b095215c42ec92f10e2e233444880510956007402985630c4e4dbc2fb80bd1a521a542bf4053817a160c34a8d28803b002c2b984ab017a1764362859b0ac20dd40258811003a24541a6819280a30aac1b081cc804b002c015801b0ae6004c36f857105660ac418a868f0e2e224415583ef0692073497e84390956019c0c680bd021a27ca009c00b08c215c41ca85d925e20144009871700a60094065c3af03820b92029c00b06ea1762012c00b0bb2014c2b1862728ce4dbc25585f7017a0094064c567004615fa058c0111b01004e00592f1072a15c402885d91026) (ReplayFast.packedGroup 6 0x3c14078858b00061bd433e813f095603b43479131001a000c37a867d1792166c80b90990d1d04fe07880351e0a162c00186f50cfa039c09f800d22621a3c076c0ed13a504fe2a986290ffe01d208fcf05062a162c37a867d1f66166c90e868f202e04662558107820e01d2078c003006a03c402f80748123051431686f50cfa010c2f6888d08a239a405184dc80e7024403940ff8dea074207bc1ef2a31024678286f50cfa156c07f80f7012103fe4dc80fe81233c144448091001a0e3476287670f121dec08f409191124704314811903d60812036c05f11121bd433e806d0c5a051404881d1008617d430584a4812306640a2862d0102222437a855b0b9a26ec480865f05a21e24303864d2072100c048857509fa17d40e7888c80db01b403940ff9412223207bc9d10c990246135873280e73c1407988890dea0744048800d03de0e3432b87891ff2182c03940918dea154c314809113fe1932048c8890dea09dc2f7813f0f1101b62ad85cd137619f44dc80f680bf03cc0368091033618b41f9814500be062c16882c901fd024637a8f0502c206840c0406d81e61bd433e81a301220584036860706b21932036c1450c5a1ffc2f68e2f00d9058637a8f0502c206063c487ef0fe215645a441618c160edc46f872a82771b748e9809481ef1bd433e8401072d03ce37a867d179215b431380af11123a2c0068145008617d4305864d26d21e24a8340f180ea03c405c8a55150e0e9407980f71472420c56140f781e2000c01a80b914aa2a1c37a810700361b8453783db18220774680825c81e3037401a80f100e9039e2b685c301cd03c600180f7119202a40b080f10196006c09d40f19192000c07b8161007f019c15980030dea044c00d8095073200fc0ee80f104b9058637a867d0ab626e45a9800d033618b4331860b0c9a1e247d5413b81c604ac1c541078ab6519c019862d0c16193478284e4820319f418e86f51d16003409d85ed09ba01b4870844481ef2324001806101c602bc37a80c90cfa2f242b682ab1d1600340f2819b0196064494c81bd073210dc0358dee81cf1f046ee80e681771bd44f68767190625947b2409f8592222433f8767014208a404f8859001a40e469b864d111a010a01ac03500e9027e3d888a080f3156c1f3403580f2000c01a809e8123519c0d180330c5218b4326829b001900d6444867f0ece02841148211006a34dc3ee888d0086181c048864c813f1b7438680bb23a6182c3c4875680f3000c089807915ee295454380751586162c05c81d915621c2c1d28db9017a2e1c51c82ab037a409203cc003022601e406a86c50ae211842b98315056601d407b85d3020e166c2b085ab0906188c1ba809f0d4e002448f8673135e022413c822f133a0404408409f8ae6166c2b085710226000c07b85d30b5611844db86170c460acc458809f0956165c6a485f70cc2066c386801e813f0cac2b985d30b56158436281610d1e241422c870d0dc207442be801f0302027a0b0c34b028f1c341558123003d041e06a8571062a0e9415985730006044c083856d0c4e068c2e18f530cc21a3c32689d30e1a0aa40ee836121e5041e65e84aa81ef0acc23080f703ce1a9c339815080f3078c03c82370226232405f90ff016101e60f180750006232408380d1017e032403381e7028e03ec33983a311221d1c3c4808900f2182c117803302c2141c30241e78e16156c3b3801f0e42066c31682a90c9a198a0f1c075000603dc0e6c1131192078207bc62726de07343058788807b0cac2b6862700c617ac4f784f90b4e03e401e80f683c302fc0efc0c903b702c40ecc6eb1f4d0736313936f0e420aa4326403d8fba00f205dc2ab0dba474c14587890342237c05d41c791be333c21c401f8ece007a0a1c889028a1acc00b8476806b028469b888b0e7a1cec101829f049213dc1db80348107020c3d7835080c70cac0a1401180222832005c00b00c5071600582ea8387002c20541c1801617ca0dfc00b125d06ee005845e836f002c49841b580164c0a0d9c011041d023e005808e8357002c0ff4001802200020cac00b2801064e00587708323002c9e8418d801622a20aec00b02b9060e005899482fb002c5e24179801639420bbc00b275105ce00592fc82e3002c41c416f801621120b6c00b131105ae005950c82d3002c4c0416780160a1a0b2c00b27dd0586005947882bf002c4bb415b801625d20a9c00b12e50546008883a829f002c4ae414d801620320a5c00b28b1051e00593308283002c978413d80161f6a098c00b27b504be00592ea8257002c9e7412980164d32090c00b2615044e00593768223002c709410f8022387a086c00b20a1041e005899081f7002c57e40e5802222d2071c00b14d9035600585d881a7002c54d40d18016294a065c00b146d03260058ac08187002c58140bf80162bd205cc00b161502c60058aae8153002c568409b80160f5a046c00b15d50226008872880f30044393406f80222262033c00b1509015600582b305622a145368983011d007e3ee87ef0fe2154c00f40538e021ecc2f88e2b0556205c3fb8e8b1435014638381f50812082a024c2830be238ac53e88172375010e4448304807f002c5368845085e0c2201ac079001900be0d080ba803f0a8c00640138ab61bfc3f740038016004497880130006)) (q (ReplayFast.packedGroup 6 0xc4d481dd1016044202fc0050f66000c33e86f500aa02ac46b809680ab31d417788be804f1ecc2ad8027050629f2017c017000a002438787110006044c01780d30152015405f89f50162156c0648d8312ae017c06581ab1ffe1074094405f8e16156c2e6804518da19742ee819f038100be00b8009000a1c3c388802f11ae05f48278a8a805f005c0048113005e001412385cd0ab6017c00b80050012105c31a935a80bf005c0048003022601e4017c8d702da2a344fa8a88802f0014004800301fa005c01787b3135249dc0ee80b7022100be002870f0012005c06980fd00ce0e6c02a86310e22000c08980bf019236e40ec80bd01620b94065870b26de31b40de800b033e00ba00bc00501fa18c4004870f0006005c3d9867d0dea26a45e49277117e309c4b4805e802f001407e80090e1e005c02f40358ab6152c14c803502f6311202fc8d7151629c46038a22806f16a43c88b910531005e00280fd001218c490385c326b6235c04b8c45006e0a3488a800d1dfa16940cc801718da1282017c789187201a2004c00500060024017805f0b361a3c02987110ad201b42558a1118ba174a036c70d00d9017e01780050226017c054807f00a602fa03fc9f518ba02c202fc00500a6017a02bc1a30ab61734019946714e6015c31a8957205a3bc202fc02f00120014387871100061c3462e824700da017c50384bc80db0aac6d6405f8226446402f8569154241f4514405f8b6652843758aa114b61aec512402f800a1c3c03e871101fa00bc06a8007062a15cc1d285fb00c100be00280030226017c017806d03c100be00280031c5600ba02fc031102e1c442ad805f1cd22e640d081c0807f00c43188c77007e20642d487910b3e0294295406d800a00c43188c77007e002438780fd00061c341558c5d166e011c0fd8225037a2e1c25e4061822601bc06a403f92d2046a01cc315003f15cc1d2801b8bf601ba004c75d000b01d400287cd0f6e000a002c0750012006c00f80b914aa2b0c2fd800529e9007e030801b0012001400f80d50ae212ac2b98b150b35007e01c88c9116202a406480cb20fe038a002c0050276000a002c0610036007c0028074803f039c03f9119119201b2002c003003e018488c800900361bd404e80950dc20e641ed80050b1629545378a8718220774736825c800b000c15586f506c2072c37083db013a02ec88c805b0d72044c01f86c50ae2174c18a85730b361a3c12a86a70b562f646ab89d308f6039433d827d000900fe001809d119200fc068406180ea018400f407f8172027c52a40398072232406882b101c501b605c812b0073232405480cb20b2038a00dc0750006007c004802f014a01b400d857309561e4421580d48037000c00f802f00da006c05c8a55158628e46038725150d006e06e8003005e1c94001802f014a2324064806700da032c00d812b0072038a036c0a500fe1bd49328252805f1bd40d3867d1d16003200fc07500da007c0048003005e03542b985fb0b3615c409d8174805f01b42b880d5003e0024001802f0ae604ec2558791133d01b6036807480f31c2c2ad85cd00f20524022834f0a7e17747fd8069033e0752036c01f0012000c0368a55010202e456185fb027653d2040c06d15ee000c004801f005e2ac408980ec80db073400f80091192000c01786dd112204ec15591d30f12068421d843706920f6c094402f80be16fc36e82ab1b9a07040d08e79005d007e03a8091062a15c4230858b003e002404085d300da166c33a857280db066c319806d0b864cbc07786610ab20aac09281c0810303542b88081014a15cc2cd85fb1a9201e4255409180ea007c004811301222bdc52a80f1017202042ad80a515862b4c2fd8d4907ce28e2048c09101b902960cd855b0069024600f80030226232405f80c903b623240cd855b006a02443b38890806b18cc2df8664803f00d418a8075000600242b882b30e1a007a036c573140a035200fc01f001d00d6089803503c200d408988c901e500d600181130e1600d403680d10122007c03a409180ce0acc04880b880db029401a80030e1601b42fb800911922b4c5618d4900ea28e4a3391590ba900d6001806d0bee044c0578a55150e01d405c83a5158636e405e8a3900de519c3a38035021102be001806d0bee002408988c901a201d406485630e16156c00f80af10a215f42c08457017a084c06540af81f602fc6b98cd5019611e40a4406d80da044c05780f395ee03c655880ed83b22b0a057c06d039901ce0ec80c880db01d403680030e16044c00f8033015a01cc05c809f9fda2a1a039c07305662324048c0bf0152032407d8673018101ce464806680db000c03a805f8b7e156c81e865d034204243c4803585461c82004c003006a19f437a80f10ae2162c004888901e6017c03680730b361b0c25580810c5a05144f1868f0592027c42c8143207203fc3268090801303c42b88003006a044c05785f7031a035418a83a50176002403740af81e202bc073c4ab01aa15c418a83a50566044c65e8572815f03c400180350ae203b40578075000619f437a80e7033218b404080bb0ffe156408040af862a02bc2cd8573020e17dc6a48118820f15cc057862d01aa041c2558f690d86066c43440ed81e20c5400180350dea047c076860b0f123a3c0c640ed806a) (ReplayFast.packedGroup 6 0x1efc074895714fa09b4207817b187a21a2052c0030cfa4faa02ec03d00e9012600181f10686017201ec55b006e00f43d98048807b000c01b803d009e01344648a8715a628e45378003057241641aa8dcd05560f6c75a8f048133066c316886880bf000c6e6836b18ad00f60148036806316bc018403780be00f40658037018602fc3738139080e032201ec03d006e017c05f814d00e6026c05880a9027227d202fc0370ee62354001803d006e017c04c88250e222af44d185fb0ac6528436f81d706aa0e0c5ae92808133235404c409b834618c42e180b5265e13348d24099806e01cc4128af1157a0764555405f806e1dcc02f8037007a024638888d515ce2af455580cf0bf6382a042c00303460d5c1fd82fd1981017e03988d5006e09fc412805e8103209446a805e80e7013c00140458b6e032201bc0370122034c05f803d00ce01140658073010a038c0da82b9010202c437585bd17410206065803520b202a2039c0cb028202343718073006a0202039c08d0dc605040658d25015101160018037017e01141a980b1027201ca022c037017e00f40a081df0ab61c642e68149008a360c270844312ae0dda048c037007a000c05f807f0196045c62e8141204e02067bb80b0806f020401b8099012100de01e8099013600d401b855b01021b7c0428e0112ae235c5388a59012e2a3451182b90482230a04fc0030582075c28894bb27ea0d0c679812102c63cd403487e5054e1ee42a8877c8137020404c809b012305b446b9428810b1c340484081813e02040424091800614440d4881703f9020601e8099013e00d44128090806b18c401a81f70101027e04d809f104a05fa04fc09b006e00f431885c30006075c386835b166e0dfc0358efd0b3d02768fa80028137000c1a980368133000c08b803680af0ae4012403780ae00dc03bc3d90dc605b201bc03d00ae209403b8085006e00d4048c791294100d63188034810b20941b994a0806f07dc4128631006e5282040c2990b7e2e4203bc03d00ae2094a5088d715222a2c31f843d240e2a24318935b0c6201f4388855b26de31b40058c3d0332036a02bc03d00ee209401e94a1007e0dcc02b823680ff000c155835503461b841ea836880f30ea4037407798ba4bd201ec03d00e901b64848002807b00f409e406580060d0403281a10c162dac46f8cce807b000c08b803c80c3045c0014043a6d20c3c237403d828201d401e80bf011a0324020c003107e07642dd80b1009e032a01ec0750282232457b8ac315da00e6001883f03b216ec558804f14710046001801706820042004c00306820b0413f92f5010a26d42df8009014a131408485a48057000c18c834102461d1c4fd82ba802f000c2b685bf17224f5c1ce401182b200f2002c2d5000700140a680030ae203540028113002e1c440088b3d0be21d2c4438038802b1d7c01240118006118400b87110ae2044c00a859b0ad20044017868f056200ac08786a68023005c3888003000a15c406a8113062a0e94015874b002100ae4e58016803f220c15289f12912476c2e740158e220014001857101aa044c1478b2b062a1d2c00f4011803615ca001c015002e0d8c01580110086057c00b87110192158c00280c3084e00542f8888702b60acc00181130df6528437980b1013a010406540438086004600b8427002a17c4443800502b62cf440b8711022623541d28011159a2af425985fb29421b7c00281131a6a01bc22b81668023005c00a85f1110e00140ad842711aa000c55e8c07002228ca021c015002e109c00285f1103218c459780c9016201dc0614017800a04f200ac005002e010c06180bf0dce044c00a809902be528200ac017008602a400280c3017e1b9c0688113069200540d180cb06763492021c113000a005c06180bf0dce018404c813d2942000c00880cb0b760322008c631000a068c2e18011008602d2030c017017e001409e80d101861b9c90380cb1ae60322021d1a51cf242ba00bc0170085017e4d194a0808700140c188d5146604f4388804302b60a3c5668b151579010e19d8c071579005e002813d11aa005c0d1811306c2005404c84b300860d840e24015800a04f40c983fb005e33049468435054a29f44ab8014802f001409e92070132000c46a811306c2005c0e28043a4a2528200ac015013500be268808e803b010c031800c80230d840d18010802f00144d183610346033c008c7130362081a002c005002200740df80170d861f843d982ac802f001400b801d8022040c0024011800a0264089802f0e2201f4387805f063e261c361801d0d4e0cdc33984ab240e1ce4008405f805e00143ae8098805f001404c8329005e15c402f84ab066e1b0c1558003028e1b7438685230f1205cc0d08ccf16b210ea02fc02f0b16035402f81d2805f02b4002833b063e017c51c800506760c7c017805f8556001404c86e1012a068c6678b590e1a000a017c8c90195005e18f81b6801312342488ccf282d00160018005001200bc3d9801721321d7a00bc0050012033400b8003005e00143d9939d0dea377431885c3215e1682017c009019a001403e882f011e039c41792070e71005e12380e68013001400b80d50012209c03e80070e220a040304017801200140018017005e26a40ee805f00da02ac0b7406d800a0024017805f048e))) (q (q (ReplayFast.packedGroup 6 0x4a021c5fb00de0e64001869b037a35041804023803e05340098023003e03840048711019a01f44b880bd0769008e00f814d00060694021823700121c4402d8303020a033403e80231bd24bd402280b1015202fc241813105e201642c84045803e0aec0b688d715222a2c4e18a888087002400f81c30299008e00187b3014d007e00180130046007c0738043008a045c02740438026008c00f80e70086013e46a910080870024009801f00464aa4073808700fa014c62e82bb01ba270c0748a24803f000c004801306520334027807f00ce075c1bf806900d6030c04d80710006068c0eb804f017e06546c880fb110608e435a801f26d2010c9fc8957072501ae004806700d601c61b1802880d7000c004871100fe013c011806700260ca40eb837f00d2026c05d8105019a054c46a8abd14d22aac566848301be0bc403887a11396053a034c00303ae013c36f925116321ac40358b7902ba147c20291fd00d2215c15283ff1ba5019e001807f009e04e401180090e22218c0488067011a032407181790572026c05481b3017e2cf409781710d310246001804f00fe0244004407f80fe0022011c0030012004c19482c11876024c755800300120b040118f2d04fe353c0ee88dd07f603340a9819314fa098c0a7409380121d740424009801204f2022c67d0089002603a80d701260024009832901d6460446480e681d7000c1558701009e1b841b491fd0ab23a347758f0503121ffa074c33514b5035e001800900260ca438080ad0556035c026804707d603dc11587f70ff204243d58f05021a266c66240e781c60cd406540d78126004c19480268127002400983290126035c00182c10e0201240f891e51852105481481851e3e1ef48b640d78126002440480028127002403dc09300060b0438081f124de0aac03d8e5d1fa6470407a40938e02024c15580d68013002403a40e181a60ccc071409d80060b0429c809c81a328b419e8a90816f28bc19e8a928013000c0098329001202fc06880cb066a038c08b808d0dc602dc07040e58fba23f43fa40e18006045c05f80b90162032415581230632023407080fb19fe077409b81bd02d503863ee8c230fe902de0018009017e004c0688117011a1b8c1558139065203344488dcd0e8e1e4c33580b681a3000c0048067017e004c19480cd01a2038c15c811702820234335802702ee0092068c009017e004c1948073016202e41e180af064602a2059c003015e019416082a30552025c326806910d20264216800d09da1ff42f640978c520df2004c003012e02cc08b8009104a232457b8a8714de2b4c57682b90365025e059801301a2025a06eca2f066a299206dc00323fa51bc62b93330522063a068c0030166002441280130652013c3708369078e47f430385590ffe18b420c924f11fa232457b8a8714de2b4c7c78f4515fd02ce0018117055620940098329019a00ac05988c915ee2bb433586e31586270c5588dcd0f2602de35f81dd1b4604da059c003022e0aac015804f11922bdc5768ab113862b0a01ec065007902be00182ab03460da40e3860723f9002600983290012009c04bc8c92301021e52e8335144d009e00185c303461b841b48027031210648fe85590f2e4022013c00309c60da2004c003022e0aac412801306520b041e1802b024600244da80270062232457b8aed0c564212031c003058226d401381090786019402a85f70c0e02cc6be40558006019415581c7007a13b42f68157221e2fcc2128be4807b000c8fe94ab00d100de001815900c500c600184c51005009e001951b1389004e01b803d006202a4009814d004e02c42d880c30de62e82014c00306aa3c9a013c00300e6032c2da8087028205a4a504013805200f401880a9006e019c06680130162014c04b89a903ba02ac0884013819a004c069802701d20124065898f01c5004e37f87b31c5617c40098e4d102e46ec1bd4031806e00a401e8031029a030c2f8863110322cbc05886f3027202eca50404580061bec1c14031805200dc01e803101620154022403181d600c401a4029807a00dc09e8075015e00a405680a90162025e2d880968053000c01e80af027a01d401b80a90172019c01480e30256013c15c9059019502be01e8075027a00dc056804d01620116022809782823554046405580061ecc37a939d0cfa02da01ec003006e00f433e80af00ea1dcc46b86f50f6601540938096815f00f44128037015e04f446a8711157a17ec06780d1073201ba068c00306c633c2067c8c7000502ee3c8809b046d02de0eb806a816b055400140af807a00dc056c0030dea19f40aa838303ae211c10f8788807b02ec01e877280af1ecc05b9276807b02ec01e805711ae02ba02bc0bb015a1c4402b8037019a02d405588c1017b235c5488135151502ee0568057007a00dc05d8863016a1c441b180cd004623540a78ae7157a429c53440bb815a014c01b40b5807a209449d94a080f317fc03c40af95121bc454840ad807a20944648aed022a2b0a02bc03700ae02066c5813c80af038401b403d807a1dcc0018037010e02b4388803d104a00dc066808102b6362c46a814f15ce2af4534866d0ac6015a040c00305fe01cc04040ad807a04f202ec003111a0724650403d800600dc37f855b007a017403e87b3004e0a0c0dc80130fee) (ReplayFast.packedGroup 6 0xc0248000801b1c4403a800d003a007c02380010e02010c15580e301561fdc32680991e09007e00080c5003a003402f8dcd1122013c7828c3d013100760068001006a03aa006c001009a003402386270e02010c15580e301561fe43fb864d1e0a066c870400d8c4e00d40d185c3265e19842ac864d01420aa4a43400380f60006004800300fa001c006801d0026002400086c2803b091c18a401b862a00061d08000802f1a94009400d80c20032007c1390ae6158c012400d80121184001807d000e3174126400380ea018403a8009072a000c006800900b2019c2c587cd08c2007403f809501d2001c48f81a107b6084400b800f0e82166a00bc0090265003e31780431122200c9b7899b0139003600480230026000c2b985630bf60c5423083950282162c3e68043055600342cd861b136e005c2e9802b024603346e683730fba036400782bf057a2364025806f00f20e9c414400d801215cc00680178012158c0a083950cd600462e58024801b004c00482ab008615cc1ca806b0056048c1e189b500620472001c0090b160034004801b123e1a9c444805900ce0e542308043055601fc04a80e91dea068402e8211012e00442cd906f0ba61c644488c79000617ac30380b6802300240098461072a00442e983871f8d0046021889100424dba006c009001a172c2b98461072a19ac0a0815100120044003800d08c20e543358141002e0c442e940178c4e37349b7860701b50046004800d0b9615cc23083950cd605040a8832b008603bc013856d0c4e007c01b85ef09f2368401d400d801211842c58011123e002403880af072a017400b859b20de174c448802f007a14540068da51b6a3634045400d80e20aac09180af012e0154006402f912201c405780218042193200bc00900e202bc2558573072a005c03185d2802301c405780dd00ca03bc47e8011013202cc072402380121b12009c0d5001300240118013005e05a404d814c805f002412380750012026c0098009005e0164011808d0de2017c0584013805e004c0048067008201a44438039008a02d40498ce30a3e111c04f80a700b60594001403980d20104011886300a205340048887008600e2028c02f00a20022034c0410279016e0048045005e02d4049851f014e019c06f80230dbe028c0634041805e008c36f80130012019c020867d014a011405a806d16f61dec02d80a702ae01a429485e080d3002405480418012091c03a80230082232411f4041801200bc02c805e8073002402c801300ce0244034815701e100be0178009013605340798075008200be011802f007201da018c031001900e601192f504fe317401c802f8046023437180be8047008c04180c3005e236c06940838026008c06580c90b7604e400480830171008e017814d005e004c00480b9017a023c1988825004502f601780d7017100be020802e817300bc00480a9813601d2020c09b001100be00980090152032c04680c90b76010444380b9029a17c401780bf01ce20fa05cc0130152032c06485bb02820024020808380fa023c05c404180ea04f40418041015203240b8800900b2023402f80e10e2a02c205cc0e72941020e09e801d0011010604180bd015202fc064808d0282004c0204083815206ec05c404181ce010200ec01d00b2010c04140bd801201641f780e88153002405e80a9110e03d42f8814c81eb03cc054c0bd119201d409e80f501ee2b0c2b18ac3002602ec5768aff0cda002402c804300be02a455840f781ea04f403a80bd0012222400480590026019c38080e100860aac08680031dea006405b87b51d1903d609e88c910ce02f2079c247001102f601c80bd0ee600e405e8013001203cc04783310282008e01194a081e700e405e80d780fa053205ec0090026019c02c8043017a055c034403980ea0504009800900b22184464813d01d22bb457b83ef230200e2041c07f055600640d088fd0105007644583f10492035a009c013029a0024123801c80070d1c00140f1835a000a077c159000503b6262800281d318ec00140e387d6000a070c4990005037e793800281bb0c6400140d788a6000a068cd4f0005031e0638002819b0d9400140bd97d6000a05dc201000502de4d98002804306bc0014005800a0082055d04d000502a62978002814f4b2c00140a1a3fa000a04fd0eb0005027667980028137391c00140939ab6000a048cc010005021e61d800280ff315c00140718682000a035c2c1000501a617d800280cf0b0c001405b877a000a02cc3b30005013e1e28002808b075c001404386aa000a01ac3570005007600980748037000c44482c3126a028400d864d111a022c00e84f31379007e313835c8037000c050824b07761a34875876b0259004e00180090766004c1fa810a802704f4001800906ae0ecc1b440098026002400f801b066200d40a6800329764fd40b190ef0242075c0a5870d033a027c23740358086007c01a814c8087006c00f801301a60cf40654035801201f4009801f0036034419882bb006a08ec46b80ab0bad00d60018009003e006c011807d0576004c06887450cda0504198871106521efc05b86e3006a235c54580431519008e3c8803506e5006e00f814d0006008c09c80130652075c1bf801f00121c4404e870d0b0e03845bd8747043e0e6400d801f0bce)) (q (ReplayFast.packedGroup 4 0x5340048461000e002c002800d105e002435386730e22002404d85cb001d00360028007000201c4042808700d6011404e4005800e010c0028067110e016477a8fa4800b002400680070e2200142cd85690e720504230800b0d4e19cc008400d8002002400380050e7209fc00580d103ba2172002c0050002002413f839500161a9c1c38016800b000c0008009002609fc1ca814108c2002c35387950ce61d2c0038711001a1a3c14783150ae6022434d86990cee08bc232807900090036039804300d6021c4da80f901d9002e4e58007800204f2001c0010012190a000c0130012000400180070d86002c06782470035002e03a8007800202b4001c0130012000c3618007000601d2003c07d048e001c00d40038012000400180530b15000e0098009004215cc00685fb0272007c004800d003a166c30d8021000615cc2b182ed0012008c45d855b0002003400e859b000615cc09c80350066002c3cb80c1187a172c4e080590031008e00087ab1b99008600080bb006a03ac00ec009002615cc00685fb0272000400e804d003f0e1c2b5401d8012004c0018573001a17ec2b18139000216a405d804d007e0e1c6b78035032e046c37083f1004d000e00980090ae600342fd8139003a174c1c380030b3616ac2b540038006000402b8074803b) (q (ReplayFast.packedGroup 2 0x4c000802900160044004800f002e22ec2b98563002a00640038009000600340028573072a18c45978186802f005c00880090b95005e00b8887000d006640c8017800a00042f88006802700040038363000900460008005005a001a000c0010299003e3888006801b002c00486a68017000404080058002) (ReplayFast.packedGroup 0 0x139000a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478987 : (runProg 6 (evenMask 217) (s2478987,get4 s2478987 0) p2478987).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h64 h84 h106 h112 h122 h123 h173
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u210 := (R u173 Z3737 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u137 := (R Z3405 u209 209)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3462 u208 208)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have good : Claims4 f s2478987 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z2917 57),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z980 84),Z4001,(R u84 Z980 84),(R u84 Z980 84)⟩,Z1571,Z2346⟩,⟨⟨(R u71 Z312 71),(R u121 Z3138 121),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1142 71),Z4086,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1752,(R u121 Z2522 121)⟩,⟨⟨Z525,Z3385,Z525,Z525⟩,⟨(R Z1321 u122 122),Z4162,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z1903 u69 69),(R u84 Z2680 84)⟩,⟨⟨(R u71 Z726 71),Z3927,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1460,(R Z2140 u170 170),Z2794⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u121 Z2944 121),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u84 Z998 84),Z4018,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1614,Z2398⟩,⟨⟨(R u65 Z399 65),Z3204,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u84 Z1196 84),Z4103,(R u84 Z1196 84),(R u84 Z1196 84)⟩,Z1795,(R Z2566 u178 178)⟩,⟨⟨Z574,Z3501,Z574,Z574⟩,(R Z1371 u123 123),(R u70 Z1951 70),Z2701⟩,⟨⟨(R u112 Z781 112),Z3947,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1485,(R Z2219 u123 123),Z2819⟩⟩,⟨⟨⟨(R Z162 u20 20),(R u57 Z3010 57),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1037,Z4051,Z1037,Z1037⟩,(R u1 Z1647 1),Z2424⟩,⟨⟨Z442,(R (R Z3259 u123 123) u128 128),Z442,Z442⟩,⟨(R u121 Z1246 121),(R Z4121 u106 106),(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1831,(R Z2618 u179 179)⟩,⟨⟨Z618,Z3854,Z618,Z618⟩,Z1402,(R u71 Z2004 71),Z2750⟩,⟨⟨Z863,Z3965,Z863,Z863⟩,Z1516,(R u112 Z2255 112),Z2845⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3103 u123 123) u128 128),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1086 70),Z4068,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1705,(R (R u112 Z2484 112) u128 128)⟩,⟨⟨Z495,Z3317,Z495,Z495⟩,⟨Z1283,Z4139,Z1283,Z1283⟩,Z1851,Z2648⟩,⟨⟨(R u70 Z674 70),Z3908,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u84 Z1418 84),(R u57 Z2067 57),Z2770⟩,⟨⟨Z916,Z3983,Z916,Z916⟩,Z1538,Z2313,Z2889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2921 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z984 84),Z4005,(R u84 Z984 84),(R u84 Z984 84)⟩,Z1576,(R u112 Z2358 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u121 Z3148 121),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1150 71),Z4090,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1768,(R u121 Z2529 121)⟩,⟨⟨(R Z551 u140 140),Z3422,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨(R Z1344 u155 155),Z4166,(R Z1344 u155 155),(R Z1344 u155 155)⟩,(R u6 Z1915 6),Z2684⟩,⟨⟨(R u71 Z732 71),Z3931,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1468,Z2170,Z2801⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z2949 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z1002 84),Z4022,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1621,(R u112 Z2410 112)⟩,⟨⟨(R u65 Z408 65),(R Z3209 u122 122),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1204,Z4108,Z1204,Z1204⟩,Z1799,Z2571⟩,⟨⟨Z578,Z3581,Z578,Z578⟩,Z1375,(R u7 Z1971 7),(R Z2722 u181 181)⟩,⟨⟨(R u1 Z806 1),Z3951,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1491,Z2223,Z2824⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u57 Z3014 57),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1045,Z4056,Z1045,Z1045⟩,(R u65 Z1676 65),(R u112 Z2462 112)⟩,⟨⟨Z459,(R u64 Z3265 64),Z459,Z459⟩,⟨(R u121 Z1255 121),Z4126,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1836,Z2626⟩,⟨⟨(R Z627 u69 69),Z3888,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u84 Z1406 84),(R Z2035 u48 48),Z2754⟩,⟨⟨(R u84 Z873 84),Z3969,(R u84 Z873 84),(R u84 Z873 84)⟩,Z1520,Z2259,Z2850⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z3110 57),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1095 70),Z4073,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1722,Z2488⟩,⟨⟨Z503,Z3321,Z503,Z503⟩,⟨(R Z1293 u154 154),Z4150,(R Z1293 u154 154),(R Z1293 u154 154)⟩,(R Z1874 u5 5),Z2653⟩,⟨⟨Z686,Z3913,Z686,Z686⟩,Z1424,(R u57 Z2076 57),Z2781⟩,⟨⟨(R u84 Z926 84),Z3987,(R u84 Z926 84),(R u84 Z926 84)⟩,Z1547,Z2320,Z2897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z2927 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z989 84),Z4009,(R u84 Z989 84),(R u84 Z989 84)⟩,Z1582,(R u112 Z2369 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u64 Z3169 64),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1156 71),Z4095,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1777,Z2541⟩,⟨⟨Z559,Z3441,Z559,Z559⟩,(R Z1348 u155 155),(R u70 Z1938 70),(R u84 Z2688 84)⟩,⟨⟨(R Z761 u48 48),Z3935,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1477,(R Z2194 u171 171),Z2805⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z2953 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1019,Z4027,Z1019,Z1019⟩,Z1634,(R u112 Z2414 112)⟩,⟨⟨Z417,(R u64 Z3221 64),Z417,Z417⟩,⟨(R u57 Z1220 57),Z4112,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1823 u164 164),(R Z2589 u122 122)⟩,⟨⟨Z590,Z3670,Z590,Z590⟩,Z1381,(R u71 Z1991 71),Z2730⟩,⟨⟨(R u65 Z828 65),Z3955,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1500,Z2231,Z2836⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u64 Z3069 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1054 u69 69),Z4060,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1684 65),(R u112 Z2468 112)⟩,⟨⟨(R Z473 u106 106),(R u64 Z3271 64),(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u121 Z1261 121),Z4130,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1840,Z2639⟩,⟨⟨Z633,Z3898,Z633,Z633⟩,(R u84 Z1410 84),Z2043,Z2758⟩,⟨⟨Z880,Z3973,Z880,Z880⟩,Z1526,Z2269,Z2856⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u57 Z3117 57),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1102 70),Z4077,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1742,(R u57 Z2497 57)⟩,⟨⟨Z510,Z3352,Z510,Z510⟩,⟨Z1297,Z4154,Z1297,Z1297⟩,Z1884,Z2661⟩,⟨⟨(R u7 Z704 7),(R Z3917 u106 106),(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1452 u157 157),(R u121 Z2106 121),Z2785⟩,⟨⟨(R u84 Z933 84),Z3991,(R u84 Z933 84),(R u84 Z933 84)⟩,Z1562,Z2326,(R Z2907 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z2940 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z993 84),Z4013,(R u84 Z993 84),(R u84 Z993 84)⟩,Z1586,Z2393⟩,⟨⟨(R u1 Z379 1),(R Z3183 u190 190),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1184 u20 20),Z4099,(R Z1184 u20 20),(R Z1184 u20 20)⟩,Z1784,(R Z2562 u178 178)⟩,⟨⟨Z566,Z3488,Z566,Z566⟩,Z1359,(R u70 Z1946 70),(R u84 Z2692 84)⟩,⟨⟨(R u112 Z772 112),Z3941,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1481,Z2201,Z2811⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z3000 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1031,Z4031,Z1031,Z1031⟩,(R Z1638 u128 128),Z2419⟩,⟨⟨Z431,Z3252,Z431,Z431⟩,⟨(R u57 Z1229 57),(R Z4117 u106 106),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1827,Z2594⟩,⟨⟨(R Z602 u5 5),Z3749,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1388,(R u71 Z1999 71),Z2745⟩,⟨⟨(R u65 Z837 65),Z3959,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1511,Z2238,Z2840⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1065 6),Z4064,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1695,(R u112 Z2476 112)⟩,⟨⟨Z481,(R u64 Z3279 64),Z481,Z481⟩,⟨Z1272,Z4135,Z1272,Z1272⟩,Z1847,(R Z2644 u123 123)⟩,⟨⟨(R u70 Z667 70),Z3902,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1414,(R u112 Z2051 112),Z2762⟩,⟨⟨Z889,Z3977,Z889,Z889⟩,Z1533,Z2306,Z2862⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u57 Z3124 57),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1122 7),Z4081,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1746,(R u57 Z2505 57)⟩,⟨⟨Z519,Z3375,Z519,Z519⟩,⟨(R Z1317 u122 122),Z4158,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1895,Z2676⟩,⟨⟨(R u71 Z717 71),Z3921,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1456,Z2128,Z2790⟩,⟨⟨Z942,Z3995,Z942,Z942⟩,Z1566,Z2334,(R Z2911 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z2918 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z981 84),Z4002,(R u84 Z981 84),(R u84 Z981 84)⟩,Z1572,Z2348⟩,⟨⟨(R u71 Z313 71),(R u121 Z3142 121),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1144 71),Z4087,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1754,(R u121 Z2523 121)⟩,⟨⟨Z526,Z3386,Z526,Z526⟩,⟨Z1322,Z4163,Z1322,Z1322⟩,Z1905,Z2681⟩,⟨⟨(R u71 Z727 71),Z3928,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1462,(R Z2141 u170 170),Z2796⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u84 Z999 84),Z4019,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1615,Z2399⟩,⟨⟨(R u65 Z402 65),(R (R Z3205 u122 122) u128 128),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1198,Z4104,Z1198,Z1198⟩,Z1796,(R Z2567 u178 178)⟩,⟨⟨Z575,Z3505,Z575,Z575⟩,(R Z1372 u123 123),Z1952,Z2704⟩,⟨⟨(R u112 Z784 112),Z3948,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1487,(R Z2220 u123 123),Z2820⟩⟩,⟨⟨⟨(R Z164 u20 20),(R u57 Z3011 57),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1039,(R Z4052 u106 106),Z1039,Z1039⟩,(R u65 Z1670 65),Z2425⟩,⟨⟨Z448,(R (R Z3260 u123 123) u128 128),Z448,Z448⟩,⟨(R u121 Z1249 121),(R Z4122 u106 106),(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1832,(R Z2619 u179 179)⟩,⟨⟨Z619,Z3866,Z619,Z619⟩,(R u84 Z1403 84),Z2005,Z2751⟩,⟨⟨(R Z866 u20 20),Z3966,(R Z866 u20 20),(R Z866 u20 20)⟩,Z1517,(R u112 Z2256 112),Z2846⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3104 u122 122) u128 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1089 70),Z4070,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1707,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨Z496,Z3318,Z496,Z496⟩,⟨(R Z1290 u154 154),Z4147,(R Z1290 u154 154),(R Z1290 u154 154)⟩,Z1852,Z2649⟩,⟨⟨(R u70 Z676 70),Z3909,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u84 Z1419 84),(R u57 Z2070 57),Z2771⟩,⟨⟨(R Z919 u20 20),Z3984,(R Z919 u20 20),(R Z919 u20 20)⟩,Z1541,Z2315,Z2891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2922 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z985 84),Z4006,(R u84 Z985 84),(R u84 Z985 84)⟩,Z1578,(R u112 Z2359 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u121 Z3149 121),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1152 71),(R Z4091 u106 106),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1773,(R u121 Z2531 121)⟩,⟨⟨(R Z552 u140 140),Z3424,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨(R Z1345 u155 155),Z4167,(R Z1345 u155 155),(R Z1345 u155 155)⟩,(R u6 Z1918 6),Z2685⟩,⟨⟨Z735,Z3932,Z735,Z735⟩,Z1471,Z2179,Z2802⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z2950 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u84 Z1003 84),Z4023,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1625,(R u112 Z2411 112)⟩,⟨⟨(R u65 Z409 65),(R (R Z3210 u122 122) u128 128),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u84 Z1207 84),Z4109,(R u84 Z1207 84),(R u84 Z1207 84)⟩,Z1800,Z2583⟩,⟨⟨Z579,Z3613,Z579,Z579⟩,Z1376,(R u7 Z1976 7),(R Z2726 u181 181)⟩,⟨⟨(R u65 Z821 65),Z3952,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1493,Z2225,Z2833⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u57 Z3015 57),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1048,Z4057,Z1048,Z1048⟩,(R u65 Z1679 65),(R u112 Z2463 112)⟩,⟨⟨(R Z469 u106 106),(R u64 Z3266 64),(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u121 Z1257 121),Z4127,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1837,Z2627⟩,⟨⟨(R Z628 u69 69),Z3895,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1407,Z2038,Z2755⟩,⟨⟨(R u84 Z875 84),Z3970,(R u84 Z875 84),(R u84 Z875 84)⟩,Z1522,(R u112 Z2266 112),Z2853⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u57 Z3111 57),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1097 70),Z4074,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1725,(R u57 Z2490 57)⟩,⟨⟨Z504,Z3325,Z504,Z504⟩,⟨(R Z1294 u154 154),Z4151,(R Z1294 u154 154),(R Z1294 u154 154)⟩,Z1879,Z2655⟩,⟨⟨(R u7 Z691 7),Z3914,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1428,(R u57 Z2078 57),Z2782⟩,⟨⟨(R u84 Z928 84),Z3988,(R u84 Z928 84),(R u84 Z928 84)⟩,Z1549,Z2323,Z2901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z2928 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z990 84),Z4010,(R u84 Z990 84),(R u84 Z990 84)⟩,Z1583,(R u112 Z2371 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u64 Z3172 64),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1158,Z4096,Z1158,Z1158⟩,Z1778,Z2553⟩,⟨⟨Z560,Z3469,Z560,Z560⟩,Z1349,(R u70 Z1940 70),(R u84 Z2689 84)⟩,⟨⟨(R Z763 u48 48),Z3936,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1478,(R Z2195 u171 171),Z2806⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z2954 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1022,Z4028,Z1022,Z1022⟩,(R Z1635 u128 128),(R u112 Z2415 112)⟩,⟨⟨Z421,Z3231,Z421,Z421⟩,⟨(R u57 Z1223 57),(R Z4113 u106 106),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1824 u164 164),(R Z2591 u122 122)⟩,⟨⟨Z592,Z3689,Z592,Z592⟩,Z1382,(R u71 Z1993 71),Z2736⟩,⟨⟨(R u65 Z830 65),Z3956,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1508,Z2232,Z2837⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u64 Z3070 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1055 u69 69),Z4061,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1685 65),(R u112 Z2470 112)⟩,⟨⟨Z474,(R u64 Z3273 64),Z474,Z474⟩,⟨Z1263,Z4131,Z1263,Z1263⟩,Z1841,(R Z2641 u123 123)⟩,⟨⟨(R u6 Z651 6),Z3899,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1411,(R u112 Z2045 112),Z2759⟩,⟨⟨(R u84 Z882 84),Z3974,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1528,(R Z2273 u106 106),Z2857⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u57 Z3118 57),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1103 70),Z4078,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1743 u106 106),(R u57 Z2499 57)⟩,⟨⟨Z512,Z3353,Z512,Z512⟩,⟨Z1306,Z4155,Z1306,Z1306⟩,Z1886,Z2664⟩,⟨⟨(R u7 Z706 7),(R Z3918 u106 106),(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1453 u157 157),(R u121 Z2107 121),Z2786⟩,⟨⟨Z935,Z3992,Z935,Z935⟩,Z1563,Z2327,Z2908⟩⟩⟩,⟨⟨⟨⟨Z35,(R u121 Z2941 121),Z35,Z35⟩,⟨(R u84 Z994 84),Z4014,(R u84 Z994 84),(R u84 Z994 84)⟩,Z1587,Z2394⟩,⟨⟨(R u1 Z382 1),Z3192,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1191,Z4100,Z1191,Z1191⟩,Z1786,(R Z2563 u178 178)⟩,⟨⟨Z568,Z3489,Z568,Z568⟩,Z1360,(R u70 Z1947 70),(R u84 Z2693 84)⟩,⟨⟨(R u112 Z775 112),Z3942,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1482,Z2209,Z2813⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z3001 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1032,Z4048,Z1032,Z1032⟩,(R Z1639 u128 128),Z2420⟩,⟨⟨Z434,Z3253,Z434,Z434⟩,⟨(R u57 Z1231 57),(R Z4118 u106 106),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1828,Z2604⟩,⟨⟨Z610,Z3756,Z610,Z610⟩,Z1391,(R u71 Z2000 71),Z2747⟩,⟨⟨Z840,Z3960,Z840,Z840⟩,Z1512,Z2239,Z2841⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1067 6),Z4065,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1696,(R u112 Z2479 112)⟩,⟨⟨Z484,(R u64 Z3282 64),Z484,Z484⟩,⟨Z1274,Z4136,Z1274,Z1274⟩,Z1848,(R Z2645 u123 123)⟩,⟨⟨(R u70 Z668 70),Z3903,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u84 Z1415 84),(R u112 Z2054 112),Z2764⟩,⟨⟨Z896,Z3978,Z896,Z896⟩,Z1534,Z2307,(R Z2882 u184 184)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u121 Z3132 121),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1124 7),Z4083,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1748,(R u57 Z2506 57)⟩,⟨⟨Z521,Z3380,Z521,Z521⟩,⟨(R Z1318 u122 122),Z4159,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R Z1900 u69 69),(R u84 Z2677 84)⟩,⟨⟨(R u71 Z720 71),Z3922,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1457,Z2132,Z2791⟩,⟨⟨Z950,Z3996,Z950,Z950⟩,Z1567,Z2335,(R u57 Z2914 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2919 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u84 Z982 84),Z4003,(R u84 Z982 84),(R u84 Z982 84)⟩,Z1573,(R Z2353 u48 48)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u121 Z3143 121),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1146 71),Z4088,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1760,(R u121 Z2525 121)⟩,⟨⟨Z527,Z3390,Z527,Z527⟩,⟨Z1330,Z4164,Z1330,Z1330⟩,(R u6 Z1912 6),(R u84 Z2682 84)⟩,⟨⟨(R u71 Z729 71),Z3929,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1465,(R Z2142 u170 170),Z2797⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z2947 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u84 Z1000 84),Z4020,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1616,Z2401⟩,⟨⟨(R u65 Z403 65),(R (R Z3206 u122 122) u128 128),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u84 Z1200 84),Z4106,(R u84 Z1200 84),(R u84 Z1200 84)⟩,Z1797,Z2568⟩,⟨⟨Z576,Z3519,Z576,Z576⟩,(R Z1373 u123 123),Z1958,Z2707⟩,⟨⟨Z786,Z3949,Z786,Z786⟩,Z1488,(R Z2221 u123 123),Z2821⟩⟩,⟨⟨⟨(R u84 Z187 84),(R u57 Z3012 57),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1041,Z4053,Z1041,Z1041⟩,(R u65 Z1673 65),Z2427⟩,⟨⟨Z450,(R (R Z3262 u123 123) u128 128),Z450,Z450⟩,⟨(R u121 Z1251 121),Z4123,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1833,(R Z2620 u179 179)⟩,⟨⟨Z622,Z3868,Z622,Z622⟩,Z1404,Z2011,Z2752⟩,⟨⟨(R Z868 u20 20),Z3967,(R Z868 u20 20),(R Z868 u20 20)⟩,Z1518,Z2257,Z2847⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3105,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1091 70),Z4071,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1710,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨Z500,Z3319,Z500,Z500⟩,⟨(R Z1291 u154 154),Z4148,(R Z1291 u154 154),(R Z1291 u154 154)⟩,Z1860,Z2650⟩,⟨⟨(R u70 Z677 70),Z3910,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1420,(R u57 Z2072 57),Z2779⟩,⟨⟨(R Z921 u20 20),Z3985,(R Z921 u20 20),(R Z921 u20 20)⟩,Z1545,Z2317,Z2892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z2923 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z986 84),Z4007,(R u84 Z986 84),(R u84 Z986 84)⟩,Z1579,Z2363⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u121 Z3150 121),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1153 71),Z4092,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1774,(R u121 Z2532 121)⟩,⟨⟨(R Z553 u140 140),Z3425,(R Z553 u140 140),(R Z553 u140 140)⟩,(R Z1346 u155 155),(R u6 Z1924 6),(R u84 Z2686 84)⟩,⟨⟨Z739,Z3933,Z739,Z739⟩,Z1475,(R Z2191 u171 171),Z2803⟩⟩,⟨⟨⟨Z88,(R u57 Z2951 57),Z88,Z88⟩,⟨Z1004,Z4025,Z1004,Z1004⟩,Z1627,(R u112 Z2412 112)⟩,⟨⟨(R u65 Z411 65),Z3211,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1213,Z4110,Z1213,Z1213⟩,(R Z1820 u164 164),Z2586⟩,⟨⟨Z580,Z3645,Z580,Z580⟩,Z1378,(R u7 Z1978 7),Z2728⟩,⟨⟨(R u65 Z824 65),Z3953,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1494,Z2226,Z2834⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3052,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1051 u69 69),Z4058,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1681 65),(R u112 Z2465 112)⟩,⟨⟨(R Z471 u106 106),(R u64 Z3268 64),(R Z471 u106 106),(R Z471 u106 106)⟩,⟨(R u121 Z1258 121),Z4128,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1838,Z2630⟩,⟨⟨(R Z630 u69 69),Z3896,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1408,(R u112 Z2039 112),Z2756⟩,⟨⟨Z876,Z3971,Z876,Z876⟩,Z1523,(R u112 Z2267 112),Z2854⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u57 Z3112 57),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1099 70),Z4075,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1731,(R u57 Z2493 57)⟩,⟨⟨Z506,Z3328,Z506,Z506⟩,⟨(R Z1295 u154 154),Z4152,(R Z1295 u154 154),(R Z1295 u154 154)⟩,Z1880,Z2658⟩,⟨⟨(R u7 Z697 7),Z3915,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1450 u157 157),(R u121 Z2102 121),Z2783⟩,⟨⟨(R u84 Z929 84),Z3989,(R u84 Z929 84),(R u84 Z929 84)⟩,Z1550,Z2324,Z2904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R u57 Z2929 57) u185 185),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z991 84),Z4011,(R u84 Z991 84),(R u84 Z991 84)⟩,Z1584,(R Z2380 u106 106)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u64 Z3173 64),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1163,Z4097,Z1163,Z1163⟩,Z1780,Z2557⟩,⟨⟨Z563,Z3470,Z563,Z563⟩,Z1353,(R u70 Z1941 70),Z2690⟩,⟨⟨(R u112 Z769 112),Z3937,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1479,(R Z2196 u171 171),Z2807⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z2955 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1025 u5 5),Z4029,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1636 u128 128),(R u112 Z2416 112)⟩,⟨⟨Z425,(R Z3237 u191 191),Z425,Z425⟩,⟨(R u57 Z1225 57),(R Z4114 u106 106),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1825 u164 164),(R Z2592 u122 122)⟩,⟨⟨Z596,Z3690,Z596,Z596⟩,Z1385,(R u71 Z1994 71),Z2738⟩,⟨⟨(R u65 Z832 65),(R Z3957 u106 106),(R u65 Z832 65),(R u65 Z832 65)⟩,Z1509,Z2233,Z2838⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3076 u188 188),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1056 u69 69),Z4062,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1687,(R u112 Z2472 112)⟩,⟨⟨Z477,(R u64 Z3275 64),Z477,Z477⟩,⟨Z1269,Z4133,Z1269,Z1269⟩,Z1842,(R Z2642 u123 123)⟩,⟨⟨(R u70 Z661 70),Z3900,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u84 Z1412 84),(R u112 Z2048 112),Z2760⟩,⟨⟨(R u84 Z884 84),Z3975,(R u84 Z884 84),(R u84 Z884 84)⟩,Z1531,Z2276,Z2858⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u57 Z3122 57),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1105,(R Z4079 u106 106),Z1105,Z1105⟩,(R Z1744 u106 106),(R u57 Z2502 57)⟩,⟨⟨Z513,Z3372,Z513,Z513⟩,⟨Z1309,Z4156,Z1309,Z1309⟩,Z1889,Z2674⟩,⟨⟨(R Z709 u143 143),Z3919,(R Z709 u143 143),(R Z709 u143 143)⟩,(R Z1454 u157 157),(R u121 Z2109 121),Z2787⟩,⟨⟨Z937,(R Z3993 u106 106),Z937,Z937⟩,Z1564,Z2328,(R Z2909 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u121 Z2942 121),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u84 Z995 84),Z4016,(R u84 Z995 84),(R u84 Z995 84)⟩,(R u64 Z1591 64),Z2395⟩,⟨⟨(R Z391 u137 137),Z3193,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1193,Z4101,Z1193,Z1193⟩,Z1789,(R Z2564 u178 178)⟩,⟨⟨Z570,Z3491,Z570,Z570⟩,Z1365,(R u70 Z1949 70),Z2694⟩,⟨⟨Z777,Z3943,Z777,Z777⟩,Z1483,Z2214,Z2817⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z3002 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1034,Z4049,Z1034,Z1034⟩,Z1640,Z2421⟩,⟨⟨Z437,Z3257,Z437,Z437⟩,⟨(R u57 Z1234 57),(R Z4119 u106 106),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1829,(R Z2615 u179 179)⟩,⟨⟨Z613,Z3817,Z613,Z613⟩,Z1394,(R u71 Z2002 71),Z2748⟩,⟨⟨Z845,Z3961,Z845,Z845⟩,Z1513,Z2243,Z2843⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1076 6),(R Z4066 u106 106),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1701,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨Z490,(R u64 (R Z3288 u48 48) 64),Z490,Z490⟩,⟨Z1275,Z4137,Z1275,Z1275⟩,Z1849,(R Z2646 u123 123)⟩,⟨⟨(R u70 Z670 70),Z3904,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u84 Z1416 84),Z2060,Z2765⟩,⟨⟨Z898,Z3979,Z898,Z898⟩,Z1535,Z2309,Z2886⟩⟩,⟨⟨⟨(R u71 Z310 71),(R u121 Z3136 121),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1129 7),Z4084,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1749,(R u121 Z2516 121)⟩,⟨⟨Z522,Z3382,Z522,Z522⟩,⟨(R Z1319 u122 122),Z4160,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R Z1901 u69 69),Z2678⟩,⟨⟨(R u71 Z721 71),Z3925,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1458,(R Z2138 u170 170),Z2792⟩,⟨⟨(R u84 Z978 84),Z3997,(R u84 Z978 84),(R u84 Z978 84)⟩,Z1569,Z2336,(R u57 Z2915 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2920 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z983 84),Z4004,(R u84 Z983 84),(R u84 Z983 84)⟩,Z1575,(R u112 Z2357 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u121 Z3144 121),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1148 71),Z4089,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1763,(R u121 Z2528 121)⟩,⟨⟨(R Z549 u140 140),Z3415,(R Z549 u140 140),(R Z549 u140 140)⟩,⟨Z1336,Z4165,Z1336,Z1336⟩,(R u6 Z1914 6),(R u84 Z2683 84)⟩,⟨⟨(R u71 Z730 71),Z3930,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1466,(R Z2143 u170 170),Z2800⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z2948 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z1001 84),(R Z4021 u106 106),(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1619,(R u112 Z2409 112)⟩,⟨⟨(R u65 Z405 65),(R (R Z3207 u122 122) u128 128),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u84 Z1202 84),Z4107,(R u84 Z1202 84),(R u84 Z1202 84)⟩,Z1798,Z2570⟩,⟨⟨Z577,Z3551,Z577,Z577⟩,(R Z1374 u123 123),(R u7 Z1965 7),(R Z2721 u181 181)⟩,⟨⟨(R u1 Z795 1),Z3950,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1490,(R Z2222 u123 123),Z2823⟩⟩,⟨⟨⟨Z189,(R u57 Z3013 57),Z189,Z189⟩,⟨Z1043,Z4054,Z1043,Z1043⟩,(R u65 Z1675 65),Z2434⟩,⟨⟨Z453,(R Z3263 u123 123),Z453,Z453⟩,⟨(R u121 Z1252 121),Z4125,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1834,Z2623⟩,⟨⟨Z625,Z3887,Z625,Z625⟩,Z1405,(R Z2033 u48 48),Z2753⟩,⟨⟨(R u84 Z872 84),Z3968,(R u84 Z872 84),(R u84 Z872 84)⟩,Z1519,Z2258,Z2849⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z3106 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1093 70),Z4072,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1720,(R (R u112 Z2487 112) u128 128)⟩,⟨⟨Z501,Z3320,Z501,Z501⟩,⟨(R Z1292 u154 154),Z4149,(R Z1292 u154 154),(R Z1292 u154 154)⟩,Z1866,Z2652⟩,⟨⟨(R u70 Z679 70),Z3912,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u84 Z1421 84),(R u57 Z2074 57),Z2780⟩,⟨⟨(R u84 Z925 84),Z3986,(R u84 Z925 84),(R u84 Z925 84)⟩,Z1546,Z2318,Z2895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2926 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z988 84),Z4008,(R u84 Z988 84),(R u84 Z988 84)⟩,Z1581,Z2365⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3158,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1155 71),Z4093,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1775,Z2537⟩,⟨⟨Z554,Z3427,Z554,Z554⟩,(R Z1347 u155 155),(R u70 Z1935 70),Z2687⟩,⟨⟨Z745,Z3934,Z745,Z745⟩,Z1476,(R Z2193 u171 171),Z2804⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z2952 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1013,Z4026,Z1013,Z1013⟩,Z1630,(R u112 Z2413 112)⟩,⟨⟨(R u65 Z412 65),(R u64 Z3219 64),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1216,Z4111,Z1216,Z1216⟩,(R Z1821 u164 164),(R Z2588 u122 122)⟩,⟨⟨Z586,Z3661,Z586,Z586⟩,Z1379,(R u71 Z1988 71),Z2729⟩,⟨⟨(R u65 Z826 65),Z3954,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1499,Z2227,Z2835⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u64 Z3058 64),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z1053 u69 69),Z4059,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1682 65),(R u112 Z2466 112)⟩,⟨⟨(R Z472 u106 106),(R u64 Z3269 64),(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u121 Z1260 121),Z4129,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1839,Z2632⟩,⟨⟨(R Z631 u69 69),Z3897,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u84 Z1409 84),(R u112 Z2042 112),Z2757⟩,⟨⟨Z878,Z3972,Z878,Z878⟩,Z1525,(R u112 Z2268 112),Z2855⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u57 Z3116 57),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1100 70),Z4076,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1741 u106 106),(R u57 Z2496 57)⟩,⟨⟨Z507,Z3351,Z507,Z507⟩,⟨Z1296,Z4153,Z1296,Z1296⟩,Z1883,Z2659⟩,⟨⟨(R u7 Z703 7),Z3916,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1451 u157 157),(R u121 Z2104 121),Z2784⟩,⟨⟨(R u84 Z931 84),Z3990,(R u84 Z931 84),(R u84 Z931 84)⟩,Z1561,Z2325,(R Z2906 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u121 Z2939 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z992 84),Z4012,(R u84 Z992 84),(R u84 Z992 84)⟩,Z1585,Z2382⟩,⟨⟨(R u1 Z370 1),(R u64 Z3174 64),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1178,Z4098,Z1178,Z1178⟩,Z1783,Z2560⟩,⟨⟨Z564,Z3471,Z564,Z564⟩,Z1354,(R u70 Z1944 70),(R u84 Z2691 84)⟩,⟨⟨Z771,Z3938,Z771,Z771⟩,Z1480,Z2198,Z2808⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z2956 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1027 u5 5),Z4030,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1637 u128 128),(R u112 Z2418 112)⟩,⟨⟨Z428,Z3251,Z428,Z428⟩,⟨(R u57 Z1226 57),(R Z4116 u106 106),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1826,(R Z2593 u122 122)⟩,⟨⟨Z599,Z3696,Z599,Z599⟩,Z1387,(R u71 Z1997 71),Z2742⟩,⟨⟨(R u65 Z835 65),(R Z3958 u106 106),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1510,Z2237,Z2839⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3098,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1057,Z4063,Z1057,Z1057⟩,Z1693,(R u112 Z2474 112)⟩,⟨⟨Z478,(R u64 Z3277 64),Z478,Z478⟩,⟨Z1271,Z4134,Z1271,Z1271⟩,Z1846,Z2643⟩,⟨⟨(R u70 Z664 70),Z3901,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1413,Z2049,Z2761⟩,⟨⟨(R u84 Z886 84),Z3976,(R u84 Z886 84),(R u84 Z886 84)⟩,Z1532,Z2304,Z2859⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u57 Z3123 57),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1110,Z4080,Z1110,Z1110⟩,(R Z1745 u106 106),(R u57 Z2503 57)⟩,⟨⟨Z516,Z3373,Z516,Z516⟩,⟨Z1312,Z4157,Z1312,Z1312⟩,Z1892,Z2675⟩,⟨⟨(R u71 Z714 71),Z3920,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1455,(R Z2112 u106 106),Z2788⟩,⟨⟨Z939,(R Z3994 u106 106),Z939,Z939⟩,Z1565,Z2329,(R Z2910 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u121 Z2943 121),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u84 Z996 84),Z4017,(R u84 Z996 84),(R u84 Z996 84)⟩,(R Z1608 u160 160),Z2396⟩,⟨⟨(R u65 Z396 65),Z3194,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u84 Z1194 84),(R Z4102 u106 106),(R u84 Z1194 84),(R u84 Z1194 84)⟩,Z1794,(R Z2565 u178 178)⟩,⟨⟨Z572,Z3498,Z572,Z572⟩,(R Z1370 u123 123),(R u70 Z1950 70),Z2700⟩,⟨⟨(R u112 Z778 112),Z3944,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1484,(R Z2217 u123 123),Z2818⟩⟩,⟨⟨⟨Z141,(R u57 Z3003 57),Z141,Z141⟩,⟨Z1035,Z4050,Z1035,Z1035⟩,(R u1 Z1644 1),Z2422⟩,⟨⟨Z440,(R (R Z3258 u123 123) u128 128),Z440,Z440⟩,⟨(R u57 Z1235 57),(R Z4120 u106 106),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1830,(R Z2616 u179 179)⟩,⟨⟨Z616,Z3823,Z616,Z616⟩,(R Z1400 u20 20),(R u71 Z2003 71),Z2749⟩,⟨⟨Z854,Z3962,Z854,Z854⟩,Z1514,(R u112 Z2254 112),Z2844⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3102 u122 122) u123 123),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1077 6),Z4067,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1704,(R u112 Z2483 112)⟩,⟨⟨Z493,(R u64 (R Z3290 u48 48) 64),Z493,Z493⟩,⟨Z1277,Z4138,Z1277,Z1277⟩,Z1850,Z2647⟩,⟨⟨(R u70 Z673 70),Z3907,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1417,Z2064,Z2766⟩,⟨⟨Z913,Z3980,Z913,Z913⟩,Z1537,Z2311,Z2888⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u121 Z3137 121),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1139 71),Z4085,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1751,(R u121 Z2519 121)⟩,⟨⟨Z524,Z3384,Z524,Z524⟩,⟨(R Z1320 u122 122),Z4161,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R Z1902 u69 69),Z2679⟩,⟨⟨(R u71 Z723 71),Z3926,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1459,(R Z2139 u170 170),Z2793⟩,⟨⟨(R u84 Z979 84),Z3998,(R u84 Z979 84),(R u84 Z979 84)⟩,Z1570,Z2339,(R u57 Z2916 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478987 ok2478987)
