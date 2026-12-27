import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2444596 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 132506789388489) (lf 155653) (lf 155653)) (node (lf 53328528777241) (lf 3178821) (lf 53328528777241) (lf 53328528777241)) (node (lf 101716973658265) (lf 15302606938) (lf 101716973658265) (lf 101716973658265)) (lf 132506252353743)) (node (node (lf 385041) (lf 62129856929839) (lf 385041) (lf 385041)) (node (lf 127005338443943) (lf 14228168788) (lf 127005338443943) (lf 127005338443943)) (lf 69823216705583) (lf 136903762043033)) (node (node (lf 7822230220957885309060) (lf 811059) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1053944579064422562) (lf 12214255633) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56630687899719) (lf 139103322218701)) (node (node (lf 10404224882845128286226) (lf 3219847) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3557187619) (lf 123157382692916) (lf 3557187619) (lf 3557187619)) (lf 129206509461699) (lf 123709890961569))) (node (node (node (lf 1597603) (lf 59930565173291) (lf 1597603) (lf 1597603)) (node (lf 6644080675) (lf 3178833) (lf 6644080675) (lf 6644080675)) (node (lf 105016045559979) (lf 16107995248) (lf 105016045559979) (lf 105016045559979)) (lf 6107586627)) (node (node (lf 927837191354318982) (lf 110621361574202983892762670) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 57727649128485) (lf 16644087928) (lf 57727649128485) (lf 57727649128485)) (lf 1144019320927797406) (lf 51133398278171)) (node (node (lf 118207768879251) (lf 2040025) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879686309) (lf 15435874321) (lf 11879686309) (lf 11879686309)) (lf 127008023109831) (lf 69825498701903)) (node (node (lf 1286173) (lf 3293453) (lf 1286173) (lf 1286173)) (node (lf 270245118056103956) (lf 128655075131446) (lf 270245118056103956) (lf 270245118056103956)) (lf 7315628109) (lf 128108474179749))) (node (node (node (lf 1122439) (lf 130857655943338) (lf 1122439) (lf 1122439)) (node (lf 10773132750418941878276) (lf 3195245) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 68723570860085) (lf 138555109113976) (lf 68723570860085) (lf 68723570860085)) (lf 14564368533)) (node (node (lf 3422740499) (lf 140203773452463) (lf 3422740499) (lf 3422740499)) (node (lf 97318121808009) (lf 12482723847) (lf 97318121808009) (lf 97318121808009)) (lf 6644359235) (lf 122060489179290)) (node (node (lf 18143619768329) (lf 16980353213) (lf 18143619768329) (lf 18143619768329)) (node (lf 7449468967) (lf 116558433779736) (lf 7449468967) (lf 7449468967)) (lf 119310502125765) (lf 123710025195679)) (node (node (lf 14832378013) (lf 3277079) (lf 14832378013) (lf 14832378013)) (node (lf 105015642742935) (lf 139650460008506) (lf 105015642742935) (lf 105015642742935)) (lf 6376005711) (lf 495452590436827174))) (node (node (node (lf 237573) (lf 130307900350669) (lf 237573) (lf 237573)) (node (lf 30239321546787) (lf 1187845) (lf 30239321546787) (lf 30239321546787)) (lf 851282596235411612) (lf 119311441649815)) (node (node (lf 46732801155093) (lf 508967238012370992) (lf 46732801155093) (lf 46732801155093)) (node (lf 58827831861283) (lf 15704342535) (lf 58827831861283) (lf 58827831861283)) (lf 125907571876035) (lf 68725718556749)) (node (node (lf 88520954912905) (lf 17114800369) (lf 88520954912905) (lf 88520954912905)) (node (lf 62125695688745) (lf 117659019165736) (lf 62125695688745) (lf 62125695688745)) (lf 8560262142083443769480) (lf 9371950412022486253726)) (node (node (lf 10805829787) (lf 3211559) (lf 10805829787) (lf 10805829787)) (node (lf 3825639465) (lf 126458065109076) (lf 3825639465) (lf 3825639465)) (lf 16040845519) (lf 66527500754985)))) (node (node (node (node (lf 286739) (lf 136905372803273) (lf 286739) (lf 286739)) (node (lf 88521357631641) (lf 3342661) (lf 88521357631641) (lf 88521357631641)) (node (lf 1116994424628641944) (lf 136354072559706) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 132506252353737)) (node (node (lf 647199) (lf 69826572574799) (lf 647199) (lf 647199)) (node (lf 127005875298467) (lf 14630821978) (lf 127005875298467) (lf 127005875298467)) (lf 96114251522628260181950494) (lf 119311307448473)) (node (node (lf 30238650343447) (lf 2040037) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094009387) (lf 13422362641) (lf 4094009387) (lf 4094009387)) (lf 98530627489893313900199942) (lf 9298167940976811344028)) (node (node (lf 102815008792731) (lf 3293443) (lf 102815008792731) (lf 102815008792731)) (node (lf 3691405331) (lf 131953475846196) (lf 3691405331) (lf 3691405331)) (lf 1053955576194228418) (lf 15101272225))) (node (node (node (lf 172037) (lf 495455339820105770) (lf 172037) (lf 172037)) (node (lf 6644129827) (lf 3178845) (lf 6644129827) (lf 6644129827)) (node (lf 104466222637226) (lf 128658296356966) (lf 104466222637226) (lf 104466222637226)) (lf 51132995625029)) (node (node (lf 401425) (lf 132507192090799) (lf 401425) (lf 401425)) (node (lf 3837174995301750325256) (lf 17046741118) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 4228259873) (lf 423388948615217178)) (node (node (lf 100615985488019) (lf 16711884985) (lf 100615985488019) (lf 100615985488019)) (node (lf 15906218149) (lf 16107044881) (lf 15906218149) (lf 15906218149)) (lf 8486466157489772093574) (lf 52232909938719)) (node (node (lf 2214830101) (lf 3244303) (lf 2214830101) (lf 2214830101)) (node (lf 846777897163456660) (lf 139650191573046) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832738507) (lf 15369543845))) (node (node (node (lf 1122313) (lf 62129722712109) (lf 1122313) (lf 1122313)) (node (lf 99517413499043) (lf 3211631) (lf 99517413499043) (lf 99517413499043)) (lf 4094074909) (lf 14295802005)) (node (node (lf 3025491222364862709779) (lf 9372026984762365821102) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 128105521225897) (lf 14227767303) (lf 128105521225897) (lf 128105521225897)) (lf 13624713411) (lf 68725987057755)) (node (node (lf 252215324504653832) (lf 8523726942) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 11879702695) (lf 15302066200) (lf 11879702695) (lf 11879702695)) (lf 128107132035271) (lf 140202833862863)) (node (node (lf 8117414157133615939732) (lf 3244315) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 855785096552431766) (lf 123158724870216) (lf 855785096552431766) (lf 855785096552431766)) (lf 6375989319) (lf 131407143297191))) (node (node (node (lf 9887797121271134814212) (lf 132507057823949) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 56628540153895) (lf 10201636888) (lf 56628540153895) (lf 56628540153895)) (lf 1135011022027194524) (lf 118761685827734)) (node (node (lf 83418980840616371454885892) (lf 16175194345) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 129204361732267) (lf 16643981319) (lf 129204361732267) (lf 129204361732267)) (lf 125907840344261) (lf 123709890978005)) (node (node (lf 6789122479188201341064) (lf 16980582625) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 7583703085) (lf 126455112319016) (lf 7583703085) (lf 7583703085)) (lf 58829979623499) (lf 53332689952801)) (node (node (lf 10671579287) (lf 3195179) (lf 10671579287) (lf 10671579287)) (node (lf 66524279119913) (lf 138552693194836) (lf 66524279119913) (lf 66524279119913)) (lf 53331750412361) (lf 62129453998121)))) (node (node (node (node (lf 1204357) (lf 9150666052579048063144) (lf 1204357) (lf 1204357)) (node (lf 725166411895472272) (lf 3260743) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 33539064487979) (lf 126458870415456) (lf 33539064487979) (lf 33539064487979)) (lf 8855446076609906933904)) (node (node (lf 1433745) (lf 61030076833839) (lf 1433745) (lf 1433745)) (node (lf 8486322021408760414342) (lf 1867909) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 140200551866543) (lf 9150593986187843240136)) (node (node (lf 47830836371475) (lf 2072789) (lf 47830836371475) (lf 47830836371475)) (node (lf 7315267629) (lf 14362001425) (lf 7315267629) (lf 7315267629)) (lf 118210990497987) (lf 1826911)) (node (node (lf 120409073885339) (lf 3211529) (lf 120409073885339) (lf 120409073885339)) (node (lf 1482805) (lf 102266795671606) (lf 1482805) (lf 1482805)) (lf 5167996997) (lf 6913024035))) (node (node (node (lf 1220741) (lf 495454789460115498) (lf 1220741) (lf 1220741)) (node (lf 11476983971) (lf 3162463) (lf 11476983971) (lf 11476983971)) (node (lf 104466155389082) (lf 139653412798566) (lf 104466155389082) (lf 104466155389082)) (lf 50583239802948)) (node (node (lf 1450129) (lf 140203907735759) (lf 1450129) (lf 1450129)) (node (lf 92919941079177) (lf 10200743943) (lf 92919941079177) (lf 92919941079177)) (lf 34088887386144) (lf 122610379350171)) (node (node (lf 6715326495144419672198) (lf 8389492796) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3288719403) (lf 16912449553) (lf 3288719403) (lf 3288719403)) (lf 40136939708425) (lf 69825364418591)) (node (node (lf 6241361941) (lf 3178773) (lf 6241361941) (lf 6241361941)) (node (lf 279253966913945638) (lf 119859250413626) (lf 279253966913945638) (lf 279253966913945638)) (lf 15906513101) (lf 61029808365639))) (node (node (node (lf 79791760605864921497911300) (lf 68727060930605) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 125906229469349) (lf 3252619) (lf 125906229469349) (lf 125906229469349)) (lf 68723570810925) (lf 47834326425623)) (node (node (lf 84672462880915) (lf 62129856946281) (lf 84672462880915) (lf 84672462880915)) (node (lf 8560081976655523119240) (lf 14630469639) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 42336097181763) (lf 51133398294557)) (node (node (lf 84122774184073) (lf 17114718431) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819226795) (lf 136349643374616) (lf 12819226795) (lf 12819226795)) (lf 128107132035269) (lf 122610245099679)) (node (node (lf 4228128799) (lf 3244321) (lf 4228128799) (lf 4228128799)) (node (lf 31339772813353) (lf 131954818023496) (lf 31339772813353) (lf 31339772813353)) (lf 14027448519) (lf 127558852591782))) (node (node (node (lf 1286277) (lf 8855504637150434525356) (lf 1286277) (lf 1286277)) (node (lf 56628540203047) (lf 12080685108) (lf 56628540203047) (lf 56628540203047)) (lf 4228341791) (lf 119311441764553)) (node (node (lf 99516339626131) (lf 16175177937) (lf 99516339626131) (lf 99516339626131)) (node (lf 102816082649251) (lf 17046683655) (lf 102816082649251) (lf 102816082649251)) (lf 8412670170696942895236) (lf 121510733455565)) (node (node (lf 7969822190145161576584) (lf 139654890193136) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 132503030849709) (lf 138549740404776) (lf 132503030849709) (lf 132503030849709)) (lf 12175328513094859710530) (lf 53332622835744)) (node (node (lf 14966579351) (lf 3178801) (lf 14966579351) (lf 14966579351)) (node (lf 8120639513) (lf 15302574166) (lf 8120639513) (lf 8120639513)) (lf 62127843418185) (lf 128108608659657)))) (node (node (node (node (lf 1335431) (lf 1925227) (lf 1335431) (lf 1335431)) (node (lf 1335331) (lf 3195211) (lf 1335331) (lf 1335331)) (node (lf 279256166205636650) (lf 138553498501216) (lf 279256166205636650) (lf 279256166205636650)) (lf 5704933395)) (node (node (lf 1695879) (lf 69826438291503) (lf 1695879) (lf 1695879)) (node (lf 26940786663461) (lf 15704563818) (lf 26940786663461) (lf 26940786663461)) (lf 860289795624386718) (lf 9150593986187708924056)) (node (node (lf 84023517438318590189256710) (lf 1745077) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11879686315) (lf 15033171985) (lf 11879686315) (lf 11879686315)) (lf 127008023060679) (lf 53332690034719)) (node (node (lf 120409073868947) (lf 3178765) (lf 120409073868947) (lf 120409073868947)) (node (lf 33538661720085) (lf 119858981978166) (lf 33538661720085) (lf 33538661720085)) (lf 6241787981) (lf 15906709733))) (node (node (node (lf 73735) (lf 130857723322570) (lf 73735) (lf 73735)) (node (lf 29140078338083) (lf 3318163) (lf 29140078338083) (lf 29140078338083)) (node (lf 4094124061) (lf 139653681234026) (lf 4094124061) (lf 4094124061)) (lf 50583239688212)) (node (node (lf 1812111379) (lf 131407411994799) (lf 1812111379) (lf 1812111379)) (node (lf 128104984289447) (lf 12080021511) (lf 128104984289447) (lf 128104984289447)) (lf 4765294659) (lf 999920078253801626)) (node (node (lf 7896026205551422750854) (lf 2072813) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3154468903) (lf 92369177608216) (lf 3154468903) (lf 3154468903)) (lf 468414498119122952) (lf 105785658223678075989245982)) (node (node (lf 12684861595) (lf 3326229) (lf 12684861595) (lf 12684861595)) (node (lf 279253416822489110) (lf 128655343566906) (lf 279253416822489110) (lf 279253416822489110)) (lf 8707854109071898132676) (lf 495453140528414790))) (node (node (node (lf 7379454313395251101828) (lf 139104396091627) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8412526040113556504708) (lf 1105925) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 103916399665309) (lf 47834259308566)) (node (node (lf 46731190509587) (lf 62129722695729) (lf 46731190509587) (lf 46731190509587)) (node (lf 1400875) (lf 1867783) (lf 1400875) (lf 1400875)) (lf 11953832472922519257092) (lf 68725987057749)) (node (node (lf 119307817394327) (lf 140203706269886) (lf 119307817394327) (lf 119307817394327)) (node (lf 16040583343) (lf 100066832859176) (lf 16040583343) (lf 16040583343)) (lf 8560262142083443769540) (lf 140202699579551)) (node (node (lf 6375596059) (lf 3195173) (lf 6375596059) (lf 6375596059)) (node (lf 3825655833) (lf 117661971955796) (lf 3825655833) (lf 3825655833)) (lf 14966972619) (lf 66528037642343))) (node (node (node (lf 1679517) (lf 1957999) (lf 1679517) (lf 1679517)) (node (lf 96218610196643) (lf 12483338298) (lf 96218610196643) (lf 96218610196643)) (lf 8523341879) (lf 136904298930391)) (node (node (lf 117110136348821) (lf 132506789224625) (lf 117110136348821) (lf 117110136348821)) (node (lf 837765199746654370) (lf 11274616849) (lf 837765199746654370) (lf 837765199746654370)) (lf 47833655337027) (lf 139103053766813)) (node (node (lf 32437673615379) (lf 138555110064352) (lf 32437673615379) (lf 32437673615379)) (node (lf 1080961229026328720) (lf 109963242962996) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 120410282221763) (lf 15101321433)) (node (node (lf 2214846489) (lf 3277117) (lf 2214846489) (lf 2214846489)) (node (lf 136901614297269) (lf 136353804124246) (lf 136901614297269) (lf 136901614297269)) (lf 101553901283135817486237712) (lf 132506789404841))))) (node (node (node (node (node (lf 286725) (lf 132506789388457) (lf 286725) (lf 286725)) (node (lf 6509830173) (lf 3195205) (lf 6509830173) (lf 6509830173)) (node (lf 136901614182553) (lf 126458467762266) (lf 136901614182553) (lf 136901614182553)) (lf 123709085556937)) (node (node (lf 647185) (lf 69826572574823) (lf 647185) (lf 647185)) (node (lf 127005875314855) (lf 14362001413) (lf 127005875314855) (lf 127005875314855)) (lf 69823216705567) (lf 123709622493385)) (node (node (lf 1237015) (lf 679987) (lf 1237015) (lf 1237015)) (node (lf 1417261) (lf 12215001142) (lf 1417261) (lf 1417261)) (lf 47834057990211) (lf 139103322218653)) (node (node (lf 10404368998033204142098) (lf 3227907) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3557187603) (lf 15302295604) (lf 3557187603) (lf 3557187603)) (lf 129207314800843) (lf 15101305041))) (node (node (node (lf 873787397950718084) (lf 61030076801099) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2886000675) (lf 3211601) (lf 2886000675) (lf 2886000675)) (node (lf 105016045559963) (lf 16644866168) (lf 105016045559963) (lf 105016045559963)) (lf 6107586579)) (node (node (lf 1187857) (lf 132507192090855) (lf 1187857) (lf 1187857)) (node (lf 2066251531580122365960) (lf 16912449541) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 4228358193) (lf 52232909905947)) (node (node (lf 100615985504407) (lf 16712016089) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685025453) (lf 15436226662) (lf 12685025453) (lf 12685025453)) (lf 7896134315035445444742) (lf 69825498701855)) (node (node (lf 2214830107) (lf 3326221) (lf 2214830107) (lf 2214830107)) (node (lf 270246767524872212) (lf 131953610063926) (lf 270246767524872212) (lf 270246767524872212)) (lf 3984911095072614334532) (lf 15906676933))) (node (node (node (lf 1237127) (lf 1941613) (lf 1237127) (lf 1237127)) (node (lf 95119098552483) (lf 3309933) (lf 95119098552483) (lf 95119098552483)) (node (lf 68723570860077) (lf 139654620758136) (lf 68723570860077) (lf 68723570860077)) (lf 14832804037)) (node (node (lf 5570224147) (lf 9372026984762366017742) (lf 5570224147) (lf 5570224147)) (node (lf 128105521160357) (lf 12483354682) (lf 128105521160357) (lf 128105521160357)) (lf 6644392003) (lf 1810525)) (node (node (lf 31337759301641) (lf 16980484317) (lf 31337759301641) (lf 31337759301641)) (node (lf 7449600047) (lf 117657945423896) (lf 7449600047) (lf 7449600047)) (lf 128106595147973) (lf 123710025162959)) (node (node (lf 12684861589) (lf 3326231) (lf 12684861589) (lf 12684861589)) (node (lf 104465954168998) (lf 116561655005256) (lf 104465954168998) (lf 104465954168998)) (lf 7449747535) (lf 131407277777095))) (node (node (node (lf 630789) (lf 130307900350637) (lf 630789) (lf 630789)) (node (lf 56627600613411) (lf 1089553) (lf 56627600613411) (lf 56627600613411)) (lf 1135011022429913260) (lf 122609976533143)) (node (node (lf 46732801187861) (lf 508966138500743216) (lf 46732801187861) (lf 46732801187861)) (node (lf 10994520702001000833058) (lf 15704580202) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 117111747289283) (lf 68725718556701)) (node (node (lf 119307817394325) (lf 17114800353) (lf 119307817394325) (lf 119307817394325)) (node (lf 7583703087) (lf 119858042454056) (lf 7583703087) (lf 7583703087)) (lf 8560262142083443753096) (lf 1843297)) (node (node (lf 10805829783) (lf 3227943) (lf 10805829783) (lf 10805829783)) (node (lf 3825639449) (lf 128657088397396) (lf 3825639449) (lf 3825639449)) (lf 8781650092566125297862) (lf 57731273269289)))) (node (node (node (node (lf 548883) (lf 132506789159081) (lf 548883) (lf 548883)) (node (lf 123705863954589) (lf 3162439) (lf 123705863954589) (lf 123705863954589)) (node (lf 1116994424494424216) (lf 138553095848026) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 8265082710607389065360)) (node (node (lf 647215) (lf 69826572574767) (lf 647215) (lf 647215)) (node (lf 127005875364007) (lf 15033171973) (lf 127005875364007) (lf 127005875364007)) (lf 105015911309487) (lf 123709622395033)) (node (node (lf 47830836387863) (lf 2040021) (lf 47830836387863) (lf 47830836387863)) (node (lf 7315234859) (lf 13422960712) (lf 7315234859) (lf 7315234859)) (lf 98531217785703672605851654) (lf 9298167940976811278492)) (node (node (lf 120407194837147) (lf 3326211) (lf 120407194837147) (lf 120407194837147)) (node (lf 3959840803) (lf 136351522422836) (lf 3959840803) (lf 3959840803)) (lf 1053962173398221003) (lf 8302034753247350751392))) (node (node (node (lf 303109) (lf 4058770143806306730026) (lf 303109) (lf 303109)) (node (lf 3615787041520735256611) (lf 3195229) (lf 3615787041520735256611) (lf 3615787041520735256611)) (node (lf 104466222637210) (lf 131956831289446) (lf 104466222637210) (lf 104466222637210)) (lf 51132995624981)) (node (node (lf 663569) (lf 140203907735783) (lf 663569) (lf 663569)) (node (lf 3837174995301750308872) (lf 1187847) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 4094042145) (lf 414381199000682522)) (node (node (lf 118208171532435) (lf 2072701) (lf 118208171532435) (lf 118208171532435)) (node (lf 15906349229) (lf 16107315312) (lf 15906349229) (lf 15906349229)) (lf 8486466157489704943750) (lf 69825364451407)) (node (node (lf 4093911069) (lf 3260687) (lf 4093911069) (lf 4093911069)) (node (lf 1499191) (lf 109963645616186) (lf 1499191) (lf 1499191)) (lf 15906480331) (lf 1062977070777794724))) (node (node (node (lf 40134926082057) (lf 68726792478797) (lf 40134926082057) (lf 40134926082057)) (node (lf 125905692565667) (lf 3285391) (lf 125905692565667) (lf 125905692565667)) (lf 8389107765) (lf 990910679573102740)) (node (node (lf 10134659219) (lf 9372026984762097385646) (lf 10134659219) (lf 10134659219)) (node (lf 128104984289417) (lf 14228185172) (lf 128104984289417) (lf 128104984289417)) (lf 13624729795) (lf 53332555816989)) (node (node (lf 252219172996694024) (lf 8523726910) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 12819243183) (lf 126454038577176) (lf 12819243183) (lf 12819243183)) (lf 114912455614601) (lf 140202833862815)) (node (node (lf 1302559) (lf 3277083) (lf 1302559) (lf 1302559)) (node (lf 104465886920854) (lf 15302459464) (lf 104465886920854) (lf 104465886920854)) (lf 7449731143) (lf 130857454854342))) (node (node (node (lf 1286289) (lf 132507057823917) (lf 1286289) (lf 1286289)) (node (lf 30239724199971) (lf 11274616837) (lf 30239724199971) (lf 30239724199971)) (lf 1564735) (lf 999917878962077846)) (node (node (lf 86321931657363) (lf 16175194321) (lf 86321931657363) (lf 86321931657363)) (node (lf 102815948431523) (lf 16644104312) (lf 102815948431523) (lf 102815948431523)) (lf 125908377215173) (lf 123709890977997)) (node (node (lf 7969714099905612644488) (lf 16980517089) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 7583703081) (lf 128654135607336) (lf 7583703081) (lf 7583703081)) (lf 58829979639883) (lf 53332555735073)) (node (node (lf 12819095707) (lf 3244331) (lf 12819095707) (lf 12819095707)) (node (lf 66524279119897) (lf 139652204838996) (lf 66524279119897) (lf 66524279119897)) (lf 62127843434569) (lf 66527500509225)))) (node (node (node (node (lf 1335429) (lf 9150634525732254580904) (lf 1335429) (lf 1335429)) (node (lf 1008894837821505680) (lf 3293511) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 33539064487963) (lf 128657893703776) (lf 33539064487963) (lf 33539064487963)) (lf 5839167571)) (node (node (lf 1695889) (lf 69826438324303) (lf 1695889) (lf 1695889)) (node (lf 8486322024707362447494) (lf 15435874309) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 140200551866527) (lf 9150593986187843240088)) (node (node (lf 47832446984211) (lf 2072757) (lf 47832446984211) (lf 47832446984211)) (node (lf 4094009381) (lf 14362484822) (lf 4094009381) (lf 4094009381)) (lf 127007083520195) (lf 53332690034775)) (node (node (lf 102815008776339) (lf 3227913) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538661834789) (lf 109963377180726) (lf 33538661834789) (lf 33538661834789)) (lf 6241755211) (lf 7181459523))) (node (node (node (lf 1351813) (lf 131407546245323) (lf 1351813) (lf 1351813)) (node (lf 93469629776035) (lf 3211615) (lf 93469629776035) (lf 93469629776035)) (node (lf 1548349) (lf 131957099724906) (lf 1548349) (lf 1548349)) (lf 50583239802900)) (node (node (lf 1712273) (lf 140203907735727) (lf 1712273) (lf 1712273)) (node (lf 128104447402149) (lf 10201653272) (lf 128104447402149) (lf 128104447402149)) (lf 34088618950688) (lf 121510733373595)) (node (node (lf 7895918115861830975622) (lf 8389361724) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3288719399) (lf 16912621692) (lf 3288719399) (lf 3288719399)) (lf 44535120453641) (lf 105784551419033653416149022)) (node (node (lf 6241624093) (lf 3195157) (lf 6241624093) (lf 6241624093)) (node (lf 279253966913945622) (lf 123157785346106) (lf 279253966913945622) (lf 279253966913945622)) (lf 14832738501) (lf 61029808365607))) (node (node (node (lf 110512261243017) (lf 13429734148749316948012) (lf 110512261243017) (lf 110512261243017)) (node (lf 6641602578041397330052) (lf 3187075) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 68723570810909) (lf 52232641372183)) (node (node (lf 1220629) (lf 62129856946257) (lf 1220629) (lf 1220629)) (node (lf 8560118005452542083208) (lf 14630838362) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 46734143692867) (lf 68725718605901)) (node (node (lf 101715094462613) (lf 17114718399) (lf 101715094462613) (lf 101715094462613)) (node (lf 16040452267) (lf 138548666662936) (lf 16040452267) (lf 16040452267)) (lf 114912455598217) (lf 140202699612367)) (node (node (lf 6375612447) (lf 3277089) (lf 6375612447) (lf 6375612447)) (node (lf 31339772813337) (lf 136352864600136) (lf 31339772813337) (lf 31339772813337)) (lf 14966989007) (lf 1071984270166769830))) (node (node (node (lf 1417349) (lf 9298240007368015970476) (lf 1417349) (lf 1417349)) (node (lf 88858040197222780681601030) (lf 12214255621) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 8523341883) (lf 136903762043093)) (node (node (lf 117108525670547) (lf 16175177905) (lf 117108525670547) (lf 117108525670547)) (node (lf 129204361715875) (lf 17046757502) (lf 129204361715875) (lf 129204361715875)) (lf 8412670172895966150788) (lf 139103053766869)) (node (node (lf 7969822190145161560200) (lf 139654890193120) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 132503030849705) (lf 139649252048936) (lf 132503030849705) (lf 132503030849705)) (lf 12175328519692063703115) (lf 53332488618016)) (node (node (lf 14966841503) (lf 3211569) (lf 14966841503) (lf 14966841503)) (node (lf 66524279021593) (lf 126458199326806) (lf 66524279021593) (lf 66524279021593)) (lf 62128917192781) (lf 128108608659625)))) (node (node (node (node (lf 1597575) (lf 61030211084387) (lf 1597575) (lf 1597575)) (node (lf 2617548835) (lf 3244363) (lf 2617548835) (lf 2617548835)) (node (lf 279256166205636634) (lf 139653010145376) (lf 279256166205636634) (lf 279256166205636634)) (lf 6107619411)) (node (node (lf 1433759) (lf 110620845065368920025317422) (lf 1433759) (lf 1433759)) (node (lf 26940786663433) (lf 16107044869) (lf 26940786663433) (lf 26940786663433)) (lf 1144019321196298414) (lf 1794139)) (node (node (lf 84023517546408279781031942) (lf 1135043460841767092) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11611234469) (lf 15033573472) (lf 11611234469) (lf 11611234469)) (lf 118211393151171) (lf 53332690001999)) (node (node (lf 837756402579759250) (lf 3195149) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 270246767524986916) (lf 123157516910646) (lf 270246767524986916) (lf 270246767524986916)) (lf 7315529805) (lf 130307766132933))) (node (node (node (lf 188423) (lf 130857723322538) (lf 188423) (lf 188423)) (node (lf 29140078370853) (lf 3342687) (lf 29140078370853) (lf 29140078370853)) (node (lf 8389107771) (lf 136355548954736) (lf 8389107771) (lf 8389107771)) (lf 14832836821)) (node (node (lf 3422724115) (lf 140203773485263) (lf 3422724115) (lf 3422724115)) (node (lf 128105521160359) (lf 12080701492) (lf 128105521160359) (lf 128105521160359)) (lf 5033730115) (lf 122060556427418)) (node (node (lf 1253401) (lf 2072797) (lf 1253401) (lf 1253401)) (node (lf 4228243499) (lf 98966247473176) (lf 4228243499) (lf 4228243499)) (lf 468418346611163144) (lf 123710025195735)) (node (node (lf 14832345243) (lf 3162391) (lf 14832345243) (lf 14832345243)) (node (lf 105015777091751) (lf 131953878499386) (lf 105015777091751) (lf 105015777091751)) (lf 1695823) (lf 495453140528414758))) (node (node (node (lf 237585) (lf 132507057873101) (lf 237585) (lf 237585)) (node (lf 8412526040113757855876) (lf 1089543) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139100906021045) (lf 51682885550102)) (node (node (lf 46732801122323) (lf 508967238281003088) (lf 46732801122323) (lf 46732801122323)) (node (lf 25841543503907) (lf 1867911) (lf 25841543503907) (lf 25841543503907)) (lf 11953868503918561476612) (lf 53332555767837)) (node (node (lf 101715094462601) (lf 17114833145) (lf 101715094462601) (lf 101715094462601)) (node (lf 8781505959783715651750) (lf 102265856147496) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7969930299079227113608) (lf 8265145767599913156766)) (node (node (lf 4228112407) (lf 3227941) (lf 4228112407) (lf 4228112407)) (node (lf 8120639543) (lf 119860995244116) (lf 8120639543) (lf 8120639543)) (lf 16040714443) (lf 62129454243913))) (node (node (node (lf 1679533) (lf 62129856929895) (lf 1679533) (lf 1679533)) (node (lf 100616656707747) (lf 13422362629) (lf 100616656707747) (lf 100616656707747)) (lf 8523341871) (lf 123709622509721)) (node (node (lf 6641530511650192507012) (lf 16174948529) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1053937981860438178) (lf 11275477032) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56629748359235) (lf 123709890928845)) (node (node (lf 50029859659795) (lf 3162371) (lf 50029859659795) (lf 50029859659795)) (node (lf 1080961229026295952) (lf 116560312827956) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 129206375243971) (lf 15101321425)) (node (node (lf 53328528793625) (lf 3162431) (lf 53328528793625) (lf 53328528793625)) (node (lf 101717107875993) (lf 138552827412566) (lf 101717107875993) (lf 101717107875993)) (lf 101553901350691461298487312) (lf 136904835915977))))) (node (node (node (node (node (lf 548869) (lf 136904835899593) (lf 548869) (lf 548869)) (node (lf 6509830169) (lf 3227973) (lf 6509830169) (lf 6509830169)) (node (lf 1116994424628740264) (lf 128657491050586) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 132505178579145)) (node (node (lf 385031) (lf 62129856897103) (lf 385031) (lf 385031)) (node (lf 100617059360931) (lf 14362386518) (lf 100617059360931) (lf 100617059360931)) (lf 69823216672815) (lf 123709622493337)) (node (node (lf 30238247673875) (lf 6577340466) (lf 30238247673875) (lf 30238247673875)) (node (lf 3288703019) (lf 12482723857) (lf 3288703019) (lf 3288703019)) (lf 56630687883331) (lf 9298167940976811344076)) (node (node (lf 10404369013426501156891) (lf 3252619) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 3959873587) (lf 126455917625396) (lf 3959873587) (lf 3959873587)) (lf 129207314768067) (lf 15101304993))) (node (node (node (lf 1089541) (lf 61030076801067) (lf 1089541) (lf 1089541)) (node (lf 3422871587) (lf 3342673) (lf 3422871587) (lf 3422871587)) (node (lf 103916399583387) (lf 16913301628) (lf 103916399583387) (lf 103916399583387)) (lf 102157552558725185994768402)) (node (node (lf 139273) (lf 140203907735787) (lf 139273) (lf 139273)) (node (lf 3837174995301750325284) (lf 16912523388) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 4228358177) (lf 423388948615282762)) (node (node (lf 118208171548823) (lf 16712016089) (lf 118208171548823) (lf 118208171548823)) (node (lf 15906250925) (lf 15704342545) (lf 15906250925) (lf 15906250925)) (lf 8486430125394151096454) (lf 52232909938767)) (node (node (lf 1946378261) (lf 3162383) (lf 1946378261) (lf 1946378261)) (node (lf 12685090997) (lf 136351656640566) (lf 12685090997) (lf 12685090997)) (lf 14027432139) (lf 15906676901))) (node (node (node (lf 1368199) (lf 68727060930667) (lf 1368199) (lf 1368199)) (node (lf 99517145063587) (lf 3342701) (lf 99517145063587) (lf 99517145063587)) (node (lf 68723570860061) (lf 139654889193596) (lf 68723570860061) (lf 68723570860061)) (lf 121510330671253)) (node (node (lf 3422773267) (lf 9372026984762366017710) (lf 3422773267) (lf 3422773267)) (node (lf 128104447385737) (lf 13422362631) (lf 128104447385737) (lf 128104447385737)) (lf 3615931174303144902723) (lf 53332555817045)) (node (node (lf 18143619751945) (lf 2089087) (lf 18143619751945) (lf 18143619751945)) (node (lf 4058562945784431853606) (lf 119856968712216) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 110514274869385) (lf 140202833862871)) (node (node (lf 14832345237) (lf 3162395) (lf 14832345237) (lf 14832345237)) (node (lf 104465954168982) (lf 117661166649416) (lf 104465954168982) (lf 104465954168982)) (lf 6375989323) (lf 131407277777063))) (node (node (node (lf 368669) (lf 139104127639757) (lf 368669) (lf 368669)) (node (lf 30239724216359) (lf 1187973) (lf 30239724216359) (lf 30239724216359)) (lf 1135011022429913244) (lf 122060287959238)) (node (node (lf 83417800140907063963435012) (lf 16175194349) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 10994736874783114616866) (lf 16107044871) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125908377182403) (lf 105180088500219139439820828)) (node (node (lf 101715094446217) (lf 17114734817) (lf 101715094446217) (lf 101715094446217)) (node (lf 3288703017) (lf 123156577386536) (lf 3288703017) (lf 3288703017)) (lf 1663051) (lf 53332690051153)) (node (node (lf 12819112095) (lf 3309863) (lf 12819112095) (lf 12819112095)) (node (lf 8120639541) (lf 131955623329876) (lf 8120639541) (lf 8120639541)) (lf 1712209) (lf 66528037642313)))) (node (node (node (node (lf 548899) (lf 136904835670185) (lf 548899) (lf 548899)) (node (lf 123705863954585) (lf 3211591) (lf 123705863954585) (lf 123705863954585)) (node (lf 1531963) (lf 139652607492186) (lf 1531963) (lf 1531963)) (lf 8855378520966094717072)) (node (node (lf 9961593105864873607174) (lf 69826438324327) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 6715398561535624495238) (lf 15033475168) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 105015911309471) (lf 136904298930329)) (node (node (lf 47832447000599) (lf 2039989) (lf 47832447000599) (lf 47832447000599)) (node (lf 3288703013) (lf 14227767313) (lf 3288703013) (lf 3288703013)) (lf 98531217821735768159698950) (lf 9298154428528259072156)) (node (node (lf 102814874558611) (lf 3350935) (lf 102814874558611) (lf 102814874558611)) (node (lf 3959840787) (lf 138550545711156) (lf 3959840787) (lf 3959840787)) (lf 1679437) (lf 7181492323))) (node (node (node (lf 565253) (lf 495455339819909162) (lf 565253) (lf 565253)) (node (lf 11208532131) (lf 3277149) (lf 11208532131) (lf 11208532131)) (node (lf 855787295844155546) (lf 136354877866086) (lf 855787295844155546) (lf 855787295844155546)) (lf 46734814781461)) (node (node (lf 1187977) (lf 132507192058063) (lf 1187977) (lf 1187977)) (node (lf 97318121824421) (lf 1105937) (lf 97318121824421) (lf 97318121824421)) (lf 34088887451696) (lf 423388398255423514)) (node (node (lf 118209782145171) (lf 68726792364093) (lf 118209782145171) (lf 118209782145171)) (node (lf 8707709976289488486564) (lf 16643981329) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1646665) (lf 69825364451359)) (node (node (lf 6241394717) (lf 3293455) (lf 6241394717) (lf 6241394717)) (node (lf 30239992635415) (lf 116560715481146) (lf 30239992635415) (lf 30239992635415)) (lf 14027432133) (lf 1892455))) (node (node (node (lf 79790579942186610048679940) (lf 68726792478765) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 99517413531813) (lf 3309935) (lf 99517413531813) (lf 99517413531813)) (lf 8389107757) (lf 1761367)) (node (node (lf 10403094675) (lf 9372022478413690945710) (lf 10403094675) (lf 10403094675)) (node (lf 6789194545579406164104) (lf 14362001415) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 111063963566275) (lf 51133398294605)) (node (node (lf 252219172996677640) (lf 8523595838) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 16040468655) (lf 128653061865496) (lf 16040468655) (lf 16040468655)) (lf 128107668906183) (lf 122610245099727)) (node (node (lf 2214846491) (lf 3178785) (lf 2214846491) (lf 2214846491)) (node (lf 1515577) (lf 126457259802696) (lf 1515577) (lf 1515577)) (lf 7449862223) (lf 130857454854310))) (node (node (node (lf 1417361) (lf 9298240007368016167116) (lf 1417361) (lf 1417361)) (node (lf 56628003266595) (lf 11275378728) (lf 56628003266595) (lf 56628003266595)) (lf 4228341815) (lf 122060220711062)) (node (node (lf 99516071190675) (lf 16175194289) (lf 99516071190675) (lf 99516071190675)) (node (lf 129204227498147) (lf 16912449543) (lf 129204227498147) (lf 129204227498147)) (lf 7822338331541218279556) (lf 139103322218715)) (node (node (lf 7969822190145161576596) (lf 16712081633) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 91882494582086001678942224) (lf 131952670539816) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 58829979607107) (lf 53332622934096)) (node (node (lf 14966579355) (lf 3260715) (lf 14966579355) (lf 14966579355)) (node (lf 3825541145) (lf 119861129461846) (lf 3825541145) (lf 3825541145)) (lf 62128917192783) (lf 132506789404901)))) (node (node (node (node (lf 1597573) (lf 9150666052579047833768) (lf 1597573) (lf 1597573)) (node (lf 1008894837821472912) (lf 3342663) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 34638576115739) (lf 131956428636256) (lf 34638576115739) (lf 34638576115739)) (lf 6107603027)) (node (node (lf 1302663) (lf 69826438324271) (lf 1302663) (lf 1302663)) (node (lf 8486322024707295297670) (lf 15436128358) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200551833775) (lf 9150562459341049888920)) (node (node (lf 47832447049751) (lf 1876181) (lf 47832447049751) (lf 47832447049751)) (node (lf 7315234853) (lf 14630469649) (lf 7315234853) (lf 7315234853)) (lf 118211393167559) (lf 53332690034767)) (node (node (lf 120407194820755) (lf 3260681) (lf 120407194820755) (lf 120407194820755)) (node (lf 33538661834773) (lf 116560447045686) (lf 33538661834773) (lf 33538661834773)) (lf 7315497035) (lf 7181459491))) (node (node (node (lf 1613957) (lf 130307900137643) (lf 1613957) (lf 1613957)) (node (lf 1351717) (lf 3244383) (lf 1351717) (lf 1351717)) (node (lf 4094124085) (lf 136355146301546) (lf 4094124085) (lf 4094124085)) (lf 46734747664404)) (node (node (lf 1204243) (lf 140203773485287) (lf 1204243) (lf 1204243)) (node (lf 101716705222823) (lf 11274616839) (lf 101716705222823) (lf 101716705222823)) (lf 32989107322912) (lf 122610245001371)) (node (node (lf 7896026202252887867526) (lf 68726725247036) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228259887) (lf 17046683665) (lf 4228259887) (lf 4228259887)) (lf 468418346611163204) (lf 105785658228184424664121374)) (node (node (lf 10805813403) (lf 3227925) (lf 10805813403) (lf 10805813403)) (node (lf 252231819058266134) (lf 15302344762) (lf 252231819058266134) (lf 252231819058266134)) (lf 15906480325) (lf 56631493189671))) (node (node (node (lf 6198790635083801870468) (lf 13429788191944845393964) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8412490009117514285188) (lf 3219847) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 95509714816837451367415836) (lf 51682885648454)) (node (node (lf 29138736029715) (lf 62129856946225) (lf 29138736029715) (lf 29138736029715)) (node (lf 8560118009301034123400) (lf 15033171975) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 46734412128323) (lf 68725718605853)) (node (node (lf 119307280507029) (lf 17114587327) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819226791) (lf 139648178307096) (lf 12819226791) (lf 12819226791)) (lf 128107668906181) (lf 140202699612319)) (node (node (lf 2080595991) (lf 3326241) (lf 2080595991) (lf 2080595991)) (node (lf 66524279136309) (lf 138551887888456) (lf 66524279136309) (lf 66524279136309)) (lf 16040730831) (lf 130857387475110))) (node (node (node (lf 1679493) (lf 9298226494919463764140) (lf 1679493) (lf 1679493)) (node (lf 88859811084653856798556166) (lf 12214902838) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 4228309039) (lf 119311441764505)) (node (node (lf 99516339658901) (lf 16175145169) (lf 99516339658901) (lf 99516339658901)) (node (lf 129205167055019) (lf 10200743953) (lf 129205167055019) (lf 129205167055019)) (lf 8412670172896167501956) (lf 121510733455517)) (node (node (lf 1269787) (lf 139654890127584) (lf 1269787) (lf 1269787)) (node (lf 132503030833321) (lf 100067638165556) (lf 132503030833321) (lf 132503030833321)) (lf 120410416455883) (lf 123710025212121)) (node (node (lf 8191210140627843104918) (lf 3309873) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 101717107974313) (lf 128657222615126) (lf 101717107974313) (lf 101717107974313)) (lf 62128917192777) (lf 136905372803303)))) (node (node (node (node (lf 1335443) (lf 61030211084331) (lf 1335443) (lf 1335443)) (node (lf 2885984291) (lf 3260747) (lf 2885984291) (lf 2885984291)) (node (lf 270248416591036442) (lf 15436906598) (lf 270248416591036442) (lf 270248416591036442)) (lf 5839151171)) (node (node (lf 1695903) (lf 110621361578709332567638062) (lf 1695903) (lf 1695903)) (node (lf 57727649128487) (lf 16107217008) (lf 57727649128487) (lf 57727649128487)) (lf 1144019321196298398) (lf 52233044189259)) (node (node (lf 87421443301523) (lf 2039929) (lf 87421443301523) (lf 87421443301523)) (node (lf 12684992683) (lf 1867793) (lf 12684992683) (lf 12684992683)) (lf 127007486173379) (lf 69825498701911)) (node (node (lf 981871590655615122) (lf 3244301) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 270246767524986900) (lf 15302311990) (lf 270246767524986900) (lf 270246767524986900)) (lf 6241755205) (lf 15638241477))) (node (node (node (lf 319495) (lf 1071986469458493610) (lf 319495) (lf 319495)) (node (lf 10773096719422698307588) (lf 3228003) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 33539064504365) (lf 138554572243056) (lf 33539064504365) (lf 33539064504365)) (lf 121510599237781)) (node (node (lf 5570207763) (lf 140203773485231) (lf 5570207763) (lf 5570207763)) (node (lf 128104447402121) (lf 12214255623) (lf 128104447402121) (lf 128104447402121)) (lf 6644342851) (lf 999920078253801626)) (node (node (lf 18143619768341) (lf 2072765) (lf 18143619768341) (lf 18143619768341)) (node (lf 7449468971) (lf 100065759117336) (lf 7449468971) (lf 7449468971)) (lf 468418346611146760) (lf 123710025195727)) (node (node (lf 10805813397) (lf 3211543) (lf 10805813397) (lf 10805813397)) (node (lf 105015777091735) (lf 136351925076026) (lf 105015777091735) (lf 105015777091735)) (lf 5436465227) (lf 468430992672604198))) (node (node (node (lf 368657) (lf 132507057873069) (lf 368657) (lf 368657)) (node (lf 1368103) (lf 1106053) (lf 1368103) (lf 1368103)) (lf 139100906021037) (lf 423386199232135190)) (node (node (lf 29139004497941) (lf 508967238281003056) (lf 29139004497941) (lf 29139004497941)) (node (lf 58826892337187) (lf 15435874311) (lf 58826892337187) (lf 58826892337187)) (lf 112713432342723) (lf 68725987057741)) (node (node (lf 119307280507017) (lf 17114833137) (lf 119307280507017) (lf 119307280507017)) (node (lf 1450033) (lf 109962437656616) (lf 1450033) (lf 1450033)) (lf 8560226109437932765320) (lf 9371954918371161129118)) (node (node (lf 6375596055) (lf 3309861) (lf 6375596055) (lf 6375596055)) (node (lf 66524279136297) (lf 123159530176596) (lf 66524279136297) (lf 66524279136297)) (lf 14966972615) (lf 62129454243881))) (node (node (node (lf 918828892453732484) (lf 69826572574827) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 127004935774371) (lf 13422862408) (lf 127004935774371) (lf 127004935774371)) (lf 8523341855) (lf 136903762043081)) (node (node (lf 7822230218758660702340) (lf 8892402629997261095088) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1053944579064430763) (lf 12080021521) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 47834058006599) (lf 139103322218709)) (node (node (lf 50031738740763) (lf 3187075) (lf 50031738740763) (lf 50031738740763)) (node (lf 3691421747) (lf 117659824472116) (lf 3691421747) (lf 3691421747)) (lf 129207314784459) (lf 15101321377)) (node (node (lf 6509830175) (lf 3309887) (lf 6509830175) (lf 6509830175)) (node (lf 136901614297257) (lf 139652339056726) (lf 136901614297257) (lf 136901614297257)) (lf 123709085573321) (lf 136904835915945))))) (node (node (node (node (node (lf 286727) (lf 128108474212521) (lf 286727) (lf 286727)) (node (lf 87046200935750735069642768) (lf 3260741) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1116994424628740248) (lf 131956025983066) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 132506252353741)) (node (node (lf 385055) (lf 62129856897071) (lf 385055) (lf 385055)) (node (lf 127005338427555) (lf 14630469637) (lf 127005338427555) (lf 127005338427555)) (lf 69823216672799) (lf 136903762026697)) (node (node (lf 47830433718291) (lf 2072825) (lf 47830433718291) (lf 47830433718291)) (node (lf 3020251173) (lf 12483436602) (lf 3020251173) (lf 3020251173)) (lf 56630687948871) (lf 8265136760400524181660)) (node (node (lf 87421711769747) (lf 3260675) (lf 87421711769747) (lf 87421711769747)) (node (lf 3691405347) (lf 128654940913716) (lf 3691405347) (lf 3691405347)) (lf 981897982156300482) (lf 15101272273))) (node (node (node (lf 73733) (lf 495455339820105802) (lf 73733) (lf 73733)) (node (lf 6644097059) (lf 3227987) (lf 6644097059) (lf 6644097059)) (node (lf 105015911211163) (lf 17047519358) (lf 105015911211163) (lf 105015911211163)) (lf 1744981)) (node (node (lf 270353) (lf 132507192090831) (lf 270353) (lf 270353)) (node (lf 3837174991453258285064) (lf 17046683653) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 4228325409) (lf 423388948615282714)) (node (node (lf 118209782161559) (lf 16712016057) (lf 118209782161559) (lf 118209782161559)) (node (lf 12684992677) (lf 15704662122) (lf 12684992677) (lf 12684992677)) (lf 8486466154191170060422) (lf 69825364451415)) (node (node (lf 6241361947) (lf 3211535) (lf 6241361947) (lf 6241361947)) (node (lf 12416622757) (lf 138550679928886) (lf 12416622757) (lf 12416622757)) (lf 13758980293) (lf 130307497435301))) (node (node (node (lf 1630343) (lf 62129722712141) (lf 1630343) (lf 1630343)) (node (lf 125905424130211) (lf 3162479) (lf 125905424130211) (lf 125905424130211)) (lf 4094074925) (lf 14832803989)) (node (node (lf 5570256915) (lf 8855513644349823500462) (lf 5570256915) (lf 5570256915)) (node (lf 101716705222793) (lf 13422878792) (lf 101716705222793) (lf 101716705222793)) (lf 13356277955) (lf 53332555817037)) (node (node (lf 252219172996694036) (lf 69826438225983) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 11879702699) (lf 123155503644696) (lf 11879702699) (lf 11879702699)) (lf 119311039013063) (lf 123710025162911)) (node (node (lf 14832607389) (lf 3195163) (lf 14832607389) (lf 14832607389)) (node (lf 101167352037526) (lf 119860189937736) (lf 101167352037526) (lf 101167352037526)) (lf 7449731147) (lf 128108608413863))) (node (node (node (lf 630829) (lf 139104127639725) (lf 630829) (lf 630829)) (node (lf 56628003282983) (lf 10200743941) (lf 56628003282983) (lf 56628003282983)) (lf 1135011022429847708) (lf 122060287959190)) (node (node (lf 83418980732527781374738436) (lf 132507192107185) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 102816082665643) (lf 16107233392) (lf 102816082665643) (lf 102816082665643)) (lf 117111747322053) (lf 105181121531399715726917660)) (node (node (lf 119309428007061) (lf 16980582641) (lf 119309428007061) (lf 119309428007061)) (node (lf 62125695672361) (lf 15302197288) (lf 62125695672361) (lf 62125695672361)) (lf 50032947060803) (lf 53332690051105)) (node (node (lf 14966595743) (lf 3162411) (lf 14966595743) (lf 14966595743)) (node (lf 31339638497305) (lf 136353669906516) (lf 31339638497305) (lf 31339638497305)) (lf 44535523156041) (lf 66528037642281)))) (node (node (node (node (lf 9518817198302440767492) (lf 9150666052579048063176) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 123705863938201) (lf 3227975) (lf 123705863938201) (lf 123705863938201)) (node (lf 34638710399027) (lf 15302656096) (lf 34638710399027) (lf 34638710399027)) (lf 8855446076609906966672)) (node (node (lf 1302673) (lf 61030076833871) (lf 1302673) (lf 1302673)) (node (lf 8486285992611741450374) (lf 1867781) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200551866551) (lf 136903761928345)) (node (node (lf 30238650327059) (lf 2072805) (lf 30238650327059) (lf 30238650327059)) (node (lf 4094042157) (lf 14228267092) (lf 4094042157) (lf 4094042157)) (lf 113812943986883) (lf 9298167940976408625308)) (node (node (lf 120407060603027) (lf 3178761) (lf 120407060603027) (lf 120407060603027)) (node (lf 92484965266054652776169490) (lf 139650057355316) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 5436448843) (lf 6913024067))) (node (node (node (lf 1122437) (lf 486447590205374506) (lf 1122437) (lf 1122437)) (node (lf 11476967587) (lf 3342685) (lf 11476967587) (lf 11476967587)) (node (lf 103366643761306) (lf 138553901154406) (lf 103366643761306) (lf 103366643761306)) (lf 51132995510293)) (node (node (lf 1319057) (lf 132507192058031) (lf 1319057) (lf 1319057)) (node (lf 101716168335525) (lf 1187975) (lf 101716168335525) (lf 101716168335525)) (lf 34088887451680) (lf 122610379350219)) (node (node (lf 118209782210711) (lf 8389492828) (lf 118209782210711) (lf 118209782210711)) (node (lf 1433647) (lf 16644186232) (lf 1433647) (lf 1433647)) (lf 44535120453701) (lf 69825364418639)) (node (node (lf 4093878293) (lf 3326223) (lf 4093878293) (lf 4093878293)) (node (lf 34638307581975) (lf 117660227125306) (lf 34638307581975) (lf 34638307581975)) (lf 14832771277) (lf 61029942616103))) (node (node (node (lf 79791760533807327459983364) (lf 68727060930637) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125905692598437) (lf 3342703) (lf 125905692598437) (lf 125905692598437)) (lf 8389107741) (lf 52232641470535)) (node (node (lf 10403111059) (lf 1974385) (lf 10403111059) (lf 10403111059)) (node (lf 8560118009301034123428) (lf 14362402902) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1613893) (lf 68725718605909)) (node (node (lf 88520954929301) (lf 69826371108926) (lf 88520954929301) (lf 88520954929301)) (node (lf 11745452199) (lf 131951596797976) (lf 11745452199) (lf 11745452199)) (lf 119310502125705) (lf 140202699612375)) (node (node (lf 2214846487) (lf 3211553) (lf 2214846487) (lf 2214846487)) (node (lf 3825655861) (lf 128656283091016) (lf 3825655861) (lf 3825655861)) (lf 14027448523) (lf 1071984270166769830))) (node (node (node (lf 1679505) (lf 9298240007368016167084) (lf 1679505) (lf 1679505)) (node (lf 56628540137507) (lf 12080021509) (lf 56628540137507) (lf 56628540137507)) (lf 4228341807) (lf 123709622509781)) (node (node (lf 117108257235091) (lf 16175177961) (lf 117108257235091) (lf 117108257235091)) (node (lf 129205167038635) (lf 16912539772) (lf 129205167038635) (lf 129205167038635)) (lf 8412634141899923931268) (lf 123709890977949)) (node (node (lf 7969822186296669536392) (lf 1144052860462170336) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 97318524526761) (lf 136350717116456) (lf 97318524526761) (lf 97318524526761)) (lf 12175256455500821782594) (lf 53332622934048)) (node (node (lf 12819095703) (lf 3309867) (lf 12819095703) (lf 12819095703)) (node (lf 8120639529) (lf 123159664394326) (lf 8120639529) (lf 8120639529)) (lf 53331750395977) (lf 136904835916005)))) (node (node (node (node (lf 1204359) (lf 9150666052578913616040) (lf 1204359) (lf 1204359)) (node (lf 1008894837687255184) (lf 3162443) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 2287666513556575436826) (lf 136354475212896) (lf 2287666513556575436826) (lf 2287666513556575436826)) (lf 5704933443)) (node (node (lf 1433735) (lf 69826438291535) (lf 1433735) (lf 1433735)) (node (lf 1384489) (lf 15704342533) (lf 1384489) (lf 1384489)) (lf 140200551833759) (lf 9150593986187843141784)) (node (node (lf 84022336846697872777953286) (lf 1876149) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7315365933) (lf 14630920282) (lf 7315365933) (lf 7315365933)) (lf 127007486189767) (lf 69825498701915)) (node (node (lf 120409073901723) (lf 3326217) (lf 120409073901723) (lf 120409073901723)) (node (lf 29140480991253) (lf 117659958689846) (lf 29140480991253) (lf 29140480991253)) (lf 5436448837) (lf 13060772241828601151522))) (node (node (node (lf 1105927) (lf 131407411765419) (lf 1105927) (lf 1105927)) (node (lf 29139809902627) (lf 3277151) (lf 29139809902627) (lf 29139809902627)) (node (lf 4094124077) (lf 138554169589866) (lf 4094124077) (lf 4094124077)) (lf 414377900465750036)) (node (node (lf 1543675923) (lf 131407411994831) (lf 1543675923) (lf 1543675923)) (node (lf 97318121824393) (lf 11275395112) (lf 97318121824393) (lf 97318121824393)) (lf 1597507) (lf 122060556427466)) (node (node (lf 7896026205551489900678) (lf 68726725247036) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 7449485359) (lf 17046839422) (lf 7449485359) (lf 7449485359)) (lf 360328107062231048) (lf 105785658228184424395685918)) (node (node (lf 10537361557) (lf 3277077) (lf 10537361557) (lf 10537361557)) (node (lf 279253966913847318) (lf 126456320278586) (lf 279253966913847318) (lf 279253966913847318)) (lf 15906611405) (lf 61029808136231))) (node (node (node (lf 7379382255801213173892) (lf 132507057873125) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8412526037914533249156) (lf 57349) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 103916399665325) (lf 51682885648406)) (node (node (lf 46730922074131) (lf 62129856913457) (lf 46730922074131) (lf 46730922074131)) (node (lf 8560118009301034107016) (lf 15033491552) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 46734412161093) (lf 53332555767885)) (node (node (lf 101715631349911) (lf 140203773386943) (lf 101715631349911) (lf 101715631349911)) (node (lf 16040452263) (lf 98967321215016) (lf 16040452263) (lf 16040452263)) (lf 128106595131529) (lf 140202699579599)) (node (node (lf 4228112411) (lf 3178789) (lf 4228112411) (lf 4228112411)) (node (lf 3825655849) (lf 139651399532616) (lf 3825655849) (lf 3825655849)) (lf 13893198023) (lf 1908841))) (node (node (node (lf 1417373) (lf 9298240007367613317292) (lf 1417373) (lf 1417373)) (node (lf 88859811120685952352403462) (lf 12482723845) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 4228309023) (lf 123709622509769)) (node (node (lf 117108525703317) (lf 16175145137) (lf 117108525703317) (lf 117108525703317)) (node (lf 129205167022243) (lf 10201735192) (lf 129205167022243) (lf 129205167022243)) (lf 1630279) (lf 139103053766861)) (node (node (lf 50031738724379) (lf 139654621692128) (lf 50031738724379) (lf 50031738724379)) (node (lf 797232803100295312) (lf 102266661453876) (lf 797232803100295312) (lf 797232803100295312)) (lf 129206509478091) (lf 15101321437)) (node (node (lf 1318945) (lf 3195187) (lf 1318945) (lf 1318945)) (node (lf 101717107974297) (lf 131955757547606) (lf 101717107974297) (lf 101717107974297)) (lf 101553310987325458780586000) (lf 132506789404873)))) (node (node (node (node (lf 1597587) (lf 59930565173323) (lf 1597587) (lf 1597587)) (node (lf 3422855203) (lf 3342667) (lf 3422855203) (lf 3422855203)) (node (lf 279255615845777434) (lf 15705342058) (lf 279255615845777434) (lf 279255615845777434)) (lf 5839151123)) (node (node (lf 1695919) (lf 110621361578709332299202606) (lf 1695919) (lf 1695919)) (node (lf 26940786647049) (lf 16643981317) (lf 26940786647049) (lf 26940786647049)) (lf 1144019321196232862) (lf 52233044189211)) (node (node (lf 100615582834835) (lf 2040041) (lf 100615582834835) (lf 100615582834835)) (node (lf 15906218155) (lf 1867921) (lf 15906218155) (lf 15906218155)) (lf 127008023044291) (lf 53332690001951)) (node (node (lf 981886983952621714) (lf 3260685) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 252230719546621972) (lf 126456051843126) (lf 252230719546621972) (lf 252230719546621972)) (lf 7315497029) (lf 15638241445))) (node (node (node (lf 581639) (lf 129758144315562) (lf 581639) (lf 581639)) (node (lf 10773132750418740527108) (lf 3309923) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 33539064504349) (lf 139654083887216) (lf 33539064504349) (lf 33539064504349)) (lf 14564368581)) (node (node (lf 1812127763) (lf 140203773452495) (lf 1812127763) (lf 1812127763)) (node (lf 101716705222821) (lf 12214919222) (lf 101716705222821) (lf 101716705222821)) (lf 5033746499) (lf 120960977551514)) (node (node (lf 13745439023113) (lf 16980484317) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228243495) (lf 102264782405656) (lf 4228243495) (lf 4228243495)) (lf 114912455614661) (lf 140202833862875)) (node (node (lf 12684894365) (lf 3227927) (lf 12684894365) (lf 12684894365)) (node (lf 101717107859607) (lf 138550948364346) (lf 101717107859607) (lf 101717107859607)) (lf 5436465223) (lf 495453140528185382))) (node (node (node (lf 630801) (lf 139104127639781) (lf 630801) (lf 630801)) (node (lf 25841275035683) (lf 139269) (lf 25841275035683) (lf 25841275035683)) (lf 139100906021021) (lf 122610110881943)) (node (node (lf 46731190542357) (lf 508967238280806448) (lf 46731190542357) (lf 46731190542357)) (node (lf 58827831894059) (lf 15436144742) (lf 58827831894059) (lf 58827831894059)) (lf 117111478853827) (lf 68725987057693)) (node (node (lf 119309428007063) (lf 17114833121) (lf 119309428007063) (lf 119309428007063)) (node (lf 3288719401) (lf 116559507521576) (lf 3288719401) (lf 3288719401)) (lf 8560262138234951729288) (lf 9371954918370892693662)) (node (node (lf 6375858207) (lf 3162407) (lf 6375858207) (lf 6375858207)) (node (lf 66524279136281) (lf 15302557780) (lf 66524279136281) (lf 66524279136281)) (lf 16040714439) (lf 66527500755017))) (node (node (node (lf 253969) (lf 62129856929871) (lf 253969) (lf 253969)) (node (lf 100617059377319) (lf 14227767301) (lf 100617059377319) (lf 100617059377319)) (lf 69823216705591) (lf 119311441666201)) (node (node (lf 7822230220957683957892) (lf 811091) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1053944578930204834) (lf 12080783412) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 56630151028807) (lf 123709890928797)) (node (node (lf 50031738707987) (lf 3195139) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959857203) (lf 119858847760436) (lf 3959857203) (lf 3959857203)) (lf 120410416439491) (lf 15101305049)) (node (node (lf 2214830105) (lf 3350935) (lf 2214830105) (lf 2214830105)) (node (lf 136901614297241) (lf 123159932829786) (lf 136901614297241) (lf 136901614297241)) (lf 132505178595529) (lf 128108608430249))))))
set_option maxRecDepth 524288 in
private def p2444596 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x33cc0018d0507ca29ba001c63914de000c67b8a7e800733cc31c8a6f130a29cc00182a314d635643eb87e10fd61f9c5498a7b1536018c28b8cb9915a1f2a151c00319e618e4537898514e6040c015802919922a0c1cf83a3198e240453b83c7078a0a0c235848f15262a9c2258d31054632e45514cc98c7229bc4c28a730002299c08186750cd2199c2ee806382063322001ccf30c7229bc4c28a730002299c0158029004e0fec5358063150634ac54d839f0746240c2258aa312d625745458aa70e3a34c44a48ce50caa076c23d84a30fc2172c001406399e6000453381030cea018c333871119cb040c0158029004e0e7c66382a706fa29dc12e8a73079611ac2478ce49ab3040c0158029004e0e7c153837d04ba0f1c5394d578e261dba68fc4f70fa918e668f891312322a8c53f8d510002299c33d86389aab09741d84d5388fe34c268fc91312322a8c53f8d1f1aa3341c5414d1f8206347c31cc6391515352623c894a9a5700ac01387e719ad342612e83c699e7342454f8cf3079a0f3c5398d2b1506242c69ecd0714fd34ae0008a670206298452c86811a5533ce6798a9e9a132a7c4868d0914dd349e6a08a729a471c7466d4d09920e34245514cf7805a00ac0148d489993331c53b8cc9078933ae01580290745339e2258cd099b711e44a64cd786d60aaa000cd27153e0fc400042a391061f644a486530f71000e00182a299871e343ec8a5f8a021ee2000c001005600a46838a7f14be0e8c22589111545297e0008d0714fe246453740018206349c54f8a8300020fac0158029004e0e8c1cf814d094a240c1028ce71515261601580291a81018e3f087eb198500066938a9f07e22a0c0818029004e0004553814d040a2a2c3a289651536018c5498d530cd9018e3a2802d004e1f646a8867719ae29ea000cd27153e0fc45378d3d14e62a0c081806314be00b401480270002295c0a681cf040a046c54589bb137e25f44c28a211352336c5498ceb14fe347c33b877914f619b427b853719de354c2fd4cef8b82348a675c205151633bc337846b0cce0f2c3a18cf699b7336c23583cb078a09741fa8ceb14d528c65298a309987330c5494d53805a009c27b85191aaa29ea31cc02d005218e269ecd270212040c54f83df150600b40148027029a08145458d3d0cde19dc3bc8a7f14f618d465a89031aa62a9c4b2866d153613dc6aac7e50a71354e52f8a5708f2252c4a683b10b9a1ccc1a089af94762636046898d135d34f60138029153e0f7c0a6820515162a0c6a88aa708f234f26a8cced1a3e29fa69ec2051516347c6778a7e9a4f349c69e4d4f8882106a6a6c5f50ee1352e30d87130d4d34f669e8a8b12d22a8c6848cf29a930e7c6a3c9030c69351626385249a87225c4a44d4186fa0e7a69fc71119a934f60148027040a053269dc199086134e6434807c9a6f215c47e4cf794c229641458cf7014134d614187cc9a67123c2154d318e3a2532697c5190f9534b61418cd89a57199c33483c7078a07cc2ee8d2986aa0282693c3e319e5349639087711a47170c4a44d218cee199a68fccb5150e347639d86669a37220c4a54d198a3219aa68bc88d0f81271652989c49a2b07cc2504d13929a17344a54d11811a060c4d389c794aa271a687c6550b962522686c8891291342e393894c9a1300ac014844b0745341e01680291a05341648b8a8e9a07184c31a4d01887624ca67fc74d0b061b0231cc6d90c7133f6388894899f7147c3364cf985060f1a65ac02d005232d267bc7470ccd33d6388894c99e724345374cf18e2e2532677c2051516253433787110ccd33b633787450ccd33ae3f0802b004e0a9a674c7510cd9336e52f8a57129a252c2e68cda99cf00b4014863514fe19bc33387110e8a33964a68aa699c719bc3334ce187fa0f1a66fc5850d81337637486ba99b722640464cd987ea0f1a66bc53919ab13dc3364cd38e9e19b2668c6c91265333e27f87b88007297c0018a57011a09dc4d489e394a2278a666c4350831332e1a0894a9993298452c848d09160282663c37f198b00ac014839e998729ec659c519196533062758562997f141c32a85cd0f7132f628c87d0997726a4507ca51141d32e6545896b153532de30d87250a0e195265ac6150c6932ce3388668996300b40138cb087f30fe41e34cb18a7216fc29e4caf939627b652589ec995b0dfc220839a99570cc41714ca18bbe3282654c8c10bbe0282653c2f71081329613e87fd0fa1328e451884099430d640504c9f8b561afa64ec2e70859326e08a811318c13266249875912b1325e0cc86ba992b04341d94c9384d20ec2648c6f700f9323e22f8c74991b20ec420832b0b5601f2645c355046532260348207133629544e74c87934e321603489811335320e43d87ba990325f406d8c7f92f6003a63ec585107d31ee0718c79801e01a44bd8a53133131de4d28a53144131d6433886500f931ce2c18c718ea61ada637c47f129531b6225893098d714643324c698a1e319e2bf84cc98cb24ec35b4c63884e1aea630c26f04e2317e007808d12fe29544d34c5d934e023262dc0d301a13166264883898af0fec0b84c5585061f42629cb850fb22e22628c3ef16b1313e5f087d917c931361ed83e516e9312e6118c1d0fb23082624c19b002201f2623c031019a06dc0cd808f00f9) (ReplayFast.packedGroup 6 0x1c5c73ec88d129131de63b808c9cf71c5c4a44e7985ee10a273bc74f12b139b673687b89ceb10cc4984e7390ae216448d4e718b021332737c61b17b539b647f86589cd7040c1e44d39886210a40dc8c8c90df21ac69c486d90da01ec4374e69811a26944f84a0b94a6282a733c283078539961c2847f083521c614483ca893b01e403b88708937127404d849a9cc7140432d4e298dbe38a44994e61890e397e398894c9cbb148c2e885df11f9396e2468ca08e070d4c17d47018e021c0c03e4e598d8a1c5c6e94e578e361dc472ac5bf0ca9394e0f9849e9ca310ec5dc4e4f870a393623683b09a5301146944e4b86fe0df45c84e4983de19b24d2ca531349391e26485889c8b1c4c32a4a4794a6291a721c08d022e26ac52589c09c8311ac4ac4e3f86fe0e6a71ec48f079538ee1be8c949c73210c4974e3786d6238a71ac6c31a01381605980ad09ee14047024d37816602c44518d369c6721147014e3192122c7a717c36b096538b648186329c5719c46354e2983561dba713c78d111a378a712c1030cd9388e00f80cf1b75386e00f851f026219b2707c6c3127635bc6b28b329bf7220c6a44de188d6252a411c46b09651c1e2fa8e0a882b1bf4035806f0d862c5c7078dfb0e0e1c344b5895f128224fc5958b37082a2c4c411894b012601bc4418de11646386c2c34aaf816602b455780930ac2158c26f852a9bf724446fd4de190f237826fdcdfb1665388613e87cc9c3f21e44a54deb88d611cc6f54e1d899e18c220ac7270c361052411c46b1045386e28f86649047023c0358473160e10ac0ce80cf0ccd105641186a7129a05d423584151bd5330605980ad1981383e3bf8e0e9c3311cc4a54921916a248270bc3af0f7d38563de89010761384e1d98c9b076126a64d4808c9c23140432c4e0f80d601bc31d87069c1b200c57d4e0b840a1dca704c845125d381e00f81991b7538162ad8b0a9c071b0c4974e0182060eca6ffc61b1b9537f636189328eeb110449946fd8dfa2ccc3ba8dfb8d86359448c8afe9be710cc49946fd9be61dd4049808f0de61bf43ad4df792021eea6fac8cb107137ce6f98df51bee1ddc4b94df988762c1a6fbc90b0ee937d63ba8093011e1bcc37e875c9be71dd43a2806b00de1d3c488870a9be321ec6f7c78d0f7137b61be839a9b9f049c31c4943894a1dba3bac06f00d61dd44a187450e9e1c1a4a1cdcf0e2201bc0358b370eee1c1c3578943165637bc6f6885911d220e26f6cde91bd937be5938b37129221e44468b231bda1fb458f4ded816602c449f88fc92872cdc6e7877700de01ac38386af0e22371459389431bd220e26f5c42b160d37a643c89489bcf220c4a44cbb8a1232ec0464de581c20e7a6f1c2690f75377e2fa876c90471a9448289490aca208c43c8dde9bc321f46efc839164d377609381709b9f1dd4037806b0e1e1cec38647758126023c6ee875f0eea373a6eec06f00d624ec387873f0e19376e21a841a9bb3184c6b44dd782e22bda6e7cb0f1626373c38886c3015e02b43bb8b1b1ba62bdc0b58dd581a6370a6e9c2050edd37461b582a89b9f2c3c3888b130206373630986569b97043432b4dc986d623726e3c6130c61371643e89489b87184c3194dc183f61dc24ccc0690ade285c4cc4dbf85121f526dec2890fa136ee2c486c09b7311cc6784db78b121afa6dac88d0f7136ce38e89489b630e141d94daf8bea236a6d6c5f511c536ae28087bc9b5322343dd4da78c3a25f26d2c10d1b4711b41d94da18c2e186463c4d9f88f20eda6cec5310291366e0ff80dd028d366623583ca9b2f003c4f0897f94aa25fa643cc87011936561898d93861a12b26c8c4f70cb1363e08686589b1b0c4c18684b49b170df41d94d89906220a42ca856e9b0f22346a44d8583fa11dc2594d8381ba0e72681c0e11a05360610287709aff10d42574d7d840a052a490cd77124135ee1f28d7986fe10d41cd4d77921e2c7a6bac283079535ce4cc8068924324846b8cb0f122a2c7a490c92116362ccc36c8b1f122e359457f4d6b8c2631fe070863293031b644974921966624845978981162619dc33d866f16162bdc5878b1f122e2bfc1f580e1122e2bfc5938c7f109a112c6b2839d0dc6240c6b586349acf245458749819242260458586830d162c3c57b86131ace35be57f8d6d922e2c7a6b3cb0f165e2ccc593839107d6038448d86330c6a31fc49684cf108621141d18b2b046a20043d5498192422cbc32687790ec6359c5938b3314c2028c0498091011e01bc036806b0a5a2c7c48a8917161e1a5457f813b18fe21144268b2b12ca2cdc234844b07ca359436786e3162e1aec35b8589003e0084425806903360bec4cd8429130211ac4e7894d095e1cc41034d6b9556298405184d709a618bc03483a3073a266410f838312f931fe48b8c6d15fd25f64be8c7e9ad3140432a4d6780de01ac31d877f0e1d359622589329ac703841ce4d61811a226c4d68a391499285e5298a1688cb13242d384f288c7119403b84629abf0a0c16a4d5d915e356e14387cc9973148465c4d598b6613b2695c51f1a561f2c33688af115a04bc0504d2b8042147c3e587d1115e0a32682c5b309e533de6108bcb0fd22d9a679c04b0299339633385470cd9324637c8c909993145c3e546398cea19a2151c7f70f99018e3888cda8007)) (q (ReplayFast.packedGroup 6 0x11b420d4f1587e6012c1554f1386a60d5c1194f11850e1f52787c2f71d9a20ea786cecd10713c2e3fb87ca9e13011c02186689e0f07c409b46118ba61842782c5dd0a5536a63c68da89df33be4781c47312993c0677b8eff974637145d04efd90f6209a77dc1ed03353be666d8b9095df2bbc6104ef788fe253277acbb7173e0e1423f84189de7026404a875e9de323a447788389ddf07c40994eed89ce156a774c1f102713a4e3f38c2280b302b402c4af395e62d641ec8b3895e70fb41eb8b3c95df211460f4aeb981e1b246004ad7803a0d3c17c806d002d1bf637e86f115ad2b9e51386c915112b8e03c819a95bf011c02287d48ca309a448287bd0ca20ed256dc839157e21da55bc22f156d2b5e35786f5157e01f2569cd73039e2692567c46d07ae12b2565c4e5158f16142664abf90720c7c4204abb840a0fb425a4ab78636094a559c38508da0f5c6494023953a008a556ca85157d2a965408aba954329d455b4a99954a2aca544ca8d155929665508a5894ab2aa452a4a539532294a528ca7d14a1292e5388a4a948329a45204a3f952a28fa51eca91147928e65368a38945729e45154a279512289a050ca65014128765318a1c808300bc020403794b600da4ffc02513fd2b0e0198e9294bb0d1c7744059805e016202ac02f00a9015e0178056809f0294027404d814a0132028c0a500a1013e01c804e809b00e4026405180720142050ca5d0141006e00d80a0803300640504017802e0282011cae700452afe567802295772b2c0114ab7957e008a559caef00452ab656b802294b32bac0114a5595e6008a529cae300452946563802294972aec0114a419566008a51fcadf004528f656d802294732adc0114a2b9586008a513cad3004528765568022812f025c0114095812a008a023c047004501160228022808301040114037806e008a4ffca590045026604c80228087010c011406993fe01a2007c9ff001d27564ff89d4938727fc4e1499793fe265a4dcc9ff1371023651c808c931328e44c44a139472284a4cfca4b133d262e525898a930f292c4c34a1994962872508ca4b1421281e5258a06932b292c4ca479794a21e5a312ca510c49260e528898293b729444ed49bf94a226fa4daca511369264e5288992871f29541c749fb94aa29024fbca55145527a652a8a1893cf29544f449d994aa27624d9ca551365277e52989fa9377294c4f349ad94a6277a4d5ca5313751e5e51e8796934728fc3cb4625944e18921c7c9f7071d02364d6808c933f26ac0464069934601a24cec99d00d1262e4cf8068801f262c00749899312003a4c3c987001d260e4c1800e9b230f7c6c84d2b803634aa64dc03b1935318601e8c609cbb011c72e4e1b8036386a4bdc02b12f5366e1f18d9a998721ec6614d178f1a345a72dc0471cb53a262018e88930b0f544c24ca9808e32a208cc03b02310db6054836c840f029c10340e78052039a074c02901d108fe015823e848300ac120423d805608f208dc03b0235045e01d811684eb00f413a4273807a09ca13bc03d04ed142601f85088a1b00fc286450b807e142a26cc02d09b1136e01684da8bef02ac2fb404f804e013a026c027009917ee05585fa8bf302ac2fc4051804e0142072c02901c93a4e18d8e929dd302c47744d378fda34da6a2c0471a89356601a8d589a0b00d4682461181661842295c0470a55148e02385228a4f011c2934529808e14a2292c0470a4913c601a84f080b3010402c460b8166182a307c0b30c1d1836059860c81f700c407d40fd806203f207fc03101fd0dde058837686f702c41bd4211815e084210ac0af042901560208054842f02bc10b40578082015a655c305195532860238ca08263010c0984133808604ca09bc043026d04d6021813485270114149428d808a0a3209cc043027113b601a84ec820300c4080437981620de212dc03304b5084e0578212852301141484295808a0a52147c045051d13ce01a84f289df00d427744f5806a13d212cc03304b10956019825484af00cc12b42538066094a74ac0311d29391e2d38e4688cb00d42324d91821a0edc1d9825d120636443e94eeb848a093417d497b8f1e1e44007823d12f6294c4eb4ee986320de2773c20507c612ba772c1c70e1e3b8e03d84689dc3160c35b4edf8a421f5276ec58310713b6e2c188b710713b662c18ea29daf014c2b04ed5890a252a75dc05302e5269e0cb842a93373afc449808d134e29544cd8ebb109a212c0344ed385ce0d6a768c1ed08553b3e30d8bd89d9b216c42e807c9d970bbc2144ec9836224ca4d2c9a501193b1e2bb88389d8b0c7c17d4def8a0237ba761c31507353b0629d853d0972136a75fc6df1d7b114c4994ebb926224bc22984510dba01a275cc34306820ec275bc4871d6b1c8c4a640dd81ba114c1ce4eb383620e724d0c06914722682758c7271d5f186c32a4ead838a1e2a755c84512613aa63648bda9d4f13dc3324ea584ba040c1da497f92fe003a751c6c30d6d3a8627b89490e2219b274fc6c91c1128165288a049d3b0cd419983b09d370bd42144e99886610a274bc9031b95280e52a8a029d2b03340db80fe9d2708bc12c4e9180a605a2747c23108513a3617d84289d1713dc3e54e8980a61a3c0b84e878d9224ba742c87912b13a0e13787910f753a0642187aa9cff) (ReplayFast.packedGroup 6 0x233c7bf8ba708fe31bc75c8f3707660ec404680c3017e09a45268905083e209444d4eb386fe3aca150c2a120933064822c90f181d3f563f88d2e9a230dfc1ce841b0832036c0ec8d109347135c28542a185423c0c38b8ad1162a2d8c5ed8c0908e63f52150c2a113463c0a759c43f1d653efe2d08c8493471c44361837f07a31aec0ba84731bb50a861508f0306fe1c8c390871d07a22be45358ab516de2d7c5ac8f2908fe31bc7e08f371e4e3ae40708c7f18ba0e7c10d8fda87a31c8439183d107ce413434d904313462e9423f8fd293471c8439190490902268a1e8c7210e464114821871d0e421c8c34d904b174a11fc1e88c6f086a3efa825c37f08e63f5401d803d07722af27eac3e91fa90a8682582a0a09f08dc1cf4f7587d603847ba504d961a2b247ce4d8386fe10fc6c1504b88e63f4a4d1c0e107ce1c84391837f209202144d1839ea09303841f3837f1f1e331c1cf82371fce00ec01c814885430a845b78b5f1e062ad45358af906fe1c8c390847312963cac21a8fc11af63ebc20c821d060e0cf47f242a185423c0a823c2d910750a863918721054241165868ac917ce0fa47ce42a188e6252c15090438156029c3b94fbd921e308a150c8790e3a1c441bf82a1087e410c20c841b18822d445fc82d902ea049c35d86c10cda24fc37b84cb0bae20ec2c442a18e421c8c34d837f05423f0421a8fbc85431c74390872306fe10d41f084ad095e106420d835f06ca1da434d8fc10306272c4f6899f1c7e00fc0038039007a2b3415082e50a7636a45628fcd15b9410e1f48faea083110c498830b08313d464458f50a07f120c2408c5ca07b17a427e853a9ebb0e147ae503b81e6072281cc3b30206199a81bc5a50c1540d621d8205095d40ce26b853ca0632bfc00b801b0032292a817c13d0edd3aa636c8ea8a05b106c34f894ca0571b243ba41d583aa02fc0c1502983b607440a550278bd213f429b502583be1c6c62e502397d6408648a8c26a03f1b944c58a2ca03b006451c501b803229624c2c98514e5400e4a68ac9161a29fc39087230eea1b7421e8c8518ba400c4a54f6f8dba3dba80cc65b0caa030c08b5017816e187c32b5015911a30b2809c5e90ee1404641082e4a01f00a401380010291403627587aaa017245461150099c7e10f4803c23718f1401630f80bf0cad400e1bf8441067a1062800c909181d3ffe4e28d729ffb26943ba86e10dc610f46b94ffb904a0b927fcc0e30741343e3978d0e9fef172c32a4ff58e5e350a7ddc7211f753f964d28fe518b93fce5c4888317093fc65c3887d17113fbe06f814c9fdb13dc29a4feb8fee34ba7f4cfdb0c613f9e4d28c5d1f223f9c7ed86329fcf037c06b8fe59ae613544bf4fe38a321f527f0c71d1b993f7e4468c129fbb370c2ce86349fb7185c30c897e9fb3269462e89a9130635cc7c884d49faf08c417c4fd5934635ea7e9c4351dcd3f463098bfc9f9f11b45d44fcd824e3f227e5cfc7051219b43a68faa9f9319fc28c86689f8f0a242908faa9f8b05d435d4da1866e0d0415249a3929a1c84391894b1f5e08dc015837f1f8a08ec11b802b06fe1b5c7c88da113423174482889511320cf44d184bd08320e6431a4fc59f823f1430b8631097a24127e2c9871306272c4d48183067a107a7e1c9a5135231746b98f9109aa260c7e0c61901b618ca26ac61709aa18c27dfc37f073a036c5748b2d1e6f0ecc75c8f3702313ef657a8ab10836344420c4fbb99de1db27dcc0db0c6932be0c18caf05c93ede610887d183d3ed6176883a9f6710d47d8c1fd095d3ebe1bf843f1f5b038c1ce4fab8036005c0224fa196e23e846204fa980960aa27d3c8290b2a20c27d2c0b903053e8e025853c9f430fa45988aed08e6252c4a685cd0e463e761bf8473086a3e727cfcc3d110630ba688c33d1a213e761ce841b095a3b9c25780b903460d7c07389b513513e6e2ec8e469f331e4462f4f97912a252a7cac8a30f953e4e26786349f231b6c36b8c849f1f0fa421ec37f0879368611b823b1b413e3630b861912f93e2e36b8f6e8c47188c4c14f89897214327c3c5f510fa236a7c2cb2115ba321a7c1c7eb179535f60258d7c9f0314bc3b64f7f8cea3df609386669ef71e4c7bcc62112093dde133826318bd3dd621a839c9ee726945004f718d8e3dbe2f7876c8ebb38ac6598d2f0bc207c43ae4f6d86d612b27b5c127078910f621e8f6984760e6a13bc2ab0552086c13b4a0b941628027b3cc330bea2f3a7b2ca171ae53d8e2f48c869ec30e141eb83b09ebf0dac1f084ac9ebb11fc1d94f5b8f1a24127acc5df0a453d5e3f787ca9eab0dac6d64f5389ca13327a8c36111c13d3e2418481190d3d364c389b69e97040c1e24f4982fe31e27a3c9b513393d162fa853a9e8702ac0538770962f2c5c00d80170032289a7a0c4d9001e282279cc4c10b7e18cc31880db0a5e165c79c4f3f86fe2412797cf2f03013cf64c189c89e77073c05f81a303013ce626c8a01141625f43c8850a9e6f26fc4d44f359316274a799cb7f0e262df2798cbdd17b61c4c5ec4f2f938e3172796c61b0cad3cae1f783e516ad3ca679483dd07d22dd2794cb5707aa2d62793c38507613c96174883c9e47305c3648c089e431d5c3ac801a9e3f174c2ee85609e3b11b421d84ac9e370bdc69c4f198be617b46434f179772))) (q (q (ReplayFast.packedGroup 6 0x26ba8dad193153146ce6b28a98a3631c4c6e551af8896358a8d6c71b202546ae223910aa353258c55451a7851a1f528d2c23b1909468e44989a4a343175c3ea4487890e0ecc0ee894ca33f02e40c0519d88520d3c17d519b88a2429a8ccc48702120eca8cbc0350066200c3d5519582ea10aa4fcc98b13f1464e4878a90a323004400a801312222a928c7c6e1125d4636688901ea31712ec2b75189822a195a8bfc19722fe1b028c3c7550d6d461600a8075106616228c1c1970d7546060cb86bd22ff20dc218517d80a205228bdc0e12211453601a802f002a004c00887d70fb645328bcc67502613ece2388fb29d6b120c75a5177896606ac256517586c63ae447051738b2e16646e345e794d22a345318a5b006200bc01281f7040e05ac4e689cf0d16269464285e714f945c68b784af035a06a46e1516f836606bc6e1516d8cfe199a8b5c25d00e600bc019832f04ca09c41bc8a6d152a1ffc168516991121c844a4516786c63ae446e51658e5e34328b1c43b126145863898ddea2bf20ec529515d918202828adc441126145662fa8772a2af11b453c5155862a321a8a9c4851d72252a8a8c2f51075453e23c83b0a29b1574528514b91463faa8a4c103228f07dc0b451458d76289a8a1c073005e00cc16982d706920de2567c36b159d45063708c78a27f14046f8513d8686321a89dc6131b9544e60b4892902d544de0f486baa26b176435f513383ce084a898c86310c201f2897c2690f1e0ed4896c113130544ae03c807710e944a6282850718bd449e0c886bea24b038431a51238c121582890c4c70a55447e0868b54a23b10c418e8468a23710ac18e8430a2330ce411182e2a22f0dac3f388e0a22b0ecc87f8477134942ee498892f089e11342cc90baa22724041cd5111891e10a2887cb1b0032005c544510d8d761b040e385a900f9442e01f8c8522054426220839ca20f1d5c45f8958a20b07a409851038b9244060ef8c5ca1ff0ecc19f83b4a1fb187427c8658a1f703541c1839ca1f3201c029855e99071e3464150f78032006c02150f58e56350a879c8a30f9943c630e897ea1df02ac052853d161143b63958948a1d71c9c5f850e9898e13b2870c6150d4d41b64b58c0a904b24444124a6ba04641b46638b6d08e629aa861d0e3083129ae870894d156a29ac57c844106fe1dd485486e10dc6321420d90c31a26076462e50e787c6039a871c21d060e0b92870ca6b15f21d8c870894ca163088411e4cc7a0da42c478190e308e60f8466350e188820dfc3ba89312152438420d884f034e407a663ccc71ffb242458e4cc7a0e6331c3ba86e321521b844d089ef088224c4422837f1ffa1064861800705c943960708148a1c711cc5948a9b21c60f84220877512621b84371843d1342290c429837f21bd438e4858be4a0e7242c83950e188820dfc3ba869f08353ff6220837f0836430c68981d91ff9437e20c881d129543763618774a1b71b8c3708f4ea19b05fc0bb80e6a0db408c866906d12d22dc286cc3630959435e1f18d62a1ab1e3c48250d38a86131c27749af935e1cca836d0cd204625a48368c3ca1a3132c2eb8522a19f14045e150cda162432e5b8890f16cd432651085f6a18f1d1c3a18faaa18b02ac05488e0a1871204860c88b129542fe26b8534a17b00fc01d8658a17717dc85cc06914493fe61bf843f1ff132066408d72946f267c62e8a370e66185464290b789ae1b3431850b192e20f848328473213710d47b65065921e3082635c67718d5408e8118b81213642c483250b58a0242ce3dc88ff0ca942c668086d912162dea857c6dd109e24ba856c6df088a24ca855ce291ede35ca854c443214f21444985065a0ca426a852c3151261428e4268930a1430e3420d509f87da427610284b2a137408c84ccb8d212f243c5c150958cfe3df2849c79104c61eea845c4c90b4e13ba811c2a12116306c8319022a123140429a508f93262672846c46f08e2317a845c2a1184e0a844878c44a11317cc2cf88daa10f1854318508589f24202834c0b70231400e19a82a885430a848019000a0af415c103501184524042833c84f11b5400e834900320ce418c5af5003a0d2419c239906307c23afc801508387ce358a840c61d0ca941fe1b3885111b941f60558f18a0f705bc0b881bd042541a61509069120e2dc2834c2a120ce41a483cc909184941de3098654a0e3012c838506992ce41dc8369068898313042855077a0da1a6c5f28ae5165211cc21a83e1129a252c68990759f5e3442839c90917bd41c67d1853b09a61432837c839127e1ada836c47320d710d47af50699b72301a833c90b0541416682c86b685430a84832c92b12e5418e36c8774a0c31b6c0718dc287a326ec17242a185420f444888c18a0bf17c442388da87a30f44781505d8ae21ab282dc25d1a3d41660f686bea0af267c4e9505585161f52829c1030291414626086549f430a141e14f9d8f9630727a2c1b7019a03ea1e8c2a107a2244462043d18542189c1e88fa0904b245461243d18e2e1c44150837f104a2d8c37983d0904b20941f587210e461c5c150862708e63d145688b151f3941360258f898a763e2429e4f458e220dfc37986bb02ea376a562c03f00723d14562504b84d23c9a412c71d0e421c8c38882a106fe24445768b3116e225bc5a98bfb07d2) (ReplayFast.packedGroup 6 0x29d42368537150a46e48eb8a6894f3274454680150026004453c895b20c62a6253cca75079e10d471f8537150a11b4793821b04ba474c1be8fad13a22a34309862714c6296c01780150026009400880330d2212b41ae830d1d3a0a647e18a6d0e360b4432a87ff0a0e28fa29bca750a6e29e423684351afe07dc8f0453794ea00540098011237229a48f9868113a22a3454e812523ca2a0404d839100e601c470081eb03da07840cb8a270d8a2a4429b8479155225648a6893d08d14536039801308520bec4878f19914a25e229bd1b914d247cc34089d1153a04948f28a8114ea0f3c5468fc1072200c40178169080a0a5c1be8fad0cfe29f40e5864d076614dc1d84e01a37229a44e88a9d024a47945408f190926380229bd1c7088e14da78cca9d01360e4453a807300e2004c218842b05f610cc234914d08f23c64554514da37229a44e88a9d024a47945408a75079e0df4546839d01b60e6c0e5864d14c600948e083b3095a07dc08c830d238e3e444de4f19a37229a44e88a9d024a47945408a75079e0df400a8013002247cc3408a59151a0e7406d839b1f5a027403a867f0c1629f40e5875912b225740fa8879116a008c0fb8a3f0a4a45342fa91c1096a3a0c88b91751e3147ce8dc8a6913a22a740928071006200bc8df51c194ea0f3c00a8013002212bc6bf8433238147960388031005e19d48dfc16b2266199a54ed1b914d200d401880150026004454e8aa50cea244432591bf15312a7654e8e01955229d423c89d1151a19348dc83cf1d6e252c68991e51c0147c63fc87cca3cb29d41e7837d1d7211e44e88a8d2372298c52d80251e6e317406d8f91088e0e728d9c4471f213806326837d14c6296c7e08eb71296344c79b4a9da37229a44e88e010e9e46cc54e8a80a36701c401a803100ea19d4488870b0c952a764e88a8d002200540098e010e9e289c3888071042646e453486c50eda17948f28a7d1bbe2a744ae91b2a3df257454c51ed885647ae4ad8468a3d30df41e78da2a3cf0bd421851e5806a00c4017867f02d6198c2ad5193933a28464ed823c8a6f298c52d8025023226f44e08f91190a265450885ef1f16135c26a804d12fe14dc13785c90a1938068c98e009e33298c52d802509520da478c8fc312f61dc48f1c5c90f71478632689d1151a46e45348a7506fa0f3c5318031005e00941d9810302d619d4540839b073a12bc25691c7061a02dc0fe8f91137a04628e3c9d1151a29d41e784af03fa12b432691b914d20df41c88031005e040c0b581690d0219d42028a81052e3f0408c89bd07360ec44ec830d043608f2700c9d100e2084c54691b914d20e4403980150026004454c8469238e380433a8a8123ab1b646b24e01a37229a453a837d079e00c40178e0102d540e61be83cf076527460398071072240e423491e11552004400a801313a22ab43a291b914d2478c8e391d4a2bb22fc8ae51c794ea01cc00a8013002211ac2368a2b0852471c4ac51e38cf600c4017820d024a05aa8eaca7506fa0f3c0088013002a40e454c91b914d227445568e01089619ec018802f23a947860088013002a40e454c844b237229a44e88aad0cf629d41be83cf006200bc23c83b30206475281cca7512be2aa40318a7512be2aa423c91b914d2004400a801313a22ab433d837d079e40e28efc34f1075477611391db93c609d28d4c2f5108145561ac84a093a327448aa91a8a3b30bd42488430a3af0f3c018802f238647560b591cf83ee12ba8d2c6cf1ac9464623a915784ca0ec2819c44b095927468c88a8114ea1d8c8dc8a6906fa0f3c00a8013002229648ab868b14fa455455491a51f5a474c8e784751d3a12cc10389cf13a2264c81951d386fa0f3c23b81150765473e8c88a81002a004c0088a59237229a48ab868b22aa2aa48d28a7d0c260e445318a5b006200bc8e7899118ba13f432a86590b82040c29d804d052e10143c48168a3a3298c52d8025200f08ec80351cf94ea0f3c1be919115020054009801114b246e453491570d16455455491a51f5a29f43098a6314b60094819898f1326269427e86550cb21704089853509ae134c4ce897f088e08e41cd4fad88923eb2819c01500260044819844b239b257c54c51a594fa1f944b28a9ca0670e741cd80db14c6296c01291a512fe08dc11c804d20654696531802509a613e46e385350a7216648d2804ca377296c01283af043646ea8e5c35d04ba00bc01987d7053a0b4453651b58e5e13f432a51558022004c00a8a7523222a041e7847922e20df41d98115236a29d423c837d079e298c52d80250896252c6368d650736344c75c86e122a940ce6429173206547260fb816a9aff0f3c2368d7ea38f0d4c05088bb05f5471643e894aa38729d4326837d079e00540098011020604e40f483b303de11b48e0c42b1455455e00a8013002229d432691b914d20df41e7839100e601c4018802f1522243c54c8469089647040b58103027207a41d981ef0856455a8e0d1b914d229d41e7807300e20054009801103ee0834257846b08da11e45158aa9085610a40ce873f12b20d4c3c282fb1dc202828c8d1b914d2005400980110c4e1a148c88a99237a46fe3618d64a37b00d4018864aa37329d4008801500260f3c1be9193153246bc8dc8aa4a37743f44bf51b9922a2a428dbc94d1a26)) (q (ReplayFast.packedGroup 6 0x49c8c84a69802a004c008890914b2245454085e70046243c54c89171496112c1f284ad06d629b425781f706d20ebc018802f0c2645c4280865902064604534919187f605a28c0c9151502184c00a80130022242452c891714960f944878a9914c6296c01280e1235e35ac08386350702457e37090268bcf2454540801500260044484890f1532245c52583af14c600d40128033230228fc8dd91b9150a184c22591910f56465c3eb8801147229f42808d690cb2077408191c122be0f2c1e3846b081612b4257917102760d941af85e7040e14d44e784d71909457e00a8011002628fc12e828f06ae1ef41a7878d22bd470600a801300222454540890f1532245c8ea8a4aa37b23a44ac51b9a37246ee00a80130022242452c891707ca292a8dcc0150022004c48a8a81121e2a6448b8a4b075e00d4019844b23221eac8cb8801147229f46368d650b421b8c36c86cf151a289c8d68a4101c2420c87d83a3120647448d9c4d30c6946b6093867b1a3946ae2478958a32300440098015121e2a6448b91751495460600a80130022243c54c8917149600d401987ed0f5645d64218c6ca2d70d54147514d90f63722538c33f14e12a56112821b073529c619984ac875f0ebc54a8a70a2930e2430c8904a27316fc2fd503d840a374c3b985c10bf1409e2698c789ed3040c12e83b69cd31b644994a9d917622f48c080a0952b245c5484a7592322a92503c10d076d274636789328a6f18543678632875f14dc54289d1151a0ebc5548d2314e9265644187be89b70dac230c5f511c10ebe1c889d100220054009846114560ebc26d91b914d200c40179139075e14dc542839100e601c48f591c289b701cc038821303ca07848f643af802200540098461145627448dc8a69072201cc0388031005e136c7b4846b075e2a944ca917502d5265626d8011002a004c1d78aa5237a14dc542839100e601c48e1894108d10ebe23089d1151a29d429b8a85079e136c7b48a9506fa298c52d80250c263eb41d783b51b9a19647349025132a2a7406d8dc72376135c8d5839a875f14dc5428613002200540098461145627445468a75079e136c7b4846b152a474c8dc8a6906fa298c52d8071006200bc012810302260ebc0b5902703ee084c0f08e570ede10ac62e8433140e3e427b4ca7513a246e4534837d079e01c4018802f0766040c81e816a952b29d48dc8a6906fa0f3c018802f08ea3a7487f84b30206472226dca750a6e2a144e88a8d079e46e4534837d0722136c5408a95052e10147b4919114ea0f3c1be8537150a27445468d971f5a474c0088015002611845158a6314b6009462e8fc31f223214004826122e60ec41da90270ed93da63098031005e1c6c72b91491b99365e2238f68952b14dc4e884db0d2229d400a801300220f3c1be8a9508ea3a741d884ad22d6112c8f74a9594da29d41e7837d0a6e2a144e88a8d002a004c00884db15023eb434891d308c228ac039802f006645341d983b1022609746c98d97043609bc1cd8a950866112c3ff8a9905a2257452e837922b312442144d978c26298c52d80251f861c6c32a91290a07140c6cb82749b27111c6c9839aa29b14dc4e884db0d2214b453a83cf06fa2a14546801500260044540861323a611845158a6314b600942358e6902260ebc813865509ee453451f91290c261e44482514d951a00d40178015002601d400887ff0aba17943b686d90d8a2a64513914d0eaa1d4c8ae80a10fa70a043e9514d92b2257445f860ea04f11ac5318a5b00e6005400980110e221c4c3299025144e2a746e39027152a25648ae88c1116a065c17d8430a04f296c01290270f2212f44bf50279d0a1f02734ca75079e0df429b8a8513a22a347d6861323a6298c52d8025076a373432c8713204a1c6c4e389a9030a283c0648a9d1b8e12e4630850a953b298c01287671f22111c503cd8d073526565318025073a46cc6e140c981b6032226dca750a6e2a144e88a8d079e474c8dc8a6906fa298c52d868914fa265423a914d09b6002430f8113076a195c32c871b0a02476c4d444db8c4e298c52d8a9d1322409462e804d0bd213f48d690270eda19548ac859d0c3a26dc50384da953b189c5318a5b136645648d68e691539456610184a501ce0e7254ec9b30c4e0054009801122b2039c54e839ca2b30194224839d096a06c48ac836ca29b29d44ca84750a6e2a144e88a8d23a646e4534839114c6296c018802f052e10148a6902518ba13f48d691490cb545361c88297080a004400a801308c228ac4ca846b13a246e4534807300e200c4017914d020605a48bac21303c210ac4888468a29b26542358a750a6e2a144e883cf06fa296c01283b521fa09a41308a9512fe187c32b871112b222ac4888978932b29d44e88a8d079e46e4534837d072201c4018802f0766040c7008995052e10140b4903d83ee084c0f281e1238138062248203095d26563138015002600444ca8a9d889629e64888a98932b14dc5428a7506fa0f3c4e88a8d0766044c1d891d32372298c52d839d132a12b2230ca750a6e2a144e88a8d237229a41be83cf14c6296c00a8013002211b421a8a79154a11843448a7d095e080c0fe8e3f073a3c9c1d984ad016e0a644cad1cb1d3a039c4d889b7134a2654026903c94f329e4230c39100e601c42068461086a) (ReplayFast.packedGroup 6 0x24bc42188fca493491c5578b231c1a196c27b894910f21f2a923cb1f1ace2abc5918b1f0fda2cac3f98afb0fae33045858aab014602440478a610126184c32b8a9d0cb2475c7f087311c1a2c5c58d86c30dda18c459984d70a5e24cc497831722de32147a88c5ca48b1b0c20a86e916361c746ef4cc199822c7a6ebc3cd07e6375a706c0b3015e1c4438e878b163533065578b23016602b43f88cc10ac2158c58784f7099e184c05980af0caa1c4438e8b1b0f161b0c3184aaf8c9a02cc0569247248a2c7c7068b0b155e2c3c309865509ee15844008de71655383655580b30162028c53085011ad2196c85988ff0c3e187443c8883111a225c4a687bd16562c9c0ed88571eee383447e4aaf8f5a1934557880109d62cac7028883216549163269245248f1eb405980ad01261f5c3ef92411615491638e8b1b011e02440498727162e02bc38880b30f161ba458786130dda2ccc361872f0e622aac0518a610c62133c7028633125e24cc0d7859f062e321462e88990f7e0cfc4a552438bf21dc2920c5612242158a91fc52b099620e291ec08d13ca09ca91dc43b1721116e22d8428a4732e445e08e27177148de1e3916b078948d617b883ea467115c22c807ca46326345274c8b90660ca46458d38a45f124445e8958a45b0cd48604445925e24cc42784451ae50e5e18a839700d235cc4828a450442214c3c9897ca457134c31783a3073a0c5410f838318f148a63a881950d75188e2db81c700f918863108622a44f22b43a185e29e5f1ab435281d7034e3cba912c7f924470a043e652219ede1db43b785e90356321a90fcb030032005c00d8aa0a43b24cc3b3c767095d486e4a58d1314fa0cdc62e5219977e39345d352158f9a48543e552178a26011a90ac5130512011a909d149070e260a908c069241f29144295135a26a1aea50cc5711432272a520caf70032006c00b8a40a41b0df41e783b0a417080c36d876e81f7070c07d520990f62e1a903cbf320962eba886c369190d420625c90808023004488650c78022431a87bc01121ed44c600891309f8f00447e34fab80223eaa7e5c0111f953c3e0088f0e9e37004478d40978022025a779c0111de53c360088f0c8dfb004437e409580220252021c011008502660088098808b00440224f0980223c22023c011008d2b7e0088ade90df0044437470180221c0269cc0111a713b360088ecc99230044648407d802201f2646c011191931d60088c74991f004464752058c260df4482520390f2209a900c1c7037610b28ffc5b509dd47f63938948a3f71a240b551f98b4e161a8fbc32306f147d61ae82d0a3e706e40cd51ef86020cb28f6c31b05f1479600891e4a3d70f546f651018b8244028f2c87911062b7c51f51e18e6211f44a751df889624da8edc6090fee15728ebc6590b92195a740c0e107d60e8c11a8e8112614546008804500860df41bf8aa11c7a28aa548c10d028d00460088a90a27322e48a84fa380963e8c89c8538a3a307a409951cb8ff234d28e4c5011c8b186c72251c78ea2199a8e1c5250cd9470612e91bb82060f2a8dcc14b053612ca8cbc9190815464622791858daa24ca8c0c34f0861457e2399142a2bb04bc1e55145851e0d5c8ef4a9d8c362a728a1c88d129538462f28dfd86ba23f2684c38112f931262f2855c9553040c6844a9d8e4e195a546c205028d2a0667785fa94d311ec8854a6590f220ea531c98f0099296e345855a8bcf1b648d7890318fd0ebe23e8c868143186c389865680eb184c70840738db2371a038c583114e20e201ac613120900ce093867b0cd100be3098658804b1e3c3c88982802b1adc009c5e11071004600a80130022243c54c891714960094554802f1ac900c645d875312b100be0178a69122a2a040088013002a243c54c83af006a01d401986c30db21b3c5468a270e7e256453286bb0d6e0d5c2ed81e90b1246141e288b50f560aec147402580e601c448b890f08d200bc53480150026004454c85e7004624545408a4b14c6296c01a8025006631b46b2919b1086213c37186cf0f5635cc513803108fa11cc23d8a2b134a10ac21485bb032e0d3c050402f9212243c2f3802f12e12a161d18381052e08f253ec1d103a62532017ca69075e0f2c00a80130022243c54c89151502245c525802f025e049c52080e10a6e289c3a7844b1bfa2996534895914ca01cc038801500ea1aec35b8c490bb62a742c4402f802a004c008890914b2179c0118a69075e0f0c53e8a3f0796040c48a8a81006a00bc54286130cb2373427b85010e2229444ac8879228604cc0af83fb0ab628e42f29116a28700540098011122a2a044878a99122e292c1d7812303d229040708d6b0a6e1b0c8a24a7d94d20ebc1e183cb0206242448a8a81122e29f454286130cb213dc3e887d50fe64574091840a94fb29a41d783cb025e45743ea866312b129a62358015002600444848a59121e2a642f38023122e292c53483e5089629f47b68a3894fb01cc53683af005e00cc8a183bb05a129b61a5837894d311ac018c015002600444848a59121e2a642f38023122a2a0448b8a4b07ca112c25684af06d60da40fb8a6d0fe6201c51f8a7d14d22ab40188a41235e43ec0ff83811206245454080130022005448b8a4b01c2243c54c8a6314b6009463f915f0c6900c61d78031005e)))) (q (q (q (ReplayFast.packedGroup 6 0x11dc25752159556028c23c921b095d35be55580a3095a11d423c847718ab2634519ca3b0e69236689e8d7716662bdc48e808f0122024c93386cf162e1b8437186c30c26193431380b3015e028c5308d6f120228cc044808b23ae343c7fb8103166e259439f8b2b0f16429c34a8069134232144ce8a0913fa264446c9215126212b425a884508d6315409e8b27078a18d420584cf24e148568eb81031fee112c4968aff11be49d42e0865498ab0eac2358489078a0dfc1fa8afe91b314b4480836b15f6014490a893111b249e458f927d09ee201c62a5215894612ac90a5279908a236458f8b270f72201c59188b51a6948560a684af01c210ec57f8b0707ea38be24783c4946744f46bb8b3315ee247404780910126499c3678b170dc21b8c36186130c9a189c05980af0146298490a89650e7e2cac3c586950a5a429c64289911466042c0fc86570296077c7178050a14f11348534a33811e02440498b170e7e25146bb8b330ec62aac0518a23146631742fb873506c6195427b9279222e238457d87d70fb2315662a8b22a4f321e41a189591bf312b42478df8a42b44f46bb8b3315ee247404780910126499c3678b170d86184c32686271556028c59b897104be49e43bc8695250249cc9378c5d12962c8c19b88790fee12b490a843b192e2c1a940caf71aee2ccc93386e10dc6028c048808f14c2024c642844d12620c5458f8917206249fe07083a2a4fb24043098aab14c21ee43dd8505044a49ee26c8983017618d293cc10b0e62195a93bc85112620c3c46e52758a0e16fc59191171a5a2bea7fbc5cd1fed49ce55580a308f611f462e4d6f9aee2ccc57b91af1add49c65978b2b016602b44ac8879116a2c8c3ec87bb0f72097427b850107862c2c1fa855d122e2042937caab01463fd462e926d88f649ae44c894a99af1fa402583ed19ad499e89e8af71ad635ba89ed13d1c6338c4597513d963e2bdc7078b131aee2ccc55580b3015e028c048808f14c2024c93386770f161c443a2873b166e2c5c36786150c66037c31889d1125e43843528949129a164489e526796162bdc9358d771666499c55580a314c2112c6a38d6518da135c371922aa27b0c5c0eb85c722793a062258e80a4d72bdc1f59266a4d311342565267922e2bfa932c5c10b9a236a931c479192949862c286b6a4bf1fcc62a525d86d612d292dc7d50f960aec40b52598aca1ada92bc9cd040d495605980af0f161cec12f8b129a8f0fac6b180e11a8d494e46a84b0a4a30c44256524f87960aec1e25245833210ba85cc6d3125d3b262298ec907453a9685c85f89c1b288c2fc4dd78122023c04986d90d9e2c6c39f8b169acf1b3c4974d558db23822686c1990d7d330643c88b511ba2114593479781a618ca058c3ab0162193420a891d1ada1012058c0930122023c32683ab082a100481883cd0f2e02c2557cd550f9902c61be80b1015e02b48f5839d046a034c1688ea502d529a6225839c8f2f112c58f890f1665105605780ad011e49321b0c0b1015a0a0c1fd82d484bf3304585825f0f2e421212fc4150fae29a40818aaf16462c7c3f98afb1bae493c3f68b2b19822c2c05780ad0122023c049836101a605ac57b825f24a640c40708d6684bf33045858aaf1646105458f87ed16561f5c53481030fe62bec6eb83610f2e343405680af01a605ac57b804b021602dc55580a31352097c9284797882a2abc5918b1f0fda2514048808f01262474393871d1c1a2c5c58d86ed12e10d8620a8aaf16462c7c3f68b2b19822c2c92284150fae29a40818aaf16462c7c3f98afb1bae493c3f68b2b19822c2c5558091011e29840498dc506c2494c818904f13061e5c30f80c11209494e4f18b0302062aac530925515ee041c025898304be0dac13b436199822c2c5578b23082a2c7c3f68b2b1a1a1f5c53481030fe62bec6eb924f16062aac051925324a2413c57f925515ee042c02589a904bf0d8412f82a8a4ab02bc05683f702e1413e1c0904ea4a72aac05181111352222c23d894ea4a329a40818aaf1646105458f87f315f6375c5558a6112fe26f49284dd7815e02b46eb525199822c2c5578b23082a2c7c3f68b2b1a1a493c3f98afb0fae29a455580a324a2042c02589a911160d844a7833f0551494608b81db039e38ba927caaf1646105458f87ed16561fcc57d8a6919822c2c55580a314c20454089925124a64214686924f18bd494e20a8aaf16462c7c5348103015a02bc0868af702d6034c3f68b2b19822c2c922ce0d0d8649146e18b0ea4a30f74925524f890a222c4a7524b870e09848a74415882a2c7a923ccdb160510565578b23082a38344a48879248d492662e844d1909491e7068915161e184c7458654882b243c5998cc1161629a455580b30162028c53086c3125e24cc4218317082a25344a481db10f20d0c47e8b2b111249144278c5d161e45bc642441594d2040c3618415015e02b4048808f01261c7458d86e9161e370c069816b122e2bdc6b5903094d3491c9248b0f0c26330458580a30122023c530809312921c9c38e8e0d0cb22c5c58d86c30dda18c459984d7125e24cc4a5831722de29a2923d249161e491c557924aa49b05cc0b880cb0271492e43c861316463a2c32c5249a48e330458580b30162492436184150dd21bcc9228b1b16662cac38e894910f2) (ReplayFast.packedGroup 6 0x2cde0868b2f86fa0ed2595c10902952c9e4db80e8964748c44504b1391560a8a585c311062e12d2581c5a10b361dca57fc30f06d92bee390901295571c8c530c47d1299179e1f185e694671c5c66d49218996149246cc6d91a011e5e44588e0896313dc32a4415835a12ba1cbc44b06fa0e721b0c61b0e4e35a2035c06b1ae1097e0d8901e8167140473640b1929a01b60ed865680d735dc59988d900d619ec3458b131616184c05180af00d9028e227806f8dc624ca036c8d900d619ec589861300de2cdc6bb8b33082a2cbc68780b102761d8c55580a314c201b4059898b190a26944e9927324de081c4a58b2311160cdc59584b307de0f6c57d8b030ff20d82059c44d1556028c6878931134a2134428847b163e2c9c595894b1a6e2264591406d80da2364035868b161619ec589806f166e105459780b11aee2ccc09d8763014629844c789cd144235cc103844d015a0fbc1ed8afb009a2c0c0598b231cce0d8423587f916560da46fc40b38fbe1404498853b10a22a02056c44d12620c4425a406d91b201ac33d8b130c261a2c585806f166e105459780b11aee2ccc09d87631556028c53083cd1a1e01b423c894b22e202b457f840115f61fac05780b318ba269464283651bf102ce0518a6106be368425984ad06263222057c6e109ae18c2056caab014629846b2837d0dc23ae46c98c8680db35dc59988d900de2cdc0588415165e01ac33d8b130d162c2c30983cd1a1e04ec3b18aab014602440478a6101262c0c1fd83f715f640c43f5844b1aca31b437186e1245618d44b880db119e0e5c1cd838100da252c2578da120ad01b655580a314c211ec93989a912fe26fc08b90fc80d701bc59b8415165e35dc59988d90c4e02cc05780ad0122023c036806b0126097c5898e0f24aa1e2c58b87110d9e18542588cdb129a2c0c09383f702d611a474a8dea896302bc056879702e510560378b3711b2189c05980af1c1e1a343c58711121a1052058c06f166e11f42588b2f01622532258c0af11b21a340378b371c1e02cc67a878a882b10541ff9246882b02bc056806b02e605c406580fe816301bc59b88d90122023c04987310e5a2c4c7078b170cf64952037c8d9027635dc59980b3015e25944b18b2b165e499c30980b10d861b8c36786e11bae1e2c3458b0b0fca01bc59184151b9a19648eb84f71466077c0e984b106d62bec490825d05062c0c583c3db076d12c666084b109662c1c4ac4a33928a35dc59987631a3e1cd46608a3112b211ac6fc44159aee2ccc46c926712c62cbc4b28b2b0162375c37086e30c2604ec3b180a314c2105443c8ff712b211ac5198d1f214e262c4e98207096212cc583c43b07b62c1c2478b029bf335dc5998763014629844e68d73040e11342584d1f9556028c5308c4786c64432519c46b022a073c581848f160e10ec9298930882b01bc5918d77166623649338963165e259459580af01621b0c0598dd70f161a2c58587e50d9e1b843718613128a04ec3b180a314c249dc6b9899d131628c44c989d3082a195427b84fd146604540ed81cf1606311c1b58afb0506248649087d4988f237449684b0946735dc59987631556028c10389a506c6330446e8959125a11ac25844158fca077432987350bd614ec88b804c80df35dc59988d924ce258c5978965165602bc05886c30166375c3c5868b16161f943678613128a1d8c5558a610a0235a432c81dd082a1ee403787910f1e18d429a80b70b82003c519406f8a021f94309865902061b843718aab01462984269806f1606044c741897d214e35ca20acaab01463fdc4438c5480df1f94047809101261b3c58b8dd70dc21b8c3618aab014629840378afb06d60fbc20a8959078a21e41fb88dd206224b4915441588d637e2037c0af015a0fec0b48e2f00da01bc62386ba81632364933861312c62cbc4b28b2b1aee2ccc6e384cf227a02c47028b22816302c4581841515f60d843f98b1e882b02c45818613015e02b43f3836b0c66034c0b581731982040c1df8d1f0cb102c6309864d015e02b4048808f075602c420a863301a638240b58b27020604e445a8659003a13dc3ea82bb051944f646c92671b8e184c4b18b2f12ca2cac09d8d7716661d8c0518a610ef21a2c5858e0909ae2c9c58f8dc31a0244f45838b23116a2564235848f16060f6c8b8927115f60dac25684b3089611344ce898b136a274c072820703a6405a938c091011e024c3f989170f9a40c412e920ca4cf2c4c33d9266a27b2364267913d1c0a499e05980af1626383c3a2878a9c0b02bc0568e051b86196406991b9820605aa89ec963165e259459587d911b235dc5998aab015e02b40518a610cf61a2c5898b0b0a02135c26986550cb218cc08181dd016e034c0b4913d197e1ef47bb8c6115f60fec581513d9556028c53087911266429c4be916f1ae538c6352892f0aca210c41c4d6f88d6387a665c23108612bde1ec837d24c523667188af707e235dc59992670dc21b3c371913d0c262bdc3b18aab0146298446c8b03021a372c32c91d71ade11340348d73133a28ec88a8901242614148dc808708ea1cd466583b6a373028c5558a611ae644541c389a113ca32148858c5d076e07e48dc8274a42b222c76a4d6f821a475c6e58d7716661d8c49880a314c235bc1888069190a28ec90a873503f2)) (q (ReplayFast.packedGroup 6 0x2e3c235835906aa0d447f18b8522862e1c41d8b8326173cd45c7846b22862e1c42b8d1b17114c261a588fca5d740c4975930783de199a982c88d170d49c64059270a60703bc090816ca6030fc459d52ff92d62e2297ec1f325f307ac35d52c183e64b02979cb8b07b62dd279ac9551e6940f621d89d09e9b3d340724f35a12e227a49bc9ad13ad227e5c6889f171224dc2478497092a2ddc81891631a0221143618b83170e31cc48a8b7f0d9e2dea6c8d2fb170524de44f8b89171a11ac4a989371b223cd45bb8493092240c497a903d25e324545c1503d97122e345bd903d1c122e1c5bb8afd14de028c4978843109e20e441d898b0aca160c2c082f713962dfc04c86150d561a9405a81d9030140f65c28b890d861b3c5bf86b718e615945c39209108a1e344134f359b222dd444f8b89171a11ac57e8a6f07a136465ba92c307b62e2a49bcb7512a64b0c5c5889f17122e342358afd14de25e41ed876307a22ddc2498491206240f4978852d25e613dc29085d716fa4bd497e893725f2262c14b836b13a6101402c84b303ee3cd448d88171b222cec342924c9e6b4b0c5c589151e6a2dec6c88613040e045432c4937a2e224dc5bd891524f14bf62f885351706135c97dc91516f54be65ab92c317162bf45378ab9133a264c5c189150fe62dec3e68d9104ba01341d8853925ef134c90952f5889a0da42564937889e105449b4f3595fa29bc48a87f316f62d5c30980af22e20dac32c8d8f096612b408a8207089a3cd2979cb8915fa29bc3e587d504ba0ec44818387214e2e0c48a87f316f62d5c05180af06d6267415289db047d4bc65bc85170f964b8e3f88b82a07b4b0c5c587d70fca1f2c28b8b7887a310ec1c28d0122c642a4793841b083216840d388451ae629c411183d0913f254c5c6846b12ca2e0444f8493092e40f244fcb8d12ca4b8c44f9030a5c72e042358495092240f65ba8b77070a10ec680841b0d861b240ba92e2913f16ec4b28b81119e2e344a2846b25862e2c57e8a6f15722e0c48a8b7b0db234045bb848f16ea0f6c9788b87014624cc4978317109635cc4ce8c85138a285c5238a2325e640f447f89030c2e3e341d8856f04d6088c137889f106140f64da86310c664bd400584d3207a039297ad21307620ecc48280b7044e25f2979c6150a6e467c2b6881f242624128cfc6ab0d4a07648cf52f180d624545bd8d0116ee2bf45378857107620e417782f70aca160c2bb858100fa292c5bf892f034202d430a89d10d561a94318831703b206042cf8ffe9db33a1c4978ed916fd4bbe30992ed870a2412975c7430e8e40c2974c12b01294b9e0f780d0858f01ac1638054a5cb100c75d52e38d762dfa970c5cf206d047608e8094a5bf336c5c752dd83e207cc1e252db86320dda96cccdb16e903160628180a5af13dc83b52d58cfa2482969c27d05a54b46095819501a14b3e33c8664a59b0a2c3e652cb80d606640c881970b0615f42c2903100fa292c17992c710760d6478992c9864e10a232ec731129a076c32e52c780d616142be8191033201f46458096a58b20ec5c352c3921a24245c152c18e7a40c295fc94d12921a941a185c71ac14af67818b76a5770a1c11952b9923e1f3295bce09170d4ad65bb838516e94ace2d48588a5631c4c3b652af83de1262956c6c10d6e06ec0cd52ab8ab2132c29552a980ee1c3a953c0cf03354a965ba8b3b16ee4a8e1ec846d20694a866b28b82a53f01ac00b90f6a53b0d4442045e797c22e1460885e7169548265c4920917092ffe7548bdd0d9e2ffa94dc909120e309294cc2f108514a5e2e785a50c1d4a5623286c10d6e06ec2d9870ea52709fc1e14a8d81c20f8c5465291842608540de805302dd4a3e03582f51a714a36177928b838611a2944c493086a2efa943c8d509594a161ac88c6a5071454332528180d6006400d8017153149f67e98b52a4f3210c41c8aeea4eb0d2c16a527383de3282938c05305a9498e1ab808ea44b04bc333408f80d6023a79cc06b0eb23c8400c8017243e011402183ca9c7723fc79c4cc7852e331a6b1c3eb1ac529ae4a28a6a85430e4415048c587b2498a461c3d31c751c26461809f11891c1638280790e11484e4809212998f251466351ed8fc2378a894c03f225129ae1c88a6a854325141504f77807a3dda8bdc37f22f546be1f891ae9f0b2a4c7c251d187c646ba6cbc3e11b2d3c563f58f149b6b1e346da5105915e4892880c0ab2201440e01f9102a02322d43ea4fd7861640427d5c34f1fad24862eb89209adb08bc8f64d29819e4412664c06b0032005c00d8a3e9667332458d4b1f819e474258dc06b002e006c00c8ade961f2dbc1418c2c812703bc068409180d634a2047c0191f5501ae049808f012201ac58d8b1f1ada40c4487891516664754587526f899e1eaa933c793201149562258ded879e37b2929ca7d2441035606a839e8f2f48b43cb5247909a212c64352318fb644fa915c48f078544f609383f7078d3e1e3f48f86a21b03841e9839ca02710ec5674e2f8e42350a707c47924193816189830f054927e6117825488ab27e422a4df9919e25e26f5c3d5076a0e7405b80e69baf26dc0734db185ee20ea6d0c10319a535de13d83c29ae311b46d84d378d6a10aa19ac4af096a0cd41b64d1f895e12d4642833513e60db2660c90b12f1) (ReplayFast.packedGroup 6 0x5a00dc06b00353c860358f2090df01ac4374e5b80d6396a380c06b0e0134e60358d389d9b01ac7664d2b80d634aa648c06b192132a60358ca880ab01ac02a405780d6015a650c06b194101f6035807c991b01ac6464c7580d631d2647c06b191d4dae9b48c25120e308a9b4c90f121231029b3d2c326cb2e2c48b8c22a6c7185c30c8c60a6c301ac214842b05de064403e535f8fee22b49aec5170f9d4d6e6058d0b18894d66035808f002e006c00c80470f9d37761fd8ddca6af01ac37a86f100f94d561e1815707954d4e1938258a6a333b43a2866f025a04bc4ac86650bbe4a7c9958353086206e40ce534f87f63daa9a6c3e321f5406e035801b20354d2e4bf8c850702365a9a4c479187d4d1e5cd826918214d1623c83b2a6870f6c1e8523380d648ca233c1c708cd4d064d989cea67f01ac3fd855d0ab21a3c02a533d88da0f4299dc06b18ea20ea99cc6650cda19fc098501d80d6006c80e527380d60f1c3e892730f994cde3a28978a66b19dc4bc53338bb64cc63608cd30d6e4cbe0dd8ed8a65b032c098532b892210a41a989589da307cc76846ff86ae0a3237dc06b0df61bfc03e53298de21afa4a7c479129d4c9e41f883906a60be2992c06b0032005c00d8a2aa64711b4990c3db1c254c6e1a882f88fc709a43f187bca633175c2658586a62f1bbc35d53118042160417d530b80d615f403e92f98dde062c35d52f18ffa1f3265ec7ff19794b2e09683caa44f091c789520f8136027c291801f026547fe46089589db307a4953414fa12e053a151c5210c02489a0a7c2a31e6a2e3c2358b8d129a1c449078843125e1b0c0a78b8722862e1476c85210bae2df435b8d0b16fd3b6679a8b8f08d6252c0a78b8722862e1490788790f961e645c1414f971a3cd45c7920f108624bc361846b129a1c441518ed91702053c7708b7e829f2e3479a8b8f241e210c49786c308d6253438882a3013a342c6b38b7d16f6245433786670cca4a0c28d85d123fe1e2c325814f037a0842907cf35171e11ac5c6894d0e22252c43c82a30b762bf45378ab925e22e1c41c85830bae2dfc68587170e5a2df45c086650cee19bc33d8b7916f62cec30a8d6713a24b2c29b80df015e0c5c62e80691116483a978d2c31e6a2e3c235894d0e22252c151914310fa2e145c492f116fe342c38b8b7d170232e429086650fda19bc48d52f197064b0c79a8b8f08d6252c43e8b8922862e144a6871110f20a8c48a87ed0f9632e42eb8b7d0d6e4c6c4b942a39e6a2e3c23592f91086425c5c6894b10f20a8c818931906a22e2441d92eb908a2e1a151cf35171e4bac961846b212e253438b8b7f0e22252c43c92f112364be4421931116fa1d8c15181ef03d619b436086bb1242132c2d4870f0b1235640e2883b25a2292c17b822f16ee1eac3f99022a5f34bac9788b7b13024262975d2f11e6a2e3c23592c325d62dfc9909097171a246c4a5892f10f21b0c98b81eb206202441a8930b10764be47f85321a12e210c9758b7f17024bc479a8b8f08d62bf455c8b8d1296344c4a688790e224be45c4884511162e1c41d83512062072c0f5898d0d7628ec98d8732a5f34b0c79a8b8f08d62534388894b10f24bc448d92eb16fe2e04151931903de07ac97c86bb0cda4c6c5be5319a5863cd45c7846b129621e4978891b206202441a8883b170e450c5c293078fda1f3297cc06b013607ac36086bb1242132c3778d590dd61fb42c4807d0f5620ec1778d6ca5d72e041518b7925e22dec79a8b8f08d62bf45378ab91a161854689894b129a2df439692f925d619ec59d9307212e2e3429b89d1015e4b2c06f831718ba01a498c5307a5e24bfe5bd8d6721314be679a8b8f08d625343968d1325e22dec1518b7915fa29bc55c832f18ba4264965c6150d9e14dc4e880af125e0c5c962c1af19094b0631d86ba85473cd45c7846b260e2df46858b7f26222e0497c92c50dd24c5c4a581eb206202441a892c110762e1c8a1887d170a0a8c5c452c19e6a2e3c235930716fa342c5bf931117024b14374931712222e344a687110d6e2454960884312624bfc965931f88762dda97fc5ab10da391c2c48609099623bc2ac52c5a60e2df497c931117023cd45c7846b1a162dfc961931b262e07ac818809106a24c7c48d89391e6a2e3c23592ff25894c7e79a8b8f08d64c2c41d8b8722862e1498ec7f10f994c2e98587990f9a2e1298bd3170d754c6e0358b7b1e6a2e3c2358d0b16fe2bf45378ab90d861bbc37686eb1b8e01f45c68303129624bc689894d1266167c398916f1ae601a44d29319948a222c44a8852a62f3cd45c7931588d633d2960d30716fa4be49888b810d064b0297ccf351ade2e3a960cf35171e11ac9838b7d1a162dfc96192c1171a246c4a68711262a210c9858799125e2e143e686c325f2024298ad2c31e6a2e3c23592c1129a1c4448d930716fa4c445c0868b1a162dfc98a8b8722862e143f887cd01221dfc97c531580d64c445c08f35171e11ac6858b7f107620e41a885850afa40c40f781eb0d761bbc080807d01a20bb452552c1a60e2df49888b811e6a2e3c2358d0b16fe1bb449c92ff170e20ec1a8903125824be297fc94b10fa4bfa989c191085d4c4679a8b8f261f11ac698530d85de20ea983d3070cee3cd49618b83121e25ca983d30d206207cc983530d9e6a))) (q (q (ReplayFast.packedGroup 6 0x740cd86bea947125c24a8018913f027404f849e836f06dc0cd42c3813a0b0c04f889f093d51fe8118bbea26b2ff46188dab17ad227ea3f82c30ea61adc89a857502ea2444a5184eb1232227c23594a9984a529e5da94a586fe353aa51c0210f3a13baa50cb8516fa2e1c9188b78a8ff1e74a3f549f86d621ec9e0549d82de05c40de80fea9371e343dd549997ca184c5fb549797c61e345f05347a68e2d92a4acbaf0c262eb2a49c5550a861992a3fc2c3013e0274010801d09e6119403c819b0d7a127aa36d46d17bd1af63a986bc85871e74a3f890b0585523e60f8bf1183a2f2ca42c5011b690b0ea3f8911291e0b0ca429491a62a309aa47c2c328fe2444a42802108d61adc2ba858309de1fdca46d489184d522e61a914318595226a43894aa02b405461a5487983e223460e548580421d4c638857509de1fdc405848f08d6246444f8c1d18462d9c5ce8f2928c551fe3ce947ea907310c6228b8f1e564faaa3fc46528fd52064898972a8ff11ac35b87110ea6517e4a68c268587517c48582c2a8fb31145fd871d183151eea388bf0a8f30dec19642c3a8be242416154618f7e2f3c2808bf48587517c16180210fae13cc23284f100f61fec4069460a8ef307c3c68c1ca8c348d435f842728c2243412d54618466097448392c328c251d66228c371b5230baa39cbf90e3a305aa2fc2c328de0b0c010945f12e151c638e8c0ea8df1cf44bb546d8db2303a161c0210ea6517c161890900421d4ca2f82c312161d4c23286b6a8bf1adc2ba945ea8d7244427842c38f3a0b0aa34cb8516fa2e2c5c48b8719862de2a33c37d076151961f2946386fa324a161c2c3084644d2a30caef18d90b0e3a9848f013a008400e89790d6e15d42eb85cf08ca13bc89a86830cca24643248557084e06443c5813900fa08440b7840505920b0c196545f922251763ce84f2a8b7117c03e54598b5a13b2a2bc3cd07aa0f1c90f5455919e25c2a29c599203d363e6c780e4a8a331841d8544f80fa15f4786544d9076216c766944ba4664c4aa24c1ef03d210c2a23c1e9019e04e2a22cc2f0d9e300aa21c87b0f1a1f643dc544183ba052aa1fc267287b22443dd543b8e8e1d0c9efc01927bd50e689a8e470d7d50de6e386310c2a2fb2a1ac24525a550ce1c68904a863245c5ba542f916a2562a16c27d27c950ae3e587d50fe60a32a14c8b51a5d3d563f28f54a84f19943338521024a4a7a4fec9fd09113d263f987cc82ef05dc7a4542587de3db29d7c519275d508e1aa828ca8431d643ab808ea83f047c205541d892e1d2c4ac541b908a3722a0ccbef178a17d488b541783da10c4768831d05f54f1e9e3875712aa254479c93fd85160f2c9f686631e214f1e9e3801d27b24ff424a849727914ff69ec89590f924b2a9e3d3c712b24fc443893f30cd94f1e24a849712a64f1c9e48b1b01324ff4a0ac3c10fa9504e4e28180a8231b1463f540f88823aaaa06c6712505502e4ae8c2aa81327d419a540784fe0f2aa02c495092e006aa01c27f079150061fd93f8a7df4f643ac93eea7ff09ec8ae53fd8036146c7904129892e04a41e5535d917e4d729fdc28319794fe624b93f782460f228f8c8ab23e14fd62c28838a7e7147c02353f1825e4e9a9f7d3d90eae005a9f6d15d07964b2c9d393e10085457624b915ca7d7112c25753e98a42396c245848d16354f9e93187d0a7cb1fcc3e853e38faa22b44578018a7c3147c3ea53df802e006c52a53dd92fa134c07453db9b2a0d941554fef83fe3fba9ecc12d0cd94f5e94f83c6a7ab22b4457929ea7a7276c4ce53d18eb204bc3e4866ca79f25745fb53cd8b0a4c9a9e5c3f51ccd4f2628f8521002e011a9e3c28900324f1645f8edea787006c00b801915594f0642288dca77f12dc2b853bd9a02106c9ddc6c31f894ee645988b121ed0de616a82d306420de29dbc8bb12b14ed61fa9292a7670fcc0258148854f0fcc02582a6a7631f341458b32a75f1ffc3e753ad8ba2148a9d5c3771cb94ea6145849507854e9e45f88c1253d4e9602c869102dd3c86790866ca7471454335478980b205bc0b487890d214e860b78169036a1e24109530b8e824c2a9cfc8a9126f0dcc47e433984360ce41838936a34722548d150bfa2e642fa4a1c71d0db224cc4a18d30a73b1b3c355539b91ee23bc19653998c2a1b14319539784ba09a489e8b9ca72b1aec35b81910afa01f214cc44b14e212b41cd8d93053224de13a8937047940ce23c87b312953efe2259033095e31b46b28311243606b47df4ecb88ba3b2a9c9c3f107b62cf29c8c3f116994e3e21984351a662eda958c6c525614e3624a91fea7170dac84f4f598f9a3d643e85389887611cc6809163095e12b436986d524a2321490d502d88820dfc8168774a70f22248765385895a0d8c1b588d504e60b943dd890108314d0e2369342a70711b420c538185e600629bfc7d50f9a1fc4291537d8f1a3cfa9bdc7f116654de622f845d00f94dde2b48c86a6eb0a242505373891e48ac4ac83cb07f63bba9b8c94b1a263582928c31724a1492e1eb924aa6df109c98d536d914e22a400b4c8b96ce1f8460e406b80d6322a311c06b0c4500460358010a18f01ac86350f780d643da898c06b22613f1e0358fc69f9701ac7e54f0f80d63c3a78dc06b1e353c360358f0c803301ac00c401780d6) (ReplayFast.packedGroup 6 0x557c4058557036e5232abcc7530eaa549aab6c017033555ae3748d04a91b55ac8de87552ae655b4321943902ea0334a238919080a05bca46556d899e55b2ab9cbbf18822dc45d383dd08da412aa6ec95d184a06dc8de87530eaa549c0db91870aaa150caaf95731236190ca1c817509ce22cc47b9579012e033c0c783cb00fa0d3ca6e5579850a0d6c16c9577976a2e0cabac37f08761072ab9c4cf12323414ab8c4650d6e1cfcab7cc252adb2f7c5f8946d1b8d4ca65f18e691825461e0db956b211613bc278881300f201ec2d9932918e2461c35b8175019a066c76c873f003a005c17f88b306e60d6c15d82bd04fe257448c91332a6305a4a98548daaa25232ab5c7f70ff222ac84584ef09e2016473b895900f201ec994895d11ee25943aa91330ea605d40cd801d002e0bfc1ad828b1232101431f924d2a6354c4aa8cbb52a6711b45ce5531a91a49f65df8c1924fa2e32a46d4a7254b4a945c041b78f3a06da67accf5110621f46144cf59856223461941b7836e190c67a95512a6252340db85b30d8613d440489072a4554ae39e85e2aa3f16cca95548d8f3a33d4aa89531036e1b0ca46951f0de6548aa98c4c9107e52c462c84270d8207cca98551f836e5314a469551098e132467a951f2ad61bb44bb849100361d4ca99556baaa206dc2d984f50aaa523426386c3099e25c4aaf956997be371c5f8556789221d4c00d5563973a0f545c1548d836e52343798cf52aa2132426386e912e623d4ab1549185de20faa46c1b70b6613d43fb8cf52aa2132426394c52ac611aca4886c1084e31f4a4655658bc6006aa48ccf52aa2132426394c52922558e248849300361d4c45885e2aac3024c020551f83e6547aa57cba9171e0df4a5754ef803253baaa8c1b70c865542aafc74f0cc95576a5882ef2ab720ec41f85831195556621386c0aaaf07bc94f5555974221145d155539aca4adaaa8c1b72a9f1e746824cf58f3a33d2aa6d50517f9255e35789571071552e1ee8c928587007c2c282c2aa932dcc5c7908316a95516377807caa075514a81892eaa8f2fa43098bfaaa832f8caa08beaaa8b1dd495bd2b71711550e1bf8d62aa83450c5f0553fa9422e22a9ecc3717aa2fec6179231187942465e49091182154ee3768976aa732eb4a4a8630aa6f08cc04b5535975a2fac5358b7aaa67254c2f155318bc2006aa97c1ef03d6034404a552d8dd225e2a95c64309e5412e5df8ba7185e412c5b855299a022ed2a93c01b2a4b0064a694cf599ea190c0db551f813a07ac72386c0a96b371c5ef4cf5836e3414232846b19ea52d4a8f5523a95a3092a8fc1b71a0a119400f82c385861b02a56d4c1125d3b865f48d6f9b8e2fea67ac01f0586255436042c3837607ac0cd41b78f3a548ca5692fd1dc235bca8f951b036e0b0c235952509be33d2a92d08b0d7e109c41f552392aa35be77081b70586498464b939505de548c41d8d6f14a9548e0db8ee1272a0bbc4a9883aa95b3b840db82c308d61194a568d0d0d6e548c41c89570bc2006c67a552386b2316404b4ee1a5fa06dca588ee1093d548600b8cf49dc34bf40db82c312aa52c435d8ee1033601dc98d883b12a6127a770cee1002d547ea5881b6aa3b0d6441c41b78f3a06da67accf514a9537e64b94df0d6d546e00b85d91a190a6654a8298a1bf450c5db837f0882437c8ad5519986e2e9c6178e2716e1545e49986d917c63aac5f255158cda19943408d28aa172f04a858c44a4732edc91c8b5aaa27232458d5507aa0e2efa7f8cff1171d54462d384c909d9543e6418c3caa1b252c5e0950b987230fca078b8ea40f2e5c9038b60aa132efc622950794d62e32a82cbaf14d62df2533d00f14cd540e5dc88451775540661c8845187d376e1bf8ddaa9ff0dfca7ec78d006953ee8118bc0a9f32fac5e08b8f16aa310ca7bc37f235d53d604f8498836f06dc16194390332537c35b92fd08d652d42488c7129e7006c51e54df9c8e132404c41b7836e2444a6f54ed8cde53b2982d305170953c65d483d5171d53be3a6801b002e3c22a76c6670cca4a7c09694eb8a36011aa74c54329cd537e97e94df093e524404f8e470d6d539e2638522a9cb033c09954e3986e53864468c2ea9bf25540db943903d60b0c35b8e470b4e176c26485cf013e175c2778099060215542ab80cf031e01f448c890b29ba12640f580cd12f21e2c10893a107760fec3ea8810a9bb23dc405825708c60cb2a6dcdd917f153667848ef2a9af005c01154d58036534e00b8a3ca9a30f941e78ba495c7006c00b8ae309e5533e8118bb4836f1194a6786b6819b03340db54cf88d62554a5a54cd95de24c2a65c4f109ea007c57154c58aa216b427a54ab8a86131c27842c385864bf400c94ab299652c4a6254cb8f4252eaa64c931298f112c5c154c5a9560b0c72386b725fa00642489490a9570b0c97e801906a20244a5587a1046552f65ea8c37185e2fec6618c3ca95752c4a5594bd08d65232a61c73b12e552ae1ac94ab0a863c42a55c2c31c8e0084a5584eea9832bbc61254bf92622ed42208b82a97b52c41618e4712aa1adaa5dc35529730bc411954b78922124c00c54b58e22517aa59cbbd175a358c59f54b186b20d4441d54af96e6310c5c783e916e630c46498ba8a95701e4a55548ba916310aa55d4ab295b07cc0f586b8a957)) (q (ReplayFast.packedGroup 6 0x598e452944eacc348d404c9519907256e44654f87ac1a2e92404c79d08c90c061808907101135be7c38c1e924f58c409948098602242c404480d85160f0a404d66306021e7427887fb101a2024279807908ca34146b781b71bea1f5c4938c272cc25462493c927078a3b6435f5663921a0c02b30d6612cc6599e5358b8516ae2acc5ba5665ab3250e4723809d0199598e5ad8bb717822eec5dc8883283537d6adc80151be959865e08c3116e62acc5d44d6f9ade256c180565f96ce2acc5ce4d6f8602242c6b755b788da2e7a6b7c301099e1e7427894ab0aaa557cadb890d17be593c6b755b792c656dab2ed5cd17c157eeafd8bfaacb730f436c8c14ab9b5734617565996be2acc5ca5657aabe1f0c73b56559a022ef2b29c8831c3154e66809538aca32f245f78c111bde304ab27c933087635945bb564d8876112c5bb553dac9254f2b25c123253d5926499892f1ca221146808bbaac8f012c10356458e761adab21c8791c3156be5dc8b6b2b5e2e82b20c3c302a60f2ab1fc1ad0969536ea6d8be6a6534ca461b5625966a2a9c5e08c3f2c4a3112b13ca672c4d58f65dc8da9176d58ee5dd8a6b171158e65dc8a6b170d58de0678042a5d74bac5c4563598622dcc5d4826922693f3e7e78bc0a26b30e4618878d226958ce5df8bb30db22eb2b18c1f12c6151cea398c42ac6307a435c4fd19fa22faab17cc3117ae2ff428087be802b160c00a55af870a0f74ad7562da70254dab15d3810465004e2c18012ac530f945c756279d66407ab12d3431751575e04e95d70ea21aeab11d6210e82575c35d56218b061cf435b55379076498ca9b88ca86031e74180561f8d761afc3a98e46ac3b1074b0dc41903ae060ab0cc78f2011585e5b2925d18295856470831111b5584e5ee8bef1702340c5a35611a4ba2da2172c41d08360cec172560f802e063caf6560d97262e8c5cf8ba119862e5ab05ccc514dd4e0e21d93829e2f57e421d8eab1e2d58262028168ac0f14043f15207975e2e5c236920687a32c3453f8bad17ca2e54afb83d0ac0b0a141e556039826320c60855ef907657bcb00c077031e025c17c55ff9e862c62afecc2d15662e92afdcbef0db22f62a59d4b316ed57e62368ba2abef11b45ca55f38c6a06c431855ab91ba564e1b58b66aad72c6ca46cf1115bd0c06ab5948d0602564c82c5595822644a2180c3012ad62444aca40cb8196010aacad48d08ca56ac35b4301aad6523418081b72b2a1c44af9873f0e7a1cec72386bf122257dc780c8112b923c02afbc71109e62b8c03c8ed92b223c066138f01176957d689d8b50abe757cc1808976abe755aca4695950ea61d3c72386bf2b32244426784f309e201e42aa85571db2084c0b5891317062fc45ef8d031691573636c8c10ab7320e41a9883eaad70c04adc95cd2ad625c2af8c3d507d62cf2ab5d56b0e7e31ccabf86b70d7615542a8857d0f1607840da95efaada57b6ae9807cabd70ba4af38096ab573414279846500f201ecad555e9917a3c92af3c279046557965ce95e11705578e5d18b892bc30f541ce55dfab46025aaeecbfb17d22e346818b52abb7090c11955d9842647eaaebc09b11964d52aeacbbb0eea2e22ae9c8bd2ba30ba441d55cf832a0252ae6c30112f1572ea178edb0eaa2544808883b069e2c6aadcc3012b7225c2ae4d5c72b1d56e6adc8919298252fea5f8c24ab8f09fc1e183cb07f65392ae2c8c105021f52ae1c4332b835304adfc931184956f64ac95b50d6d55c62679570ab771cec33255b99a0a119435b873f2a4656dea368c24ab6b176c72351878e7e25e2180d187291a0c0448884f308ca01e435b86bf20b220e49b68efaab6711e45c855b1978231145c78441083956be23f8c92ab474e0441d5187a30e568cab58972ab5b0bb441f55ab8d7e3bec00e9326ab47461c18095a311d256a682c857d26aa568435d5355831606549aa807cab4f07a40ca83cb04620252ad1d5a311524db445395a5803228f2ad1c8391076160c2be846527022464324846329a6025c174807d12e6063c35d877d0391507e1e583c3283e010aad0c74112e5567e1b8835aab331adcacc86beaa3f422c40988a31071461ea8f9187036e0c04acf85550a86557c4b2880b0aae229441c91bd08ca1d5435a89190c92118c20295a1249a0724783944f01a23ed451e55a1880a07dc10a816f020656845de8ba51afe2e2aad0ce4b1e522ed46d18b9ca6ab3ed404a5187836e0c048c3959f12ca202c63988a5237a1d54778883b08ca1ad448c864908c64d54a278fb505d2451400b90f707954d5603b81c91f564d5410a559f86022294aced08b107151ae5fd8c2f1ad22f5295ac46d174d392e72592b4a30f1fdc8458ef086030c044b5830128d6461c405959b9226533aaccc1ed0199565e4899022a8d751ac18055958d6e564e48884648603461c180958d984e1c44ac654e1a9c22522ac8c28b0795563e00b90f7011e0f2aac6d58128bd562e31a95898c262fc2ac3d581129956161ed94d116e953765df847f174d0c06a6e956b0d6e1aecabf8e470b4e173c23285551016027404f878b123206d4231807d0336007412b83012735560e3378d1cab0311cc5da557fa11613bc2d986b6aafb11cc5df557b977a11cca4554dd92e6461e4ae9186a91b1bcc6825187a30e15544b294dd0a86) (ReplayFast.packedGroup 6 0x5a6a6f4d0ef12ee202426384c92d0e1e7426e90ef101e1c4440b90590e7a006c1408c271bd21f528cec2fb069e0d4c3ea50ef90125a1c03d84c90c4a52342638021036e43bc49e88e9233a1f52b43c80909921afc0c8862512221e7482c81b700fa13d422e842905ce006c39e89770fee43baab8cb8717c6304c5468b4ca95725244a6888d2d0143be40484c90f3a5234a8f46259012132482c84c729561d4c3a7801b0f3a1894ab884df101e37aeae288168c4b202426486bf03225234a55874f0e7e41643a9801b0f3a131c0db84cf0d3622cc89986250faa09741a7828b2ade1fdc3fc805909c610a491984050c9218fc0b98af28c4b1e74267956f0f3a51dc45984b7099e1f5c31384df09c6204c03e836f06060b9cb4d835b086648cc12e827f18462e0cb439585005630945ce90ef06fa0e7459780b706fa24c449989050b4206c44ce89b50c4a04346f556a786920cb2b4bc433065952ae40484c9291a1afc0c890590e2206dca5596a70f3a5abcb4b84dd102e246c9e596a9184d5a5e267879d2d2e006c0db807d05ce246c9198428ad5f1e7461294c11cea0644271807d0f3a137c40b81b7184e5abc00d96b185ce10a2b57c7112d520a0cb4856a9929a56a46e29348ad4f52ac40484c9291a1c443ce95c1ac3e309aa55c8090992523482c86bf036e5a9ca5587ed11ee23a426486bf084a416438889730e7a006c1ad828b2b8152aeb5387f90fee1fb447b88e90322131c01081b7295610a4b54807b05f65ab61a787d4ad57336c5ce56a9923213d2a55d4ab09c6246aa55c02104ae01f4a55832cad4f1e74a8f56a584fe0d6ab51cc1d17965a865f88dd917bd52ae17394ab00355a7e982888d089630bab4ecbcf17c630a46ec8bf4ad370b9cb44832cab8357046134c5187b63142ae0d48528bd56a666d8ba0a91b416400a95b900353c4e4488c869013247c4044d3787965232404cd37036e0c044048f132b821e74ad455c1a46a1ad4b2b55a9ad36169c9bc95c12d361ad421882f5106e28f4ad4951a9a6f202418081b71cf21e747898809060206dc69b95c1ad3228f269bc7111a6e3434ae08838ad371afc212883ead331d540cc91d92a353c4e3ce880906024e5417786bb032e1adc2c181b70852325c1938a3d1e363c4c00c568b84f20d6aa44d677184d51bea478c26901320243ce948928de547e61394df8e2259daa44d46f10120c04a6f879d036e1f5ca8f82eb08520c9c613967729120974b455489a8ee309ca4489470f763072b4bc74d0e7a55bab0fccf512912026a6f879d060206dcb0f81972d2e2024405908b18e2006445982f104f20dcc1ad4809ad2e0c04a6f879d28de20240db88130aaa155c2a1955f2d3225744b2961f0322065cabc88b305e210a4109846900f60dc4279835b04ba0a14a23864902d62bce5798b83173a2fc459b8b48ad3306dcade56978602587c0c8819729be00743ce946f101206dc2678811101e15542ab85432abe56f438887530e7e0064178842908665a5c22e807d0426139c07f95c92beb511c5c1816b2d322f9c5d295f517f15a665ef8d4716915a5eb0f81972b7a1d4c00c8279032255c4273807d04865a2aa6fc3010f3a537c7cd8d0d14795a560c88468ad2735a447f87bcaa3f1adc35d85a7032201f2a74c479174151be18081b728de3b6c89c879d2a3e53a417b80192d1b065c218551f8fee1fe4a8f55c19bd22952a74d46f29d21e7418091392b821c44b4681991a1a546c23281f10c920342b46c02314aa572e8f28948ab83325c51e54e99db606dcae588b50a8639dc291548d8e224f7c66d921ea8df1e74a3787f709e224443ce830128de1fdcabf908b20b220243fc8d0d291a28f4277807b04b65a3ca55c73d12e543c662e861f21e152363fb908b1a1a31c4455874f29d25234abc546f8f3a0c040db946f2872065c0cc94ab147a5a343ff957f2b8225dab48c5dd0bc21f52ae0c73d00320bc4214843312225702b46d4390322205c273807d05d610a422e8970a95756f43a7875329d228f400c88c12ad551be3ce8301101213cc2788465295601ec3ff8d0d20b21adc12d968d147a51bcb47d4b9050e0062b46c753147a52e43e2956aad170bac119568985660d6ab43d1eb17395a1604b8099012a544ab41c9471f7d4d269a48ba2acff37bcb3f568188f22e7ab3fcbcd1b0e2e4ab3eceab1c1221140d988dd105220b41878793133159eeb2d8be4acf330acb36c44b1d554976619925d16d5595e17b843090132464404554f973a11e4a4454c58e9e25caa42c47917392026aa788090aaa1e742785481988a30bc5fd8c37290a2f52404c90d101125be36c8be290131e74278891329021fdc404896f0f3a520448981b72cae55c2404c79d09e252044898809298a1fdc4b854c5ac8a55c2a40d4c52cda5202b3bd487129159d64468db2ace7006414294b8acdb1e742678913298a52acaaf956eacd7244c4bc54c5899e0c044048d0d0f3a5314278880b2cd62594b228d0d0fae59b2b38c479174959b6a3b8a8f163a30745ef8b67184e28f45f88c1f2b16521c10c8949006a1cc405d943f225236d2b35d2351479531618088092cde1e74a5594c51a1a2044b358a3d246a0914384952b2cd959be0cb87410d7159b6a5c82792a4959ae39f86b6ab17562c5ef566981a618d2a5cd4b90031))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55062bf8098aa7715fc00d52a980f64aa2a9cd5fb2d2d036606c8972aa5b3caca9654818d8216a49199247885610bc1a882fa81b3036440088032902245c923548b889a428a923c7d7291611ac923548ba9163caca969541166a2a9c5788c3118722dcc89a8bd7188a2ff45c78fd12906028c3c68cbf04ce31b40578d6903a626949288d72a48f54eca9c8a9f15d22cb46168be7188230d45c5948b17f211f423d8ff50146491c636553b8fae58d489a825d2a7554e63eb8f2b2a5a54e4a9d825d2b5230bc6148be1170a2fcc636884d1096028c309847d08f6343c7c255a99b522fd4b4e89472b5154ee1e183cb0816057c0ab8ae2aa733caca9694ab2d02251cb5995a92cfe2f3c5d0903314bd54b64a5930529c2450c5908add15263efc61754e1964a2b8454b8fbf186d520648b80d90d76065c40096451242325c40187d70cda1994081867b081604c43cf948104ba0f0c213848b04664a7c2bf8042a90352046168c431b5230d2a40d4e117d62dcc5eb8b8f29022d52a70d4e1170e36a45c254e1a9c236a45e78b6b17c652045a654e196d22f345f08b4b290303849d94de9985e2dc46208ba728ca2e32180c32708d106de5258aa1147e2964a328a3881b31bac377807d06061b0c3b1880110061f5c0db8aa315da2cc45f48c2f186e2dc46228bd50f1a2234a7094810c9a36d4a1f9093228613ec27f910308fa25fc7ed8a3701b218ca0dbc7d701fe200c40086eb0dde01f43618de9122e5a5c18084f70a4e14a4010809f051e06dc74ccd65029d06de0db83cb02063a6449950d39aca4d9a74cc02f08962dea180c6c32d2e24ccab2843306023a620dbd565126658d4b4f81b72cfe5a0274cd11b0852066435981970636133421482eb05ce5a6c5298a3f0132294451c941f0f1a14043f1921e9bd3245c40086eb0dde01f43618777124224ccab28de9060311ac1804de98f423a6449947a18d82066417582e7008e146c2aa47778efe1992180c1b71aca2e3a0dbd69f129503fe07f85b311f206dc32195f4836f1ddc07f85b30d86133c6f486f3036e13d4a499568836f0c043bb81b711f237a407f89410de63244a1789592b6a22fc8de91ff0f421fc43f98d5906f600842aa91ee9bd306dc47c8777060250bc4ac95b5117e1f0c8de91ff01fe1b0c3ce8de9266254b426795389bd31b040cb95268aab006c0cb86c0860323e407f83010de616cc2aa84f50fee54ea2aac0ff06021bb447c87ed12ed09861308fc286031ddc07f879d0aaa0c042d990d309921b040dd8ed9003e066c67486c32d6e1ba46f48c26ad6f133cab4455581fe190c3ce80ff0b66434c47c87770d86133c23284f50aaa1fdc33292951dc21bbc03e949129595a1e332867b1c3523e607f893b01fe16ccb43879d0eee13d42aa90d30d86133c47c86652a7123e607f85b32d0e1e743bb92950dde01f423286c32922548cb4380ff0b661e7427a880b2d6e11942798777252a1bbc03e802121a61b0c0db84cf2d7648cc214831b2d3623e2b5dd2a11dc15ae62258b8aad6f03fc2d996870f3a1ddc27a855521a6199247cc8e911f15a6eb4d828ead6b11cc7e7560980b25822b59cb6117e62fd45cb8269293554e6a9c8ee0ad5f1dfcaaf56a9835e35cab53cb5f04d22e52ab2cd65170d23e6360819711f25594769801aad2f35945be55a9a9361efc2808bceaacb1804a9548f991f20dc4ab252b5a56a2efa62cc8a518b152aea5595a8abeb1fbc3fd84f4aa3f17d45ea4d6f96ce2f2c6b78c0e8eef247c3bb54c5983251766808bb28eef1ddc3a7951e8eef03fcb4386c3099e55a4a6280ff0eee1bb464896872bea517426387110d86133c3d084e12a3e1d4c3aa801b2d2e23043ea89412d370d3cb535697ad2e305c61d8ddf17a55a5eb4b8dc717ee2fbc6ef8bc4ad2f2f945f18bc317b2330c5f0551f81fe1ddc3768977298b57d4a6280ff2d0e16cc3ce84f50fee547a64ec45d193953164ae87778eee5314b438777099e1e74ab747778eee03fab43c64301fd57d6a2e80ff0d5e004cadc932900361d547788976a8bb03fc0db83010b665174ac6c6b122364d5aa98c2eb0861532eb038aac924f0ffc49354898e9a1d4400d53298e7a1d0400d4f0197361b645ca496f92de304a404c0791df61afa07fc91f1012132407f86b69bd35604a3d945e95c723d43c542b388160f1207fc809098e132400f81b7099e1c4407f82b30d7e4164a4695991df606d4488879d1226532c2aa85571bd23c043a9874f12a22b8ca4487d505164ca2a44c8112b924ca6afa8b8321df10d45da4f01a0b21afca658de912ee1c4439e873b184e3c043ff963b1b8a58e26f4c71112ba1fdca4446258866533226ecbd717fa30c415ecfd11ad10ace26e873f12f2137439f87531012132482c801b0e9e0084a4680ff003e1afc77d807705fe06d403c91f32b32131c0db84cf0f3a0acc26f956e8577394499442b3916605d427a862506e60d6c15982bb057a09fc1d494472a61189640987d504ba0a2ca2380590c7e1892579c46d176918960b5891915e5137607f879d2b1903fe40484c90d7e06443128913003e244407f879d20b21c442638021036e133c6f487530e9e1cfc00d895d21de2304ae287d52266205c12b834f06920a2c2aa855709ba57d4b4b807ca1df2574407881109ba01f422e836f12a2) (ReplayFast.packedGroup 6 0x24545ac8c2f170a110477a4b599c323ca444b8c93156a2be45b88b5716b22d7c220847f20ea3bda649cf291c9611cc649841916ea11048254f7f94ee2b045828bbf17562edc5ad8b77175e0fa42808f7f122a5254b4186549eff0fa47fa850114be02cc4a487bf12021e3c0ee8f77016e29a269fc69b0c9a34fc5768b31185e2efc5b88bd5171a51fc23983e90ec6412c8d68b530096252c4a68d13113226bc53e94409a7f1a6c69f8f7f16422da45c28bb708820dfc1f490230ec646b45a58d630eea456c21e85a12c4d3dfe69f8f7f20461cec70c88791072161449093d90cda04bcad180429eff2ddc7bf8879107620e42c28921122a437439d96331ac943769ec866d145604bc9c04f7f96ee2d6c1f48bab160a2b0453b894912961c4486e8bb32b5e2cfc7bf96332c9d56be39081df07d2012c8018c5d140631b46b291d5040a2c0c3b28ec0a1bb077c5828ac10c9a1a6c3b191ad167e012c80189af19de13fc29d500384ce400a69fd0dd1a7e2eda86ecf2920461cec70c887910722484332866d0cf6040c6948f5d0d7643745ba4d3f9c963ca43268ac1160a2d6c5c882691926121c1da8485020634fc43c88971072267c2c28921138224543348ce90cda568c39d8a2b0d3202d409d81189a7f040c4a48d3f0f7d55ee0e9814aa9f714e429d85970bf548e60ef8f76a1bf245c86f515f8f3623e286fc7d701b2200c400869b21be2cd45538c3118862f04a7d8c4518722dcc5c7837f08821d8c1f4839d1eb61dd48ad8f8f0c563acc2d0901ea1bf5b3cabd90df16ee4c1470c50dfa4721a6c86f90230eea456c3b185a12d9256bc8af8b6aab5f11041bf84731f1e0fa48a1894b129a344c6628eb3164a2b848c650df94ee2c145d58bb716b62ee4b1e888d21be36d44a48def09ee172427d871103be2ebc7bb83830cda3d6c0818127017a4ecc59f5239a47256bc5c38b8516ea389c5ab55afab5e5b26b648c28ab5f5b24ad756cf985e2efc8af8c36ad971b0cb2756c988e6437ab61c94d12924d244419680ad7f33d44a54f65863e10a2261c82d1052130c3c6856f16423d9206cc97111de0362b38d671188555069ab86baa997398c6e68be0a0375b245ea4c638926123c24880172a811e262c48d0c8bcf200440180d92d8624543cf89170bce11ac248848f09260a4cb62901b29961d4c63182328bcf03fc3eb91bd0ea61d543c485e7003252e41788e8f2d2a10c22f3c7530e9e14a4b6984330e7e1d3c3a9871108d201e40c881c3037e10c435f82fb0b120d3c00f85e70796040ca9c8dcd0cb65b2c5f05539aa722fea2f3c7111dd25824b4e96cf0bce5a9cb6596bf20ee57eab69c42908560bec0cc96d18d6a5b1e26680968f131cfc3a787530a521d54388911b03323a5435a84cd2d8e0bac1199673085209742028ee90f1210ccb67d69d0bce5b363c687bd2d975b04a9c89330a025b265e186d917915b1e5568a4b14a628fc552915129f95b16a8d8c96a997519400d921f1992407494f8a5314a2011c3c68cd32995550623584910926406aa32d54118e1406e90f8cc920364074a329030ad87200c06c86c3122a245cb6194c31dca5b14235848f029e35946f456c588561ac48de56c392ca4aa2b60cbd50a022feab5fc933185e2dc45ea8ba70f1a1f8a06cc90f01b15af6246848b00315aee218835b032e0062b59c585099a20e42ef9518919748d417b82330b0620ec1ab88caa9030664a408c96ab43144426655218d761adc0c8857900f952be61b8df1187949663619258a2ff066464b911b08561b049ab94c3038e16a43874ee183220c0269bd11b1a6d036606c89709a6f004421545e78bce30ba634cc6901310366401880101b201c4a418d3727be30c45eb8ee10e221d445fe8d69122a3f42770c91700e2520c9ef81971dc245fc35d842b2236071ca274ee188d61234a574d379dc2036440194832d660bdc14795a100e2520cb5982f700364a7ca90846b1a6d5ace41d963590f233f28e1c01720353b8648b80d9290601c440088030fae470c48a96350396065c35d86c10d8615f42c296b315462cc46178b7117aa2e345fd8be91dc214046e18613005e3f0426980d328d646d40818f7701a251f43df8a9926165ade43c8fb4ad671b0c49984331d324d82b1accc9011e006400d929f002e4f0c51c8a51154a14043098d690e3a443cb1a88792d3f20ecb4bc2ef2cff530c9ca563592961efc23582692beb0f2c5505545a9623a6aa61c6eb2a89470e48a8801238601c4a4182bd032e1b0449086650cda049434c5483a96244d298bcee508594b269648252a38701c48e1846b2962252c15e887903de20e4910c9210cd9470e89a82bd032e45fc98b911b289d44d6454928e857b006c94f91c281b357d44008bd710062dcc61c8c31154e2cd406c87110fae0af4a618bfd226a140473190b3210a35a4447861f1eee073c0ed891929050af6618871124420af45fe522198621f5c5b9878d17d650fc6228af1154e2cd4388873b18361b64499892f0ede21340fe9220abeb245cafa80d90e22200448a963512922534b4e8c2f179a2f845c28bf30686224c3098dcd015e076cb3f86e31f0a428e22890a2acff370c49980e308a23e12b1ac949111a5a72afad4c301b1494e4a6894906861b0c9ab89330ede0c0c92955a9909a31e206cc91501b1)) (q (ReplayFast.packedGroup 6 0xe9cb1543b992021c440e58a7d03be1cc40ee894b17e221e43d9867707722e741f784af0cca10ec68e85150a222ed40968043270251327d3c76317be2b6458e8a8f0a5a26bc4d4899f1f4e28144c189d300ca019c26c863501ae081c1f780ac94b72f7c56c8b1d151e206429688cf0fae3f6c607946d28f61c743908723130224cc18b8fe7113202344d48c5d1486283c4298a5b0b3e3fa27f3cad9163a2a3c84987bb04ce4e5c7f38b489fb70fbc34d87d70a5a2a3c58e8ad917be1d8c7ed894b1132344ca5a92691f4d542e2be85b8a4d30d9493454b592962264689876315b22c74388869b17e226bc33b8a7d2a1612cc5ce91ad0cca2d2427b87bd05362d627d3cbdf15b22c745478fa70dc252d4a84c59f125d3f6e4a381df21261eec3dc82670b92440c4d78a031fb644a428289050176370ca84863480df114c037552d80d232145128c5d0bf2546653e8770aa1b0c6c4fc43af81460eba1c7c38f0026307aa85c2690f7a0edc27b81030cd53e9e3988c5d190a389e371916f1265296e00682630a121ef21c7c013183a223452d801328ee1f5c34d8b1d16ce0e3cb3b8db5287e450c2e4846b220656044f4845b05b220c47d384bf0add0e3e0098b6714b6204c3eb869b12320e442968bdf184a2b6458e8a8f111a51dc4a48db5287e389c84991430b92440c0ef8a031fb626a44828a0f2a160e3c894840f1cd226baa85cbdf184a002c05d85090c9a370cac595098dc2136252dc013183e004c52d8c1caa0b0784a3fc1b50421296e52d801310261f5c488947ea9f74464418547fa28611ac6da84f71b52097444689490e2251dcaa7947f0cca0f0c33f840aa8ff22345478b1d16ce2e0c5ef8bf1006a184c4a483831a1e1cc46d48db50a0a3dda953cb671bc62e7286eccdd0c121a0c3748ae311de07840da80ff0422156c0b0864a94b71f5c0098c1f183a36a412e888d1292553ca96846b14b60f0c1e5840b024e51ea52dc0130fae307c60e954f2a5a11ac409860921ba36a46da825d09ee0f0c1e5840b02b6296a86ec8ef11f14356081814a9f8b04b4288804696730fbc1f88b388027243c0094f679c322eb265dcc3318263d9c46d443f9c322dda06cc7410d75004e48b8cbb21aa201c86e8c4501b22f0421f8c3f18622bc45538b350fae2e3ca85837f002642a48ad87751086213c7e292a710f2221c442883b05b256c464981d7034e321a953cbd718622ff4b178aa90165437e08183c69f8b0fec48a94f89beb3f14a52401381b210fc65d950b171e435486e8c451782457c8ad877510861b0cb5980151bea15f4aeb879f00264f7ca58924ea1ab32ec06c843f1862245c5b98c45178230fc6218af1154e2cd45c7837f07d211041ce89152a6a038c06d89310eea213c31590d52011437621f8cbb01b2589462150db8dc61b846b94cbb997610fc06c8bbd185a594c61d5075823e010a7cfc84322c539b63c787b89977245c06c843f22be1f5c83a90dd0a5a201ca848cbb1cda408c48a8f9f0e761e643cf96b328fd3e7ea9a8a6b157229bc57e95092c7654147cf86130902120c68790a9134a436c2224e6d8fae14b44038cbb2c76457c53b8b05176e2ddc44189490e22466c4a5846b122a1e643cf90df2a6a51fca828db3176653ec1e581031cda4a9c2be85832c9e1b0c3719623253e0cbc370910aa54f54646fa86c1013a1bbc95354fba28a3bd4142955aa8ff004c8c6c66d0a9a199a65dd63b1c963ca4b338ac1160a2edc5ad8b91110647b41349215090e25243c783b50f7e194c2e48cba802704b409780432c5a160c00992aca1bb036421f9075102a43748c684731f3f252c7cf837f1fe551060dd86c0a31b457c3eb8bab176e2eec44187990f3e5acc4a5894908d61c44927810301662ebc096812f14564ab42c1962ca1bf4984b5986c31c71437621f907501b2437472584731f3f252c7f98f9f0882456c4218a64a1bb036421f8bb7177637ec5c84e178a02385c059507581b210fc83a87d7100e437467a8e18a1bb33d434d8a7715822c145df8bab176e2eec5dc8cc3108a252446d950d0bea17c42f581df2cfa0cec4d7507599ea2054b1d95092c7241d45359023170a245486e86770e76199427b9442a1bb54d4a84954d0c2654347ad840f1d5541d6b1c963b209759b45bb443f81b210fc48b8c45178220045eb880316e6310c6188af1154e2cd45c7902306fe11041f4904b122a2fac1ce8faf2a92036c8d68fd1120a02bcb0c504b96e62e3c1f48bc118622ea41348fcf1e4d10fe48b843e9eff063c35d443f81b2437c42b843f1efe310281fc98d144a53ea7bfcb8b177a0dfc220847314c934fe48a8be694cb10644a582d914c910fe06c90df10ae01c440088030fae10fa5acc1dd2af510fe34d8d3f1efe408c3b18b59087e2c8456e8a93185e2da45c284410eea456c23983e9087a16844a5894d1a263acc8c6443f87561a6c21f8ab515f22dc45ae8b5716c211043ba837f1fea412c43c883b05b2324c20e8947207e069c73189c703a9412e280894b14be1efc24084830f2248f221fce1910f2225c44c883b05b22454239894d1dea412c1bf83e9087a324cb058419083e2bb45988bd517f62fa421f81d90a0242fc643504b96f2053c5be8b7b0a020f2c081802e9deb08c48a24c9388820dfc20c4b598d36386443c883b05b2) (ReplayFast.packedGroup 6 0x309aaadcd73190a269451181fd2ab556c617582492735562e004838b043a5872ac3c41d08e2060aa8dc2ef085d537e9898191221f0d4421551038c262e52792c01b221d296e76688a91e4905464dd91188287004c52d94df14b6050c0a8880b00261f5ca8d948727ea1f5c2068c1f1796521c60e8b1d28ee1a6c6d48db51cfa450c19f85c909f6440c4f389e90d6e36242b291190616209aa8dc69b19221bb4181951b290e4fd2a8dd477081a2c7460e94871796307c607894b29361ee473e8721067e13ec88189e713d2502688c8d88a24f244c5c34a5ba24e050c0098a5b2b0e216407f94092dca546aa04cc910d5e524252dd1270286004c52d9586a24f004c8938c22a51b081407251278026050c0a88c1d12d64a343888a5b176a244c5c19581224d4a363888a5b176a4a349fad58112954a366488303181e1c8c3908ad9163a0a5c4678947113202344fa836d12262e0c929c43507ca12b291fcbb306fe2e028d4c9131709449e35d8fe782ea376a0a1c1431fce004cb3b414392e6050c7f3923f02a2202c0a180132d061ba4ac58fe7224e24645c586e91292253443c846b251a59c46208c6d10861de49fa41439fce004c4a69581002630947f387d702a2202c5e588cf2d06050c607894d08d630744a4889910f22b6458e8a8f24a63dbc6a18627052e1a6cb738b8323522fc46b494091206112c1f294899d8631b28d4cf1b2b6246a451e41439796307456c8b1d151e1d8cb768bf10a02398c08190b3129a350c6b49085113211ac0ed903f11fe240c30f899f13521ef44c189c104ba326c10d9019173a04fc0a183c9073e0fd45c15409adde50228d4c58524c246a4a4456e58afa5b92b77d0ab08fa2692b76c6e90e7619bcb2296eb92421992b74c0ab014a2c44280853aa24f23e484591271d994a363259361251a34e2b41c01318463f9c009815110165b9c60e9683179630945ef8bb5170611041bf8d6316921dd477b8dd928da2e748d68bf0ad07202c5e58c2517be25244a6887908d63c6c6ec8bf12b6228f42c28abf1072210417a94892d05502622583e51aca11f480f808d035a5022b73d6e71fce004cac3558b8c0e562ab73c1512c5e3f9c4a4894d10f211aca5a8079289d58be42e962e9fcf004c0a8880b052e1f5c34d8fe728ee2c7456c8c1d290e2f2c60f8c251b5236d48a1833f0b92440c27d81df1352279c4f489e31b12088c139847f223221341848930adcb23d42dc56e3aa42294ab1ccc9700f6115c126832d05d60b9c35d86b7032e54ec9b6c0990b113f9e47796390e22004c9b693cd1fce4d5cb7195409fcf58e49b687111fcd5b8e35b857d00fa062c0c796e1adba28f27f3c013184a4f347f392f9a8da54a27f3c0ff1fce530c03e92f91efe28f297cd2f92dbb01c4b6e8018adbf048434c8664a79b00849e656dd9152568a9b6d6390e22004c612936d12e55ade3709210a6db2ed4b6d926126da3864b5b8a3cadb71b0ca9456d997661dd45c056d784860bb4196536d8d7658840ca801726da5742b6ac585157d5b4e6808bb6ad9f34045d556c9832a01c4ab6569f9a0228aab1cc8ef2c715a0e421892f0d864e52b3ec1c500f92a2655286d915114b9e8bf92e7002d599ea25857d107d594e2c2807129061552b1ec07d246607141d45639ac7225caa25d44b00f958eea4180189fcf181c7f3562f88ae0dd4b1756398e2223a4b4f562f85de0934196555992262e2a9fad55922fe4fd445388a9238658b60cb911b2a814fd678d93f514b15566246848b2386160c4539559107956c60cc917f19fe10c43a882f5002d56867df83af88f60eba6e0c069190a289462e85f91b8105460a880131845558612e83c2a47f3c0c5de4ae3891a122c8e143a7a6ae4e521c7c5852b4105461d3891111de0e3c1d3897301fe004c40986090d061ba457196210c961cec3a09635247e568c41c855b0b0a1ad402a81512ac154b642d857d0c0a139c37885b8a8b70e3489450dd814e02a42594ae38d061ba466e8ae32c42498447788e9036a078407f90dd0422568c32580ef008d0e9e0098c1d074e004c1c788132a5a216407f95b128b5546e9bc885911d24d840388ef12a8a296c97e95a30b0a546c51e545b929a11aca2d9580ac4b005c80e55d78b7e1ee2ad8c8590afa181437b85b8a8b74d84765945aaa5b0e9c009838f102614b44678a8f163a2b645ef8c252b62303ca368e29130224cc4a48d430eda0c5c44c859b2a5956c65b388cf0ec61824ac58ad9163a20641f78f0312922ed444b889901462534235847d18ba26944fd89cd26c210cc919893112662e0c370885304762c2c1d180e1040d56be4898b7aab373b2c648558b90b603fc7f3557b83a612caaadc5f90ee55536390872318ba3214aa4c6df2a6b113c49954b5a4664d82962c2ef00f93fa649686329fcf216c2be86eb0b711056227841512653e9e01f803d0f790e9e3888013071e204c60e8b67074e25acacd8a5b90b20ee4177845d18fa491451e8e7900e2520c21781eb00310ee66489394874f309448d8bdf15b22c7454787d714b623fc93683a7181e51b43908723130224cc318863318ba0c5c2cf92c4874f49b43c8878f11fe1a6c1dc83a71f4d3f6e23d894a874f1c442dd8d131fea17342e4846b17e21efc33b825d04d22e7433292cb1a3a0f0c2888047025e))) (q (q (ReplayFast.packedGroup 6 0x2e7452f91d31aca31b475f8891111e269436e884d1ae545e6a5a8665235645e2789c01312ba23a44b28cfd002a51dc3eb86c32d665a841c88c1f27ba2a3c58e8ad9183a2f2c6128bdf181e55bc5f896891266028c26b8a5f0e3e1c6c49783171e254f7673b91ab08d62a3c58e8ad9183a2f2c6128bdf173a24cc05183db229224bc18b884b1ae626744da93dd12063e3413783b0a7bb24143198631070e4f72b59c6c300262464b5956c998322e9c5fd94a716a55ace4ae96a1a5423092b44d6a1183959665e18bc52e1a2de2b1ecbb7175e2eaca4a8d68ac4722cca935601892e4a02878c37f07ca10d47d98905152a43c2af7d163176942d63a781ef03d652d43604cfd802625744b2950b00262574612801319fa1d3c388801512ca2464a9494770fae42d44058f2b151e2c7456c8b67176a303c5f88b831f1e10d46bd8ebf0dba0dfc1ce82371ae6241480b8da6a16b54a40ac85a12bfe2f2c5478ad9183a2ed46078bf11706307c1f28fb31d7e42d44268c85111e224462e4cfd802625744b28cfd2a174be461254a7840a2a4267ec9190026257480d86bb02ea529c5df8b8d19fa376aa53c6bb02ea46f423594a71e6952d68c69220a0371b0c4ab4cfd88d646f200ac8ef002927e62488f1b012d05668b180f398da2dda00ad01b01fe005400988a512ba259447a89f908c633f440994b50ea61d543a789552dba58049b7950b29a6025caf7807d031e03cc32581c90d2e056406855ef91ee57bc1749688ac031d543a986c326ae1abcaf482c4a96b27e447a80ff00262294b00926118e61aeca8594b4ac03004c4ae8c25002a27e4b6542c5802e006c1624cfd8026257400a89f908c6259480d80ff114a202c67e87530eaa5b7412b86fd26de534ca9680972bde01f40c780f30c9607243448214abdf0ba49cd4cfda03654b44fc8013114a33f49308c730d7652d69aa96dd2bdd5236b00819a99fb004c8de901b26ae004c4ae801513f2118c40588a51f6a095c9cd82e90d860b0c1628071002e125c67e547fa61a0e9a4fcd01b002627e49ab93952d324dbc3aa96e0a89b30bc6ec8be8a6df1614a46531392ba246a91ecd011721406e009895d002a246a67ed64f2ae527e600988a52619005648c8014858b5a7c54c401591de00520b9cbd520365b3a00ac173002a004c4ae88a5058a27e403c8077279a20ec67e880b2626433e4a780f12c02253c35d80d10e221d3c08190f71b9a196c8678be0a1ef43dc5fd4cfd8026229441d82c513f201dc9e6807902e603fc00a923d262601544098077263633f291ec9f900ee004c452883b058a4f3403c8173002a257491e9313adba1d549aa86baa47b03d403b82f92c02025c35d87110e9e0344081811f2ae643dc6e68be12cb22eb287bd5fb1a022eba67ec013237a39dc78288f5247927e61628173002a004cb31895d114a3ed403888392ba616144a796c9002e1d5435d494f953228ac5448d00858b05cc00988a5058a01e403b8191296a512c8ec849310720bdcb62858514790b160b98013114a0b14177944c858b03fcb72807c82e7004c4ae86c3002a004c0b982c517d1095624994b704a90b166808bad129e01e40dd81c726c2476403893130926095600d8017154905ce00a86c3002609544098173058a255ea948c2488135b3c5ea42c5a552253c03c81bb038e4d84a2591d91a66124c17b807112ae0af400d8a411992005c90f93c3021a01d45284173a552100420493cd129e07140e381c107520914162817302d21a44330c1210085102620092a9129e01e40dd81c5038e07049b0963d23b2124c162817302d201c44ab86910cc25b7c87b4255802a4aa400988a5101633f412a936f038a071c038883b107227e435783a9081246f4a51931a84ab202c954801304aa4dbc03c81bb038e58f46998408a6df4aa4b318012a47b1a4c2ad4cfd9016005495486c30026229467e883b2cc627e40e281c707520fdca94957299fb004c00a894f00f206ec0e281c72626537c9b0895700e2594c9738a3c929f4aa4b31486592aa4dbc360401592ca004e0098015184d050e0e78206802b004c0a18811101e5b9c4bb8c1d18420054a3b8c1f0ec6220c56c8b1d052e1f5c34d89491b6a320c8a18d870b92077c23d923d0c9e26ba00ac8650dda307461088831c322ed400a886719fa4e5200ac6ed01fe5bcca3f93792e0e5acc00a852a90cb308460e86ed1106014c3458e19176a588c4328c7510ce323c10793950e221cec39e8741129e5bec1fd8b9cac471bb407f96f326f25c1c9b096b3002a588caa284a1235a14aab87c9031f595c363098f3e9c270f6c23b8e12ae1724445bd5709969a2f8caa18bb8ae0f5accb11801526c25514aae80192d8a0ee402087790ef6156aa3fc0ff071e5bcc39d86772c461aeca3f878b0a921992b82cb7707d62cfab81c2ef24895c061a7823105294c4e17b9312adff066404c56fd9c3225346898d10adf705c4926929f09164d82b7cce191a922e42b7bc3e517092996239843506fe2992b7ac68b080203d41078ebaade7180ca8556f1957e0e9a517c069145e1b9a91ec94b120a0cfc112923c9b170f546c556ef85ee08cab73c14312e15a0e59f8d0116a5575e6e982050dba1b7c3b88c85144617e42e195d6accf35cca19cf8d286625f212ac255045e599a0a1c1430026) (ReplayFast.packedGroup 6 0x38c8ad87910f1e21444278c788bcf004c16687991dba245c51c891512b220e441d94b11e6a15f42c282d91baa2efc94085e706fe4d54a6581ef251256147da839d18b602526eac01312b211ac00a94db283a42d49aa94cb03de561435d8fb507a21b0c04a877501a237545d754db99264c9276ec8bb1db9532ea61930b0d6d4cce2ef9332a25f033c71186c10b521aea1c7cd3d15822d6c5d68b91212600d48b7912e85270e3c8c6929f03d204ac09780430d820a4c41b8232a25f44bc4ce54938a2a557aa20d5a32c1e025a77ec78d1df94c8e2c18abea5db160c56d42cd859a3092734c3852645179ea0e849525010b3600a8e69002628e416685e7002a203c40892ed12a622f43b189450d365104a0f8a8f163a30845da8bf117be54a4854861301461b84361806924c228eca9281cb249e040ca3fcdcd289b475c39a5441a9260e3c8c69525025e507e5478b1d18422ed49a18b9ca5db004c51c85e7002a4bb29c1c1e503de05c2976c959151e2c746108bb52a524d0c3618b9d24c2507424a9524a45f10ec5da48e9a9324bb45d142cd8bce00544078013059a21b407f8a3919ba23a404d81eb1b77231c4ac48f9a31a557c76c85111b750b362f38015101e20440098a390dd21adc2be88f9059a309247cc6e90d6e498466e8833106e03fc474930b032a24642a8c09508c60ae6121823305725b5a166ccdd059a0c960f58958859b1a0c37488e9123223e42a8855712b2053c43b878b08d60244192832903ee0b341e693ea9beb1b04ad681951531179e00a85e7298251dc6fa8c249cd35304a3b8df5adb61adc2b28cfd126210ec5db4cfd92623944413887b22c62eea51cc01512f1253e5df8be917f64bbc5d348e98dd2337434187e3819a192a2f3c0130b0622ec00a85e715b619462db86b68bcf160c00988bb10710f765f48bfb1ad62e3200ac013002a20041ee8c2d17a6179c388874f122a536a2f3c0150ca20f74009895d11de23a43f185e7245e594c41d91c305ee433a3f1c8ef0026257403885e68ca3004c4ae956f07ba31045f38bbd0026259473443dd802a004c4a7895d07ba1c443a987550e9e2454328880110ae5104b1d801b2786005c6648aa51bb22942328c01312ba179a1eec7d7002600544018801129e194467e83dd0bcf23bc2f343dd914a215c9179653107601c417b8df5219e4f0c00b8cc9243e287401b8a51147227fc552850104d20f74309802f1ad207743f187bf12021e448978eb90b9a26a2867c49322fe02526facc99057933f6009895d002637d467e85e69beb21ac43781912a8133f6452885728fd253e009895d002637d439f801510021d3c38888030fae23bc4748955129e433cab7817321ee532c001891702e643dca65803b2c7a3c4cb4e964f02b210ec67e881b2cba5b346ec8891111e2f748788b7aa19f30bc61b8b7117aa2fec3c685010f7a1f8c32d825d23762e9a4a7c73f0e9e1d543a98711107620e4ad182d91dea16143578915129e005c174817321ee58f4b31944d219e593ca0f8e4b27063c026fac01312ba37d267eccfd2ca2593c6f786d917c137d60098df5237958e62d486c0ab6340c422093249beb005440180130fae23bc4b288e92ade56c46fa8aa315da2cc46178bbf186e2fa45b88c192ae61e34a1f8497092a4a042dd95d72c03245c5c655d787de35ec7c78fb31f5e08dc7e14df5802600544b2956f08d6245c79a964f0d8637d4b1955b188d601c4a58883b05b2245c79a95b12c0255caad8cd65192658caab7c915002951064779482a6e7160c9b9944118e553ce2c196f0a7bb115cad853739d9a01c2953cc4117ce2ef4734c43b1cd2305a823c43b22c610644219046802b00546114f1396425ba45844c63803253ca328c48f2379005600a9477119e004c3eb895d12ca318c388874f0ca22464aff96a30a5a202c60f8c25151e2b6460e8b6717be303cab78bf128da50fc30980a30eda24cc4978cbf0b2e0c5caad4651802625744b28651184a51b4b504cfd986e2e1c4b78d648ca3004c63189550e9e1d543a9871112ba23bc07f88e912ca33f400a9477119e1f5c789880b1e56307c3288f2b0a5a1d3c3888a8f163a2b6460e8b67184a303c5f88b83089631b46b28e29109a212c361899d2bae2d24344864b01a65904827839d04ba0e0c3de850513053c4ea3b80130fae204caff8f13183e30745478bcb17e22e7452f8501210a398c4478c9b0f7945e663087bc9e275724927911b085610c494f935708d20d3c35f807926e6381600f858898c7004c4ae88e912ca33f400a9477119e1f5c8d58f130a5a202c631891922f2307c5478b1d15b230745b38c2517be303c5f8946d254e2e741f7943f04d2184c499892f1fee3814051884b2ab545e68d58c991cee4634248929f0a2a4ce400e8c9725525202631cf131016004c67e88e912ba00543eb891b23563caca3b8c630ca330745b38bf117062e741be865098c739dca068c629e27004c67e88e9235623bc47b801528ee1f5c4098f1322f22464b1c93dd183a2f2c5ef8bf1173a14043098075296b1ef41d68904a7bb326473b86bb0d6e124421382bd0aea512a8bcc01312ba45e448d496f92de30da8bcc01312ba1f5c67e88e923563c4c64b8965002a51dc35d86b7032e24848bc8c1f151e2c7456c8c1d179630946078bf11706)) (q (ReplayFast.packedGroup 6 0xe141ec8da4ad9f25b4b66d29b121a303cb448bde901f005c00d92ad101e01e42d4819b0d755ace1e78fbeacbb0f8c7df5651acba5942b44c6d92c9d599eb278bbeaca734045f45651976e3404617563d9fa62d22b1dc01f101e1b02b0cd41b17e9575661e8883188956b66108883184d56263c2816cab0b2efc6228c1916a62e34abe8fd2aadf0f745a9555f8b6e21daa81c01929ad53de1168044a9eb53d433340b3923e02caa7ac665124242d2a6dd305171d4cbea438c2694b32f8c4468bea85731bac2ba86b68167005405982b914b230ec61a8c41108a18b2942c6e90d6d42d635b932f0d81296648790b4857342d448790b5016600540099285117622f48e194db24c21aec35b8195031615f4419883714b201f4125891708c60ae4a3c5285816631045de801329b6498463986bb0d6e15f48b188432509536e0598c410d865952a46c46d1fa54eee08983b2a50b4d54a2091c2a16b02cc611462da2c62ef2059c0130166257c487862c995f30aca4c90b5186528e66bd8b8691f32ecc5d68b77151a2cfa407c5db0b111e7e5fa8c95169918b600a879f14720e3c40780b3195e18b435d86b70bb6536c48893ba8c5b32bc00a879f14720e3c40780b300261f5c36186f30dee1be447c89130c5a2ed247cd33311f132be00a879f14720e3c408880f016632bc35d86b70bb64a1446393b52b8e24448c6812702065232a72ca7121e152365ef90ef981e2e0c5468b489e6b30545f28b89151a2d3a51cc0b30026244c4ac893b1e6a1aec0ba948d21de28e2a6dd18d1db2033c03c93390a221622a46c013016624ec35b86bb12b24bf44898f35122200543cf9477101e44dca9d948d294f2ed479f958917bd523679a918d025a0f0476c804300ee0bf411982351af62ed2a34c3db17414eee5da947717e22f7c01a83851739481e5f9887b17ed388e5d98b91175e529c59f4a39976a392c51c462d9c965544ab494772b0a388c929862d06c63a745d1462d805a10d4316515f813a53d2711cb7b006a2df2316c4af21ba51dc1ce8c1f1e7e23a420c841b0c5a02f417081cd17c22f648948df091f3463447c867f1c4604c289bc49512b13bd62838df08f3f02cc00a879f121e20426fad0311af64c923cfc0b3121e1e7a6a7cfff03a91e7e009879f117a22ec0598913195e1aec93086b702ea15f441988371a9e2ed46fa893d057137d681885e71bb50ae60c5819500fa0ae404a4d4f9a9e498c94f89530795353e97e81e9249d32be49d80b29473554420d4815895a12bc19881cd195d1e7e059801312b224ec49c906f0d76498463992fd107615f4b0795a32919179e236921e859b10d45c440b3802a1f5c51c87630166179c40a852d059a30f45518aed166230bc5df8b71186e21ec3c683ef06d6445c46e8df1287e166c42485bf0bee288451189a5190a11c48bb42cd859a28e400a85e7102a245405980130fae245c3cf8d4f10f20e3ca8191630d861adc35d85db02ea4a1446392631dea0f2c6fa8ed929ca06d4345878b0bca40744228c2b293242d69be8b88a03b30cc88b8b6a9e2f0fdc0994ef5a2c610ec72595551e2e106a6fac677231a46b4aaf812d081614447d080469a9f2564235843b1a9e2e1c7558b888f3f2edc5dd8b5b293e2ee22f3c0b314720b3400a80130fae201c48a89170bce30f45518aed166230bc5df8bd5186e2fa45c68cc310f61e341bf8bfb120a185c82f8df109ee557c998867b0aca2d4c4188efd07d6360c18582e12ccd179e0098015147202cc1668807122a1e643cf89171dea179c6fa846328d240747c3846d1a9d40761c7901d0bb64a1446395c906a60d3435d832d2985407635b86c32a05179e6fa9333118e0d4c1a6846308760cb4a6186b71242557c33d85e71d562f947fccb8929ee2d3a6facdf516ed3bd64ac846b1e6a37d46a7c37f2a064eec6a74df5977659b45dc4dd58bbe176c26680988bcf5c245c34551908a3bf21c7c09d0136231a1bdc67b02610a4e5db8bbb17562ebc6618bb8816728e43b182cd22be005400987d7122a02cc40a85510f321e7c48b85e710f222f4149837b187a2a8c5988bbf17d22dc49408b8d0396532c1f4837f06060dac88b84351f5a237425a859b1ac632221bdc8bd10f23754a65830306f63cac231832d106e3bd435b90b50d821b0c16181e90796392c1c792069bab006c9928cc9002e00649e190312b62407450e8aa5006e008c4ff83e922b645441ce8035109e036c0719618871f5754862892f109e24cc79496d308760e3a62dc46b2849154645d8583057b4c8ca6186b681670b3451c891522be004c3eb8297100e1e6448b8edd0bce21e445e80b315462bb45988c2f177e2f545f48b8d2502532c62d83030a522fec563850114be37d485f87bf0f221e3c41b825d2bb6025405a897d12f63fe46b940b38026179c45e82cd0f323b7448b8807002a28e448a915f057a532c62d8529158e42d441b80b30d7606542a840b38bce004c16687990fae005451c8915100e245c76e88bd057a532c8af8c5b0a522b1c85a88790d8637543c286b303ea040c20496d3126602cc21d8baea16b1b04ad695ce9bab359479a4c5b98b6248436086b703d21dfc68e4c5b8cda5abc89b42bd8036498c94f9325199240c4ad882bd002e0064a2b837f073a4f0c50e8aa5006e008c4ff803501b6) (ReplayFast.packedGroup 6 0x530c3a09394af6315e42dc57afad7e309aa31cc2f174e2e345b8977928c55eb600d8019002e008cb368a52af571f746e4552b8bfa143ca9d952aacf32e14b3c8c28af5321ccbb657a78e825e22bd2d17f013e5e4404b97a3a9725d8655b976106015e8616c835aac0f2fc45e58c1d173a581c5b3579f86ee0c641918428af3b5ac403e5521a9865482770c09b013e0d4c931843108523b84168579b863e5db4217579990ae520abcbcc9705e20b9ca908096af2b0bbc898883ea207440c5cb579388d64bb443c894b184d4436a6197031cf2375252ac37d221901ae64b86b72c424e546ea801900d6551419388ca9497292c54c8aa113fe00dc50e96b314a95e462c292612986188ca484dd5947a161493086eb09ea2b6c5638dd50a515e3e53e84aeaf1b55741778623085d5e2e1be83cf07395e26ba9819722fe595c04a575381360274ba940d9832e123488d94c301b14536a60914d18414f5e04793d687a70f4c1d84a5994b22f82bc3ca9715c22c946435785951e2b6458e8c86af07011c021866ca6a74d4c2145781971a2e9c1be8b8d174e2d4c6f2c3d31bc9561697c9584aef70dcc13f82d4a21f443c217574dae9a4b0aa77c48b2269338633e83fd29de338494992832e6704bc94f54eba8da24ca96ac37d08960f3c482973312650a5612c829499c353bc1fe8ce10cda4b541e2827b0d821234048819929d553be1fe92932ef653babbfca250bf15dee1fe92932ef55df6070814caeeb199433397750a2a5df2307cba71aca2dd22d6c5610abe16b43074b4797662f745a38b81086a435a1bcc08f06f15df669492b38d824acc35d50d5a1aa19b2bbdc74d0ea2197c0478ce0a9df1d343a894eea527122c9495779879e0f5c5ab5777849e1eaabbac6650cce132c69486c0aee7122c2469526aee3199449086b6aedf0d3416a576d865611a264fc32b193d25064a093790afa3432a86c043008a0f1a775ceeb2a1937de6fb83b0ae9f2434ba7514d983a2d9c60f87dd22995b8e64b96e2aeab0e244c1555f93f20064a5b9754993f21dcaaf8c9e90e701e403b887288c31f6c2304e3d811e4a7c71e921e90cb2194420576ba2360beabb4c47506c612cabb3c5f5188e2382736c5051cd95d964c78d73009e08ec155576388ea44a2bb0c19108615d3e484974e840308043b7575f86fa11e41e79450aebb0d8c46e574fae9e2e0abadc4932ea95d66bab97552a4e27e64fc819923b15d560cb96572ea95d5e24894d5a96e124ca6a575581361d5486797538b0a15524fcc8bd05ea27e42c28840aea31d4c0188583117631c436092a92abe109c41e425589220952ba7d29b2e9b51b46b2574ba552557aba4ced122364a2c0685747929a252423588791e354c3e9e1930f07955d1604d81970d761b042d48ee525521c3c21781c525ce5d0c2c4802105f55d0e2c282f70129565608a9594ae835d045328bbd2e862f9a14ac2d705a60d2414a55e98d5e324449f95e8ae87305c5c5891311b23102ba0ca6525855cfe495936aae7b0feca01573b9212309ab9cd0d716915cde4848bb4ae6b241c4ba572f802e006cb9757338c560e72b98c01700360064528572f80322a92b96c87b17c55cae42b94b0ae4f2cbc3da865898f71b0ca6186331f820c0c63d4a65ad9a3ef4b66972718825b34616878d186a2ef45f38ae9165a2a7c5328c3b01461e443c790a9086a0dfcb8ecd650dc25ca2532d6cd18462ef4b8e885712ca29946214ed78d16182476b57299ae626744be89db01b60e741d083e104795c9eb668be7177a0dfc01a8bf8ae4b11c46ed572392ca30eab90c0e30db618cab8fc0e30c655c76b668c1717ce2ef4831936a933722544cd4445a152111270bc7df1c2d576602995d8ac1f0654b075457a53e515a9fec49527f90a9e3f582a6ae371d8c150541783e6505a9cec615273903261c180c8a8a30ecc08a811328a14e169289384a1e300f48784d118b9a34426e0cf431b814e8606693a0a17702ac85d56b388f25aca973c19925cd486e054921a9c7700fc71d560f9dba583aa2bc08f28ad5a1e28f9686ab8f026cae355a783d6569a9fec8c127f95c663f28daca82f026ca0b52c7906a4b1a79cc7571e7101ae17b806a998f0e4466357078f225c1a9b9c75326e559963229664a87f1e34a1f53318e9e4cc29a8c48f26a138061f28e00819318640644fcb85163f2a52dc07714b527e645e89f8ad335a6464b55bb8cde56ea161c2c324c1559e0f99566ad6b1854a0853038cea4c0a827c3e9209d3f1e1458fc6a8771034b5a53118e8a50ea8fcc09f2621462e2c8918a899313248fc46238656188ab8bcc851ae63174b83897cae2b422426c430d861a0c546c6876911c53ec62388fb0ae27243c5f85711814e02a425a54e587ca10d45648b0d14fe2f845f194971be2320c28394e4ae1b1c7cb84c1fd0edd5c1e443826d0f755bee4438a710f755bce4428c5cade3243c5da56e9921e309ab73c89104e2526a038c85700e15b9605c82e4adc348fca7e51d186fe474421a8d6318815b7ea3b8904a5ab199c96a866c989313dc6244fc58cfa199c7e28664ad9b2424b664da78c3e369a972c68f25c95b6e2fb88e0adaf10d41bf90d6a24315842b191210bbe5b3e8af8958a06b57dc5ca8b4107b22f7481a8b40ad9b3074b6796cd12c6309cad693f4ada7)))) (q (q (q (ReplayFast.packedGroup 6 0xa04484886d04ae0cb42198f5f9266309267bcfb7184d323667b94c1191a56ac9a44785923e1e12646cf5f12962e3a3c2c78505ee13c44b4806b2cfe01dc961918308d6337c0cb842f086632341938879046609f47af5183af12460c194968e8f0b247c3c24e8995be161456d478589e225a403587852cfe243403b929901365d4cbd3809525ce07bc0808e890d02347294cccdf22fe460c90088630b0a006c45c8ada9d1301ac27889690f0a2434b3f807725320bbc04d97532f4e0254973846b03de0794b818101086632349618879262e1f442918e891ebf252c61f8f5f16e54c5e961825d129648345d45299a532337c8c1976d26c14a6624697a69c0f06647038c9689e301acb9a87f509e24c5c6ae9299013a4dd426e4ee380f23b8a99fcb9b241a2e0298bc06b2e6a1fd494c88ad0a4e1f2c360851d2dfd4a66b9a896709e201ac3fa929919bd4b96954870f05f6071c92252cf8b0622dc65352c78bb6175c6df4e07ac72381a307cba71e02183a94cc90d2e89337e384809119421f32278c06b09e21fd494c8cb919bd4a66278896722fe01ac3fa9299013a027c45684dd16661f2c28e809904fa08c4747843103221fd4bcf8e5d121a5db294cc06b0fea337e66f8d5d003237560cb8d36826b04d410b81f499bf259c8bf806b0fea337c900919d1baa132c2aa86c1115e06443e6870f069216dc2d788fca403011402387d0a33b1adc35d81970e12132c0234cdfa2fe460c4518ecd15be064466f4dd592ce4aa403587f50fa21f2c457926305f6065c4869316994b147463344f180d624242788ca5120e45fcba592951baa02742908edb0cca19b48ce86810262248c6de4dd580d613c4483917f12124a54652974b1baa467448697451dca4a64a89519da5525a149f984cd0b521c3c8ce92009bab45fcbc491391a0b006c00c9782994b325c35b86bb194a148494e85db2a2a36fcbc14ca5992e1aec48689070322065c65295132f2e10a4180968f27e619944918fc4994b1aec0c881970d6e325c930857d2f064d84525c3012d1d13c6525809f013a242403584f10ff6145c59985d51baa241c8bf92c700423294682933ea58f4a546344dd5949601ac27887fb124f149c35b44f194962424035890709e21b0c493952289e3243448384f0924f3b6cacd974a89e324240358a4b1baa3094436929d09e2325c04c8927275a175c2dc86b9032201f417584291dff10cca754927984e3094a60806b124e3bfc95dcc6d1fe13bfe6a48efea53b027c04e953b0d6d3bfe5cb8b9b0e3a3bfa90bcb8306fa2e72493c2891b7e21c41e185db124d375664b88b724c23c6c04c4a4b921201ac483890d22fe5d1452587fb1baa5d2c77291830852544c7e282f1242d37560358a4b0ff634dc0c88907121a5d148bf8dd52a263f14bcb8513008e10a418092ba9497241c484929d0d865d2c5259522a53b241c96189091baa4a6ea608c6d1849460e8bf97892272443600d8019008e3382525d17f121201acbc491390036292a7e2c7d10f960d5c4644dd5a2fe2424035978924c2292c3fd8ce1008e3c6c45c801899c34f9cab54a4b8a4655ac45c952691971f3414382312d1a4d623d0cbdf17e2309ca3d90768e131f4493187ca8a4f176c2eb87ca89bb1f342ef87d080d701ac4b1974e80d75b34ba7896d00d65d3c33c873b09ba4a0c3338709253e149c484890d2586241c5ef87a108d64554bd787852cfe557456d80772eda292a3d0cb9d0e76232ca3b92d518491c260cb81ef1a6d149e48689071f8a338409796bd2ce62adcbb0842889bb5d3c4b6974f00d61cec96789210d82065c33c977129861b0c484890709ba328455f952289bb241c39d92cf124219e4bb894c30f421b0c484890d0852232c21994c1126a3092035d74f12da2424ba7806b0e2257044848741120e1cf4a93890d0a4e0bd426e929d2f6645546ea44dd885210c40c886b10d6a5db4b30406b92121374b5f84dd121201ac23597ae81b3175c2ac406bae9e241c06c890909ba1c240358d3722fe44344848907229944361fe95c92b8e35dca958a3c89bb242448689072e9e13743c288cb23065ecc1ac8dd590ee0cac56d8a4ba58e443a465c7851a6e45fc0c893612f225db418088cb14791e1603d86eb27291376ba7890925361374bb996210d86530c71c955c89bb5d3c48380d900d624244868d3703223a5426e87852c42160c37594c326c25db4a484785aa4e0bd4947842924c65e9226ec3fd2b920f14b10878525ca2c7a035c9092e9e01ac388873d0e821374a9396c32c3e149e245928f05ea498c69d83cb07860ffc777406b920e242461292c300d65304636406bae9e241c484890d221a01ac29385292d764982035d53700d64a748c197b309ea0bd443b832906562b1ca5d9245149501ae8bf97a71baa01ac73c8f1b2d76498cbd15537aa6e4a748c197b309ea0bd443b832906562b1c92295eaaa6f45fcbd38dd500d60bdc78d94c32d76498caed510dae9e241c484890d01b201ac37794c305de5aecbb9910d22fe5db418097912a6d5aeea6182ef0dde1bacbc98583221a5db441f5695ad7610a421883232d295afe5ce8c2708f25afabdbc31f24894a76375857d2cde455494e84a0acc334349b79660af6b30ac619978d8f1a20a28c1c4a10e82065c8c1978d29955ecea58955d0942) (ReplayFast.packedGroup 6 0x242c47b8c22af4703fca1c912b033523de8c387530eaa460c32389190ff222ac3aa88f712aa3cacbc890550faa392cbc9c25d173a2bcc1d85791803e132c3e386bf06b6066c03b82feaf172304911577392a23b4ab56cc6d2737376c5df46478c8e22d44fc8ed329e650bc2498b1a9da71d4c3aa8b1a8c8f5dcc4558ed3262e191c8de849312ca242c9cd86f504261fb4235962d0ff2016448c863b029e101492688c2994b329400d539b8d6e1aec64b81910846109ca9d8b1b15be175c2ba93e300fa53dc9cd4ed38c8e5dcc3f687530eaa3b4ca93958d89225632769c7550ea6460cbb988ab1da62c6c4ae809703323434887858912323b8a769d7730c8e22acab396bb11ee23bc47a8ed30d6a132cb5684309da703fc26686bf0b721f1c0c88ed300f95dce48a86471216205c8c3931719821ba466e86b7192e065c8d0d773230609f445f91a0aee75194a93576f9b4e42aa493cb81171236b45bc464792165dbc98b962d2ee622ac4ac896509264d6494d8927122a4d6423586f526ae084cbc5801d02721f343238919029e09f4b0488c2af1702640cc86c10b9e175c3e7828d06ea23f419597b6aee75dbc48a9773198158b698b83ab2356123c45f962d1c795dce98b86e919ba1adc0cb85272a4d33064888cc0aedf1d4c3aa873f230e22ac9ac895d12aa2464bb5c969069210c421481912eda3b8cbb0c60b11f9579661294c72bc95d3e5d28c4117165de4b5c839c9eaf4d5c37886b105ce0dc43058f5708595d2e1408f48a30f242c4889186ae93308c5e58c0f1eaa2d9aba2cbcb1bbe303ab9ac5130ab15c0e85a8589256601e476c55158ea61d54a8a56cf840a2d22867c95903d64acc36084cb0f95412e45f96ce8c7b458c8254137803e06648678137192e18f406841358926065c09a56cd892a5642b61d2ad2a764b1c9b6509b96e22efc84d8b8cad7f081459f56bd963e0f2ab5dc7530eaa006ab46c44b2f155a167ad8ebf1b4e35cab30cc61165d58e63a988bb29e5587e00b801b008157ae2358e84ab87179c99255c19c9657021bcc37924c65dbaae0cbaf1722325459f5275a2be12640489274aabb3f4c5c6520f8fea483aa9bc9230a4e1b02a95c8b92445548e45b92ecaa2b148c384551385060ff4a75d2731ccd536629384cb0e1152ee3fe828307fa4bc43e88ca11ccd52462c292aca89722e442053ad97763c9c5d14785857a1e149cac75526eb124c6ea5353832e4b962498c9e8f0b0af44b08784a41f22ac9ac4785923e1e128c1c0210032148c4608f108f0b0af43c2875300d6232c90780170922460a465c019296e2304465520f92120af44ad82bd0f0a1d4c03592e513f2483a972c01b24013ede46080970a261f2a3c2cfb7057a01ac98b92e5123e1e12972c06b057a4c5c00e8199192e005c36085830aea256c9725317892247fa3c2c909262e006403582bd12b64b3c3c25317857a01ac900929b19be47fc00d529b917e14743e54fb792c60af27abc62311f93b9614587ce8f133b8c77287889b6f32447724c9f81363bca27acd5d003113c62d984f4857b0af403584f10fea259c4918c9f0042357400c8741032e07cc7689657121a3b947718db6993f01ac15e84f10fea248c4b3890d193e228c7ca8a4b289e06447ab87411f6e48042c290591dca3b4294cc479174d46765cb91030ca93d5e66f8f5726b1327e03582bd09e2327c04d819703e63bca64fc7f51246337c64f9201002e460e4b48d3a993f1fd4491801f12da460a491c5dd0bc21f2a278c90709e11f0e5fb94990ca913c615e890d0f862424278819703e6595c8ce44f180d60af427887c312124b0c00c8c9f25351f0e035890d09e20af449187ef262e4a6464f9527032e3edc04a858520b25d2c41c80ff0f862b1a994c4cd0d6a10c298bc06b12461fbc27882bd25324c5c64fd13911720bd442086b5193e443a98bc7412a4d4a6603589230fde483e486919d984a25d6a6394cc9247248c4ba51838ebe4fcc3844fb783e207ccba44ef3aed610c2491c06b09e20af43a0870919be3bcc7ab890912453d5e45c82f5108234ec2c280469de71d0499480172401248e03584f1057a1d0466f8709121a544c4b48d3b008e131c26583491246095c43694c1057a309449794cd0d8610cc35f832d032201f43bd85b886930d341a487cc92d30d3c1a987cc92470af4035874109e2544c66f8709121a0a0497883531a76011c289835326a6460a278c90700d60af42f085dd1eae5a4404f809d09e24b3c14484a112d113c6035890d057a17742f08f570f96176439e809f013a248c2788edb15b65d2c2da96c5194a5362278c74d0e7a027c04e886d01fe329477996c525523b9417d9244857b13c44b682bc84930924a254c8d9706230e5f88b9d11862d224b4d5c31d1d0af648f82bc8f0b149c35b86c32a450af6278896900d61e1415e891d0a4e1adc3618909295a4daa15ec583116e0af23c2c4f112da1e12525c2ef10ba20ea3c2cc8d09e21e14035891f00424acc0cb801905e224344b48cdf0852008477185890d6e1b0437781971495323648f878509e225a40358fc51c0e4fcc023919d0996144c36194c30aaa026c66f8fb7121213c44b494c305ce1bbc214806b0f9a21e448684330602460c64683cb07860ffc9075183869a3b84167840300ad3ede173890d0692)) (q (ReplayFast.packedGroup 6 0x3b6403b846b0d7605d448c8915029e21d447e835d273654a4a5297052c15090e27186b7065a090ab05d6ad2b0724b42564f29a7362e32121ccc112ba090c27186bb02ea246448a8f29295311aca544f298c76242c6608243122a51dc4ae955d09c61aec4ac88791162203c60e81e92c0e3ca41e5957f84ba1eea794cc1d2c0e51dc48c8e4b120a209479487b90c9e2fc2ab3ce4b2bc90cb648a908a84872454660891909c61adcaae86bb032e54ec0c88c970c7655fc8d595670846109cad2857528ca01f4ac1837504860cb4421814f18da2092b03c7df1795560ea3b9606aaff22c4b11556789c62562aaeccc1116618ec485801512ba138c35b809f206e1aec0ba89191eae2564235834b029e42ae47e8f6390865ab27abc8b30922256249ac1fd188d138e39f875309c61bc430593570d86461c4ae890b0c761d5400a8f632386310445983711eae23f45de843b108624d27b1d1870c76242c00a873f0ea6138c378860b26ae0c0c37a86c312ba1d3c38890ab065e22cc1b88f5711fa21bc7b150ab8e7e1d543a9874f0e225aec66493c3002e5cc400c8f2525021f7c2808a5313fe00dc50e90b32156223c448970d13493d5e39f8753116612447ab44e39216402c48a84e2a1e330bc5518b3118322fec5ea8c37177e2e3428087df0f1a1a5e85984ef0f79138e271918712ba242c3a7873f0e2218ec34b943902ea24646128c1f183a2fc45e58b83176a14043ef915b21662074aba46979232309479483ab21e2034c32586970276307c0148c1d163a2fc45e58c0f17062ed4a638e6307ca02dc8ad8fb1022e21344d590aaa1e32e0c5da837f1ecb0f945344f29923251dc3138e4b189a0564482964f2c1657fc2d095e501a606c405e864b0d2e04ec07389b71316213460f44ef911e43c2271cf291f3650e46868915123206448c3863b121600544ae873f0eaa1d4cb118c2509c6182c03e84ef2d760dc447e88432991138e2718ee311ee28f2794c9150e7e1d3c4858919230e18ec00a895d0ea614a43aa8f29075638f44a892c10c1653cc03b83711ec94b0603d8ee327b13ca639f874f121624648c3863b002a25743a985290eaa588c960864b0d2e3ca430594f300ee3d94899837106ea4a7cb0454f38ea601f443a819111fa1afc4aa858908620d1cb5d4f298eaa1d4c03d8ee311ee3ca49ecc7530eaa23dc248910f033253ca960c63b0e9e1d4c3aa890b230e1cfc48c9623002a25749ec860b2aba01f49608f6506ea1012aaec7530322070c35f910f2d761622960c60b00fa4b0402c83751eca22cc00c961e9ecb23f44aa976d1ec94f6631d874f12161cfc8c3895d002a1d4c294875500f201ec77188f727b24b0420380ef29e6559c51e54f3885610a435a96c705f54f6602b961f01de5b4488752c1a58201f4960860b28ee588cb03930386ea0b5c19488fca58351dc03d8ee311ee0a54b0348f780320bc4a5b842890132a4c5909343185d1f8e5c28441185d191e5e98bf9186a30ec9188c2c8c77191c31d87e326e625943a7895d285e2024161846b116a242c47b86c30dea4d5c3788ecd0c1620ec7da94b106325e0c58d88fd1232125c0f287f9080a4c0c8d3d6832c9e3a2660c955d177d23de9b9942f058622d435b86bb2f6615f40f588ef28822c6a3f1c9150c76191c3a7942f10120b0cabf8cc10dd2560c66e866f03de1f8a404c8b50e9e4c5ca798c99163518ee48a86470e9e23dc4558e770c76026cbdb87f9234d18ee3238e8911ee22ac40486f10c763b9e3a7809f0a42412c9ec96c28c7739dc048874f0faa147cb81863b0ccd202647b895d1d12191c4558e7708d620243a786b70d76422c0ba81eb019a192c48c814f0cea255cb56939b125a52945d98ee7167d3a2647b864711561d3c98b962d19322c6c290866d0cca19d469492c091ef191c66088098e9e560c66e95bb019e07a4290851f1952011cb8194b71ced191e47b86470dd21cfc66e8c7324c250bc0f5852301224042323c91511ee22d43238809285e0b0c66093730a4640443e5809106aa1fe447781eb092e20ecaa082ed0519202647b88b50c8e242c3a987551da61bf440491052f4a37ae45a8ef10b0a148c808834f11de20ea404c7530eaa460c47b88b50dfa3b4c323890b1bd6148c488801f0b0a20247444deb9bd61c2247bc9150c8e23dc4af89652f255ef64558978af771f945e548f791ee1bcc361864712ad5ee64ac904b19bd5ede04e90ceaf4f2564bd3849505064d642eb87ceaf4f5e2c24c48f7af4e23dcbd9895911563302bd9c6b70a4e1aec0f58cdeaf4f2454bd357af987a37245b8479b8f3603fabd3c8f70c8e5e9c4ae91bd20365eba8d3c09d03d6125c95986c10042132c8d357af88d6257435d891902ea52a6a54814eaf4f191c660895f2f275304af78c2491ef24548c3895d11561cfc3aa87530e22191c47b93592f4e1b0c9ab83032f255e9e8c387550ea622ac47b935912161cfcbc586472f4b545402c801f29b21f2c3e695990d7e131c145864b0336511c48c84050d2e06d40b448f7a30e257439f87530eaa1c4432388f70d864d5c18195272f270cbc7b1c4092a5257fc5518aed18322fec3b7876d2e1a080c2f78f6291ef1d4c3aa918311ee3ca6b5d94d291ef1d4c47b85231216461c323891918461fe445590550faa392c794979291ef) (ReplayFast.packedGroup 6 0x40c48e192810032515c8a88a6890ef026c45e887715b53c4eb0795d32a813b4e72583b51739356e07f896910752b7e7898b828dfb1d543a98019117a1bf22a1c7550ea622d4ab58ed315be150c6ad4f07ac725d6c00b4b3797f62d4c5c68ba707d62cda711c09d0b064ab256dc09b13f2066a548d4d125e521de03c807715b621dc2c295de90db1254a0342119c9631341088e2322125b22320c6410a9a03447839055051642422a6d56b15be15346ad421197022cec5ba8a9116f9058609f8cc10dd21cfc3418cdd122a257c35b886d02c2391c07f809d0bfa175c3c58561036a0844029852722990586660891512be5e4c09f8cc10dd21cfc34186b70c96337448c8f4502c224544af819729823094a6f8e75265505862fe85d70f1605842ad55258bae132c9594c6998d2549403e936d0316006aa92c0790af202540cd552189225ac28acd79722b104de09f86710d12007409b5321a42e2e7460e932110f639b2548c20507b22a42a6fd2812f5a40c2a07cc191ba62d4a9aac4cb1e09488e2ce85970ed9461e3ff9222a2f32efc79f8b8ca12315343e64f878a261332789cb9d15e6230a70bc8111a3f01542ae4acba9be5e7231dcb87171218367558b8c836f03bc344864a827f2454485813f1845054ebad91c2827f06dc4b28915123204fc0db81530dd231cc35b857d0c1a337456581e10f1618ecb76890b1896257c78986852eb6532c18187630c4e1a6c4128bb517061dd48ad85a11c2d2b2e48c81b70dd2054c6398acb117a549a565c13f036e257c37486b719ba2b2c0a992610afa05d4639895908d6053c7b194412a492b2e0db81530dd231cc4af9758836f24640a98cc1114a04fc0db895894f7498435b86bb0afa062c7669354836f054c66088a50c76242c00a8a7b1a3e027409f895d08d60b0c0f281eb092e07bc35d954115961b0c42e8fb500b206dc20291a701de05a268fc82502a6330453d8d1f2d9631ca68fc153027e33044128a7b114a256423582c3029e347c00b8019264a45448234d1fa962210c0ac4acb8d82550481b885d06ea23f253dc153027e202645283a794960e9a3f1d2610d7614940f48cd28de330ac5db8809173d04fe485813f201510261a3883a8487245c60e413f923245e426781530ea61cfc8c388a50c76242c00a86f112ba233c3a785290eaa1c443138f8715961f8c09f82431e4a4c9400b973100324f0c81895b1143a27fc01b87df0a02398c1f2837f12620e7405b8e29058a35ec29a90851ede0c543b590091a3d090e40c869b065e090c53d8b09178a2f245bc8bab07ca10d41bf81591f6238a42048d7b073a1b7418a90171342262c4f789cb21c6060caba4243914a1a6c3ef8f1302b20cbc1218f6f21222a0c5668baf16fa42b46bd83e5062a3ecc6428c5d0bd213fc29a509190861f7c28085350bca593c47e939f125a1dac1ae8f2b0969090e7898a8b17de2ecc5c096d9212235ec1f285991d660c5480f413f95462cc45768c1917aa2fec9408bbf171a090c3ef85011cc60cbc1f2843506fe0e747d880b70a6a14e42f4813f1c851f8e34d8a9315ba2c845e68bf318222e146178bb70fc63324a0788431c525b7404b8d7b210a3dbc05a83151ae62714ac5897c95974dbc56594bf908652faa07c159185d3e1e39f87550ea61d3c38889f92d763e1a8bcc1530ea61cfc8c388a50c76242c4ae874f0a521d543888ac712323e1c8bc46f18dea4d5c37886af1d9a182c9dcc83d063223f28bcc015122a20940ac88432a4e56e441d9037068e23f27c3c9f92abe3c9400b973119924f0c818928122a228744ff80370fbe14041f2844b073635a447f89310f7a0c5410d976e89c70fdc1e242438fbe140473190851ad214d485980c3022a23fc2e1917882a7138c31d82430dd21adc49095bb02a52f4e3ec87df17a1054e121863b1216054c5e98c35185a2fe4918972282a724640a94aad983a2f2c5f887df14bd28fe48b94c082a7090c4b284e30486257c0a986e90d6e15943b1863b0c4e1a6ca5e8293147e1a147c38aad17a2503c5bc4f87852652f45928c33170e4e44853915b2a7a213cb134aad852652f4556878d0fbe54f467e92eb109621347898e1787ca589a51fc4e30dd21adc66e863b2a420334192c38f06491e7e23b8c6082a7090c4b289191216138c12186e919ba1adc0cb8153189a4ee431d8f87147e30a454b8b2517ea2f3c6198b8708960df41ce80d323a65484342879f169a385c086934d110a43f4b3055218dd22454845864a947f4ee451f8bd12cda2de251fc90b09c6090c3748cdd0d6e065c0a993b912be06440cc87630c76189c34d8a3f060654820a9d1ab091e176cada9263078657241e5840b02a61a143255521989a3e1ca9f8c6d1aca112cb36837d10965c44af18a9b04bd2ab6615966d170928fea90846900fa15d447b96e3147e008c6618aaca773090c4af863b12ca52f2121c2432737242c80550d589ee14cc86a432d891e0cb2126c375049a0b5a277d64f185e2a8c5988c1917f62f5461b8b8d177e1e343ef85011bde1ef444884ee8de70664703963b0d82173c47e831906464912121c2430de61b0c48c89152d410cb61d591ab223622cc45881971c79090e271863b12161adc35d89212aba33044ae801504865dc43368675019e07a494f8d29277215d42e78e772356))) (q (q (ReplayFast.packedGroup 6 0x46ac8bf8e7702710ca607d91ab027e0364275890b02c225742ab86b70d76391c2eb8197032217fca0694470652230cade43298d1206dc2b080d300a62b6c5c58ba506fa5d3a163d6832a523a2209ac28326b9036648a80d90d8604d40b2c64302c104dea9286c081b304d40b0895d08c6059407d890b027e155c35b86bb01b23d143258671163e04dc16388b1101e06540f583cb078a2394476840b04f60abc8f78c68858f04dc07d86bb027e05844858557026a1adc06c8f450c9619c458f891502ea25740b2895908d6125c0a7953b058e55b42ff85750bae01f42ae805506ea42aa163c07900ee44ac2c485ff0bae23f42ae82c706ee0adc1e34137827e03ec35d81611216155c09a86b701b23d143258671122a2b7a06cc6890c96036407b80cd1db207ac333895911d622ac9554135922a059407d890b027e05842ab88250c821bd49ab832d0a9a04dc19488b1026a318a194c90b027e05842ab80fb0c824d5c1968137104a15340b2895d1b4a0ca209bc16112ba04fc09b8dc08653101c9ab86f50d86155c63185ff1bd20dd447e88432eda0ca418f8429059e053c12e8b369bd301542ae85170a1e011c1758f5f0866531c214846b1bd119060b280fb0d6e1aec64b81970c82176c6314eed85f64442320c13f02c2242c2ab80fb02ca190433888252356375e4ac88c388d6230c0a74b37966e35946204b37a3be2cda412c0fb121604fc0b085570d12370441281971b4a1b04a9288eb0ab13706703819901b21b02412c0fb02c204fc485855702ca1a243209357065a1bd44ae88249b4b124c4ac48258d12084c63185ff0ac6014c412940d080a034c09c816c904b2b6c61146418d6e1aec64b81972a76036400c8589008e587c3028eec81b317fc06c454d827e19c4bba41b784261a242a64165922a05840b28641036d190e4ae89568c83058407d8f5682cb03ec0b088b3013604fc35d891512b2125424880cd0c961a243388ade81f7246407d864302c90a4602982d081f705843a9875501f6005c09f81652872063c4ae8825019e3e6cacc890b09d622cc3a7913305220acc56f45578fee0052148c4e700fa0dc427591fb0aae154ca5f88fc82cb245448c80fb02ca1d4c3aa80172b1a05840dbc95d203505963a980fb0eaa005c412813f036e0584459801f003a1d3c4858291092a0acc58f80cb0d7e192c2c4864100f6181400a8f0505fe15740b280548567125415942918ea603ec3aa8017104a04fc0db874f1216392c1488cc197162ef45fc8ba516a253446d242918ea603ec3aa80170522209600f816112ba0664686849108563b8c2c440fb92321d543a9813f01f613aca93813f01f6137c275816112ba025c41286c326ae1ac44ab84912a6121de24a828506b5209607d813f09be025c275874f104a3bbc43b8adf11ef1254b024877a872242c3a7821902c222cc09f84eb0eaa1d4c4ae849111ee06441788433060211a4b4a968f06060974142827918463094a3b8c8b15b6307c43b80292b7e00fc60e92a1163a303c5c18bf1242e1684b42482581f650e40ba813f09be025c0b084eb121625743aa874f104a5994bd18efb00ee06d46608579050a096c11982d92aee3092660c6891dd22b0e0b691fb00a61012412c13f0d12058445987550ea61d3c4ae890b092223dc0c882f12eda11a4899969501fe0dc4142827911fa10142a9924c81f71d543a980fb04af2454a9340fb922a058407d895d04ae406a2bcc3fb00a65dea2a6d5d90a8f10140b64257ab1a03ee0b0890b027e0a1c00a80fb04ae0a44611425782c22574231874f027e242c24a82571dde0ace43682b284af1a24325959901ee59049aa8285008a09fc2ac82570af223c4b4d807c852305843a7895d027e0a4456f452b8362407c4c58dc11bad0a561678ac306b50a46344864b01a6559a143cb130fee0a1c7db40fb9216308c0b0890b027e1d4c3aa80fb0c9614ac00a8689092222cc4ae87110522443c88d8ee329e617946078d8116910a463a7813f01f6192c3448eef09221d543a9890b052257241594291832204fc0b087530eaa03ec325852b28ee1d3c344849111660cbc4ae8291012e23dc178843308d25a54181825d04f22cdc6458adb183a3d7c60f87bb036256fc447884b173a5e145c191d317e10a4609f86891216101c35a8161002a1244459895d004213342a3854f052a0a442a685b910862094a6395be8a9b0644565807d084a567a14ad303052914ae459854d1e16132c29540fb99823d1407d910e998312440b0895d01ee330488e910e998303dc06987550ea605844ae813f12161ad42958c231982025c47b83012ce62b6a660c90b18461ad426684f728ee1d3c24887550ea63304ae496411916097443b4cc181a605844ae8adba42e579243bc7bd183914ae7c38b13050e025a0b2c3732d4905860b08cc10e7e1ba435b857d12be33740ba8c7302ca063cb4c81952ada246445e8f1312b211ac7b1814e82cb24640b08cc10e7e337409f891512be1ba4639926110ee242c34181652b4a5d6ca65809525fa07840f482ed285e1e2c6768c230aa619248fd852b08160f14a0f95728a57576c13d8ade82cb0584660873f19ba04fc48a895f0dd231cc930887712161a0c32580d31e8a2b6cbad81eb03d250bc67680b30a56157c0298165078a55cca0f8c2295b7) (ReplayFast.packedGroup 6 0xf141e5886d079a0fdc12e8c832c062d2c5b4920b1ba60814085836b054a1b5c72b961106263e1217fc50510f6184c85e8d07120a0e341c5897d225226c4500810b01ca5c5431a42dd8c3e240c1ed879f28a10b2e48b8bf081b359ac06c42c9926a1dc2159c91717bd0a5628285070c260f3c88a826f23a6280489497151f7108e611c912918ba0b7414a42398a0e482c8e98113225231741158239052b3e4464291730ed90a1e5ee8bd916f6313ca728bac81b3024c3a780d90e220a1c0b0429387962e5212cc35d2f41058662580ff170651dca5340ff8922308460f95ff17be2a3c5f88c1d20ee373464185070a0a040c64d825d07962e7206cc0ff118203640b08b8b177a308c98e825d05162e94236920c82c3036407f8093050e308438895ff11822f7c6078b83183e0cbc8c38f2b151e2b645da8b6724163ecc21e95d720fa04fe43f911681b325e44878c230922230407f80930e9e1d543a9871101b21f5c4658fb71a760d3c3e784f702c22f7a06ccc210e2257fc4bc80ff027e036460742118ffe1f4a06cc0930e221d3c5ef849111821d543a980d911963edc69d834f0f9e13dc0b0d07717e1036604987110e9e2f7c36d86d7118214b43ff80d91e562fc469e86131b9a195456c8b8316ce564c31a810309ee340cbb280d301b605840cc80d082c33c4451e87d5096e09744be8237054903662678491127a0364a90854927b104fe24889790e9e024cab484cf0e22303c3b685e501b3096449c80d881ff024c3a787110d22058407f974104220a4c657953f2d3a047c1f2843506fe04fc14a839d1ac6377c2fa80d30c5e18ac3b8853d26fa07dc0248bf3169646e46e64295979a1e34b2c40ff81261d3c38880ff0d8604e4143c90f12f104e6ab48c0f2e8a2f447c087c281ff25e409c895501fd04e6487874f2f1601643aa88c102c2024c34887cd2a2a0a2c00f8139080a527456f40ff921e1d4c3a78755230623040b080930c22205c140829501fe1f54291979109965ec41b786bf00fa06d41434295902e0a04460849d22660a1c1ad831f05fd0a1e40b869105920b2c9d4924d15bd08465e98bcd0fca30aa0b0c49112f209640b0821084b332443588c9c84231d3c4bc80930e22243cb51416182c212444bc8969127a10a20b0c9790922184449c80ff01b303642dc86b5127a443a09fcbd917ca2f0c89f8be0823f30445ee8bc91bb22fba06cd3791595024e0b08965123209649ab816101b2229437a8ecd1f6a5b54361811f0126242c09f895d04220a1c04a895908d6079424b92af234e1a240778ac2850f0364485813f02c2155c049811f04b208444ae88a526ae1bd476682871f6a1b0c16242878bfe160c9dc425b990a11bc812425992320364639811f012605844528a7b2062257494086bb02ea09649928e412949096606c8093042320240b0411f827e058406c952d023e1bd4143411f923203644fc809302c2229489b890b027e155c4ae8e4b023e13ac12c8c4d042219c43328e770cce14fc235834b029e040c47e8843184a456c1d98b9084b3024c35d80d924c2058445289f90136027c09f952d12ba242c5c58bbd1882456c4219440842304fc08f84eb1216058404986bb01b2498445291370aae05944fc809b013e54b431f82872882256403b818f11e20d5404b91212c56096c0298ade82cb026c04f8cdf285d047e06c89f90136024c35d80cd24c205844529137013e04fca96895d12160ca4325867128822564421846b029e49f48ad94d12b81024e48c80d902c2047c04993570d5e296a08fc13f02ca13acabc409382c225741088463027e059426f87550ea60364a9688a50c920a1c0498215065a072404b86b527022102049c16101b204fca96816512ba084426f890b0eaa1d4c452825917162ef4620837f1f3e5b74a2080970126040c08f94d11b462e9212cc16101b204fca96828700ee22940db81650c922574108846309be13ac48587550ea61c442ab82952dba23f4a20883b1ab6025c12c85e50aa607240498ad703ee040c08f82d1189a3b4c3b89346852b058406c813f2a5a0a1c45281b702ca19244aa821109d6210c14a818f01a21afc081811f106a31341ad825d1da50a5609f84df121605844ae87550ea622942a1809727025a2c43b8408842304fc0b284eb0ea6058406c895d2eb105963aa875302c20364452816526ae1bf448a86af2daa296ca69416582ca05844ae87550ea60364452895504225aec818808f002e4a7c9408019264a454482383cb2b8508460b0813f01b254b410882879d9a57b2108c75501b20ca410a8161114a04fc0db895512ba0594231874f1216155c48a832d02660a1c1598e4b1982101c231821101a6072435a88412b720d3c421829508130564ab9432d831e40ea194c161027e1a2432580f71d9a574cb3141b791e610220b2c7550ea61c44485813f02c2155c06c895d13f2557c78396bb1e4a587c023855d0abe17943448d81148103ee0a58af481b3246406c80fb0d8606dc09f84eb02c903ee09f80fb01b2058435d8175036e257427594a92b7906de09f80d909be13ac07d8161036e56d445988b10d82381c0cb95a4836f04fc06c84e709d6242c0b080fb0aae46ac19486f526ae19146d2832d036e15346eb432da35605844ae813f065a124494f940d288e04e4bcd86f2865b)) (q (ReplayFast.packedGroup 6 0x244c049871113f21d3cba086432e2613dc01f84950756024caff89f9065e341c6e6810311ee1a5c35785070d621b6c35a8b89059a0dfc7d98d631c851b6e1e694031e551ad690583ab065e1ad47d990968d6b31747218dd3040a1b5c7c88c47086e12d2358c613016a405c04b8635099e2b1a357cdcd020600fc1d5832f18565bdc5c2843506fe5b5c7d9839d1696405cb9e8e4316d217b42e591168d2f3734081803f075657fc1978c11170248fc28383e5086a2d1c1ce8d632e7a405cb0b81cf1c85190e83b97128c8303644fc96f08c23184404987110e9e0cbc06c89f92e8257fc2af864115362fdc6158ba32bf2141c28283db070a5142320c74f2e2600fc04987110e9e0cbc06c89f92e8257fc2af8d070c82190c28385051cd2244c324cdcd1c9631345ba84351ac60e747d98645a02e390a321c71124163734683832f173e0f6c23683851e4e044c08a91a90a0700fc21a8d9320d62a542818fc28c8300fc6088b9b0a0e1414734461181261c443a7832f01b227e4ba095ff0abe1f0c83b919d17e62a0c5668bef07b611b41c28ab31e4e0ecc905826f0c2218fe4898b7c8c230e1423683db086a37b41ce8fb31b2602dc7e1897b110a1ee22afd49514ee2edc5d78b910caa195c089811522521e441c380348aaf196c8e087bc8aa7024c2a4c90f17bd13be5648b0d14fe2e54afb83db070a3c9c1d9826f0226045489490b30caa221430e8e688653024c06c89f90652257495380d90a9213dc4ae89f90e9e1c44049854309dd152645e87530e9e3e547858dea89df257445e89f90ea61d3c0498be9175a10ec49888432ba620ec2a493cd069e2c4c291432992f213bc3a780d9117a1d4c2a9828b0faa57a41948c228aa7024c5f3874f17f2184c4fc8bbd0e222fe45d2865508da13dc80895c504ba3d845b744ef89de03643a788bd13f21d4caf48553175e157c5cb828b0aae1f522afc74f0ea60f6c2368f2704ba40442abc32917e1154e06c88bd0e2241dc27b9011069e24e441d44ef812603644fc8bad0a9213dc2774549917a404482a825d172a57dc294c3db1e4d13be38880930e9e2f6432d810301b257a445e89f92d9a024c5d6874f0ea62e54afb83db1e4e09748088bdf0653217c98e936f0a45070661a8c4117ce305c6aa8c3a823f23a45dd40d981b2258406c874f0126047c0e0895d21ed07060e0874f0126047c388869b065213bc2a485288a9b245c97c45498a8659446e695ff0a92304c5dc88d9186d152628285071a0e00fc309832f0f1a241406085490a9a1b64039893324461b64905970d249115360608103065e2efc4a7838b092a44a41e2810b07ee2d4a2a4cbb3183251748b1838b01461b84ad4452994fe2c345648bdd17c6525c5f08bad17d213ae21d8e2922c621344258d730a52241432a838d071613aa294c9c51206187c6d382e12c3913be049832903821d3c08f974101b2233c388843d0c260d6eb28835b18262ee45c39063186d0d6e3c691792d120d6a08fc0d90126257408f8c1717ce0dbe62091d526c9047e04980d912ba1d3c08f82cbabf62fec6b2823985962df208fc09301b225740e08711023e245c5ef832f20ee309460e8507181e51b4051807312665c34911844d2f09047e049871101b2233c0e0895d087a184c08f852d065e341c83b8dcd217a57fc27782390db201cc3b6876f244616fc2fc81cf18ed08e60e080d912ba024c38888cf087a341c83b8613217a57fc2778dcd020613dc08f852d065e30dc5c68c2f0f1a482c2838505184a14a41b78ba70226045464d823886df1d4c24888f706de0f2c04b834f09c24ca2294c5050a0e0e0c1c0912912fa5c340fe8a210dae490a277c6131822304c5c08c190a0a31b47ad806f109a212c1c1838118f110f653f8b0d15922f745f1949717c22dec5f4844b07ca24c4426884b1c52262c4d08d73136e27d421e89050caa0e0c1c084eb8a0a25f221ec9030c3e369c1cd839d046e039c1028334823f047c049874f03821c4448b96a28527581c60e411f8e9e0704049832f0e22047cba08293065243c4277953912de573436c96e086b748fc482432992ba0362149ca7f161a2f745ec8be3292e2f845d68bc316f61f7c2808696823f024c06c895d0e9e54e406c809312ba1c443a781c109220a4c08f84910e9e1d4c29487110c2651ac36c80731266133c960843315950a4e5f38a7f161a2f645f1949717c22f0c3ef8e630a02040c85987bd1ad24214447825d05ba0a4a0e0c0930e9e036445987550ea61c441ad87ed1aba1c243e6895d09ee097414581c1122e3edc1b784090a860ca45bd41c186b6245c3a9874f0eaa03641ad87ed0e1222cc3e6828b0126337c4ae84f7220a1c44202976b038210242a1903517d10d6e04980d906b6257421e85571aba3edc275950a8a8741dc87b44eb916612440cc8d3b08560d1c919860511fa188c2d58d0c893b1b646e9443d81b225743a780930e222f7c5f88c0f1796309430986d90c623e0483b4409a92a19545d7436f803e024c0cc895d0f12443a1adc093262603620e0c0590e9e024c34887550ea6493410981b5037a01e40e093a50d7e381477440d981b2242406c832d81261e14486895b176a2e0c612946d0ee90ca65ca95f724190a0614092f08593482c2fa8f8b08c213fc164431f8c26195c081832f092a) (q (ReplayFast.packedGroup 6 0x3092465d46d125d230e97c8be890ef0f6c90e482581b21244281855e8ff70ca401a871b0e3e0e241c38c5d12fe24cc05184d5089a556a321cc110fb230522afc0ff12f1140e4598958875b19641d687bc861f1c7c8c4430d97c62f845868a7f17ca313c422887b1c12545c77e88dd11b639b436e86df061e16f44cc40ff92ba03fa0b0cc3318561e3404d809f012623a40b08cae81ff243c07f42ff8c2642f468387d90f1a21ec661937d1be232fc73690c50eca195c90582fe82c344dc24a87fa827f0f6c23683851c9a0ecc4828113022a1e4c3ca897f13c2317413a85ed027d03fe2a984b10c9a024c07f97410c260cbc06c869b1a0e42f40b088bd226e303c1868b2918562eec5d183db070a393421b82dd0ca90c3634d832f01261934258855301fe5d0462580d902c222f489b8913061910de38d846d1cd2002c21b430d9a0e140c607855f061a029c57e8b011afe2c12186c71b0e3e31347258613217a341c5da8b831f5e35ec1868b9d1f8609bc726455f8c2642f432695ff0caa190c2af4503989a392c3098b2118222edc5cf8b8508da39348e98faf277610dc281865482c3024c32684b101fe0584327cbbb122632ba0b0c161183d0c7e1e18f17079505862a986130126193425880ff2e82312ca3b869b183a32fc85e8d07065e21ec8628c0f02c2193c43d90c51be2320c683831f05ba2e720b0c64d189621ec862861328ee32fc85e8d07065e0584327c71f131a287c3278bb481ff03fc7de47658e3e263462e8a092e2a371c3b296151f21203e6e49117109241f222dd05f2ecd03fe4878553092227e432684b101260cbc04d809f189651dc407887924c60d4c22d8d3b01fe30743dc84f7104a48ac1e58431026657240af815b102216b45564825a8ee184c60e87bb14be1ee465f8c0f18421c7c30990bd218a26a45ce90c50ca639b430990bd1a0e484c14a8b82901f1244404c0d912b103fe32680fe8ff7498c3cfc3cb07860fdc89781328d5f39b4734464f90f637c4736864f1b122414170945a8aaf4564a908c9085bb141428382dd1936195a258c09f0c9a230406c91ff06aa026c98b875326fe155c35784b118461c6c38f809f0c9a23041aa937f092a11ac197869b0f3e02d45ce84378e361c7c30983db1a0e42f48b890dd133e26944e58183176a0e1479384172da6019c6b94417886e12b4182841680cf267c4db80670dae18cc7f280e5043635ea3f7d0dd188e321421b84ac8f3f027c32688c106aa4dfc24a846b0f5a0cbc04d80970faa337c10c918309ee1f5c296802f00061e7c5ce47d3886e32123cfc03b07b6044c086917121ba023462e89a913ca264c0278bb51e4e09d49ed8f911fc91d4e00f874f0fa912c62ab80d90c2647fc1aa88c109621f52357c64d01b247fc1aa88c1013e1abc00f87528eab4cec49f8f7e8d5f036498b91ff06aa1abc460809b013e1d3c3a9d37f181d1d3e26592ac8d5f23043ea45578c9a03648ff83551182024c04f8557003e4dfc5ef45578c9a23048ff83550faa4c5c04d809f01264ab42658523263a2f7a06cc0930ea61d5406c96bb011e005c00c80470aae01ac90790110046294c35792811512382236dc7ef0e11155e3aa875301b20064b5d80171e4a1d3c9e180930e22155c35792811512024c36d972e8f130e1c9118f408db7332400c8017008e28744ff80370c26010431980731bb241dc80b876d2e1a133c84092232e62141c2f2855d0fae00540118f4109b25c1c7b946af81b21aba358d03119b25892357c7550ea6184648795268aaf0364bb943298c26374c6b286331c5201cc49990170eda03942cb844d1e8d036606c83290aae024c03588bd05164ae22abc6af01261c443a787530eaa03644fc832900d625844ad86110d62155cb2d8d008aaf024c035855711b21b6a37ac03b1c851b6e5cd901316c91ac65d98baf2c664b5c5dd87090ff6377c5d546af81b20ca4049806b0aae256c4fc8bbf174e2dc423683d712c2024c035895b187a155c4fc890d2135184606c8329012601ac45e861105161f343f78bde8c23024c194806b01b225845f2855716be27e45d6895b17d210ec5678b948aaf1ff4a95452b8c2624143c890772b2a3732194c0930e9e184406c89f921ee024c388874f065e03644fc83292e8218444bc80150d361abc1d5852b2ca2155c2a1803f09ee141c6e6810311ee57fc24a86b10dea236436d86fd922e309236dc10307560cbc5c686db23a23ecc72146f591ee125460c9163108621b48a283ca8c8b2ed448b8b768aaf2eccb198dd3160a2b042a185071b863734b8686448a571a6c04987110e9e03644fc97410d5e233c197875514fe2c345648bdd17b22f845f48bad0dea155c28385011a02458c36186dd10864dbcb6e8aa5016a14ac159c2b316f514ae21d837f07ca0e7465683150a551bd63ef87e117862f7c5af88570af24e7c5a085e51b01155e049874f17b21254388865511fe155a357c8190d6a43dc467832f0de659442a1803f0a0e141468395ff0d5d1bce5d98ac1160a2edc5df96330a86141c28080732e1a1db44c692232efd1ad65ec8be9175a2e5421d95f707b60e1420a90410832106c7938223200a2052357ce690d2f2e9c324cf011a0118464ae86108c87141c2828e690c91184619486110c83243c62546118aa60ca432080d90c22) (ReplayFast.packedGroup 6 0x4e448981c089632fbc5d992ef1735070604980d92096019c34d81c084c300fc01d802f159907065ce952703962bcc5ef8b83038241ac5da41c1983e31347258fad1b262ed425884351af610641ce82e101b6060c50889c8827303640338139075646ac24788bf02cb375471e4139921e0704249806702ca257461089130382124c09c84f104c211ac5f88c2315b22e746078a8f16ce485c5c18e011b2e445c90691d304ca41f2130c95d1842308c48981c1092604e4278809300ce11ac5ef8c4d163a303ca938bf115b22e7460f8a8f16ce485c5c185bb22e2474c4408d9704c20ec2278c0670ffe2cca09cc1c10926019c0b2891312ba308461180ff012604e45ce8067038211ac2498bdf181e4314562952717e2307c5478bcb170616ec3098e01061e116a09cc9130272024c03380d9038211ac2499359123e084c34884f100b210149268c8c923f064437c85270d7113c623584f10d8254943e7825d173a48345c1482584fa137209cc91312ba3084049806701b225740e0846b09261f5c5ef881709e21aec36086c319221bdca9d9569060616240168c0f184616ec6268139158a2fc458e8c1f179645c438f888109ae321a278c49303325d5c278809904fa1f542a4c5d718c913c6049929d09e23292186cc2104a33a4c5b341c1921e03644ac80671baa059645f952682bb308407fd7bb1845019e049806700d603643c2809b118247fc24a891f2f71019e033809301fe2f9c60b8c410db203640ae84912ca905760e0895881ff3ef4033c2510a9222f4049806701fe057487b8e772e56036407f815d0126094445e854900ce43dc73b816501660d2c04d809f104a30948b188432dba547447e830d206e3394067888f9c6a1aea412c0d9117a39dc0b2809301662efcb198e3917660d2c04d809f2dba547447e830d206e1794672877302425afa379c09317d22eb44748b9482cb059447794b08c932a0c5888bfb175e2e5c9a18bf684a303fc0ae809301b2019c87b8549116644dc73b846b0de6209434d87552ca202cc1a58355065e223c12886490a9203fc06c86f3016622cc049806702ba43dc73b834b0d3644dc2358755065e59444478355104a0944474c38506f310ec9de42518166026c04f8ba72ae60e141ed83b30206334c33383790a4a153c33f82d505a20944203488f976629dc5608b05177e58cc5dc8b91014624bc3c683db2292210c425884d11fa262c4d08d730bca27044f787730eda07f410289a50232223c2e294fb076d2096049950a8eab29fc5868be9175a2f8c5ca843b070a0f6c20a89311096213420d8d4f07651bce049806701fe057487b8549116639dc1aa93072a1515260ae89788a07027cb8188f7012d057606c80ff12ba057445e85030136027c49c95a28a070c3445e895906a21d54a58430d8136524404b415d81fe026c04f80d9061a140c0ae9137092a498c96592ad252e391c2a486f31865207648b8b888de730ac3c6890f185644dc43c84950126312c3dc84f719a6199408181270de63cd22a4c09f0136036407f830d02ba125489b926325964ab472392970a06152461487d9121e30a489b8879092a024ca3b87b909ee334c3328103024e55c4379c699276a385a2a4c09f0136036407f830d02ba125489b926325964ab472392970aca21e41d585030166019c19780930a92157c3c687d90f761ee486284f719a619940819703024e12dc34c852d0aba015414b93b511f23bf4418884905c209cc4f089e513b2284c11e85090b7e17246bd8b8114de3e443b6455f921e30720aec0d9013e03fc1868503065e026c049815d17ca2b9454d8c1518562eec6198ba32bf21e341c283db2a9624149d683b304de040c7c68cd30cce27c41bc92b30a4a05d433f8417169e0db484e415d81fe0c3406c85030136027c0ae8c13177251a45d0838508da0ecc0818cd30cce0de4292867f169a3f4c893415d81fe0c342818641121e05721bcc01f0e9d057606c809f0166026c5da83791cee0d541a58c1d1be213dc6698665225e04c40ae815f05aa597a1bcc0d9013e2ed4059809b183a37c427b8cd30cca44bc098815d02be0de4b2f45579be20ecc27b8da08a070c3407f809b013e036404991ff118211ac24a83550ea65c0c9598cd30cce13dc28c8699121e30846078c1f2f7605d42588bcb0bea140c29d84db00922d9c20093a08a072ed40ba85f50a762e7402483852742107c200881d2e9112c65da8ddb17050c36033971281ff0364248850301fe25e20e0c8b312f103fe06c893d0aad019e06c80930c9a03fc25880672e8227e424885030381019e258809301fe036434d882511d20c342af88b3226e594403385430db2340445991372ca2233c326832f14ee2b045828b910de61c6c38f89a914b62ee442b94b112b1296e03986d90c261e343fd92f71eb5150e3098bb317360e142368f5b208e304a033c6130c9a0cbc5988aa315da30645df8ba7070a0f6c23696d31c9a0ecc187917104de044c89485430e3626944cf8067139635cc4ccc1d5082d253e5d99343173524d638d87d90f1e1e444bf811300ea00bc3d8876491e330dc3c6894e861b193453f8b0d15922f745f08be9175a0c3445991372bee2e5421d83db243a1ad43c684ea861b2c3453f8be5061a22f489b88eda6862e52474c825012603fca8548d9a83e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xf6c277852b0abe11ac18d8be917ba0e44225921d0879157e45889588a57024c03380d904aa3754b9744ef81262f7a208cbe516522b9454d8c1517ee30cc5d18c2b187a596c3c683db065200d438d871f07120e1ca8b80a3125e11347ec82cb909626741388475112213ba09fc185012604e403380d9027e412c87b82cb1156256424c950b0fda433a165cbe516522a6c60a8ba3187a596c5dd846d07b610ec90e8328827f024c09c82cb012604e409f841104c214ac4b78c371aca156e5c38917183d14ae049841101b222ac4ac846b0a564c1c12e8917029e48343074553a41a5802295cd0701b222ac4ac846b0d36303c61286d900e6028c4998dc32e1a24bc6b28b9d2eae2c74226884b07b616ec034898b133a5e1450f89b72316103c27889010f261e5489690fe89e3452441880e506624272207c3db081e0cdc1c4928d0965104606c88ab12b211ac0498b9517be22ac049930704ba483418dc91716f50a1e85d88da830b04e46fc415b95162c644a78c18827f25e409ccfbd030a13c49e78139030a024c4ae864f030a04fc06c8139050e2574a0591ab10f2177c2ea89130c82123c0498def29362f4412e922b0796040c79a83fb02b6057c2b0855b0f362042143c0d900ce25744d18dba830b5c4c0498139027e061418d80d900ce02cc29582870382244c34d83ab0b76184c3ec82611a0e1e3443d8c83218a39b416f841116ed0b7e482838d0716423416f44118c264df4b784287812604e40c288cf12260a1a16fc38d071625fc00789e1143e362416f8411284a09ca295c8cf118e256424b94a3280a4c94b9780172c3e011c529861319864df452890310b5a54341fb86928637024c5f08613176e46a41bf890f2dbd0616467813f0272019c06c80932356123c43c88c70bbe1754489818516fa2f645f78bf517e61f64a4d825d24560f2c0818a8d16860fec0ad815f17e22d8418d9418830b06140e0c90f183d06160498139027e019c24788cf01b246ac48990450abe21e43ec88c70b76176c206869b190609741e581031a7a154c0e090970fb21e347d38ac51cda43148308a0d108e5c5c6b989c503090c6e2b0879b0ab50a5618d82fa83835c343618c70827f04e409f8ba5186a55640498c2d17f20a545f3413f827e0704278c95d1865070609f81c1279d0bfe6088bb305931e3497741c1827e07044ae8ba2838304e409f940b03820b2417f895d0c8113be3e083b10a0a484a17fd6e705fd0616830818501910bfe4ae8613061e341c3c68b2929fa0e241c3912907590b264ae8c148383024c4ae8be4827f04e4049813f17c6304c5fa8ba128d230a40e082918a0e13c20e0c09317c630a43ec8c1305223a0c73681c104e211d46fb41c18c260c3c6148b2515c22a5c62e89a912fe484c0e091488523304c0498be30c260c3c6148b2515c22a5c467888718ba0a44489920885230df401a81c1926a14aa09fc13901261a6c0e09713119e0a4430982c90fb2190c5498b2115ba2edc5cf95b7070a0f6c01a87930f2a04fc04382df21fe45c420f81131e7a060a164c61304c2341c16484ef10f61e347368cbf0c7e2e44482838d0716260c50d8d8905be0bfa31fc87b218a184c3c68cbf1cda320c6618d0704e2326c3b28dcc89df341c130861316422edc5cf813f2b6e0e141ed808b123e5b7c258c91717090b26608878d09610a464678a7f161a2b245ee8be1175a2e54627887b0d5e022c38d84ee8383233c09c806701b207045cb8bf30fb237c4641825d04e20b242dd863f119e481c5f987d917de024c5ec8ac51d061e348f68b6107b62b345888a8300ce03641be8fad1f860a445f842c9918e36949e1429181262f641ed8acd16222a0c0e581fd08ee36149e18d8b06ba04240ee8b4305921dbc5e286c3100e0a4464b824728c92b161b4884911b90706489890f038128368628d0711ba236c8b98c46881f206c01a42cd98222e6c5c082958f1a48120e0c093119e04e46258bdf012631341308c0f1a7a019c06c81c10b760b3420790c5183a2e7490b8b83198637c47368c8308ea326c14a440f90f63072166d0dd2641070646788c71b4a549a09cc95d012604e40e0840f17ca30545fb8c3b177630cca4c89130599268e24b94a3280a535a166ca9b15ca2ca41d587ad059a2e241f2837f20c23ec401a8d630f261e545a7839d1842296c06d8b6d12fe40244de8a0d0dae045c6e391d713461962207c40f1f79296e92f828312725004654440f921e103a49cc2831e91103e20783e51585103e04981c10272036403389392a4e2ed45ef840f14b5138e09184e294b7296c561c9131705296e1bf843520d65ce452d8b66881f125c0e5840f183d296e1419400881f09844ac88790756303c52d93cb04a22fc4862846f1a0e2d9c88b836709b6103c2f6907d006a482c3c9876494b72fc423786131a0e2c745c1837f086a5b5c79f839d0f261e5406d898312fe26a44de811723ad24e6049813901b222fc4ac846b176a2f7c489893894270e2ca194939981e307c5f885bb0c26341c85e8b83123f43741bf84351f66376c9298f3f073a02e41b187930f2a317a1b3c84906ce2372407c9a512fa044c8eb440f86d61f9c235846f081e256425a88790406203a0e0c90f03811a4621a8d7b20d60ce619c84188383257461081c1184513c638d90768383) (ReplayFast.packedGroup 6 0x105c9f893d119a621c496593f2882f036412a8417256605d4489890f176a2e0ca998dda882f019c0398e7701b22574463830f0a3e33a40f4893b0d750c3e00b8d0482b70ee443382ef08ba491463e815b1cf25e0a12ac07300ce0364703852b1a09056e24994b700365e0a039c09300e609540ad9741116a105c187973f12f1105e039825501b2024c0ad9741285e11ac45a8bbd00ce10f45d283852e7e411c620415b84aa01cc06c841702b625e4222c5831176388c360818f1e190c3e2c18ca326463bc47d587cc82b7036403380730aa6056a148d0a921b611120adc073061e024c20b82551032036434d90f70c9e13bcb2882ff0522056c36c89171d310a4660c8bbf174e0f6c148415b82b6150c4528c1489df1a6c04980731032095420b864f061e0364a1784ef08d6097448b855e861f03640338073061e154e049841704aa0bfc16194a3092e4a04b9780171e4a1b64b4f430f8d36024c039881904aa105c2a990f72ca2303c3278bb505220f6c34b42918c26341c34b826105220c3c1c2846d1c9a43748b883b304e209bc62e8113138e26647ec464f97ba2fa435a8bad172a57dc21d88768aa7024c20b825500e6019c06c942f116a11ac16189790aa61f3412e8bb50a5314a434b464398322e6c31fc385208d157e7258c4d24324cfc1d886d92479154e45a87f70ff223bc291883b20221536118828c882f01cc20b88bb01b2160c83744f197ba2dec7e98b40882f243c20b44efa85e22d4161937e882f2fc4487841689d72edc6bd8b84882f01cc12a841709d6254c03980d900ce105c277825509d613c42a98bb50a9a15f441b883312ba244c49d893d17061aec1bf84351af607a40c59739046a0f1403e83fb28f1154e033958e8a9b1b040c595a718ea20fa278c93b24c113ae06c806712b20b0ca518497121e534a21ed42f116a125c58d4417921e01cc4ae843d116a312c12a84ef04c21a6c20b8b9c8963498456386c31c39105e6078bb507b611b486e8417183910f6404806704aa126421bc93b25f9105e1ed82911a0e2bcc79386af04e21edc21b907688230e141d98113130e04fc4e58183082d0b361d5848f00625e2471e4255859a01cc12a937312f109562088493059a019c0398f2509264a04049825523aa40c448b975888230b3406c807305ff3c644ac42cd921e01cc17f88bb00ce535406c8067059a549a17fc90f01b201cc4ac82ff2ead103e489903085ff160c63883b9127e0bbc41e42cdaea6065cb2b80952b36325a164d42f116a124c58d8583259e4c8c43242bb986e30f43ec949a84b723c4617413f933a35cc4c1880f022643fa09cc183083901ce09c8073027e305a0c2d7bd12b104fe620809317ce1b648694073812604e409f807321ed059624b84e280e705943098185027e01cc09c80930a9a0d6a0c2c139012605940398bfb027e184c37e835a80e7059409c813f00e6024c03380d9030a0aec4bc88ab12b211ac24b935925360b2436186d92c66096c5b2843b07de24c44218c0f095a4dec1ae8e5d0f950b2616489172c9d0b2604992f885774be43f68978830b04e409f807300ce03644bc88ab030a256423584972502309448b953702ea3ca212dc959092e5e9c63841858fda30920b2c139027e01cc049869b14fe2c345648bdd17b22fa45f18bad02ca2f84a4b8d010dba1b7c461818507ca0c6a0c2c43b126213ac426825b243905960498be9175a019c06c89791156256424b972f02ca3404361852718e105963f68bde827f01cc1d5813900ce03648d5848f12f222c40b24073812604e434d813f030a43dcb2882c9057643dc165950b2ca20b2420782ff00e61b646808ac085972eb4afb875485932fa45df8c3705922e9a0c2c13f012604e40c28411002a019c4a2869b05962a0c5888acd17b22fbcafd8bfb172e2fd45f983db0f1a452449980a3125e10cc2268843109626740348d73137e28ec16693c30b7622c421e89a50e7211d41388dd302320eda21ec1fd1b0a38443b942cd832e124c21542cb827e024c09c8185082210f416582cd174e103e7808d6528610b360498139030a04fc208843d0596024c208869b04c2154c16686d900e63594194c917170d01ce1ed86d92086184c319830f00e6341c49980a31aca24bc226884b065226740348c850e3626d450f8c5d231611d420784f10f1a12c2166cc13122e0b322a9c261081a036434d8b31183230dc617863f0c9e1f7c2af846b0eca1b0c64b94650432190c13885528c870f6c1308b3118321f7c3b2878d0c260c3c1488d0718ba190c4f389e91f2218d48c592510e3e245c4158b8d0f5e48323b2c78d07b6341c30986331b8e190c13888910f820edc1d885050ca6044c3c4464387b645c4309830f052231744d986428c9f1e341ed861318320c3c1488b3104c2341c20680d90d365b9c62e89e713d2157c235864f1b8618d43618f912316325ca329251043220bc38fccab061212b2327c3db22e20a44309830f2dce31744d9878d0c87341c309803522920e1c1be91291b1d18fe03380d926ea4a02165cb9d183a51dc04983db1a0e0984612863f0fbe307c6078b1d28da24cc3fd80a3125e11341654641aeae269ca93463f9a0e184c65f8c0f061e307c36c8f5b2dce24cc8a480a3070e2c742268fe48a574d4c0cb8021256510f604980d9172a)) (q (ReplayFast.packedGroup 6 0x48c442287d910f6236c65f90ba85fb00444af896505fa2fdc5fa82c717f50bf6008895f0e7e2594196891705fa2dd45d38ba12cda2e8a17ec09300221d8c4b2895f04260ab417e873f10f20cb448b8c4d04c2341c309832f06de59e41de8b2518662e1c3ec837d23a629a47d68e6d1d0649dc06d8983027e44a44d4884f24ca42ca1ded6790c263d6c160837d25d50dbe008895f0e7e1a6c3b1896504260bf443c832d065e25145988aa315da30dc6178c3d0fb21e343dc8507122e2e3415d91d318aa0b72196cc250c4a4caa17ec49100221cfc4ac42cb8c2600d43c78791027e022470942c180221cfc49882c1125d0b1e008873f1c123aac160c6c308664562156ca7f17d22f8c5f08c4f17ca2114661887b11b63bd485d42138022257c4b2809b013e1cfc98b88c123fe0d543a9937f2f25066e5868bad172a4d0c5f2401180222424196801082e710f42c18edb0ca2548a0adce9502d90556265852281b31ff4a894073a7a24572008c011182e024c5f3836f00223ef2033c19725650046039806701b2056c0b98011266639dc0aa8979088a0d6c059819b0426334c99893ef024e0f042ba85cf0afe4db416582ad04660bf418c82bf90d623f2156c7a9048e347a109c0d9266611141ad80b3013a019c04985150bae146c2e892ad0d6e1b0485a92a91ab2063c43788fd0f560ddc15f82ad078d066e00880d900e6056c9998e7702aa05cc4bc844506b602cc2358093013a019c94a821319a64cc49f78127077a15d42e782cb0aba01540cd86bb0d864aa4233870f10ea071447e82c107520b1a0cdc05502ea03348f9819b225623f416083a905634be47944213a66639dc4bc844506b6027404985150bae0b2c95686b70d8242d400e92a908ce03340c7891b042644f41fb83a902d20ac48b5435b813a148477385752661055606c807302b60614008c17302b603640088249235500565f48be31c122f92008c17302b6004400a807112f100560398011002a334c081817302b6055473b8249916225e20aac09308d6245c0a78d8b0c1d04c63f687ca802b05cc0ad807300ce036404985150bbe175c290851b0ba225e435b86c1002a4aa46ac819106b621bc3d588fd048e0dda008c17302b601cc04980111176160c67f80312ea2329c0c88199084e02647668c7c802301cc06c80110cca334c0498173252a056c04e80671236319c1ad801d02624ce40af815517be09242ba86b70b5e178c43c88b10a55092691983a91dd60922008c01128ee024c0b9815b00e6019c06c84f70a2a177c2eb851b0ba239dc4bc86b70d8200549548191084e0d6c38785b711fa0ddc48d82450466097460e96070f790046049807302e6036494a815b013a019c8838521117e3294669866512f20d6c00e93e3045a04c43e5891b02be05549ee83a9084600421adc06701b2024c04c8c9725520beca408db7248905ce487817284ab28e45dc4185a666457c73b41738126056c03980d9030a05cc9998e7708d631942eb8cd30206049c48988f921de13c20b9c0d9030a056c0b991aa830b056c0398b9d030a11ac12a8cd30206362c561425581b215220c2c15b00e6036473b81738bb631920adc07300ce0364187817302b6061424b82fe830b05cc12a818501b2019c039830f02b65d6c17f846b058607bc0f58cd30d76149448b86c306b6469a165c0930d3253d212ac17301b2019c039830f02b65d6c12a88a511b109560ad807301b2019c18781732eb62ed403980d900ce0c3c0b9815b05fe07bc333975b05860614669852506b64e4c04981eb0d761b0cb4186c10afa1c3c0e2846b0a9e02cc32182551a0255cc16582451d110b2e294820504ba47d4259425585864b44bc1418582e603640338073061e056cbad8093285e22d421e846b03de07940f589791fd6199c36086bb0d3215f436186f30e1e07140c2891712ad06162af960904ba47c20adc07301b2019c1878437121e01cc73b887901b206144ae8067061e312c0ad812f19a613dc1e5825d0f7e30720adc17301b2024c039806702b60c3c12a835b12260b2a1adc12522d90b2e7258bb5168e2e0caa8963c84ab06140b9807301b2019c187893b0fc5061606c806700e605cc1878437285d05ce06c806700e60c3c049825509de39dc20b81850166231c4728173025e334c33382cb06b64aa42a985110a824acc3d5819529ee0f2a2a9c0931a8a149434c89170f5600849a7825286b704bc66984ef245256f482c87ab099653dc8ae42cb80e60364033830f02e604bc66984f70cce13bc73b81850126105c43c825528ee0b2c28892b3032a011c9ff8c8b0f725942165c8c328ee2ed434c84e305963044617906317090b2eb0387b882e701cc06c8067061e13bc73b8185118e23ac47282550166105c049869b059605cc9988ce90cca56d4081812503d21a649c986bb0aba1b0c024968302960d6c3d58917046a593cbc0435baa52081460c41738d36024c06c807300ce0c3c27784171cee061446382550596239405988792a1605cc28897032566199c0ca85410cfe011c3d58917048e392cab9964f0db22d1a0b9c4f72a16594448b835b11fe05cc3ef87b88a870eac9e3418580e60364033830f09de105c0c2452b9842530407f8c0f1976236c6aa951e89df07bc0f5813719a5105e06c806700e60c3c73b895d118e) (ReplayFast.packedGroup 6 0x4540898c2126f62f44057948b133a35cc4c18a310e6a421221bc185056638243708eab22de341c30988bf00221cfc4ac846b235616ec3b190a721ba59b464289cf05fa2dd420bc91717390ef685d8e3685fb43741638115021a311c16fc20709650b1e32c905b076d0ace008896501262f94422893108960aca109c0c9030a4e5400889651256005c00d801914a6008c42289310866537c48b8640830b0324008873f12ca257c61b8c3d058e30bc3c687d910f60b7c12d83252502084c0c287b909ee0bf2109c0110e7e0c940cc8213063f46ac2ed85df2d5e5912109c21309ee058216fcc3d186e30bc43d87d90f1a2bb45518b3101262fa434d8bfb0c261ee428385050f760c7c5df86af05bd0c7e61e8c37185e21ec3c687d901261eec12e8ac517f62fa43dc85050c2652f45768aa31662004439f869b081a0d9c5d3848f235648ac8bf88c7071e0f2c2ea831f02662e341fd868b02ae2dc4bd7878b2126211c63d43678f1a1eec28285070c26241490989eb14365022163c01112be032439f82c7177e0d9c12d835b02ea4a0427781e9032a334c9f98871184a2e9c48b846d1e510d9e008895f177e259461e809317d21cfc34d8bfb077a105c43c895306ce0dfc5c693cb16e21f9c51f8dc886cf024c5f48bfb187a30dc612844516e20fbc3f38aed15462cc40498be9006a1e4c3ca8dc906ce211c21b444594b64f2c5a98f75171910deb008423886a3ebcb9444178d36004439f809317d22fec1de8c3d184a0f06008873f12b211ac5df893916e241acb0043bd8c262efc3d68c3d186e2bb45518b31174e412c1ed838508da4a0401a81cb0f261e54b698da3243245c40898691082225f44d880e51fb90b1e008895f01920ef4163825b032e0664940852102c10ef6008895f0e7e123c8d588bf07790b1e008895f01920b1c4a988bf2502065c008873f1a6d0ef66ea9280865b0dac132905709650b1e008895f0e7e25642358ba707b60b1c557837d06590b1e008895f0e7e25640498be917f62e9c23587d7058e0cb637e8b8c858f0f6c8b88613186e2bb45518b3106fa48348e98d93120a309412e82270f264c7409f87d517aa13dc85f42c1908a004439f8e0924b23bf2064c01112ca257c0648c35188230ec422862d0022257c0648c4112ca30ec1638c3484b7004439f86bb026e1dda064c0c9012600444af89650136027c39f825b235a125489b91ff10f20d5c96582c10a064ab43a785651c8e5abc66986bb1db221cc17e832d17ca2eec5a78c210876245caa18b88865b0bf4008873f01665e4c48b87ab2cf208d42a8825485fb00446698103235a2efc5a983f105fa5e4c21a96008583096c24a80c900221cfc89b835706a621e48ff91ad0126257c4b2911124560f2c21983cd02060bf41de8be5165230cc54d8b4f05823084425884d0146245c4ce8b890816276c19643bd802225944af80930192096c39f849523fe44dc43c8353222210cc1ab922b079a0f2c08182fd235a0b1c5f18c290fb249dc5a680a3164a2a5c1e68931299a213c4ce891713b62e1c205832d9ac6038454242fd802246b439f809317d230dc61e8b53185e1e343ec87b909ee199433b8bd5184a245c5c68d4701c2367212dc0c90022257c4b2825b05fa0cb41b783bd152e2c945dc8ba128d24cf21b7cbbb2bf20dba1dec8450de21e340088cfd2c921594361964486f729fc58688ed17590cb617e809b013e004439f91ff2d0e11ac959970302ea347433d939314ce0dbc1968b2517724cf45d0436f80221cfc5dd88e917450cb64228eab2d5a4c7c48b922e85fb30dc5df8ba7187a0e1423683db05fa30bc3ec855685fb2e9c5df846d0136027c008873f2d0e4acc156c1750dfa3ca212dc0c9012600444af896501361cfc248931722fe39dc43c816109ee084c12d8be3152e2b845928c3318521f643dc890128ee1e3c3c880a324ee245c5c3844b2e39096e008896512be1cfc98b809b019212448bf816109ee084c73b887904b630ac5d1878d0f721f5c62587e117a62db448b809317ca124473b834d1712112c1be8d63169e014c770425b802225944af873f262e026c064849122fe058427b82c7042730dc617944318790586008873f19a60dec33240c9812600444af89650426096c06482ad02c229945c5416181260bf40b0832d17c62a5c5708b2517722fd47288c29170e184c6b2837f07ca3cfc49885a10dc60e74853878f0f2232020b0c0110e7e05845dd432d908a18f217ecbe917f630dc5df8c2f29fe2e32156c0110e7e44dc1ab84950136027c3cf40c980221cfc12d913706ae0d4c43c84950426257c4b2809b22fe444491583cb08620c7c21983cd020605d40c895c708d20c0c0648c35185a310461d8b6f108a5eaa064c093055a03245fb8bf316c21f64b0c40c981260bf419786130cb200fc683863b2cf237340648505065a2c94619925d16d61f640e9909322510cb61638f5b126601bc594838122810bf65f18be1189e2f94a4f8b5e855b2fa45988bfb154630dc6178c3d171a2dc43c687d90f72032428385050576373491c942484b700444af896504b630d46208c3b108a18b412d8c350022259461d895f058e310212dc213012600444af89650ec60bf432482ad04b61bc41968b912aaa458a196c6131a0e0cb45928c3326862ee2196c78d023e))) (q (q (ReplayFast.packedGroup 6 0x11ac45a82c1055a0c7c008896512be096c16582ad00221cfca17846b116a411c04980110e7e0ab416183db285e11ac1d981031a3a19ec59f91af0c890b0e53f8b0d26862eb2156c0110e7e50bc235895f174e2efc1ed83851b46040c68e877f055a1aea160c0c9002225944af809304b61cfca1782c308d622d43b182c105920c7e5c89047082e392a164c09300221d8c064895f12ca096c39f942f08d60b0c16082c905970e141438e4a85930f6c008873f285e0b0c23588b507620974823937f17690b0645a8ba717f62fa45988aed177e0f6c30983852da648646d1917104ba045480887cd09ee148c32a87ff16e20cb47fb85c1222d096e008873f012627e4164955f2eb64a04b97801b253e005c664921f143a27fc01b8023008e334c0b093c284ab1b846424161a14e0582109c9ef05c5068e0e681a320ad065623583b0819303240088c3512be31044b28c3b2cda4d9a0c2c0110e7e0de20b0c7d907b60bf4165411f909621344ce40c9830a24ac06480110e7e259408f825b02ea084c6198161177239440ca8325061e4ccc73b846b12625304a528328832b2ee45928a9700221cfc1ad830f268613bc0f481951742334c43893f282c3004412d873f0332065c187825502c22e842ef85d71cee5914235877f0cce040c60f8d8b0651084e08f81850192084c12d81750022259439f831f064a0c3c9998e7708d60b045dd843b1bb61112160c84522c60b021b3c0110e7e524ca7a42c185822eda18fc25b00222594495873f06b60c3c27781e9032a334c9f9887106de211449897930567112c48b931e8427047c008873f0192096c0cb830f033209540b085d72c8a1b0c0c289651256084c159425580221cfc18f4213802205842eb8e332c89047e008896501260614064873f0ec6251434d8213023e2f8c54b8b2518662ee45fa8e5126862e84a6683671852028c17e82912152267464289c51462276c51184c30b760eb42fb825516d64074af5942484ab2ee434d8297122e0954ac5823c8987231ca0e84678036005c00c8a5286cf00444b28e51299a2ee454b8c33164a4d0c5d0836727220fbc52d8b6a86cf2ee454b801112ca30cc592809317c63944495873f0d3624c485394c1109e028c148899d138a26ec4ed891704aa0d9cac588bf047a316c4ac43679ca22ee449594df04aa4bac0e5958b06fe0e747d282e4823f084c0088965030a047c5d78bf708763aaa08fc185042600444b280c906ce2eec21d811f07ca11165c489172999047e008896501262f945dd843b29322a6c5728b2912561d8c4a2869b12625304425884d014635cc518811f088a16ec278846718561e347ad85051425119e008896515362b94594809317ca2eec45f891712722e242338b6c888b10ec049949915362b945948be500221cfc4d18959118e11145b6881d08cf0dfc79f839d01b6499a222ca5b27963fe208fcbbb1746047cafc8385104210621b3c18504260d9a21bd32516ee2cfc0b28b9086cf2114163c9310876112c98f8287922e2ed2119d2651caa236a109c185042608cc1638c29050e0f942ad428781262f8c5fa801112ca30cc3ec8b2515c22a5c2dd892b0e7e1d8c85382fd05962e848d588790bb60a1ca608ea306cd0eb66ec84c300e90d9e6b28917256d0a1e05187d9050e28346ec81dd00e90bf6427918e8597028c309899d0596484c480850507590b1e0c28233002225941638bf305822fda163c233002225941638c2b0f1a2a6c5728b2901261d8c0c282130b760bf4309809d01921cfc4a2869b006a028c21b96c528ca111410c836717461b848d5887908ce21344ce8d73140a28c427885010a0a49ea278c7c30cb2130e0ee873488cf24c4bda843305b24442222c01112ca30ac3c680930ec606142dd82fd006a0df45c4891718410d9e49582b2858f00443b18185042616ec1198367079a0f6c163848f245624ac008873f22fe382475586c308663a3ca3242c7908a2e7c53987d9058d0d9e0c28845012600443b18965042616ec11982fd0d36429c4988433089e341c70486e106ce21e44a9842905b2130a1b3c09300221d8c0c28965042616ec11982fd1a0e211439f91ab06ce58345cf852d0fb221ec143436780221cfc72080c9042602740c280931c121b0cb62946504322114498844b00221d8c4b285bb04660bf437082611a0e113c853840d0d3643744ce89e306ce111429690bb08ce245c629446791b6238c71b887b1102311c13a8115076d111648b94a086cf341c60e8c4b10f60d9c6f842fd94fe2f845f28c4f108a0b1e43d8cc3050d08ce10988bf00221cfc4ac846b235616ec04e896501260614064876304662f8c54b8ae1164a30cc5d08bf528d2184c8b882c70d8611149bd82fd015e2f3a222c92b29590b1e45f80110e7e256423591710c2616ec04e87632d8a519410c82c7021a044c17e884f0dc2135431991df1e990bf697a8c85139e0bf2119c01112ca06141198bf7108a24c42258238846706140088965046610de361892b1c120ace49789332982112c40e423380221cfc10988bf23560acc6268c5101920274b629465117e004439f8959104a09f412287f30ffe08cc8d084270d790ace0648213013a5b14a328219030a0acc30988bf00221cfc4ac846b235616ec4b28763128a1a6c6838261086e2e8c59482c7082a) (ReplayFast.packedGroup 6 0xa6c1db44eb9d2e2312261cfd10022108a258d23b174d1226217842903d64552211c42304862f62222cfcf287656ca21ec479173110de8b18bc08847090c7374417a8763c9a104c7470cf2199a07ac123041203d40b4441184d213fc44287be87b3446c945842a872f2e3c5d4839718890f0638b8dde875b13ec27f8c5e84031b2c100437b97fe302c60c86c517d10de67be83c7078a1d1c3a1809086df1d0c9d143678f26214a1adc38110a60ca63ca8904859f149c2c442cb83e20ab2161c51309c21572156c75b00221d7a133c0110025096e5ef802f17e1090e30a861317d907566038c1501422fda0c2c6c502531c4c0944165848a09ec16941539cce0a0c93940d587d60e0c06a41299b8e39143b684cf1891033e3338125061d032630d91b08167242c035409383a2073c1d940318f262412008c01112c60324018809302522ef4008895f01663102049c0310022257c067809301921cfc0a9825b02ca29949b2417387b22d420a9c0310022257c0678bbd174a0e1423681851881033e01880c913f2054a018c0c9002225944af80cf025200c45dd80b3187900c606480cf006205cc059c0b322c505ce06480cf025200c41218b7718da02ce4218edc8063004404f8129013a00c424c858312be25940b980b306ce1dfcb2240b3825200444af81d5177e02cc1bf826683ab00444af873f11760ae44b283e5171a245c97640b3812600444af8965013e04a404e873f006212640b98c2f17f602cc5df8be908d60754133cb8d0487245c008895f0e7e0ae445d896525d907563ec8aed086a435c1cd839d20d6494c6c98b53046a036c5b8835d12f60fec16b82cf00a609746d58bd482e704a445d809f00221cfc1e081728253160c45d80110e7e329cb3f86c12daa5bfa067c0930022257c4b280c90e7e033c0ea825b059205940948bf7177630f45f28b2915ca30ac4d1843b12b221e40bc8267048624041bf8b89122e312c3dd8a710651099e1f283f11712138c5a7424388762a6c5728b29126200d43c787911842340448b86e117120e6c18a842282f3006ca8141298192033c094816580221cfc164825b058604bc187412980221cfc06480cf0592257c0ea80930d360ab409482430fb2099c0b2890112060dfc1c58179079a0fbc11c941d092e21e4abf83c284734a7c04786b082f3098421d83ab1032458c85482fd014608e4b8887d92df6341c65f899d134235cc4f189ef134a11c49c2416584ce0984008873f059220643b189450d360b2c1f283f102f24f0c5be8165168505e621d80a302f20c7e58e831b922e2bf2165c26704c210ec008873f059220643b189450d36340485480a32e221b0c93082cb039605e45418bf1052227144dd891716fa0e741cd80db2b16060c1724179a152184c6838178859742a4130801700324f0c4ff861302f305e4148426780221cfc16480932e5e125c13383e507e22dec2718b4084cf024c5868a7f00221d8c34d8d0122c642a42d0901f17be3acc18d424380221cfc164825b0ec6024c5f08cc917e6184c133837f04862e12133c1cb16422a4c21d890521520bf40518c85133a30744e789db122e2e1427596f7235e088411e8207052e5842094c69b0126004439f895f03aa0ab4164825b185e2fec5f49281283a04a448082ca82530044a0e8879092e024c4af8be90c261f645768b310e7e1eec3dc832904ba13dc237836304ce04a4258925316e22a645c683f51aed0b2e43c87d91cda309448b8b8d07ca0b2c18f43298022507443c84970396184c3b189450d3632fc3dd8c5504ba46ec6e6431f90f21f645768aa316621e446128917171a10d41cd8423059b0da418a88dc859745cc16088da855b0b2412d83ab0ec62eb453b8ac1160a2efc5d79495176e4c943ec82ad0396507443c9277059a45c4165890105fa32fc52f8c85188e288cb6d42cd87ca0fc421b42cb8fb239b493b9171264a072c5828ac114ee251417e89051ae61e44518897d28fe041c05b8a69086d0b2645e9136855b2c1453b894508d6256443c88bd264a072c3ec927705fa028c6b98c8513be28c4511848901160d8c1d696da84b750bc24a843c83ab004439f89f90599033e008895f12ca032412d82ad019e0dbc61e40cf802225944af825b0e7e024c34d81d5058642d42c282c9174e2e44165929f117a34048b186c310861aecad180cf15410b2e008873f03d2223a164c69b012600444b2895f04b60754161810307b635c4049801112ca257c12d869b03aa0b0c08182c9176e0b2c7258917283d0b2e1ed80110e7e42d42c2810307660ed4235825d04d239dc5ad88bd106e4c94985812b2bb65e0a164c3db1ae22efa161c0110e7e347466986770efe498429241d590321d8c4a282c305922e5c5c88b9f157a29cc5808b95220610ec854829101462e740bc89171c9505e651889bb138a24143c7879112fa0b940ea900502f25132164c37b05960e1416442cb87b60b2c21d846d215239346d184150832106c11180bf10290b2e1bd82c994ee2b045828baf02c22eda161cba7185e2fec5f48b3115462bb45df87d90c2611b41ed838522e248641d9827104de0454089912920ee31547fb92651cda1044160c59f0b42371a156c0c9002225944af825b0e7e50bc45a846b055a2eec61e863f17450ab6064801112ca257c12d873f285e)) (q (ReplayFast.packedGroup 6 0x28744ff83db0c6618c41358a2b1ae20e1479381dd016e241432184bd1992318438a84d484d70fe48e183db03464f7c0088b170c2a18cc00c801b002e184454c85e7081a1a1c25784ad0352074c1358d951bda103a135c1a327be004458b861507f2470c31883db0bce006c00c8017143a27fc01b864f04d635cc4ce89c5134a467c74e84bb2425193e0d193df00222c5c30a801b0032005c50e89ff0e4a171438a93c3233e3c944e5864f1316135cb984687881a006400d80170c222a6434381a327be004458b861507f2470c1ed8633035e18c430885e70036006400b8a1d13fe00dc31c84d704d65cc439287152786193c7924687888e103a26ac95f1e4909ae30a863109aa1644355919f017207644e489c713063174909826b076118e631981af0c6228744ff803708aa35cc8a8920d1f82241411384bd12f918460d193df00222c5c30a801b0032005c50e89ff006e14dc31880a32d3e340449789331c7a0c5c2cf8d73133a271450b919f097617149098571103e24122f3c1a327be004458b801b0032005c50e89ff006e11ac30892810bce2a9430a86cf13a2028cb4f892f0c6210cc2268e3d0b3e10ac6b9847508ee05d44d290e10b8a4e722f3c6112502068c9ef85e72786004400c801b002e011c94f8ced0c723c94573830f14821c446e945e78036006400b86871532103c0d193df0032006c00b85e7145638f423a84770d221a5e3218cc88d23068c9ef8e3d0036006400b915107f2470c1f28011162e186c50e89ff006e24143c78791196e31744bf81132e4d179e235929f011e0f2c2f3468783464f7c0088b170c3611ac14b83f92386006c00c8017006e4a7c04786871456570c21d91630792336411c83cd07f637d48a88a41062a241487d864312f63322343c1a327be0044235801b0032005c71e847508ee1a1c3488d652f5a259457346918032005c8188ef3033a01dc22c8e8c8d0f0fe48e181a327be38f41ed8011162e186c00c801b002e011c50e89ff006e023c8088cc9196e26943438433089a113c2158d7302ea1b4c347c6ab0b2a24ba343c0170032006c0d193df00222c5c343903113a229d2343ca1d13fe35948a8844b18da1b54369839b062a35ca0d1c01b0032005c94f808f0cfa068a33cca290b4235cc372831524fd18fe30d87271e5e195425f85708347006400d80171296068c8f280228347006c00c8017006e27fc50e83f9238618fc9408673128a0a5c0d18239094119ce1f28fbe83470fe48e1863f2502252c33c8cc91132344c4a686730036006400b8a1d13fe00dc347921f07b61a1c515838508764e2424384af083626bc34b81a28d0f0fe48e1801b0032005c50e89ff006e18fc940868f243e0f6c7df9031129a1c4434384670ce63c94b1786911a1659fc5134697992a04344818389070e44a432c4691929a1c44328468f8c7e4a0400d8019002e28744ff8037253e023c1e483cd07ea3efc81846878d0e47148a181790cf23322343c01b0032005c94f808f0cfb11ac23c95f48c7f4a7c00d8019011e005c33e8aa11b32006400b801b0d0e008c023808f1c3e1f5431f46878ce625ac792467d8ce63c9433e8cc91bf625ac0bc467d963611e470f46798032006c00b8047011e1fe470f87ce8ce719cc00d8019002e4a7c0478cdb129a366455046738e221c74328c30f2785193e00c801b002e011c020929f011e19dc3358711262232f466486491bce008a324c60910161582321c0190036005c023808f0fa21fcc51e464187f2470c00c801b002e011c04787d70fb21f44664463f9a3633221fcc3f927be006400b801b0c7e008c94f808f0c8211e48f2894a8c832a841e591e51bc10fe61fc89631e4905f60be97248b5b0ed41db8389070e5d8a1fcc6430c925cc43b18019002e006c31f80470082256c94083f90b5a2014a9343f98c86004400d8019002e1d8c573864127862c5c389861b0c925cc494f808f0d1e1a1c5208aa5227631fc55083f92061192632093c30032005c00d863f00461924664864f27be220c6d9464f8c92332432093c30022472458b4643a7be19049e1871d0c85192600d8019002e011c36d8a3c8c87006400d80170c7e572c01146418c86249432186791e4a1a04520867d2e62006400d80170c822a9431f80230c9201ac58b86c50e0d192600b910c8c87006c00b80191e1118fe48580190036005c31f921f12ce25b44b092811e4a4f7c5448a33144e0af448695b1126518fe4b689610c7d19063398f088c7f4f5c79293df253e023c00d8019002e24a4784930e8c7b1c9c66d462d80ee0bbc99d462590c64c32018c61d0061183e00d8019002e253469887112f064f0a2dbc6771a3116be0898c9b0f7e1ef44438f98824348645df8385174d010e092812109ea010a2bac66303e21c222afc0df0c65156e37f87d08aaf3f247f5812527a9154e48183eb0739154692f851f05061fcc26e89392596480443892272e650d9e58a8011166902ee30a89d1125e18c418b81af0b3e35cc4c58069136e282452280bb0aa603941ca855106ce24122a9c00b09b102ee30a86310b3e134c429855101ca02ec05c8905103e4e722a8c6310b3e3f041ad897c8a93002c05c939d21c214ae2e285708a53309c0088c00887310e43e945079f2a228c98c88388a074d7c94f44f197de2fec3648bec89df) (ReplayFast.packedGroup 6 0xf6c03e862d1c9e2f02095c4cb008e01e403b818726323eac37c89411da21aea022c04512e503e6451885b11fa169441c40458ff2228c621804501f2216c30388fc81f3310c4b58045188a1fe488281bf1086380c3288ba912d60f6c3fc90f304ba0114882827d037e210c20b8bc110ba3b3445187cb086e004c25096210a3a011c0c6812b01f110de33e8437041609f442082f9031203e221bc18b0d7d06fe45188fd0f061dec300801314f6141a07ccc45181a24c4636892f08662e3c36781c901f22faa095cc45037e06d42158436808b25ac47d88f306e60dd4451869100fa01147638012808b228c3fc87cd06ea228c348944f181a01f41b9835d0ca22ea41ed8c450ff209f415b8f1d10722f042d3857b008a064c3e58045013a1abc863812b0cce034433780d30d2d1abe27b8bfd0a46186c2b1868b223e196234bc53717d51a461ba87f9114601e434888390cfa3e52348c37300263b6c03c87f90a0d1a1e8d28bea8cfb4c2c98c465185061fe4879464f97d61b3c606464997ce1b3c6044643915e22b40094641a18e19b231cc5171e1518462cc8e368c1f1fe414645e7840a1b243b74573975e0e145cb455d87ee3daa26ac68b00a61922262c22d051904d624a8497026a004a233cfab10810fe60298f7d024e37740f39290861f24e42a8828324be32840f783c6860f00441a894b11082218498c42c5807600f45978abc834725241a1894c8083235425a4023892e004a00dd72d17c90066183906b24a60d8c8718017942227aa009c0170032006c02381a32c4a004c664804127be0b1401186412a4e55ac67088790fe25cc40478a9909b61352047c0131992006c02093df002e0064023956b10f20b140118641011e404423381a328365892162c04127be004c66488ab163509563708239909624ba0bcc2fd1909010600b808f0032006c94f80131992010443c8b1a808319f44a540138036006400b929f011e0b145508d99002500de91186308027006c00b801907f208e49ef87ad008e010468d894d1296183c0bc8f2504aa0c3c9e18d0b144e004c01b87b10a0200d4b988257154900de3d6823907f2005c00c801b27be346c4a6894b1a26183c12a830f2786342c51380131132287401b873118ba3c940bc8047008227fc26297310c12095c9208aa50d1600d40178a410f221e3c083897e898b08e49ef83f92386068cb1283ef0fc2252c44c8d130036006400b8037143a253468d860f061e4f0c398899f13a626944ff8411098a2a9448c90311f7e29e2262c3ef22e242fc1038d7306ca12ca12ac23927be253438886510032006c00b85e7154a0fe48e181a32c4a1f8411c93df129609543db890312020b143078f251132346c0bc8d13129a450c3d68047143a01044ff80371a161cc40178a2718ba267c060801313d227047bb811708225cc4304855d099e25ac6e384c525021b842b945e787f2470c0d196250fc208e49ef894b04aa1edc481801b002e00641628aa10c1e3c9444c894d0e22346c0bc8d130f5a011c50e8041006e53b49e18d0b0e621964513899f0182004c4e0811704ae5cc4208c04b207d095648083f9238608e49ef801b002e00641628aa1034658943f0860f1e4a25343888d1b02f21eb402380410f7a095455294ed2786342c2808a272e62004c12b425587f2470c48081a32c4a1f841f7823927be1ef400d80170032183c792894b1132346c0bc8d13129a1eb40238a1d008227fc01b8411278645c468585010e62289cb988c5d002618242ae896b099e4a046e3926904a9104611c93df129a0c3e388830e858b0fe48e181a32c4a0fbc3f0823927be006400d8017008e28744ff8037253e09a423c924b076e453c48089030712336c162894b0f7a1c4432981dd11324f0c62e899f0cd625fc4e084fb09720464b9886710cee2a947928631213e0d947c8440f87f2470c818806f034658941f4801b0032005c50e8037145656c4239902d2df90b166a188970b921efa12bc683224508e600d8019002e28f400c801b002e08e44878a988473006400d8017122a2a940088b170d9e5a7c00c801b002e24545528011162e0fe48e181a32c4a1f844e88537035e1b3c497831713fe287430a86310b3e26845218d73142e27144ce8a05006e103471e919f0976484c26c8f5b10a610442b841a38032006c00b81a304ae2a920d1c1a327be004458b801b0032005c11c86c50d9e4734792423983464f7c0088b170c2a0fe48e185e7052e006c00c8017143a27fc01b929f011e09ac1628aa11c7a28ac11c8cd907ca454421a863301c624143188df51b261a9425e82210b225ca2162c01b002e00642078a2b070a068c9ef8011162e0fe48e183db04d618542f38a1d13fe00dc4828631058a1a9c3528643097a3c9c2b285911992089c3c681772a4e119c181885f264d103e0d193df0036006400b840f22a21842207c01b081e006400b8611947a245c818440f881e3594940440f8d2e24ac0d193df081a0fe48e183db04d6004458b86150bce006c00c8017143a27fc01b8fad0c62241435284bd0f22364c2c886392e5109ae0d193df00222c5c30a83f92386179c14b801b0032005c020929f04d62a8471e8a2b04720f948a884351ac618cc52080d307f6473c0b4426b8032006c00b86111532068c9ef8011162e18541fc91c30bce)))) (q (q (q (ReplayFast.packedGroup 6 0xb74bd7438d90be31045a983f110ae218c536846b187a0e340fc84b306d60b745b8438d90be215c61e8885110e11ac5988aed154644c40d08c5d188e321425684472c010e2e30a90b685bb245c3d2879905ae0b441dd84068223217c5a9864d16622bb45519131034228dc0e981dd028e0384b0040b78c2a1b342cb86308033217c5fd8909188202dc5a987fd1816186c42b8c3d185e1f648988843196e00645d383df1b960434394865916a604345988aed1546068448a85ad17d21edc506401990be215c61e8c2f0ffa302c4848c4117f644c43798c450c361f645988aed154606844218cb70032195c32c87110e5224545f48a0d10f2221c8d58c5d07162efa00cc85f17f6242462087fd181630bc42b8c3d0c362064088846b26b6123c5df8917171a10d479f837f1af610643c880188223217c5fd80b716a6041c0858103121231043fe8c0b185e32dc08887630c36215c61e87d916622bb455188430de631141c688db11ba39b41b18c5d12fe1e4452f87b90ca6263451282dc871b30bc65b87630c362cc457688871d0a26343888749144a35a416e87dd10da2dc216ec5f70b1e166435240b7816e0446484885710be25e205bc85f0ffa302c4848c4110ae44c410781a1108624543b1813b17f6186c61e8c2f0fb22cc45768aa317d232dc3798c4505ba2e9c05b8dcd1bb251ac32a81030d1614143d78b712f5e1f7444391730bee0e3451181db039e04442d747af80a6315a2d7ca031366321426c83690c6a12cc1f280e4871b373430d8c5d1c86280c80b86350c661b3426c40b7974e32dc30d87d916622bb455187110e52283443c88871d0a46ac62e846b177e0e2c32c879f1c86002c0bf80b70f5e1b34319438b8a0a1ec4482838b071a25fa16ecbfb185e1f6465b8be90c362cc45768aa307b6249450688871352264c16e85af005e1edc2d645af996e186c32985af0f1e52d216ec3db185e1f645f4813b17f62cc45518dcd1bb251ac32a8103009e1a2c27b82dd1ba22dc402990f902d6133cb3449258e52247e08a8dcc91f7302c60c871317f523e6bc08be891e711f4623481f903e2f82478d299188923be0668b7491db02dc59748eb983208145a948e99ad22f1a46cc1892cad1f763ee8e36918751145f048a7988a57544a548918db231fa1e9d52b07a51d3ea61874e831f063c04a488f8cce19b433b85248ffb217c42b8011121225c2346c6131a1d1a06370844b2b42269458589cd0cf2081a201c4e12e690f4e00988b716650dbe33b836e837f2afc0df4379a85a50aa15ec0d3228d06ae0d581b30edd0a061408c3e8563049c1bc42818022301a0adc1f319bd04de6088fdf183503661018770819b11e45c7406b921601ac3fe80d9050234d400882bd00d61ff41e98137002603344868907002254dc0ba82b0819b1ff4201868d0e7a149ca9b86b7216a0334ac4413787a6100c03587fd00220274340868d12da08343a0890d1f8a04dc0f4815a8d0300441e98681057a241c0088c271df24be4a3e42b1888a0ac206cc87901b11a063408125238d036603580d900220af444743d3920e24341e98011057a25b4ac2487799ee4fd21e9c011057a01ac44888a7184e4bc412e890d1c96241c43b8b53174e53741e98b8c90ef004415e8891184e21dc48689072982004495d48a78022224415e88792df2309a448c06b0ffa0044a5d8d35013a026c464488fae7621de222894a90e7147c3e5486b8f5a2e3c7f98d4890cb2ffc6b24861ac862dda42ecb5318fe2fa2412c825182521065a98ba7171a3064a468bbe906722ec45e801290570624218482597c62d3460296b5170d207e5a58c03182250445c2481d97c25e345f1481584fa32f2407c56b26ed20261a8905502aa512a402cb7f0c2a2dea3fdc47317611fa66858b7c81a3034404a47e3837610aa3e9d0eb18011f0e1b588cf16f21fa449347af887242844bf47a9916246aa3cfc791120a08943de455b8ab61f2a3cdcb7d1e661c743c4c011171d1dde19083768e970ddc47e40f181e2025229fc53f28b11d263a4874a89b71fa426d47658bc20ab23a5c74b00251d7e2ee81f100251d6e14187f929d51d561fd93f681d3052c0a680b701d11d4e45388a900251d3e985905883cb07940f183ca82f34bd4051817888b30e141be8bbf08b22e3239fc8b71dbd1ce641d88410b56161a38fc44b24fd1c6e24591e68dff11ac73346fd885e10a40f584a08de7220c8fe46f1ae1a1db40c085bd14311b6e7ff8f3a8d7b124c24880128d6b1d6400946b197122cec5c0870716f11abe1be8de48d2f498464b80948d233a541ec40df8c2a14dc31880af01be035c81343b985ee10ba0e2c07110ae5e6452588391076004ca279743192e0ee40e292e68cfb2264240894a8c0f4c6441e45a78f1e3de22bac51309be1562283c51f09bb19943a186690aea1992265c1e30f15119e3f8843792461c220dfc8b508ce4042023c5ab2632011a0cac8b71172004a0c3c6cf17d904ae3e684dd1191026633686670a321a6204bc1f31c91025604a8099012e004a023c8330f9501163288ba90ff2228c621804510b220ec41c910521e61f2c293825d04fa132c0238013025601ec7d58193127a244c5c7837d07b60654215412b8ff2011442c88a3107620e487987cb04fa44142938013025609743288ba91886) (ReplayFast.packedGroup 6 0x2efc3db86cf17625cdc313828712362ddc5de8843125a164430c83830c6a0e841ce84cf046a0fa43d58b5b0e6f1fcc1334591977e0a1c49687b716ee19141428bab14ee2c1456087371772047c2c8839d12060e0431a84d3130516465bb97370b211cde4218bbf0f6e1b3c5d886c326de24b437086d90c4e58cc1438b770c8a0a145d58a77160a2b0439b84d30c521e9440888a7133a260c1c0890504420e82453c8430606214418a874f17760e8c3a996dd079a20ec83a931b078920465bb86450f6e189cb9b8bbd14ee2c145608b3f2e0a52cc68486788f4b2ddcb9b8bbd1722392caf04737ae6e2ef43db86271a8e18d459f8903292a46b41ce83d51721191632287b7176a243c0378bbe8e5b0f541be84868de7225c66742b388f219ca142c28505662edc3f88bb485670a141598b5b100e2ed220bc72d14c10ace1429737052e1eb41338bb105661e9440842b390022ed2142c645176a105c5db82850de61d8c1598baf2e6e2ef41f288ba850b1bcc20b8bb705660a145da8bc10756245448b890f175a2ddc5df893f20664b52142cb910cee105c159873717760a1439d8bb1176a1e9648a8917121e2eb45bb91a5177d0a1633b8417176e0acc5e09737177a4a0c33286671efa13dc288812f167e04b499282850f4a1f845da8b5b122a245c487824706e62eb45bb8bbf05a2151474047a59b6a2ee4b1587532b461e945da473797825cdc5db8bbd0fb2220c39b8949175a1c443328f7d09ee2cfc5da87b9122e243c4808b77235e2efa159c6f312be2efc0088bb10e6e2eb44ad82b313a1105e45386f30a32105a453c7b70b5e2ebc4538bc100222ec43678d650c89229e3799737177a229c479868d10be259c051876314ee2c14560847b075e11345da89311266274448b868116ed259e53b8b0515823efc322495b80222ec43679528929f11ac2a8494188ee07e4259422d845a094a1ccc3ed00960dac102814d19ae2aec5858399125a115249fcb91088a4832494c929177d24f648087b5076924d62e68934927717d46d788e324ca24d619b89a4925329dc30a86c50c6624cc0d78631125e167c58283171ae6271435380b9030207343b749278c2a1a9c3528549030202242b8455f8dc6157a479c6e12a12371a207cb770606428c5dc80710e9e103a12ac0a304aa35cc1d791a3129522ee1438b77121e24545d68bc114ee2c145608bbf089635943398c6d01463fd442f89d108f61a02453c3e50c89218e9e582830ff249ca42fc47d1cbd1f764458fda8de71bcc3dbcbad0e6f24545da471f8e4629f43b746f38b5e1bcc32240bb817614da379d1d5176516beb788bbe87f30fec33f83f88b230f945de452f8706036c1cf44178cee13721efc67b1ef90f5e2978630865b0f5c196438d9f5e34421b4c3ab082d0c960f68324837f22d40df436387c61c7a1a6c8b5166506de1a681b6860f064c64f419980224d420c6c8b5107102560c680948327064c04a412d825a0252075c0eb012903be077809481db03b404a40fd8332025205ac0b50129007e00f80fc833b007c0ce419f803e067a00ec01d033904ce00e8132854f2dc41538bd485bb2d8c3678b5e84d72e146168be116964e3caa18bb682230c1c4ac401990be24246208c2f003224541c687fd18162fa430a88570c9a30f43ec8b3115da210c08886cd016e0e2c31887dd11c6236c5ea84cf16e20d8c43c95d5110a220c40382dd06d225e43b183df0b2209ac0e5898d14761cda135c26b060e19922c8c5fd0a2a15621efc6150d9a18c42c886a486d31c443a2922318310b761b495d48223217c42b8c3d1212310461787d9122a2fa400c838d0ffa44c40d088430b5e044446e82dd08d60da699b8e8485bb217c42b8c3d1212310461787d910862374442888710f244c416e801916622bb455181a1096612b41b48ba7122e2e342238ad320710da642b885f188225e43a291ab177e494cb0042dd87ca5802088c84310ae217c89881a10ffa310461e85af181618545988aed15460da44ce89db0222221462383df0e220b721efc85f0ffa302c30a87af18321d1416ecea710be215c61e8e8508d60dac1b487d90f3e08f416e8bbf1af6580216ec87923562e9c1ed8e150f6624141be96008223217c42b8c3d16622bb455191310342210c62087fd18160da44ce86f3188e1f6446d85e500d2289450f861510320b74388871903b230642fb8111041e1e2c36186310f6e1aaa088c85f10ae30f41b4836316a60fc408842dd90be215c61e8b3115da2a8c89881a1108631043fe8c0b06d226743798c470fb2236c2f28069144a287c1b58b7106ba16bc40c87af183217dc3a2852d07be256443186c30f16083c02b82dc90c7185431886a50f6f134c2b847af8d8a5c22379c7d911b6281430a85eb24ca16f42df87b90f221e3c35684d9130602e431a45af987a1f646058b3115da2a8c62295d5114e43d447988dc871b217c5f48857188230f43ec87fd18162cc45768aa322620684421838d188a575445390f511b6237423e80b7188d0e3642f8857266a217c42b8c3d18821f645f487fd18162cc45768aa3226206844218bd507160f7c1c687110e8a30642c7c37b1bbd0f7e43c88bd1176236c46e80130bd6072c623438d90be31043fe8c0b10ae30f43ec8bd50716218c421895912f229b433d8057071a)) (q (ReplayFast.packedGroup 6 0x56ea948415125a16840ad406b8066148412b8aef08d610b40478497091a309c03587f90f8e2d9c2c883ff06be560c207406b806624ac290842d011e125c61381eb091a07cc097846b0a3e04f4255828305122d9c05a80d101a60824607806b12e508260978667039619341d5876307be08243378b4918462f7c9d9811b137e14dc689894d146a1cca255c2570f9910b62358257065e0a2c24a848b184e1f341ffcaef0ff2164412b8415081e344c49685a12f1e1912035c90d2e6e01ac5c142a38e22023c3ab945e8067095c01994150546303c336809708d61f5482a8fcb284230046788c26854719b43bc86688067095c1ff8c0f006619b482a87430e8e023a019caef04ae12745b3813d07fe303c2c8896d184636fc0198b490fd6012c081812f025a052c3ea905504ba431c04782a929da0a8c2558bdf0afe274460041fb9b7e21cc09681fa87ff2bbc12b849d0b222d9c09e83ab085a309c1ff866d20aa3ce224ec7f905061f3a216c13d04ae2d9c2c883ff0cda415438888a71c52068c7b7894d180211f43648fbb0c890ffe08181271afa2d221fec1a30c89095e12b8aef0c860ff45f883ff181e1d1c097866c84af2bbc4558c270c860ff45f8812f10f2095a1ffcaef1156309c32183fd17e204bc43c8e7b180233a412bc7c904ad0ff657788ab184e193432188790fa507ee3e7828b0c8104f65778bcb027a078e4568638827b2f2c09e8aef0a261fdc3e588ab184e21e4384849d17e207ec5a48db3181e182434581e30ab215d42678e4717be371c36186cf2cde30020f1c51303c507ee57785130fee1f2c4558c27093a2fc445788790e120ff409d91fd00aa30046d98949181e1c448ed8e470aaa078a09ecaef17961fdc09e81fb0c863b9400941fb83c62bbc3fb8dbd091a0c1a0f1c1cb093a2fc41fe859116ce2bbc0f18c2711563c2a0f1d5290b4224b45da8f0308e61cbc20a815b895a0d7c322413d9796078c1fe859115de1fdc42184f7027a07ec304815b07ee2e0c1ff887107960a2c3e4808f11fa25941bb8c2706320c8c30e81930859187656c8a8f163a56047df43ff95de1a2c30487f71086187424683fe8c3b190c984801287ff08340f996cb0f15056e57784f703f61a2c30481e30fee0f141e382890122056c106848d0f1605b436180ed2c9d07ee0f1849d17e20ff45b38aef0fee303c0fd890d07fe2e0c1e2806b19be1234b9b41fb981e04ec1d58c231c8a30040088c2728e234c483b8e290cb61954235803b0186000c0ed81170c3a0f144de83f7136625fc5c180e7209d04f627b8bcb093a2fc45a4813d181e39146008011184e51c40fd413d827a1c4457784f703c612745f88965184e253432a846b0c360f2c600828b0e82023a09ecaef0c120ff45a484f703c612745f885910fee210c4b6881111fa25941ae8c27027a2f7c341893f08d6465c1e2493f9a1612cc60081f70dd21e2a09ec6130cb241dc2af810b0e5e23cc322847b096612b409e8fe89023078c577887911561f2461382579bc20f2a0f1c49d17e2095c27b85170a26040c32c861b1802196c0088711184e51c457786090fee184c30d8bdf18021a0c374878b03c613d4b1b8cdc84af12741fe8aef0fee204409180550f9621e44558c2702062fc457787f7127e095c8ed8bdf08ca133c6e38a9d0d8658c4600493f984e51c44a4481195de190c785449d95de1fdc28c8dbd093a04bc408449d8a323f345a48cb30cda19a45ef87110cee127460743fd87fa4fec5f843fd95de22ec455892b184e21e442183fd03960d2c1fa8b8307f62d246b285a112962524235847b0e5e35d432281031b3522ee8e58aee87fb0d2c1fe828326be1fdc009864306e623f49d7860912e60ab49c6434b85064d7c3fb8e6719f207bc009864306965dec108854b11f91f4e4a5894908d61c443e9947b2b02065c88d94c30d75229e3a8874d002501ae453806b07221d8c811406ba05601ac60048a98d9e02ea453c96115dd07ee60f884b109a2c745478aef119e38a40348d73144a07ec2fc85bf19de391429441fb963a2b6460f876d0ee21b240fd8c010022309c8d18db29023190c439812c8f6f147c290812f09ea04b2194c38706511d3e1fd874e8f4b19a43328125086d010e28f852100851d3e0938cf88cbb51c46078e291ede1d3c7dd865c8e9f51c42d089490dbe19744498c1e8cbb068c42f8645983e2134bc240b18e6202c22c8cb6707de0f849618c2289f313e40f4801c89f358dc0f4819c881f5924983952886b719bc2908664850f350c44b91e2850b49cc1e140f3ade20a1c5bb8bbf1aca0a1c5df81590f4a0eac14397370f6e189c48d86c32c662efc3678bb116ee03cc0708b3f0b222ebc31580db00222f043708645050a2eac53b8b051582103c4ce89a1137e290c27c898306b621143a78bb889f313e487e865d022d1d3e53b8645160a2684521973710325154429440f908600445e08b770f6e0c0c42890a317762ee4207962126de22a43a7972b1076568c1a7907507951e9614397370f6e189c48d86c32c662efc3678bb116ee03cc0708b3f0b222ebc0088bc10dc219145de8a77160a2b045c88e4b07aa1a34243915318ba321422894888b230a14b22873b235a19ec35d8d1d2ee219940f496870bae4c94b8196370ffa22e4ad140f38b222efc14380f28b23) (ReplayFast.packedGroup 6 0x8146e987150c8a02043b98b0b1d490d7657780f712ca309a0d4c0f7184e00442279185180103de48e82a3179604f4019947715de03dc3eb826710160a1c6008b67082e46440d440f785462f2c5778413181e182409e803328ee210c07b8b670b22322c1ae8287035211f453e894b096621e46fe435d806603dc645859105462f2c5778413181e182409e94771086113c051893317be1b0c36a81ad0d06300425a835d11fa21e44a487b90e2213dc35b95b50ab1104e09e926d053e38bc55595490c8903de09e926d006651dc547829f183e2c74a43884d228639f470c847d01ee35cc322910b13761714a7d8d1681ef0a8c5e58aef053e2a3c09e8c1f109a2b6458e926d1cfa553460786090e22113c051893317be1b0c36a86830f16300466e80f72a0901ae53e806a82cb014c0b286090d163b5c2b184c701da41d40b7440f8e8650321ffc747244903de1518bcb15de182460f80530ac6137c2738919081e0fec1ff80f701de01f413d837524e1103e5c18b1d15b22a3cb598b9c87ff2bbc1518bcb1dae014c3048945027a00cc75d820f228601f4a4293030af2177c46642a387fe309c01982a308fa4cbc4a542a3827a02cc61183ff184e49b42968033052651dc3798fa7081e193414f864500b6113c49986d50dbe26bc151440f87fe309c29680330166308c149948e87ff2bbc0338011180214b401980b318460a4c09e9477151e0a7c57788cf0d9235940d58b8317e224cc7d39043089e0ffc104c0bb04110ffe0598c230a5a00cc14986c9027a51dc14f83f1040a382c6e985e90e221c6486a864507fb1ef41a087b8855311f4bc742a3806659da14dc933089624645c140b3921a2e0c0598c01121646945ef40b3806602ca0d5c7130d9224cc18b81aa84bf1d5c35a41ab8c36195c0d5876f2086241435381cf018235cc209941284af213473e9143221636d20d4c13d053e1914a1f8c1e82b71b5475e413d983a00ce0198c23121600cc6118aef12da5d32019c0030066309c577806792ca303a019c033173a0f6ca42841500cd01ae1b684b280cf00cca42829f1a26019c03f80810c89019e0199485173a0f6c9288033290a252c0338895183d019e0198b9d19b61c44a428d130006303c1ed87ad151e0a7c57788cf0c8a217c53e81dd090e2fc42598b0707120e1c0338c6b1795019e01e8d73190a26b44be8a2304ea2a043f5829b0a7612e429e400380662e741ed829f00d6019c0018c27290a348c75b8cdb082a252c6898bf10e2219141978341011e2c1c2908e24800701ac206829f00223004364893320860c5c227813d17e21c4c30d80a10ede1a9c00186da827b00440198b9d18021b24499844f00d62bbc033864307b60a7c421813d0e221c5438c89590c8a11ac0ad820509661dcc1ae835f0bca23f43fc8b6682b70a7c0088c01027a1c640198b9d0d9224cc22787150c8a0214577806b00ce190c2198d6517061c449958b1b0a4225642359043119e1f2c3fc8b6704ca2c1c48c800302b504f6035801118021b240198b9d1266113c2198aef00ce190c1ed829f0eda1dbc2f281fd094a04f404782a30b7614842f186450f9615943fc86a516ce240c8ab413d853e0cbc887864502ea16f4354406b80662e743b183db2a5201ac364852880cf00cc5ce81a917e2095c5a48125013a2bbc0f98c27027a336c600871119d2147c033425780662e740d48bf103960f6c14f8aef254608145da81f3184e521469284150966252c19b864483e722ac64c41a99a46309c0088c010d921c4c30d952912661a9c24984332329056e05d8bde827b1c5c3648e291f7604f2035c033173a2ed41c2847f181e454c035413d853e3adc1fe406b9a26253414f87230c8a42b45da403380662fc40358c27027a0a7c0ad8b670b2206a461187eb0cba1d8c42f81f31706095c040835f08f612cc20a894b24d20d0444a82a9152e012c644425784ae217c14f825f2a6a191214fc84b183d097e42f85a104ae1914051820884af1a34104c91917bd07ce42f865d0ec61fac6b28b1d0b4207cc23d820904ae1a348da8cb1120629a46cb825e84af35942d087eb163a2b642258aef119e26943228a01144201840518ec9035a2a0425a829f1d8108262d0861b0daa343c32241f39aca1684495841529c2344c4a588950c8906a657787f504ae1f2c577890d02b600cc5f8806b184e13dc4b6947120463abcb9b8c0112161e120adc257117501ae0198bf104ae2bbc0088c0100d611ac24b8495091e004c2dd815b093a13dc4b28e45181d056e30d8b670b22056c39486572a52073c49684ae80d701ac3888011180200cc5f88aef12ca303c3648dd31aca2d245c183f7078a02d608180a080d7095c4ac403384ae01ac0198c2712b20eac9fe8f38806700cc28f806b035204bc43880b508e60c1c5da41a9816a01ac019852109ee04f45778fc700260f2c1e1832f02061edc09383cd0fae1fd43fc8b4918462d9c02593b30a76052c814859b19de06a205ac06b0066148427b813d15de02d47e3801307960f0c19781030f6e049c1e687d70fea1fe45a48c2316ce012c9d9853b1a2625340a5859b16b206a60d48644816b00cc28f806b025e0f2c1418b6710e202d4290813d129a1c440f9806703263004068871701a6082460741f380d604bc1e5828316ce0f141e68d130396))) (q (q (ReplayFast.packedGroup 6 0x1bbca61979505de1acc2c1859108611a0e89c80128cd75cec5b983e9188519761ed8ba8872b0e5471645ed8bda1c543b64645897615c230ec7190f5d180e4c5899d1396260c25d919e8bd3049c1e5828b0bd2004a2f7c80d2c960f122f4c67b07fd095e42582568bcf30143678be28b5b180c27485628b231c6c24680128aeb033441d4567907620fc2ed8586891310a424486fd06aa1f322aac429091a122c009410b8216041c62f453d94061362273c47d03f24faa255cc0710fa301222acc1d183e21ec610442d985e30f443d8c3685ff03c40684279813e09e4a5c42a388a24294889429f8ffe357a104c417134a468c876420181ce0024b7241098ffe34d2066c96925b623f2064c713205e0282059cfc90cfe14647ea87f1024a19942f093e6800742645ab92c300062e145ba8b3b2ef22acc5bb80b316fe00445c7829f04124c1443c8cdb0e2207145c140b384d22bf453780b316fa043430d8659011e16b2059c0b30e2210b496f40b3971602cc0848105020624ac3f0826901920ec44808cd50f79032657e8a6f157211ac066847512b221e43df8e83293613dc1d68b870cd62de433b82fe81671f8413483b7076a11ac0668901085a3a146f14003a5862e2c59d8b752ef22d5c57e8a6f15720a8c1008b8d01922df40018b8f11de492c9c48cdb1466105c689841524d21c445c080b302060ecc1db8903071209944cf8c5d139632144bf81810da6159c35540b395fa29bc55c85b716f202cc6718b7a80072dd45ab977916764b0c5c582a304022e340648b7d00062ddc952964d1ae227440818ced16f5000e59d92c317160a8c1008b8d16ea2d5cbbc80c916fa10b422a81030005115622a8b870923053ca174455a62e2d5c22a8c9900261484336445590f222ac22a400397162e340648b7d085a4c5c57e8a6f157212445c3800307660edc20a92691202097413293c50026072c0f98c99101e4bac9014491a62e22d4a178c9908d6004c1db825d0e7d10b638887450bce2e02001c0030a322de4025814b094a081431d835d92ca2e02001cb8708d62e345c5835d000621e4455842d1711000e5c58b8d12b21d144bc8b810262000c743435d86d6128c5c48931115604c403340c9821a186c32c8dff0192023c8eb8a9d09ee1c445c08b8f06ba11aca17895912ca2e1c43c845597120dac216c7e727810d76b69810d15fa29bc55c8c95076e1054934890104ba0994808808d18ba2e1c4f78c85101e4464425882e84030a8c59d8b7504022df41ae8b8f082723bc685435d86ba0e664af8b8086bb03245be420192560a8c34d92c317162cec5ba8b5715fa29bc55c835d17120dac3f3841312be2e04102938b08ee11d42368abb073210b422a81af0d9608043888e2b16f62014319445588aa41f45818e36885b1f9c18b8dc910f23f545c1439996762e041028b8915fa29bc5bc87c30d622c0c365839888274b0c5c5835d17122d5c3f382a316762dd4bbc8afd15722e3c477829f249628cc43c888b11122e044a684170e2202344ee841316f2012c66b93db047d104e28c85b71ed21f521aec2a316ea25745c78a3312d62e02151cb752ef22d5c5bf82a316ea2cec0868011171e0a7c43c88ef15fa29bc55c88c524960edc481838904ba0d046878e610cb2317427b897f0f9e43f49718b7885472d5c5ba977916fe00445c7829f10f223bc59d8afd14de2ae45be814f24960a8c2098b812716427c5c483651fd60d745bc44138e7634740818d29076634dc725435d8096081484f814b029a12bc57d835f020a04240d7899f1fb22c9a151cb5725862e2c5bf8011171e053c5be8b752ef20a7c43c88ef0f5a2cec57e8ab9054620641ae8b7900961fac9ed8413171210b4102909f02962bec1af81091ac110b65bf8b7d10f200445c78b7515fa2ae45c0866f0e7639cc41d96971c964af475c91990b9a26ba209cb7f00222e3c57e8a6f15720dac9c58889111650948bb8941135e26942198d73257a16349b0435d9fd619dc5c4938b17010a8e5be887917162dfc0088b8f0f5a2dd4bbc8b5715fa29bc55c8b871fe222544498feb16f2012c3f5894d27b62d648d1898d135e2854102904d029a12bc2f796a8853f2514477894a84132514104429b849e0b42104cb8510d62dd20d4c6d5133904f644396f282532e643678b9481ef0d64aab40df979e3aac5e840b38d9e037a042c0670166308a033c08501ee309c577841300cd023e30d87290216195a042c1a9025200cca3b813d010a322c7d380f7184e00446008a8f15de233c454808f17bd04a614f807f0102020c322408f81ee309c577806701ee309c0088c010d920a6a042c0f7184e0044600835d181e1b240d48a8f053e2bbc4678d651706104c047842d0e321c543228081010a0822047c0f7184e0044600835d181e1b24047848f2a51023e07b8c27002230041ae8c0f0d9235945c184131692100409482a31796014c9c18aef101600cca3b8a8f053e49d424881ab011e2fc42ff85150ac110b607b8c27002230041ae8c0f0d9235945c189332a5210cc48c842b17be05d4870412986ba303c20981291691104e07b8c27002230043648dd30e32104a094c0f7184e0044600835d181e1b2457782a31796202c02986890cfe2f7c0948bf0882703dc613801118021b240d482a3151e0a7c57788cf07e2) (ReplayFast.packedGroup 6 0x27bc3b1839d0c56407c09c86a1000e2b2440782e4817b00948ad8315088224cc2d0802b002e1b6c1bf847307d252941ce8eb324220c2c31580bc827300948ad8315088224cc2d0802b0db60f440d440c782d205b43458058817b1a8480f402586fe11041d080291c7e005c36d915b126616840d880bd0402262c90889cb136e00941f589051042106420e81d70172031c0c140258db6005c220893322b616841bf83a1005206c41009211017a09ac3548c43004a2e94482847f0521009613586a918862ba436d8017088224cc8ad85a106fe0e840148139036208049088d731086009471f83cd08e60f8464994a522862dbc17080b9185a2c3c401897d06960c3c25b8f588617456c1bf890508e60a464108c92840335ec1bf904104d61aa42398c42817b04e41bf8441074224cc0d8915b1c7e1aa436d862b017a08041859041083a075c3508183139226d407383eb1a7d080605e862b03621684014898b136e439a09cc37f08820e8449981b1005238fc09c862b017a439c220893322b6168413586db06fe26c44db89c513160c2c8208c27083a120c35081828273110471f86a902720fac611413986fe24148ad8085103211041d089330362168401280291c7e005c13586a90db60e446118ad9184e4844ab1830b20823cac328841d183a02e43c8878f130e26244e589b713de04e4063c9d101cd009600b86a91af630ea00bc6a90db611041bf915b12663aac8cd85a1018e189c00b86d5004a38fc1d08029131626844db89ef04020fac8054025802e110413588cf1d56466c499915b0b421b6c36a802b134227bc45386a113ba031c1bf89052162331c8104017818e189c220826b1266456c2d0919b0db60e4414880250056005c14b83e920463acc1f3c763203d005e1488025088224cc8cd8eab002d0a46354900b018f1b6c3548481153e09ac4678be7052226ec4e2806f18860f9c220893322b60dfc66380c7074218ac06d8471120a04e420d448187ce09ac467919b08823aac49980250d3e2fac6638017818e069caba88a7043a005a063c02b22b6110449985a123363aac36d837f131626843e389cb13ba27bc482823d114e031c240469f804a00ac8ad8441126616848cd8eab0db60dfc0378291134227144dd89dd114e11c41ce83e9047a0024240c21d2c3511c603784411266456c1bf862b01b624140c181d708e10096220826b1266456c2d0919b1d561b6c1bf83911c7e0e841e683eb005206c4795898b134226744e589b713de080431580db120a11c4235813915e253c47338025186104e624084831fae04e2238cc93294a1f0c7eb43e788821aa413588cf1266456c2d0919b1d561b6c1bf869b13a21b543248beb14fe2b244c589a1133a26dc4f78cc707a238fc1d083eb04010f4622089330daa456c2d086db06fe1f3c435426b8d521b6c220837f0722103400887f522b624cc2d0881107ca3314656839d1d660c544c589a1139626dc4ee89ef07ce233475588a702ea02e4238818313a21a848668ac9120a04ec34f90b117b240241e8878f0a8609aa238c08708e2438c64948cd980e22ee4e88be487cf0dfc3bc87f510220f94662844112663acc36d915b0b4232b418a8069148a1d8c313901f07ce2b940bb885287cf1104499881107ca3acc36d837f198a456c2d08cad062a26844f78eab07ce229e220837f083655d419d90e287cf456c3bc881107ca32b418a844112663acc1bf8cc50b421b6c4c589b7134227bc1ce86271d5608043b1901f13ba1a8448290b107ce110440883e522b632b418a89331d660dfc66285a10db6262c4db89a113de0e743138eab0402277485887e7190a27843c7934306d641ac25a846f028a09da34fc44110220f9487d89331d66456c2d086db06fe33146568315134227bc4ee861b120a42c411082e5217a1a7c828900890d71f1c482481188821aa44998011201619220bbc6db0882456c49986d502ee047a407d15b1032245404241778b421b6c220837f02ee1f3c48241778f2a21340bb480597be1b3c60046858d0a2d223fac9650ef11f4e452883a82ef3dec41081768f9f1a84310821d2ae91de60088441126624ac1bd891515d505de0bb841c8d531de44b186a91212303c8158c008f8f0c549e990b08ef324243bc8c268f6f1aa43bc84410f6e30344e88bea8f6f1aa449589630f6d1aa63bc86a88f87021c0c147b786f61dd23d7cd6508e652940d38c6d0b420dfc15089050ec61a8437247798ef241cc831896d20011de66b28473294a069c63685a119260dfc82086db08821de401480b9134226746b989dd13de26d44e287af1c7e0f8c073903d0c56060c0438fd712091ebe10e8cc704791de61ce83a107c200ac10e91928db71b6c586877912162cb23bcc0a9014e11041f284b48db71dd436d87379ffa2cb236dc6cf162a1b6458c844106fe358c57a86db0c2618ac588839d235a0f5458046db8db62be41bf84410d9e456c421891d162a1de406d83a1046a2c7439b8f930f551de61bf890522b6020403f805b0ef227244f581831fae55d23bcc37f120a01744ed90b11af51b6e367836722b6020403f805b08820dfc1f48473073a324ca5280db0c56060c48289cb13da3f5a1f3c3e708820dfc84190fb1b06402456486b5922a2b62359c4d91416142a358d19f0c6d1aa6008973a8b23)) (q (ReplayFast.packedGroup 6 0x71602d802f133506a602d8c6082ef3e0c5b34033806624ba0a6c68b1a3d04e6405855881871ffc1e940bf80b600bc1c28c6f1dee11fc7ae9153090e173479b808d018602fc4f789051cca107c1848ffa81f72854285406797622eb44948bb280bf301c3678be4807f15cc243403d8e861d1c009403b80ce3a1a01cc7e51b5d00be56c891501f62ba4564802f15620fc401c8138805f00fc55a805f15e22b2407d8ae9005e2b7401e803b04c21d3c55e8479160d00fe564826101f62ba41f78ac9029a2af401f8ab915b200e4558890f15da47548d28ad5235a2b420a6c03d00be2bc401d8d9e80bf017c09c41498a323f543f888bf0fa24f44384405f80be2ad40a48acd01f62ba40178add07d2150c162405f80be2b54564801115a21b1407d8ae9007e2ae40a48acd0c2a00bc56e8c7f15621d3c55e83d50589017e0178add00be1fcc56c405f95920524566803f157200bc56e80fb15d2017c55883eb0071017e33d978b00bd00e601c803b21c9052e3ff85190cfe1e920a4c64d04c22b22017c02f02732ae401fc91715b100be0178af100222b4456c890f122a2bb48d28ac8805f251407d8ae9005e2b3401e8a57007e345c09c8ae115ca2b64487891515da2b240038ac112e6112c0a489d10f822b4443c873b0389052602d806f07ca359463682a32d6d04e601e803f0fb2265207dc90915b100be01d803f0d6a00bc56440bd870e5d52055c89f093e0d6440440a98f362e02053c2f705de064c0c4857b00f9029604d809d0aaa1bf2041c3cb078a0fec8a24081a0ee2fa203fc1030cb1017e12f942680bb016c013908f00a1016e39b805d00be01fc040808300b65e140a580fb0106020403f805f00b601740a68b29015202947c287d9014e2c9486288792e0220ea053c14d165201fc040805d0106016c02f80a51f0a1f640a5825d190502960a68b29014a2c243f2813915f2431443c87f31d1602f2052c91715fa080405280a7122a2c34055977d15e902ae48b8afd040202cc0bb40a9829a2ca410080a90156210c48b8afd02922c8415087e51612237c43c8fd502ef2c441708b19074205dc0d442a19086053459480a90156238a0a4c843029a2ca405480ab0291069e3ec887b11b5060e2359466829b0c7c58c83a106ce060c59a414b85ca2c441508b19034e2bd40a68201014a029c0a583a1020633b459a414d834e2bd410080a5014e2c3458e814d01c20c6a0d3c1a705ca0a8458c8b110cf603ec580830f08f211b459a8b050e8a4c5ca1341a780fe020402e808300b6017c7c282a11632069c18f8b28834f069c58487df04020b9458882a1163202a405390c5061621e459a874510462562172c083010201fc02f805b00ba5e140d38b0902722be405280ab05ca14ec3ef87e516422ca48f883d085cb04e457c84f70a024f9459042a1963a02ac0538773122a2c3436c890f1661069e1508b19034e2c8409c8af9197a0b92150c0a90106020403f805f00b602ac02e831f16520d2c43c83e7013a026c20d97871192237c42282a088370d2c0d38b21116a0f421f3c34b02722be40d38b210ffe0f9c009935d07a10f9e46083d187422cd21a5c13915f2069c59087ff0f9909ae08185b6834f0d2c1d08367166a069c58c818384d6060a1d0c0fb1602080423c90dc8697069c18fc0fb1602080405480a7096611e44b28b34834f08041a581a7166205dc18f41a781f62c041878479034d0d2e59487d901f62c0405480ab061e11ac23c8b3511c221e44ac87112bfd0c3e10090dc861702a405587df11062382150c95f1661075e04a807c82931f6447140fb840202a405384b308d6052409c8af9014a029c1e183cb07f603ea0a4c14903ae2ca20a4c14915fa08040bb8b3112d60a820ebc07f01020174041805b00be04e457c82831f0a052457e820102ee2cc415087d903ae069a150cb1902922bf4100813915f202a405280a71e860a8458884b302ee11ac598934f15ea0534070891116190b9658882e19e860a86389871d06cd0a463a1928283af075c862426b8d92410a100c14907ca2bf20ebc87902722be405280ab11062c8414187d51a6a13dc3ff853b161106a659881a792be2cd20c1c95d166103ee08180fa82ef112cb884169810a24ba09cc1390293245c58e413982722cc457e80a9014e112c1f084b48273243c58e40bd814a02ac29d4025a0ea034200bc149039e0532003c6a9072209ac05e8c43000e408c3b1844106fe19ac1ce802516e608dc7c78af10056005c36d915b126616840d8898b242228b40bb81830dca1e4cb94400784d61aa405e8c4307220a5c09c81692c52001a0b4c139052e09ac05e802500561b6c220837f183633448ad8933062a16844c589cb035205a4004821d2b0d04e613580bd0d52310c2208391126658a475940bd83ae069c220893307225c6c79582a1017a04e20ebc1a7088224cc14b81d707ca3aca0ebc47303530094649821d02d1069e354915b088224cc2d08025062a00ac00b86db06fe2ba42398c93294a08740d389a1131635cc5218a2d035224147c68169052e1eba0d4c3151042214a0c1c0250056456c22089330b420c5436d8d7304d60dfc1c88177120a408c7c683e682d300948ad8315088224cc2d086db0056464a09cceb3000f0dfc36d802500561104499915b0b421f1c48283151342) (q (ReplayFast.packedGroup 6 0x8fc83f91171b92098415085e5125a273c51184b503ee074410385331292050432786cf076e16fc2f59077178e2fb43a286770f150ede1db831a8a67288c24085c1076f0cfc51f85f682830fbc1b587e704c608fc6e4892d096a0744243802720fe0a844e78ea9040e07dc9e085e704c2445c49589490c9e0edc2118bd90caa195c2df814106360cfc6e843b78bca11ac1bd86c30e8a1e2ca17867711862f0c2f5804b20060c6a131c44f2c7d08fe1a1846b0fce0fbc243836b004e3aa41db808903b607440ef8477096a04a4496844d089638dc1de8261058a26b44ed823f009614cc51e865b04c61b3c5bf855d17d9098e5bd855d17b108fe1f7836b0fce3744155827704c608fa243c84f0c21009e013802b05550ede1a1846b076e121c18d90a704c1121e5ed892b06f6173444288890b9621fc461864f20ee179ca17874517d90ede3f3892b06f61b3c4698e3710a2211413082a10bce0c6c09e93870b9a172c461864f285e1d14211865517b107361f7836b0fce3aa425692f522ee12cc4968dc91c6e16642e1848714fe2f6c1de826105420b1452389cf14a2021c53e81cf03a6073404983b7120600bc13486ad0ada2282243c3ef0fce0dac256892d1b9238dc2e18599089612cc8bb92f50d9e2a1c1de82a1058a273c4da8a5103f2024c4818389090e03948d94a5186d61f9c10388d3068228fa469c8d30b8624c418d844d04c1290610384b4947f0fcc7d44a3d96821b3c5a24a3ba332232251cc3db08f21d9c66d4a3786fa43fa51ac5690d9a1a92519c24f201908e636e8238945f112c6b28931144e28ae36a894094532e54b538e0e944f105c87a831a8a4f2e1c0708b4c82ab149c0aa4171841a048c0b8490d810a24c23c2c9090f091edeb2689d08f0b4b0c31387b70c4e24343c289ed0d9e4a8231bc02d005218da2b8c00d0ae2467a0d2d0771a0e38ec9584181817206940c043d187a206023dbc7b72e6d287648b8b80842f06f410b4a1b832610aa50cc41703460d2a39cc27b2ddd1a56103830b13a5145e00888b50f9a1f2c28b85130e7215361a7854c829b05342ad84e30d29284e3b484b4941b234c3b94a0b93ce0d2a4eac1b909f1181606d80e30f8d146e28d8e70886f38ac28c8751086d17fe40586050ac50b564df831e85a7145c2ff856085970b4c19082d4855b3c7c16582ad03ce05c2340c681181a27b460483ef08fa2a1c3508a028d0327b460483ef01461d8c6068bed150e1a0439986db147628d41af926d08f627545078c0324d2252c259806910f2081c3708feb125e2f1c2cd87eb20e11a064f68c0907de303454381a30d02280e5bf89ff922e3002340c0a31aca1a0463649f990be028c3098d0f1aca19cc636847b0d010596405816493db242460049eb91120d2a4efc37b1ac926de6b28b7e936324545ed49af8fba0c6a4d4cab72591269e04f809b0559269618f89a393c609ca4d0d49b28c10476106811d02d5267e0969236933b122c7d0499b942e09824ccc2e11486215222dc20303fa116a4cac7572819263604f88b10e95262e24796bd1a65262643c8938877f0efc068498789ee04c2011c4950045260e18d90c892ff32e432192cd002525f63f28d4d066636b24bdd2bd171d25be6078dd316910cce0fe87c086133db45b340058fb200144419265129100166e287d90666346c0ef830f143e0d2c4418efd2f1a24c449781b30612164c34e82a1000a15ba199c88311ba0ccc6d4496d910648b446e496192c2004a4b3d233221d258e0d983e692c31234779495babe20e6a4a0c84d1096098249fcc1717f251cc3898011181124eeb269288926b198433348e991d2300a1e8c3d1139524a65be861b16fd1f1e1b38260817b0c6c130402f805e02f202dc05b0f8d247602d92108c0700bc02d8602856700bc02d82b29217016ca2948a9805e016c454410b805e016c085425780b6095a464c02f00b646da104c02f00b6082209ec02f00b604f2340c05b005e1a02453c02f00b624ea435c05b005e24d205dc02f00b602ea12ac02f00b6095221cc05b087105e602d81789047016c0179006875b00bc02d83ac9043016c0178b228ce7016c01786728c7f016c017863e8cf3016c33c4411805e016c208413f805e016c09f47ef805e1fba196c05b005e0cb2408c02f1419047e02d811e82c3016c017816088b700bc02d845a8deb016c37a480f805e016cbb34809805e3d023fac05b2ebd1f3e017805b2cb91f0e02d802f2d651f06017805b188d1ebe02d8a2e8e6f00bc02d95a08db7016c01789ae875f00bc02d83ae8d6b016c017903e8d53016c01793708d43016c0178fbe8d3f00bc02d91a28cd7016c9a1462180b64cf22dbc05b26c515ee017805b257d15ce02d802f26951566017805b1e5d127e0178620890f00bc9094483805e486a240c02f220111c602d802f2229110602d9128883f016c885441d80b63e421c6c05b005e0e3220dc02f00b63f0a1f4c05b005e3d3a1f3c05b203d0f56017805b1fc90f4e017805b1e6d003e017800e87a300bc4c343a1805e25fa1c3c02f13050d9e017897c869700bc02d8c5c863f00bc02d89a88637016c01789a4861f00bc02d898c861700bc02d899e811b00bc02d808c85cb016c4c542e180b62682034c05b00d10b1602d899c8543016c642426180b635ca100c02f12f5) (ReplayFast.packedGroup 6 0x11e4051821f089a344c66d89450ec62a1c340889104c20a8451889f30e66021c035421f895e24c4256893324a2087c241442384d640e21dec88322ca140452f87bf0f222692197c50104b30c6c53186b484871f7c76041fb900e28ca08acbed150e090c051864e80c7280c08a8a3d13da30240fd8c0d00c62fb43b18a8713f223fa08ad06d022907ee4b28114827311b409c411583f630343a48c0700c62fb430f8593022a300c4af8c0b0a522ec49478c0b13da30243b18a87180a21140d38cc31dfa16f485d411583f6303408a874900c62fb42c987111802415427b90771361045660087110b26018c60381fb181a1d245cc8259122a2f1c5f689ed18120f6c3f29085065e2a1c5ed8423227641dc6e688e909ee13f408a81132e960c7c3ea8b63136a0e1c12e836b1ba20a9429882370ca9096660089151732096460589ed1812301c0318bed0e222f6c211913b20ee37345a284f702061a2c3bd877d077a2d8c01386331802034c48b8546877b1a2c0298c01100e158212cc1fb12be30320fdc953128a301c0318bed0e223c0c6e287dd129a217c4a491651762301421e888306160c6c60189d30c3e164c69c82ef13da301c0318763150e07ec3b085d92d22248c41c82830fae1e644218b63102e14b41de41fb947a24ac3b18a871da24b7421983a508d224c44998b7f0342010433c820680c7187c2c98711007a1d146068063180e3c0c6e28bb1251e3012031c745181a1c440318cdb1731074e3bd88fc82730e1421d8e4f1e3a106412e825880c71d14606871112a2018c01e861f027227b4604940707962d8c145893a8273018c3eb8743007a187c2c989ed1812198c32f89b703f60bc46008c03025a1f7c3f08bc716c61824270813880c7018c6058745181a1d0c01e861f0e2225244a6843d08fa1fec2558b7f1aca31b430389b705ea3014042869f122a074a4dbc5551337275421846078e8a303403189ed18162dfc63688430c3e00f4388894d087a1fec3a18593280e0f2c1e2840b04ba0a2c1a7867b180615543348da91dc6181c60244ab8c3e00f43a28c0d0e22253421e87fb0e8612ac1e583c5069e0e942aa44ab8c3e00f43a28c0d0e2225244a6843d0ff6164c3319135180a223482a8c0280c725ac3a28c0d0e2225446038745181a00f430f871100c62e644cd83cb136e0bd4255894893370a2c6f38c0280c71d140318c0c8c3f255430f49519e062ec230fd31518190a66225920d06fa0a622c9c9512c6a30322b7c61f1209159e962856683af0cec2b740a785ea0bbc05380130aee47e40eb456f905220b43c985930b8a266c2b74a3d93fe27b460483e516fd28ae01e83de9423259460649fd88ee0d2a4f0c74912f126de214843108be13e24d6c9d50851254e605890f180124ee3f08c029213238446e83150b360a8247fcbdb122a3002469c9f106d9005e4f68c09168a189c11a8241002e112c6368bc71a8e210c400926e91871e441c348918dc227fc4db482f8dc2371c2cf91de84673fdc1194529802225140038b7f122e14a21d9c1150766196e0ef8dcc8cab18d4af980e48c9f343c47980bc83d7254c0f54629972a2dd459e8f751721186628c866c8c2f35945f441eb922e3d243f887cb2e964dec0f7890f12122a440f585130c2e034c2498e4b029e24ec1ce461784fa0342308c643260d17963f88519025e04b427094d90999172e12387f325a5171e45188fc899707c42654539811a27f2299c7df1bdd121e7fb83b791020d2a1cfc9c703010e4e497893301460c5c16fc59f123908fe13884750761087e10f86d30d9e29fc150421f950e2f6c37082a0812711dc04984ae825327b4604802717b61b8c3708a87125624b4428821f02520a8460088c313c2087411f8241922e2dfa11fc7d923d60e6c88983812df609cc3dd4129843e2f6c3718a870dc221441508991180221142f389ed1812009c5b18ea90fe6245c5bf824123d604a492f823f06c60e8c27b8bc7009a18bc29c424198021fcc48b8b7f13da30243f28bc7047e49545cc423f93da302454393fb1a6a2fb445a89f91819087e5ed86e3150e1b8442882c513b627b460480270482016c11e838114d218ac482421d91aa04f40e8c4ad03a212d210dd2770f760b1410d8a1081bb2844162401797b603844f68c09002e18cc31a84d301ba24048d740dd97b61b8c44889ed18120fac5438905043e0e4c1c183670cf224c200bca8717b627b460480e118020fac47f89030c2e18642a980dd073e114400b8c07047e135c10e882310062d8a10ec235150e133c26b87ab058a01a44218857070e287c602821d105220bc2e3918a802f2f6c07089ed18120fac481839f046a154c22880dd0c32185c47f8a8718021f9417e823f10460a8416284cf0c522d8c1c3892f0436210c3d587f318061ef43dd8531002e04f211fc9ed18122f6c0708635120646ba0e9c1d30d9e1b8c543894083a729fc5158bda839b0ebc13082a1129621ac4e782de830f061c5ec414184d22c1a013c3ef1d5224ac1bd87e706d6009c2438263028212b497a84b3039a10cc496844b08760a840948dc91c6e273c51188790b8617dc5288a7d03f2073c0e9864f147a08fc5bd8bad07ee46ac888848f07860d3c3a4423f8d9e37345d88bed0e8a46aa0a0c3ef06d6098c3f38487004e3aa4495837b0d86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e8c3ce860b11fa421c00a41c7803a00440ba848f02ae0d3c915835323561c440478017128a25943a289152b8e2c7c26183f702be1a9c02fc05f004f009c16e415f8cb630d461d96b91d55055e77982fb00ee13e200ec48f002202d4178801c816b51240f0401d922e0b6405a874923560bac008848f0d0248ac0e3812302ae057c00e8012838f0b6405a89650e9229748d5822f05d6023c0e3838f029a066409941c78cb6004424786812456102c01093a7117e01cc9f287f31316148c16881c70a96153c265414d90f200440a685e72ac9053600880172aa61b3c02f8845103902d632d808f016a46ac0a6812f0492004a0a6c08f016a46ac00881d517ea13c40a641d590f2040c00880171e5a0284609814d0d3a20c4416878d108a304445581d4829b040c00889331c1210cc0ea8d33116207a400940b58022123c340922b02061c440f8825f02660fdc00880171e5a2df42788d64811f123c0088017011e05348d5821f03c20bc4118874904be0f2c60c80b517f5087e247821f07960a948c08ef2854b196c247821f079609740a691ab188230dc0ba82a510da0a2c5b88c2f0fc20b9c4b2950e85cf1c4448a82db8022005c5f4837b21c10a96247821f029a46ac04780130e9217742e982a5085206e4115813110de0b6a152c14d23561d2460c808f0026174c2ee848f043e1c440088ec505b604c49bd8c3d17aa24542c7421f891e004435a8103029a46ac388848f0022027c4db82e7054a491cb1b84f900f2162c10f8011002e1d1448b8663024e30645c68f5316a65ad45f442a58022123c04f89b705ce0a9448b8468854b0534008809f020646ac38880790b160a94093821e854b040c388801116a60a9460c89a71ba604b43318f5306f50a963888745043f24545fd8dcd17d10536047848f029a086410f8ef306a610c210fc01109f201dc0dc87032221086632d88791882123c1e5825d24c622c445f82bb185d0536047848f00220784118814d07950786214821f0861053632d8011091e1a04915808f274e30bc43c8c3705b20bac1a98013116205340f0813307ee057c0ab8979003b17540e387e3003a34ca0f0c011091e1a04915812703c1053632d8c41187a1f64008848f0d0248ac3c6810304322a8c00b83f507f62e345a9813312f206645f4861510622b146cd8f5b0706176a047c48f0022027404d814d03e207a44db8123025e46ac4b0842b052a0084340922b011e0e3c8fb81e1285a1fcc9e582d10a465ea42a287aa83c3196c0f0408f8cb6023c0f0c9170815053624783cb029a46aca0b81ed1995053632d848f079609746208c3710f20534183827b10e22dc461787e12935053632d848f0796026c01081cd25ca06240f0856f11561f243e2925f00e630f45b882a509ca3b142148623065601f4bb689790b6216ac3c58f5302990a9632d8011002e31043f3848f078a0f341e5825d06d60a92272c7ab122e26a2152cbfb0c3612dc55184cf09c213945ea8be9122e0e2caf98635171a036c41182a48adf027401081cd091e0f141e5809b118e0a3c47291bd07f60abc04787ab098e3c82041c1230105029e41d80a710710b6e32d83c507960a3c92782b511fa25e2136c48f251e08ae32d89e112b1041e32d89e1285d03a61878a4e811f196c6208297119e2d4c1f88bfb1546004400b861b12ca306447588fb1ba61b2c36386c5011e195c72b8e450ee2041c27b877d185e35a4282856f0bf236345108a23144a0c6c1b389b3132e1e4413682db045601441c080e88efb22ac24e477b87ca4c023b3c65b12e11d8600880168667080c19943c18d8a0f02399c10319f10a5611782948dbf282c171415182a2345a023c2f52272011ca2545d58bc217543c546b59de613e403b81b91dd9071e0e384688d0308c44cd8e8e8cbf3a1c498844b1701196e48390790f0a41ca11bc2370741195604e809b12c1187e87a8a18879f1f041e784b52ed2111c05e4607ae6e2ef22f9d73b1885176e2b685690f8d16f6aa2883f10761bf42ed85548b272204bae456f854238320e2c44b07ca359449886df0dba213435082a1155611ec0e2454788820e0c2b7453d84e6088c0068d8888930a5c3f0840b2ac236a220ec4491b364d3408d43bf951a107408d84472699059e0938f7d0cda147c9f48f6b079621c40b383bf03263f1a298c13b151a040c04c40bf9a260e1405f800907a514a623987671e05005e00b8a028a1314f41a54017802e254a27ec3151f5a2662255c93d0cb112161c18386802f300448a892b002e277a0e2c1c50e420d2a0e2c1c51291110e3dd87bf0f1e142221ec5f320cd0d06242926a84832134221893083af0d0c0eb421f837200720e6c1ed25c904a648c837a802f254c4f68c09002e23fc4ff8b7f07ca189c6b2812918d904561f2806508923eb407183a312060e041c186350c66134c0d68367096a275c1b5823c810f220c480838107061f741d687b880d7076c32d4017980e005c508406388fa1b6a00bcc01010e28f44f688ff0ec630245438017022a2fb200bcc01010e301c0358b9911fe018c1ef8b45002e245c1b18b7e822b27e41204087a0da301a035cc0720da301c508847913da30241ed88ff0c4e1d8c54380a31296336c689821f089a01ac3268e6111e604540e68341140d01ae4f68c0911fe189c1ed8c071422) (ReplayFast.packedGroup 6 0x4cc4528011029a36c489c80271932097c9e480472356183c8084027804e257400f819d1849009e32d8133029a44e44528db1031a25744b280110c722c4c3fb8f0b069a144c35e84c92632286c4ac80f91dc61694013875f03ce0adc15a89190bfe1a4c0768e90833b259409988a5029a36c40539139031a007c00881550ff24344808828d1a6610cc0b9caeb126505560aa87ca82bf004400b964d19a22ecc3bc8b80829b25744b2801f002230940a68aeb2c9d0536008891906f63404079413392ca210c4ae8011002e04cc4ae801f184904ce49781290cbd011e02380bb9972004a05ac25f12aa3a6a039c3fd1139019e40580530d164902019c65b272605cc5d2401f92ca229442b88390aca004400b8945119e02d400f803312ba019c09d8915122e130c1bd80bb00e6256205dc01106f625142618017091e053c30b8985017623ec3524067914a215c4ae801f00ce20e206fc1c90acd019e2b28011002e251448a891709860dec03380738e221a92033c01106f6005c4ac814f0c2e469442e4033914a00440198067122a245c487895906f611ac8d34067914a215c41c801f02761594467895d122a004400b894506f6130c03388fb1e6218c401680ba8067229442b88390aca1c4448780de803f229442b88390aca00cc4ae801f00be01cc1a889590e22037e48a80678022005c1bd80670d4a1854b294073914a215c019883900be01cc008825f1ada256406f84c900261eac0f787ed2441037e452895910ae00cc41c805f0bae457c093866c80bf32646d882f50026097c02f401f90ae22944ae88390066004400f89592e56037c2478493084e10840098215122a16042eb85770cda1c142b3932d0391037e452801f12b211ac4ae8011122a245c1bd91a6803f215c452895d107200cc00880170e221d6412f875712aa085417a81b705d20d3c06f8801122a23f438285a5122e161c03e8463003e067c0e440dfa5c223f4401814d01be2d4c59f81331a01053632d83910816245407983c306f61dd442040dfac02037c099c6c91439037e6e9945c816b196c4ae8c41002224544329366811f0e4ca1b40739002004433f80730b4a173c98c84c921f21eac48b8ab680e719fc47e834706320ddc02985610ac61454264405f8b02175c330866c8067215c3e9401d802a309432d801500be246c008848f003a01cc06f80b505b21a049158033298208ac04783fb029a0e3c099819912f1053691583fb27e239d44c5408f8cb621e4205814d02464e9a02fc65b0022123c00e807301be1a0491580150066530448c83f5184a308c02f892e80e700742478011013e26dc1a7922b00e6023c1fb83a51315023e00a8c25002a00cca6094c880e7196c008801d091e027c4db835323564cdc019c01d002a00444b2803312320dec03988b323561c444d3812702bd01ce247801101be1a0491583f7074a34cc4c581e904be1ea400940338022005401989650076005a019c0151849007600a848f0022005c1e5801d10e20a2c7798175011e259445591ab0e2200cc48c8072806700441bd803305b5023e32d801d091e0f2c141801500225304186808f235621e4bd7892f299a531c48c8804811f007424783cb051621c404741878cb625e2047d4170e92097c3b2822a803b196c24783cb04ba00540088017011e08c413d843103c207b419291ab12ca21e400e8c22811f061c00a848f078a0f2c779828f011e0fd4192822b12ea08620c3c65b002a123c1e283cb0022027c04d88f710da0d5c1a791ab085210c41d281b908163b8c48d819d01de061c4d389652299061e0088dcf0cea1d1429291bf0e161514325415f82d2503a0abc65b18450536a3b8829183d037e77981571359023e4b2848f078a0fd400a8011002e01ce612803b810a197a013d79f11f90076a3b8c8b0f7630bc01d8c10802b009c888848f002a0f2c1a782951d1e3b146998175078a0f340478011002e251448a891700e625940e38bff0506493c1fd87ab099e0074261868f104a207cb0986310cbe299c3c681ab17b101ce48b8915004e4444247801507960d3c16c808f00e605341154073804e123c00a83cb22220d3c0398013117e08aa039c48f002a0f2c141802722223a3c1a782fb00f6004448a89171a66023c4a2809d14360734039858b2356130c3e484cd099e057c02f9552804f123c00a83cb004e08c41a784251de5009e0138187122e5ea2013c187091e10c40dc8433002a0f141e5825d011e009c436828307ea0c94234822b002621e42f085df0cda07540fd865b0c8e037c0f88c33185614cc5fb41f19d561f944d08c2883ab004449988cd1d56179a0afc65b03a9009e0c38433011e004448b8915004e057a0eac6490c622f9a039c32500e632620c3c187011d071e14788ab02621fb48d585dd282e4d620c3c965086624540088bff1265007612f8667235619b42a088b11a8900562478011002a266c21440158cb60074247801102ae027c1a9834f068e46ac91580150856061c4b289a7025a245c33181271dc6102c2c58803099a13843d19760830f196c008848f003a055c1a98015085610cc8d587110206023c4a289790e8a245426189330cae061a013c933004e233200ac011091e00740ab835323560d1c04f808f002e58dc27c80790b16071c4d38663122a13345ff84cf09c2)) (q (ReplayFast.packedGroup 6 0x1bac00b44258dd2005a210c583002d102e3a68016880f161400b44058afa005a201c0210a3e156a1fcc8cf011d086e015821a834b1b140d243f38052180a1e4c6cf124d0e9e6758678874b00ac48441158d9e1522030c06102290e4e21b875c871f0f8c27342a7854e05ca15dc2bb02e50dee556815686f3185451a43518fd628fa1a7c3f319e5042e014860480030004085416587ee0592088c8bd02210d3649c8378868f00ac41141eb805a202205ac757016904d609a81ea85a71fdc169405b8056016a13cc09b04f10cae3f88402826b1ffc09a42c38fe20b0a158c67b05610c964058578852319dc148430d91564c1a17dc98503c10b562968292808b007c02242cbac5217ca15ecc5302650ab6263853e853f190c8e5401187ca0042038c0530ffe0a7a008cf2b056e0f341f88b3b05aa2df405482bd055a0b2c5bc8053002258a417d96f700e2379c5c442fb8ffe33e414f977b0a05004616a801112520adc5be82bd01520f3486f865685970b545be82bd05950b5679582b707e22cec0a7934e85972e0415b83cd0c9a02a41658b850c9a3cac15b83cd05aa1ccc32b42d59e560adc1e68929002258a437f894c859719347318103079235a423589291a621e2215ec64d01523cac15b825d05065bdc15e8b790fbe1404b4942bd9e560adc14196f707e22cec32680a900e22e2415e8de72c510af60088017056e3cac1f88b3b00a62e041e680a102060f1424b907b0d122dec3628dc3057a355a156c2b707ca0fc459d8123079a4fe41e483e5056e12344bd42678d82005a0b8c7df0a0242cc80c889711320b52038d09700e103be24683c480e30bac0da801f2c5201c4345867f0d122e040b88b7c80e306d400f9629056e03bc5bb807112f611cc00b87111a1636e45be83df170105c64a18b7a81df06d400f962905d63cac029880b056e0f340778b8107f22df4156879b128636cc6988b7b10f2129c3b78073074e005a077c1b5003e58a415b8f2b101615e402983cd05d205c43048ed704ce2df481893030a1e1774077846b1a160ae6b3f801680e306d400882b71e56202c2bc8053079a25ec3888f7d015205c43048ed72062158c28785d7057201c494284f2853f0a0c14f82cb14da399a178c267056e0bac00880170e9246ac5bb903d1b2103be15b83cd1e3641d40b780ef0d21099e13381b507e22cec15b83cd1066125c09183c484cf21e415b8f2b07e22cec0da82e916fa58a44a589491c3247f4235871116ee005cbc490310b062e0c3fe8591246a1a5a0dac3f116763cac15b81b504ce0ba61ef803d04fe0ba20dac1b5002e2e045c382eb2dee0adc1788e7f2c510bc600e815e84cf06d417894db12ca48220dacb8705d65bdc00881b504ce58a2178cb7d05d60adc00b91fd171e0074b2691fd171e259431d426797124bac00241b5970e0fc459d96f71e560adc1e680112c52536c1788b7d05f606d42998b78836b099c0298ed70c121a2c92085630e7a175c2ef930329861ae43c581b500fa13a45c142fb96fa59d45c042f1824e46b41fc8b790fbe3a846da42eb971a0f940b942e9824e0fec1e342e78fb21eea16ec65b08910b6e32d853085a3196c80a42b78cb62a4215ac65b06190a9632d893e8133196c04c40458cb601120aec65b02b903fe32d80fe84a3196c128428f8cb62b8a146c65b2bf9099e32d82668493196cb3842318cb65ae2117c65b29a1087e32d94f88433196c58742158cb6496a0fdc65b081507c632d8b6e83cf196c60b41e18cb62a7a0ecc65b12ed075632d8c34839b196c20341c78cb610120dcc65b174906ae32d8c3a833f196c4b9419d8cb6246a0b9c65b1881053632d8bf88283196c34c41398cb62f9a099c65b171504a632d8b5081f3196c61640f18cb6205a047c65b1895009e12295e6803f233c00f896512ba009c0788011184a2a3c1bd8819011e2f7a062c6a50d56076406240f192ba259400f891901f101ce5c686c91701017e80286a6808f14140398e6c804f04a448c88a5026605344ae8965008e009c62c851a808f00441bd8c990d7a004c4ac91d90e2205d402382da804f22944b28133029a04a4013962f00222574382875712b232646d8883b1072029c210857700be01f410a80f1039104a64ae8965003e03e60658c2481bf2dd46738b9a81970044a638172816b145433f8664808f37cc05a4027914a011c065928f12ba259407c94c50196004400b88a5003e25944ae8027008e256438880df01f204a42ae8dd32d0504a6b278c2481f3004400b801f12ca257407c81290d923092094cc191766001c5c040f992ca2574008812881bf196cab995291e461b246288bb302722e6a065c047026652c2023c65b004e007c452825f12b2011c065801303de037c8c6881281bf229402381330022037c98c807b0b4a1d2a06fc8a5026620e2065c65b004e04cc00f88a50a2a175c2e88813107a23f418c898c808f229412f8959008e053435e8133114a20e452585cf1319011e32d88a504be2564013813312ba259400f801111ea204c0238db10196008ca06837b12ad032e12f8959012e1262023c65b1026097c4ac846b002246343328097020619fc338821500260dec38285e30b0204b4b1b80cb0932037c0238c2f16e205045d340478b0215dc02340df8cb616042bb8c41008f24cc21980de804f) (ReplayFast.packedGroup 6 0x5ca204c07b00ee148a201c1e10e4e24cc22783bb9282068c10443b78a3e13321d4c2f312d61b0c869817287331fb44bf435d884e112403e433b8f260cea1adc35b26d50c6618c83710df90d6e1ad85f3010a06e40f089170f8604ca1adc0d912ca0bca19dc79502150cce4b582f2863b469409c4307827208c44e842f385e617cc3b081e726d6339c9b342cf84ce13cc2d482ce857b004c27a8969057907f620181fd1a5504ae141812a83db0c1c779851f03d207b433642f3928a055c487819e85e30cec36f42c9875e450a15ec0fd08610a9e424884704c10a2e5558d130695029604d8295014909be48982b684db059c0939591034d08be882848b051607ec1e142038d3e252a0fec1a7115e4b320d5c09902062a3207bd3cb1a5a1fe4141889f025e03dc27a93e10259069e264840b00250616099822f07c2472c0f8416197ee2fd44228bfa817701cc48980730176245c0428c2482930a9c5a94111922e021206cc1d5108a06aa05dc84300e61d844a288b5107602ec14582c9092a415417a82f327da0f2c38889a712be13dc48c81030812130c040843b0cb224cc3678bd8810302045fd40bb8176007c48981868177210c45a883b031a007c3b0895f283a1d240838013235611ac2eb8581258e4c6c6b687d512320c7414183bb075203b448b80f3184a10ec45d815716720c2201dc03b06b901ce01d8b8100e625945c440b9810a458a054d52b020d01ce01d8b8112be01cc0118b83119e1d845c692eb116a24540a78b7b285e1c442b34073970600ec5c0876112be044202fc74506b6326498b8012807700ec5c1404d8b7e186c2858a151386017c08b403b804600ec5bc87ad0ec224545bd861527321b14318804d0eda01cc0a48b7d1c8a405c84085bf015101ce3b0802300762de43f8891516f61b140268dd3167601cc30a863124464e640d38b750a2e2e1c7bd832901721a9a039c14b00a606145be404d80762de401187630fe204cc00881a70e221e6c28c81490fa22dd412e83b50206186201dc76102c21d8c011804d171222ac03987110f3625745c6815f0076326498b87ed017501ce0268b8900e61d840b0876314de1dbc1029097171a22a497d803a80e71d8c0398760809b05845c38133034e008c3d68a6f0ec21f942fa826d1ee2377c6a680d90d8a07f4102826f1092080c150806910fe264450484db009a3b02137c97d10fe00e2136c1330fca17d453787190e2a1c4c13697191eaa229c2c9898f063e283c1378707042601342b485a30a761344286426f8d8e152a136c7151d3e2e34488826c84072124423820308b60a841db426d8bea04cc3f28a6f16f6185436289050ee6206c22d416180460584388849082c31d8c00f818717121d840b08dde834f1d8c0d39097030d02a636293990ec62df405490770192482c28580e513722852109c5f506665c620d3c95d0ec2084c5bd86c50ec6007c5c38901171a3a1c680815f1096213400e81a716e9084e3b1801f0ec225745c68915007501ce4ae807282c31b14b8540c58b2e07f43b5876906961a944f4864480472e0c01180c512ca05820dac78d14e250f20b0c95d02be2e32062cb850046007c5c3813314de1d84206895d171a06d400a816116ea212c4268965170201cc499844f1282047c15089c5018a240c24f823f04de0ec423b84a506961c543b740c586523d6c1c485db0189069e367861517024e648a483290c62028c1f941618ec204465c6892f171a1b3c97d4023970a04cc5378b89057a008c0888b8d05e22ddc0b08b87002a4bac3c6860d034e2dd4497844f089a166417088290b263a0c109416185e22ddc0888b8d004615245c0813317120af45c28a6f0ec220641368b7524ee3a0c48a8b7b02c2274405182fd16fa10cc1308745142e0e640a789591066286c25b8367022a14da1ccc14f1cf109b61788b7702222e340118b89057a29bc136883324ee4bec24788190ec2185436789d101460bf421982611a6639e450b817503261a9c35584b70a550bc60888b8d0ec210ec48a89d116f504462a48398804715245c0895f171a008c388920917122e14443888510f215245c0813312b211ac088826d05922ddcb2682f1250e458a088c8790e2225642358b8d14de1d8415b891516f61b3c0bc892f06962354abd4023a41221e42a48b810ec2153c2ad8b7d0e8a19dc4ac895f171a159c5bd89950cca33b401186bd02224aba2b3c6cf0c2a38c22add20910f21d842ad88430032359c97d455b8ec2186c41c8565122a2dec4878b8d0d9e1a922a7cb8510f215245c08b790ec2153c5be861b1ad1153e3a2814f12b1152e36587c086670ccc3b945498ec6243c0c340b9817207aa2a2c0910c210a163fb82848a7f0a2414240b78b8245cc05b86da8a6723742cd88e08a630a440094355a27a0d542ae4397841e11243c541a58e260692043c7db010d031648180c485970b2c1cb40a79b62029a002c84500090d36ba5834c81eb0fdc07a435b8e860d6a292c0772f29148e34d870c8a1f1a6c2c545038d36161a00bc6bf002d13e635b801689e71aec00b44f1ab9e005a07ec0fd002d063e0c7801689d315fc00b44e78df2005a0c5c18b002d06460c88016832f065c00b44e18dee005a264c751002d129e3a0801689331cf400b44978e76005a224c6ef002d10de3768016884f))) (q (q (ReplayFast.packedGroup 6 0x3b2c489857f196a0e2c1bd8b8312924e1c04380610e225e141ef84472e7103e645c88b701f2004c2f481fb025e35d22acc03f08e603cc08d9065007e11ac23c817510f2220c1bdcf1b173a3074078851f0a42244c09680f90bd2156a0bac15d08f211ec239847d08d624440ba8555176a0dec5e543bd890a00d21bdc559103224ac765870117e245948fe808d148613ac60e837b077a14044808dc9217e21544898d97170513ae45c88b7042a13aa2b3c71b002515665ce8bf123fa160a2aac91117bd0856253801282eb11ac43c88831112251c26589e9042a2e745da846b0b062f2c30a8f1b071605d441c90d101e105d640c8c75191e10ac0ba8095277e1ab210acbd9175a2e545f085831d622a7427b8103042a0f1201fc90f007e252a29dc43709d618b42be44eb917222dc0b9c013032e13ca01fc11b10f200fc0e48173082e15e424b8437176a13cc0ba8ddb158507261f783f107b62d9c5a482e9173905ce83284cb1222046c5ef803f1796220c60e8a8f0c9a222c4448879039203c428f852109d62ed40b9838b08720c240fc82e9169113ae547894d0e22059c5a4853b0aaa0bd417b8013091a286a0e4c4cb151e1934445888910f22e740e48bb502e602fc1c5856683932a3c316857f0716244c5c1921700c2364c15041738ec6232201fc911023641945ef888310f2057401f8bf11a16160c5da8f030e2203c4868817281e330747ce87d5050603c201fc889039200fc2658a8f176a2f2c5f88b9d070a3c0c1ed8559268900fe27583db007d13ae42f8b96807f161401f41c990f22fc45ce8d0b0c5a10dc2be84910e22117c27581c916911616398891e892331d424845838c5a15f425384990b03004c17a848b1a7115fe24b857c8393083c0e4457d886e05cc202840726f201f41168191077115e60e58417092e10dc0e084f30a3a10140c8801318ea574403e40e981d2226a2b3c43903f115668b88653217e1fba254c729039e3732095c7f3127215441ac812a8237243c08d81568383125c0b9411b823607020a3c4d30909046e4878c27122641944888bdf02362f2c0ae838b170632d46e2872b0ab1046e488906512262f7c2b3892b1796125c43e815d0c9a1d8c5c1905f158a37148e283e500c22a3c2a58d490ab209843d781df07be33bc4d58fc11692238408d80e10952051a2bbc37d124a0ca47bd8d93027d15666e291c503be21f42ac456f8696036c1d04567921e2444489815702ba2e0c6138a8f183e2f2c5f88c2117be33dc82f885f0d1a15663ee8061158a02f22a5cc1f184e30842a58b9c8a67175ca15448587021212237c46f21b108061108201001e0e841b58a45027a2374299885489bf101c26f44bf827607ea005c00b097e15622adc3cb050607ea2a7c405002e143628681970ea5143e5be872712f501c61fd807089d312340fa41ff91de1fa20fcc4ad095e07e40ff43b7876e143c04e85d91c3504de60d81371a922e6a1d4c4e90751152e23c91c48a930fc45a4454187de2dca036c1df00d914ee2199379095a12bc2c681ff83fe1f02292c7190695148e23a89fc89bf137c7c3451d884213e228bc405107d14360c8850b1e1e03f2285c40710710eb617a88bd107509c674182710f1e0e1a138ce830f761ee413883ac89b719ec0674247848e09f4b77435b8cf600f41ad893489a356e400984a709f1133621085250815132e44589ea893f485475b89eb129110ee45b843a8923124441c44959072292c248c40500f9033e01e80ce88ef1a34730834a839306441dc81c901d6101c00b446991825d2a231c053100e17f43458ebb1e3e3ab222dc7f30a421e9221dc4211071107e0aa8abf06ba13e2205c35d07db10841d4c49909f10d6e33d85068667101427c42f38322005a168cdc5053b1c44715947a81b32e9c00e8bbe80f701ec0ab80d926d107567a58a9c82e710dc27c40f9901a5ccc1e2407b85e6055c48a813912ca01ec2f982d105e625ac0ea8173066603e2045c08b0f1a17242e28db51a2e20c488c8223087611cc13983ed053a12b2199c84b109a1e340f082c9014638644a5894901161714193c941083e05460a88830852b3864303422d81fa13ca03dc07b10860bcc1ad833302ae1fb4193809b052a08b40b9809d26ce155420143278c86472c96680130c021ddc47e407b82ae1fb41ad88430f5624541d48399064e01ec20543a98666055c4218173122e04cc3f687ab06b60bcc04e8e4708b6507498385f305120ea222dc33302ae245c099822d02e60d6c22d87c9000e181c246842b03d20f2a22dc333115617cc42181570fda1eac04e8e47122e04cc0b9835b1b7a0ea61d48403800e181a1d4c09b0666055c48a8139045a05cc1d4835b1da212340f684f908060532116c33302ae1fb40b983a906b60bcc4218915027208b448b87ab08c63b8c00e85f3064e026c246845b08d236f40f68ef3029a100c0cb4469898e0ab43e484ed07961504265445b8fda472c098979f055a23f2193c7ed0c8604c49668b3321d108b60ab835b064e116c32191cb260e245c116445b86b60ccc0ab832701360a5448b845a88071b3c201445b813a118c234828f1055102e3f68643239604c49668b3329ce14749d543218026190c82a409f813e027445687ed26f604c449c88fd0a3a0ddc19087ab122a3562201c1d50806) (ReplayFast.packedGroup 6 0x16dc1d843538012108ca4288591296253443c87110a1636c411684e709290b6600689130846002442c8819119e1eb4451883b05b20b6c2228e4b00225be41a98aab0d523ae419b8b9124a62dd21a9cbb3199a2e0216dc009084621644518839080a142c28691391b6212549bc842b1a2a139c116411b8f66046c5ce41ab973e2edc1ed83851dee1c8c1a940bf97ba2e545f0847907b62eb47b38ef71566354c33e8eb50b9a02fc18d81aa806f1b5c01b42d58c2a1a9404c856d090a2722117c6c50e2e187c20b89c70133185404c41ab840a27c405b418197021e6c96c414190f2261a004c90f02ae002461340998c66060487040098012003404c89491222105c7818c0f17be307c362861511260e7c319400980120264b3b4009801a02642148555183e5aac1d58a8f08462444781894d1292068c5558bb508d621e4449830b12260d2c4e08b83001219340a0826d169100265c18011061627041a5920b07562a3c5f881ab0f423f8409d84f70dea1274004852f16ce08ec20d40c19fc200d40608116835735441d581ab16fa05045a141ab9fc241dc08184f7078a12740fd4141877e374a04cc00d01321c5c6074099813251dc21b84290e461c84388800d1222244c0088bdf2a9e307c9978c1d1706252c936846b011a0c3c18f89e5143e264c0a08c8b05aa1f849a7805116925b3cbbe414187561ee4a4d84f70a7a0dec3364099886e10a43888423001a244460f89130022050470c894b176a11e404c8b9c82832f7c5c187230e421c743888947112a0b6c5a4814103561d3ca67414197060f545478b9d242e364c1e98009083502660b38099045e04bc32180131fd614840a08664886f10a438e8bf0885300346074423801a0762199c4e106650f56b87972087a35e143e09615088e284a0d5c16703562d221cfd0e1073e286217dc2fb14dd0f0e3eb8d35056900364b5800c871b0dfc21a90c31af50dee09382dc864b0c9451543798c2a1b44b8f4359879a1dec7958cf902460a7a1a9d1530d510cc60cb84a709e509d621a838c801b243c0064273892e0f7a137cbe1170a358c5a5426ba69e122c51540e381c62532089c37d240a169c3c88387022612aa005c6150e4e379c83b868d10be25343ee800a821304242b5872523ae1ab408983d0821311d40848522844b0df47d68329124a362c2bb8d930226211c2b483790d9a45cc416872507aa0cc446f41c191023fdc2438109863e0e84507811309821962043c3e307c204a417481f0801b055c00680870212244c0bac77b05d23caa084c26f001b003461340f9892e199201fc4970ccd0036006803f010e308407c95811296346c43c81c1183903e62228ef91a361c445da8b9d183a09ac6b8400d984e00340438109007e05d44888c210c9a14b49c384170fba0c7c4c98a0f01f208945ef8c1d2b5a346c221846b04ba244c1e183cb1706040c0938b4903f6038414b917c844b2e746fd8c1c81f30034043803f122608940e088791bc203e20e0c51920aa0702112c087122600fcb558b83173a1c4423c842282eb19dc3eb808f0a3213720a1c207161504262bf886702e903ee3eb8d2f011d02de2598aff095d021e0438c2680d701ac25484b2810f055c04393f5010e00fc4888bdf17e256b460e86131842222c4448bb52b0221e4296876310be3c0c265831b061e273450a80b7056a235c0848b9d07b60e1401a84c10cb245c44628143096502de04689e5183a2a3c05b8439284a2d9c0848b9d07b645c43f740b7983a184c16080b711c638dcac98109173a0e1408d8905044e09d2043c157001a20644958c2101f615544898a8f17e22e0c1f291fd010e023c60e8e6d23c2184c34687dd06960c7c24289051f5a1e4440883a10a5e3f042d084fc8423089413940fb98421034006803f0a5a220c444888b0aaa2fc460e8613010e1c9c83b84171a16002e187800b01f5070601e8c6a801b003443b8c2681c70e3470c400d984e00fc071864d0a5a1d8c4888913038251dc0478cf504222f7c5c18c21183e2a3c6a4894912960d4c3ee8c1d08fa0a5c3dd82870db60c7c4d286151eb600342424211807e038c0e0840d1842307c67a808f28ee307446d89491a3625b424089e710522b1488c87ba838314b43b181c1056a08446108c1f06a721f442391c50fba564c23e88e119de260a108c2b51842307c43e95aa8383146433b8c6b102a1ffc3a3803d0a0e19a41089637025a0d4c8aa843081c72fc4613891312221d8c01f81c100f62e0c1f28bdf0a5a308403d8c1f19ee212442391e10d1a1f74bc2834b063645bc7d680e313b228841d183810bee445c11e41c18382055c6138bf119ea023ca3b8d3d1842237460f8c1d1706164c8f091c50f721eec1f2854709462a520e0c157184e2fc46108c1f17be33dc5c183e50d1a47842a591c50fba0c7c235899303820ad4ad541c18a5a0a5c0388b491aea01440709052807f243c01f815682eb10dc0e0857f092e13cc28e840708ba0bbc0cb801301fa10a41ac95a2810f10dc043403f921e00fa08dc3db1c9d00fe01f8c26810f13ac316853b0922129c24c845f0322443c009403f921e00fc239906502361564079846b08fa11ec23c81750aaa52145e58ecb0afe244c0ae837b01f22a3c60e81c917060184043838b270e289c13087c10696111c1d2839a86f7)) (q (ReplayFast.packedGroup 6 0x240538b83033a309461094c701d224c210ac479053103a6004819f001230942128843010a03a408dc00701e503a6451843b0a1644e46d882150459029e0048b83014e309461380e919ce303a074c009184a531c610819d023619bc074890c823730845f8872704ca1944b5540e98ff2141c4518f952a5638849e4803d25d2199a073c61b0e4e47f468780b1034603a2053c0091706309461380a729910336032823b06ca365c1d184b50706081c9a080e680db186c199806d1a15029e0048c21184a2a3c3d68843010a206405387d702ee452c06686090556046c2d08d648557171c5b3830304760ddc6bc91391769046e0ad891c819b00245f887270c36309460786c90235029e0048c21184a0214451881910862d9c547819d000e2ed4053815b107620e4a638d650d421b0c36486d308d6303c48e8b0b04760d9406683d905560e8c845864b028a1a12104c4170d3e3f6c1044345836206cc1d1434384c21f7420b831a86670ccc34f91fc819b18243fb80cc867b228c30487f70ae90cce30d8d0b23fa02c48da834301d10c4e230844286131b0c3678497212a0be2112cdb51b52450c19f8440834306840ad84531d9a125c499850d0449076e398894d03b6398a182c1911d9a1432057c3eb00de02bc63f9125120a134c1c08383090a0d9c1628451074e24c217cc4970cee18243c5950509e50b6e1598b9485b3228c3fc952b1c420d6a16ac0b10c9d0a9e3468736854b0bec454419d80120672146c4f90517101c1164275892e31aa132c009184a021463642338d1a095206ec61518fe1b4436686af14aa0c4c06e413f8cee04fa117c3eb21c9006e00d8b948453069c0b942258d8613ca0b9c51d02e5084e3ff8d2e8383358c59e41a58ffe0e4a09fc3ff0a61046618f834b070e0a843668fc082132dec3098b7c8193185476740a185420b84291834b13ba0ec4132823c81330e041bf8901196e151c18f85390f7a278ca128210809b0df430e86c52d6a32d430a8f7b065224141d08387034a26f44e4811923d243fc0648098806f08cc13a8810801f0b044cc84471d85003630a832906fa3dec4828cb506f200343f281c1044a11b4084400d86fa3dec65a83790c2a003c1b3800d054e08ca007c37d0c2a036c7e0839d0d9a111c09f4009921e0022006c38706ce0c7c15391668013055c004800d122600440268555014201cc4ae8761196a0de46078c1d0c3a1b147e086150c62308404785ed001e08a41098819006d003e3c787910742003c09e8a092112203c26c42138ec25ad45a486c50c2a0eac4a289051e7e0e545da96fb091e14e49a78308806f185460786c50c620de45f882130e26352c8408f3f006e1bc43524229811e308430a86c50c6230741bc8cb5183e1154a3b8f3f1eb6320c16a9089072a29c41e8404d81420eac00680090ec224443d682290aaa303c30e804d0a862fc2114c9450a86130a050c913001a0024488822f003e0044039876105f602845ef8615181e485c5ce8c21183a1b1430e85ed047e3f04113c31f01f7169c461890481431d84050861517bd028645a801f00e61d844a280a117bd031636285ed0c621c4c7229161210200dc35940a180221eb4050837905f620646079217173a3084362861d120a3f0431885ed04ea031407d80fe818b12f484487c1101e0f3c47081eb018a089c1148475068909d675c8820845f00243b08911128a244c039800d045e0a2c2aa864d04e90a2e2619477242e2412117c0090ec208bc2aa864d12260034039827592ba004417d92170c2a303c60f8b9d18421b149cc96b50c3a3dec19485ed1f820e1c1d0831f137a41a451b422f8f5a244c006800900e61d844a2891109862f7c050c0a104272fc40d28c0e814324141be8b9b01422e5a0d5d15f2846008428140c98e2a149200dcbe116be525c00d91ec81431874026c6c50c6218cc3898e4501424ac4064908107ae013205fc6c50716084a006c95f00135ba40048911001a108c05f890f181e20644678db917be1b1438b86150e3e06aa0f3c9c1023106ae117857a82371c7c2bd40bf921e002421180bf0236079c0d586071e0617ca0f3c0bf001a079c2f984230012046c0d5860708e6244c0998fd302521c4415281271efa19b433f81ab0c0e17cc239827512423f9c133427583560b64303411b817e17cc124894d017e06e4489813306fa0adc12485f3001a079c0048423119e1c44152872304ea0a2c08d8607051a10d420c84ad1c320cf4182886b11a5046e42c850d26f2546c08d428b8846002442c800d11460b6c8a5883b1072181c97090230ff2441471088fd06ea0be213ac711066502fe6138423001202fc13a81ab08e603ca13ac423001202fc0d5881904ea0d4c4898bb50cfa0a2c4f3838d17050d4e1a98423001202fc0d5800d122600441bd8b85176e038e21a80e286f706ac16c80f284eb0d4c05f800d084600240d58bb3129a3864489801104ea2e021a9c423001202fc0d5800d12222f745d682d917c220644a687210e4649b404689ef071a56ba16cc6512b2d06ae42c850d035613842a741ab8e364de4215842f091a0bbc009807d0842139c179411b866613cc273807c817f309c00488190846233c006891112260b641a98445017e00446078e4b05f65be45558d13035622641a58bb513ce046c1c6890516ea) (ReplayFast.packedGroup 6 0x520c2668013094e05ca1ecc71b0026129c106812309d105ce6b286c302e5019e3048066879f215c2668305092e13cc133844906ba101c24a82ef0ea6512444740e381c60c460ce8423171d038e07181d182660f6430340e3886e10a40cf81d1213207142d7826501c50746b2681d114de2dec5c28b7716fa04242398415126219f492882d483a31d8c003964d176e29dc5d78bad11e60f3c7fa89310dc61cdc18a8311015a0d8c0e8926d0d2910de214819f119e10dcb26843914de2dec5c28b7708e6105468089310dc210f69289143123910e6467819f0852046c21bc497213207142d780e906fe10d414b8d6305e20f7c0eb442d8fc21f7c5ae4429922a0f5a211c0071781106e53788a916f510664a090b904c100860cb865500420b3a178c39f05e1103e367861518fe22a2204c1c5000e2eb21f5c6cf1ad622a21eecb8729d219ca1ecc00726d501ee03d8c6c87af00940ab43d586620c141f6856687a71a7c76a831a80130024204414980120522054c00901510206004808082c300240b042eb80120baa1e8c00925690076004801c802b002400a422b801208aa083c009020d0f3e00496668787002430b43bf80125b021dac00908590e9e00488f8873f0024478439580121162165c00905950e4e0049546871b00242584387801252ba15dc00905750e160048ee286f70024a3a437780123ca21a2c0092f5d0d0e004956e867f0024a83431380120f72180c00906010bc6004946285a30024b3d429d8012538a13cc009298109c600495dc84cb0024abe412180120482131c009154508e6004876683cb002461b419f8012067a0efc009174d061e004818683af00245a941c580122fa20d4c009187906860048c2e833b0024622419980122f5206ac00917f5032e004870e8073002443a4025801200e45478c25170630740128c21011e466c06a876106da056c16282e50542274c0658763298e31b410e819917e2186c7368485120a0e6c07d805b269a0dac0e88a408333002401c8c1d184a00946108b8323362a3c04780d50ec20db40ad82a118da531c10e80cb000e2ed40ce866f19da1d140cc866502062e7490b84f7076a49543dc826900b5032e0048c25019603560048c25170600e460e80251842001c5da919b011e2a3c0ce8627184e56b40028949183e1c4406a8c0f25421f7463686c3109e03c402f83e702e613cc2038263068a03f4ac9823504f103560048d1b184a25240ef919b151e38bc6d98ebf087a5e14162922d067e283c189402580123094012801f010a5322012cb83004a099202fc42509f10096004881900be2fc40128763184a309c4678039183a2e0c547819d0c4e01966b28c6d0b42001c3398ff510be49b41a5831b13d227dc4fd89cd10a6019458583150dca081c06a863e80bf2e0c1328009184a2e0c0038bb51aca309c63685a110861b0c40c819d004a19bca6388cf151e068448e82b3062a2e741d183ff00be034c3a9959d0c95060e0d48271128e0ec2012c009184a2e0c6078ce700123094a638c0f184e233c01c8b83151e060ca3d8bf1038a35944988e291b66075c36e85291472210c48e831510f22ed45ce8b0b074636c428583052d9e034c0124183981e309c1328009184a001c6b28bb50d8628e40c18b9c83af00246138c25183a38bc75f8a8f265e307c0b480851292252c11c90a30e46075cbc24047920a32fc0238484834b069c0d1c42104cd060e11483050e3503fe24b96eb09f103c6513919104c1017e33783ff081e53bc0094039801200e43b08c2500be303c36492a080bf0024612803900e603fca63818300123094a6388b5003e01cc3d6819d000e24c45da884324f2030c02f913921a2041c80880f108d609745ce92170761060e004801f184230945b38007176a24c4a12884308d644e408340ff8072099403940c380121ffc06184930151029e00480a681b3002480895c504ba0a0c0838183174d029e4828f3f06fa036201ccc27014e233c5c1819d06860d6c0f282d100722a3c60781a30fae03fc1c9829d17e236cc43c88d11c520f0c497919b173a1b74150849e8347303c003919b1d7e2ed48b481a3179617d43cb838518d900e600488cf2982303c67b80391b662f2c0d28bf085a30b440ce8343084a0d6c5c1800706ed0b46004819d0c4e2e0c053834306b61d8c54788cf19ee0b4407f827517e2307ca6084251b8a47148b287110e62560420684f90aca209c416879523360bc2168c009119e530449788db0b32466c4b194cc83cb0d6c1a180a7119e2e0c0ce825114d6466c0f282d116ce303c5da8ebf22d2068c5e585f51ea20e1449786dd06f65e121c2c843109e0e120d1cc0f09be0a740d1894d2e8e11ac07e842b086624cc49886dd10860e16bc281cb06650b4600481e5014e233c0ce94c1183e0b446b7437b8bea1c8ca8c41e586b606741a180a717061d8c21281e5119e29ac1bbcbb5066245d419941e5801209448cd88cf033a189ca6094cd02d22a3c229890b19ee236a0cac28303ca1cfc0ca85808687029c5c1938706b6056c8cd836d151e0d0a1b6c84f21710d6e0048c2486a70cc4199c43b0d050bce17d867285572e6c23c86a0853f055417941e5832e04bc264848d03ca07d214cc331053d03a60048bbf2afa0dfc21a8e191e06494c154833710d627c46c9836c814f)))) (q (q (q (ReplayFast.packedGroup 6 0x29fc5af844b12661b4c9368417019a03c20a8c9151002182419284d50a2a004c0a8815515260684b4086a082ab05541cf914303c905568d2813e82a3215c9cf413f94fe0b6a096ca83081e2f6208fca9317c20fac5f9411b82724dac8bd8128822f3e3c86540f99fea141428440e99002182442b875311fa0a440db801281c707045ca409f834203541b08198806b0084467803514de2e3c84c8b8516ee11cc68084150da601be21e9162806b01bc010803504c606842d7826506fe0ddc0be90f50cfa3c0c351817f044d022e06a82651a1501d610f819c80df108c0ce40358042001c1eb8915006316bc3db8bac8043067c1eb80350fda00c409985f3011601bc0718075029a04a42538af703720124010408b83a200c61eb80350fda067c018806f01c601d4253819701160cc413386c3084a11248689511068624cc43787ab0866047a045c197094e02741eb86090662109c224835d10de099c0458055067a0b0c2c4408b8fda0dd412785c71c8e1eaa03ac0e30fda190c03a808b08920d74437809f0236004a045c0750c86045c03787ed093203a203ac6430fda182403a835d057e0dc41ba979f03c6151203ac6090116015416180748117022c9af8499075209f411640e380de1fb448a80e3094e065c07c833104ce1124868951110de1eac180811f9f2a029207cc20d032e129c04e87ed0c121a2c19583970f1621bc213835d2236123407c85c70b12099a071c7ed0c86038c04f8013022e11241ae886f02370dc43c188fc822f190c3f6801300de03a414f87ed10de0d240e9409f80de1fb4300849901d211241ae886f057e027c07cc323063103a60aa84f881c71824345832b00eb078c03a408ba20a004a037c7ed092e32e403781fd00ea065c19882cf0892228c42b849480eb1fb42a282bc80df1fb448a8cb9092e09d48828013032e0cc4133844906ba5444437977680630c4401a819f0ec6233c0188a6f21322ddc037964d08e601d43138931082a593c92885a107cd01d62398b7d213229bc5bd88f31262105403a9251123901d684c824116fa29bc5bd810911e61a3471380b10c9e0fa47cb406fa1322ddc1eb87ed0ec6193401f8b3b00de0e640e5964d087e11cc2568337119101be5bb8e4b16ea11fc8a98a3a806300d43d6819f07ae233c037811b04c603542d7826501d210d47818e1910be0dfc92984af06be21ac24186a9139a01d40eb80311c7e43ec11b40758ec604ec48a82071f5a0712037c19f006a0f5c3f6803f0236075c2d7843506fe358c031c9150389014622282f2807f19ec26e8043007d00d60cf83d701c600d49b581e1026617cc3e181b900f6012642b8305099a520c147801322360d74198403581c610a40cf876307ae00d46188beb033a2a9c5c7844b00922ff4261882f1aca24c436186e300a230e43c6884d023e25047ad9205137e276c51883810706121428290770cb2077408b873506c632fc3f0823c80a3210c4678819099a1344a41891d080a101c009830324a2129c03e846b11b208b2024c19f092e06745c7844b154e1d8c6b286c309e60c1461c878d00920f7c1848b5517ae03842a980ae80932e3c5d482cb06fa18ac7ad403581c610a40cf803514de2dec84c8b8500922df40848e27016249b43278303089a0d74498884d24a22e1c1ea88ee809300d45c2842916f6038c0cf83d7079e4c145c3878d092e193484c8a6f0ec6028c936894b1292361c23588ef08fa0f7c36d82dd0b8a172441388311a2e047c11189a2806b10a40cf8051009200d454981a118522f845f9844b11e624c4426868d075e19ca01ac06304c6071406a81e51fea1e34902803507020e0c936885f044a110404687e11a2e279410840638ec6233c031844b1aa201bc6368d6524da0aa415985a100ea22348518e7d04ae047c4a082c905c20b943f089e3137627d44e9808b040e0cd203acbf5123a04b434680ad02761a52031c763119e29fc5ec8be3089631b46b290a31fea49b442f85a1011a0f9c4fa81b1035a0e7419a838107061f84112404980a210a40cf849700922a4c0d08c2917c2112c0318bcd1aca24c415986e3023e2e7c1ef8b4b04de051c6a3406383422a4c1598d6506122e7a024c64d00a210a40cf876300ea071414e81e50f1a01240cc87df12921ee427f926d00c6450a024c19f07ae19dc40084971b0e450c0ef846b212a0b7401f81d705f204fc8658103045e0d7413f837300920a6a03ac19f00a2038c206842907ae233c03a84970c9a1d8c07c83df00de299c6b28c6d24da19cc36186e109f21594096878d111a428c1938e7c825b2d3448e831506c503e603794ab089631b493682a919d6232436d83dd128e17142e4878d214605444a040758c9a1d8c52c9497089601d45e187df12921bcc93682a90db501d624b8677129611e45ca909507fe03e401f82f9052214441ae812d049659ca028c0e3033e0f5c42b84cd2906004c02881a11aca1b0c1984051833e0f5c42b80e3099a520c00981cb079e0c142148763119e05cc13181c501aa0e4c7fa926d06160c3c18d8a2d144a263c0288199077e1f7c03a879f217e17ec29a84d30fea00040ef83d903ad01460cf83d710ae1334a418013060a200402882f107b212341389657099e1392028c52d038a1d8c14b806700a2075c1a182711fde1674373417390ae) (ReplayFast.packedGroup 6 0x3cc003808a807b10245bd403184121062001c3d70012067c48a803d008600c402a81fb01de000c03282fb0492015c9b5406587ae067c0048021122a00f40218055006207ec3a387ed1a5603bc0018c6b0136233c533806d00ce21e43e6825d0a9a0194421886f091210cc49881df072a453a036c19d081e2faa033c94b073e103c09f40658fda153426287ab09da0e1424440578be61f3c094405587ae067c0048021122a00f402187ed0e8e31ac02b803100ca07342e58a6700aa210c42b886f10d2082c036887911ce019c16b87a7076d01b60c488730f9a4ba4068825d03ea034c23582cb25fe483435081de80ab015c03281cd0b96026c02a88791146019c28f809703d9019e974819301a2034c08081bd059637840fa4065891a154202ac7ed197221cc710819325d2034408081c300f2140c27687ab10720292018c3d7033e00240108915007a010c3f6874718d601d4033803100ca34ac0fd806d00aa210c0ac9099038a5b5c0eb406da60e21e4b7c812f078d015603281fb04ba0da40368e4b00aa000a036c12f05120f14a97810100f201dc27682530f55019e099811b0c0d019603a806510f25be44a7894a80cb1f3469a825d088a392c1d8862880ab0e34071404381361fb465c84da807b0f5c3f68cb90c86004c1cc870919be13d47ea88730f9a44141a4896904ba01640e3803d0086011c43780950861011e3f688fd055a1392021c0031c96010c42180f30236456c0e28f7503ad010e725800307ae1fb447e82ad0f5603cc11a811b029259344ad403d8fda21cc33d804302de199c075886f03a5002601083d700124dac099891506390026010819f0ec6233c004803d00ca019c0238d650d9e047c02a8bea80cf2e3c5c28b7906c22df2032c09f0339011e467806518622a9c5fe8bd70896186c3ef8501126624c436986d5196e35a43948067063e0d2c046831b054229344a082a3008d019e22581b507fa0a8c48e4065919e112c0328a9317e62f346b289310daa039c036894080cb189c3b188cf00ab112c6b2893100aa1b4c36a900f21ea49b45138a2f1402288413080650bf60c545858bc50746051412140558896056c6b28c6d19d6105c9368a270da627340a18260807b0024010819f07ae14b448a803d171e42645c28b7b16fa1b3c39388f31a16371c83b847b08fa03e201ec915007a1a1c0ce403d922a00f413181a101aa07143938d0b1fea02044a4847b08fa14143d883bd063d00f648a8173234a24543b188cf17b229fc8fe888d00c900d640086090d16019c26a805307f6177c2d6930300fa083c231400980420f5c004819d01e22e3a004c021001210a401a8a6f21322e145bc8b7b0d9e0e2c499844d036100d6214802102fe10a40048055039600d4010819f07ae00f41318199038a18541c5837921ea49b4513831f139a27c41308447013a075c33d80b707fe0bc204ed125028e435a01ec763007a469409f80cd097e03ba01ec09b013a0f5c467880302a2299c207813f025e123463683c50796210c13d82af0c8235143d5400980420f5c48a800902fe2e12004c19f07ae2454400860900aa00d4010803d21320024092816b05e100260e2861504c619dc0e5800907fe075c0ef8c7f06fa1b446b189050b4e111c3c890f524da046201ec19f07ae2454400860900aa00d401088cf007a0554092800302d707ec077415596f618543678a6f0cee00241ff8b3b16ea157c3188933125e361c2cf844d123900f60cf83d7122a015401a8021089600f409281fb01de274451440ef825e03ba092c747024a3482004c6770e8e083409280530f1600242d6967d02d5015602a819d171e00841eb80f1922a1a1a02ac02100aa05545379099170a2de4936842916f627441c5844d01e1055601083d7032e060c02a8021033e1d8c1eb815504c60664865926d082e289c4e68915038a0e2c1bc8261088e0d9411d84b51e2a081a0aac42d0ec6233c0aa815b21ea2454533840f16be03345e183c3089649b420b84110da64d341a584fb0ae506c693680f0830700841eb8183032f24540bf418380aa193401a8021033e0f5c0cb826303321f7c87a926d082e289c18f89cd13e226fc05b81d703060eac48a841d038a18541c5912504c2134c22384851ac5060e20b90f504c60e7c0ef9039129a0df408285a7030502de14b8763119e04ec1358915073e077c0e280b706fa3eb410341978ec6233c0a8842921ea299c2078b4117860f0c1c7844b18da49b43ef86d3063603c45008a21015a0c542fd83a3028a3b020a8c3d7119e04ec1358915054a04fa02ac035081a00841eb891500aa29bc84c8b8516f61b3c30a8933125e1134227926d21ea105c074c0f10696167c2ca89c70d6101560cf867707ae24544008609006a00840a8817f01d207ec02a85610a2a1444009819705e20f5c48a91a51451065e4ce899e81d303a414b89150a5a00f40e281d703ca1854070878d18fe2414366838107060df431a926d21ea105c0f589a50972345a01ed1a50c12200448a867714fe056c6b28c6d24da289c36186d3108625041308be316164e7c0fb803d0f1505461eb8915004205440bfc1a102e746945f0415187ae067c0108151006a05cc86582f10fc2049c1b7801309160f2c12e8357251e0dea0b9c3d7033e00840a88155827624543b191a5019b)) (q (ReplayFast.packedGroup 6 0xd4c5ee400787ca022c8cd844b126631b42d08ceb000e0c4401e82a7175d022e001844b07ca24cc63685a119d630fc5f28bf712861a3435082a90dc61cdc23d808a8083025c3b0801508960f940128003000e31b46758843012659b40798041007607ec077833318722f8c2939517169a008c7b28553179e2404057409387ca112c0018ceb000e24cc04b8761004a30fc5f28bbb05a21a84020802304e611ac5b68bd103f62d3c1e280e102064eca046c1071b6214cc35e40418ec200540018195025500ee0b3826d0916069a011c01500c6009200cc761047100560448761004600549b5831d122a055c00ac03b056e022401187610136010413181a1038a077c30a837d047e005406a8cb70766044c18f4015811200ec15b80250082068400181a90fb21d8404d81c50c2a008c056801903be0df47ad85a7120a024c21a85af075a023400a838b0d9a066463f867703ae02d4067401580820224011800300760adc01281a10352026c0e281df06fa1d8430a8f5b0b4e241404984350b5e111c3c88fad0fb2098c4cc810b058a35044ed823d2a963724235801481271e441be87d904c647ac049839d01b60e84100813d0599010604d808900461d840bf80890046112c04d803b056e1d8405287d906da24cc36786d514fe2e548cd8c6d24aa5a341be8041016e169c1a3826911d902de02d821a813321ec422978d2dce3a0c171404793a204e201dc03b26d602240118761008e0c72041c003251e08aa023d39b00770224011876100060f94012809b0076098c0d081a9038a1f6430a80ad1032006405b80d5196e0de404c8433086a111c2d7848f075a08ac73c88791066020c0e58271008e204204cc003007606a4044802303421d8404d81c5016e0de406a8cb70fb2185405683e5004a006440c82630756251405e85af091e0eb411588791066072c408800f12025bec04c40bd8112008c3b0861507ca0dfc79f817d08de169c1ce87910add02de044803b000606a40d087d900461d8404d81c50c2a02b41f280250032061c3a280b7086610d42d7848f235610ac88893b7106606240f482ef106e223c333866d00fa131c3c3877f0b7102de0448003007606a40d087d900461d8404d81c50c2a02b40c3874507ca009405b85af091e46ac00a883322ba04bc12e82e70f7e240427b8d630cd219ec0eb40b78006022401d81a903421f6401187610136071430a80ad030e206413183e506fe3cfc6bd817d0b4e358c1ce81d701b60ba408b8200815b0684044802300060ed41c382bb0f6a029a01dc09b0112008c3b080ad02e6000c0448761004602744a284c308960f943ec836d12661b2436786d517b229fc8cd8c6d2cda0a8413082c50082273c50b8e6d090a24141cd80fb00b64d3401d836b148102b6044802301361d840bf80a50112008c225809b07ca1d843ec836d12661b24367800917ba29fc8cd8c6d091e00743a2804112b220cc8ae812f04ba33543df40a58112008c04d8761013f000c04ed1a517c9026e0448023012f0f9404ac9150049023600181868083010410e81ad0541022e056831506360d8c92b4089800608e2043c00317ee466c5f78a831d7e1f74555804c80ff125c15c407b8e2208b203ccc6b0a321d1c233407794fa2caa036c52b0791019e33d845b09b5018e7ea963500c50196743892f0d9e2f72031c5190fe236f42f2866c80af466c75f804da2d20d2c85782a080934e1c1b680bc808f167c4cc402b85de0d72014c0290056349a01dc61b01121ca40bd905c806b08f46a0402186620fb40094015876a3a1400c83ad04bd00460ec800380060adc00887ad002a04cc0c283e107c621e4455864303e2086409485f30eaa123414a401580060adc1ac8011802a259400182b7002a007c00e803b0022100c1754015802a00840a6813326d6067c00182b7006a245403d813903c24dac467800707d60124303403582ae0086001877b008e2e3c00a8b7d170a067c3b18003056e0eac467813b1e560fbc026803516f214043ef81db00421cbc9368258809b2e0c023c3e5000500860ed8170802b000c15b819f002a021c0994015833e000c0ba82b68013274401e400380062594001803b003e1d841eb802111560c34098825d09ee002400a80d51c8a412200ac76102be005406f837d076211ac4ac87111d5e339c5f7400987ae000c010803b0ec20024023904903ae5ad4031404787ae1fb400188ab197204c43b0815f0cbe07cc35e884309ea004c48a84690692011a004c021000600ec00f876100120794824854303be10a40e2939901b60132004c13b000600ec00f8761119e00242148d65054a010e3648bdc8043000c01d801f0ec20f5c010800300761d84214844b13a2339c5ee402183ca06843c680a70c2a018a004c01d02bd000e010842900ce10a40108065001210a4001802100ee010c02b86cf00da3594209407781aa0e7c68540578276233c1528043827e2dea004c4290006002401083d70086015c036807703f6019c685846b03a901de06487ed1a6a01d6141925f1cb60f2c27b807e80db032406a8b7d16862f643678c7e80af00242148003004204ec02b8067833a1a1c5c74065860e4daa02bc7ad07ae233c02b80d523fa050475840578836112c0968c6d02b633ac39383bb01cd015632193b08087000c18880210a1e) (ReplayFast.packedGroup 6 0x2e48b800080130d6c0038c1d184e2ed4547958117be346c68084150dc201ba003c9190001000e1c8800180024dac118803d0be61d84023891502ae000600a800300022e2400382b71e561dec038874f16f22df43f2800b1705001e0008073171e000c5c4909914de2e0c48a8b7b000e2df408490a701461f7416a400780020054001807317062e2400387e516f21f9c5ab8b8f27f63f544778e1e800f00045c189150002001c5be8003171201cc5c787dd213229bc5bd81090146429c16a40078002000c5c4800716ae0dac0398b8f0fba4264537864d001a23bc20a92f51a2625342598a7d001100360018001171201cc5c787dd213229bc04a8b7b0146003420b89d1089a0122006c0030002001c5ab800d002a2e241b58073171e008c5bc814f00762cec0fd956106a100360008073171e000c5c4909912f610fcb2689472849001e0018001171201cc5c787dd002a2e0c84c8a6f000e2df442f91650696002c4778b75030207fc4a5894d02f2188443c8ff10e222dec5bb8625048e017c37d828a8017000c0008b8900e62e3c8b2909914de005449c8879129649dc48a8b7b05fa0eba003c0150002000c0398b830fe62e245c787dd213229bc326800711de252c20a92f51a26253443c974b069a38849e481cb0013013402486da800f00040398b8f002a24e40438860800300543d6800307ca009400381a9012e071400880d500161f5c3f387e521960664004819d0ec2000409a81df0152474c00681e48013001c00181a900161f9c8658097038a0f9400880d50726009400481df006a4812004c01500520022005c007012e07141f28003002203540d4800b03be0df490291d31f5a003c8b28479118a348c707832d0069003e1f28007012e0714001801101aa002c0ef837d1f5a474c1c981a904c600543d6819d0ec200340078036806b474c00a87ad22ca1f7470791dd063d002e0038097038a0f94001801101aa0e4c0d48025002a1eb4005819d0ec20de4062800121960dac0358035010616ba01ac43506fe11bc6bd84b51ac6081c4e689cf06363fdc1d240018ec203541c980030352005449c925f14b600a445a84f703ae16bc0f280a70102196421a846f0f261e54392800080170eac0038097038a0f94001801101aa0e4c0d48263004a00543d6885f22ca1f74004831f06160d2c4df89e313a600a4865836b04ee002c030804b006a0a8416085f11c6d00d642f8447047612d488980c1040d002e00a83e5004a001c04b8011072603540e28003001200a40d487dd10be459418f8a05132610340cc800b009e1fc409d83131a0607ec361859d0a7e136425b807b210100a603a89388023001c04b81c5000606a41f28025002a00440ce876100521f9c3f290cb0332052c03c81d72d6a4122014c007012e0714008819d0ec2185401481df06fa000c0d4826307ca24147d6805103320e2c01a8d9704c201043c9832906760d9c6a0805710fe17ac88b405784c2028408784708083098c1508a49052e000c0d480150f5a26648b383451c6e170c4504035800e00440ce8761012e0714028819907160f9401481df06fa3eb430a890504c60094865804100ae111c16289db00b60794194833b0069016e00a8469000622d406c824719324f2202bc01507ca00940038011033a432c2348761012e0714001805103320e2c01481df06fa3eb430a89050352098c8f590d700b6075c03390490d8a17b405f4041800e077c1be83e5002a1eb42d783d1024210d4020405187ca001c04b81c50052077c1be8fad002206743b08615120a005413180250fe2146405994290fa2075c1d381e504ba31fc1108793165e1b3406e8105068d0046001800703520f940128015128a01443f2819900f20042028c0070052077c23c837d002a025c0e280030352098c1f280251f5a364c396894b1c1e21e4265825d1faa0a843ea819909ae17c47f64029800e000c0d4801500ae014401440578fce1f9486593fb033101461d58007012e071400181a904c60f9401280150f5a1f74004808721960dac0289387082e185418d834b063e263c4f1827706f2015c22382a107161b3463f804e80af0f940018051000e025c0e2841703521f749c3831b075600540128009010e432c1b587ad063e278c13b8379139a12d403181990782591a028c007000606a400a83e5004a002404390cb06d6025c0e28023033200ec0eb81fb01c24ecc554835080830ce46bd40298a860672004c015000616bc19f89891c31001e001809700520104003844b07ca009400a893318da59b442180890ec21b3c0048be3116a063489c808c80830274140402980a2015c04b800708960f9400a87ad000624cc02086c3027e31b48ea8029042a210c045955480af025c003800317ca2e8c02b837d187e46bc152876081170d4c1554057928a001c1f2800315364d243504051928a0144003c015000e025c02b808b0d0e020e247801d116a020a045c44b000e025c004405780ae010400340879272497c72d855080af025c04f80068083112c1f289330daa466c67582a90fba012201ec003128a08e2003c09700821d842258015000624cc3618c6d1086001c01e81d906a6540201ec761000e0f94001808b2cda466c225893318da16844218ceb0d86005415487dd00ae00f439b868d010e0d4c0b0403d97c6))) (q (q (ReplayFast.packedGroup 6 0x309c0028c1e8007002c001835a801f359c5ef40038032000c0038d6700162f7a001c00b000e00640078bdf0d9e185413c88190276008c4278851151e000c4994019801e0062013c761108609e403f82ef009a16f2001c13b0c6606bc03482c5143e26d408a80028003009c000400380060392026c4570001012e1fa8000801f002c007896506b60004007801f0ec22464021c08500c900fe05184171ace274418b86150d9e18dc004840d08f65a0487a80e8801f002c007403786ba005a007c35b184e001c01b800f0086067c467803f001201640bb8c510ec6233c00486c3002e02144988a8f03662f7c37080570f5a2d9c5ce8bcb2d56307c22684791a920b1403482a104c2344c44a8a0f144a1a7c2fd847714fa07747c484ef0965010e0cf88cf0086000400383f705620142021c00f033e09cc0038c27004b003400480250d860f54042804d126100960128008801f067c01b88cf0276010c00780070096233c030855700c61b3c5ca863d17b101860008c51027601443268b67183a2e749cb8417068243d423c914f160e0c2c1c481e6801f010c0cf88cf0012001c007805182760142007c00107ee44f47b5812701de003a021c19f006e010c613800700ae155c0308063925e05a4421833c80c3003400486c3002e02144988bdf173a2fc460f844d0b0a08ca02fcba1172e016e346885f04a9015e004805700b324cc0b4843300570c14015801680af0024361954f002f005c00040438012001c0cf80370086309c02ac00900aa0096499816908660c1438d802480ab322c54780090d860f54042893117be1b84029d477183a307c22682870591005e18280168087010c000402b805610ba021c7f70085013e5ef804f010a260409b404f801200d401c404380aa1234271403786b6010c01b404b954e22a45f5404380022464467803f82762a3c027403786b6067c0218037184e00040048049010a24640258293007e24c4227844d001a05a45ef86e104c2014cb558c1f173a2fc43988613236a0f4a029cb93178a2f3c730868d07a5012e00080090092021448c804b12622a3c01f804d97be307c5e58bf110be113430991b504a900fe3fc803e80970024024948f0cf605a436180fe80930004b17830506ba005e00b8021080a259a01bc001033e24642008053101600dc345860909aa09342b184c706ba11940238f0509f1011e24b84f880870004004819f04e60594021804728de00042008862808f0004b17830508160f6201ac001060a00d201cc009060a3bfc217910f085611ac68a84a11296099c0f788790071010e00084010fae054c14940418002091439c403b80120c1438d8eff004900e62038835008e125201ac2f7077248cc42d8516804b0024182842b08d612344a680130e22068a004c001122e0d6c000800912320092004c2390002245c00480430096111432e819f00723144019804d000e00dc1f88057129a1c4401d8034807300040048c510066013416c8040806f00043fc96f5006e3b3401c404785fe0002021c001122e000400483cd0096011c3ad819f1672001c024813b0a82016c02c8057006a228c02185ef0156083409180f5078e031c76682890a1603b2021c4990842010a02dc001079a1fdc34581e300aa14fc2f7820d024611ac0b680ed0a26387c3e540478002012c00483cd00b62ce47b58355113e394c0938cfb008d016e07b800080af233c028c00d009f22a45ef404b8002012c48b800907b62e72026c3db03bd012e0258001122e00241f78b668097012c00089170a920022025c0010096001c14b819f119e04ec0b2800b05263074613926d17be2fc45e5868d0ec6217c197404b8002245c0cf81c9001101261f790ca8087099c27c81bb1e190026000891706b6000448b8008807b184c16a4009806a0024a9486cf002b001c5ef40118d9e010a004c019007a013c00480150022228c41c883b21a201242a687d480930024451804f002220e48688405107610ec024832101e6012c253804c809f03cc7cf8009009203cc24b88a3087620e441d84050096013671a84f28097142c025807d2ba20bb427880128097142c0c595a3031d01263b0819e808f00042ae913d05120244076952e802b00244518761002219443fc8045093600540cf8ef90e22107a01dc8a30ff2107a00ac7f911461f2c43991051c424f240d392e909e2199c0fa80d109e6058c3c082168023002c0038015008e021401d876100225334497838d0d9e29fc024404780761d840088009008e0054003800d2a521b3c0cd4049975a19ac5f240158006002401d87610176001c8b18014808f22d43b085190a86084c7f181bf030e15343a2883b285e16ac0d5403b8472004601e8001001200ec008833d0083245c01a403b807600f642182c680730004304868b122e1004029824d0ac616d401c403b8002245c01d8034806f000430487f70d16100402984d5286a0b4c289803701da047201dc0110c1200243fb85c706ea228c41d8fab21e500de3218937002500d604295ee8053000414183f505090046000819f0ec2007c008811100c900460cf801f0ec2245400840098002002448b835a8013000448b8007001200963b095290d9e2f7a011ca9b11522f9200acd6717590046042892f0d9202e45d9400f86de0242004c001122e0022006cd5114fd) (ReplayFast.packedGroup 5 0x8e40028085000e24c454781690366000436986cf089a2fac5f1820904c100060008005000e2f7c6138085126211345478c1f00b62fc2000c005010a000c0008007151e05a449880190ec62f7c37081b3002a113413082a11446233c13a8c2716922d9c60f8bcb1f4618bc9d9834f039e12941014019800a001c00c4015800a02140008007126205a40d986c3151e0024a368bdf002a309c00b8025089a017c60f8bf11a92225401e40178ff2125c023833129b2190c710822c802b00140018001000e05a40428931052e51b45ef86e1036614b413a80290066113402e8c27010a24c40b481b3151e1b8422682610006017c23c8d131692307c03b83d2800b20640038013000200244518a4b006e067a000c0050ec200040048017002a021400e892f0d9e001c00d4015802a001200bc00500231d8400f8085125e001c4b28010800b005c0028017010a0084003800e8043309c00080070042015402b4021802e006604288ca802f08e440c8007002600241828019002e00841ae401380262f7a010c04d2a35006661380070076013a000c009081a001c00087610032021400e8021299a24bc0d986cf0da629fc5f28be117c62e5422682e113de0262010c007000200643b089650085006600080158ec2206400a80138c2a1b3c004840d126618c4227844d005a14dc497859f00d20b9450f89cb233e12ec0364001800202140038931151e05a45ef86e100a6309a000c00700060004547801316922fc42a48bdf0c26389c01086cf0dc200645ce810d04b6475c0118931089a0b141308471005e141460e402380062d24613892d08f207e4610402197be389c3098a8f125e24cc61382c1062e343c1d7803d2182308200cc0090082012c36186d9051a303c38880211b9a122c13f8e6a8027001c00088190012233c5ef8019009200d4009802280332a3c06486cf13a2028c226863105be24ba009c0070012012401d8c26800320640038003001210345a48bdf151e004c00086cf0c2a14dc4e8892f210e157c06b844d184e167c03482e5007e0fcc50f89cb1a2615c2000c0130072001c5ef8009003224bc36186d90452303c17a849700020a3200ccb9d00062d240048c27004e11e4607946d129608145068c208027000c01c8a8f1692001c5ef8009009603bc94980130b760064367861513a224bc843855f062e309c2cf841704c226bc610401980964a4c077801300820064114819101fa1b0c28d892f0b66009c06540399032001c4678039151e2f7c028c6cf13a224bc18b908701460b7a01cc009000e0c1402480350032008e01c8c268033012c077871b034a004a002cc21183a)) (q (ReplayFast.packedGroup 3 0xcc5ef80191cb200146074013800600540038009002602145ef801907e205a449886c328da1b84371844d002e299c130801d184e017c23c894b183e006c5f8401d80120a6400a401b90be1a7a00cc0031691005600580148027004c00440158002023c1ad800717be00543b0801f0d9e05a200ac01500020d6c0038bdf07f20a4c0478003184e299c0cf8005010a05a46b389310d860be45f886130d1a02c460f844d04a900160018a67001220640288004802b000c2a4400180160002009c005033d0006000835a801f11ec7cb4005806e0134015400180021d840038005010a003a002c00700021d8440c80128003) (q (ReplayFast.packedGroup 2 0x9d4006844d17e2307c007803c800700240008c2704a205dc15a80150006452c0038bdf16720014a36947b12dd002600580170ec2004c000815d000e2f7c3678169002a030c00440178472004e0058011000e004c00b808502d224c436786d5089a29fc5f5803117c5005e0098003002a001c46780450ca2) (ReplayFast.packedGroup 1 0x2c0ab800b06b6002c0048001056a0044004800102ee00546138003010a001c5ef8981126205a460781b30d9e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2444596 : (runProg 6 (evenMask 217) (s2444596,get4 s2444596 0) p2444596).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2012 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h44 h50 h58 h59 h61 h122 h128 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u64 := (R u128 Z3264 128)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2444596 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2685,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z752,Z3632,Z752,Z752⟩,⟨Z1415,(R Z4133 u50 50),Z1415,Z1415⟩,Z2045⟩,⟨⟨(R u7 Z286 7),Z2810,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z931,Z3918,Z931,Z931⟩,Z1549,Z2259⟩,⟨⟨Z473,(R u57 Z2927 57),Z473,Z473⟩,⟨(R Z1056 u69 69),Z3985,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1754,Z2369⟩,⟨⟨(R Z601 u5 5),Z3320,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1225 57),Z4055,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1890,Z2474⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2707,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z802 1),Z3689,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1456,(R Z4149 u50 50),Z1456,Z1456⟩,(R u57 Z2081 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2832,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z964,Z3934,Z964,Z964⟩,(R Z1585 u96 96),Z2283⟩,⟨⟨Z504,(R u128 (R u122 Z3090 122) 128),Z504,Z504⟩,⟨(R u70 Z1095 70),Z4003,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1789,Z2390⟩,⟨⟨Z633,Z3378,Z633,Z633⟩,⟨(R (R Z1294 u58 58) u154 154),Z4072,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,(R u6 Z1925 6),Z2583⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z2752 u113 113) u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z871 u50 50),Z3811,(R Z871 u50 50),(R Z871 u50 50)⟩,⟨Z1488,Z4165,Z1488,Z1488⟩,(R u122 Z2159 122)⟩,⟨⟨(R u1 Z382 1),Z2850,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z989,Z3951,Z989,Z989⟩,(R u1 Z1656 1),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z532,(R u128 Z3200 128),Z532,Z532⟩,⟨(R u7 Z1129 7),Z4021,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1827,Z2412⟩,⟨⟨(R u70 Z674 70),Z3427,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1365,Z4089,Z1365,Z1365⟩,(R u7 Z1967 7),(R (R Z2620 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2785,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z900,Z3900,Z900,Z900⟩,(R Z1528 u96 96),Z2205⟩,⟨⟨Z437,(R (R Z2884 u64 64) u184 184),Z437,Z437⟩,⟨Z1022,Z3969,Z1022,Z1022⟩,Z1722,Z2346⟩,⟨⟨Z564,(R u128 Z3295 128),Z564,Z564⟩,⟨Z1170,Z4038,Z1170,Z1170⟩,Z1850,Z2434⟩,⟨⟨(R u71 Z714 71),Z3500,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u32 Z1386 32),Z4117,(R u32 Z1386 32),(R u32 Z1386 32)⟩,(R u71 Z2004 71),Z2656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2690,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z766,Z3641,Z766,Z766⟩,⟨(R Z1426 u96 96),Z4137,(R Z1426 u96 96),(R Z1426 u96 96)⟩,Z2054⟩,⟨⟨(R u7 Z296 7),Z2814,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z939,Z3922,Z939,Z939⟩,Z1560,Z2264⟩,⟨⟨Z480,(R u122 (R u121 Z2974 121) 122),Z480,Z480⟩,⟨(R u6 Z1065 6),Z3991,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1768,Z2378⟩,⟨⟨Z609,Z3325,Z609,Z609⟩,⟨(R u57 Z1232 57),Z4059,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1901 u69 69),(R u128 Z2480 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z2722 u61 61) u181 181),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u1 Z811 1),Z3742,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4153,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2122⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2836,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z976 u148 148),Z3938,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u32 Z1595 32),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z512,(R u128 Z3097 128),Z512,Z512⟩,⟨(R u70 Z1102 70),Z4007,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1797,Z2395⟩,⟨⟨(R u6 Z644 6),Z3385,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1316 u89 89),Z4076,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u70 Z1940 70),(R u122 Z2587 122)⟩⟩,⟨⟨⟨Z141,Z2757,Z141,Z141⟩,⟨Z876,Z3820,Z876,Z876⟩,(R u32 Z1493 32),(R u122 Z2163 122)⟩,⟨⟨(R Z391 u137 137),Z2856,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z995,Z3957,Z995,Z995⟩,(R u65 Z1673 65),Z2332⟩,⟨⟨(R (R Z551 u44 44) u140 140),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨(R u71 Z1142 71),(R Z4025 u50 50),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1831,Z2416⟩,⟨⟨Z682,Z3445,Z682,Z682⟩,⟨(R Z1373 u123 123),Z4105,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1976 7),Z2639⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2791,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z907,Z3904,Z907,Z907⟩,(R Z1533 u96 96),(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z446,(R u128 Z2890 128),Z446,Z446⟩,⟨Z1034,Z3973,Z1034,Z1034⟩,Z1731,Z2356⟩,⟨⟨Z574,(R u128 Z3302 128),Z574,Z574⟩,⟨(R u32 Z1178 32),Z4042,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1860,Z2444⟩,⟨⟨(R u71 Z723 71),Z3519,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1390,Z4121,Z1390,Z1390⟩,Z2016,Z2666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2695,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z786 u96 96),Z3647,(R Z786 u96 96),(R Z786 u96 96)⟩,⟨Z1433,Z4141,Z1433,Z1433⟩,Z2062⟩,⟨⟨(R u71 Z302 71),Z2819,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z948,(R Z3926 u50 50),Z948,Z948⟩,Z1575,Z2270⟩,⟨⟨Z487,(R u122 (R u121 Z2978 121) 122),Z487,Z487⟩,⟨(R u6 Z1073 6),Z3995,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1774,Z2382⟩,⟨⟨Z616,Z3352,Z616,Z616⟩,⟨Z1269,Z4063,Z1269,Z1269⟩,(R u6 Z1912 6),(R u57 Z2503 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z2726 u61 61) u181 181),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u65 Z830 65),Z3750,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4157,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R (R (R Z2138 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2840,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z980,Z3943,Z980,Z980⟩,(R (R (R u32 Z1611 32) u64 64) u160 160),Z2306⟩,⟨⟨Z521,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z521,Z521⟩,⟨(R u7 Z1113 7),Z4011,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1803,Z2401⟩,⟨⟨(R u6 Z651 6),Z3412,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1344 u59 59) u155 155),Z4081,(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩,(R u70 Z1947 70),Z2606⟩⟩,⟨⟨⟨Z164,Z2768,Z164,Z164⟩,⟨Z886,Z3854,Z886,Z886⟩,Z1499,Z2185⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z2860,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1000,Z3961,Z1000,Z1000⟩,Z1694,Z2336⟩,⟨⟨Z555,(R u128 Z3245 128),Z555,Z555⟩,⟨(R u71 Z1150 71),Z4029,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1837,Z2421⟩,⟨⟨(R u7 Z694 7),Z3471,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1377,Z4109,Z1377,Z1377⟩,(R u71 Z1991 71),(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2802,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z916,Z3908,Z916,Z916⟩,(R u32 Z1537 32),Z2251⟩,⟨⟨Z453,(R u128 Z2899 128),Z453,Z453⟩,⟨Z1041,Z3977,Z1041,Z1041⟩,Z1743,Z2360⟩,⟨⟨Z578,(R u128 (R Z3312 u96 96) 128),Z578,Z578⟩,⟨Z1193,Z4046,Z1193,Z1193⟩,(R Z1875 u5 5),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z730 71),Z3545,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u32 Z1394 32),(R Z4125 u50 50),(R u32 Z1394 32),(R u32 Z1394 32)⟩,Z2023,Z2676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2700,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z792,Z3663,Z792,Z792⟩,⟨(R (R Z1450 u61 61) u157 157),Z4145,(R (R Z1450 u61 61) u157 157),(R (R Z1450 u61 61) u157 157)⟩,(R u57 Z2074 57)⟩,⟨⟨(R u71 Z310 71),Z2824,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z952,Z3930,Z952,Z952⟩,(R Z1581 u96 96),Z2275⟩,⟨⟨Z496,(R u122 (R u121 Z2982 121) 122),Z496,Z496⟩,⟨(R u70 Z1086 70),Z3999,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1780,Z2386⟩,⟨⟨Z625,Z3372,Z625,Z625⟩,⟨Z1286,Z4068,Z1286,Z1286⟩,(R u6 Z1920 6),(R u122 Z2578 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z2747 u113 113) u125 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z850,Z3756,Z850,Z850⟩,⟨(R u32 Z1484 32),Z4161,(R u32 Z1484 32),(R u32 Z1484 32)⟩,(R (R (R Z2143 u44 44) u58 58) u170 170)⟩,⟨⟨(R u1 Z373 1),Z2845,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z984,Z3947,Z984,Z984⟩,(R u1 Z1644 1),(R Z2324 u105 105)⟩,⟨⟨Z526,(R u128 (R u122 Z3195 122) 128),Z526,Z526⟩,⟨(R u7 Z1122 7),Z4015,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R Z1823 u44 44) u164 164),Z2408⟩,⟨⟨(R u70 Z667 70),Z3420,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1348 u59 59) u155 155),Z4085,(R (R Z1348 u59 59) u155 155),(R (R Z1348 u59 59) u155 155)⟩,Z1952,(R (R Z2615 u59 59) u179 179)⟩⟩,⟨⟨⟨Z190,Z2781,Z190,Z190⟩,⟨Z896,Z3896,Z896,Z896⟩,Z1513,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨Z428,Z2872,Z428,Z428⟩,⟨Z1004,(R Z3965 u50 50),Z1004,Z1004⟩,(R Z1716 u50 50),Z2341⟩,⟨⟨Z560,(R (R Z3263 u123 123) u125 125),Z560,Z560⟩,⟨(R u71 Z1156 71),Z4033,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1846,Z2427⟩,⟨⟨(R u7 Z701 7),Z3489,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u32 Z1381 32),Z4113,(R u32 Z1381 32),(R u32 Z1381 32)⟩,(R u71 Z1999 71),Z2652⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2806,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z925,Z3912,Z925,Z925⟩,(R u32 Z1541 32),Z2255⟩,⟨⟨Z466,Z2904,Z466,Z466⟩,⟨(R Z1051 u69 69),Z3981,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1748,Z2365⟩,⟨⟨Z592,(R u128 (R Z3316 u96 96) 128),Z592,Z592⟩,⟨(R Z1213 u96 96),Z4051,(R Z1213 u96 96),(R Z1213 u96 96)⟩,Z1883,(R u128 Z2467 128)⟩,⟨⟨(R u32 Z745 32),Z3602,(R u32 Z745 32),(R u32 Z745 32)⟩,⟨Z1405,Z4129,Z1405,Z1405⟩,Z2034,Z2680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2686,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u32 Z755 32),Z3633,(R u32 Z755 32),(R u32 Z755 32)⟩,⟨Z1421,Z4134,Z1421,Z1421⟩,Z2048⟩,⟨⟨(R u7 Z287 7),Z2811,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z933,Z3919,Z933,Z933⟩,Z1550,Z2260⟩,⟨⟨Z474,(R u57 Z2928 57),Z474,Z474⟩,⟨Z1057,Z3986,Z1057,Z1057⟩,Z1757,Z2371⟩,⟨⟨(R Z602 u5 5),Z3321,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1226 57),(R Z4056 u50 50),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1892,(R u128 Z2475 128)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2712,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z804 1),Z3690,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1457,(R Z4150 u50 50),Z1457,Z1457⟩,(R u57 Z2083 57)⟩,⟨⟨Z315,Z2833,Z315,Z315⟩,⟨(R Z972 u148 148),Z3935,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u32 Z1589 32),Z2289⟩,⟨⟨Z506,(R u122 Z3092 122),Z506,Z506⟩,⟨(R u70 Z1097 70),Z4004,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1794,Z2392⟩,⟨⟨(R u6 Z635 6),Z3380,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1295 u58 58) u154 154),Z4073,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,(R Z1926 u166 166),(R u122 Z2584 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2753,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z872,Z3816,Z872,Z872⟩,⟨Z1490,Z4166,Z1490,Z1490⟩,(R u122 Z2160 122)⟩,⟨⟨(R u1 Z383 1),Z2853,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z992,Z3952,Z992,Z992⟩,(R u1 Z1659 1),Z2329⟩,⟨⟨Z535,(R u122 Z3201 122),Z535,Z535⟩,⟨(R u7 Z1130 7),Z4022,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1828,Z2413⟩,⟨⟨(R u70 Z676 70),Z3430,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4102,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u7 Z1968 7),Z2626⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2786,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z902,Z3901,Z902,Z902⟩,(R Z1529 u96 96),Z2214⟩,⟨⟨Z440,(R (R Z2885 u64 64) u184 184),Z440,Z440⟩,⟨(R Z1025 u5 5),Z3970,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1724,Z2348⟩,⟨⟨Z566,(R u128 Z3296 128),Z566,Z566⟩,⟨(R u32 Z1172 32),Z4039,(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z1851,Z2435⟩,⟨⟨(R u71 Z717 71),Z3501,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u32 Z1387 32),Z4118,(R u32 Z1387 32),(R u32 Z1387 32)⟩,Z2005,Z2657⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2692,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z769,Z3642,Z769,Z769⟩,⟨(R Z1427 u96 96),Z4138,(R Z1427 u96 96),(R Z1427 u96 96)⟩,Z2059⟩,⟨⟨(R u7 Z297 7),Z2815,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z942,Z3923,Z942,Z942⟩,Z1571,Z2267⟩,⟨⟨Z481,(R u122 (R u121 Z2975 121) 122),Z481,Z481⟩,⟨(R u6 Z1067 6),Z3992,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1769,Z2379⟩,⟨⟨Z610,Z3327,Z610,Z610⟩,⟨(R u57 Z1234 57),Z4060,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1902 u69 69),Z2483⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z2723 u181 181),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z814 u145 145),Z3743,(R Z814 u145 145),(R Z814 u145 145)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4154,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2124⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2837,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z977 u148 148),Z3940,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u32 Z1601 32),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z513,Z3158,Z513,Z513⟩,⟨(R u70 Z1103 70),Z4008,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1798,Z2396⟩,⟨⟨(R u6 Z647 6),Z3386,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1322,Z4078,Z1322,Z1322⟩,(R u70 Z1941 70),(R Z2590 u113 113)⟩⟩,⟨⟨⟨Z161,Z2761,Z161,Z161⟩,⟨Z878,Z3823,Z878,Z878⟩,(R u32 Z1494 32),(R Z2165 u105 105)⟩,⟨⟨(R u65 Z396 65),Z2857,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z996,Z3958,Z996,Z996⟩,(R u65 Z1679 65),Z2333⟩,⟨⟨(R (R Z552 u44 44) u140 140),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨(R u71 Z1144 71),Z4026,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1832,Z2418⟩,⟨⟨Z686,Z3446,Z686,Z686⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4106 u50 50),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u7 Z1977 7),(R (R Z2641 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2792,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z909,Z3905,Z909,Z909⟩,Z1534,(R Z2221 u123 123)⟩,⟨⟨Z448,(R u128 Z2893 128),Z448,Z448⟩,⟨Z1035,Z3974,Z1035,Z1035⟩,Z1733,Z2357⟩,⟨⟨Z575,(R u128 Z3304 128),Z575,Z575⟩,⟨(R u32 Z1181 32),Z4043,(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z1866,Z2450⟩,⟨⟨(R u71 Z726 71),Z3521,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1391,Z4122,Z1391,Z1391⟩,Z2017,Z2667⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2697,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z789 u96 96),Z3649,(R Z789 u96 96),(R Z789 u96 96)⟩,⟨Z1434,Z4142,Z1434,Z1434⟩,(R u57 Z2067 57)⟩,⟨⟨(R u71 Z303 71),Z2820,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z949,Z3927,Z949,Z949⟩,Z1576,Z2272⟩,⟨⟨Z490,(R u122 (R u121 Z2979 121) 122),Z490,Z490⟩,⟨(R u6 Z1074 6),Z3996,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1775,Z2383⟩,⟨⟨Z618,Z3353,Z618,Z618⟩,⟨Z1274,Z4065,Z1274,Z1274⟩,(R u6 Z1914 6),(R u57 Z2505 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2729,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z840 u89 89) u113 113),Z3752,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1481,Z4158,Z1481,Z1481⟩,(R (R (R Z2140 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2841,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z981,Z3944,Z981,Z981⟩,(R (R (R u32 Z1612 32) u64 64) u160 160),Z2311⟩,⟨⟨Z522,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z522,Z522⟩,⟨(R u7 Z1116 7),Z4012,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1806,Z2404⟩,⟨⟨(R u6 Z653 6),Z3413,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R Z1345 u59 59) u155 155),Z4082,(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩,(R u70 Z1949 70),Z2607⟩⟩,⟨⟨⟨Z187,(R Z2776 u50 50),Z187,Z187⟩,⟨Z892,Z3866,Z892,Z892⟩,Z1500,Z2188⟩,⟨⟨Z421,Z2862,Z421,Z421⟩,⟨Z1001,Z3962,Z1001,Z1001⟩,Z1695,Z2337⟩,⟨⟨Z556,(R u128 Z3246 128),Z556,Z556⟩,⟨(R u71 Z1152 71),Z4030,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1838,Z2422⟩,⟨⟨(R u7 Z695 7),Z3472,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1378,Z4110,Z1378,Z1378⟩,(R u71 Z1993 71),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2803,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z919,Z3909,Z919,Z919⟩,(R u32 Z1538 32),Z2252⟩,⟨⟨Z454,(R u128 Z2900 128),Z454,Z454⟩,⟨Z1043,Z3978,Z1043,Z1043⟩,Z1744,Z2361⟩,⟨⟨Z579,(R u128 (R Z3313 u96 96) 128),Z579,Z579⟩,⟨Z1196,Z4047,Z1196,Z1196⟩,(R Z1876 u5 5),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z732 71),Z3546,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1395,Z4126,Z1395,Z1395⟩,Z2025,Z2677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2701,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z795 1),Z3665,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R (R Z1451 u61 61) u157 157),Z4146,(R (R Z1451 u61 61) u157 157),(R (R Z1451 u61 61) u157 157)⟩,(R u57 Z2076 57)⟩,⟨⟨(R u71 Z311 71),Z2829,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z957,Z3931,Z957,Z957⟩,(R Z1582 u96 96),Z2276⟩,⟨⟨Z500,(R u122 Z2998 122),Z500,Z500⟩,⟨(R u70 Z1089 70),Z4000,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1783,Z2387⟩,⟨⟨(R Z627 u69 69),Z3373,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1291 u58 58) u154 154),Z4069,(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,(R u6 Z1921 6),Z2579⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z2748 u113 113) u125 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z856,Z3757,Z856,Z856⟩,⟨(R u32 Z1485 32),Z4162,(R u32 Z1485 32),(R u32 Z1485 32)⟩,(R u122 Z2155 122)⟩,⟨⟨(R u1 Z376 1),Z2846,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z986,Z3948,Z986,Z986⟩,(R u1 Z1647 1),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z527,(R u128 (R u122 Z3196 122) 128),Z527,Z527⟩,⟨(R u7 Z1124 7),Z4016,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1824 u44 44) u164 164),Z2409⟩,⟨⟨(R u70 Z668 70),Z3422,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1353,Z4086,Z1353,Z1353⟩,Z1958,(R (R Z2616 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2782,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z897,Z3897,Z897,Z897⟩,Z1514,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨Z431,(R (R Z2880 u64 64) u184 184),Z431,Z431⟩,⟨Z1005,(R Z3966 u50 50),Z1005,Z1005⟩,(R Z1718 u50 50),Z2342⟩,⟨⟨Z561,(R u128 Z3291 128),Z561,Z561⟩,⟨Z1158,Z4034,Z1158,Z1158⟩,Z1847,Z2430⟩,⟨⟨(R u7 Z703 7),Z3491,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u32 Z1382 32),Z4114,(R u32 Z1382 32),(R u32 Z1382 32)⟩,(R u71 Z2000 71),Z2653⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2807,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z926,Z3915,Z926,Z926⟩,(R u32 Z1543 32),Z2256⟩,⟨⟨Z468,(R u128 Z2905 128),Z468,Z468⟩,⟨(R Z1053 u69 69),Z3982,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1749,Z2366⟩,⟨⟨Z593,Z3317,Z593,Z593⟩,⟨(R Z1214 u96 96),Z4052,(R Z1214 u96 96),(R Z1214 u96 96)⟩,Z1884,(R u128 Z2469 128)⟩,⟨⟨Z746,Z3606,Z746,Z746⟩,⟨Z1409,Z4130,Z1409,Z1409⟩,Z2035,Z2681⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2687,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u32 Z758 32),Z3635,(R u32 Z758 32),(R u32 Z758 32)⟩,⟨(R Z1423 u96 96),Z4135,(R Z1423 u96 96),(R Z1423 u96 96)⟩,Z2049⟩,⟨⟨(R u7 Z293 7),Z2812,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z935,Z3920,Z935,Z935⟩,Z1552,Z2262⟩,⟨⟨Z477,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z477,Z477⟩,⟨(R u6 Z1060 6),Z3987,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1760,Z2376⟩,⟨⟨(R Z604 u5 5),Z3322,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R u57 Z1229 57),Z4057,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1895,(R u128 Z2477 128)⟩⟩,⟨⟨⟨Z35,Z2713,Z35,Z35⟩,⟨(R u1 Z806 1),Z3696,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1462,(R Z4151 u50 50),Z1462,Z1462⟩,Z2086⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2834,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z973 u148 148),Z3936,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u32 Z1590 32),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z507,(R u128 Z3095 128),Z507,Z507⟩,⟨(R u70 Z1099 70),Z4005,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1795,Z2393⟩,⟨⟨(R u6 Z638 6),Z3382,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u122 Z1308 122),Z4074,(R u122 Z1308 122),(R u122 Z1308 122)⟩,(R u70 Z1935 70),(R u122 Z2585 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2755,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z873,Z3817,Z873,Z873⟩,⟨Z1491,Z4167,Z1491,Z1491⟩,Z2161⟩,⟨⟨(R u1 Z385 1),Z2854,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z993,Z3955,Z993,Z993⟩,(R Z1661 u161 161),Z2330⟩,⟨⟨Z538,Z3211,Z538,Z538⟩,⟨(R Z1132 u151 151),Z4023,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1829,Z2414⟩,⟨⟨(R u70 Z677 70),Z3441,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4103,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u7 Z1973 7),Z2627⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2787,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z903,Z3902,Z903,Z903⟩,(R Z1530 u96 96),(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z442,(R u128 Z2887 128),Z442,Z442⟩,⟨(R Z1027 u5 5),Z3971,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1727,Z2351⟩,⟨⟨Z567,(R u128 Z3298 128),Z567,Z567⟩,⟨(R u32 Z1174 32),Z4040,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1852,Z2437⟩,⟨⟨(R u71 Z720 71),Z3505,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u32 Z1388 32),Z4119,(R u32 Z1388 32),(R u32 Z1388 32)⟩,Z2011,Z2664⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2693,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z772,Z3644,Z772,Z772⟩,⟨Z1428,Z4139,Z1428,Z1428⟩,Z2060⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2817,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z945,Z3924,Z945,Z945⟩,Z1572,Z2268⟩,⟨⟨Z484,(R u122 (R u121 Z2976 121) 122),Z484,Z484⟩,⟨(R u6 Z1069 6),Z3993,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1772,Z2380⟩,⟨⟨Z612,Z3328,Z612,Z612⟩,⟨(R u57 Z1235 57),Z4061,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1905,(R u57 Z2499 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z2724 u61 61) u181 181),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u65 Z821 65),Z3746,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1478 u125 125),Z4155,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2126⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2838,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z978,Z3941,Z978,Z978⟩,(R (R (R u32 Z1609 32) u64 64) u160 160),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z516,Z3178,Z516,Z516⟩,⟨Z1105,Z4009,Z1105,Z1105⟩,Z1799,Z2398⟩,⟨⟨(R u6 Z648 6),Z3388,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1336,Z4079,Z1336,Z1336⟩,(R u70 Z1944 70),Z2594⟩⟩,⟨⟨⟨Z162,Z2762,Z162,Z162⟩,⟨Z882,Z3824,Z882,Z882⟩,(R u32 Z1496 32),Z2170⟩,⟨⟨(R u65 Z399 65),Z2858,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z998,Z3959,Z998,Z998⟩,(R (R Z1687 u105 105) u113 113),Z2334⟩,⟨⟨(R (R Z553 u44 44) u140 140),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨(R u71 Z1146 71),Z4027,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1833,Z2419⟩,⟨⟨(R u7 Z688 7),Z3469,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1375,Z4107,Z1375,Z1375⟩,(R u7 Z1978 7),(R (R Z2642 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2800,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z911,Z3906,Z911,Z911⟩,(R u32 Z1535 32),(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z450,(R u128 Z2894 128),Z450,Z450⟩,⟨Z1037,Z3975,Z1037,Z1037⟩,Z1741,Z2358⟩,⟨⟨Z576,(R u128 Z3307 128),Z576,Z576⟩,⟨Z1186,Z4044,Z1186,Z1186⟩,Z1869,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z727 71),Z3522,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u32 Z1392 32),Z4123,(R u32 Z1392 32),(R u32 Z1392 32)⟩,Z2019,Z2674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2698,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z790 u96 96),Z3651,(R Z790 u96 96),(R Z790 u96 96)⟩,⟨Z1440,Z4143,Z1440,Z1440⟩,(R u57 Z2070 57)⟩,⟨⟨(R u71 Z308 71),Z2821,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z950,Z3928,Z950,Z950⟩,Z1578,Z2273⟩,⟨⟨Z493,(R u122 (R u121 Z2980 121) 122),Z493,Z493⟩,⟨(R u6 Z1076 6),Z3997,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1777,Z2384⟩,⟨⟨Z619,Z3355,Z619,Z619⟩,⟨Z1275,Z4066,Z1275,Z1275⟩,(R u6 Z1915 6),(R u57 Z2506 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2736,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z845,Z3753,Z845,Z845⟩,⟨(R u32 Z1482 32),Z4159,(R u32 Z1482 32),(R u32 Z1482 32)⟩,(R (R (R Z2141 u44 44) u58 58) u170 170)⟩,⟨⟨Z368,Z2843,Z368,Z368⟩,⟨Z982,Z3945,Z982,Z982⟩,(R (R (R u32 Z1613 32) u64 64) u160 160),Z2317⟩,⟨⟨Z524,(R (R (R Z3182 u61 61) u64 64) u190 190),Z524,Z524⟩,⟨(R u7 Z1118 7),Z4013,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R Z1820 u44 44) u164 164),Z2406⟩,⟨⟨(R u70 Z661 70),Z3415,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1346 u59 59) u155 155),(R Z4083 u50 50),(R (R Z1346 u59 59) u155 155),(R (R Z1346 u59 59) u155 155)⟩,(R u70 Z1950 70),Z2610⟩⟩,⟨⟨⟨Z188,(R Z2778 u50 50),Z188,Z188⟩,⟨Z894,Z3868,Z894,Z894⟩,Z1506,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨Z424,Z2863,Z424,Z424⟩,⟨Z1002,Z3963,Z1002,Z1002⟩,Z1698,Z2339⟩,⟨⟨Z557,(R u128 Z3247 128),Z557,Z557⟩,⟨(R u71 Z1153 71),Z4031,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1839,Z2424⟩,⟨⟨(R u7 Z697 7),Z3475,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1379,Z4111,Z1379,Z1379⟩,(R u71 Z1994 71),(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2804,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z921,Z3910,Z921,Z921⟩,(R u32 Z1539 32),Z2253⟩,⟨⟨Z459,(R u128 Z2902 128),Z459,Z459⟩,⟨Z1045,Z3979,Z1045,Z1045⟩,Z1745,Z2362⟩,⟨⟨Z580,(R u128 (R Z3314 u96 96) 128),Z580,Z580⟩,⟨Z1202,Z4048,Z1202,Z1202⟩,Z1880,Z2462⟩,⟨⟨Z735,Z3550,Z735,Z735⟩,⟨Z1403,Z4127,Z1403,Z1403⟩,Z2028,Z2678⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2704,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z798 1),Z3666,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R (R Z1453 u61 61) u157 157),(R Z4147 u50 50),(R (R Z1453 u61 61) u157 157),(R (R Z1453 u61 61) u157 157)⟩,(R u57 Z2078 57)⟩,⟨⟨(R u71 Z312 71),Z2830,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z958,Z3932,Z958,Z958⟩,(R Z1583 u96 96),Z2278⟩,⟨⟨Z501,Z3052,Z501,Z501⟩,⟨(R u70 Z1091 70),(R Z4001 u50 50),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1784,Z2388⟩,⟨⟨(R Z628 u69 69),Z3375,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1292 u58 58) u154 154),(R Z4070 u50 50),(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,(R u6 Z1923 6),(R u122 Z2581 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z2750 u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z868 u50 50),Z3769,(R Z868 u50 50),(R Z868 u50 50)⟩,⟨Z1486,Z4163,Z1486,Z1486⟩,Z2156⟩,⟨⟨(R u1 Z377 1),Z2847,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z987,Z3949,Z987,Z987⟩,(R u1 Z1650 1),(R Z2326 u125 125)⟩,⟨⟨Z528,(R u128 (R u122 Z3197 122) 128),Z528,Z528⟩,⟨(R u7 Z1126 7),Z4017,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R Z1825 u44 44) u164 164),Z2410⟩,⟨⟨(R u70 Z670 70),Z3424,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1354,Z4087,Z1354,Z1354⟩,(R u7 Z1962 7),(R (R Z2618 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2783,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z898,Z3898,Z898,Z898⟩,Z1516,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨Z433,(R (R Z2881 u64 64) u184 184),Z433,Z433⟩,⟨Z1011,Z3967,Z1011,Z1011⟩,Z1720,Z2343⟩,⟨⟨Z562,(R u128 Z3292 128),Z562,Z562⟩,⟨Z1163,Z4036,Z1163,Z1163⟩,Z1848,Z2432⟩,⟨⟨(R u7 Z704 7),Z3495,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1384,Z4115,Z1384,Z1384⟩,(R u71 Z2002 71),Z2654⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2808,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z928,Z3916,Z928,Z928⟩,(R u32 Z1544 32),Z2257⟩,⟨⟨Z471,Z2908,Z471,Z471⟩,⟨(R Z1054 u69 69),Z3983,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1751,Z2367⟩,⟨⟨Z596,Z3318,Z596,Z596⟩,⟨(R u57 Z1220 57),Z4053,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1886,(R u128 Z2471 128)⟩,⟨⟨(R u32 Z749 32),Z3611,(R u32 Z749 32),(R u32 Z749 32)⟩,⟨Z1410,Z4131,Z1410,Z1410⟩,Z2042,Z2682⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2689,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z761,Z3637,Z761,Z761⟩,⟨(R Z1424 u96 96),Z4136,(R Z1424 u96 96),(R Z1424 u96 96)⟩,Z2051⟩,⟨⟨(R u7 Z295 7),Z2813,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z937,Z3921,Z937,Z937⟩,Z1553,Z2263⟩,⟨⟨Z478,(R u122 (R u121 Z2973 121) 122),Z478,Z478⟩,⟨(R u6 Z1063 6),Z3988,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1763,Z2377⟩,⟨⟨Z607,Z3323,Z607,Z607⟩,⟨(R u57 Z1231 57),Z4058,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1900 u69 69),(R u128 Z2478 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z2721 u61 61) u181 181),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u1 Z808 1),Z3701,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1468,(R Z4152 u50 50),Z1468,Z1468⟩,Z2117⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2835,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z975 u148 148),Z3937,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u32 Z1593 32),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z510,(R u128 Z3096 128),Z510,Z510⟩,⟨(R u70 Z1100 70),Z4006,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1796,Z2394⟩,⟨⟨(R u6 Z642 6),Z3384,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u122 Z1310 122),Z4075,(R u122 Z1310 122),(R u122 Z1310 122)⟩,(R u70 Z1938 70),Z2586⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2756,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z875,Z3818,Z875,Z875⟩,(R u32 Z1492 32),(R u122 Z2162 122)⟩,⟨⟨(R u1 Z386 1),Z2855,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z994,Z3956,Z994,Z994⟩,(R u65 Z1670 65),Z2331⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3231,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨(R u71 Z1139 71),Z4024,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1830,Z2415⟩,⟨⟨(R u70 Z679 70),Z3443,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4104,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u7 Z1974 7),Z2630⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2788,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z905,Z3903,Z905,Z905⟩,(R Z1531 u96 96),(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z443,Z2889,Z443,Z443⟩,⟨Z1032,Z3972,Z1032,Z1032⟩,Z1730,Z2353⟩,⟨⟨Z569,(R u128 Z3301 128),Z569,Z569⟩,⟨Z1176,(R Z4041 u50 50),Z1176,Z1176⟩,Z1857,Z2439⟩,⟨⟨(R u71 Z721 71),Z3517,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1389,Z4120,Z1389,Z1389⟩,Z2012,Z2665⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2694,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z778,Z3645,Z778,Z778⟩,⟨Z1429,(R Z4140 u50 50),Z1429,Z1429⟩,Z2061⟩,⟨⟨(R u71 Z301 71),Z2818,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z947,(R Z3925 u50 50),Z947,Z947⟩,Z1573,Z2269⟩,⟨⟨Z486,(R u122 (R u121 Z2977 121) 122),Z486,Z486⟩,⟨(R u6 Z1071 6),Z3994,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1773,Z2381⟩,⟨⟨Z613,Z3351,Z613,Z613⟩,⟨Z1237,Z4062,Z1237,Z1237⟩,(R u6 Z1909 6),(R u57 Z2502 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z2725 u61 61) u181 181),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u65 Z824 65),Z3749,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4156,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2135⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2839,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z979,Z3942,Z979,Z979⟩,(R (R (R u32 Z1610 32) u64 64) u160 160),Z2304⟩,⟨⟨Z519,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z519,Z519⟩,⟨Z1110,Z4010,Z1110,Z1110⟩,Z1800,Z2399⟩,⟨⟨(R u6 Z650 6),Z3390,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1339,Z4080,Z1339,Z1339⟩,(R u70 Z1946 70),Z2601⟩⟩,⟨⟨⟨Z163,Z2767,Z163,Z163⟩,⟨Z884,Z3825,Z884,Z884⟩,(R u32 Z1497 32),Z2181⟩,⟨⟨(R u65 Z405 65),Z2859,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z999,Z3960,Z999,Z999⟩,Z1693,Z2335⟩,⟨⟨Z554,(R (R (R Z3236 u59 59) u64 64) u191 191),Z554,Z554⟩,⟨(R u71 Z1148 71),Z4028,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1834,Z2420⟩,⟨⟨(R u7 Z691 7),Z3470,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u32 Z1376 32),Z4108,(R u32 Z1376 32),(R u32 Z1376 32)⟩,(R u71 Z1988 71),(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2801,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z913,Z3907,Z913,Z913⟩,(R u32 Z1536 32),Z2250⟩,⟨⟨Z451,(R u128 Z2896 128),Z451,Z451⟩,⟨Z1039,Z3976,Z1039,Z1039⟩,Z1742,Z2359⟩,⟨⟨Z577,(R u128 Z3311 128),Z577,Z577⟩,⟨Z1190,Z4045,Z1190,Z1190⟩,(R Z1874 u5 5),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z729 71),Z3524,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u32 Z1393 32),Z4124,(R u32 Z1393 32),(R u32 Z1393 32)⟩,Z2022,Z2675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2699,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z791 u96 96),Z3661,(R Z791 u96 96),(R Z791 u96 96)⟩,⟨(R Z1449 u157 157),Z4144,(R Z1449 u157 157),(R Z1449 u157 157)⟩,(R u57 Z2072 57)⟩,⟨⟨(R u71 Z309 71),Z2823,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z951,Z3929,Z951,Z951⟩,Z1579,Z2274⟩,⟨⟨Z495,(R u122 (R u121 Z2981 121) 122),Z495,Z495⟩,⟨(R u6 Z1077 6),Z3998,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1778,Z2385⟩,⟨⟨Z622,Z3359,Z622,Z622⟩,⟨Z1277,Z4067,Z1277,Z1277⟩,(R u6 Z1918 6),(R Z2511 u50 50)⟩⟩,⟨⟨⟨Z88,Z2742,Z88,Z88⟩,⟨Z847,Z3754,Z847,Z847⟩,⟨(R u32 Z1483 32),Z4160,(R u32 Z1483 32),(R u32 Z1483 32)⟩,(R (R Z2142 u58 58) u170 170)⟩,⟨⟨(R u1 Z370 1),Z2844,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z983,Z3946,Z983,Z983⟩,Z1640,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z525,(R (R (R Z3184 u58 58) u64 64) u190 190),Z525,Z525⟩,⟨(R u7 Z1120 7),Z4014,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z1821 u44 44) u164 164),Z2407⟩,⟨⟨(R u70 Z664 70),Z3417,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R Z1347 u59 59) u155 155),Z4084,(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,(R u70 Z1951 70),Z2613⟩⟩,⟨⟨⟨Z189,Z2780,Z189,Z189⟩,⟨Z895,Z3895,Z895,Z895⟩,Z1512,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨Z425,Z2866,Z425,Z425⟩,⟨Z1003,Z3964,Z1003,Z1003⟩,Z1704,Z2340⟩,⟨⟨Z559,Z3257,Z559,Z559⟩,⟨(R u71 Z1155 71),Z4032,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1841,Z2425⟩,⟨⟨(R u7 Z700 7),Z3488,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u32 Z1380 32),Z4112,(R u32 Z1380 32),(R u32 Z1380 32)⟩,(R u71 Z1997 71),Z2647⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2805,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z924,Z3911,Z924,Z924⟩,(R u32 Z1540 32),Z2254⟩,⟨⟨Z460,(R u128 Z2903 128),Z460,Z460⟩,⟨Z1048,Z3980,Z1048,Z1048⟩,Z1746,Z2363⟩,⟨⟨Z590,(R u128 (R Z3315 u96 96) 128),Z590,Z590⟩,⟨(R Z1210 u96 96),Z4049,(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z1881,(R u128 Z2464 128)⟩,⟨⟨Z739,Z3555,Z739,Z739⟩,⟨Z1404,Z4128,Z1404,Z1404⟩,Z2033,Z2679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2706,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z800 1),Z3670,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨(R (R Z1454 u61 61) u157 157),(R Z4148 u50 50),(R (R Z1454 u61 61) u157 157),(R (R Z1454 u61 61) u157 157)⟩,(R u57 Z2080 57)⟩,⟨⟨(R u71 Z313 71),Z2831,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z963,Z3933,Z963,Z963⟩,(R Z1584 u96 96),Z2280⟩,⟨⟨Z503,(R u128 (R u122 Z3089 122) 128),Z503,Z503⟩,⟨(R u70 Z1093 70),(R Z4002 u50 50),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1786,Z2389⟩,⟨⟨(R Z632 u69 69),Z3376,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R (R Z1293 u58 58) u154 154),Z4071,(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,(R u6 Z1924 6),(R u122 Z2582 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z2751 u113 113) u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z870 u50 50),Z3773,(R Z870 u50 50),(R Z870 u50 50)⟩,⟨Z1487,Z4164,Z1487,Z1487⟩,(R u122 Z2157 122)⟩,⟨⟨(R u1 Z379 1),Z2849,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z988,Z3950,Z988,Z988⟩,(R u1 Z1653 1),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z529,(R u128 Z3198 128),Z529,Z529⟩,⟨(R u7 Z1127 7),Z4018,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1826,Z2411⟩,⟨⟨(R u70 Z673 70),Z3425,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1356,Z4088,Z1356,Z1356⟩,(R u7 Z1965 7),(R (R Z2619 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2784,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z899,Z3899,Z899,Z899⟩,Z1517,Z2203⟩,⟨⟨Z434,(R (R Z2883 u64 64) u184 184),Z434,Z434⟩,⟨Z1019,Z3968,Z1019,Z1019⟩,Z1721,Z2345⟩,⟨⟨Z563,(R u128 Z3293 128),Z563,Z563⟩,⟨(R u32 Z1168 32),Z4037,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1849,Z2433⟩,⟨⟨(R u7 Z706 7),Z3498,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1385,(R Z4116 u50 50),Z1385,Z1385⟩,(R u71 Z2003 71),Z2655⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2809,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z929,Z3917,Z929,Z929⟩,Z1547,Z2258⟩,⟨⟨Z472,(R u57 Z2926 57),Z472,Z472⟩,⟨(R Z1055 u69 69),Z3984,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1752,Z2368⟩,⟨⟨Z599,Z3319,Z599,Z599⟩,⟨(R u57 Z1223 57),Z4054,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1889,(R u128 Z2473 128)⟩,⟨⟨(R u32 Z751 32),Z3613,(R u32 Z751 32),(R u32 Z751 32)⟩,⟨Z1411,Z4132,Z1411,Z1411⟩,Z2043,Z2683⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2444596 ok2444596)
