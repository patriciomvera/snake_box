import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2458863 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7584211025) (lf 155653) (lf 155653)) (node (lf 99517413531813) (lf 917521) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705583) (lf 6510288921)) (node (node (lf 1433759) (lf 141304358969537) (lf 1433759) (lf 1433759)) (node (lf 129204227498147) (lf 117660227125306) (lf 129204227498147) (lf 129204227498147)) (lf 13624713411) (lf 1826911)) (node (node (lf 3246879176145877778452) (lf 3260721) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 797232803100295312) (lf 15704391786) (lf 797232803100295312) (lf 797232803100295312)) (lf 128107668906181) (lf 6913040483)) (node (node (lf 1302559) (lf 13422862408) (lf 1302559) (lf 1302559)) (lf 33539064487979) (lf 16040845519) (lf 136904835899561))) (node (node (node (lf 73733) (lf 2072805) (lf 73733) (lf 73733)) (node (lf 56628540203047) (lf 10201464856) (lf 56628540203047) (lf 56628540203047)) (lf 105015911309471) (lf 1794139)) (node (node (lf 1812127763) (lf 3326211) (lf 1812127763) (lf 1812127763)) (node (lf 4094009381) (lf 12885819456) (lf 4094009381) (lf 4094009381)) (lf 125907840344261) (lf 69825364418591)) (node (node (lf 7969714099905612644488) (lf 3162439) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34638307680295) (lf 120410416455883) (lf 15638241445)) (node (node (lf 14966579355) (lf 16912449541) (lf 14966579355) (lf 14966579355)) (lf 103366643761306) (lf 1008921229322190992) (lf 15973834922))) (node (node (node (lf 1630343) (lf 8255135803) (lf 1630343) (lf 1630343)) (node (lf 8486322024707362447494) (lf 136350717116456) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 292768064398032928) (lf 122060556427418)) (node (node (lf 99516339658901) (lf 3293455) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243499) (lf 126458199326806) (lf 4228243499) (lf 4228243499)) (lf 98531217821735768159698950) (lf 140202699612367)) (node (node (lf 102814874558611) (lf 3211615) (lf 102814874558611) (lf 102814874558611)) (lf 104465886920854) (lf 6241787981) (lf 1071984270166769830)) (node (node (lf 106113677910169) (lf 14362001415) (lf 106113677910169) (lf 106113677910169)) (lf 106115557187757) (lf 48384015106068) (lf 8389533773))) (node (node (node (lf 630813) (lf 69827176546366) (lf 630813) (lf 630813)) (node (lf 128105521160357) (lf 17047126142) (lf 128105521160357) (lf 128105521160357)) (lf 9445602264933595545776) (lf 68725987057741)) (node (node (lf 100615582834835) (lf 3211553) (lf 100615582834835) (lf 100615582834835)) (node (lf 1450033) (lf 128657893703776) (lf 1450033) (lf 1450033)) (lf 48933166964805) (lf 436900847076180000)) (node (node (lf 4093911069) (lf 1105925) (lf 4093911069) (lf 4093911069)) (lf 106115288719529) (lf 7449747535) (lf 62129454227529)) (node (node (lf 6644097059) (lf 17046757502) (lf 6644097059) (lf 6644097059)) (lf 9298023808194401632412) (lf 118761685827734) (lf 69826438324271)))) (node (node (node (node (lf 9518817198302440767492) (lf 7583965233) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6641602578041397330052) (lf 92369177608216) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 96111964126363120197550110) (lf 66526963769417)) (node (node (lf 139273) (lf 1157564759124410560) (lf 139273) (lf 139273)) (node (lf 129205167055019) (lf 126456320278586) (lf 129205167055019) (lf 129205167055019)) (lf 4899512387) (lf 53332690034719)) (node (node (lf 88520954929301) (lf 3309881) (lf 88520954929301) (lf 88520954929301)) (node (lf 3691405347) (lf 16643981424) (lf 3691405347) (lf 3691405347)) (lf 7969930299079227113608) (lf 7181492323)) (node (node (lf 6375612447) (lf 15033171973) (lf 6375612447) (lf 6375612447)) (lf 4501284810151336230954) (lf 62128917192783) (lf 1117020816129425576))) (node (node (node (lf 1122437) (lf 2039929) (lf 1122437) (lf 1122437)) (node (lf 96218610196643) (lf 12080971816) (lf 96218610196643) (lf 96218610196643)) (lf 140200551833775) (lf 4501428942933745877066)) (node (node (lf 10134659219) (lf 3227913) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 117661166649416) (lf 11611234469) (lf 11611234469)) (lf 1026932878448541828) (lf 123710025195735)) (node (node (lf 7969822190145161560200) (lf 3342663) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 279253966913945638) (lf 129207314784459) (lf 57731273252903)) (node (node (lf 8191210140627843104918) (lf 1105937) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738222026781) (lf 680003) (lf 7584178277))) (node (node (node (lf 79791760533807327459983364) (lf 8389615677) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786647049) (lf 12483723322) (lf 26940786647049) (lf 26940786647049)) (lf 141300197744825) (lf 6510321755)) (node (node (lf 1237015) (lf 3227925) (lf 1237015) (lf 1237015)) (node (lf 7449600047) (lf 138552827412566) (lf 7449600047) (lf 7449600047)) (lf 118211393167559) (lf 9371954918371161194702)) (node (node (lf 120407194820755) (lf 3178861) (lf 120407194820755) (lf 120407194820755)) (lf 66524816023607) (lf 761933) (lf 1908841)) (node (node (lf 123705863938201) (lf 15033491552) (lf 123705863938201) (lf 123705863938201)) (lf 103916399665309) (lf 52232641470535) (lf 13429734147099646853164))) (node (node (node (lf 1679533) (lf 141304358887615) (lf 1679533) (lf 1679533)) (node (lf 8560081976655523119240) (lf 117659958689846) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602263833815416992) (lf 105181121531399715726917660)) (node (node (lf 118209782161559) (lf 3195173) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737416605737) (lf 139653010145376) (lf 35737416605737) (lf 35737416605737)) (lf 3837319128084159971336) (lf 141302345490649)) (node (node (lf 6241624093) (lf 10200743941) (lf 6241624093) (lf 6241624093)) (lf 136901614297241) (lf 6375989319) (lf 57731139051561)) (node (node (lf 93469629776035) (lf 12215001142) (lf 93469629776035) (lf 93469629776035)) (lf 35738356244535) (lf 6510288983) (lf 110621361578709332567638062)))) (node (node (node (node (lf 1204359) (lf 1007667) (lf 1204359) (lf 1204359)) (node (lf 25841275035683) (lf 105563317338136) (lf 25841275035683) (lf 25841275035683)) (lf 106115691405471) (lf 123709622509769)) (node (node (lf 1187977) (lf 3162371) (lf 1187977) (lf 1187977)) (node (lf 1053944579064422562) (lf 138550948364346) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5167980613) (lf 69825498701903)) (node (node (lf 119307817394327) (lf 3162431) (lf 119307817394327) (lf 119307817394327)) (node (lf 12685090997) (lf 139654620758136) (lf 12685090997) (lf 12685090997)) (lf 8560262142083443753096) (lf 7181459491)) (node (node (lf 4228112407) (lf 15435874309) (lf 4228112407) (lf 4228112407)) (lf 4501284809600976371738) (lf 62128917192777) (lf 7449960547))) (node (node (node (lf 1105927) (lf 8389615723) (lf 1105927) (lf 1105927)) (node (lf 127005338443943) (lf 109962437656616) (lf 127005338443943) (lf 127005338443943)) (lf 9371810785588483047582) (lf 4501419935184131276826)) (node (node (lf 1220629) (lf 3244301) (lf 1220629) (lf 1220629)) (node (lf 12684992677) (lf 128656283091016) (lf 12684992677) (lf 12684992677)) (lf 56629748359235) (lf 123710025162959)) (node (node (lf 50031738724379) (lf 3342667) (lf 50031738724379) (lf 50031738724379)) (lf 279253416822489110) (lf 129207314768067) (lf 495453140528414758)) (node (node (lf 53330676293663) (lf 12214255623) (lf 53330676293663) (lf 53330676293663)) (lf 68723839311917) (lf 5839151123) (lf 8389484645))) (node (node (node (lf 7379382255801213173892) (lf 17249050813) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3837174991453258285064) (lf 14631207002) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 141300197728441) (lf 6241869901)) (node (node (lf 47830836387863) (lf 3227927) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040468655) (lf 126458467762266) (lf 16040468655) (lf 16040468655)) (lf 127008023044291) (lf 9371954918370892693662)) (node (node (lf 981871590655615122) (lf 3342703) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524816023593) (lf 14027432133) (lf 57731273498665)) (node (node (lf 8264866511433774596240) (lf 15436144742) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115557138605) (lf 423386749323591750) (lf 69826572574823))) (node (node (node (lf 647185) (lf 140754603065534) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 126456051843126) (lf 1400875) (lf 1400875)) (lf 5570601027) (lf 139103053766861)) (node (node (lf 118209782210711) (lf 3227943) (lf 118209782210711) (lf 118209782210711)) (node (lf 91880723694654925561987088) (lf 136354743648356) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 110514274869385) (lf 141302345441441)) (node (node (lf 12684861595) (lf 1474693) (lf 12684861595) (lf 12684861595)) (lf 106115288604825) (lf 14027448519) (lf 66527500509225)) (node (node (lf 10773096719422698307588) (lf 14362001425) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 35738356211759) (lf 53332287348809) (lf 140203773485263)))) (node (node (node (node (lf 1597587) (lf 67076786634802) (lf 1597587) (lf 1597587)) (node (lf 56628003282983) (lf 123155503644696) (lf 56628003282983) (lf 56628003282983)) (lf 140200686117047) (lf 123709622395033)) (node (node (lf 1204243) (lf 3227907) (lf 1204243) (lf 1204243)) (node (lf 4094009387) (lf 123158187999296) (lf 4094009387) (lf 4094009387)) (lf 97926681079912863791333380) (lf 52232909938719)) (node (node (lf 88520954912905) (lf 3178821) (lf 88520954912905) (lf 88520954912905)) (lf 846777897163456660) (lf 12175256455500821782594) (lf 7047258181)) (node (node (lf 10805829783) (lf 917509) (lf 10805829783) (lf 10805829783)) (lf 105015911211163) (lf 114912858317001) (lf 61030076801067))) (node (node (node (lf 581639) (lf 8523833435) (lf 581639) (lf 581639)) (node (lf 127005875298467) (lf 125355600674856) (lf 127005875298467) (lf 127005875298467)) (lf 35738356228145) (lf 121510733373595)) (node (node (lf 10182728842672787832836) (lf 3162383) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3288719399) (lf 139651399532616) (lf 3288719399) (lf 3288719399)) (lf 56630687883331) (lf 140202833862815)) (node (node (lf 10404224882845128286226) (lf 3195229) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104465954168998) (lf 5436448843) (lf 128108608413863)) (node (node (lf 53330676293657) (lf 12885426183) (lf 53330676293657) (lf 53330676293657)) (lf 11658900736126696767516) (lf 5570600981) (lf 8389484589))) (node (node (node (lf 630801) (lf 69827243663423) (lf 630801) (lf 630801)) (node (lf 128104447402149) (lf 15704948842) (lf 128104447402149) (lf 128104447402149)) (lf 141300197695665) (lf 68725718605853)) (node (node (lf 84022336846697872777953286) (lf 3195163) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819226791) (lf 138553095848026) (lf 12819226791) (lf 12819226791)) (lf 8486466157489772093574) (lf 53332690018385)) (node (node (lf 1946378261) (lf 3219847) (lf 1946378261) (lf 1946378261)) (lf 106115288719541) (lf 1695823) (lf 66527500755017)) (node (node (lf 2617548835) (lf 1106032) (lf 2617548835) (lf 2617548835)) (lf 139101174472861) (lf 122609976533143) (lf 69826572574767))) (node (node (node (lf 9961593105864873607174) (lf 141304359002361) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994736874783114616866) (lf 138550679928886) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 6644359235) (lf 1135030266232520908)) (node (node (lf 1253401) (lf 3260715) (lf 1253401) (lf 1253401)) (node (lf 97318524526761) (lf 15435956326) (lf 97318524526761) (lf 97318524526761)) (lf 128107668906183) (lf 9445746397716005191840)) (node (node (lf 12684861589) (lf 12483338298) (lf 12684861589) (lf 12684861589)) (lf 9150449853405299277976) (lf 14966972619) (lf 136904835915977)) (node (node (lf 125905424130211) (lf 15301640209) (lf 125905424130211) (lf 125905424130211)) (lf 69823350956063) (lf 48934106505241) (lf 1144045712696983758))))) (node (node (node (node (node (lf 286739) (lf 7584210993) (lf 286739) (lf 286739)) (node (lf 125905692598437) (lf 1187952) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705567) (lf 8120901705)) (node (node (lf 1695903) (lf 141304358772929) (lf 1695903) (lf 1695903)) (node (lf 129205167038635) (lf 119859250413626) (lf 129205167038635) (lf 129205167038635)) (lf 13624729795) (lf 53332690034775)) (node (node (lf 3246879172297385738248) (lf 3309873) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 864788446912544912) (lf 136355146301546) (lf 864788446912544912) (lf 864788446912544912)) (lf 128106595131529) (lf 7181475939)) (node (node (lf 2214846491) (lf 14362001413) (lf 2214846491) (lf 2214846491)) (lf 33539064487963) (lf 8781650092566125297862) (lf 128108474212521))) (node (node (node (lf 172037) (lf 2072757) (lf 172037) (lf 172037)) (node (lf 88858040197222780681601030) (lf 136349643374616) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200551866551) (lf 67626341212251)) (node (node (lf 3422740499) (lf 3350935) (lf 3422740499) (lf 3422740499)) (node (lf 368677) (lf 136352327729216) (lf 368677) (lf 368677)) (lf 918844288368394372) (lf 105784551419033653416149022)) (node (node (lf 7969822190145161576596) (lf 3211591) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34638307680279) (lf 129206509478091) (lf 128108474179749)) (node (node (lf 12819095703) (lf 16912523388) (lf 12819095703) (lf 12819095703)) (lf 104466155389082) (lf 1008921229322158224) (lf 130857655943338))) (node (node (node (lf 1122313) (lf 114248139091603012690067514) (lf 1122313) (lf 1122313)) (node (lf 8486322024707295297670) (lf 138549740404776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 292766964886405152) (lf 120960977551514)) (node (node (lf 702645114753925252) (lf 3326223) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 7449468971) (lf 128657222615126) (lf 7449468971) (lf 7449468971)) (lf 113812943986883) (lf 140202699612319)) (node (node (lf 120407060603027) (lf 3277151) (lf 120407060603027) (lf 120407060603027)) (lf 1515577) (lf 663629) (lf 127558852591782)) (node (node (lf 123705863954585) (lf 14362402902) (lf 123705863954585) (lf 123705863954585)) (lf 106115557187741) (lf 50583038361620) (lf 8389533741))) (node (node (node (lf 9887797121271134814212) (lf 69827176415294) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128105521225897) (lf 102266795671606) (lf 128105521225897) (lf 128105521225897)) (lf 9445602264933595545760) (lf 68725987057693)) (node (node (lf 118207768879251) (lf 3244321) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737416622121) (lf 15033303136) (lf 35737416622121) (lf 35737416622121)) (lf 3837319128084159971396) (lf 436900846807679008)) (node (node (lf 6241394717) (lf 1089543) (lf 6241394717) (lf 6241394717)) (lf 106115288719513) (lf 5302214727) (lf 62129454227497)) (node (node (lf 11208532131) (lf 1474577) (lf 11208532131) (lf 11208532131)) (lf 9298010295745849426076) (lf 999917878962077846) (lf 69826438291535)))) (node (node (node (node (lf 1204357) (lf 508967238012370992) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 12080840728) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 96114251522628260181950494) (lf 53332287234073)) (node (node (lf 270353) (lf 1157564759124213952) (lf 270353) (lf 270353)) (node (lf 129205167022243) (lf 128655343566906) (lf 129205167022243) (lf 129205167022243)) (lf 55530236715075) (lf 53332690001999)) (node (node (lf 84122774184073) (lf 3178813) (lf 84122774184073) (lf 84122774184073)) (node (lf 3691405331) (lf 16912449648) (lf 3691405331) (lf 3691405331)) (lf 8560226109437932765320) (lf 6913024067)) (node (node (lf 2080595991) (lf 15033475168) (lf 2080595991) (lf 2080595991)) (lf 4501284810151336230938) (lf 53331750395977) (lf 1117020816129196200))) (node (node (node (lf 1220741) (lf 141303956185273) (lf 1220741) (lf 1220741)) (node (lf 100616656707747) (lf 100066832859176) (lf 100616656707747) (lf 100616656707747)) (lf 140200551833759) (lf 3468402267056396386330)) (node (node (lf 10403094675) (lf 3293449) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 123158724870216) (lf 12684992683) (lf 12684992683)) (lf 1026932878649892996) (lf 123710025195727)) (node (node (lf 1269787) (lf 3162443) (lf 1269787) (lf 1269787)) (lf 279253966913945622) (lf 120410416439491) (lf 56631493189671)) (node (node (lf 1318945) (lf 11275395112) (lf 1318945) (lf 1318945)) (lf 68723839311931) (lf 679955) (lf 8389533803))) (node (node (node (lf 79791760605864921497911300) (lf 8389369917) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31338833158153) (lf 12886376512) (lf 31338833158153) (lf 31338833158153)) (lf 106115691323553) (lf 53332555817037)) (node (node (lf 30238247673875) (lf 3277077) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879702699) (lf 139652339056726) (lf 11879702699) (lf 11879702699)) (lf 127007486189767) (lf 8265145767599913156766)) (node (node (lf 120409073901723) (lf 3342701) (lf 120409073901723) (lf 120409073901723)) (lf 66524279136297) (lf 14027432139) (lf 62129454243941)) (node (node (lf 123708011454621) (lf 15301640199) (lf 123708011454621) (lf 123708011454621)) (lf 139100906021045) (lf 52232641470487) (lf 1957999))) (node (node (node (lf 918828892453732484) (lf 141304358756543) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118005452542083208) (lf 119858981978166) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1597507) (lf 123709890977997)) (node (node (lf 100615985488019) (lf 3227941) (lf 100615985488019) (lf 100615985488019)) (node (lf 62125695672361) (lf 126459138850916) (lf 62125695672361) (lf 62125695672361)) (lf 3837319128084159954952) (lf 141302345490641)) (node (node (lf 3394471143134332141588) (lf 11274616837) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 106115288703145) (lf 7449731143) (lf 66528037642313)) (node (node (lf 1351717) (lf 12482723857) (lf 1351717) (lf 1351717)) (lf 35738356244527) (lf 5973401673) (lf 140203773485287)))) (node (node (node (node (lf 1335431) (lf 811091) (lf 1335431) (lf 1335431)) (node (lf 30239321546787) (lf 109961363914776) (lf 30239321546787) (lf 30239321546787)) (lf 140200686117051) (lf 123709622509721)) (node (node (lf 1319057) (lf 3187075) (lf 1319057) (lf 1319057)) (node (lf 1417261) (lf 139650460008506) (lf 1417261) (lf 1417261)) (lf 55530505183301) (lf 69825498701855)) (node (node (lf 101715094462601) (lf 3277119) (lf 101715094462601) (lf 101715094462601)) (node (lf 103915996881045) (lf 139654889193596) (lf 103915996881045) (lf 103915996881045)) (lf 1663051) (lf 1876069)) (node (node (lf 6375596055) (lf 15436128358) (lf 6375596055) (lf 6375596055)) (lf 105016045559979) (lf 101553310987325458780586000) (lf 7449960491))) (node (node (node (lf 73735) (lf 8389615707) (lf 73735) (lf 73735)) (node (lf 127005875314855) (lf 117659019165736) (lf 127005875314855) (lf 127005875314855)) (lf 9371806279240076607646) (lf 4501428942383386017818)) (node (node (lf 1677893651) (lf 3260685) (lf 1677893651) (lf 1677893651)) (node (lf 846773498580123812) (lf 13422690376) (lf 846773498580123812) (lf 846773498580123812)) (lf 47834058006599) (lf 140202833862871)) (node (node (lf 32437673615379) (lf 3178833) (lf 32437673615379) (lf 32437673615379)) (lf 105015777091751) (lf 981897982156300482) (lf 468430992672604198)) (node (node (lf 35736342732825) (lf 12214919222) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311901) (lf 6107586627) (lf 7181475917))) (node (node (node (lf 7379454313395251101828) (lf 141304224522429) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3837174995301750325256) (lf 15033860192) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 106115557105825) (lf 8389369947)) (node (node (lf 47832447000599) (lf 3277079) (lf 47832447000599) (lf 47832447000599)) (node (lf 11745452199) (lf 128657491050586) (lf 11745452199) (lf 11745452199)) (lf 127008023109831) (lf 1843297)) (node (node (lf 981886983952629915) (lf 3252619) (lf 981886983952629915) (lf 981886983952629915)) (lf 66524816023577) (lf 14832771277) (lf 66528037642343)) (node (node (lf 8265006124671624773776) (lf 15704342535) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115557138589) (lf 423386749323591702) (lf 62129856897103))) (node (node (node (lf 385055) (lf 140754602934462) (lf 385055) (lf 385055)) (node (lf 58827831894059) (lf 128655075131446) (lf 58827831894059) (lf 58827831894059)) (lf 6644342851) (lf 139103053766813)) (node (node (lf 6715326495144419672198) (lf 3309863) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 91882494582086001678942224) (lf 138553766936676) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 119311039013063) (lf 141302345375905)) (node (node (lf 14832345243) (lf 12214255621) (lf 14832345243) (lf 14832345243)) (lf 136902151184537) (lf 14966989007) (lf 136904835916005)) (node (node (lf 10773348923200854310916) (lf 14630469649) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 35738356211743) (lf 66526963769431) (lf 140203773485231)))) (node (node (node (node (lf 1597603) (lf 2072825) (lf 1597603) (lf 1597603)) (node (lf 56628540153895) (lf 125354526933016) (lf 56628540153895) (lf 56628540153895)) (lf 140200686117039) (lf 136903761928345)) (node (node (lf 1543675923) (lf 3252619) (lf 1543675923) (lf 1543675923)) (node (lf 368683) (lf 125357211287616) (lf 368683) (lf 368683)) (lf 112713432342723) (lf 69825364451407)) (node (node (lf 119307817394325) (lf 3195205) (lf 119307817394325) (lf 119307817394325)) (lf 1499191) (lf 12175328513094859710530) (lf 6778560549)) (node (node (lf 14966595743) (lf 1089648) (lf 14966595743) (lf 14966595743)) (lf 104466222637226) (lf 123709085573321) (lf 4501501008774590709802))) (node (node (node (lf 1122439) (lf 8523833403) (lf 1122439) (lf 1122439)) (node (lf 127005875364007) (lf 126455112319016) (lf 127005875364007) (lf 127005875364007)) (lf 35738356162593) (lf 122610245001371)) (node (node (lf 86321931657363) (lf 3211535) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228259887) (lf 119861129461846) (lf 4228259887) (lf 4228259887)) (lf 56630687948871) (lf 122610245099727)) (node (node (lf 10404368998033204142098) (lf 3277149) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104465954168982) (lf 5167996997) (lf 131407143297191)) (node (node (lf 87045020344130017658339344) (lf 12886007872) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 11658900734477227884572) (lf 6241689621) (lf 8389533797))) (node (node (node (lf 237573) (lf 69827243532351) (lf 237573) (lf 237573)) (node (lf 128104984289447) (lf 1474672) (lf 128104984289447) (lf 128104984289447)) (lf 141300197695649) (lf 6510321741)) (node (node (lf 84023517438318590189256710) (lf 3244315) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040452263) (lf 139652607492186) (lf 16040452263) (lf 16040452263)) (lf 8486466157489704943750) (lf 53332689952801)) (node (node (lf 4093878299) (lf 3277179) (lf 4093878299) (lf 4093878299)) (lf 101717107974313) (lf 5436465227) (lf 66527500754985)) (node (node (lf 2885984291) (lf 16644104312) (lf 2885984291) (lf 2885984291)) (lf 7084401006900703232156) (lf 122060287959238) (lf 69826438324327))) (node (node (node (lf 1302663) (lf 141304359002337) (lf 1302663) (lf 1302663)) (node (lf 102816082665643) (lf 139650191573046) (lf 102816082665643) (lf 102816082665643)) (lf 6644392003) (lf 1135030266232520860)) (node (node (lf 18143619768341) (lf 3309867) (lf 18143619768341) (lf 18143619768341)) (node (lf 106114751783085) (lf 136354877866086) (lf 106114751783085) (lf 106114751783085)) (lf 119310502125705) (lf 9445746397716005126304)) (node (node (lf 14832345237) (lf 12885426181) (lf 14832345237) (lf 14832345237)) (lf 1531963) (lf 16040714443) (lf 136904835915945)) (node (node (lf 99517413499043) (lf 15302008932) (lf 99517413499043) (lf 99517413499043)) (lf 34638576148527) (lf 66526426882073) (lf 1144045712696983726))))) (node (node (node (node (node (lf 548883) (lf 62129856716849) (lf 548883) (lf 548883)) (node (lf 125906229469349) (lf 16912449553) (lf 125906229469349) (lf 125906229469349)) (lf 69823216672815) (lf 5973286937)) (node (node (lf 1695919) (lf 141304224555201) (lf 1695919) (lf 1695919)) (node (lf 102816082649251) (lf 123157785346106) (lf 102816082649251) (lf 102816082649251)) (lf 111063963566275) (lf 53332690034767)) (node (node (lf 3246879176145877778440) (lf 3178809) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 864788446912512144) (lf 138554169589866) (lf 864788446912512144) (lf 864788446912512144)) (lf 128107668971721) (lf 6778806339)) (node (node (lf 2214846487) (lf 14362386518) (lf 2214846487) (lf 2214846487)) (lf 34638576115739) (lf 1712209) (lf 136904835670185))) (node (node (node (lf 303109) (lf 1876149) (lf 303109) (lf 303109)) (node (lf 88859811084653856798556166) (lf 138548666662936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200551866543) (lf 52233044189211)) (node (node (lf 5570224147) (lf 3178761) (lf 5570224147) (lf 5570224147)) (node (lf 499757) (lf 138551351017536) (lf 499757) (lf 499757)) (lf 8412634141899923931268) (lf 105785658228184424664121374)) (node (node (lf 7969822186296669536392) (lf 3227975) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 30239992635415) (lf 120410282221763) (lf 127558718357668)) (node (node (lf 14966579351) (lf 17046683653) (lf 14966579351) (lf 14966579351)) (lf 1548349) (lf 712787) (lf 15772237994))) (node (node (node (lf 40134926082057) (lf 2072701) (lf 40134926082057) (lf 40134926082057)) (node (lf 1384489) (lf 139649252048936) (lf 1384489) (lf 1384489)) (lf 106115691421857) (lf 122060489179290)) (node (node (lf 810733704834072708) (lf 3178773) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4228243495) (lf 14362214486) (lf 4228243495) (lf 4228243495)) (lf 118210990497987) (lf 140202699579599)) (node (node (lf 120409073885339) (lf 3318163) (lf 120409073885339) (lf 120409073885339)) (lf 35737953558569) (lf 6241755205) (lf 1071984270166769830)) (node (node (lf 123708011454623) (lf 14630469639) (lf 123708011454623) (lf 123708011454623)) (lf 139101174472891) (lf 50583441014804) (lf 8389435469))) (node (node (node (lf 1417373) (lf 69826371108926) (lf 1417373) (lf 1417373)) (node (lf 6789194545579406164104) (lf 105565330604086) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933595480224) (lf 8389369933)) (node (node (lf 100615985504407) (lf 3277089) (lf 100615985504407) (lf 100615985504407)) (node (lf 62125695688745) (lf 136354475212896) (lf 62125695688745) (lf 62125695688745)) (lf 3246987285079943315464) (lf 436899747296051232)) (node (node (lf 4093878293) (lf 139269) (lf 4093878293) (lf 4093878293)) (lf 136902151184567) (lf 6375989323) (lf 66527500738633)) (node (node (lf 11476967587) (lf 1474705) (lf 11476967587) (lf 11476967587)) (lf 9298023808193998979228) (lf 122060220711062) (lf 69826438291503)))) (node (node (node (node (lf 1335429) (lf 1007715) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 100065759117336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691405495) (lf 66526963769369)) (node (node (lf 401425) (lf 1157564758855778496) (lf 401425) (lf 401425)) (node (lf 837765199746654370) (lf 12483166266) (lf 837765199746654370) (lf 837765199746654370)) (lf 5167947843) (lf 69825498701911)) (node (node (lf 119307280507029) (lf 3277117) (lf 119307280507029) (lf 119307280507029)) (node (lf 3959840803) (lf 17046683760) (lf 3959840803) (lf 3959840803)) (lf 8560262138234951729288) (lf 6913024035)) (node (node (lf 4228112411) (lf 15301640197) (lf 4228112411) (lf 4228112411)) (lf 4501284810151336165402) (lf 62127843418185) (lf 1117020815994978472))) (node (node (node (lf 1351813) (lf 1153058409375531192) (lf 1351813) (lf 1351813)) (node (lf 127004935774371) (lf 102265856147496) (lf 127004935774371) (lf 127004935774371)) (lf 7084410014100092207262) (lf 4501428942933745877018)) (node (node (lf 10403111059) (lf 3178765) (lf 10403111059) (lf 10403111059)) (node (lf 11879686309) (lf 125357748158536) (lf 11879686309) (lf 11879686309)) (lf 1630279) (lf 140202833862875)) (node (node (lf 32437539397651) (lf 3195211) (lf 32437539397651) (lf 32437539397651)) (lf 252231819058266134) (lf 129206509461699) (lf 61029808136231)) (node (node (lf 35736342749209) (lf 1474567) (lf 35736342749209) (lf 35736342749209)) (lf 68723570860077) (lf 6107619411) (lf 7584178253))) (node (node (node (lf 110512261243017) (lf 68727664771132) (lf 110512261243017) (lf 110512261243017)) (node (lf 2066251531580122365960) (lf 13423247432) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 141300197744817) (lf 68725987057755)) (node (node (lf 47830433718291) (lf 3326229) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702695) (lf 123159932829786) (lf 11879702695) (lf 11879702695)) (lf 127008023060679) (lf 9371954918371161194654)) (node (node (lf 120409073868947) (lf 3285391) (lf 120409073868947) (lf 120409073868947)) (lf 66524279136281) (lf 13758980293) (lf 66527500755045)) (node (node (lf 123708011454617) (lf 15301927012) (lf 123708011454617) (lf 123708011454617)) (lf 139100906021037) (lf 47834326425623) (lf 62129856929895))) (node (node (node (lf 253969) (lf 140203773386943) (lf 253969) (lf 253969)) (node (lf 8560118009301034123400) (lf 123157516910646) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 4765294659) (lf 139103322218715)) (node (node (lf 118208171532435) (lf 3309861) (lf 118208171532435) (lf 118208171532435)) (node (lf 62126769446957) (lf 128658162139236) (lf 62126769446957) (lf 62126769446957)) (lf 119310502125765) (lf 141302345474265)) (node (node (lf 10805813403) (lf 11275378728) (lf 10805813403) (lf 10805813403)) (lf 106115288703129) (lf 7449862223) (lf 66528037642281)) (node (node (lf 55528088969251) (lf 12885426193) (lf 55528088969251) (lf 55528088969251)) (lf 35738356244511) (lf 8120901719) (lf 131407411994831)))) (node (node (node (node (lf 1597575) (lf 811059) (lf 1597575) (lf 1597575)) (node (lf 56627600613411) (lf 117657945423896) (lf 56627600613411) (lf 56627600613411)) (lf 106115691372719) (lf 119311441666201)) (node (node (lf 1450129) (lf 3195139) (lf 1450129) (lf 1450129)) (node (lf 3288703019) (lf 109964048269376) (lf 3288703019) (lf 3288703019)) (lf 6778593349) (lf 52232909938767)) (node (node (lf 119307280507017) (lf 3309887) (lf 119307280507017) (lf 119307280507017)) (lf 12685058197) (lf 50032947060803) (lf 57731139264581)) (node (node (lf 6375858207) (lf 15704342533) (lf 6375858207) (lf 6375858207)) (lf 105016045559963) (lf 101553901283135817486237712) (lf 7181459531))) (node (node (node (lf 188423) (lf 8389615675) (lf 188423) (lf 188423)) (node (lf 100617059360931) (lf 119858042454056) (lf 100617059360931) (lf 100617059360931)) (lf 1581121) (lf 122610379350219)) (node (node (lf 1946329107) (lf 3293453) (lf 1946329107) (lf 1946329107)) (node (lf 1433647) (lf 136352864600136) (lf 1433647) (lf 1433647)) (lf 56630151028807) (lf 123710025162911)) (node (node (lf 50031738740763) (lf 3211601) (lf 50031738740763) (lf 50031738740763)) (lf 101717107859607) (lf 1053955576194228418) (lf 495453140528185382)) (node (node (lf 53328528777241) (lf 12482723847) (lf 53328528777241) (lf 53328528777241)) (lf 11658630518499585654812) (lf 6107586579) (lf 7181475885))) (node (node (node (lf 237585) (lf 140754468700348) (lf 237585) (lf 237585)) (node (lf 3837174995301750308872) (lf 15302295652) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 141300197728433) (lf 6241869853)) (node (node (lf 47832446984211) (lf 3326231) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819226795) (lf 14630649946) (lf 12819226795) (lf 12819226795)) (lf 7896134315035445444742) (lf 53332690051153)) (node (node (lf 1286173) (lf 3187075) (lf 1286173) (lf 1286173)) (lf 66524279021593) (lf 14832738501) (lf 62129454243913)) (node (node (lf 8265006124671624741008) (lf 15704580202) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 139101174472885) (lf 396364601467912214) (lf 62129856897071))) (node (node (node (lf 647199) (lf 1153061708313116862) (lf 647199) (lf 647199)) (node (lf 58827831861283) (lf 12214730806) (lf 58827831861283) (lf 58827831861283)) (lf 5033746499) (lf 139103322218701)) (node (node (lf 7895918115861830975622) (lf 3162411) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 91882494649641645491191824) (lf 139653278580836) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 128107132035271) (lf 9445746397716005191888)) (node (node (lf 10805813397) (lf 12214902838) (lf 10805813397) (lf 10805813397)) (lf 9150449853405433594008) (lf 16040730831) (lf 128108608659657)) (node (node (lf 95119098552483) (lf 15033171985) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956087) (lf 53332287348761) (lf 140203773452495)))) (node (node (node (node (lf 873787397950718084) (lf 2040037) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628003266595) (lf 126454038577176) (lf 56628003266595) (lf 56628003266595)) (lf 140200686117023) (lf 1117015867454570648)) (node (node (lf 1812111379) (lf 3260675) (lf 1812111379) (lf 1812111379)) (node (lf 3288703013) (lf 126456722931776) (lf 3288703013) (lf 3288703013)) (lf 125907571876035) (lf 69825364451359)) (node (node (lf 119309428007061) (lf 3227973) (lf 119309428007061) (lf 119309428007061)) (lf 34638441930791) (lf 12175328519692063703115) (lf 468429893160960036)) (node (node (lf 10671579287) (lf 16643981317) (lf 10671579287) (lf 10671579287)) (lf 104466222637210) (lf 123709085556937) (lf 131407411765419))) (node (node (node (lf 1237127) (lf 8255266907) (lf 1237127) (lf 1237127)) (node (lf 6715398561535624495238) (lf 128654135607336) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 292768064666533936) (lf 122060556427466)) (node (node (lf 99516071190675) (lf 3244303) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449485359) (lf 123159664394326) (lf 7449485359) (lf 7449485359)) (lf 98530627489893313900199942) (lf 140202699612375)) (node (node (lf 102815008792731) (lf 3342685) (lf 102815008792731) (lf 102815008792731)) (lf 101167352037526) (lf 630859) (lf 130857454854342)) (node (node (lf 87046200935750735069642768) (lf 13422362631) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 11658900736126696652828) (lf 50583441129540) (lf 7584129101))) (node (node (node (lf 630789) (lf 69826438225983) (lf 630789) (lf 630789)) (node (lf 128105521160359) (lf 16644472952) (lf 128105521160359) (lf 128105521160359)) (lf 141300197630113) (lf 8389402717)) (node (node (lf 84023517546408279781031942) (lf 3277083) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16040583343) (lf 125359358771296) (lf 16040583343) (lf 16040583343)) (lf 1646665) (lf 53332555735073)) (node (node (lf 6241361947) (lf 3309947) (lf 6241361947) (lf 6241361947)) (lf 101717107974297) (lf 5436465223) (lf 57731273269289)) (node (node (lf 2886000675) (lf 16912449543) (lf 2886000675) (lf 2886000675)) (lf 9298023808194401697964) (lf 999917878962077846) (lf 61030076833839))) (node (node (node (lf 1433735) (lf 141304359002305) (lf 1433735) (lf 1433735)) (node (lf 129204361732267) (lf 105565599039546) (lf 129204361732267) (lf 129204361732267)) (lf 3615931174303144902723) (lf 1135028616763637916)) (node (node (lf 18143619768329) (lf 3178801) (lf 18143619768329) (lf 18143619768329)) (node (lf 106114751783081) (lf 138553901154406) (lf 106114751783081) (lf 106114751783081)) (lf 128106595147913) (lf 9445746397715736690848)) (node (node (lf 14832607389) (lf 12885991488) (lf 14832607389) (lf 14832607389)) (lf 34638710399027) (lf 14966972615) (lf 128108608430249)) (node (node (lf 125905692565667) (lf 15435874321) (lf 125905692565667) (lf 125905692565667)) (lf 34638576148511) (lf 6510288969) (lf 1076488969238724782))))) (node (node (node (node (node (lf 548899) (lf 7584161873) (lf 548899) (lf 548899)) (node (lf 125906229502117) (lf 16912621692) (lf 125906229502117) (lf 125906229502117)) (lf 69823216672799) (lf 8120901657)) (node (node (lf 927837191354318982) (lf 1157564759124410592) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361715875) (lf 125356808634426) (lf 129204361715875) (lf 129204361715875)) (lf 1613893) (lf 69825498701915)) (node (node (lf 3246879176145877762056) (lf 3211577) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 3959873587) (lf 139653681234026) (lf 3959873587) (lf 3959873587)) (lf 8560262142083443769540) (lf 6778806307)) (node (node (lf 4228128799) (lf 14630469637) (lf 4228128799) (lf 4228128799)) (lf 2287666513556575436826) (lf 53331750412361) (lf 1117020816129425608))) (node (node (node (lf 565253) (lf 138555109966004) (lf 565253) (lf 565253)) (node (lf 88859811120685952352403462) (lf 139648178307096) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200551866527) (lf 52232909905947)) (node (node (lf 3025491222364862709779) (lf 3211529) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 11879686315) (lf 139650862661696) (lf 11879686315) (lf 11879686315)) (lf 1026930679425286276) (lf 105785658228184424395685918)) (node (node (lf 7969822190145161576584) (lf 3293511) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 34638307581975) (lf 129206375243971) (lf 1892455)) (node (node (lf 14966841503) (lf 17046741118) (lf 14966841503) (lf 14966841503)) (lf 35738222026797) (lf 745555) (lf 130857655943338))) (node (node (node (lf 79790579942186610048679940) (lf 8389615709) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663433) (lf 12215287862) (lf 26940786663433) (lf 26940786663433)) (lf 141300197744829) (lf 1810525)) (node (node (lf 810733705035423876) (lf 3195157) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 7449468967) (lf 136353804124246) (lf 7449468967) (lf 7449468967)) (lf 127007083520195) (lf 140202699579551)) (node (node (lf 102815008776339) (lf 3342687) (lf 102815008776339) (lf 102815008776339)) (lf 35737953558553) (lf 630853) (lf 130857387475110)) (node (node (lf 106113677893785) (lf 15033171975) (lf 106113677893785) (lf 106113677893785)) (lf 103916399665325) (lf 1761367) (lf 8389435437))) (node (node (node (lf 1679517) (lf 141304358887647) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123428) (lf 109963377180726) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933327044768) (lf 8389369885)) (node (node (lf 118208171548823) (lf 3293473) (lf 118208171548823) (lf 118208171548823)) (node (lf 62126769446959) (lf 138553498501216) (lf 62126769446959) (lf 62126769446959)) (lf 3837319124235667931144) (lf 123710025212113)) (node (node (lf 6241361941) (lf 1089553) (lf 6241361941) (lf 6241361941)) (lf 101717107875993) (lf 7449731147) (lf 66527500738601)) (node (node (lf 11476983971) (lf 12214255633) (lf 11476983971) (lf 11476983971)) (lf 1564735) (lf 1777753) (lf 110620845065368920025317422)))) (node (node (node (node (lf 1597573) (lf 1007699) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 102264782405656) (lf 1368103) (lf 1368103)) (lf 106115691405487) (lf 66526426767385)) (node (node (lf 663569) (lf 1157563659344150720) (lf 663569) (lf 663569)) (node (lf 1053937981860438178) (lf 136351925076026) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6778560579) (lf 53332690001951)) (node (node (lf 88520954929289) (lf 3309885) (lf 88520954929289) (lf 88520954929289)) (node (lf 3959840787) (lf 138555109113976) (lf 3959840787) (lf 3959840787)) (lf 8560262142083443769480) (lf 7181459523)) (node (node (lf 6375596059) (lf 15301910628) (lf 6375596059) (lf 6375596059)) (lf 4501275802401721630746) (lf 62128917192781) (lf 1925227))) (node (node (node (lf 1613957) (lf 8523849851) (lf 1613957) (lf 1613957)) (node (lf 100617059377319) (lf 105564391079976) (lf 100617059377319) (lf 100617059377319)) (lf 9371810785588751483038) (lf 4501428942933745811482)) (node (node (lf 84672462880915) (lf 3195149) (lf 84672462880915) (lf 84672462880915)) (node (lf 12685025453) (lf 126457259802696) (lf 12685025453) (lf 12685025453)) (lf 47833655337027) (lf 123710025195679)) (node (node (lf 50029725442067) (lf 3244363) (lf 50029725442067) (lf 50029725442067)) (lf 279253966913847318) (lf 129207314800843) (lf 495453140528414790)) (node (node (lf 53328528793625) (lf 1474695) (lf 53328528793625) (lf 53328528793625)) (lf 68723570860061) (lf 5839151171) (lf 7584178221))) (node (node (node (lf 6198790635083801870468) (lf 17249050845) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3837174995301750325284) (lf 14362771542) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 141300197744801) (lf 53332555816989)) (node (node (lf 30238650343447) (lf 3162391) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819243183) (lf 125358956118106) (lf 12819243183) (lf 12819243183)) (lf 118211393151171) (lf 9371954918371161129118)) (node (node (lf 837756402579759250) (lf 3309935) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953443865) (lf 14832738507) (lf 57731273498697)) (node (node (lf 7084274890716363292816) (lf 15435874311) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139100906021021) (lf 52232641372183) (lf 69826572574827))) (node (node (node (lf 385041) (lf 140754603065566) (lf 385041) (lf 385041)) (node (lf 8560118009301034107016) (lf 125356540198966) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5033730115) (lf 123709890977949)) (node (node (lf 118209782145171) (lf 3211559) (lf 118209782145171) (lf 118209782145171)) (node (lf 62126769446953) (lf 15301738596) (lf 62126769446953) (lf 62126769446953)) (lf 128106595147973) (lf 141302345474209)) (node (node (lf 10537361557) (lf 1474565) (lf 10537361557) (lf 10537361557)) (lf 101716973658265) (lf 14027448523) (lf 62129453998121)) (node (node (lf 55528357437477) (lf 13422362641) (lf 55528357437477) (lf 55528357437477)) (lf 69823350956091) (lf 5973401625) (lf 131407411994799)))) (node (node (node (node (lf 1335443) (lf 679987) (lf 1335443) (lf 1335443)) (node (lf 30239724216359) (lf 119856968712216) (lf 30239724216359) (lf 30239724216359)) (lf 106115691372703) (lf 136903762043033)) (node (node (lf 1712273) (lf 3219847) (lf 1712273) (lf 1712273)) (node (lf 3020251173) (lf 117660629778496) (lf 3020251173) (lf 3020251173)) (lf 6778626117) (lf 69825364451415)) (node (node (lf 119309428007063) (lf 3350935) (lf 119309428007063) (lf 119309428007063)) (lf 12148056213) (lf 58829979639883) (lf 6778806341)) (node (node (lf 10805829787) (lf 15704563818) (lf 10805829787) (lf 10805829787)) (lf 103916399583387) (lf 101553901350691461298487312) (lf 7181459499))) (node (node (node (lf 319495) (lf 8523833451) (lf 319495) (lf 319495)) (node (lf 127005338427555) (lf 123156577386536) (lf 127005338427555) (lf 127005338427555)) (lf 35738356260897) (lf 122610379350171)) (node (node (lf 1946361877) (lf 3326221) (lf 1946361877) (lf 1946361877)) (node (lf 3288719403) (lf 138551887888456) (lf 3288719403) (lf 3288719403)) (lf 56630687899719) (lf 140202833862863)) (node (node (lf 50031738707987) (lf 3342673) (lf 50031738707987) (lf 50031738707987)) (lf 105015642742935) (lf 1679437) (lf 131407277777095)) (node (node (lf 53330676293661) (lf 12483354682) (lf 53330676293661) (lf 53330676293661)) (lf 11658900736126696767532) (lf 6241804357) (lf 8389484621))) (node (node (node (lf 368657) (lf 2089087) (lf 368657) (lf 368657)) (node (lf 97318121824421) (lf 15436513382) (lf 97318121824421) (lf 97318121824421)) (lf 141300197728417) (lf 68725718605901)) (node (node (lf 47832447049751) (lf 3162395) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040452267) (lf 136354072559706) (lf 16040452267) (lf 16040452267)) (lf 8486430125394151096454) (lf 53332690051105)) (node (node (lf 2214830107) (lf 3195259) (lf 2214830107) (lf 2214830107)) (lf 11511056563710617518104) (lf 990906280989769924) (lf 62129454243881)) (node (node (lf 1335331) (lf 917511) (lf 1335331) (lf 1335331)) (lf 139101174472877) (lf 423386749323493398) (lf 69826572574799))) (node (node (node (lf 647215) (lf 140203706269886) (lf 647215) (lf 647215)) (node (lf 10994520702001000833058) (lf 136351656640566) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5570617411) (lf 139103322218653)) (node (node (lf 7896026205551422750854) (lf 3244331) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 91882494649641645356941328) (lf 128658296356966) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 114912455614601) (lf 8302034753247350751392)) (node (node (lf 12684894365) (lf 12482723845) (lf 12684894365) (lf 12684894365)) (lf 9150449853405433495704) (lf 13893198023) (lf 128108608659625)) (node (node (lf 99517145063587) (lf 15033573472) (lf 99517145063587) (lf 99517145063587)) (lf 69823350956079) (lf 66526426882121) (lf 140203773452463)))) (node (node (node (node (lf 1089541) (lf 2039989) (lf 1089541) (lf 1089541)) (node (lf 56628540137507) (lf 128653061865496) (lf 56628540137507) (lf 56628540137507)) (lf 105015911309487) (lf 1117015867454455960)) (node (node (lf 3422724115) (lf 3293443) (lf 3422724115) (lf 3422724115)) (node (lf 401453) (lf 128655746220096) (lf 401453) (lf 401453)) (lf 125907840311491) (lf 69825364418639)) (node (node (lf 6789122479188201341064) (lf 3342661) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 34638441930775) (lf 113813212455107) (lf 15638241477)) (node (node (lf 12819095707) (lf 16644087928) (lf 12819095707) (lf 12819095707)) (lf 855787295844155546) (lf 941365585509941392) (lf 15973834954))) (node (node (node (lf 1368199) (lf 8255266875) (lf 1368199) (lf 1368199)) (node (lf 8486285992611741450374) (lf 11275206696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 292768064666533920) (lf 999920078253801626)) (node (node (lf 99516339626131) (lf 3260687) (lf 99516339626131) (lf 99516339626131)) (node (lf 3154468903) (lf 125358687682646) (lf 3154468903) (lf 3154468903)) (lf 98531217785703672605851654) (lf 122610245099679)) (node (node (lf 120407194837147) (lf 3162463) (lf 120407194837147) (lf 120407194837147)) (lf 855785096552431766) (lf 5436448837) (lf 130857454854310)) (node (node (lf 87046201075363972919820304) (lf 13422878792) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 106115557187765) (lf 50583441129492) (lf 7584129069))) (node (node (node (lf 368669) (lf 69827176546398) (lf 368669) (lf 368669)) (node (lf 128104984289445) (lf 16912908412) (lf 128104984289445) (lf 128104984289445)) (lf 7121298999747529801888) (lf 6510321693)) (node (node (lf 87421443301523) (lf 3178785) (lf 87421443301523) (lf 87421443301523)) (node (lf 8781505959783715651750) (lf 126458870415456) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 44535120453701) (lf 436900847076180048)) (node (node (lf 2214830101) (lf 57349) (lf 2214830101) (lf 2214830101)) (lf 136901614297269) (lf 6376005711) (lf 66528037642341)) (node (node (lf 3422871587) (lf 16912539772) (lf 3422871587) (lf 3422871587)) (lf 9298023808194401697948) (lf 122060287959190) (lf 69826438324303))) (node (node (node (lf 1695879) (lf 141304358969569) (lf 1695879) (lf 1695879)) (node (lf 102815948431523) (lf 109963645616186) (lf 102815948431523) (lf 102815948431523)) (lf 13356277955) (lf 1135030266232406172)) (node (node (lf 18143619751945) (lf 3211569) (lf 18143619751945) (lf 18143619751945)) (node (lf 106114751766697) (lf 139653412798566) (lf 106114751766697) (lf 106114751766697)) (lf 128107132035269) (lf 9445746396616225063072)) (node (node (lf 8117414157133615939732) (lf 13422362629) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 34638710399003) (lf 16040714439) (lf 136904835899593)) (node (node (lf 125906229436579) (lf 15704342545) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705591) (lf 8120967257) (lf 1144045712428351662))))))
set_option maxRecDepth 524288 in
private def p2458863 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30be3f1885e985b1a444324c2b899a1782614c419177d309e3808818984b1f44611c7010e5d308625b8c1f8e021cca60ec7010fa21d2c3984c1b881a0cea60cc2330e7d305e211839c982b1a344314c138d8a30463fa886e981f13944bf4c0d899a1cf2605c7e510c130261198bae980f083c1a04c0585b2021a601c7d70fb201e2600c6910dc615862b0885e97ff1a0442f4bfd8c22177a5fdcb7f130e2fe635485de97ef181c4ce4bed97da25ba5fac8010dc92fce26685e297e30c1c19448d792aa235a5f7c80308812fb640f899c97d7218c2b6886097d31acc43948d992b223625f3c44110121b8a5f2c33b08a20e725f1c28d0f412f862e8856b10bd2f7e3eb885e97bb1a5c431424d849a25aa5edc3cb07392f4e013802317a52f66401843c97af1d4c5eac7090e612f4e2d285c097a30eac4264bcf8d7614bc3224bcd878a0e725e5c65d0b892f2640084ea978f08cc19e4bc588262cf25e1c68710c52f0634085de977f0d6419d4bbd92d61d6c012802104a12eee35f85e4976f25944af886310c215b45db4b9f8e9a2e7a5dcc5310c892ede3f28078976b203c5d9c027004617025d8c3d700d52ebe1ad833c975b26345cb8990975716442754ba989ce2e9e25685e4974b0dac102826697471f444304ba1972e2e7e412898c972f1c045cb4b9d8f062e6e4cc8b998f7626325cbc027004a1c725cac6bd0bc92e4e326884c972312d439748f192a623c25c7c6850b12192436f4b8d897617442b6872e971712b42e84b89899a1d0a5c3c8bd124b254c4924b858e1220625c1c5ad0d2a12ec2e84b81895a1cba5bfc0270046169c2e04b7d9106184435986fc96f7207c4b74b799046268247cc8dd129a23e25bbc4950e392dbe41e8b6d8b4e20625b1c57f16c52da614587a696c70b740434b5b84361cc25aac57b0c792d3e13d839e9117222c570883115ce2b8c4108b4e96a7035c06a8b34969f1ea456e489187321912445cb6315ce22445748b4f16a62d5455e888b10422b725aac79d05120a2c14189f71392262c5a680870aee14b42bc85e5003a21dc43780e30826148c05480ad07260754427817f00d52d3621386c710ed22465b18ae716a62d3c144828b050627dc4e4898b10722d5456685310a5e14a400e808700d605343398b7491172d8c5738b4d1116171c5b18ae7169e2d4c3ce828905160a0c408880f13ee27244c589f5138e2624323854f00d605545b483e70826109c2118a99010e2d6c53685770af20074437809910f22b9458a8ae3069216f424784970f7e018c19488ad041e224c3a3889115be087c0044b69969e2d4c14189f71316153c035817307392d764568b5c96c72d4c5a7828905160a0c4fb89c9131620bc4198ae9159a14c42978529003a021c0358b63029a109c0be839c91172db45b48b6f11162a625bac39d16e7069c3204b6396a62d3c144828b13ee27244c5882f10662ba4566853116c600745b8c14d0c812dbe5b68b4f16a61e7414489f713922dbc573882f10662ba4566841316c621da5b7cb4f16a60a2414589f71392262c43e8ae910722b34298852f003a021c0a6841107392db65a78b530f3a0a245b68ae710aa0e4c5aa887115d12db64fb89c9105e20cc5748acd16c621ba445cb69086a2d3c5b68399164a2b9c445883310d619045664b6d969e2d4c3ce828913ee27241ce8b6d1036223443b81a10af2021a5b6cae7111620cc43b863b15992da65a78b530f3a0a244fb89c907262d54574885110ee2b9c5b1883315992d9e069832a96bf086c1944b5d8f7e018a5a9cb4f05120a0c4fb89c913162d745a98ae9105e20e45738acd02960514043806b0f3e19c42c0863c96a72d744fb89c916a62b9c4198acd02962d9a5a9c79f169e2d741458283101a27dc4e4898b0f962d4c3f5813d028e06840ce8adf1042206c035801d16361cbc25684850bca126c55e84b715552d764e489f716be2d743228acd10722da45744b6b8bce176c58a4b69873a109c5b3cb530f3d2d765af8b4f05120a0c5ae8acd10722ba43cf8b6590da0e725aec9f71392262c3218b6315d220bc5738b5d0ce601aa5afcb4f051227dc4e4839716be2ba45a68ae710662b343228b638d861b040434b61912a00225afcb4f072e0a0c4fb898b105e20e45738acd079e01ac5aec6710c852d66338806a969f27244fb8b5915d22d3c5a987a0969f2d645748b4f084e0e8a5accb4f0f4a0e845aac82f15ce0f3c5aa4b4f93ee27245ac8171169e052c3d08b5315d22d543d24b4f969e2d661cd8b590f412d6e4fb89c90a6214b45668087107210945744b59833e27dc4e482dd010e2d5e2bd87a4969f2b344198b4e96ab27dc4c5882f10722b9c56683cd0a5201aa5a9c7f30fe2021a45dc8bb16a3018c457c897115d2d3e5738b4d8796294a5a5c7cd0e612d263d48ae0968f22440044b458a621e925a1c00900c622444aa88ac968314bc59fc6c10c792cf61df839c96770ffc4304b39899a176a59bc84f10e52cd610f82211667002403c889512b222ea598c8bb00f12cbe3dd8ae2965b12043cf4b2b86ce049a594c0e90bc12c9e1198742964b208c5294b2394ae1d4c52d4b2194ca0d445154b1f948e2c761a48a4a96372c645788afb0e962c2258ccb1915d61d4c5774b198e9a1d7c57c4b15962a2c5e2ff85ed15792c5656385e915c9) (q (ReplayFast.packedGroup 6 0x24864aa89209a5708cc19c4d29860e0ffc1c54d2796762184692c3ef14c9348e11c83409a4312dc2eb4d1f8cc621340b086e09a3b101c68dc6a110c517e606985f90ba934662108b628cef19d433b806a9a2f19243438c9688a31a2c371855d0ba1111e228844706713456033806907b5344e2f48c849a231d343994d0f882e3436072833a9a170c1c684c3e90651301601f8c049a0f17f42d38c869a0b10ac4394d0388561b1c4394d0193b6021a67fc7010e062bda45cc955117133f6240853499f71a0c2e84cf986920caa67bc87710de104c4474cf5906e217a679c07901b222fc4a688d299e3108c1a04cef905e31d2676c64717a133ae14587a499d314c43cf4ce785de110262ec4ad18b9339638487db16b5280e3e58ba893f727ec5014ce38192179263cc019015a31e2670c83710c1337e24a84e299071fac4374c5d99061e7a503c20f189527ee62e8a070f7627ea66ec37108bd336e195881110c13366056839c99af0f9c2204cd5895a176a669c83910bd30963a58c24994317c46504cd1845a1cfa667c5130f3d333625b8ccb8b22138a664c4870b79331e1f78860998b1f4442f4cc3864e1cd2660c32b16a60ca245ec8bd00f132fe25b85d4997b1c4440c4cbb90fa30f265cc5ad191132de40785d297a320d45e84cb590622132659c70118cd32c63ff879e995f0f9c4314cad8f9a1c243974cab90021b7a654c5910c121b7a21bc4370dc1325e3068c96990320dc6404ca7897a2e1e5c38078994b180464b4ca38bfa32862c886de993f03a41b18126993b03a40934c9b82be1b8264cc5a518a1325e0dc86e0992b086c649c2ef04a532462568508991f17b4646c5a50ba5322e06485d29913034c2e94c87892a16f2642c5a50b79320e3e5872e99031f3c42f4c7f8b4a16fa63ec2390e8d31ee11c874298f314d43224c778fb61cba63ac68d10bd2eae24a8baa98e70c1c1954c718fb61cc2637c35908d131b62d7889298d70fa41954c69861e2062633c21b0e652d861838818912b256444a4897912e123c5b04c65836e22ee45d807898c712b42ea4c6181a6175228cc79b0a7a146262fc8370fb6259262ec82313c9316e107873098b319242de4c578efa1cf262ac233068122b6456806298a70f9c1cd4b47890e142a449c893168d314625b85d0989f106423349fb93f620944f24c4d80f21f9c4608945129d24ae4aa892a87bf12042a684a887bb0f7c03283dc976308cc13643d987b22ec2625c361067131260e586770df1311e2aa84a2988b15542544c41808a041a61fc6450c7a17940568673029d13ce2ef84f30bc92d663398b58987b10644394c3786e207340934c3189961cf2607c98318072fdc5f64bfb907224fa5fbc5ed17a52ef6114826a976f08ac19e4bb58d622ece26485e292d725ac4b74ba9841e1d1a5d0c6830dc12de6256874692d725ac2f3882313422de42f3800112d2184c61f4b9f841e0ca25bdc3ff1829267615e844092d7208c4d0896b133a2de65e98982933b03245fd8c3e92d72fb40648027004617fc2f6898913062fe44c385a70ca6170a4b2c3f510c1257e107833c927f0fd44314913840a09aa44dc2ef04a9139603c8409049b22fc4a6891280bb1c243a9805b896e1cba000cc3700022fdc5da400196f62674126897300ba25ec064896f06b20cf4000835512d608cc4c88b9f17410006126897300ba25ec064896f177e10644d283e717ee016c4b28023004200044af8863020e064c62080dd037e233c4aa88de80bb01745bd899d06a6260c5fb80c9004e008c0108107035606e44c485c517f62dfc3238611130e25fc3548c3080bb2dec4ce835313062fdc0648023004201744d2810703722624359899909ca31144c844e58d66009c010875317f618445d4897e80bb2dec4ce835312de09344b9898317ee032402e8965004e008c010800112be041c0c281b901ba262446788d11126226c49988bd127e26445fd86110dd225fc2f284ad09ca158460785968ac3157c2b0493f976e0f9c1a0833b041e0d6c5de424d81922fdc5bd899d12de300c12689a516f20d344c180230042041c0d58bcb13121acc0138023004230f2126c96f180600840118b7b133a0d345fb80c9019e2ecc4bd81070356016c4b2824d10c2218c2b68c41037e237c449893f16fe1a8a126c02500420f9c19383ff12ee0efc232846305c20dac1264c45981e1792621c955127d2ece1a68983004e008c0108107035606e44c48bb3134a1acc61ecbfb0c2217144bf86471863179437d84ad0b0a13925d9c02100460d3408381b91766205c5bf8c3c980725bc4c18c3116f225ec5fb8c03134a220c61fcbcb1311303e0138021095a133461f897e9797009c0118bca980700840118b7b133a0d345fb8107019e032402d8965004e257c6218989037e237c4cc88931172300c430885f080a01e45e085690abe18446074c0392ca257c6014c4390ae2dec42286d3110d310601380230dae1712618cb7b17ee03244ce834d1306009c0118021020e06e44c48c310c221ba44bf85e5133212b461fc76b09cd30f64b2895f07ea218443183290ada1a8c16388c3928e228e03c88a3118530c60108023133a0d340838983037230c261dc441100a1b8a61cc5910dc530de5fb8bd2986b16b4341862c98671a042f24c3197f626225fbcb7b17ed) (ReplayFast.packedGroup 6 0x23c04586e29b7f2afc3418ace9b7b1264004891e9b771ea45854da79b4e04e20abc1850142055c09c4db18e021c1c6d84db99076210456d4db791a222f26dac1bb1b6722844724db18072158c25f8009125136be32d8dad892e16f26d5ca511b531a0c5274da791b22cc22adc649103216fc31686290e0a1c1c36f809d0ab62cca6d2ca4b06a228a26d1ca290696291a6d0c37f0c59367e41d8839150536766ce8d9f159a1a5c55e4d9f8d0e1a3455d4d9d95d22b2c3418ada9b371b1436380149b3315cc2be850e9b2f163c2c488ba9b2324e43d889549a9b0d5402282549a4b0b5c16d81e89a4308dc3a34d1985161e82659c5790f3d31c641a883115152f36020803d0bc12786419883115a5276e3848c70939b276c4e649df87de0ffc53249db90c6270c69249d9938629d46408a7293ab06840a749d1960e1ec457a49cd94fa24fc53149af935e2c044e4c7b115dd270e1ff8862937f2bd45228aff196629ea4ddc5810ffe1b3604086d08d931b3404186c8936f01fc03d86d0936720d44178a9281231d8c3b68af080a7024402949af8f561eec57649ab81de0cea4d4c833106a2a0a4d3c7bb14a9268e5298a4f0be629724cfc067029d265e020803f0e8d264e380821b0b9b206439985cd0659262e31a879e930b0fa41a2843c930314c4242497d83720d3c2214979860e0fa41a28b5e92eb17ac64c496d8e9a2e5a00ec99b0039259e4c289b692c725f44d9496192ea26ba4aec9a31355256e4c589a892b3267c4b04957934e25724aac99712b5254e4c08958929b25c44ab49459326255249cc98f12a5245e4b6894c8b4325e44a24095881a2f3201dc967127100a6014803a8063258c018401f803e245a016c02d0b41021e165809480a700a4029404f8052013a028c02900a101260448048808f0224023404b8112012a024c0330091011e0198046809700cc0254015802a021a009c013010d00460088086803b276400e49b7938600724d9c9bb003926be4d9801c9357277c00e49a9939200724b0c9db003925764f0801c92b7275400e4959937e00724abc9af003925564e8801c92a7273400e494d935600724a2c9b7003924e64d4801c80fb01f400e407b80f60072020c041003900fe01f801c807700ec00e40318062007248bc961003901fe03f801c807b00f400e4063922e018a004c9170011235648b88d4919b245c4664079928a01e244fc945113d249e4a2892691cf251447348ab928a22aa459c94d116522864a688a0913b253444e4901929a240244cc953113123ae4a988ea91a3254c46848c992a62322454c953115122fe4ac88be925b256449c491192b224b2474c95911d1231e4ac88c691eb255448848cf92aa23d2460c955119d210e4ad8842917f255c42148b792ba210a03cc8c100f122ce45f807880c722dc03148b19162018a450c8b300c500264508008913f227c004489d913a002244cc8990011318e1a68c629a2317dc6904b53806a2d4a59ac037166931263808d1096f720ec5bd405d8f9a01725f2c42317c9311e0208d18988b0d8c6874b3b910a312206dc03501b50bd604682f485e7023417942f7811a0bda0ddc08b037506fe04581be837b022c0de45a390762cea178c08d05e107ce01281f283e300940f840dd806a037206cc03501b1089601b8224844700dc1114227806e089a25ec0390979130601c84c0897f00e425f4499804e12622c9c08f0b2501260108048808f00840234597811e165a2cac08f0b29012e010804a8173008c05c45a18552353204ac0951b2100be0178c468b3f00bc6224097812e168a26dc04109b5135602084d489b3010426c44d78082135a253c02f094d014e01d8052860b025c2d040c3812e167a015c02b0185031601580c48603025418041cf812a0c12049c093039d075604981d4809f00ec0274051807601420e8c09303a12d8e0208b6281e700f407940f5807a03d2120c03f048108f601f823c81ef00f407b44a3805e128a063c02b018d0c0e04a830283a7024c0e94243807e090a11fc03f047d12a601784a8894b00bc25244ab805e12aa106c02d0419082e016820a841300b41044d39812634e26a7c02b1a9d33f62a68cfc87bf00bc1ef4c638bf6034c197832b041e205c63187449b2b07dc100828e9b2717ec6444d91854e0c0a6c7c17d0cfe363603483e49b1701340934d898a5e18f26c3c52f0f4936162cc85089b07134c3a34d818a5e1e7a6bfc1c708d135f64178860973f2e7c39f4d7b8a5e1fb43cf4d798a5e160a6bbc4cd0bc935d602681289ae7052c1ce4d71893a12126b7c1a1073935b6141839a917322e403c4d6b8d5a21ca698c4b71a6135a616482c70651359e2038d658d26218a6b1c5770f3d22d603189451169358634b85ad0ba1357e0bd86f69abb1aa42ed424d849a01e244ac8950011356e0648d59895a178a457c2f100c622bc47f4d578e021cbc40c8477097924764a9891c9aab0aec15c83289aa70a241cd4d51902e322248dc9591235353e055816f018935360f2820c9a97013408f4d4983ce0e6a6a3c7cb10ed3516107832c9a87087c38687309a831a1c6694d3f85160e6a69ec6810bb534ee35e88769a73065c0b681d09a6334c43974d37890e16142844d35899e176a699c52d090934c640985d4996f32dc42f4d2f81920cfa696c2d30f41))) (q (ReplayFast.packedGroup 6 0x25bc2ff884d17a2156c1d683af1cbe218443186931cc638ac2ff865d166222e403c85b716a223f44a78003000e1f043db85430a8e0bd43f386e50b8a1d6c6f28e0c9ccb269c52d4e638cba17fc2ad884d075a0ebc5e88e5f10c61a4c43089e3135a25bc730ce2b1bcf156c45c8e5711be150c6f34e5f93c626b44b7840308022cc45a887c114b5062e0c580a1027539760c881870209378638087510e39245e009891692b3004c4ac46618cc2378272dc8c101b1175e2eb85d1014a036272cc09b0b62174a72bcb511cae2cc22c3c5870dc5395e348855b0ac219846da86e29cab008c01080010205394e2d880a10ba539460dd84509c9f1e8457047998f3209e2726c20f18392f8634f8be09c9715ac2e84e198d3e30ba2adc6911c31123645c848d166103fe2ad8a6114be03fc40d8a5c9c931c0c52c4e4794b61f4452b4e2794b238263e78a5a844f02dc08340ff9076297c4f189ad12de294c51485ff01fe38243b3886110c630542b686810d26293c1138a4b1b4a092c0f681ef0b720b8c163844117e21b6c5238769112f06e450547699c8a03a452685e5092a12b427145b98bfe22e45988dfd1c7216fc2de8497091e22b405a88948497278c4d6896f1c3e2cc403c894f0ed2092c50581b9087e0ea41d38e1b016616e444b424b9c8a2932113c83b145203fc3b38c15149e218c34085ff044e07b40f78e2706aa368c1258a0b01d217942ef84ad0c2a293471ec49509cd389e41d88630d2621842b689e3135a25bc7138a0b0b6e38ae3ec8a5a9c4f20ec60a8a4f10c227944b88e27056a1f941638a5717e2291c1b180e9188a38ac19e4e279076305452788630d261a04430856d0bfe278c4d6896f166237f47228a4d092a38e42de4227886a20ec51480ff0ece305452788630d0217fc4f289710c4203741a183551b46282c0748e3d188a17942ef833d082a18547148a4d14ae1c045bb40dd90761d9c60a8a4f10c61a4c34088610ada1f2c2ff89e3135a25bc70f8b3100f2389c4a78769149a391450580dd060e0ca410d820f1c86295a06ec7671c3e1a4c2b685ff1076389406e85bf0cbe089a722c6150bbe03240748c73148d389e2dc88b91662242c44b830f013a02d41de838a81ff17fc52f883b13c626b44b783e708060ffc20083ef148e292c4108a551c7a282c713835501fe38fe0f681ef0b6d389e4f289710d22158442f86df0f961f7c3238a590f3e14a41ec88548b6f17fc45c8b311bfa16dc6abce390b7d16de05b80b3091b22b4246889481ff297c1f78a4b104229543b383ff148e100420183e70bfe20ec4f189ad12de188471f8e3d141603fc128885f0b6e16fc32f82270fae296a113cb3100f2386c44b88f3129e0c3c11345b79076204c2d2871d01ba16dc70c425188020ffc20185ff1076278c4d6896f0d021a44346885d1662228c527892901ba16fc2e088970dae12541878101149a355c0648d7714ad037645e88d11662236440b85ab01ba04040da8e1b0276389a07fc7670bfe20ec4f189ad12de02cc2dc889716621a446008561185e217c07d80ff14ae1f2c2b585d304a213a4527820f149a390e2668746912f390440c871d061a225a720c7070e0a225271ec3631c7a0cea71fc76707de292c1ff8a470802100c1f385ff1076297c4f189ad12de0e941be8e3f141638947208e430b7e191c42a4e4390261c7415285b70dc21b7c0b085611c35390605b80b30b72206438387051126242c1dec2a5077938962ff86910d1a22e459888bd1216234415283bd1bfa05840b28e250b7d38fe1b1846105c2093c107833f1c7b03240748e2d149d38ee63f85450b8138e62d485ab112938de45c8b31117a22644568dfd091920b60f3828c8e7303245e0461786e6185c4168c4501d2177c2f0833b067a1aec39c8415002608fa71ac04904a133263238cc89c6716945654e31954e0fa453d4e2f81d230aa716c68d191938ae71482390bca1aec7084c2b8c2a30aa714c23909a638423b4c76916ee388438187011bfa1efc3f34715892a1702113c5c110321c0c38387010e2a089c3f382eb049d389e14d838e9c4b16ac06e81009c4704ac3204e21892a1da42de881316ed387e15e82c7049d387623988189c3722e459888ad1bfa125c2e2448d8b5212342de4db7865635a46db80da9c33158436f4e178fa22a7247cc13b11f209e270acaef0f9e2bb2709c2810f41384600a8011007d383e02282529c1b03fc1294e0b95e236e63d48b088ab736e45308a5312de26b44f18a5f14a2206c52e855b1c13208452a4209856208222adc5ff0c92169c343862d10c604d420083850ab5381e3df85949c0b1c2c701c70d166538063e785a29bff0b844054dfd8cbe196c5a845b9902616e438e4dfb8fa2168a6fcc4ad184937de2d485ab112537d632d8de09be71da45bb4df18b22182c36f45b58b6a22626f7c3ef10c5273e23684c089c327f44e788ba89bf138426f86de9bdb03a42ef4deb8e1e37a62d988189bcf06ec3724de5843208545994de391722462325c64b1bc3162c36f4ddf85de10f26eec3631bb703a419d4dd984aa094c0ec82269baf248448c4dd585de25f26e9c4990172233448f4dd187fe0caa6e7cc8914e93736172880a9b97100c20088ba9b931c0c40c4dc7826e2d0a6e2c59109d1370e01c840110be15ac5c384be9b83) (q (ReplayFast.packedGroup 6 0x261617789849e3712dc6564f198b4a3c5e2f78c889d0f143474385109e2b1eec00e4f13892e123c5a1498f8f76263a788c19d0c813c3e0cf842c9e1b066c0e94f0b84361c2c1968f0981aa2262783c75d0e653c1625c84bb16653c0e23f84da9e030e7415583a2857f065c37b4277857e077413b4eff85de1db44054efd876606cc2214efb8336024a77cc88b10822a1277bc8351deb222c54249f793ee004c008895a9de71904322817d0a9e01aa1afc35f06713bc640c832b06521c2c06580cf16693bbe0ce80f29ddb15a4775c19516613ba619582c5065912be2d784af0ba93b9e3c1804d0a192d2e3848b4a9dcb004c00a803c9dc71a6c6174ee18d36217a76fc5a70c592cee0e68462852f1aa459d41db83b60a5c13c4edd897e175276dc75f14713b6674e8a3e9daf118c16682af06013b563d58b029da7199c3328dca9da3195c32c8dca9d9f17b47464ecd85ce10f2765c56f01853b26277847f09493ade75b8b309d8f1ea45614ec591861a8a761c4830aee1352760c6b50d62384275fc08f011a202a75ec83b0802198275dc58d1d7312442714eb79c82206264fc1cd0c26327a59dcb3b0cda3a2432081c5029e02b45fc4eb5807200d42ea4e93914a0122744c66d0d521be2722c8b31662250c35185a716a238fe2488e2b8ca216f2712c6131bd9175e2fb85d69beb15a42744def8a8e32126f2c6111671370e32e8bd09b43292c6a6c3ef1d3532ae2f884b70ed31cbc40985d08cc31f64430458b8f860bac3e088ac85d7198c1d7884c81ff16443058df10cc21b8c3318e8881bb037407f8a5b05871eec6f240ff81ba211444380fe84a30af4163825281bb297c40d80dc84970d3c124c1b90881037652f8a611076278c4d6896f14a628a452e85ff01ba1dc41288a4b1b4a0fbc6f78beb10c230543498a4f05d6282c1258249148d092e2ff82c284931a0407485e5095a208452a849504961da427386db04921102175c3ef037238ac22083a9074e0b8c5988dfd16a2162c372425194ba294c514883b13c626b44b7843514b6094434086870d261a443468a51149e0bac5058cab10c236843e88da314ae03a46a684d30bc9368652d87cf14b21f2c5058a4f0bfe20ec4f189ad12de1e7c2978d4d148e0b0e183832b1b6e16ac04d80a1058616fa6a6c3631bb6105c6d04cab87ce0ffc6ee8a4685d7294c2c88a5d0ee213742ff80f9008a187c66a84e884a316443b885ff107637d4651886310be197c74987d71b960bac1518d4c81bb297452985ff1452298452680dd0686368c1a583551416296c7128a0b1076278c4d6886310be0f9c20184010fa21f5c45e8ddb11a2293c64685d701b200146e140dd949a29745298a5f0bfe298406e8a0b04a20ffc5238a5b19563896340868d149e18546f64cab87de292c50583ff148e0d8c200840307ce20ec4f189ad12de217c3e887d71042379c45e8a551bb6234452787bf0b4a175c6fe85bd08da370a128c83b10c630543408e45149d037652e8a5314c203fc4468a5f107628a421a8a5b0eda32ac4108a5501ba168c3de88610f7e1a444f189ad1bce1004343869312de16dc5a881ed016e389412840dd8d0e1a4434989e3135a25bc42e87d91c7e037210ac70d042a1cc2655c5ff1076278c4d6896f10c6217c20184010fae2cc44108a550f7e37f46554eb3890215342524eb18f7e2d42749c83b10c6217c371840308021f5c0b18e929c570fbc7154eaf8f762bd2756c8a911613aae1f583ed16653aa636f81890dc93a9e2d385bc9d4b12bc74c4ea38136036a750c2bb04a539b673681bc9d3f1eec56e4e9d8f7628e274dc83b10c53a662d785d09d2f1eec50d4d97811e365a74ac7bb15593a4e6e08e6f0dc53a463dd8aea9d1f16b440c4e8d8b4a174223cc479097d3a2e24484c09d1306bc45d4e878ae20c12742c09d07213a0e2bb85349ce339c431e4e81919e09e273cc64f1cf139fe3d48b029cfb1b8436f81850376163c6d94e7b8be2164465081630dc539e6098862c9cef146c3194e75841e2de2739c04509cd39c60d086429cdf06ec736c8b311c939ae37185410dc139a611d87468c5f333c3174dc58e7a2baa4e7c4e9139e13aa4dec039006637144de4e6784362fc2731c775181938363e58e0c85870e441c58299058637f45984e618712383613887a085eb023c04586e481ff0dec07f89b305ea298214dc3ad05360e226e6c7d91b99379e2018401166137461838dd09b4310544f2461790c61004201884d0dbe156c1d6854311750bd617a8a510b4e294c343865d10c6368442642f594a60bd452e86171c1a218a17ac2f514a628a41a883551bce294c2ff865d13c626b44b7886110c61a4c42683ad075e39826f3c401080617fc32e89e3135a25bc42683ad075e379a72fc3ab1c5706e421f42f594a628a417a8a5d0c2e38ac43149e593ca004400a8013129938ae5298a2905ea297432e884d075e0eb430b886114a61a4434989e3135a25bc7158e5f1661383652986910d26197442683af075a278c4d6896f1c1a2d445988e2b10c1397e7068b508c2f0fbc52583ff148e0d94200840307ce19744f189ad12de21341d283ad075e118c0d586170c0238345a88b310d221b82706c7c51bcb207452a461787de292c1ff8a470cba27945058617149e1a342f486e085eb294c32e89e3135a) (ReplayFast.packedGroup 6 0x20ec69450a98fd61d1a798c3611e6120b6169882ca0c315dc8304feb83ca3faa777c0ad1ddd429e57b87ab15f142963dd8af8a14727ec0098011002a2512850c7bb14e9427e3dd8a3ea13b1eec550509b93f6004c008801512c536ee6dd8b04986330c44cb4fd3815a3f4a6dccdb91605265e4fd8011002a004c4cb4c0593f63012708c0131c2142665898e2d1591425e1ac8419067142561ff8bf098cb06c463250938d0e193436f505da02e4172848c4230671423e074835d0679423640985be97bf1a445ef508b8032053a844c6150a21421e3488c2ea10b17cc7d1508383ca082a7abcf5707752e065c08508a10307ac2e280b1063141fe32e884ca0fb08ac19c507b802e0312639c3e918e541e631d839ca0ef203c2df5075803612a2839c0cf020941c620c8c4aa0df1f946be82c520c941b60648bc6a0d70f9c4305069853e0a9422150678a92150c37245878d22161a832c7010e6138b62f48e2ca0c709bc13681e304192fee3438bfaa0c3120c26b505f8efa303282ec7d91015416e0b1843ea0b3196432b8b50a0af218c0c885d2a0ab0ecc333884ca0a7199424885bca0a30d241974ef385ce3bca5bccb790ba9333e6678628a09f3ca424c504d8fb210146be504b9146251c35250498f862d42811c3611a55392e2b68e4a9187230c8115047904a1e2244dc7e51af91dbe3b78045069e226a822c3b10879410e1fa8b66a08314c431e4b278eee2c9a81fc82313c940f63b28b76a07706bc3705039853e10f212ec34104ba0cea81bc14d074140d60a68642a067352411e42e58bda3e72108c2e50422094a7b4cf690fae203c42f5031904a2792817c129024e02a407b4f038a1e3c0c288502d80f223cc111502b893e40a63cf857f0909409e206902702de2cf2813c82500ca10341ac831906720e6c1ce81e702da082c12b845ea04b0f2c1cd4e3590220cb406a80d3065206444068731096e35a478288b903da229471a502390b61a92810c80f203f180c643501d94c62a4c6728a8a9f130cf47c4833aa0370f1c1e4806aa0331a3442f85d10ad612fa80bc2bb0cc1405642687c1075e22b22dac6bf029219022d9c5b30b69404e0b681509b4f0c3440c418d8c6618a40c6815d1b4d4046118873ea01f29cc3d58a74a01b131c3a1500b883a21ca804c87d200f1fdc20d887093d327a40098011002a258236bc84d0dae10fa802c86117d63e5415e8b30a0072a945488d0914f140067c2830911313ffe0318ffd92961f22501c3ff0b46280c1944ffb8b1e196c7f24ff9836e197c3704ff78f9a2962733cac11cce2a027fac84110313bce17688ba9d3311b474c400b80163bca760c00b1d813b960058ee49c53002c7144e118016384203ec00b00f926de00589b680f7002c03d403d801600f203fc00b00fd00fe005803e979b002c5e64041801601024cbc00b132d19de005867687b3002c1ec4b5980162d62035c00b00d53fce0be8173073d3fc641c869710bd3fbe15783029fdb05c40a7429185220aca7f5c2a905193bae2af8eea9fd307741124fe78d420fe44324fe58d1a1b7a7f1c4b91fc3147423e4fdf8baa15a42e941ef83de07b45a14fdd86c210346954fdb86c20cfa7ecc0f106753f5e3f78f2c9fab1fac4384fd3833a03d27e8c69719013f3e25b85ad19f53f3626b85e49f9703241a0424d849a102a7e4c0d10d3232327e3c2e903de093a739c4951ce53f16417885e9f5701147d54fc387663f0632c884c9f7f194c4264fbd8d3a218a7ddc0f106813ee615a823e9f6f08fc16d8d2c9f6b221c2314faf8b5a3eba7d9c7db19c1122e24587050e393ec62c2850a9f5f1a5c2e94847901e211c2de4fad914a011a7d5c4b109cd3ea632e8d129f4f108c4384fa587f222ea5eec83917b93e8e2d686830ba53e8632e8c849f3f169440c4f9d8b4a17527cdc63d1f3316043cf4f978fe21b0443b4f95830e06244314f93866e17927c8c2cf06053e3e1b180e918353e36074861317f13e2e21188769f130b6411f41c5838a1bda7c3c2c5057210f24cdc35b0671002e005899a9f0b0c2c2d58818931f15742cb49718dca157c2ca400f89122d0a006c0c9041e0cba005c00b001a003c4b88823131e25727c1c48f0b793dde3298f769f03169c32985be9eff0bbc7bec59110153dee212839a853b0a7421e474584621d127bcc1b7087d3c360908f0d0bbd3dde419884c9eeb0a241d14f739d5a011a7b8c5690e5d3dbe30985de9edb0b742184f6b851210941d14f698d3e12cc2e84f678f9e33827b2c86317d63b127b1c23d0e8d3d863ef88b89ebf101c195819310c53d7604e81389eb7101c067832a9eb31a1c41c88630c5a0f9c095839c9eaf22844864f55904625327a9c0d70ba5263e412898e9ea3228448683b49e9f052c322879d07453d3622a82649e970f141cd4f49877e0e6a7a3c2d106013d1641d84031ac930b63eb8c2c9aab35544054f438bda31fa7a0c44102c210f279fc87b10dd150629f854119093cf679d843f02c6057c63f4f3b82d2059463f4f398c2a177a79bc69f17bd3cd617e82de9e67073437c86fb0c323b2a650c68319413cc61178415067d3cbe2028d6910c13cb614487a09e570fd41944cc79076331a794c8190e2e16f2793c1b50dc93c960e684669e471a046474f218356047a78fc7050e0e224a78ec2ef049d)))) (q (q (ReplayFast.packedGroup 6 0x1ac4a686490b4e16f42df8495016229340bf80af03aa043c0888508a26317e452b818f14b644a4437887b14a60214897884f1042295438089e312de26b4523842314921ea452c879f1682144c52886490b4e21042de88190c62125c247830d061e04c44498b5ca253063c52d882122522952892c5e70bda4492895c18f14b6208452a887d225517e60c7882114aa296c2fc87eb224d4466215842913c917e60c7882114aa296c2fc8da9224d3aee1838e6590822db26d4c2c314ba063c437887b14a617fc427882114aa1e8416a89e5033e109c21586411492291c5288307108219242d38f288bf3063c4108a5514b602143fa886f10f6294c8978da914b21e7c3d08d7b0aee294439e87470c92169c0f385bd092a29343be823d084617e45244da99042358e3d48a548bf31e7c6bd85130aee29443a386490b4e210419b86290bca36a20c7c18f0832292c214842b13ca108c5248a5f1cca2f420c7ca5b14be0f9c52391311ac617e45248427084a104c4f28a4b1b66063a742c21b043e07c20c7ca5b14be39943d58a5922321eac52c8a4913c625bc82a87c10f3e1e8445085130a5e14b414588dd14a201fc2d386310c5202640c781389ccb296c323865314a22d0474045f99ac617e452b8a47226221bc52d8a5f07ce278c4b789ad060e1f0c0ae8bf10656292c1108883083a106c52989e5225e162c17585591172064c067865d1cf9358e2fc8a57148e44c443782c314ba296c52f83e713c625bc58e834d11061074209841b1416294c4f28a490b16156418387c31d0a1eac5278a591ac63992742c83512de278c2c582c314ba26b432e85a51e861eac40c8a590e161c343d0889304e23a12732c8cf060e20d41618a5d13c626b42ed85e50c2a032452683310f561974110821f04f232a445c8c63831e0e422fcca47226221bc1618a5d14b6297c1f389e312de17e4441841d0826106c52989e5149244bc2c582eb22661f0c6318da306960d3475d84ad099629342c88e649d771cf43bb88269ccb278c4b78ebb1ee613a2631c307226615644f1896f135a2fc4195820f0e8e12b426984cb149e29345b380d70b223aec45c84e91162085c45480468bf3291c898886f0586297452d8a5f07ce278c4b7888f14962c74369815d1492109c21289e5226644dc73284ad09a6293c2fb8db31d763cf489c88a105de23942208827058629742fb85f918c616940de80d70ba944e651482c314ba17dc4f1896f135a22c445487bb14aa1ddc39f8c63041e011c19484e7102212248004db387620bb421e44938b1a124c27145f9858629742fb89e312de1ddc51485a520a63cf417785d50bf2110421e80d7037a0ec46d94e658586297452d89e312de1cf43a3820f06520cbc4088817061203242f28a4f0bee1f0c73287130eee28a482a905305de22c412788eb03e544de52684cb0e7a1dd44d35133858629743a4876b0e7a132c526513194b6297c16e9133083a44c289ac1cd0df944ce1618a5d14be2c7452582dd14b60f9c4f1896f02ba2924213913193ca1fc4740c7ab14b1057641a83ab060e2f443e18bf107160e242a4815d0f5622b47c381dd1d0144be52982c314ba179c30689a30c12177c50585db149a039c26489e4a25b4004194832b1032026c0f088929ebb18c4314818f1eb944664199118a25721bc894c7f1224f1ea452c51258bb6293a891c41d08362792890c5a516c1447e35886b513c90b0e40f82c314b54476076807aa237100460551199b02294288bc5a3149144562d38a50a2270ffc523511187fe0c1c198510f81be01ea886c0dd1491442e1178c4aa21316942d38a4f0d7a2942883c1b11b2d4416116826aa20703b40a480aea2031eec52f50ff8c7a294287ec7a114b143ee35589e48acf218c42f86290592159c62650bd8e0242f287cca49060e291a87bc54f0a6943d62f486830dbd0b0e40f881b0586297a879caa121e31eec54d50ef8c8a18f40b9814ea1db019433f50eb951a1eec54350e9815a053a873c9fb10e642cc4374e5f9496291c5058a49068e0fa472f50e5955e332e3b084950bfa332a871c74f0e962aca870c7bb14b53b964fd80111dc93fde52d8ff714ad13de32e8653159913c627884f70aad437e86d86450c7a05cc86ec5530cfd436e2b7854b060943662f4874b096e125466550d787be191431e81730aaa19fa86ac22f067105d60e981d502ea013409250d38e023e7a868c2d50f41433e1079064a19b10a486350cb8d8a43263f8886ea18f1fcc43850c585ba1ff2861c6c5218313242ed50bf8972330285ec4b70e9e1cba85dc9fb00260054008895ca173136c85bc50d0a1e154425450b58f3e26ba859c1a316c542c63dd8ac4a143428453750af809a09ba856c2db1c21410e07885de9c2327ec7084dbb9b762bca501c9fb0d8e366c009801113d200fc01e834093271d444c947fb860e280a2c5c8350b151fe61a390428cf71fe404287fa8cf319e4033867a9caf20bc72b4e7d9b8239f2800c815200107be01281eea0571d6c5ad4f0580723c1214dc8350535276641d89d88a3f147c8154e6f811639ba270c99109c1349e41d8d269cf317bc7e442eb906a0baa6d8c8411cf111ee23d8db09bd720f46f550ab8b0232ca63bc70918ed3c6e3aa8f1a9dd7023c7754ee390723b8a776c0391dd9270e41d89c29a53) (q (ReplayFast.packedGroup 6 0x219289dd137162620cc56d5137905e20e456c5133961620bc586512f8f4a1e7c16b828ca23f27ec0098011002a1682881c3e921ff0d2466050fd85aa0a32874c83b105e10344118a909e0f086c7834ffd8aee120c2994e45803614b41474e0993f614a4035866f027e1902096cb51112a02d409680a697131df45c44da981de0d0261fc1f91a492dce00c80f48fbf1fdc43b47b5833a43a20eac2c314ba278c4b789ad07ce063c53081d50ab21ed44108a550fbe15e42bd857716e6293c2f285db0bce30fc52c852f14a220e42d3886110c61a1c34e8a530c22184c5268a0b092a16f432a8da90e8e295c38087e5207a0a8c7224da981920f9c1078337148e0d341974c3f831e29841f3912e96e707543ef818f14c20f9c5ee8a510a5e36a23efc7b503aa063c53083e716e629443ef857f0afa1e7c31e8a590cda20dc7d98a5314ae30542698a4e8fbf063c5308c3f149e296c3ef87cb0f9e1e7c52c47df96e629443da818f14c20f9c43287df0d1a19b45294c3f96e629443da81d50106063c53083e70d7630fc32283990f4a36a68978a5896e7063c53083e7107221843e5879f1c4d1f7e0c78a6107ce218443288390d0243fa3dac2c3031e29841f38a5f105e218c3408d7d0f9607542ac89e312de26b43da8a590f3e14bc2bb8a5117ba1a1c34e8a4f14a6176c2f386110c2629344138a0b0b4e3ddc88f8f810e2602dc82982a51662018c3ec8ffc8f6b063c53083e714be38246be41d5831e29841f387b514be35f43e581d513ca0b5452d87a11d0107560c78a611b520b0c1f387b514be20bc431868714a21a046be87cb104e2dcc52786d303aa068c0cf85e50c8a190483084830a9e19fc29a802f02f61e84881894d0516079452487250eee03723dac9fb1b522dcc52782c314ba07545268603031e29841f3882114aa12543da90210b7a171443088630b4e02c43e5868114a21f7c4f281a3033e44c488185e50c8a153c5ac84830a6a384c4a647df831e29841618a5d07ce208452a81d5149a1ed481088610f9644ca3dac82114aa36a40c78a6107ce278c4b789ad0c8e1924528913113ca0ad416e82d50f6a1e846fe8a59106e33843ef88630d262cc26d4cda914a2294c87e88210cda295489889e505ba44ce16a87a1225544c60d383bca1fb36a45288a53031e29841f389e3135a297c4178d7d17d6218c3e5868114b61eac3ec8a590f420b544f28181033e228c3208947226e1a8a6d4ca53058629740ea8a4d0c06063c53083e713c625bc4d6883917ba169c5f5886110c6293c340869d21fa27946d481a30c26179450584ad2262297c4138f811eee414c88f8713016e0a945988063226544c61618a5d1042295466f880114b5337e301876519bd43f60c78a61058629741f3883910c61a7443087cb17d6169c5ee81d5149a180c4f1896f135a0ad416a8b31223e297c4108a55092a16f432a8e450f6b1ed487e511f8b4e3e047bb9053054a05945a841d5a23e293c8988b7314a6063c53083e717ba294489b81d5033e279416a818f14c20f9c89790fca2731dd439f41d583aa190289bc9fb058629742f6818f14c20f9c5ee8a5113c625bc4d686470cde19b43358c8500d6297c4138293105e35f43898beb10c621342a386a11e7622b403188b92267252c3ec87e10f9107560c78a6107ce1a040ea886305aa20dc87e513196e6294c0c78a6107ce2f7452887cb05ba35f44f281d514be067c3368640a25f3824670512d828a0e825b9c18f14c20f9c5ee8a510d1a3054432882f107620dc3e58a5f1492296489687a105aa0e645b989e4a25b27ec5ac912985061e8288fd11f13ca069c0d185e5095a133452b818f14c20f9c894882114be20bc5d18a5aa253063c5308a55184a296a88fc18f14c20f9c16e82d905aa390c52b8fb321f943ee3e88d7c9b53279488f81a30bbd2c761c1862c93471ac486047b994b61e5e8808a548bf30d3452343bd833e19020eac1a721f5063e0c781d50d8229442fc8a59107a1b1452785ad05861adc4d18a530d020f9c4b789ad0ba61ee421a84190826291c52480d5060e36c440c8deb0e221e543cb889d0c520e24486865d07791ee60c7868103aa1b1452786c114a216b41618a5d0d6e268c2fc8a59107a294c1f38a4b1b5229242118a47163a1ee4892ca550f52296a3dcc5d113c625bc4d6882114be19747fc8d130b7e1ee43db846d115a44b44584da9831e07543608a511b5229544108a5f217f0eac7bb4da9831e07543608a510d8a293c2d686810d6e294c6d882c3134617442fc8a59107a1c0c40c830d061e278c4b789ad0f6a1ecc456889308da192468945f9831e07542bc886d0f3d07560c7886d034e279416a90fd2232291c0c781a713ca10945248307107e17e40ea8a5e8bf3063c0d389e5084a292441f9119148e0c1c8918a4b07ce0eac1c48797221220620eac82114aa44246e4418f831e208452a81d5224644ac0ea9119148e0b0c52e8b1d1b520b0c52e85f914ae063c4108a550e9a075488c8a470e020f9c4f1896f135a1f2c16e872f13ca12b40d18427224a17945248a4f060e16945c690be83ab063c4108a55225244ac3cf857703a944ae8938a5a83ab27ec0428083225644c418d842d031e44a4437887b14a644bc4278851104229543cf87a11682436c1ef85230a5a0e64141828b14a2) (ReplayFast.packedGroup 6 0x69c0cf863ea4d3005c934527b885610a40095277a4ee0374875527982de053a932c7490f02037453f8a9315022a249328a8aa4ef0374548527583ee07a278dca57149e296478d8a4ca49b1c7c92652738f562c3a938c5a5158949be3d58ae09b3710646cd526d8b4a2a02935c50109de176a926d24d01060f7c00b801b0952019c934c14f0c85499e431925ea4cb12dc63b5263905e20dc582526195da1f6c575525196264944574525f93a22c4a92ecb1315921a34573525b8f76493e9278abea4b32b7c3468ac0a4af2c34562868d15c549563d48af699ff33fc576870915d5494e4178831160d493638f924c9dab3b5458452518cba16f2926c3df2499493e3468adca49b33ac91f924b90460752924c65d15b93b1e55f8ec71589287e50f87a91435491e92385e90bde2862923cabd0c022852922ca5f24873a0452d524199d648fe4d78dbaa47b2c1491dc7a915e548e652d92379ac6296291acaf116121eec58752338e3e12a2778c3cf00d538167788819080a3812918cb35065148be15288ba9e2b3c5449c522d80d648ae294879ea453406c8965227834606741d15225833a02b407b522395fa194c56843e380ce01a41f152218e9a419290fc5ff0bda2ba43548acaa43b0fec1fe8b30a43708141b58318a38b004c8e2521985fa10542334e35904629825c3c21b20ca15ac4088e35065a0ca46b484bd03222e1a90bcc850b7a169c55d52158936142c909c54b090948460fb9104a41f2094537520d85021e92905c5ad0d0617cc2e852098fd621da8e8c22d23a1481e39e87470eee08f2902c0ed0bc9480e3f58c0ca403080418c4f73836e06e47b951ff8f5229d28fec915081547ee0af8e6ea20f441c22051f794ea1eec53c51e78eee1cfa6e3c1311b8d377e1a88ddea3bb0b6411e51db87be142a8dfc42b0d7221da501ca8b10db1eac546473b8e761b14436886b10ce280c8d5c23b068247642ec8d2090db1cec36286c710da21c4214899690db1cec36287f710da280a39dc73b235647da39dc017237e1cec214842b23591cee8df88770e7636a28d5d1ab10ee476c69191dd0bc946ae214842b10d246ac8d6899700fe479c8fcc3370e8d47de609911910e547d60748363067d47ce3d58afca3e310a42158014a3df08bc19f51ed8f56297a8f5c2fd04c947a63248ad0a3cf005426786f0a3cb10ac0758340a2b31fd48ac51e38f562b228f0cac523bf45a455f51dd89a201028edc0f1232947667dd83411b5246548e6803ca3af181c3018a129f7710ac7dd51d589a6311c20f8421132d474e8568742a3a31ddc3a151b989a6105c20a91b8a39f1eec58951cd89a21d1a8e5c361178d4726206839ca38f46f458651c5802200544ab51c38b02069c16e8012a3830a741748254844f06cc11351bda37a2c1a8dfc0ef0bc946f63d48af4a377105c6028359082a3b9419e51b9802646b28dbc7ef0fda3b928dac8eb116128f63d58a3ca3671b1c078873b0bc946c6298912ea35f0d6c69551ad89a2134c0088040a35708e400987f51b0546a600a80110026259a8d3c23b1c5217928d2c3a91b2d468e44788729c472f441c586471c45263e273898f09d546863d48aeaa33f1eec57e430384da09ac1568302a33b1fc443b519b91d21f0c0f9519986b643528cbc2ad060145f6564917d158546563fa87f71dc9366e447886e8de3366c2f241d3824a047c0b681d30de221ba704c6af1c11464e16683009ec31f847b04eb98a823ae28c8c363183510de2f9868d105e197442684371829463e30c908f01d2376c6228bb518094636329863087a70f4c1e8806aa317083c10d908f14dd4626320863d028a14a40355187879a35b28c2c87b17d1460e8c18a11069228328c1c353069a299277dc6ff1df61bd28c0c83f107a2a0a87ac64921e945fe1199070a2fb1eac562438d87220e34186830f075e0eb45a1517b958a1f44560505985de092a802c84107560fbc5e8843f087a195c32c82a116a24012768c8411d7a41647688ee18fae3b82768c4030f86210476888b92029416675e87c31082218c5f5869d11722cc482c9014a2f31eec55f5177809e14228bac43d05ce0bbc401822304f21cc440a838882bb0fa40ae5173850e004a8b8c7470e7e1dd426a516f8fee21c21e1c3c3078201aa8b6c775186145ae1e783cd00d545a63dd8ac8a2cf103419c503990c22fac62642a1854a40e214ec2a1053945961a2830904263caa5c9c62113522e4a4fdc9fb14721d6c57549fb8e9a1d9c51d400b93f6002a760c9fb1d8138a64fd8e28802727ec009401193f6004200ac9fb0029366e4fd8d9a988f27ec623467793f619da1ecc9fb07b12d664fd8b58809f27ec027405193f601425b1c9fb16c501ae4fd806aa2c70a947a8516190422074587515f858629744128af0a2bb16a42d58b34a2b727ec1cd839d05060514035515989961d0264ec367193932fe2fb8cbea2af0d9c6ed495993f600544ac4d0193f61b043618d00a2ab21c48568340a2a72c341fa8aa0a2a33c1c40a832c82bb0d240ae514f8df21bf42a980c2a03727ec80d514d9af6265a8a5c3e902b945262ed85e50c2a03ca48bc9fb002a245a859c9fb067a1d0c859873ea28f15ec8a2c645172a18f48a1c1730f694506212839b05ae21da6b7c1a71add40064089000a27f17c4628513d87ea))) (q (ReplayFast.packedGroup 6 0x208c91c445b8cba2b7a15fcc750b3e116c35784a50c82140427f82be88b748fc63a8e130732116c34086ab25e21e24960909d265947de8fb8a6ea13b0b4c9958c4b250e4a2c431909d1a9a4b1298bc79f05ae1e92978d317247d116e91f8c751c26167c1cc84870e921294978863d0c82140427f88890a5e14a437b816d08b6115c22e806b0f6a4b4419d827d0f420acc3e587ef03d64a1c945886125e64c6498fca870b4629ba709c59f0d5a2d04252863d0c82140427f85290dee065c0b692d11af34c7c0354c75a47e0e6498b90d71af24cbc04180810d7e06940cd87ff1c264ce463a89b3110e1a043d082ab054e119499b533981022f8a709c6811c261e84416834126554cde9438863213a3534875532fa47e4c5c86b8d79265e26ec6c086d0a65b4cb43d0532fa47e4c5c3c384ef0a02435c6bc85e10d024cbc077932ba6564a1c99ad3310fa229d4999c9c315194cc654489c314e14cbe91f90d71af21aec960868100fa4c24996c7cb26574a1c945885ea65309f4994807c93ab167c25483df00ce01a44ea4d79a1ae48fc98b878709fe13bc6bc86c30b3e12a41ef80670c861e7c3f992d0a65308a40f44c7595222c2c5648afd15ce2c4c41d87d118e94c9e0fa81e8a60702043ff9302a64b02043ff5323909a4c8641a90eaa63f1fcc98ec27d0f414c6e0a4807aa6331c7438090a49e2b004c78a53179af6167c25483df00d21e947389173225d3d8e117833906820d9c7b153158fee08c43a3531391121bec0cb8092a13b3acc84e8aa4a6232cbc56e530f8af633f2986ca7d07ea298a985c3ff16bd4c268b987a093ab190c4ea8017225d4c0e09f8149260601aa983c21b24414c161ef879ea607384c03d530187d229e297fc33b067200f411a8ee4a5fb0db409352fb9046443297ccab715fa016c56452f784760d0297acae50c02288a979ca9107fe29e2978c50109fe1bd2759ca8707de2a6a252ceb3094a4bbe2aa863ca5cb2a441f78aa4a5a300440a752b39c223b941a0527d87d22a6a72fce5f14a50e6638f83988947128c3e887cf15ed128e57c87db16010e6693e92e50732128c947c81b247d128e38f84a2979b0b5416782b2894749f497284a3073312043d290d1165a0e6432281a72565128e25185550956140494a92e508fe120493e8647090e4a3c91f866d25a24bbc33d8bcd25724bc420780150d76160a978cb59079a10c416a85db0c6e0e825e6c41f179a4ae2977d2e725714b4695c92d10bb54bb614187a4a51f069c94752eb9dde178a5e6c4210bb61aec0098bcca5d31af49738b6310dd35e636087f11af14b9e35e85daa5cb128c971c71f0b3d4b8686882830f421e9429787fea5bf068c77252dd85060aca93ec71f24f94b6e52e92d9949e4ad62d292b4a5af18d43cf85810ffd4b561a58b5ea543006429892a0a5a719bc03552d1834e1aec602801505ba1d1a967c5a5159121b6545886d15214af604192bc9e373c6c52d52cd85ba21ba965cb1501ba49b42de52c983d201f2963c6070bda285289ac88322694ad62f685bc92ab1eac4aa52b38b02005293ed27d09464ad431a92b3034e167c8558014a58b43ac5484d878502361c00952c180264b02961c3ab14954b0685d80111e294afe5438bd115353a7e74f8ae6a57b02142194d91a176005400980111b214aee3a38cfea51f020c0cf8cfd0c8949f6251848707be167c00c927d247e1914947866d0c8e1af440d92b9962a4ade6428ec6a5074a0c57552b58946167c1ef80192543191493ec173033e053a251c71f24fa128c1ef87a50732190a93ec71f09460f7c93e92b31f360f7c95052b385ba1e7a251c71f09454ac60088579206933965828a7915fa339452152af949e29245238a59170a295a72ace55161d4ab65838b12a03b2a2480e8a2c9c4f389c53052ab95121f445464e6794d2399c5194e558f562c224b4ce5512d14a8e9368a811b26283a583cb070f562c32925c08508592f3635d801500222f327b1c0ad01e9128e92584a2936f2f344db4395872a21523bdc77b1ec54986008801c9a2b3c544ae44a38946345495183e724c20f7c31e52a387be49f459f92a2a54b086c5a54d159a2a0f7c1f384250c7a492c930c68124c134561ef8d15254a4a3c31e52a995164a9e54387a915194a961ef927d167e4a869508642a54700540088d9121754a8600a8011133e12a268ac3df0c8648fc31e8d15251f422c34083e7251d422e845883b106e2a2a845ca93107e2c1a68ac081083621ac42a88231a2a05c484584a8a53f02ac93c529d98e22a4441f8b04970b0c1c2d28b849dab3b54587529b8f76495a94ccaf10f762c2294bc60315614a5627f8551095549a6277847f094d499e0fd82b2a4c3494c933524d85de2a6a251d24d003649a4930872325224a54009814b034e18fc67e85290516128c3d087750ffd4a5616c9293850a07a2948c425084e004a930d269249a006c24383df094e13bc31e81a72386004c69081a7002610941428c050d0233ac1f3874903d207ac8e38cff0e3a49844324395872a190a947c863238d4a365848e7f15e14a0e92a8af8a4a7494c94152698e3e49a2945c9b310762a42944c86310c2495c3e89258a1a30b748685269803612a41ef806724d14a1e5899285a4fe2bd2941d26316254a06589927f8f762c32934d26924fb) (q (ReplayFast.packedGroup 6 0x4ada709c71f07be0afc2aa84a906be21fc3228b59252a3b241cc83cd25da052c3c4867b0b06005417c937a90ff1c7c1af839924a2384c43f90d6a4a31c7c15f8555095200642558501252a0f7c764835f0c8e0e6424390d70c8a19bc709877f06d2053c0cb86fd110649944ec92349c270afc2aa871f09520d7c86b866f07be191400c8369029e020c366923e86d30afc2aa871f06be435c337806b07be0da25a7cc85157d277e4ef8e3093b34db45e8936a937749c42de477f97d21bb4973477ba6022a423bcc041007a178a3b9c7730ef212aa31bc2ab0f490d7e31b82bf0c6a0d7c35e86bb0ef61dfc3bc86cd251d1dee15f85550e3e12aa31dc3c3073d0d7e31b881b06be1b0c36082bf0c6a155438f84a90c7600521b4d2ed247d0d7e31b881b0c6e0afc340855507321c7c3bd8369095212ac33f801b0ef201944dd92d7051e3fcc1af4781a2d22b123bdc71f057e18d42cf93a10c774c5c91f4637a4a24d7435e8399057e18dc31d8b590f021dec5a7847f0e3e422c7098681238e276442f87cb1cd1384e3408e12a72b2b745a48ae2a6bb0afc31d866d162a494432384870e3e4ada5a7c3cd169d18ee928863a99cb2c5476a935d19ca4e52971c603155d49463c0801b057e18d42aa8487165a2d147cc93170f964e843bd80150d86494489780650cfe1b3438f84ab0efa4b2e323848710464b2a928cb150d861a04323828316b249447e29265a6ba2c3a3c0d2e3057d0d7e1af923e8ef71aec35f801486bf006c3c08773047e12743bd835f24c94e8635586af00294e7e32e8a6ca55b1974570477b88fe006c3bd92ad273b494c63a539987360b2c230532d86c24cb4625527da4fa2a1a15fc2bf09024e6438f8823246648e29cdc2d305ae1d1a9ccc2bf090248cc31d5315a62a1e329cbd01b104d4e566b592b515894e4e54d893f14dd4e363018aaaa52f2ac457b8ac3252e32629bdc27b26f60aca590cb2106920d2c5175389854e0e6a9c1c27b073548ce7388f9b20f34c5c00a463b8e3e48fa2a6c733102644fa15fd383057e07441cc92330e3e41e49c6854d22d618ec9c593891a2941e615f871f073207449c192330c763e6c83c90350d9a1e7c43388551a2941e61cc81d120f248ca31dcceb0c764d429c5d38d0c764d4434083a305060a24035817927264e2c9585393928a00744ab895d27231f447e2538fa0f21b329c6c643072e1e929c5c1a5015d4e26361814d1ed64ac26bdca7307ea2a7a15fc1d107324e0c6bd8fd7057e0a2c009814b07450afe38f81d1057e4e244a652338c7a1534919538987be40d29c3cb711a294e162be85810e8d4e0e38f82bf24714e063d48a9aa6ff09fc0f4537d8fb633d29bdc25905bd4de68a98a74a6ef2a741fa8a70a6eb1eac573535185160e8a949c7a9153d0afe97182bea4832c545798abf2492321215fc1d1057e1c7c41190352482345277dcefb04524b0293bc5ed15813bee949801299cb1eac7d0488199d601fc366c79f262e1ffa15fc71f07bd074615f881b03a1129e3d48a8686d30214366436584760ce20e8c71f03a20afc25387851df649dc77d82bf0e3e129c3bc84a900ce0f7c2cf81d107320da49a88365250e20ac94592ae86cb0d949ba43699df60afc38f84a70ef21e1428084a900ce0f7c94a859f03a20e64415874906d24a1c4408ce486d30da49bac33b0f6a190a77dc81f057d32c652d8a571bf6291a501ca2916b6291a440ca0314ae28a45258979148d20ae98b8f9b19610da641583691df507460e8881b057d0f8e7488af886e728e454d897914dd07461cc82bf10fe121c38f84a9094e49a403380690a021e1497393751102207c439887107c61b0c7a3846108ca0dcc0e8537590fe4dd440f9377150a344c54053779d3e4ddc6898ac8a6ef20d49b44e9f9d3e2b8a9bac87f103e35ac74f865d14bd4bc69788ac89ad72c2c32e8ae288b7116c57e487f90fe35aa15fc71f057d4dce2568c76a6e326cc426536f8fa2331a9b6d2b515014dae95a8a96a6d34d944265367a5ce34ec2bf84d6999b2bf45648b0b15ce333455b5365a58629229b1c84d26c3203441a8a7f1512016c540535f81ca3b929aed2b515914d6e4068835145a2a248158a62a6b320ec6a68e1710bd4d5e6638a4aa6ab034c6e8535383222cc27d0cb0515863e8457053439c223b9419f49d993b24d0c54553518d5249aa9a7c0ad007938c67188a92a69b2a4432e8a84a4a338cc928534b95120fbc54e5347834a4d1a9a4c3f514f94d1e0ce863ea68b4cd442f534399022a32131cfb504c611927cdc52f1f354c2e183834b26154d068b992c8a67f45cc0f4533d807a00fc7ed4f998a5e3e6299dca850d1a2a0270bce17154108d611a8fb6a607020c98186bf0c814ce699b86af2606190299bc52f0d5618f2964c7a1215a4b243ff52c7949a294c6668a568bdf01441ba8264853f0a7c405438fa58e2b1c2f78a2285830e3c1c582c104f14cbe406805a9af300440a18d78a65b096c22f4e67950229a454b83e91ccd4cae11a8340851b01940a1807d05194c666e089f4a5e3197455e51b58e3a1efc0f8d1b503e14a8e55083e914e949362e081670b7947fe9268a38a13b035478249d5a546298a15fc9d5057d02a6054803c93ab167c1ef89d50c79384e8e38c758946217a27fca6f23fe29ca15fc2bf094b) (ReplayFast.packedGroup 6 0x11029eac82314ad4f4e00889169de3456c8c38ef0a7a30bac6e553b18f8a4ec29e7d3190bfe27d29e6c7c51f494f2e0dc860d20cd4f2641189e29deb20ec77a53c7a30e2d6270fce1f1afa0aec162824ea78b062422053c3905e1a4434985ff0cba22e472b884d126605849e0c5950dc93b4e1ac84c9098a46ec76953bf905e1a443498b3116a2198c1d9884ca77b08643f29064a777406c8ad5265892e152493253b987a61034813839b276f0a0c035505b8766416c42653b5807200dc39953b38e021f148378b9710ba0654832872f006e15a441793af1d894c065ac9188a10703bc98050458a52155a174c2e9208937be41789cb13f226342f693af0cca37ba48ac06316a224dc59885951f2a1b8a204c2a92105028e64785ed1f3e16940c880a30ba20c8c03c8f05122a0c3420453b18bfe197468f861722c621327d2d0551f494ebe35085ed16622d4462fc66718bd16e634985b898bf3cec42645c98fb620dc9108c771f66317c2b483f7032a01e445e88f3124a088c23b81df103111de2b485c908ee12f29d6c3c510a94eae0cb93a982da024a9d3c40d07354e9651c8b5b14dd4e8e0648bbea7431314020538f8f6e2d42853d0a715f94e368dd833aa717180c53f4a0986a20d4c5044635904218d29abd357149128ae53a8a2b1bbe29929bdca8d0b4629d29bcc0c9067918d631a8fcca6db199c33288ac8bbb18442ee4ed393564bfa31ac6351c25329e070803c8c6b209431a4a3d8e161cba4ecd00f069628f451f46358c6a4a2c43f8749248a276426e878314be329c52480dd1da61aa4390902926813b4e4d6896f13c6297c52d928b149e4de42f685a50802100c5f087c311723b4c80a5341a682444e2f284f90bbd32c63e08b50994f296c87c8da3196226d44f58a89145a298c3e8902b043641347af885f0e160cb439a85cf0ad2329a4ecd2450c6a21fc3c5911326da1c84814878b25161d249bc83e704ba4d0472382450636276442f534181de03c401e93410a5e3e6487749d993c626b452b8a4d13b2293a9b6d28b10fe1d2453f8a89151a1f4439090290c06218442f83e70d0209740648d31150203bc07885a121de14bc9a051138c6a4a2c9b6911326f1276634f89d8a6f3391c430536d8c6a29229b5c2f11015330e2fb84b7198634c29a1c07b12c601f41ac934289cf228c49b84e68b2f064c2cb49d9896e276402d87350802100c386902ca6bb079c7db5313917a4c3e3868f0aa6034c2401e52fd86aa282a750c2191d41165e0c4810489cf139c274853f0b2d4be61078338a5b728b41a58a62a5b30f0c8e452d3a56244cc4178afd14f22a943e8913ca563218c42f93790fa24dda8e2c88708d13fce44486f50c324c4a764cab70cba2aaa6c8d2b116e1255e55b84b7159118d64108634928b108420f801291030e8c16f814b002518d601792cb110218d481489571b223e644a290d1034e4712440cceb05164b4c294852f0f4207f403587ff028a43449a84635904a4b2c4408f990d9a18d4298894521a2069c85192b1002600743e88ec8928b3e6436685310c6a14a49c5938e91034b2c0178749128a2034899882f15fa1f44398820f20523644440895d0a5214bc1458ff303d1251601792cb128a40a46c8888125b214a4297828b1fe707f43d0918900d61ffc8688ff29b2305347808b710c8a4b8486885290a5e01ac6c88010a5b300bc814894c928b4b4c4a28afd16161f4443083e71e022574814c531090a1e7c2bf86cc928b4b4c8148944a5a733ac14581e90a5e1e8416d87fea05307547804945928a14bc814807e928b1b34298804100f601f401e8945003a4b242f287d10506259c8c48cef0ee627da965c82524894ae626284848a4b190431e81450a4a01aa95bcb05195a2c2a780c14d16e23c041ce86450ee605f42a7867ea4a33c0492852958dea115c37b525180160e72876c6fb0a0a1be27e6c82514c13b263408fc52175384e4128a5c9b23068c6c84959802225626c8c17b015d33962d28cbe969f0a0c59bc773231127664308d7d101a4be24ddd0d11aa51dce33592d28e6f20bc52f47238bca039c30f471fa0c21792281c0151dca3f321ccc7e511710d7e2958014857f01a487642918bfe4e320e8c2b107c900be43f802f057e15543b9402f90fe0d7c15f85550c8e0e6424381d12412140c336802f095649ac95c402f83a20d7c1cc887f10e6140c43e82bf10a62d649048877261e1fd43ef87230eea1ddc01781cf00360da41484503873221fc1af81d1241221dc98787f50e6e21cc3ef82bf0c8e1c7c2819145090e48d4672926511062762281c645029636421b4c015029619120e8c87f057e0da42aa871f09561df4336850303a211fc339835f090219143da8019029e2eec9654503857e0da43368b5906be155432384870e3e3b241ef84ab25da14042ed92b886d30d7c15f85550c8e0e6438f8ec906d2074400c84810c8a05cc3da814f00d6065c5dd8503168a0aac1538487252a12ac86b92650a021bf496d888908be0db41c789bb0f762d3a281c5551d92120432281730f6a00640a78bbb032e191c24392950956435c28085030dfa48d495b888925b24bf41c7487f90fe206c15f835f10fe0e6459b871f07be0afc2aa84a906be21fc322866d0ce6006425585011d92191c2438e130bb6053c58a80830d9a))))) (q (q (q (ReplayFast.packedGroup 6 0x2bbc3e88af30e9226ac5758aef0fa248d45798abf143635f41f386a10d3e1a046d08ead150e3af43e18dee9d5b0dac1df9027270e3c04a014da18b4a1f446be83e713f22634537931f01a6350c82683bf073a0b94782812b061602cc05349ab86d61d240e68619009a04a409385ed0b4a02c406485c105ca121c2568d7d0a1236841f3859d04b60f4c22f473795e620bc5758aef0fa2217c52a836b0c221aa45758aef0fa22bcc21a8d7d07ce1cdc756931f0bb626ac26484c520fa4d0a756c36b0d520efc9c3839d1e0250ac18c47379afa06541f3836b0c22171c4e589f90da618840e6804d1f1a049c537931f01ce41341df839d1d8a3ab42ac8ee48147028c39b4ead85fa0734026812908be103c94f40a3812618d491a87870f12028c7568b0b0fa221fc60e885f10ca498c94583e7205a1e0464791eb87ce083c06483271fb629e2816d3df27d24f9c68a4229845247aa756c0a31616024c31a87870f121d2443f8c25183a3ab452f493d80c624f43344ead841e15a4256868116161f4450289a10e0248d499487810b4a1a842e784b91b422894756902c9b4318646d0502d86d6083c50289dd048a29e477d916725153bee4308819058a077c8164ead966a0d3470bcf8510b6336a6d0c36b039a01340948509018216142ce880b00d60b84a0a4c75805a0992051c0930c6a48d43c387891b4220bc21a874910fe41bc42f8c7510c630bc3e583e701463ab49ef83611c2e4cd2051c7bb13ae2664500882f0e02028c3c04ead8f961aa430893df1c2e4cd42ed89ab20fa010270bcd1927d234526d0c7bb14021b4c0498635246a1e1c3c487490c421ec43e28b0110fe41bc70b8da1104d385e6be87c7276536863dd89d71332280441787cb0fc621746d094010f01368634089d7140220bc36986210b8e18449ef8ec50302064c7ca8da11c2e28841a6941d14e9385e308836b039a01348c78c37025229d407180a903ee385c546927922222f3c107933e9c2f2da42978efa9b43064c4cc8a0109ba09146d08a210c0e165c08087c7009602dc7564da18c220dac0e6804d231e30dc0948a750152374419781f7151a083c4cdc28b03d11cde8cf8af8812718d43c48787246a024c4138ff30e923684340873715de4e4457947378e6e2c2c55287d1183a2194107899a9b4336844c689f913962bbc5798add15361f4441787c31afa217c3e083f7277d36863a4873716162a9457387d110fe309460e936f041e385c84c925d01924b4c432835b1b41385e1078b0b0fa21ef42ff8a0513ba268426e85c7133621944308c2d0d26203c93193df1c2e191c5b891891a2a080414181e89c2f16fc2de848f097a248c49489211146087444a87bf016a22b24cdc3e707ea266c53c47378f7620bc500899913ae2a8457193d9185e385a1afc2b11375024e31a92350f121d2404986810d521aac3578ff3275e0d7c3808781276a4f9439b8e16a75f48d49d7835f95de2bcc54d8abf0fa20d7a9d7c7010f024ed49f292d3191e0d6c0648e1722664a2c4178c1d2176083c20f833e9c2f2e5c42f88631c2e1f443f28a0116161f1c9e64093812618d452a809321c3438452f40938c6a024c7f9caf9233e2baa049c8890c6a48d43c38093275e2bbc5798a9b150e1f445e8835f0c8e3fcc55f53af81264a2c4448635246a1e1c3808749172e4ed49b787bb0f8a41bc5008a8d15424d643e38cc717a21f8c32393af1fe61e029b7cb0b154a4dbc54853298c22176a7f9c6110dea09fe27a85da8127222431a92350f0e1e2413f8aef15e62a6c3e8835f157e18449c385db218213d426291130dea1bf40cc866f01263bec9fc435f905e16942f68be10f86217c6be83f71bdd09fe4448635246a1e1c3c4938728521e049dd8b710c7a19040a2814b1fe616742cd806b265209fc29a82f906bd4ca6820932925814eee323866b0ee63d0c80d80b106320d6c91f901b27760a0c1d0814b0c723db43cf54298e021d2430894290bb612b427a872f0dea128c3b992e1277550ae0a2802aa70f08040fb87730a4a4e1aa14c66b0b3a1bd2a13c5ab017150964568c699bee31a44495423895a307a914c20b03ca48a2a10c30d11254f064568b51117224d40d893c0a25b44b40a2941f85aa0e72a0eced30bb5506e4118a4aa8330efc52f5417802a27daa0ac36b0402099213bc2770a31504e4118a58a67b0d8483e89ab267950464118a54a81f2aa43468aaaa81b208c527540b914624a423b5409904629326d0c3e7067d023e6d08a488113023c04489f1096e13a29e8c7c727a1501e83282c510c10e6641786910d260bac9e888ad07322182a01c02b063109fe5b88069078e0804159827f04f6500aa02c8a7126a011c4c754038c8218f40a5835f00fe14d2a00c7c7275d46c600d91b098bb14c462e8484a7ff07d414082b2a7fb011c27553fb86e2073423453f98ef2038c2ef53f795122f4454e53f594fe2f4454a53f38a5233aa9f8c52902f601aa4adc65d12b548a691485290f4948a6914806aa7df083c91053ed904629729f5c0b70201224644887a2a7d305347808bcf07461afc1448010a7cf33ac69f852907853e961fb8fa4a7cb1f8c25d872ea7c70d6419c53e197a22a3a933c28124cd4f7e29892b8a7bb3e3c52453db8786456a190c32110314f663e287c720de4efa9ebc08b011a) (q (ReplayFast.packedGroup 6 0xae417886df1bfa23fa131cb2b0c6a1e243c380930016048402685c9072a179c28285010c2a098c1ec86712089098e3e88749183a083c5cb84a3208a40a47cd88550e9230741078c250e024ed43e88ebf172e0dc421a824514a60e640358155038e0f6c2ca802d22e609940c0813f05c2190440586810b121efc43282c504c516560f487a104be1ffc16e845e87b7083413282fd089a1ffc7788be287331f441b8843501f20a4c17f93ff04ca00b43d083db0ffe12ec1cc868d1c5a0ad46fe935310c9128e1b8843501f2191c5ac829305fe4ffc132802d168a0f6c1cc8a5287b7259c81b8a811076168c9448a6907ce038419f43998d1a38b47a186e102be39f21cac395165618d43c487870126002c090804d005e20ac86d8df90a110e5659586350f121e1c049800b02420dc402685c90ce22d6417f8c1d05f2083c86d830504ca15d401687a285631664366412186e201343368885039a186461b90ed1d121aac357902f24323b92005c00b1b72002c31a8cff0f0e13743c482450e92165492a82b1111a04843a486350f1209143c384dd001633fc2ca809325260914251874909ba1654910820f006e3afc66383db0732128c0268ae115160e5430a8ac30d1a38b443280c907ce09746bd4395a2d63094256802f094619ec3a482f90b0a436c2cc880b072a40d4321863d090a0b841cb8881136d0f6e338916b0f522a2a158c7490c6a1e24122878709ba002c67f859524aa18d43c3861902421d243c4824509ba002c67f85950946013404987a9153e0be4663859d22d62a2a090c6350f121e1c049800b19fe04844468749048a13742ca88550c8e19c45ac829324aa1d2412284dd0b2a013494984a309ba1d249108037172e3afc15885e70c2a0e645708ac30d1a3f947f38ff910ca0fdc6cb42b185f21ea42c283050ae62b8486085ff1fca2b0a090c0930cda002c31a8cff0f0e13743c482450e9221542ca92550e9218d43c482450f0e13742e4800b19fe165430c80930cda013461282f9095a1bcc37586410bb6353c094812106ce4892005c00b04fb172452e400b922a2cac13e85b90c6a1e1c3c4804d0b92024c7cd882b21b614a48b58a571702393415883db02ee05c40bc800b1aea352c0d286150da10ac615882af04c92e063e8804d06ce0be4693861514fa2a145318a810d1a44f248ac6350f0e1864595827d0b721e2402685c9012600bc39b916b14ae1f445c083db039205e448a812897031f4415782b1183a083c132891586ce2452595c5c914b509f62dc809304fa223442a427d8b72172404986350f0e1e2452d8c9104f90be63a487010fa221fc5c0427d84fa07240338619009a1d24017885520524cdc99c82f916560d0c1b38a570e021f443978d27095a29f4531850907ea44f43758cdb2652173c5404b2b824e04a477280bb01520a1c96442f980ce44b48ad8ee5165610c213ec02f20524cdc415852900d64ce417c82b304fa2792648c6350f1217242dc802d04b209847cd87a10f961ffc4dd90d1067224566938a488b73172404986350f0e1e243a48b590cda0a4c48a8c91079a0abc52d8d5706ce25bc72385b89aaf01341328a5b1c8e393454e8cc71511324648a80930cda2d6414986350f0e1e2402685c90e9226ac52d8e4705f24ffc1598c9104ca0d9c4b785b99d7e349c4da8a89150a29f4531906507ea350c89e82210b71324604989ab005e40a433686350f0e1e243a4820f007e0b4c12192d72682038412e83e720ca496443242f9810e0be43d087a50af61ffa4d5cb590ce24b847784915812619b45ac82930b9218d43c48749005a096413082b10f421e943e5857b0c721ffc1d082b521a20ce44b7937b1a4e3afc4da8a89150a29f453183f51a8644f42dccc2d0b711cde2ce90448b93208c0494595894628044eb8af915422c0441b85c910bd0e662e4937c812718d404992868147175425c8b350659024e31a80a30b2a2bbc5758af30fa220bc049924f10bd098e03c8d9712064daa049c6350b2a2bcc4178aef15d61f440518add012648d43c387890e92217c6be86810d260f9c39b8aef0fa22bcc417885f15ba272c4fc898d110e492442687c30f820e941cc826313562a1a39bc82f15ba2f7c3e889cb13f2263421a86151bda492453785ff109a41346a185a30f82458c0b28d571661165605180930c6a48d43c384dd0f121d242ca87370f7624524d5cd390739245657e8ae724ba2b243e88c1d0be632dc8f588648e6f28044cc89d716162be48998ae324ae2b1438085f30f8a347c3e393e520de24522dbcae70c1a28922cac6350f121e1c91a8093014643842ca85b71fe61f443dd887f10be2194931928b07ce4f7c1df93e91a7e25722dbcb0b22662b8c21a89d7133228049d8459589ba1d2439b8595233e0dac2e384dd048a1d243e887bb134227745028ae7144a1a4434987bd184a307410789ab0b6e29e24d5c33907ce43a443045b78e02350c11085b7117a017c49291b5091e12f22caca011332275c5858af915c6288434886930c1a1f143e3906f117224cc45685950cc63c9a39bc435009a3fcc30a868109ba1cdc43f8c2521be324239bc74916162be4571906f1616275c4cc8a0101f21f143e393c2814718d40518aef15d62bcc3e8882f10be028c31a8a55014618d43c48787246a024c39b8abf15d6) (ReplayFast.packedGroup 6 0x326688f90a3002a004c8d4801113d220d449c830721a52e76130878700161d244db8b0b134227745028afd15e62a44573870110de1f2c3de90650e5e253431a8a79060e350c11089471592169425d84b916a6323c3478c991661251e4a388728c6b21cc16e8634970307a403d4a078fe236024dbc00b0f0e0984439886f128e0b743e583e70e9225344d5841d033e10ac32086471af6281c4b593f71702419438088350e5e27ac5408a630976259e25c8b52929b1fc491f494785ba17248898b63228e3b92130c26115fa2bcc380800b136e220c5528a91129a1e243c38749128e2b2439b92650b4a2e3457e870111062a945488a0513ba2684585824512ce1f2c434872f0e6212e41078cf9173a29e267cc30722052e7619c835b14bd259e3808a0513ba268443b83e712ce29e4183834921fe3cf4003848f2369259e8df84292175251e57e87490c224b9c2ef84ad01921cbc3e5887707ce172485d842914f20c1c67c426187c648fc00589b7110625343c38789173a21a43f987cb0da6215c3108d911aae09844c689f915de2a1c55f8a9b257e20d43e185a520aa19942f6864700c641044a38967030209740648c8f1b433f7c35242618fe61f2c3a4870120ca21fc397820f095a26044b3833904ba4794130803d03d21e741408773268d36463a4926b0c224f7c88992e712ce03c42568c231af50f863d082ab07c1355e6bd93211aad35ee4c689f915de2a1c54d815d14dd355e3808d56973b002c4db8883129a21dc5ce8877264235ec4c689f915de2a1c54d92bf02ba191c5379041237e10a44b34d7b8e022e0432390411af6259c2148d569af71c042158d57a1d6353e3dd8be2973b0f9c3c3800b0c22172488992e701923b9427a8429173a191c503ca0719832e0495f4b9d8c821bdc3da81c91ddd2e0642690eb0f760eac5504a07902220d453e8cf914c526de91f888f129a1e1c3c4800b0e9226dc3e587f310d2281c58589a113ba281457e8af3152242ec38090650f7a0604397887f041e312c53c8b81060e350c1108b9d1592169425d84b916622d4c64cc7bf02592e0625689810c8e2e0456484bb09723d0c058820f030228144d08c4b14f22cd404c80b314be01ec512836b03ee32440268f4c97034f7c8a292050a5201ec33f817b02fa324452f4a078f0e253400589b70fe621a43e5888f0f120f8c5c0904112ce43ac5ce8a071ad61eec9244a0789ba1d245039322973b19040ce91129703191c3e584dd0e924c8c5c090eb140f0ebc1d68b9d140e27e457792410f8222c448e849908e611b43974a07906a1c043dd9065140e2f8a5c0c64726460e943f987cb0e92444c93593df1dca03b40ce807b0c8a14a43ce867f02f62e0452a8c9186d607dc18c4b818f76419452d820f24e926de447894d00162e044a689b697c749c45b08a74936f002c4db8876972f01ec1ee81f583ea07a412d93fe970321dc5a4c41b083a42ea595c2ff08bd27be1b0845f03320cea4dbc88f083610744d5c01512cf004478a494d929a48fa4b1ca911592448453c494d8a5e002c3f8879e922b109c780807a91ff116c9fb416d8c821bec0cb816d25a122360c9904a9103209452f482b907e20623ffc3ab106a39822e6c34b04360c1c2e647378bda2b22044c9fd011227ba38fc013002a24e2374c6e915591bce9568b048dd32bac64c8abe8cf72a245408a7f24da314231ac42b2175172635e81a3033e19142dcd1130e3d0a3668c807c829f0a340a745a199322bf22cac531246514060088394894700444a643db95924bc454b8bd115010e564ae85a112c6256c5e842f9a7ea2ada158c0e30079002e00585c914c10a5e3ea88011d522cc2049c82314b5002e31a80930016504213fc34907e63302017c6a92651002e00585c92255002e2e48a57005e18d43c382f9052e1d2431a87870f12091404985c9005e0be4005827f0e0213741ec8855205222149da82b114b61f446128c1d1d7e0e52158cf9b07b2456c20883da84ff09fc14bc5290562411213fc27f111a0a5c42a427f84fe0a5e8b5829684ff40a47cd84db04fe0a5e52d87d126ad09fe81493391f3621548ad89bb25c2004c6c8930100521ba4375850880170be400585c9012618d43c3878904fe0a5c294882a852f00bc14b93df26060f647cd83db14b6140434087d1094514067cd8641222634e47778ee521a24cb21edc3d910aa456c4dd8449180a4b840098d9100520f6a14bc8850e6e184442a916b052d09fe31a8787005e4f7c04982f90016172413f888d10aa296c41587d10a524c0c8b585010d02128a280c641222602b47f6427f805e4f7c39b86a90c224ce432093a904fe1bda17cc7010b92024c31a878709ba1e2412287490ce22d6433693b50a020f6452d87d1183a309475f82f9072b0e5425142f985062d1417c45018e0219b49da89ab14b61f4460e8c251d7e0e5404744a390be0e6641d8a48872b15a45298a490d2620ec75e85a328163bea17cc2ff27fe098c4a6427d94a618345054263850640da090c2d303ce090a005c27d0b92295c1318b2b0fa21c0431a87890f0e024c00581210e920be45cb8ebf183a309410787a915c22b0c3468e2d27ca12e443280c916a60f9c7ed8a7285f30484026861516921f4421a82450e9217fc3df8b971d7e307461282f9095a16142ed880b0d02))) (q (ReplayFast.packedGroup 6 0x22463608f970a5e1fc444851438fe63cb289ec4ad0a0d44b642f87cb1a3144ae23482cf08c5427606b909ca24320d441d8b12a2070b0c52e88252205444e06a88930b15440e4119234a1db09bc13582cd04853c2e06b80d50f7e3c2a874c18b1a5143865a98b4aa1a71f0c6cb50c78836431a4a9c011002a004c4a94b878c32070c37c47518ea22e1a75cc7c31d71330e3ac8cc29ee7215c944408b81163dca814c429205141be3ab92a49f9f169c7e750278792409a609c7eb1faa304c43786c720dd42be43786b710e2069c837d0d1132d406619580d701aa48c26e0c2a122e9185e6e086168acf20e42b34fa5905e3e92096ce390259074e94f81d2a02b17cc80c438d906a0e3275cc835202917363ad85cc8bd717ac75c4f698d3e3da23c5c3590f15411620793989ec702047b1502d802a4b027b9c0211ee540a63fb91aaa027086c8a84ffb8e9a41ba7d5c5e91ff51d763ae8faa9d531c347544c4b882e312a805c75127792f0e41c8bc29fdb0d748c74fcf90664632249c76109253ec635e9144851b1fcc14642f98d720be27c6c2ff28293d3695090408be317c47e74e29847638a24efc37b13bd3c9e3568f3e9c8b02147224f1590ae4a2a788c19720253c2e5a888ad16623aa44494f0986e242ba77dc54709310236045808d08853b263478ead83621b82754c7d5043a1cc2744c7d51f0e1cc2733c7d31661398623e85d10d161472726cb031042382a3eec7dd04422f52709c7a9155937e667f88189bdf12b47d84dcfa48e49c45628a2124ae373a636c5b118d936e632e881918fe162c385870d1b3702cc4494d918b26202a0c7c18f10ed35e6759886091ff12b42c2850682df0fa4183834716cd02ae47f8afc805702ac0b7802a9a6303745444ccd90de1fc431a4c79802224e25ced249257d2e5e58587d116252e0657787d115e927de041932493df1eec4ded31f15e926de0099260922f15bc2a580c291f3125455c487f95ce2b242f48ab7092a333238fc0110e3d214640f8a6081130b0c04447fd96f628ca3c5d1bb25fd1dfe2ef85db20c20522391c86f10e60e5486241498c7a450c32240898112384c0a4472190fa21ca0a4c1491046022452e4149a46a0226044882102911bbe2bd85348b933cfc336887b0c7a15ec86288728293052425280888b732a7c1a48a7283eb3e7c54b418f8106492a0a7c42910ed0526044814910421e220a4c00b029e1fcc3f880891046063c32090410c7a14a43ce89e5226205244288872829304fc0a4806b03ea01ea0c7c0891046002c427818e8a0710f421f82b7030623e226cc87d10dd053e044800b10de21dc427879f0c8241045a091310f4214a46bc9309029d128e52a870114ad0f765438a8921a62a02130c35d01e9022613088250112297a1dec2752849063e0c78872811302244db425b8f56296a0e7c08301021ff20b6c88318790226044826110fe002c3a4816d0f16281c3908825173a1fcc2818a5f0fe61f2c4f284a305260be40e78da507ba0acc3ce935d0c7a17243228647254206741a090f904b6399a17cc8832015096e52d8ebf26b61f044268da327ee4b0c2f683bc82db09844128a5f00162e743f98261140e20943c1808910fe27942518069018616e426c89810b921e7412d864102da05244418b9684b72e7400582610e9202243c18825140e1fcc4f284a310fe16e426c89810b921e743e587210c8e063c43988830dde0f7431c82b30352096c064932700f6037c1c782f927ee4d8c69892c315011726322920d263516e62e48be90b724184322863d033a1bb45fc45b98bca1dfc78845a181623d0a251c7731c1218f2044c261104a022492243958afe451a120c0ad18f219142a7864081132e74130887f00161d243f887f301121e0c390882521be140c25184db0b42297c58a87f30fe21f2c52783950b72090439186470c7a19043ce814917011c8e6d18bf721f24d6c52d8a53109a3afc52b82a50f820ef41758a29148e26b445882151e163e7a1decbf7136a28b453182151f3e3cec1de45b9885631148d145a18c3a45da281d3df22263b940ce80ed01e200f432282410f3a07a2251d04108b70afc8d84395a23e428c7728015002646a400889f709460e5400f8917007600c400e82eb18521f0c10a89e90f820c1c1a5902b077b3c2c4584089973a002c3f987f10f961d243c582450522140c0448ac90b422bf485d8ab714f234c42158d908113098443f8b9d00161fc43f9878b0a0613644c088250e92025c3e584a326c20ef452780890c8e3b2422d863d0c82411425b879d027e052439a806b00f6083c99340898e920a44527808926c6296c52983a5054a1f044de85b914ae4b1c0138a49075e293452388b11a6212246a18f088b731074838825b13dd140e3918503057e18f4320819d0b713646064825c877b223c9b488730c8e0ef2391c00b0a0617248d884d70e464d9a2d0cab715fa2b2425b8b0b15ce16443048a0513ba268417280d701a6035466684e90b421224023868b166a22943998d578e1a224a5cec00b04c220940ea8876936f09844a6c8252485128e00984a2928f366c43b42618016215c3a486210f0e09845ce86d3136e26844ee8a0515fa2bcc380886f0f96251c39b8ac90b4a2e34832872f129a12e431a8a7912c608845a9929d191e1fcc85d81812095) (q (ReplayFast.packedGroup 6 0x402435e84350d0212ca26fc775247d12ce58a84b316021bcc3da44b38fee4384259865d1f521eac26f44b39d1a12b42d28eb5191e0ad45858ab71cf6164425986e3030a39a4a018e6ea1c34dd45714f1b830a03ec7374e0ba70e2abc3b28aea903b3a341ed45b98b72207494785b98b72382c412928c8b73382c41285b8918f322406b80d51662231c48d80b90b824ffc24c4967971a259c5a546e98b62205c1a49399203116e635e8ec70d0216e458d86bd162a4f3c67f8e0b0d821ba42d28bd31d1a323c75a84ad01923c6c5808ae1153e2bdc5768ff9171a36bc7858a7308520cec8cc835d0f12187402792409e1712e47854f1b9c163c6c57787b110462c2a78dc5b916361af458a8681191e03247468bd30b4a4f3c67f87a915d62e3425c8b4b16a6083ca008a6e952b2a245318b8d21c116e67058825251a382c78d86bd0d022a549e7899516022b0c54f8a8b191e03249ad85b914e6452c4118b04952b1af458a8e0b1e361fdc3408a95158a2a845468e8d191e12b4064935b14ea4a8c1a4830717520ca254ace0b1e361af454a882307b52a567058f1b0d021af458a93cf056a1b0c36085a517a63a346478eb5095a03249ad916f14ca29f418380d701aa20fc40c87030e1e1c449568a9b112a1dd459884b3152945be7058f1b0d7a2c5434086c30d82209464780c926b63a3425687f7254e20fc8b78e130e8a1ea451c8a6f06a20c1c93e8f9f0652083c95d516f895a137498a516195ba2a14381883f10320c1c9ad8a6c9e371fdc21288711046223a705cf1b16062c2470587ab22c144e64108b0a9e371af45278f1b16463c6c35e8681162a2f4c7468c8f279e032452c8ff714ae28f45ea84bb041e2d4ca008a46a1a71b7c76490d2a213032454e8b4b097612e41078b530682299278dca5d25fe1fdc78d86bd0d861b048849139180a45bc410888ea2131a0452c8a4914aa293c884883f0e06323c40c80c926b643e297fc7f7084a21c44479297904248e23a2c77d0e893c6e35e92971e35137e55984df25fd4a5e92293af10421af43fb8b150d024a5c39e53af90421af43fb8b150d021e341188747252f12b49638a550f524bfa941d3af155e1dac57c46e9a52e1ba494187a912ea2acaa17c23322b14e0e9c18644a85b109c43b542b809a09a2995c429265550a620993daa84b1fcc9b047678ece28fa84fd09f1485507e5798c2315f95076041852f21dd4d869b0887686eb0dd41335415963e29722fcc5f914154e0e2bb848321ed362e1b88d8a9ef710949c145258a4a3deaa05c2a708bd500e6c98a78835f06bc6cb540188520d029ffc5450a7e1b7a808c77d20214fde582870315e54fd62638484a7d3296c3af8a54a7cf1e24027850aa7b3106c3f98874a79b45cc4ac4c21956e2b246108af2a78734ec9dec86f083a223a9ddd0410c82135c0ce8b9493fb2be454489fd14e14ed645c858a995727745738ab715922c2c65584b71a2239ec2c887d309d21b8c0c280fd1cdd4ece57c8a89214627f48668a70a7630d7419d53af8ea61d6455953a995d62ab455f875900b54e661f98b34a723223c39153878e9a1d64556537d884a21da4fec99113fa2a740ae8afca6d710744cb4d2d9a5a42a298ad31525594da63b58aac8ec31d84578536796161d7c57953638fee1f7c9b0c86f0836223a9aeca39069629ba66ec1c119b92ac611891e68f6b2c0c5708ca9156114d60a4853521ee019c3da418f8fea063a9adc42925ed4d4e7e98340a6931b043618014a433004400a802886070c0c8569218a1e32a848788aa4a6871b0460853418fde404299fd2a509064ab278bca8124da298c78b8a0ea6731fbc3d35337951a2fc453a53358036004c26a87f71a414cb6212916ea65310943ef53258aaa12aa990caa507ea29e2981c57d0b021cf297fcac524e21742970c2d1059a1cfa70ace1515e936360338d8ca5af15ec2bb8c7ca5a74ab46028b630e7d4b4601f80410e854b1e5708b01258e2bb2964c0150026492a963cccb15614b0655f8af5249e3a32956c743215a1cf2952c57b0aee1cf2950c73f0afe1d0a2b8c5710df94626034866b23114a7e74b8a249e332a5c5328f19142114965b8828504f6149403e529385961e82945c5a514d13a5e74b8a20a5134bb43b952799f2a10fa93ad14502963c049a8807aa28b02040419144a4df104c439526b9d2a2aca932d0d108bd498e4ca89d313fe22ea92ac98d139627e445d524b808200f42f25247845e09b2300cafd15e61c043004a13a83e0e823a7c0f11dc918063a78b768bfb17f43008a12a483143c2868551060948ce1958dd126910c0e7088302a1ef191487b8640a1ab107c86a5231868a28a290cc2d104d940d620f8302976f03a45db485390a645ac2949034a41b00f401f833c9b2b365420451eb95ea2e0467751b58a5e190a8d8d26f15cd24568a88915235145461468013252245428c6d18d15c53df63aa8f7ca3573a6425f518da31a2b9a8cfce111dca33c44f4518f8b223bcc4054a3d897228f28c6c7ab15c20a345039173282d45de1f88f04887710ec371517583621b8a21dc8650876202a8b9c42722a131e663c91510e3e0a36146814d1ed545460a59351122931e62129291084e005463c491581021b0c8a28914a28f1094213909aa28b14c41b4428d8fe60a2414685310f4d) (ReplayFast.packedGroup 6 0x476a292c5251ef62d62246c4b909761ba45a985d284e3171c58a82b50102021401487df26521fdc804842905b20b542d2881d22e2123454d8a9913da26e44bd8a7d154629941838271095a1744172868f0d1603545988e41103220fc3d08a9e84e342a41388a9e891b02142e387f700521f7c16c8081265220748b882d5162a1af43c5848d16122bc43d08e7e918f16946d788c6891b1a2c34780850b8e1fdc16c91710b4a10a41f39009056a18842468099070e29d453189b112e6279c5378b311b5e231c4118b1e918f3cf44aa43878d161a3c2d2834917a63ad479e93d711662cc445c88dd0276231c183829502de28ac4564295874e10f414a8386945722cc465865b017216fa4aad3d71de62d441d3843c918f2a345438daf1d61123604285c70fee0b648b885a508520f9c39382b5010201f43a392d303ae4cd4256874909ba4044172803512d6123453189e714de28ac5988daf1e7620ae1d38b50891b00d42d2834901aa034c79e93d700f22cc445e88f3115201244158bf1044a47046fe848c90574f5c5438a2d1b5e47045a8481d80321b043a3478b8b8e00a458a85a50fbe0b643fb8b8b0e8d1af62d285c700521f7c21482d505b20f9c3fb9329010a2b945368a85060e0d2419580c90d7a00643c546bd80524ca43ef82d90d7a0b543fb8081010a1b043c5d17122c2393a360c48321dd1af63fb874684e34aec415402985861b0c360827100264d2400894170d7a46a43408d01118e207485d895b005227a48cf911f1b86426c3c589e48053428c00980110076007c0188029003a17a62f485a50ea632a42de8e9927fe31fc6478e8d1912396437080d70976057c73789551d5236f2014d0a30bd2004c00880410076007c01885a5005216fc7d48c8f12ea3a3472c8ff90dbe3b242438e9927fe254c25d85850a161d2400e89551b7a12647548de2903b09c440e4baf93ca2ebc9e9495589761d4c2f485a50e0236bc78548c784e21b043618013269200440208e112152207485d801d0022004c4aa481d8d861b049a4801300223d52259c03519e509c616184b30d7a20745f392af103a12cc138831b051a1af46969103086a2c5415a8681118e3c6c32e85a5193620d463f8e8d191e3ad49e786e11512396425d818501f633ca78dc681096620745f3910304e2323c0648c2914bd231e64780c91852294a138c4b3051a1af440e8be7162a1fcc15a8681118e2af454092f1159229a45628307106a27044c18d1f0f861b7c3708d970f420ff40c182710721231e259828d0d7a34b4881881d17ce2c543409315086a0ad426f865d118e20d464d4cab904a2c8a64dc65d0b4a347c63f8e8d191e3ad436f86e10aba3c6a463c5a5136a2a245318c7f1d1a323c64486e10976035c8fd44df9616281457e89a113ba2a4453c8753060e32ac84e84dd101a3a3464784df0b1e326c74684b90b4a1d4c5c68c8f1e16231a98ac4b3051a1af46969103103a2f9c58a82b50d022b7c4c489f515ce3bdc5368a85060e42762d288190e1a3a3484e8c8ea5ff2c2458787bb22bd34b640e84b317ce1af469692af958a2b243dd92a7957e3b1e4128a4e9a5b12cc35e8b151a592f9e43e90c6903b1a0435e84b3051a3b1c8818be70d821b0c40e50d3904a292240ecb15056a223c86693b3103a00e41ed93cf0b4a323c4ba84bb0972434c54c8a7d14ca2a94183865d05d620d479488c6a1a72f4c9e790d319f24a3e53c939f17a1434e5e98a85151a2a449a68ff921a547ce25d84b919f2291a8f7c82116352f9e35e8ec7162a208c9478a4b096647cc41186810d7a440c9538a4f095a00e421493cf17a6323c064932b14a6295c25d92af23de2f9c52d51ef868647bc6d24be79ff20c6c15a8be7166233cc64b81b90cb637f477983a708852f9e0d883ed17cd4abe2d280991cb201f42e0848713014a9e7468a4ea51f12cc411828d149147cea0d91f30d7a503401c862110ae1a0435e82b509661e3c1469103108a4f3c8f18bd327aa12ec25c8cf924fb208c523521b80722b7c53684bb097233e28f9c6810d7a3a34a0651e3a4da25dc4da8a891502298c2e885d30976035406b8f0516621c3418488bf1f3d438630e804f216d3b1e2598ec7111e43447ea4ec78d7a2c54a0684b31a5b1fcc3408e8d095a34b2259c2c322061af4259883195862b148f185b990423b1a26fc5a515fa2b9c53c84bb0dbe1b8c64480d70cbe39ba259c6bd09662c542dc841b086a0ad434084df1696275c5718b011ad62c2c57c88310e12438458d875b147e31fc65a80b1074a486c59150e18b4a347c63f8b8d191e3c6c3704b4b886a2d2c4e98ae115ee1bcc63f8c8f1d1a1b8407d84bb030a47ea5a5ca950ea647ca54acc8f1d1a4f3c4b3c0c917a616943d58afd0e122d2c6038afd12ce29e226fc6810b721af4259882119fe323c06484df152a43848b7cb0122972a3441f8be2a1c316e425986810d7a2c544108b1b191e032454a93cf1d1a169475a8bd319fe43845708af715da29cc5c68daf1e16326e32f8c9b18fd43862dc84b301922a5426f882119fe2c6c35e8b150f692a5643e841b0d861b048aa47b58f6a20fc41192ae8f6b2a2425c8a9489bf21f420d83c507360b5c43844b38d7a16e4804917d0b72402476a86bd162a12cc2dc86c30d821a0474684ad255a402426f44b38b72)))) (q (q (ReplayFast.packedGroup 6 0x1b5a0e9c7f321a234ea08bc307022d045601481150fe6074c9b041178756388a08ac029010a1ed402e81d322fa02049b1936101124e4486290ad022a47d46d490ef19fa045c0428535265601f208bd0df0d82176c30f850b20e2013a08ac7b503a600a49b1805d22fa4d841688085010242b43e59391011204545858b0115f229d44e4870914b62e948158a3e822b1ed40e9802926c621b402e917d26c202143e5829d214e1d4c75f91b1022a02641208b95095a4adc39a872f1796162c01b870b1aad045613a81d3005202143da805d22fa4d8c0409361215a0b4486290ef19fa045487b899f0ddd045601493910112006c36086d7172a176c30f8111022a045c22f826d0e4a20941044275a47e074e01481d30fe60f2a124ca4d199629520e9c7b50102021401485b903a609240a78429215a36a487790db19fa09d45808af90e12208457c814f0f9610a458d872f095a2e542ed80e905e6296a13ac085010200a43da85b9049210a40a790ad1b5243bc67e90db03a609d457b87530606209452c430395ee053c3e5842919fe1cbc2568b950bb603a452c82f38c3e46649f34275810a020401487b50b720924214814f215a36a48778cfd21b6144c3e5831b053a074c044805d056a0bcc38487530e621cbc75f84ad172a176c29a80e908d6187c26e850b009e09148cc8a49107e1e6c3d78275044623bc4798927097a15742b48a5312de37f436f42f38f5220845754249805202143da85b903a61c8c43e82b501020c0c4eb899915c62be45468aa1160229d49518709107e0c1c1a492d510324cdc195821f019237dc5ca85df11fa0dcc87b84d70256185414a8a2105e60922181d4130f6a16e40e991ef10420c0a1b9c0190d810c0e014872310fa02140448081094e0c0c69d82d9059e468465684ad172a176c12080f30f52045408b826d06e50c0e014872310fa021425380890102468465684ad172a176c12080f30f52045408b830306e50ef65428a6d07d22a6214ec5e705224b9c2ef84c50a69074e2dc87b50102021401487df0fee40241f3842905b2207429a90f7172a177c09584ad099a179c30f882103a62bbc50089d713322a345508b0114ea2acc381903d107e0c1c1a488190f660e2c1c885a9053a0ea41de41d3a72a4b1c0e987938ebe4da20e9d3811ac6384c2c887a90f2613a47bf804314720dbc0e94793894e20fc09587a914de0c1c3c983908b7301742dc47b5851a34043da8b0b1602259c4e447b59a020a3491f87b5129a2c123dac7ab11011b5e262914880bb017488143cba1a221da138c18b052901760148271284a00a413883cb0f6a2f9c2e38b150dae1c4c15a808526c21f2c862805d152a1e2e3c58a8c952b4a742e38b1510e6223c21a87ab15c23e8454582eb1936151c3e18b4a80bb2c145858a0513422774573805d0ea62a543458a3d1a59258e94e8b050e12258a36bd425214d028e051874d150e2b745378a9b106a0eac1a483e90dad028e2d28be30cba4afc0518a7d14ca370e41a83071e51028e7d4848f092e125432e8c7f0b4a3ad4347868b17a62f443e389eb14c64f0445188bd069202d44989001116e028a67cc34915352f9e0148271284a48fa5f1cef7150a2b745368b618e022d823dac27107960a3491f87b5214e1d4c4b3c82514b5231e56f875315c51ed613883cb051a109491f87130b8e2c5415a90a7118e46343da86f3160a2c0454f8967101a213464d87c10f863cec5a5c68f0d16498a4b3c28d13fe169475a8bd30e2600a421282b5171a4df43e58a3d00b634b45a547b5a14e2f4c1bd87b514022c2c6b58cb51e761edc8b147b58b4a1c245c687cd00ba32b451e87b4918f09c40148425086a468a3dac5a51d6a2f4c75f8d2d12ce174a192c5d5064a1cca292c68f1ea50f2e138802926c509c641082710b8e0f2c01485250f6a2a845468be70f151ed62e38b1504e20f2c58d85250f6a2f9ca0d48b78d1e1c042d285cf01aa1ccc4638b348f6b00a43da88b7153d1ed667f85a50b8e440c75a8bd3056a00a45f18cf9171a1f3402e8cad1d7e28f43d48d2d1536174c65d87b499f32a745448cbb107e29c41838df897c72a645428cbb107e2d8453648b788361c821e5c02904e214942d285c7162a0ad41468425079622dc54e8a9913da26e44bd8aa315422a7c91b87530e121f3402e8713171a32b451e91091a5a323a45bc4250e411e2e580883f15f21c24040808517c61e2c52d4525904214923c5c14f08521e2a292c2710b8e340488185a5162a0ad401488570c422c6c5e98eb5094a1fcc0a7888d0a4a280457c8a8d14ea0d241838d09070e12342e845258c42215c15a85c7162a09c46809103005212943f9814f0f1e21144118524870f1a2c1f48cf9000a0e1a1eecbd30b4a171c5438a63116e1c046d783dd1f0a0c248008f05118f123c730488d8b4a3ad45e98adf13ea2a1456e921b0e0217441728b8d111914965e98a5714a6231c4f1868b0d1e10d458f90f90b4a3ad45e985c700f22cc46e18a550a4a291a6e1c8b707b9231e2d28eb50b8e4c642e891f323c5098619c8261068114961f488c687970f2c2924d2d8d1e228c598891f1df64ad436a829f1bf91eb63d6918e9a032084212828d1a020b5c81292389a031094515c02910ed1e2e856834106720d7412080f48dd328f467c46bda1b6) (q (ReplayFast.packedGroup 6 0x3ae46228a0b1b7202cc51e942086e70dcc4f2427586c63432120c0351d8e087401a8241104a448a120cb15124e098c1c38035043a2204014805d048216e413a90d30ec232ac32e85a503a64ad401388250a4a0bd452d88770b161f2c13842758b4a26244e389f51dee2a145369417118e2b8c183818110321c2c38683cb04e21f5413a43cb8f864db475c4271860e350c51e8c6d04ea224c11083fb01aa0cc2120d2090fd64daa10ec035070e00a428c91a2806b0e1c131892700ba00a401a842d04e2106443b87cb23c22c6c58a8ff303a6022451e8bd30b4a4b1474f82410796197441a8fa905d60bd499183ad1356151c5a88063115a0604598891f043a295424c8bbf0192339210ec70120ca087463443cb962a2c6c85d8af3283e21fc83284ad041e0ef46258c4521c109c6014805d124e00d41c3826323463d3493d842b0a0100d61c38263124e1e3c02e88570c42245401a8271083a32645a4427184c60e1c48a8ff304e22b245408295157d09c648a8387124e188442b805d0f1e098c01a8b1516363fcc0e984350b4a2f4c3608241258a09c464c865d1f524c8c175818105ea0eb42a38b5116620a545778a6f052e3aa4183921d044228f48898330852b20d43808d4e84e32c54131838716363fcc2d286c1258a09045e981d30052249c3c78621140a2c2c53c8af30a4a36bc05184df11462cc449888b705ca12e46a383071a861362051c7d5079500d658a83db0156169414a8035154a299454d8a7d106a2d8201ac0a3006a0d2494740358b4a2f4c94780350482149418383e91a124f5c79e832b0442087c59880d511b209c471b429594da2b743a682948d832f8c57340a3950a25dc4da89eb15224d34531911f150e060495a84970f8e090436083f116622d447fc87bb014524561c3892700ba00a490487eb277a265a44ec3070ffd1b062d28a8512ee26d44f58a91269a298c54383490b7e1b047d4488d83ce08f21c3c927140e50344108387111a208c88c488d924e00a402e8387085a2c6c131888d011221cc48a889d09b624e4a0887cb217a4194107834101ca18740a490db07be141ca04493980ba4aca48ac02900ba10b49ea489d909e4102446c02900ba10b404488771e9a0c0c93d842b09b6004485190ef1042505c008921912721af486c8952885b48243f5842b132d0e1e4108029070e1c844119122870f249c21687eb16362c5413181d30f961e3c42b8621070e49f21ded041199226021c3cbd30b4a211414a8525077a0c1c1c389ed15422a7454d82411a8628f4832822116a636bc59884d98f7e04b21c3c84517a60a541de85a50a4a0d241f493d7070e4f521dec5a50a4a27ac5448a7d150e090451e9065077a2cd418590fe852b0a5456f442d945600a426c805d04c610b4345c86f07bb213c8984387869209045e983bd17e21ba4110872d070e3a321dec3e907e22cc445e807912220f7214aca8515320ef4446830706920884194413b860e0cac06a889d0f6a237409d829484c7249c02e802904c61a2c4cf93cc8d1722fc4ac84271e9e50b2131c92700ba00a4131895b0d1624544cfc7f10a5e2cfc32282bf028a48b24adc31b08463e5c93a919e8d17098c49380290d161c7e3f88cf68d171c7c213826300ba249c58a90bb13d2004400a8013282e256c21390bb0826451c7d4834907ce3cf42d285bf0022004c00a803b0062007c4f2868b104a31e2429d22b0cfd1c7e1318029124e49d402e8f97206240b2131c92700ba00a438f88bf04c646a42138852917f1fc44cf48539f2e21dc7a791a88e3f0c6c2118f97230e3bc48cf8b590a52052c31f42639042249c4e487f10f9600a4422805d129a0dec3c78b1510ae188458d81d304c6109c38f90a284c700a4422805d129a0dec3c788570c4221cc42982630e3f28f45e985a5282e27a4008801500261c7c120852500761c048328221166a2cc445f8f8490a7428c131d14502964d4403d930110a6098a4e4c029285a249c4cf805d207d267e297930105061e8a4a6d2090fd6109c8a6486d960a2f5c58546ef9e12078c1214381a53a2c5443685a51382267c53a83811ad628045718b0113ae2664921894d0b7a1bbc4ec499f933e27064b18afc933f48fc4128e80929b0c1c7cf870f0e2232d41758525075a1edc3da4927894e207640e88efa48620fe412923e903b129c3efcb051616297c412923a8f6b22c4456889904ea035477447b3904a2a6a3cdc42b23e20044906479388560b423b3c82515e51bbe24386ee8ec3209452346ef840a1c9236bc82514a51b0679e868b8b4a36bc3e3848f114222c4465900106562d9c06a80b88a3320940ea438199fe45ba139cf41220d002641f8819061e0c34755883f061e0c3444a800911de24c428c82730702377c11144a7894e024a120c4bb048116e64128a56894f208c25345359de610f2253c821246d0f2e110906486e700447088260860710ac93d91f124c10bce11991e685a303949d84035807200d47ce89c0853b0c3463442759172224c06a8fde84831a2c74641d3807200d417289c081230244584876715dd02460488edb1481045608a8b0915de1d9455941158f261d8455a405d858600a408a805d03a6106c43b87f31da9074e08a8aa300ba2b94587865d0052468c21293e080bb045402e8ac703a6045472642098032) (ReplayFast.packedGroup 6 0x17042478825150d09de1a480290d5a48247a683e70fd60ca410787ff22e243aa055c7eb14f22b2439b8aa5140a277454883490b4a0c1c0b7900318d63cf410780d721521cfc25684d50ba21df452183871c96157c77f401d80521ab4146894d22a245cc85d80151dca0044851909b13d200ec00f8031003a01043a98349172a46a42d285ed043a20344088b8d0f761f0442388491d1209dc1f383f301562cc43e5891b00b616d213bd019087a200c51e421d8f860e52004c00916120024581821d0dd249cc9a180290d5a172210ec009043a256437482771da91ba60048b03005221ec72a43318e564874198416d80521ab40b6803921351b5e8d482f9152d0e563a983490f820e52361c42310e51b06517835514211a2e88f8a49141e1e4c531400988b600222daca3d0931116e42288ee84c725d41318ce4872b41542f685a511620174800881509720c92131c1930d4907f60de8440831f175473a832e8013087401486ad03fa00245f4886f04c609045b1857b25d20e545ca86450c26108c7774009843a07f422d818f00521ab42da89c102da00222dac21d03fa116c0c780290d5a49bc004418f8e6e2b2401486ad0c424d0c4378873217618d45a48427031d116e13b821d207e00a4356866d16aa3c9a13bc0290d5a21cc0e7c66d226100265858b0515fa1f343a9870913ba26845028aa50c422b242d2872f097612e439881cf15221ba400441cf96162c1457e87cd0e121d4c398820f154a1ebc56487370e5e27744d08a0500521ab4369862106f609dc53c84231f163c040e7826114bd09de3848731097212ec2d287dd091a09dc40890ff07e6230a13bc819200223dc4978276831f1694548929d160a27744d08a05154a29e40c78349060e0fa485d8f9f03021c3c388816f18d63cf406a813b1126231405c8e3a870f0bbc10b8e6d088109fe01486ad1e4e0b74439421d80521ab410e85b509da140422d838718e209fc5818ac715f629dc5c28a8e8b6b10a44394501a59a2fa213fc0290d5a08741c384ed0f16116c1c38c71108a00a4356821d09da0ad413f841b10ea1f2c280899513a627fc5458a7315862bdc18385ed0b4a1d4c84e88190f860f2c38688cf04e209e41fe8c628a031eac22dc0290d5a0874276838708b6140457e80290d5a1c8c4b14501810a18d40a744ed8fee21ba22dc0290d5a3c9c3fb85c8870f087401486ad084a21ca08bca8d254600a43568a8d1542045c53a42f58ece297a13fc27f130627c45408ac5152e2b240ae8a6884ff27044fe900f17ee09fc4ff8b011516057454f427f8e121eac8a5421d805221ec91f8825248607f6014887b0fbd02ae01486ad10ed01762d285ed1f3e1c2c38687b500ea09fa01cc6c31a0900a61618028806b120c26a4029806a00a491a802927d900de8d98fba806b1c4c8af8029805200dc01a80ab072a00e402e8bcf168250740a1885280bb00e49658029006a00dc05583951b020172055c039006e00a438f80ab00724b2a055c0371122017691f8039904200dc01a8029094a14bc45f8fb1104612b42648a530492296a01bc03500ba00a41208927043a45cc1c38089006e10ac07891a318522e542ef882708b61404276833b06820d8411f81e30e4900de1c3821d124e00a402e80350482116c1ed8029006a249c02e8241043a45cc1c380ab08b6140426e868b083a34ec3e5871303fa48147d88bbb0a6203240ce803d0c82075c412864721f2294c17a80370072292452d8a5714be20d45e58a0b148e3ae41a68df7065a1cac40c41fd806a00a402e8241124e08748b9838701561a2c20e8d3b0f96116c28084dd0e260224256882503fa191c01bca5b14ae1d4c397873510261c2c38680370b7a16fc01385471b7a02cc50541fd898a16d43208e710082067409f85290bbe01ac27681fd0e491a2e49380ab070e00a402e8035048208748b991a31e9a068c5ca84d7104a136472f8a5e81570e1c10e89270052017401a824108b602ac1edc6070bfe2862055c035124e087401490d700ba09048b983870156107422d850127be34ec3e58b1b21be0f6c25692051f622eec9f3924b0a520674320867f02fa05ec64887b887b73fcc397941f0e6a0f6c40987010e161c3401b8aef131a27e49248a1b0796366c2df45018c3e1dfa22dd17301ce13645ca93bb08b6135a055c387124e00a402e8035048208748b991a303462e5425680ab0a021f2c58d872f283e1c046bd4501843a00d4014805d278609021eec1f714bd0e1e493802900ba00d4120821d0fd64f0a10ec821005200d402e8241043a0e1c0d18b95095a2c6c28087cb07b9140601a802900ba0904345821d904200d469d87cb00520e1c02e8241163608740788b95095a208c1a0820f0e6a295a26fcaf921ca2baa10ec927005200d4390805d043a090426f8bbb0192039c411918321f229245238c6b1495137e1c38b1b006a34ec3e584ad07bb208c1ee44d981ce3ce21eeca5709461cba1edca8718462a221c3c02900ba00d4493824124120f746094373894e48fa131c1a3033e4e0c5ca424180224b2210ed30105060f3481b8b45043a34fc925421d884e4a4400a924a806b440c4938a07070e098c493805d005200d4120842d043a106443b87cb1d8e16e444086d721a60dcc4128b15106a19742d28bd30b7e296c59189e3135a))) (q (ReplayFast.packedGroup 6 0x281c00480ab003e007401486ad27b20be414e401d801202ac00f8039003a00c201cd0cd00720a7200ec0290d5a320c00e813b1402275c4cc8aa1158a2be45468a75254620d4183834900b900c60558117003e2c2a00ec11700521ab4146895b0039007e00480ab0c4200a43568c83039e045c09d808d02da04b40a4878f10de21cc86386d705f21f2c1f38f4d0b4a17b488f80110026428c4f488350076007c0188753060e2064385870d0f860f2c3e088cf04e2224c039813304f20e320b6d0cd02d9052601486ad190604ec0468117154a2d24439413b80521ab45f485010482068c0cf824c811b045c0e7813b086a00a43568c830c4204b48668039029221cc00990a3235209dc2d28815061a1e6c1a1808c827710d401486ad19061b4c42b8621199a29e409d833117d214040648f0f049b2fe45ca86450c2241820e7c11700521ab4146895b003a4624a14411780521ab4411827f10e62794076c1cf005102ae0048a07005221ec44180090d5a02ac0768117029e0b041318ac5151a2c2c50089d715f22a8418185ed075621dc3e5829d077a0e5440a8a5b104a2c6c3988f8704990ef61a98a5b05a228821cac8351f3e1c044b38aee853b00544db4263801202ac16080290d5a053c43d80ed022e220c1318aa5152e29f44f689b912f62a7484d88350ea646fc3e583cb147a0e5440a829c872b169441a88190e020e52160c0290d5a053c08b82c101e20902131c0290d5a0024055814f10f603b4310814904c60ef43a98277102a205c186808d06860d4420591bf08561f2c62d833888173b947088bae811b074c1d5883506361e3c3e187c120aa1eec953808d0ea63a242f68bf7171a22c445a88ad11e223ec45c83ed1b8109de0e980290d5a053c3c786d310ae1884205835304ee46a45278793142909de1d588350b4a206482a870104ee27e4216c82513c5102e0e983ab106a00a43c786d310ae188482a808d0f764a9c13bc7c3106a16942f68bf704ee0f2a1dec0290d5a045c3dd85b915d5098e01486ad10f6053c08b8afd15921cdc85d8263005246fc3e5842b10f616943a989dd140a1ab4398872f049a083c256821923ca0ef4521895d14be0d6c83e42638e020bd2126c029237e1f2c21581810b4a1b4c42b8621171a1cc4825820f1f96323a0a4c14f022e0c6c3698977136a27ac5488a8124da2a2488f85ed0ea605240c091bf0f961f0c1318f3d049a20543e08b8d00b62d4477989351b21098e1a9868a849b1d4c2f68a3d0f86447c0c089eb136a25dc79e824d101a2e343e088490a6909362f6911f030227ac4da897710ae1f0440c88ad0e1a310c449824d1fbe1a94646424d819a1a2a0a7c7f3029d05262f6875313d626d44bb885707ce21dc3e587f3223e06040a4880d171a1cc4162824c82931d4c3e187c120aa22b45a888f5188624d4205807705ce098c6c84117a41210a421640ed80521ab4146895a815700a443d88830012007405580ed151a2c2c41a811680bb416c5e8829b0cca0172076c029110621ec00e86ad0c4204b416081490a6203b453c8a6514c6135477287f317a2191c3209309015a258226ac0290d5a0674676864081db00a4441887b01da2a943dd83958f66292a076c6210052220c43d801d025a0b04064834918e600a4441887b003a188409682c101920cc454480ed21f21eec4128d7a81db0d2401486ad029214c4064832b065a0f9c107821b1a7628b43f9879d223e3824076932724950cc61a48c7315210b0601486ad17f22e5430886ed2082135a096c78f0da6215c09d812d14d229945318a71136225cc4f3928b0bda20d41d587c3079641543dd8a6f04ee209487c42779886233c46b88190e161c3444982c10316394c0998da0825b09dc54b8a7d13da26e44bd8a9d0b4a17b441a830710321f0c1e587c10e161c3444980d505ca04b47ef833084ef09dc408830712ee26d44f58a81043a2a2213bc34904ee20d41d583e90f863424635905b07120e2c0ee80a10a0509de1a486d310ae25dc4da89eb150249b4544821d0bda1d4c4068b8d04ee0ca419590190442035c25c904b1d1909de54483490ea649b454085ed13d625dc4da821d101a2e34369885707e60fc445c904b114a323c4ba85d10cf627546448049064e12b430c87bb1af6324c5168ee7090e211a09dca7915fa2b2439b8aa5140a26844ee8a910ea616941f48349060e3cf4801832b0442087c06b80d51e0a3a348258e4b147a04ec0c7c5470a924ad2055c0090052220c43d801d0d5a48243f583e701562a345858a75113a2a82055c0090052220c43d801d0d5a48241f387eb01560e5413b8029110621ec00e83950d5a48240c787bb0a322a6a0c7c395031e0c1c87c882521d5063e01486ad069248241f38883031e0caa1cac0290d5a482443d888314f22a945488349060e31ac0c7c0c917f21bb432090d11e1d02ae0048029110621ec00e86ad24123d341f387eb0da602ac0c7827794ca298c3ff90f903eb1eec907418f80521b4c004888310f60074356920907ce3d3405587eb04ee29f40c78b1f0f761eca0c7ca970bda1694183883512f626e44f681f507962fc40c7820f01aa45c478f8a9a84ef00a4356920907ce1fac1a482771022205c183830b061243e44bb89b513d62a042f687c320b61f040c788ad1162034c44988c90172) (q (ReplayFast.packedGroup 6 0x1b2c00486d08113208c08881cf0112039c07180df01c21e14005810d026605440748371009a074c10282fd05b209947c681f700d600f424d852725710816772843309920efc1d08283051601ac01e849b1b09074e20d90c31dc9073e0708783247d04ce1b880c1038e35d2088c08901ce038c0868371009a04cc0e784c50a12484c0868371022235d40e3824082230dc406081090221073e01e81f704523b9426485090ae64302099c08901ce03a407180df01c21e140058783021a0dc402681330212071c0e78ee50482126c01e81f70451073e04281cf0036126c1218f8d00d5073e01e8c91077e430c860928722761a049a24133811203843c19269090e1e1406f80e7001604341b8804d1aea02c40608111093602a40eb81f704523b940e79235227604cc4438e9f08c617fc1df85c1258a204c2d385a915b227144f9898715aa31a42c541338d6204ca0e7c6c5233a48fa044c0df01c21e14005878306e20224072820501620304084882304ee09fc0e78487246a47842f681d284ff166c2ce8ee5082a04420e7c04d021a038441187850f06032428484ad039d09de10280b101be03843c2800b049b1e0c13a420581be03843c2800b0f0604340648371009a08146ba408981be03843c2800b0f0604340648371009a02248178205835607344118b151d3e0934146829522d20b947d184ad15b213dc7d48d370dc9002e004800a811303843c28783244a037c08680c906e201340418081034607040d28d75016203040888069040a12b427784f509b6120c13b80890cee073a044c08906d22f6c33c4089962a191c044816d0b7d09de0d18557022108160d1811101621e143c182050152126c284859d0aa6152c9a3882304eb2c541384205834604440d287850f06006c4118133162a081428490db0aa64d1c138ce9f04bf05b413b85be849b2b5c7d18ac6840b006c24383df0b3e4d1c58a81d38b8205b62d385a5157504ce2ce85090b3e1bda070c0df021a0134070808301ce2094099801b217104ce086837101c207046ba80df01ca013407bc31721d9038606f810d01920dc402680f71aea093441281cd103e04cc77284c91b32130c2bf816d002e0384411824304da11742258875162a09fa099c10d049a037c1b8804d05fa3c2413681f7045e04cc07184c50bb2492a07bc0df021a0dc402680bd0182042410280a903a6143426184c51dca03dc17e9246840b006c0fb8825177a004c0b684c9216d074e054849b07a601ac17f827081bf04341b8804d0efa0cc406f8ee50996093428780bd0aea306460680f681bf1df41b8804d2422043406f81a3038201ec6ba84c70182143c286855102230f4c595806a821b0dc402681d30efa4844086808305820c0c1e9410d809a0dc40e9877d0662081408681110c32186c77284cb04be0f4c13a829d063109d61e988232389097e0e9877d009a097c13a433184620bf4136430381be01ec2639214858304340e9877d06e2013490881110632098c77280df034601ec22f84c7053b095c3a14275899609862cc850a84bf04340e98825040a1df41b8804d2422044430a86190c36126c2aa803d022e02b4411825f0632098c77292a104ae471212fc3df0bce0e941df80c90c860b02102c615021a18642f380c906e200241028319074a0f541df8825058108160e9877d06e201349088619040a09841d283d5077e09d417e825704bd09d6004877d04da08c413a841d034a482414e8dba852b2b545718fa315890a365678add1f462afa13ad195186109860e9877d06e20134908811104c6097c12b846908be21a420e8c3084bf456477280df201a01ea0e9c1110c2a04341b8828d06060c640e98413073a117c66c9225033a095c13041d3851a0dc42f3861b0c32043430a8111009a2094181833110fa0c640048435071a117c12f82fd077a13dc94c92c50816074c7728275242e3fcc14a802713f229bc5678add157e2bbc34185e88817002491f919d0ae615f45a39216877b2c3c5648ae715b20e5632480ab8d0602aa1c6c009104a0cc443e867906320804648886b10d2106c20e8419089a3b94912827102fe141427c806b0b06148c91f433186320804004846908c60bf420e84191dca4894411867902fe01ac2cc923f21561fc429190e70b050c0e1468009104a185430c85e701920e941ea83bf05830a745648ae71f462b6214ec4f726450a361b8810d104a185430c80c9051a0c641d283d5077e3a7c84c865d26e10a3606485e70c321854102882304ff478474f85a50ba642647168eaf24ad09de27b864915b109c6131826d08be0cdc1214263810a020417e826d180a117a126c371009a35d4287850d038e1544120c3d3240201aa099c243010a020409941cfa46a0b948f0416d807a03dc0a4c1f7045609aa09dc3df225e48fa099c4db003203da096c7ed247d045e06f81c11a9503b66958233216502ae2f68d1324161b7c2438dee811b15d42c086fc80e7027c0b28b4280bb169c56d403b8bbe039c1204029938a27cc9da8a82803b007489c8028803b1a04004801d104200a66dd8029012500e62f68a96806338544de40299046296434080090f522bd470a8cf4803f23e457a401d96263204582400985860024503801d003e00a4356800910de21cc3f9895901da4bfa00fc01d005221ec97f401d8012) (ReplayFast.packedGroup 6 0x330c06980d51e0a224c7498ea08a6b20f440c45198b5a1a5c0c685d108ea146a00ac53722b5004e2ad8e6f0dc1004600980150022279441188251a29143e1e291870a1b19dc42a448197061d4c2d68c51096e32fc34c84808a0b221442a4501865a0cbc185830922ed13e641c84f78d2e3312277c5a70ca6321a26dc51b0c5513562d7870f1031130e1fa8cdb10c22194064880d0d02356439744a18c222fca240c0d516a61cd439987d51c05021e016808704c9115e32e8b1288a7400c548830714f1112e2ec81a5255911162ed9303255a06942f04433816e16fa205cb2709a208cc3bb92a105e636a49688d23187e1d3a1efc0b10b7d0f560be8555090218dc03543bd80122b521c6c8330b4e3ddc2de82a502ca151c45080631196247c4a5838d0172001404f904e871b169c2de8547106612543e480b9013e027440c87951f9d0e064198005013a3f3c76f83698aca146a198c68d0d0629ec0048a6a860729c453d87d11a810b061d4882a853b2c4c3438ad8852b15e4044428da73e29e213fcd510ff109de2d28abc84eb38cc004816c84e30e841cd819f1ed9098671889df2619095e7c085c1049b2adc24a8af28453194c5524205843612d43e9873483a708bc83841cf905e213429e815b22c504ee5468a87184a2a22099cd27261a2182096ca8514fe37c4546412581a617d47d1411f8f7a2d7208dc4b1096a2cca08bc46d09790446567864915b903de27b8ad90c922b9a071c5fd1556181450c40e19bda0cf419d86b50d623012044c1a501bd010645189290b4a32342e88cf3000a12fa01fcc19164e105c5b14029809a00a43be8371066200fc05e81170022132c4128823025a1cf201fc823024a00fc035802906e201343be92110112209402084c71a290226250849b1a290106411802906e201343be9211104a3454020804d00521df430c88250d7a4fd201fc0290efa073a014c82301c202c41b880890082179c30d86190c2a0494011804d104a352c0d581c1007e044407b81eb163600a457e8af315ce0ef438080090e3a49742dd86e080530dc407080b1104a010430c80891a9606ac30a85e7005200248f08e9f0cba3fcc8f5929b0dc100a61b880e101622094020861b1636186404485e70c2a04940118d4b0356070401f81111d3e13dc01486e102a61a046ce8413077e306c8a0887308ba038a088c74900163a7c08884f700521b840a986811b3a104c1df839b063221dc8a080110fe2365201fc08906e203840588d4b0356209401180410c36185430c85e7007e1d240058f111d3e00a4088cac915b219245d0402989ee1b843728d9d0abe30a46df8111157629ac5688ad50d1e028c5e2802882231a0c858403f81120dc407080b11a9607040928241009a209407b81f7007e09b417e811112ba01fc4d541118936046c00a403f81120dc407080b11a9607040928241009a00fc24d8111180a046e26182608223010430d861901120dc407080b11a96070407b82570222046c44384608237010430a8619011230a4071808505b60b6406f88768223038405880f704ae02241b88d4b0382209402086150c320efc2228457177e038c04282db01be21d48f08e9f23ee4b145bd928681ef02241b88d4b0632114c78440e18082185430c85e701c212b441282710012478474f85a50b7e3a3432e925c81c3209402081330236049408f80e1010a185430c861b0bce022402680f70222038c7848c290626221c6374133824a047c07080850082185430c861b0bce02241b8804d104a090407b811100d2166413680e31e12142c8c881e30275049604483710182071c6a5411f904a022402683710382047c04080410c2a186430d85e701ee044478480e30626105c66e411181ee0b841388b1b0012478474f85a51fe6170424385bf0a1635ac32e8585172e202a071c371009a1bbc13640e18082185430c861b0bce02241b8804d01c2004441282fd1e62038c07bc00b04e1038e00880df04da301485682d304e21af4780923523c21e8c1c040e1809a0dc4020861b01c2038c00580f71c22244c81640f7811201341b8811f05fa098c1898f0881c7010430a86190bce209413840e1809a0dc407180410c2a18642f3811b104a090413886190c2a037c30d804d00161af468a849b0c7a154c285404181120dc40268125186e362c05880bd0382208c070811101c6074c020813301ee0b0c00592408267010408880891b16070402683710efa20941988015216d03de1149240808302240268371024a02f40708d8b0382044407181d3104602c40998c370082131c241820501ee08a63c2824c81ef02246c5804d06e2049405e81110382038c02084c7002a3cc407b42058586002c31e90dd1e05074e2f184c50ef1044607080891766074c070804d02660444161800b040a0bfc03585990a424bbc288420583a602240268371024a0b0c00580bd026609b478481e3007e0804261921500d5074e099804d0efa132c287859900d6073e10082ff1e1104461618823011201341b88125016230dc412827481c3208c044804d06e204940588c3701c236642be85730f061df43c2800b0a12121c91a8e9f0bfe17042d3810d95b22b3c3dd8ad481c302246c581c1009a0dc409280bd186e037c07193a1009a02246c581c1186e0382071c1f70452004a070c5e101bf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ed64078bb38a9236b25aec83b16b9130e3e884c2975f14944078d66974b15b415e88b893d743ac58148d7a11e38941178ec0830725dc2d386490b7e20cc42681650b7a151c4f582a5115a235c316809d0272060c3704ba18b4e20cc3168629070204e403a851a972b1ad407384a0970b199c2194b71816202ba5b1c6650a8e4ad23dbd0550f6e22b47d28f6110c12d765808f1496971f945a54b598f8a3fec45d4b5787f2346a5aac7d916970fdc4304b4985862a3a5a3c6931f2a1b825a2c693207500fe3bb803f20452d0e0b285c4871b0e347c04b4196062114524882525892cfe004908a82eb0d9c30a81748b7721ec2dd90cd163f21fc4394b0395222c064118a4895f723cc1124af794de1d7c53a4ae1910623ba1c3cae70b222c2a1a2c345070d185e4178616933f008c4cf49f1905e27c2240c5f709012b4e42b92b095a320549874aab90ae4e72039c02300e516be38085ae8e770c6c39d4a2b8c0628aa54fc83b22351d2e3048c3881471d2c051414d8012487a0a0c7eb0f3d01ee0a0807a828f051c03d40ef81de01ea05dc0bb00f502f605e807a818b053403d4099813201ea00cc0190189054600c8150802f005c0a840f5802e03d21a7c34f1e392a5626486150bc529ae2cd84c90a0d29065cb87cb1a8e21c4359888e945f19247564a2b8b4e38fa29fc5a70ca214fc2de4a23810a020406f814e9197220c46543fb90820fea465d0cd1195286634c8a1781ae323a508cad915ce1a0c5644a0790be4d6495549ffa6422c4a4fec97b148d27e65738aa5037228922ddd0cd085616ea4fac7d116b5270623489c108c527ce5898b9710c127869a089e093e333143488ebd0f25050e0a1807a936744844d98a9089af177c2f2861109ad27b69a891c316d127a62d285ed17c1279e0e686190ded278600887ed1861277e3088bb4854f205c147c5ff0b7d02b62068f4b012a0f14822846108c61a941538c1b20fa02b403d828f1e224f1c2ca49d986720b3446543bd8b8e1b4c34183bd24ad27568e8920693a710146b48864939317cc7468d130b921b7c74c81bb0aba237c4e3c921097d27160588f2093830b3c8cb49b98be6173464d49b7869608548098f0701ae204c40a930f1c9635a445e49b582c205a42e440e181d203824d8cb0b10660ef489949ab9eee2b524cfc62d0c5205642378b42932f104c231425f95aa2c2c571864d140226641c6825e866f46e420b87430ec20cdc8d34995834e4b4a4c3c1b70dc525ee52583f514c10cc6536833114d125d6268873c92cf296441b8a6089db21cc60884ed084e00424b0c9e112c22c124b2c72714962984723896492c71f6414f4961907a2b624aec7f10fe600424adc22d17110b5616a8e69006a4ce24accfd51906069c85580de92a719d41ec494d9a1e004249cc5a715a124d62d38a34922b33fc4898818815f02bc03d40eb9c92295201ec0eb0079244e8c08a8b10822b4a225c58108951076439841d00210e7e419884d0c5a0e94095839e91f320bc83f48f788be4e2447ad1930671232e61e82f9119523be0e686190dfd233e1f583ed074e46920d7c6e1035e1b7a465c6b70021231e86590cd1a060042461ca4f1b561a3445fc00914c122de1f39058817f02fc03d487f8d6e21fa44ec58101bd22462318469059e0c0243fc6b9002121d63808707044921ae6d990551961214e5ab87a090931fb46c1484786c2306a41ac41f1ee91d8e1778763049d20ae0418085085d207e3248ada8fff077c3a587010ca219543df8f1303e21c723efc7bb159d1f765598e95156d1ece5598d0715dd10c61f38d2a833f0e841cd819f08611ebe213842500211e6e36380108afb16442be4795949a25d452747938d264ed2302d04116e201ea007c5a70c0a3e042de9053016e02cc007478b85160e823c2ca6d13862a123bfc70b1bd1071635a81c4846f08dc692873e8ef3134439cc5db0d62112e2f0844b0bb506660cc86f6888b181c51040f387b61c8c1c787390bce17842ed8681034a1d9c35486b10d66111400880f31cd21f2c3f7928d0c0e289c6698a1687b70f6c97a44458e4611143be838f0bce1ce42f080ef0bb6069400b876710461de49cd923f236e1e823bcc011047a4e12222c5e70e7211141c747678eea1d8698192ac8e730e3c2668723a3ae288c3028ab48e434dec586471f8fda1fbc00842598e7a09643a347038822004203fc5e50bbe133430f40318e0600c203ed1bb235d01ee03d807f00fa0042387c54b0f3d1bbe0588f808ddb073430c8d8a8dd3194c56d46d79d821792368c21b18911b2e44283d908c51af65878fc516211ab6441900686eb50ac1ba46a5854e0c02347caf914ea4c1c51f468b8bf632e233dca81060e29a233cc35d1bb518de4e185cb1ba1186e39c8dd08c17225471c846d0b81066e214842b285e00420bac04d1bda03a464e819b02e917f6179840b04662c9c5b181a3067917d600487a10f3e43f40348ffc8b9b217c16488628b9317cc37045bb80221adc86445b9885600422dac86510c620e43e88ad48b5f438c398459f8b2243d22cccd99248115f60dc860b0dc915963438d4c8abf4ffc2de4553985e1f8c2b4873487fb205c409875b16b6217496a43fb8696086c5f883fb07fa0c1c5c193130b99085610d834b0eb61cc440a832d065206443858735042a) (q (ReplayFast.packedGroup 6 0x4c0c4ca447188e2387229dc06900ca19f223dc4730c523a3429d847b0ac6313624c8dd7097d30665a8853d0a8e3d742e14bf986322ec6412820a8ff31dcc97682830c7214bc3fc83a2974f3f5c0084b97904a22fa5baca7b069629125a7c5890d0a1b7a599c213065928be065832c93c714a49ed497b8f7625ea4bcc97912f73f3457a49799c6a4a024b3c689145d25963838da6928b228445888dd113211bc7ae48ed81d20d0411d88ed002123d61b2935f067523b63098c9a820f05840b28106916f339c51947f9906a108400847cd9256146c7e742cd859a117a138c75b04e11ece3d087a50af614ca3b7c39b04e2067c16c873e8eb70e6c210841f0021034606880cd1665066e0cd91ae8e8319243d9469595fa2c2c3e68b048b0f2e5c57e4515a58a47dc4de87210b46473a280c0e91bb63e241458945152a470c2bc87a6817f02fc05744ed89da284c32086430af20042276c14b16e910963be8bb0855f10641b181cd167e118c15788f485d31a5434c88bc85c71df460c424b90723b8207dc60d0d063e8c07d85c8802b30ac30a8014819f30ac30a84cd002b398c3ba80e70bb616048e9400f8d024822006c00d001e29847238966801f0054528800f14be28a41618a5d001a295c5058a47149648c412580ce84b721bc43884250f35092e3e58a2914ae292c4bc8a49049621ec658424b94ba292c5148a530c92325c3408877116e296a067c75b148e086c5058a4b13c625bc4d68215149e2d6c39a8d43102a1c2c395832901960f9c1f88895230a3bb45298649192d00560068a57058629745238a4b246228a40048a61149627f43ad8a470436282c96a8811102a24fc399832f0d0212b406480d30bca293a007ca290586003452b8a471416292c918800f14a20024530882f12c9003e5258a5d0436278c4b7800f149e17ec06985ad0baa3f24280400f9066292c52e800f0d020b8c49f8a60801f297400780cf01960324422875b043600541948815174e1cca00aca4b13c625bc4d683e712f60fc443b87cb0e6a350c256811b0bc6293430891a2801f292c3ad821b065e0cb41f3897b102a0b8c6a38b5a801b0b0c52e8a0b148e292c9188a2913c625bc4d68015001a297c419824b149e096c53089fd22ca401449f8bfb181a2fac82d82e90d02294c00780c906560cbc40b830b042e22cc59888dd16a2225409c86570a2a18c2007c9e312de26b4250800f1499096e5258a0b0586297400a800d14be291c51492310496293c171825b14b20fa60ea920885c71a043598a530c9a325a125c5fb01a616b42ea868b1f923f7c7d784ad0d02298412583e72412490a125c0d31066278c4b789ad065e416c174820f042e42a4598938f14b1003600a82c314ba282c5258a47001a293c0b78a49049629844fe8bdc8497092c529887b09d9092e52780d31186323a006c845002a18841618a5d1416291c5258a2913c625bc52d82ef001a092c529827d037241641f4897d054a0b8c0b2864f222a16fa171d0671ead092e0ea9184801b292c1618a5d14b628a43b680151416291c91889e3135a29844fe89671072459412587cb0fb21f5c5298863181a1a0403c88ed001a2934022876f2382324c0f9820f0e261e3439f400d899a1284006874684972fec52540158586291c52592311452294400a8a471416034c52e85fb001229844b387cb149627f44f1896f135a1fe48b2832f1022205c185820f058e2f8468e85d5166222e425688950e8212bc526877514b629541778f41023d00565148a47149648c4528800913fa282c52781d5002a33243548bf901923bbc195925121f1005651482c314ba292c528800914c207545278a472462259c4fe87271416278c4d685e719861e3c6668a4d008a1dc48e08015169e06e412581050b0e0b8c0678c4c969f294452787cb0012298452389e3135a294c35487a1169e43e40478d691eb615b47624015949629440048a6113c625bc4d682ef20b21f5c3ec8ddf1e822f8c76288b9074a22b400a808e999b1844664ca5b20b2294a661ca510012389a4b3c85713fa218442b89fd105e20e441d896714be294452488650d024c048948283079a09c24b2c85712c932f684f8a3892cb295c4b28a468ae31acc2ed8571229d32e63ea8e66996b0b7496f4cb190e221bc212887e801f194c00744ed89da4cb443f438d8ca60e32655c3f91ac93276331884c99371ad48214c99860e2452644c733058e1cba643c3f924f11e6e362879a98fb10446b94c7987ce4e8c7d746d798fa25d407786d698e301146ec46d78e8208ec36b4c6f8d7e1aec0084c6d8be22baa635c30919792f1e1b38bc698cb17842ed80e70ec12f1e0748bc698c71a8482b4c51882a105c0084c4fa37619e2625cc4b033a005a625d34f033a0542621c883189d30fe26985da987b1b7c370854318c930e62d685191ca6001473b4c3781de177a617cc2f0fc63dc2618d0b30671002e3be800a81c3184c07041bf9f2a06fa606c69d07f2218a070c36301c1112e60684cd08962ce2609c4ad24152fce0c8886297cf194c6604959982625625f1c3f3035a110207ac1a301e92f6e349917497af13346ae4b5f8eae2d7c40a8b5a8307060c5484bd394fe17c4540472b902a1cac1964b3f839a0d8c2334b0196022ef2489cb3f12252ef654889b3001226a25ddc6b30bb5) (ReplayFast.packedGroup 6 0x114400881ab156915163ef8055118a232445c88e31ca10afe26e8829162a10d415f875125e227a468e8bf70b4a20944e485c10a8a2a0c183934d18fa2b1c15a85cd00221a046c44ac780aa1f7c1858309117a2cc4800860b091e4b02541c0550fbe27a468e8bf70b4a3cbc7cf84711172228c5988919125212647208701140b035476e49c980aa1f7c41292f110522c544f48d1d0b4a02c40b38319081227247978f9f1172228c45e88c5125223c405c80051cb2035492785d5065a21d44c984be93930c1c9a68c7d13911d4621a88250ea211cc40b83070b7e2d040588c7d063210244e4c39b07ce103c43080110f96360215fc829162a191c15f88250ea211cc40b83070b7e2d04058922906311d4602a87df101e20bc77a85bd0b7e49745218ac913422bcc74c86e11d9e2ebc3a8815f139111ce3ef80551ebe3cbc2398abd15ce26244f48b63109a317c917447380aa1f7c7978f5f0ab622e445e8b311232234423989831466207c2d58e3901b62cca40fc5bd1e5211c477d447380aa1f7c7978f5f0ab622e448c8f9f1fca16945fb8c850d1a11cc2a084f309311bbe49484be80271f7c2e68d1f0025060e541818315090f4600e81f5103e0f441b6882902da2c5437782ad0632208c05880f70b7d207e00e81f5005203e421a84dd103e1bbc1df8301081e0b2c1cd46ef9b3a0db441186ee903f01543ef8829162a05b46ce8a05134a29145748adb103e2b2c5498a8b9b6214941fd89c8940b1f7c02a8829162a367c4e1886310be17343c28a8d15062a0420387d70f9e228c7d5893118711bbe414913b110e25e44e1886307ce11841d283bf09e1043602a85ed17ee281200ec8230c3200740e681f506da209494391e1227605b408687df17ee17b468e86971f5e13cc0648af30dde048a00ec619039a007450088230da607d44d68a8b13662b1c5728d1d0cf63d7a545c1cd003a18645458029135a07d43698a0107a6208c56b80110b361bdc323836d104a2dac0588b19170f3d0c5644b6b8632048c204922507412c663b98011135e14bc6c38cdd018a191256bc3d3030231f4563c7df00aa26cc5638a9115262a044bb8a8d209a27a42f68b631662317c8244ac780aa1f7c310836d060e2b1c6e88f2f07fe425456b85a295cb339c5894a8b8c32073400e882303ea26b41b68081205e010c1b681cd0c3228041e98ab50da600a426e89b315162b1e4bd8b12951701543ef836d07a62ad415a8621158e2a2c1838dd1212a0ffc2d18f5f15af03245f58f65024622cc03c86370182237447d881900d60784149879903170e241c8815b03152a2e02a87df056a2a445408a2d151a34744f48b630eda228c49b8593159e21847b387cb15164a4c9324acf87ce21746ff845e958f270c5638862803b07d434086ab0d5e0044567801d10462c4c4e18a91077e103c6a94acf86da1aac35780110c32073481780430d0207d44d6802912f620bc4e18863158e0efc5a04ac787ce2ad422f8a81145a2a341708c8f0eda0c9c1294ab5881e0e6c165845e940b3cec8b1428f8b4e192414749b9905e26e2500c59d0cd61bda4eeccaf08c526b64d6834b03eb208c53c81f514e9275e29d8890903707341b686f9103623bc358859d00220f4c89549cb8d621ad400849ad904a00a44118cbc92370d842fe47df935a20944e589d70f761f7a45dc4cd1cc61dd43fa874323664ab243cc77d099a185463242af91060aba437c86f10e243443cd484f8d623892415c367176d206e35a8b868fbf208c4ee43e18f420a2c1f0444b8eea112a3cac46f123624443ef459f80aa1a6c34e8f77054a194c2d38833117a2cc448e89110f2a01841d9816502b6167c2e186310c0611bc3efc51b0f6212623cac05511b2169c60c459f80aa0a942d385bd0b7e151c0b28b511ea2167c34e869b1661167e316837f10c513d62f68a6889e7015464780d513d2218c2e683231d6d0b56415842f05ba0b52278ca911eee2a0a23fcb011352210456c442d8bda180c55440ab957e286c6308a6e80e3109c1cd8283073a04f4035806f1ade21cc038884f0155044640687308157109c69f81470f3e21cc43d88790f96067490480090102020c4108823163210b42ab8485012e13cc25684f109ea295c3978701159e2afc56e8111015510b6004848708fe126c3788b6b02da16f421691e915bd10b63ca83319186294a038c427073a0e6c0378d3f028e04f46b7887310f621e4141806b033a0024040808316122b5c572884f00e211fc24d86f1156a167c56340718b4e2b942ab8485012e13cc2568ac7162a33ea037c28b0506051c09e852700d501b640d93ec80b3168c198885e80672b5441287de8043015401080331175015e3248d0680ab280402b805900da01bc0388055085a281492a4571910615c2671cce30655340606484a080f701ec0354cff8ca6321259dc371167533f61ad8233235e1df48594a05a792281267bc0f1236d28163dd8a0499eb1d1c8db833c99e7405c1784ced8ebe2c324bdc97b161925c64b886e099cf2e5c9424cdd8a624a242ca4cd9895a2604057465799b2196432b88b499b321341d987c51169334e17f806a9993220c8638cc899871acc44193d91985333644187eb13293326441899505f21fc40084cc39106432c17c801099631c0455f499590e221bc20d887e8cfb))) (q (ReplayFast.packedGroup 6 0x132405e882502a6046408585df13f601a44148891110e1b1c091415393f612b409181c101ce049a091c067002e00445098d2516823fcc18381fb26122452087c36d014a0c640848069003a208c30a802910520a142ed85e10216043c2288825216e22443c4888710ce34843cd410f8936484c28440a5821201a40148bb103d607fc0f281e3014a0c5c0848067002a208c00e86150b8e07d44d6802906da03e40b6801702a60e843cd841b16820c1c09185d9021e46543a3410f905218544fd8789021e166422f804305c2095465e4123883618540918c2b0bc227ec2568ff303f624543f990c708ba0b7a0fdc81318ce24d20b6c1c101ce048a052c1e503fe042403380151046007430a85c703ea26b401480f90bb613648608b39095a005c00883a1064612b420d80a510ee204c49a89390f9640aa052c41b10ee02943f98c9882a7075c00b83a10d9e15e42c093850f4e0f42084c015003a18540b68153021207ec10381c10d9e0a6c6cc42078212007430a85e103f6042400e801502da054c30a802906da039c3678d990ae6042c283831904160db418c801500ca0ab41548c4b08be0e8495e41fb8212097c00e4109803a00540b68153104618540fa89ad00520db441484ad099a13142648207060a071c03585df02120ac40fd8318860b20a42e3836d01f2209419185df01ce00442078fb4840f0db436781c1034e3ed20a9c61506da081c362879b0d8e13540e3806b060a043c26285d91ef6054c27e81190a22209425444fd863207ec057410f8c2a1784087859889ab1e6c20d86c50c2a00a41b6845f05f60c1403580c102460c642ec85070417209483a820a840f1854014836d0bb6136410485df09920044412841b09520c14288810f08be0bec7a3887682db005400e81f5135a00a4414816d038e01ac28a84fd038e01ac014836d10521b143cd82fb08361184433830509aa0bec1b681c70c2a0a142f082a9040e07ec064810f18960b7c1588509167a083c596832d060e4aa228ac1c1002a208c00e861500520db4414913b12f2221c27e86810d9e218c26483e7050a0ab423044fd84be13562669046850b0a1418c416d803a18541b6816d098a132427e8451024e04a407380c1002201ac17d81fb179a117a0b6c0151046007430a80290bb60db4414868102da1e6c20d846308be219c17d91930e8e411a0b6d13b105225e444389dc802b05b41e9801d0c2a208c0c180150bb511ee03580c117f10f464d989fb203a028492f4183801200742e381f5135a00a407c84ad099a20941918c7d03050c8e4d9832282db05b441188290012007430a85c703ea26b4014836d01f201a4443801511220efc4d985db095a13341e84451817a0ac409143d1904a0c8e02a87df13f626fc05283070b46270c1ff80a11ebe15b40018db6814b2a2454386d11459028602a87df060e168c4e183ff1ba23cbc7af856d1b6e01e405280a111f62064694839105321e6214dc10f0bc10a1608485e083070efc26284c90022103c509839b050a03120b6c1c1003a0024411836d1052221c00a825f0992060c0b6801084bf18542ed4183803a208c0e0800903ea06ac07c8435099a132400882b5104a01543ef897913664d1474f92c50a2a17fc349830707fe161c8338bcb05d60a6c72b4015803a31bc3408009104620a444381f506da060c0b6800912f226cc9a2801513864b120c1c8231052221c4bc801d06da13340b689b3268905b61df9044803b208c0fa801d00520db407c84dd064620a458a800901ee10d412f83d102da060c1df8bc5082604ac1cd82cb08be06ac3708acd1df23b7a165c2cb0d4905b602a8829162a002407b816d086a28442288983157616fc7bb81650f82458a228c00901ee10d42df80b108a22134239c7c1021911465de83bf08260c641cd882508110f4602a80f710522c540b6837b060e11441e8847314210f4602a837b08a20c1c07b8829162a05b41e8847393521f0c1d787c108f6260c239447b97ee01543e0847380c6247c40f445181ee13c41fd8a1107a10fee4d4884c87a301543ef80f710522c540b68ad914862b244d08a8b15cd0c8e02a87df001205b4014836d09ba073430c888306460f4423f83a507a61674278913515c20c1c34086471032213456c8a431592268439b83fb0c5a4ad409b847a87a3002444889c108c614ec5e6887f0df10c8e1df8996857f17b4562401d87a200740fa89ad00520db407c84dd10522c544bc8823057e494c22892f10de60c8c26a80550fbe3cbc68e8f9f13d216945fb87110e12228c45e8929140a2262191c6f325e2494c4148b15102e2f84191847315cd0c8e40b868d182a0c8c2e9447380aa1f7c1858309102e34744148b1501f22fdc3338473080a0c8c45c8b310baa231405c860a88e701543ef830b102e20a458a80f910c21f847b088c5104a02e456385c088a3494c4148b1508e6205c18385bf0162114418c8825168210241cd83e710c626bc92e4451874a0efc4268a90857f20a458a84dd057e0e941e983bf0a523c54228884d08e60c1c54844519e2a191c9a6830707fe270c1c58681025618fa15fc7df00aa137421a8829162a1d4497885a517ee0afc408882f1dea3c5492e90990cb6197c5d789d301aa151405c85c11d32114445c8e6f123224cc45686e31c0e1262228cc7d0ab2) (q (ReplayFast.packedGroup 6 0x6f22b3c567023d27860fd88e493bb06cc08f49378b26018c49b44b3813612ca14ecae701ee0a74651488d8fd61cfe39f82d38f420b4c44649d7a4b60ef24e9c7c303ad272610387c303890ef61de8ae282e305c462542df85be2bea367c77f0d9d27064008cde937f2a841a48a74936f133c69949ad9c8e3fc24d5cea3135323441054197832e067409342ad84d60ab4136499f8fa22d7a4cbc82314a125563eb8284928b081c08f493d8f7e1bca49cc0471152082a330c4050cc124d624189348cfb320c33e8fd4926b133c366491f810a020406f4919841623c41114325902e0c9248ac0850fee45c2471c7ad038914161ec8504919f249410548b99172146a368c1b703621b4245ec36f24011e9e3f687a6877b0ef456248b992220a1219ac335015d16e621485b8811f023c53048b58d1e11043a88442916706c434748b19bbe28e2457ca1b0bf62afa456cb1115ea488457f48a3818a190a450cda314b9227e6a1844b184511ee40a834b042a11ec6b4820a91330aa41054895949e16b4528489399622b020e7c62d0c52270c0e7489185360712435ce011585219e5bb82a303e11f7e10381c48e531ca4742871c8caf1f7c80044f38fbe13ca02ac0550cad20a602a8ffe903f01546da481b8fbe01544a242e98fbe0154174438d80aa0e32068c7df00aa03423ffc7df00aa3d923f0c7df00aa30f23dbc7df00aa32e23dac7df00aa27c23d6c0550fbe2e92272c7df00aa13923ccc0550fbe2d623c9c7df00aa267a3b3c7df00aa1eda160c05505811d463ef88ce8e431f7c02a87fe823f015408f41af8fbe06ba388c05510d51c263ef80550f25046e3ef8055023508563ef80550429120602a87df090101ce3ef805500e5146602a87df0a3101063ef805500811bce3ef80551e25073e02a81ce8bd301543ef85e883e301540f8448d80aa1232375c7df00aa1ed2374c7df12a91b9e3ef80551c6d0d1602a87df068909ce3ef8272879701541e5421d80aa1f7c10e46d18fbe01543d646cf80aa4062259c05509651b1e3ef8dbc8d4b0154457468f8fbe0154779463f8fbe31a230bc0550fbe4f4214bc7df00aa0a5a305c0551279176602a8f508b6701543ef8ec48b3f1f7c02a8fa48b3301543ef93be89cf01543ef84e68b1701543ef90388ae701543ef921c8adb1f7c02a8dc68acf1f7c78f45458fbe0154702415d80aa057229dc0550fbe3b4228ac05522c5141e02a915c89fb1f7c02a856689e301547ab418d8fbe01540c644d58fbe16ca0f7c7df00aa07ba254c7df1dd511ee3ef8ad088ab01542c5444b80aa3c1207fc7df00aa03fa208c7df1c710fee02a8dfc87a31f7c720439f80aa1f7c70d437f8fbe01546f3432380aa1f7c6e543178fbe39ba18ac7df1b2d0c163ef861686031f7c02a8db685bf1f7c44f42cd8fbe2252154c7df11310a6e3ef8892850b1f7c02a8b3084171f7c02a88bc840f01543ef88b883ff1f7c02a88a283f71f7c02a88b280f31f7c02a807883eb015445041e580aa22d2031c05500c5078e02a88b083af01545a841c580aa22b20c1c05516a505b602a8b3482a7180c55640f5867a03d419c411980aa1f7c2fb84b7136d043e9988afe82132a3c7678a80814b20ec9a2402f8efa278200ec9ef0e41005600e8615002a00bc2668bbb00bb007400a8615005e2f5c5ca882303ea26b489d805d074a0f4c1df859d014a128494a80c90c8e112c943884d1ba22a42052cbd7099a1d9c94387fb09e1017600e80150c2a00bc5eb8823227613345ca805d0d021ac43b38011250e00bc00e836d005200540e684cd10be1f2c3a38d2123ba0b3202ec4cd04bd00be00e80151046073430a805d0d5228041e98183005d01761b6801d002a208c0e68615005220a405283bf0232220c89d805d0a7620943c49287247e26ec180845f07ce104443080110f964c14535405d802a208c00e836d014a0efc08c88832276073430a8029021e16740e286f70d021ac4008840f0212117c56d8b1300ba1ba4165839e821f0054411801d06da02941df8119110644ec1bd81cd00522094943810913ce1614087815310c2161c0b68ba31d2105b63ef8999147e2b5457c8aef2016167a0a9c9fb159e2174091c68f15dd043e1df836d1556218c89683e708f6502c1cd41098d021ad43588aab10c600441448c52814b007400a88230c2a171c0fa89ad005203e408783d3014a0424412811911064a1c96283231ab6374208cc823039a1854014836d13ae206a084c6150dce1bac40d40a5935a07d400e8015104611fc0e68b7d0212043c1e985c700520db407c80a502321a044f3853b08f620940eb8b4101424a1a052c109109a26ac27886e9014a488a087c015104611fc00e81cd0c2a07d4014859d16fa042408786f70d02046442693450dd104669a28a4515b62a4c57f805d0dd218b4183837f25a9043e4d681f5003a005441181cd0b3a2df441486150b8e00a407c8555104a1e2489e832282132c2c5488afd162602961ff8ba2802b02941df801d1046005430a81f5135a0db4412831502da2d0418383a501ee043c26685e10bb6032408480110d9e401c9cd87f7083611546a282de821f03dc7f983fb15b22bcc2d38841184d04265a090c3218244ec340884d13862c4a052c0151046007430a81f500520db408480a50632043c25684cd098a) (ReplayFast.packedGroup 6 0x2d9c06483e5144913b64088ce287cb02ec05743e1818e00cc419888087bf2f1452f43c988463cb41afc2c310e22cb443b41d185863f545969208834f07fc4a8417d85862c3c5648b171f4505360638d1908fd031e00489b3018e0534062828b0f42031c00489b3029a03140a5814513024fcc7cd806b00220d7c692414d818e26042ca40c782fa0024063851f105e2144298864317721a044d9880f07460e7414483d5029a31bc2428b8b159505f606385310c862ee45b5898a818f0b0c00489b3018e05f4509839d07421e2c14184ed0ee6069c0088bcf162a074462e41a7834e068c32293f1015d0746004882f12f105f6063800913660744004817d105e29820e8d22b203505f6004817d018e26cc4078a5f078e406c1e4852907c2228c3238c610c8a31742df81a516e105f6063800913660f041e1852916d2228c630854e818f00244d983df0a5214bc3ce83a3074243443818cb516d6406c00884210c82191c0be8d8f07ca074435e80af018e22fc4178f6f0b411af6161800913664dfc35e882f172e209a35ec2c3041e50544088b13154a3cac53c43df8c8a0b0c00489b325da1f2c40786810b0227b445186470ee62dac1d1828918de1af458b808907be02ba28fc009136614c4321851f25da31861618b0f0ee617fc57349818c721e7c00489b318c2031431c814b20f200244d98c61018a18e40a2857f1301318631c800919d626ca62ec51f001226cc62e80c50c722da262ec0091366346428f8647101e31742978bcf0c8a2b2434085a1191602ba62ec0091366278e79680108a3f0b0c00489b313c6147c2988647101e203458793670b7a121c1268c5d27ea2bf24f1c9e3159214c400489b3101e2ee43408c61034e0e741ea8b8b090931865dc8009136633a466e889c93c714c44f18bb9262e31ba4f1c009136605144f1851f8296051429892ed262e01ac28f801093c72c2c004853113662c4c57989e3130326042aa92ed00d5278e25684d1184a2bf22a7c009136631842a791b50c861c0c4f1454f8586032400489b3161e153c381852f179e19147918ac88a9f0b0c00489b301922c3c1d193db0512153c322868118de323c5644c6198ce3184058864720ed31860578009136631a43818bb918c20e8c1448c6e98c3319c56480091366203c0578bb918d21c0c1ce83d518c131a67cc8bb88b430b0c58785a11591319e00489b30c8614a42768c65a036297a630c68119b2174262dc8390c65314e30385bd0b7e02dc3794c4b8d0e192465147098d221c22459c00900651fde0db88b2806f1fdc01b49e19e8211045f58c0d13c115d62c085750ded2c4655f8ca115592a0e2a787a287cb05f41f2485190a22c422bdc9bb0f4a1e840cf857b0eb5230636f898718951f861d2916b088614dc0db81c4866b1b7c2e8855d0fc104760748ded0bca13448ea8ddb0682348c08e8335028e38a2197cd1f1cd60712163c2c7118a0c0405c81651ef10c0604f8a82858f23041038ea3058e0cba153c5ff0b7e0a9c2d5830080072fac18380a100060c02625c5490389310633c85b901d21b1454a4c3d8eda095261cc1e30de623245704c27899200422eac72b0ba901c669f839d073601c4037895d0f3d3066209920898230f9c8114bf7862a207c3714bd79fd2062a20ec87d2012304420e4bbd846621246289022977715643664bb78a0e20625b2c3c510fa104c9378871113a06845b24bb18e621cd438584bc928707ec4a14baf853e0bc24b8c2c509c9082610482b0929305942df489b880a226a1dac2a5121624cc4a483b500c205940b087c90b8a12544b845b58fa216d465b885f07ce03244068c5b067d2e9604d82cc972b1f1c3cc4b7da25219da421c1911085016e3e8932f00b52b661f3915680b71f4479b84b700b61cd4386891889cf081c7d684e6932f183c62041718eb605c41d140338066265c56c4b7786c623d23d9d3b70f652dae16e81a716bf160400846cb9ba23d6c065816c80f71e7c037c289050601bc00885231c8a01ea0e5c88507b21b2c23081cb19a51c0e2078702932b220c4ca4b598f821f7a3fac7c503ad1ab644186ad05f226543fa80108c1b18340838c9c96a716744774b5180a6327a59ecebd040e0f2a528c1d7280900ce0198a50967305843724b358e0230bc3cc4b33858a1cd2598c0d508952cb643f888e89871d4c2614b199fda005257dc1650bb107660ec891895cb1c341544843832a323a26dc4db10852b862e0924d01712b6e4178be116c61f7a2fac7750fd600bc8f3873d084e08b42fa4ad78eea133407880ef093a4cfc24249f78f4a1e844fb857b21592b560fc8777220906660d2819880272d1c0094ad180f247f2567c64d195129163808e8e94130b4c8544305905e347c36f884d060a150c28a46c194121b0251aca3500122912566c43d030e110a563c3551c1d2aee0e6835d077e103447b4ab58fe61e6a2e4c6830b912aae03c8902951f0dc46bf4213a12a084c0504a8b981a3b8c1034035a54a00d2541c09b0655070e0e180e5024d006600c82b094d7009c01185c2942322a40f147f7a0521e6a01bc037142221da01bc7f50fee00dc0084a118b72134c8fc85e4827302740ac8138940b0e947ac4a01828e0e72328c4970ca232124f8c22b133527be059829a93cf2b9c07b8d06853b0a7458549e193c2)))) (q (q (ReplayFast.packedGroup 6 0x24530843110c515362e38d1101920cfc89f83e7101e225460a88be8223294c2e383311b4a0b0c107823314ae04445268759096e1532088cda5058608cc52b820f0b8e0cc452d8b230c0a29847238111198918162e38009006636945258353141601345298b1706863e8c06486491e8627142e445ef8c8a00ca2ebc759096e1da42eb87e30fca26a22f4c4210675109659b8032855b08cc21282ad1f2234aa2eec5dd0586292c52f8009006621fc7c590bf149117762ee881d14960d4c50582c3068625742158d0c8bbb1f2c1618da514960d4c505881d0ba2293c0168a6110c2217c6638ff107ce1a04524803324ea279429787f919d618122e8ce25139608bc0748367067916863a987308a0707742814595805a2c2c6628afc87cb0ac41f2433986720d641b080dc85870b0ca0a457985862282048c2c30121154616188ac80170b0c005407f858601fa084c2c30211153e1618a40822b0b0c08a40f3858603ca29bc2c30e450f6e16183da8a670b0c8d145238586251a1c7c2c3071d0dde161837686f30b0c1bc451f85862222276c2c3154512ee161861c89370b0c53b447f85862c22223c2c3110d0f861618b0e87bf0b0c44743dd8586187a1eac2c314b90e5e161878686eb0b0c578431185861e3217cc2c316350bd601392b5130508f611e8a5e84bf146c318425d836e1b8211ec64d14a507a6264825e806b00d439e419d8f363e4c43b4199899216e41a0417d8bb205de0b28f8082e300b457e8a7916c22bca0a6c7050e0e1baa09ec17d15cd04be5a68d19051200443cd852d0aee0ac42f24113805a213207bc081010a108c0048fa722aa0b5c0b840e595e60f8457e40c785862c52053c009006600b407b8ede805b00b44b0800924a500b6063803310660bd4063847f227605344ae8427005a34fc500802d018e44ec0a6817708fe2574213839b05061e7409e402d818e05dc0168033106611fc0539419018e00cc419913b029a067423f895d244e1e7463282c3047a031c89d814d12ba0694072817708fe109c0cc91a2814f05dc01680c7006620cc23f94190586067407280c7227605343f587130f0e05dc019883315fa2c3c4d8875308fe257421381810f96268440692210e5e07a48d180a70bba2b22053c221043e20444078113166212ec103811f025e02d405341e9818e00cc419913b029a1fac57e8ab5159212e4223419d8586031c89d814d0fd61c4c3c4847f12ba109c019883303d229e412e819d07bd07a616181e9161d05de16180c72276053401988330fd62bf458789b10ea61c4c3e584ad283d00b6063913b08fe05344ae8427005a05dc121cd3f140105de161802d047a031c23f8033106644ec0a687eb15fa25742138b0f02ee0f8453c81e9869250645524177805a031c23f913b029a25740728177028e0e5c16180c72276053401988330fd62bf43e58b0f101a40ac9108a43041e0f740f44177847a031c23f913b029a25742139351013205dc55a85e482ef0b0c0638033106644ec0a687eb15fa2c3c4d8875312ba06043e589a102ed08f616180c708fe00cc419913b029a1fac57e8b0f13621d4c4ae842703021f2c4d09227033a0a2c1ce83df0132447407281779592044e051889e805b0b0c38980c72276053423f895d084e08f43d292ed027a0e5c1ef80e502ee069401691a3178a209a016c2c3018e00cc4198b0f101a44ec0a687eb15fa1f2c23f895d047a40ac52187f300360c6c121871305f23fbc0cc901b005a0dd41338269022617ba0ccc2c3018e00cc419913b029a1fac57e8b0f0f96488410f880d205612141618537018e00cc419913b029a1fac57e8b0f13621d4c4ae89a1101e203424383d50aa2126c0cc8ab70bce4934433417788d6031c89d847f029a257421387f30de2111c0d481770621111e16180c7006620cc564913b029a1fac57e8b0f12ba1f2c4d0880f0d021ae458b85d1244212ec0c185d281cb031c0198833227605343f58afd08fe25742138a7907c20b0c063913b006620cc53c83a5029a1fac57e8b0f13621d4c4ae81810fe21f2c4d08841226e203c40681a501ca03c431a8a25159217ec910820f088e2e345528e89040e2b444ee843e87bf0b0c0638033106644ec0a687eb15fa2c3c4d8875308fe1f2c1a183df14f2433c84843df85860f7c587413d818e44ec0a6847f12ba109c3f9839d033a04f43788311862201aa1f0c2c30f962c3c9f783408623031c0198833227605343f58afd0622255c24d848486230b0c063803310661c4c89d814d0fd62bf458789b10ea61f2ca0f423d818e44ec0a6847f12ba109c3ce839b0a4e031c019883318ca11fa0a6c4ed018e44ec23f814d0f420a243cd887f0f3e15e406f852707c20b0c9cb8d6e829b1e7c16180c7227611fc2768523006620cc7b5879b15922c3c43f888b0d020f84579814d134215e429980df0112109c6b7854f047a2bf428f8a7901ee26c41af84350bd108f61618b0f0066482c2568f6b0e7a42a411e8a7917ca0cec1888d8c847b00cc18d823d0efa279c55b454f90e244ea291c0c7029a11fc03dc07b0f41147e1618341047e211c44743df86920f7c55244ed818e13b443b913a89db0b0c063879f08fe1e84144913b084e0044291852d0f6600cc4198f8b14f22c3c2098aa5069215dc1f3814d00de20442768ac90656) (q (ReplayFast.packedGroup 6 0x121c2d385ff18b1019e3c183d50da63b9c74384c500ce1c940fc82b1051e02c4786409d813a1ae207bca530bfe0f52044c1a114a60f542ff8a5b0112297c0d08a5311661f04016823d109a0a9411a85c701ee291c21a896f169e0a5c34481771416085c0eb81a9103e248c14285790dca20042c88807149a21e452b82211761085e0bb8a0b052e1a0452d808914be00b40d08a53116608f44269243046a0bac0b08a490dca104c2c88877149a13644ae417794b6022452f802d03420f54459823d109a03dc523834d02ee06a60d08a5311660a5c3448a5b011208f45a78a5f0f8200b442682a5248606a452a80f7148e10d44b7851503ae15cc1428bf1041e088410b8a5714521fac8f342979166068452d8089047a294c1ea8b4f14be1f04016884d054a490c0d48a55046a03dc523843512de2b3c68f86e1149a14540eb81c50ae60a5c103881f056a0d343cd8bf10442085c52b8a290bea482214bc8b3030204d44ae862e846b03dc52381a114a610d41ea896f1166293c58b8331024a3e8c52d8089005a297c11e8d1f109a0a9473e40f7834203dc52d41a18342232c922808914b5068611a888314b62fa40d0423587aa0a5c2fc8234852f448c20d887f052e073452d81a1056f184c2b841a187aa08d40d0887f08ce0adc52b8ccd083a491215bc8b3149e16b411a83d5034221fc2fc8a4712de104c8918a4921f2210414b8a4d10321c2c24042978b36186489a4235846a22cc5278a4712de296c0448467005a297c1f38413224643e42ac86cf14ae3334921423594b6330c52c808923d906862bc888308360bf43fc40f7834203dc52a81a9811244020d0c3d514a610d44b788b3149e2c5c19885ad011200b452f823d0c52482c68f87ab109a2d3c23a853d0a2a146c495845481ef03dc52688bb067e295c4598089005a297c11e884d248606a40bb808914be294c459823d248600b442682a512de068407480f11416257429186810f360ad40d741a98832179c13e8ded23ea1e6c1178234834325bc0448a5f14a622cc3e0802d047a213415281c51242075c2e380f708322d3c14b8c07176103de1ea8a53083210d44b788b30c121644044802d14be08f43728acf109a490c5a781ab054a1f043408689118605840a7920910ee46740e285150022295c3e5820701e23df415c82bb03520adc2d0812b102a0e42044c82110fa022440e8a49082621c4439858108f6025407b81a1002111ee044881d1492104c43e887310e222cc23d881b107a296455a8b64811321f404481d521f23d2c1e2839d10e221cc16b81a116bd022640a887d07aa106465d88710f9616046b18a59118e232c7ea808914ae0d04413c20f0b41207645988411037075491b887d11663f542518b6c88f70754233c47b230a208440d86ad149e13b4251846714ae280c3e5899488f7297c23d8a4f1986490a23dc88308f6119c439447b9452291c441847b14ae3f54922447ba0de332452c40d781ae11ea40dc88310e5119e523887f116616b434083d505fa119c1b8881a88cf21fc20d8883116616b434083d508ce073440dcd9314151fe61a18f250bf11f8e11c8c308a87150c40547b38516004216cd08f05b219e23d2c6a117e63442043c619009a1424773859d0b36021c8b5875a829b204c0a642f799e60bda02ac83300a91e5601689f28f1b0d644ec42978fa60a5a12ec66304b90c9640a83248f0f134449a46c98d1a26e202cc83b00b11b16206878684af169c12b407b9a3201ea310cab10d89005e310801682a318840a846438c421b22019c6430065190632080328f134c6c01940c5818a00ca0a1c143006514ae29580328ce719cc01946398c7200ca09fc13f006505160a280328297052c01946718ce200ca35fc6bf00651abe35780328d571aac01946a98d5200ca337c66f006519b633680328cd719ac019452f8a5e00ca35dc6bb0065148629080328a6314c401945298a5200ca089c8450225053640a814c8a3320e428c47298046206a30fc653174111fe3808728853b188414e4123824611fa055c61f01551e1e1b188f68703194c1c046178f8a185a3b9c62113cd1dc641c8a8a814b0dec0524769970e0f823acc36312991d5e3038b848e6f21b41f04723a7520dd2379cd7b06e90bd617a8bec8de31dc456346eb86aa265a068c5470f29000600080d08d8f20e46064347868e2f8a362c2f313a908163ab82048d7b009c37941f1804a07c235cc0270d8d105620a910a83d31b140f4464598a22dda0cdc77d033518f61ac938c82930d6c0a446359056235a120c36b048116de2db83e0851718444d1406f851601ba30fc8af06e913d64df847e893713d424d461d99da2142302caf709351116222847e89db4fa41ea4039807213b22e9d36707c116d639b83e084fb09f41ea454da5b62d2224ed38b169110c64b68bec867f2c8c1ea42ad893a3b9a088c04d0559002e31e803280133694161834314960d4c505854d162e293c198811108622934026800914c20ab452b8a5b1646391c6628cb70b6a20ec064800b149240d419f42ad8efa0ab2004c54d001222541618a4f02220cc458b834326f2174a218c54d149e0444218454d9b4a0b0c5258353141607548ab443194a6182416183430b8e0cc42a68a570b8e36941618343086241b42e944319b4a0b0c1a1880f112a) (ReplayFast.packedGroup 6 0x1a0446184cd11761d0c523820f065a03246bb409f94b602d452c83d500e2022452588b3013e1a142c883d50ed620f4304896f0b4e192440c86e50f221b4205ac04f016a1a041f440b587aa296c459809f8c9232a2038c6d3009e02241ea88b314b601c452f83df013e293456787ab0d02320c52c409f81121b4c52d807114be1eec52a83df009e1dd433e924280e301c440b808907aa292c027872711664a5c3f5882114aa02d4526828f0bfe19242de848f013e051c90184cd0efa42a439d82d2828f19241ea85ff051e1b4c52783311d9e03ec7fc84bf0172233449440b59042295402b88b280e3296c05a807114aa1b4c0d088b2816b01c452a88b30d0a205c40883d5009e32a43148a4d0a2e158c3ba8a5924063b3c527407191661c4c34288171022013c91c81410a261924314404f84e6066405a821914a6296c0278a5507aa022452582170352211452b874d094625bc45987bd0f7e01c40db81d703ca243c0d881b7102e204414287b71d12202c1dd86dd0db62c72038c147016a022452582170352110422183e706fa0e940388a48833302d410c8a5314b6013c52a83d50112292c52b874d12de0bb417382ef0f7a200c40487f72442308c0ef819904162464475830b02da11b423f41998432294c1ea88b30d1217fc37140b58432294c0278a551166015c05a40218f7e008205ac199052e032405a87cb053502d6459884114920864529804f14aa0f540448a4b14ae1d344b792211846083c05a86830be612346788a46853722cc4208a49101e08645298a5b009e29541ea821714ae1d344b787d30faa0a6c34086890d06188c7c5820b016a291c60f8327043e0a3c2ff85bd091e0ae618082a8853708645298a5b009e29541ea80891496085c52b896f053617cc15c8185032230ea15cc7d50fa6081c3df880111810a6e52d8a570faa1f4c10c8a5307aa022452588b3051e17fc3248967194a26aa14bc8b303322104407821914a6051c52d804f14aa0f540448a4b035221143c78a570e9a128c42b9085016a308c64487cb0fa60a3c32482970bfe16f4247849712ce1a043db81fb11b2244409c84da852f22cc10b81991082292443b8f8b07ce0cac52340b5916609cc407821914a6296c0278a5514ae022452583d512de1d3414785ff0c9216f42478967097a094c49080b5023d09ce10c8a5314b60f5445985ff171d066602784a303322062129c4bd124624a41668ea903fd08660a3804f0352128c45985bb0432292487c81991fe908660d4887b028e0754439914310fd085e0d4814701120f5416185bb001106a652d804f0f2d06662d388b2828f013c91c408b8c92407a027c82114be490c0cc8a491042297c016808b009e294c1ea80891496296c19f871314ae25bc459878f028e291c3e18d430b4e08743298f7720aa1f0452783a5038a078c359892b123a06a40ea887712ba2804235829b07023e042e18603093106a60ea8d3e828f0664524882114be00b40448a4b14b625bc1e4895d0f86108c3c788b30b4e194c7bb90550f820e940e28c171a7e24ac09581470c5a18c423583688333208452f808911664b0c7bb408b9042297c04586811fee296c52b87d50fa61f2c0278a5307aa0224525887707ce06641e4814f26ca17745ec41998f961a0443b83e714be00b40448a4b12de0b0c388828510064f12045cff70f96013c52988b30116293c3598f3f005a297c0bbc6530b4e333a045cff70f9622cc2d6879f0a2620840168a5f0ca618a2027c3d50112292c52d833f14ae25bc45986d3009e29342f88a4f042e019e2c886091dfe202c173808b096a019c344820b115205dc3fb81b90a8e4ff20bbc6e520ce193c347408b8b22202c173829f1dfe182427484e30a8e022c3a586e50d121a14327802080cf1644371864b0fed013e04483d50da600245258a5b067e295c4b788b300ce010c0d4817714520bbc0278a4f162e0cc42d68253187a482c7d182190e5a3bfc151833504e6193c0c88314809f019c19f83d50112292c52d81a902ee013c51480430da6002452b8c93041e086c52380e9033217820bbc043116605dc04483d50da60024525804d0f06282c13e81b9020a032414b86491782325a14bc6d307aa293c198920b11fe1b8a0d4c06700860f540448a4b0da600242f384fb0352013450581b9020a032425d808914960f5445986491866325a033c8b3067e0f540448a4b14b605dc369800914ae25bc03385e703521e0c14b8615141606e4324828f12ce325c5a786e5016e1a042c2858f0a161a3c25684c50882110c65683e70ea20e9452c88771492090c4ae429787aa08f61ca8a4e83530f540448a4b09ba1c4c52b88b30352293c90584b9149e16b4369833107aa179c25d8649051e43d42de8ff90a7e03e411ace591ba506a60448a4b14b628a417786d30bce22cc4b788570c2a08d40068a0b06f2162418d905912fa259c1f38751074a292456890911a923ee2033c8b302ee1b4c03381a914b60cfc52b82350b0a142425684c9195a296404488b3104200b452f823d07be21349b2886f0f5e2ad4299423594520f540448a4b14b63bfc10bc7cb1fee21bc41083de835322cc1ea81770da6293c58b8331241612b428485850dbe0686410823c80cf02241ea8a4b11661e0c28885850bfe19241ca8a4f0dca019c44b417787aa))) (q (ReplayFast.packedGroup 6 0x11ee3a485790eee1df452a8bab149911b652d809b14c20b0c406880f107620e452483c508d2294c24c8e47148e126452b85ff0e9215e404d8a61090603e412282c3086a11ec61688650d2616843978221041601e44648925120612d425e800508da2b8225ac591175e3df224cc5ff0e9215e44b7848301f209143bb877d14aa293424a8daf0b2213ac92687bf1422011a23dca4712de15e404d8a61090603e412282c306860c742d08a570eee1df452a818714990f5e523801914be026c53082c3149e0f5c41d883914920f142348a53066238b419dc33b063e2192234c8850cda21521ebc01914be120c2bc82c3068612640e6888508f60f5c17f84688933293c04d8a6114a60cc419d885e88f7291c00c8a5f0136298452d82c3110a19dc42a83c521f229241ff8e010b460e247068a588033291c04d8a6114b625bc41784b50cca199c00c8a4f0b4a17b45f0904d1a3a272200cc4b50ca6191c24182c30932294c0e686130d521bdc2c280190e9212d433386650af2291c04d8a6114b625bc12282c3086a41343dd87c314aa1a943bb8e471015006625a86670ca6199432384830586291c24c8a53039a15e404d8a61105e211452d896f0686491482687c303ae05e452786130d52006437b800b0a523b2a0bcc9e91a3a0a1200cc1cd0c3235d4376801902f211ec3dc44b581362984417884c8933026c47c8a60890717e41ea42ad8d6230fa05dcf33001500ce0a2878b02fe02ec298803284c707540e540a9809a35d46c58ad50152131c15641798c2a0134241848d0252004400c817904c5123607384838c2a362a23fc04d0f06422223dc04d0f06166c30c8d751b32357a235c7770c2625d48f3822d27f1119e14984298a5e1076355800a81871bdc061856f0aea1e8a20dc6130ef10b8644293fb05fe14320c3c3e70b2218243b2843507d232a43a581ab02c6061c22f82e110161efc3de87d917ed0fa6349869110b62174405829f202e2aac17b43c98d0e193400943bb8a52002a1cac7d10ea61cbc40c8cc50b5216942d585690d26094a00cd07b00310df6297879e86eb221433b86fe867717e42bc86d3001210d407c8a5b0be60cac5268c8114b216943e88e4b0fb20ccc0c08525005e29c219ac14500650cce7468c8d0b4a010410580d5119224948d58ae086573eac34685f30ed6164473d874b18063da46468185103e258c18b43018b5a20e42f98ff10b9a318c80a8e4b119d0aee336800a850f0d94143423b8bca0d0411d89ca85570314320429b9c4a14da14bcda70c7d0a562688484852719ac337806a850f3f64008427384663f6a11ec5210015087e0a586af0c8105ae0b58010842f120c7414209843e44420d8cded0bbe136410441a98d0e0c120d0c68100fd0676338806a802f054400b80bc8333047407492f701ed05ae0a5839c82130f742ed40f78d7e1aec00840e58cbe10ca040c1b703621f7a00dc0710136006c411842923320204042923f0fe6231c0a793090d660f7c7db9096803701c404d882301ca208c91f879b01ee232c01688b300363e2c5f3401b8f36208c91f80f7118e1fc44ae88691f7603c419d835b047e006c26b40f7918e0f7c2918c2901e22572072c79b00e222cc016923f15e60f845858afd01ca1c043df87bd0fe23e2c2918a910b4e213c512828b0c0e2adc1268819207a49344b2830f03e21d740f740e58f3616e4008887701e20392038c09b1046026c41f809b11661fac0a087a100e208ec0a78429219a39a4144828727c64764340891f10f612b42418109005a245407b814795923b3c1f0407180e21fac0a0895910460f7c2918c290f360a52038c7eb0f42050445988570d5a01c48df887f005a07440088f8b0aee14b496b90fd1fd61d1c04c829305560ccc0ce8275063202c405e8825168203cc07b8af30ed217044b286550d7903de04f8fbe81b31eec54d88b106e9027e1d590f28137026c52d409da682074204dc09b14aa208402788b3005a297c92187eb03aa4824340817681371c4c91c800d14a6013c88080718fd621ec857400d809e1c9c0448a4b07aa25bc45986d3001201c404f8a4d013a295406c87490efa296c51482ef0f76297c0a3800d149e2c5c2d68fa3241612b407b8a590fd642a41078fc70ec607b404d80050e0a20644208a4900f60b4c18d8423073a0e943f08acd12fa396a04dd20b0b5a026c4c38eff023e392c4e3409ba4163e8c2c4858f097e248c16681d70136394c0db864f136a05aa07bc83d1b910036027809f149a036404483d50da600243be8071099a1cec523800d01ee30aa0a3c04f013e293406c808907aa1b4c004877d00e21a0446184cd0e76291c00686150bc603de06480e7065a46545d440d9813a01c445980f7149e16b406c8a5901d614d207bc09d009e027c52680711166480c52c80eb16dd0366027809f149a0f5445987eb24061cf46098a4e816b15742d684bf124624a448888d501b2394c316862b107a14e428d409d809e027c526808907aa1b4c5258727116603dc2d3828f0c9216f405a86df013a22ec527920b1cb23a642ae8146813b22cc02783d50112292c04f8a4d0eea1b4c32480b5194a282c0cc85a701ee16f49ff828f0e2601c4523888d14b220f46f58c6b013a18b20ccc3d510f2013411e40b5813e293402786d30eea0f54044800900e2) (q (ReplayFast.packedGroup 6 0x19a2292cc030a433cf408f4517a2520aec35786ab13c50ca61948819173e21d412283108a231aa415d41c9a2520aec35786ab174d00ce0e48032857719b415d85290a6245ac03582ab028a1e2a286c1810d8e1aa433684d90c821174294814500224c7403541a7834e1f9a285cf3d0b9e17ac37444fb97d62d543ff82850b4e28ac92686e889db0f4440c44e9892a2fac5aa85a516ae138e9268944830b1a640c28c8e89b7169c34d83230867195421944d98d520aea263c5931dfd12ee32b820a89532f4c54443eb87d63b32033c60900ce1f542c887bd08da020437286e30c9e075c234449f92861a9a24cc1b70c9e17220c6c00508ea0632246c89714950d061a0823306f1120e526860f14150d9e5258353141504461b3811088f729844d68a4e870b0e1462d40cd819a1462239cb0d07de2a32235c43d087e06b4235441d941e0494540433d9fe2217c3438abc859f2ab46368abe84d314ac20e426597862f7455e4121872e0484134422b83ee099207ac22b01e90996115907d067a09940d182cf085d11b638087d3172111ae0d9868e88d31a241424467877a3d9c561446383ea24ea22ec52f00150f861f0828f15cd05ae1df816a889f05b4105911111a2036a1ecc5310f3d0f5e2028c0a803300641ea43c9838212321bec85306f90ee60908c74876f2214170895311de16741ec437d85064bb438186390c750dd61e2816b84863f5c3f6870302d508862978702826b220c58f411b9a86046c38582a88237350c398872f0442046a098c755026a04c409b81d703c61edc6a182a90e1612c439742678c2600ea116c66110be12a443041f983f208b4133433b83f20c76116899a862f07341368703062e0f045954317839a0a4c1618529078600cc03542c3a62e0044357800a84db14bc976846684873f5c68c879f0a5e14c4294870300220f0c50042038fb225520cec6611ace255442f4019833a292416180190e0609b4526824314a6182404d8a6100ee297c0168203090603e421a83c924860bc63f6837c83571a04005401984da29341218a530c12026c03b8a5f00320e94161834314b6111c2c884630356212c372424389060b0c0ce8a490af201dc52f820300320e9421a8a5b08e6293c30987bb248629547eb82ad0eee1c0c008877904850ace021879e84db15e403b8a5f0406120c161834314b609b452980a9134d09b62418579040621e452785f311860b0c04d8a6100ee297c4b784350cba0c12054c1cd0c3202a20ceca5b0032291c03b8a5f075e0eb42bc809b14c20ffc016820312de120c43187bb0d0229543e08d7d209a075c3e5870902f2294c2358a4e80ef15e4523809b14c20b0c2418019074a0b8452982030bfe01dc43c8a4f06620cec6464077948e0b0c2bc848300320e941708a530bfe296c04d8a61108a080c39380f9048a10d4526876b0b220cac03b87cb04da20ec23d819c849312b4124426d8af2291c04d8a6114b60b0c21a8245090603e400c82030e4e21141d282e114a617fc3b58591065601dc3eb87d91c4e29247eb826d03f624341db805f077109b62bc8a4701360b0c21a8245090603e4530801904061c9c42283a505c2294c52d85ff0ed6164419580771c4e1f2c3cf81811ace004423692a480ef168c14f880b076e242c487890d124222ac480804705e213ac27480771d15080e00c8a47013629841618a5714b6391c1018a550f721eec1d28435183a30940518dfb063a1efc1db886110ca242c41c8569040e11a43498a528407291c4108a5f0586080c136806b02aa026c5308a5b14ae00644b784350f8237ec28a426d948e026c5308e47067e295c159826d14b10ace4108a470136298452d8e47067e295c00c83a512de00b452f8d431bf6226c4308a4907ce0c742038d3f0b421cd42a9820b0e1612b41548099093e149c24242038af2291c04d8a611c8e00641d282c305fe080c159831714b20a0c88b4317948e026c5308e47067e295c136cbd5063a3382131c1ff1296081c32e82a5076a1f24175831720cd08f63cf9129008714a4035403b939600ea00cc01914be296c2bc809b14c2120c1ba826314a6010c3e58e4707ae21e40cec73d095a208412440438086291c00c8a5f058615e404d8a6114b6168c52483c504c6294c241834307ae350411e819d028a19cc32080330d02320452c419d833a01aa11ec3c50ce207541ce845f02960bf400880f7047906761618a470af2026c53085a314920f141a181d51655010e00c8a5f00862084276404385860d0c2bc8483148e006452f826314a617fc04d8a6114b6168c52483c5033a11741ba83d7089e208452a826d20c629340218baa889f208416183430af2120c52983c5033a113c892918714b109b6026887904da295c2518826833b026c530885503aa118c2308d41038e0bfc0ce4263948e006452f809b14c2120c1618343039a221413185a30932292441c84b5878a11a2131c2c30032297c4428483039a15e404d83430f96389c13186750e1e0f5c30986fe86eb291c00c8a5f0af2026c530848305860d0c1eb85c708da11ec52981cd110a184c24c87cb1c4e098c034870f06e9126643085a307ce29241e2846288f7291c52d8579013629843308749090603e412282c3086a17fc5ef8d67041601e445489251206011c23d8a571c8e218425a831d1761) (ReplayFast.packedGroup 6 0x20e417187cb13fa2182171c2d30e8d0b06308874905f2133439c4227951a266453a9337060e3d7c5db418f8f7a15c20afc3a90886057c0b18f42810f021c71a41859086061422040ed8efa03b2043c06d010e00940c7941b16ba35e45ae8227079a0b045408ac107de2e8a160c4dd18062d743698cc709d221845aa8f370b4a2a241fa8079040e1c0447989330b4209fe40c894503be01842634227844e331c540422796ba13743698cc709d2217c43085ed151a25dc34f83f70ebe081c4528933023e01842c98eff101628b40258439044e0d020c7c087004a09fc55f8b8115de1f5c5438eb315361f2c274820315d617b454d898d031e0b046ef8a3905c629bc1a48f3d0dd109fe13f941a85cf11d41c2427f810e129413f917b18062d743c784e9140e1a5c34f82e7068b1f449ea42e78b4a2a3457c89650fca1c04142881912220c3c22582e7059909fe3e58087004a11f4562827f06a20d2451982e314d109fe54083ef0fb21f5c4c187cb16ba1b4c13f8203068a14e4303800313c229a417782e3146509fe54083ef04fe3e5417188b688fb009423e882306ce00640888da488fb024c2f684e90fb21f5c1038c03104629241f7852088c7150c23142e7891e11f429e851c82ab0fdc1738e891e82150c278408780da506c411808714a903362a385491909021e41180cd01261294527875f004a137436985ed0b4a300c7f88fe70392129c4068bb502aa0d0c1b38a570032369439793e5183a12b42b8820f249a121c0434155839219b43af8c030b4a17b401284dd0da6295c9f2857102aa3cf492683e7090e461c035859d09c714a42ab44a79fce16942f689e910c22d541fa8079040e23cc499811f00c249342c98eff0e2e20640ef8c1d14ad077e0ef8222819b024c1bd84a5004a13743e887d70fb2208c0668abf15d616940e488390d2e3b3c3638bdd031b07fc0c686ee819b391c3ec87d70fa20dec3c784dd03921b1c1018911149e1b1c2f68bdd0d2e0fd43288c8f019a0102236c9cb1bc90f365508cc715190e8e2478898868304cc6638111141d0b5e26686111bca256c3be86b513961de42f08745269e03bc16b8f6d07450b7633684d90a221aa4320845d0a620f34141814b002203141cd82dd26110096012806c839319b40e442bb857642f2012c0251c69072623681c8857712dc4e04025804a506a0b7c6030b4a3a94646871512ca2e92019c5a509e50096410803307de024c253816f168200941fa83e7057614dc3018a670cf2293215dc3e707f20fdc4118a4d230e208c15d8a5484e31fbc3f68287002223b41bc80f118a905be01983ef1682129c049803307ce0fd401287cb0fa21f5c138816f281109c668c8a6f15d6142c26884d3104603bc14388ed068105be30183f707f2081c1f38495230e05bc2884025822a0fd41fb83ef07f210b41388025150e2a044bb84e314fd0096a04842d004a5042236c7ef0fda144c29640258da6211424a8517004a217c340856f175a138c2d9846d1581138e24a85a509c50aee3698845092a145c0128bff0575145e41c85a716fe217c926869b1289138e7b484e28a271abc0084271885a1f2c3e887d710b22174101820711b224442ba8513150e25dc53f926d04e1144e3c785170a262ab455484970082033464645138b4e1e7c2898ec30c66142c09c87148aeb10b45378a6712e64a2c138c4950a6900ce41084a7006615d4663886110ca2a1c40688390d0219b42b782710e4515d62538093006615d4663886110ca20e458086810cda09c626c864108ba14a4298806f018a45ac1388d188aeb1b4c422842d10c220e401294088ae31a3c3df8463926e202a012cbb5101e203424a9021207a493433487bf004a118a2b7c66d0a5a44a415d452d8fde1fb4286c01102961902019c093094e00cca0887cb0a5a1b1c28686a916ba3e542b78e2517de208c1b3456f8f9614342b88b5d1f2a2fba1a2c6d30b660d143ff45398b4e125c16086e9087e19540af85be892f169c24b8e2a8a5b1f5c3ec82070406171c3698845281224b430184950a5a05be2d38b7f0a6900ce25380930fa21f2c08a803302de2afc5ee85170cda2a1c6a686810a161496761800a8a172bac6e2874704660c420b7c4a7012604543e5816f0aea5034274c6a116ae0d166a68b0082df00cc21687d90fae1f443e586d3108a080c10588a9068a05bc1a88353008e13a424a8bc889d32abc5188a4d05ab46bc60481a305a90f3e24a901f09d649342c6866882df10b40b78207085a14921a2c51717ba50320b7c539155100ce21687d70da62114019827f040605bc4c68a87155a2afc53783071a9a0d24285923284ff0d141a4827e868b29a4531883b16ad09fe2b98a810cf620ec7af416f885a1f643eb8203041623c413f8a7f1552299c41d830702de0d246858f9f1e7a0d1443a427f84fe0d245348a6312e60ace41d84e884ff12544968539256a300c5ee8f3d0cd22ed42744033885a1f2c2b78abf14de2f74894866d05760acc34083cf04fe00cc50d456f8f9615bc2bac6c7030244a415d82b30d560f3c0a2801105120e822b9c6a1142d15be21687d90fae1b4c10182070ade25fc5548a67069214822b7c56f0ae3208c00c456f840e21142928539892a24b410389830a5a169c29ad24d023d14b624a87ff101e40845da8527a49a))))) (q (q (q (ReplayFast.packedGroup 6 0xa2411f9352817700244118a5b01762afc57587d109f212d498f40bb8012208c52d82f900322eb436980bb101e205c94585a7070a12d493640bb8012208c52d82f9175a02ec5348ac105be37ec25a8a808177208c52d82f900322eb452b84a31c8e291c60e8b8d147a15cc0c1816d1c2e3232000c8230002298203bccaf2045000600080eb10462954004831b0e4e10d452d896f049620e42d38a4f0d2e2f746318ff11ac2173410184e5041605bc4928479097e0b9c7cf4035958a1a5c03b8bdd1d9e323c164856b0322069a000c82314aa03ac4118a5b094a07245a08ebd073e00240e48b4116ba259433683450e3e25bc39388850da6211452781d517c2318c8118285041624941e688190e0a00d426e84bf05ca3b3c00086811416008405d4035949e2934188816f006a06aa1e6c92d061e2ecc166848f0a4e4ad21cfc5a5149d03ae4118a6101d619b433b8823079a29d4537839f09fd0f361f683cd157e1a5c5ee89c307ce461c54343ed879a2bbc5768fd1157d0f364b782de81d7208c0758a60868b0d1400440eb81d6024c4118a55073f25bc1cf8a4705bf169c527857305bd0e7e00c896f0da6072487c8b5d1682291c1c2cebd1ebe0ffc4e185a31ba21ffc10180d50b9613b2075c0931046002444291bd09fe00641a7891321f203ac936863710d50d3e9d68008868b1abc0108504864303547d742df9072293c34b84f28547270c3fd86810a4904be09787a080130024411809a84ff1dfc572881884bf19245a785bd0d06482c6508e9904fe3132129c68508d107c635b887f0b72466206fcd6f01bd02d62d3884112ca2d3c2de848f0b7e2dfc80f8967016a1c0431f8819061e0b341428c89023e126412940b595821a0c905908521ea03ec05a40fd8e021d7c49e871d0f7e021c0f880fd1dfd04e62d385bd091e16fc5bf849710320c1c15188db125e04e412f42358c92169c2de8a9b051e2c4455f84dd0d06049424c8e9904fe08d209bc30707d626141c5813705bd0c5634385a710722d1c27e827f0b7a18a42e68ee308de22e206dc8d301b50ba61508207118a17fc218839f038a2ecc9e5942685af0084320867300d50b4e0db83a9087d0a8e40b8f830cad09fe32d855e84ab23640aac5a702a9092603f82d901ed05562df81391dbd0206283832080ff423c074820f28461792012cdd10006032407c807e804319c41dd400990460f54410941b10462954422802512f20084411800914a60be41248a5b0bfe2eb416985c705d21a4c34887bd0bfe331c5d68a57094630943df8155128a0a140ff80811252164408b8477249909264bc827f00432084a0d941105ae0a8c12a85ff012600944bc875f104609244b782e90d261a4434087bd001217fc18a83f726ae0474505848d00fe03240808105016e008218ac6930d221a049ab811d1416123403f844101924fac34742498ebe17fc4b7824905d3219421d8ff907f20fdc3df8314849300244fe8681148e336c064807f0bca30ac12442d785460954049941105a717fc4bc875f10460b4c348858908750b4e60788c310ca3fe4154c3f907ee2512151c255012625e44118a550fb21f5c2ff87bf0f7a20045ed820312de0206040827187f61b9212ac025164906362488489052e07120c2c48f0d7a0aa42b6865505d23b7a075c0eb10310096410802482bf1aa471240fd8faa17b45c1875305de057c0c2820711be06341d38443054606f412a834f01fa1cb4172418d819a0712043c541126d01de7f88ac480db169c41c8697198a3b3c4f48b5710c62d540c6402580da0094043807710460d9c2e88da480ef00944118076835b181c26d415986f60b7441c824b10c2217c0ca8970804b0094a0d413385a6390a012c025094a021c16080930c221374369827102662bd416b82e315fe05642a88c23095a06b41a0c6a90bb506b610787bf18461c0454989a51082169c4b2881914c20c3c8478a2718a6195439082ef1dfe1574231415982660094252808705ae0b8c57f827115262bd404986110f960d0442085a70faa1c0454989a50b8e1b4c4b2881914c20c3c0ac8181035a289c33c82d9085d06b61f681ad17dd0d0633686a909b2326c22e85df0a62420a171c2e3068a0d0216bc27102662a4c57a8025094a021c160861114f60c1c6398d0b0192083c16b838515fe1c0461184ad0bc6399435443858942390c1a2c7ef13950b5e012808704e204cc5498a7b1a16083c63980c915ea18443e58e4315fe1c0416b88410d522ff216bc0c915260c1c40c85a702771aa42ef413384e200942528087012604cc5ae861105ae331c42f86810682335409d434185c633dc25042d78f960b8c13fc8231c8d04ce5ae8261139a04cc5d1868104fe2a1c5378aeb1a0231ca13fcb5d17460b045f58b550b8e1b4c6f28a89175a29c41838f5f0ffe080c00186070a7105663e985a70f6e127c4a282cd0caa123c31681590b8509c671a84a5010e0b7401282c10126184426e86d304e20b5ca08831b175a20e45aa824b0d8e081c499820b11e2137436983451046169c52b870104fe307216bc2d714de130c57542d790722eb45aa824b0d8e081c499820b11e20d1443083f526ee1c0460e85a704fd09c6252808705ba20e4012882305ae0b8c3e5906b04e10b8e2668e6908d90b5e01284a5010e0b5c41184cd05ba) (q (ReplayFast.packedGroup 6 0x1960008a5300ca0e6400080250012294c3af8bdf00ca099426e8077175a091418d823b0d26292475e820b11e2391c52b84a301be4882132ca5300ee0954256839907ba08ec69e88c284ab309426f423b80ee391c42f406580120f140e4806480ef3f741cc8bbd118601da012c8230049085e183883b0e022a7c40c8f850b52113a012c02514b5083692789c2804b208c01241839c42407c0f68410825b29b45428307131204b2012ca470002060c88680010306006401280f921f225bc096820d048a2d745ef86611ebe0a1410588d911e202b4524420d8d0e270c0ce412d94da3bd4542812d1ebe0ffc2d185c7000504b63c28abd0d2e04b20c1c82314b6208c0c18a54835716441f441839046449c0c18a6f0002019410b8adc8307208c5238001041a2c9410b818303562034090c121145106ae4b78bdf0355085e1bd819c841b00040328839001200941b88245078a0dec07c8435049608344b98a6d06061a1c5e185cd030e1394533819110f24214534420d800201941bd820d033b17fc0ce406580120f1403240a581ee02920cec6870339083641180598002294a012c059004a000497d419d907219246b382550339016641180588393169c3248f5880b348e44118058836b2bac3e893a48243391c8158a5681bf077c1ca40ad907637ec84a8dd1060e0ffc5eb40259046296c91b800100b200941988121148d0096000801912de016487c8025015a04b406f86810d2206b4524883b0356296a0d6c95b1aee00bc777911d02db14c42f7412d9dea083206fc059004a0e6406f40ada1f2137441c8a530d0e037c0568dce81bf4d1442f87cb20bd01663c7800100120dec1e2805900cb06b44dd80a501ee35bc44e80650479029622e850c80b30f6c41c8a530c921a1c5a3831502aa217c46c8202804b208c91c882300020f6c028801912de05b406f90f9004a373c0528647025a20ec02c8ebd041a2f7c5a38801040e3f943728abf142a06d408f412da6763c5a052c00100a205b406f8025025a2d0441d8059014a21747b9412d80020094028816d01be00645a082a3148d04864e18f16804b0004028816d01be43e41ed896f00320484323812d168220ec1068b47004904b6000816d0242191c02880df07ba04b434081c8841b2b745718a6d070a2a120e5c5310f0e12120e4c5db0bbe418477785ee825b02940968a0e824300040b6805101be00640908b4114a63d14012ca471076171c4e185a307fe1a04012412187ba048434080a514910486005864120c24baa06fc009078a06b442a837501be112422687030772214a06fc39700120f1469f91871e96083487684590241019600483c500ca051419a82d70a5e037a0d6c0090ce619c403581a785060df20c1c375001105b65298a5b18962932056c33d04ca1f4442e8785015a29bc53485ad06021c1440c40ad93861072018ca75077a4cca000c821006200042f68acb0012181c5138603157207342f38885015a0a2c01d816d12a619dc17d90d108c905b6004888516a61412056d1c700632084018408d8c062aca018c0310012221404680ad02da07341b18c9f01d2014c4ef8c51167e3b5c8fa416d8002208c075c6071415023600085e702da03ac14d80eb00120d84442808d0dea19d40e590c118a103ae00484151395023600483610b36167404640a1a5fa28a2046cc51039500c601880010bce002405084a5104603ac0c186070b4e282c0e6808d21f2128c40c408d801222140d386b1011a2df437c40a180620be4000816d09360afc2f68893158227d451940318002179c01880a11046006405685c703060ab40d38b410c0e291c1098a28815b208c00085ed149d028601880910002208c52d80a1255229647008a468143179c0048885078a181c50f81cd14b21f3c6408f670d020f9c37e84650b0a37fa018c0010bce208c00c803102da171c1568183015a069c5a086070c06169c10b89650142283443c8a66834f00244428703034d00c6000816d0b8e056441180190bce06b45ae90f903924aa430386030b4e085c0188965014229ca10bca1b10f22ab2018c0311031072600488850cda136435483410dea152c10b41ad80120f143038a1f05c200220b6c009085a0edc1c74159857e111430188791565000641080008153293c27b8a5681270dc40544061858a1bc2000c82314c2208c52a816d000212940e480bb01262eb400480e10636060c41185c70da610d452b84a31c8e282c6628c1d185e21840ac87bf032a0b145a089450b6601840d641c9830602ec4118bad01d6296c12581ab94ae291c2518e470b422e8c6628195010103ae00488850cda136435480eb0c8214a42988f331dde135a0c1c83905ba2d720b6c82314aa000425280bb0012208c0b680e1177a0b8c1888337030612b45058a291ce629320c1c6d719ee08ea0b6c0ad1072024c12585a70012208c00c896f0b8e221452381d50cc2060c7af8819050a1c1c1e8816d1492069e8c38677069d060e004882303aa221428790f882db374406580a081770b0408a40ad801219b426c85290a0900064118a611046295425280010176002444280ad1682024c0c18b5d10461b4c422816c8307208c1cf416d949e3af479b8c63050a0be44b28bad094611ec1e68f9e81d719b421440ad80120f142068095015a3d2c69f836306c2) (ReplayFast.packedGroup 6 0x6541de940f03562af402d84b71665097e58b84d9068a0e2412f834e89932c5c540933b14fe097e12f85d6898b13142648c512679186e1758f450529183e2628d70895312a454245e997ba0d12078c0f10bd1183617082850a8e14f446c84a30b8518063ab85148beb0d1425a8bdc8be7292487c8a4707fe163c7ad858c8bd70a8c2d941a78cd6069c14945e389be2f4433282a11f6620a213dc3c304f517863648a968bbb1b2452745db96061b24540451f8d3a3a6a12dd0cb04b61ebc55a851e88cb10347c791c9073634e41658464846308c43f7840f05123cd2016c847082a1d3a010c02d004102a601680a8870b00b41c24139805a04e209bc02d026d05560168154810300b4040418d805a06320c2c02d0309089e0168226845b00b41164179805a05e21ebc02d07ad0a5e0168296865300b4194416f805a05ba27dc02d09f50f860168c34800300041f04177805a05da0a3c001028d165600085948ba700043bd45b7800216da0b8c00102e1173e0168a44814f0004053435f80020d7a0e8c00103a104f6000813c8b9b00b44f0432f805a0cba001c02d0005172e0168b46802700b400945c1805a18322ddc0010ee516e60168660842700b4109429d80020a720e7c02d039d16d6016896488e300b423845ab8002255a17bc02d05ed16a601687288b4300b45d1418b805a062a2cec02d18bd163e0168f2e8b1b00b43ff458b805a30ba2c4c02d210d161e0168c628b0700048ef4581805a32aa2bcc02d169515de00085868aeb000434a4571805a2d5a2b7c02d16a915b601689e88ac300b43c9455f805a281a2aec001253d153e000854e8ab700043ca438780020e1a2abc00113f1154e00089fe8aa300b43b3454b800243c22a4c02d0efd151601687108a8700043ee4541805a154a29cc02d0b9908a6000822884af000412b4533805a3312126c001049914b600092ce88af000422b428d80020a32293c0010e6d149600093f68a470004610421d805a0872290c001283d147e00085328a3b000484f451780024782288c0010c01143e00085d28a1b00048fb450b80023a7a282c02d0c7d13fe00085b489fb00b466044f980024dba27bc0011fe513ce000878089db000429144e9805a4e4a26fc02d20b5136e0168ad289b3000492e44cb800235aa263c0011b75130e00092f2897f00b47b944b580024b92253c02d0b1512960168544894700b47ae44a1805a2f7a24dc001213112660169054891b00b45b644538002114a242c02d17c111f6016901688f300b47c24475805a3d7a234c02d1f29119e0168f3688bb00b470c4459805a2faa227c02d0ab511360168992889300b46b34447805a347221fc02d103110ee0168c14887300b449f442f805a1582213c02d1801107600089a0882300b442f43fb805a21821fcc0010a3d0fb6016862887bf00b4318438b805a0e2a1e8c00116090f3601688628793000422343c5800229e21dcc00115490ede0008a5e873300041ef4395800228921c8c00116150e260008afc86fb0004573437580022c4a1a7c001156d0d160008ac8867b000433f4335805a0e42195c02d07110c8e0008af2862b000452143038f8e1fd2180c0f70a5e17ba17dc4231ec63daa173ccc3135d0b9601682e5075e3f02172c02d0f8e1d343808c2f0f8a1e641918fbc85c300b43b88fc303890b7e0168817061e318c22581ff050a35844988fe1059909ee035827b0eb50276000877d005e109c04e42dd805a417216bc71f0f3d0b3e1ff861b1d350b16000923c85831a5c34542ab85e22e9a0b0c1610a290a8e0168c8684ff00b42d3827e84471c3477f822285370004666923e852b00b459a41bf805a06fa043c02d0b4a27a40438dcd047500ce000802d15ce2c4c6b389a124ba00cc564428b80022a447ee8a7884e700b43f2940684cb31dc4ed8fb3058a112a12fc02d0f4909560168f9e847700b46318ada841b00043dc41ad801614c415541918a620a52076c6a91bc900b601680019046000206fc3db00ba0a4204ac20d14dd00061ea8823000101961678adc8003026c000405984be2afa000c82300022982012c1ad0efa133435f876080032084000402194ea359c546937b07fe2dec00140019046296c41180008013314447a4001804a000400480650042016404a8e1515da20dc0768a8701ba037c17c8aeb0322493c662419181d23cc46a080f726e61792076cf8f249e320206fc83b178e304474d8c1508cd0256010912680b3008400093948043295403280250002002402c802101ba0254063829100ef03a403b83c91e62309a04ac095107603e418d84351d7a3d145ef80df11863314560832b0081037e076868101bd03b60748ded0bca1854256825481bf2b6474d4095848a20ec3af836301f22f1c0768b171d7a3d145ef8207114a011c04a8bab281d0256119883b1d36217c1f387cb04e61d1c06484ad191a332c55440218002009403280590042292203bc6151651008618d8009086a0dec20680951f1e00847a58b17107235043438643051201bc3e587d90fae1f4443184e503023e540c880110e961b8c8428aa90b0a2b04265858280cb019452a40218012103404a91871e960a24037802080cb449c00080250012019406e8a5314920f142068095230e3d2c144806f039200860a58145002201ac3cf85810041))) (q (ReplayFast.packedGroup 6 0x2840d3820c8277001448d820c819f296c067813b14c2282c4b78435043104ee0678a5b0422001404480ed0a6e25bc5308a47149a282c2dc876b0f8208545148045046204ec3e181d70cce041c089423188d241ca10ac0050112083406780ed0a6e1b4c2e3821114c2282c2f98a5b0f8229343b58a470b7225bc21a8245042a10446be8213032a0f9c33380b70b66490c08985c50ab20cec11883a5090e00440e58a00842b085400242138b721f0c116413b84060a141238410819f296c002820d086a04ec067896f14c229343e0853b0b4e194c7bb8603129214520fcc3690c3d04ee044861301f20844002820d0b8e0d0409d84d109a6039c158803b03f229845148a4704262924155924283f30dc43bb82fd03f10846002820d011210d418d891b14b6069c505896f14c228a410882198a761f042d386011eed08463b6896f1416083438985c70da603b42418a4d008a08642cb82470d4616cc4a08e1f0422466a10cc53908220f343eb8e5d167a13920d3c91b1c5e2d42044c089076d046e6b48d5481ff39741e640dd9cc6046c3e586810821022604480dd12f210d42ee8a5281d71b2453440dd81d6037407f801927ba028207fc0eb01ba25e4002896f14a6296c5248a290eda12840d38a0b043229342c880450f8637342e080ff0d26068210cc20d0eea398c26687cb0e8619746be841105b6044c1f38681074a046c81941a794b6294c4b78005041a3e3c0678a47149a413422486090b221f0c23f81a0823713343ba8c7b15ae1792075c00501d60d0c00c8bbd0bfa0dca075c245000a25e421a820d123625bc5298a5b148e069c13e84490942413410388fd08aa29240758a4d0b221dac849811b042b1f2c1218e2681d7294c2248a0b04fa296c4b780eb102e0c2418580e50f861b9a0d3ca5b048a171c39380f910f2293430485910ed61124250904d040e082c4528925008e273a0d0c4a116b103ae5c48e63041e1f2c19684110192068206bc24b16b1001600283b68197086c10a843f0fa6035c19640a981961292006c5490901001652b800d000a296c10c8a610f56296414f80eb149e006429980a90d421a7c19340eb803210347c781a7014203ac99e802d0b4e194c2de8487136d0a7e006821914b62984524829f149e25bc22e85330d422cf214fca5b001a0864530896f0a760a7a075c5d101d50a7e2e3800d0432296c53087ab14b2391c00280190da6057c05085331afa2a7c1f38403267a16cc2988bba84f71844262834082370a7c17b880a8207435410f400594b600343698435020625bc10c833f14ae298472387ab0b4210440ca827b08f61f041258361148e226c6a182850416135448887c3000a075c5ad86590e16044c28d815b07bd001644d8207126623f414289110416350c26a87c10f560cc417b86591016044c2c9815b02360f7c002851a86c3092c3e085a106f610d418d8f8f09ca282c75486070b4e194c7c087c30eae16f405985a884f7295c52d800d043229842d0833f1c8e10440ca87ab14b225bc081827b0b8e1a7c51e8327148e226c6a18215050a082c51482cd0cae04842d880d5087e0e3c2ea4327886a0c6c19383ca84f7168420881950f5629643698a4f07d228a40d38a471136086c1b041a7834e09ea1f4c5a10f5629642088a4f0f8206544b786d3086a09140908a0b07d2291c44d85b3085e162c14f88130eae08b21f4c26d00590f2e13686cd002214a40a592d884f71aa43208145014a0eec214827a848f10bc6fa410394b600344b7821914ae29845248e470b4210442018103149e1a7c59e410394b6295c006821914c21eac52c833f1c8e1044340896f149214ec2d0840108060f9c2eb86d30b8e16cc7128559085e162c2a08a0b10161c2c38686cd0a624cf426b8a290192091c30383cb13de040a1b0c5410b650cc63a987d1209a08b210fc21f08520042193c37b056a3cb427283178f960fea090c371062d0426465837280ef1a842018e9a801b0edc529832700ee04242fc896f001a295c5238a0b14b6298451485330242086c34986911026205451784a4864f02241228077021217e421a89791c8e0cfc5298a57148e09f45058a5b19de10442d08407080a1a44103820b114a24940d583e900962ec436d832702090426044810882af0f847d181570b910b761b090d5124e1064016879b2339042603b8979079225bc1068e4714a6295c52d8d410f5614cc3da8a590d02230c524810908ca0e941e181130c8e0eea084c40d005a4cf435d852b099e183c0844077876e01dc21a8331011203744bc8a5312de391c19f8a57148e296c5148cef0822168410d86930d2210141058285124a1f0c3e082dd1762075c2c8847f8cc62ce408942dd8d221a4c3e886090db20b741f4820b09ca086c4928bb086630224529897908fe3e3c1988a570a66296a23fc97900ee296c69887d10b4233bc1f38ddd149d01de04483b7086a01dc311837b12f20834122896f1c8e0cfc5298a5714b633bc20885ff0b42293c3e083e90356161436a8a4d08fe044c2438b430a2908b60eb86a5045a202a311c9790baf295c5238a5b1bf6292203bc08912f201dc5298a5714b6175c19885328baf296c4b78f8f0f6a292203bc979048a10d42eb834f00ee13642ca45d787120e443a9837d12f20e1c2ad83e90b29016e25f841124b2) (q (ReplayFast.packedGroup 6 0x117403b8b3d15dd031e0018b41018e264457f8ac10bda16942428077167a2be2063cb4100061c043a68bad0f8e031c56582750b6a10fc3e280a90bda0c3c0e286bd171a30e449582970f6206fc7f140c78e9a1f1c5d68b4100061eec7fd8517057e49c411d80a98cce0ebc0894045957a031c13b813a800701140b180a904c2000c5758af515362a1c4c681da800701140b180a904c2000c57f8a93154e29ec38083ab060e3ddc26f84790f8e1ec4195838b0a062fc2001c04502c602a413089eb000626440ea8a9c800701140b180a913d609842e3874d175a1f1c001861b011e07545324163808a171c1c48b0306ea0c8c0b383c50e021b4c183843f0b4e023a054c0450b8e02a4369816315d62bd4543898d14de000c047c3ff060e023c4e14163a4fe02a436980450b8e058c4c88a8903c205f43e381bf0a760e320f0c00525c6181c02e8a1c82fb2a2453883ff060e043c047c58f08b2023a0b1c0450e021d343dd858b13d6089c1ff850c81bb05f47bb40a9800a10d402280df01ba2bac57a8add150e263453789bd24922a7c22487b50b120c1c84a8dd10fb6044c1318507015103764bc804502c62a2456f8a710f8e197417584490f8a113c18380dc82c701142e387010e9a10c47fd87c70b1627ac0b1861b14da1e14183808f88ea16ca022c04507120dd427c800506460e241ba857724420fec10783e727c50116022808f15d62bd454d8a87131a3acc0edc5a10bc5023e93f8045011e26445448a9d269607561d58bd109be19943e38d4d198e0a8c471843c811f011404786d30b8e1c043a68bad1ff6162c4f582e50a96157c04f85ea808b001404786d30b8e0be40228aeb15ea2a1c4c68a9f15de2e0429d85a108220f9c20193e30b66083c2a04045808a42920dfc6070b4e194c7c085b50166314a022d27f0e9a2eb4380808f0da61eec3e281bf16820b940af851d088a15740ea8543008a12546f9898f0eba07b4282893283ab00143088c9b1da60d020dfc0050e9a2eb43808359011e18d44f582e504f601444d783970a8640f40f5826f04d60bfc41689f6811f06fc1c48b0306ea0c8c1be8a9f1e8a162404783b9096a0b4c174408f87120dd41918577011d06fe17c8979175a27ac28584f705d63d142c48a9f0f6a0a140d4c30315dd000e07f82e51dc629bc4de830707fe425400185490d9506663e3861b146e4c2c5364167883a0e24581837506460df41e284c30e9a1c0418383d717860fec22c8fb31e8a42546e8807903f6000c36588fb11ba11c40c581db0e39058e1728adf0d0e043a06ec58f09c1023e91083fb041e0f9c19c404f8b32081c19740198c9a06a2002c3d5009e00141db8a5b011e00646d28367178e293c0cc89a6813712642b7823a811f023c5278a5b013629840028a4b0ade0edc4b7839f093217b40df408f800a292c52d816314520bbc04d8a610ade0edc4b785c7011e27f426f8db308b20f34220846902cd023e52d809b14c20014525856f076e25bc24c808f0d8e3ddc1d880d6811f00140b18a29011e013c5258a5b05de026c53080dd149a075408e8a0b06f24be4378408f8136298452d800514960edc047935726ca21746ef416394b6026c5308005149615bc10683b712de058c527857108ce0a140cc89fd0a8906660028a5b013629842338a4b076e25bc02782f30f9635f43e187c10b3d058e0278005013608343bb8a5b14c2292c2b783b712de171c0b189fd1afa137c6d98459079a1f2c558862119a246b40c081678342035c2d9416381362984027800505e6058c3e5935682bb2c344d28a7b02ba2a4a0b1c2f3164e311c205411d823a066420f80f681bb013c06e820c807707a401d41218732096a082cf2d06bd013e02783d514c2041453083b7063600144b7833f14ae292c52d8e470f8616841fb87c10932167c0f1842f0b1615044788222820b001452b89fd0b42296a067c7c305de018477e8462815b42ac8ce40a18cd614a413682c2812700fc049822125d9024e01f8089878235b201fc6a9084900161ea803f01121ab4002403f876e29840498019019e10d44b78a5b149e00fc05087c1015a3ddc29d810c807f001401f820c81ff100c28f409394c2048404980cf01121b4c4b78a5b149e282c51485fb0eda0414030c5fb0f86011403081070226058c0b386ea80c3119c02287c101fe075c10182851afa11f403040ff8d4203fa090c0cf02422984527869708221f2c0bb8e268243024c067896f14b629845278121149a17dc0568a470b720e7c2ce81bf8f8608ea056ca5b08ce25bc0448005015a29240d3c0771679048652d8a290eda293c4b780890da613742f681058b3a1f0c04340ad86c6073460d86450d8a459c1e182390cd609a46534093819e024c5308a5b149e282c23385fb12de0014106824501121b4c3938435007e291c2dc844701a601e410588f3015a29342578657065a08940f08254815b296c2dc8467088e081c46f88a501a6137402581050b3a06fa049c005041a033c0448093007e25bc52d8a61149e291c52685f71ed216e422381ff126202b43e0853b1fa22f741908518815b296c00280cf041a0224049803f148e29845268a4f0b7217dc7b4844703f6237410588f10ed625bc1228435015a0e7c52490530b3a048471382128277167411d40cf8112001406780190276) (ReplayFast.packedGroup 6 0x22cc018800d09fa1e3c0018727004204ec3798c0f010a1b4c875812d02ba2a9a09dc2d500090086178864711660fe401086f3010a002e35486410016245c37d86f50c264eaa010c005235e3024868874e801b008421a88b30f1e000c393803d181e003436990eb250a04b609d807702da01ca07ec307070901ce07e8a74801b00c4607842d12f227ac032800d00e62dec096408f80560902010c0030b8e22cc01e8b4100421b4c850808f25090086002803112f2037c09f931101f200847a284a117962cf209fc97907ba0b3c850409785e2025c35482670c26073432083bb0fde059c0614097800a22cc1e4809709c60f4c0358a8f038e030417e817f027e0042035c00507a601ac12082ff24ce02f20b3c3d902ce01ac98e82810f1200420b3c3d9027e4c240a140fd860e0ffc2c78475094d00f60028359007a0bc40044031800a209401881e1116503663f5803720be04ca018c1670062303c06c86f30f7603f20b3c00301b213340b38003099a036401880ed12f227ac27e87fb0519084643c802481b303640f0c03103d103f60f08a8c81b3000c0e980fd006243ac04f8c0f03c21eec06c8eb315e907860188b0d15de0756550847303a9074e67e800481fb00c400180ed09fa02ae5ce80858f76132a018c005104a0014001803100e2005445980fd0156021207ec4cd01fa26bc3f58a0881fb1df490189ae815733344d7408583a64c443dd8a1b157e04945374031800a20944d78005010a000c393878f01fa00c40f08035104a001400180f312d202aa0f0c005000613344128167a50a000c87587fb02cd06964bc8019150a14ec571409582ce14ec4b58dd0806300144128005010a000c079896901fa00c436980ed21d64a1409d8077012a05b62338b3c812b28849aa8a748063001400180f312d225e44f58031099a1fec9cf8a6d14ea172c2278b3c803b1f2c00e403192f200c487587bb012903f60028003010a10d40798969007a20943c780030e4e03ac17180ab006b00d458640eb92f20064988403d800a0d641788c510c7a4f8c1b282871fa608e4008803d034a05b2042c005000601741b68c450012116c042800301f238bc38f916d181e0bc40df80aba1d61eec29d8af480cb019453d4073801a01cc5748af514f6115c13a8dc280e74d54032c0eb14d900365658abd157e29a433d87c71e8a1f1417583ff0b1e075c22c8284800700140558389072201cc1a28003069e0aec1084003800a02ac006839500e60d142fd800311660e441c48b03083a019436984dd03c203f41dc41e1872a17ec45985ad071205c41e280d3060e175421f4171800a0e2484b88cb03c10036055839107121d4c5818003116601cc1a285ad001a0d3c65f80c9018e001445983450b5a0e240b8852306ba257a006c005015601cc1a2800300ca0e24581800d07720e4420e86d31166137427f80fd81fa0846412832281fb2e0c2d687010ca216d412a830f01fa017c1d4924d07d60612039c00301562c0c06388b30b4e006c0b8400d872210744598073042604241a783c5001a0d12055c005104a02aa046c08d015906fe60782bf071904260e682b68157000c45981e900ca000c4598857037e04241088373198609d40558e90837f06fc17c8065000622cc42b8213042a2eb4173842d04ea194c3dd85bd0b0629bc556848909022baa10acaef156602342774213800a07341b6888308321e3462141bf85f2019400188b310ae01cc084821121d62eb43e1821304ea02ac57581bf143902ae3dd8a1b14de05f455f80ab01a61caa109ccc306e5084600188b315de2be45468a750e023aea039c005002a00a4157400d860e0032032c00311660194039841d16060e441be83950b6e08441dc85570b4e19244b380e5169e1b9429f88b484230e441be88b30b4e192400085bd169e03ec05980c7000a22cc2d38389083a0c8c0b885bb0b6a123c84b82cd041e248c25e8c4883c3083c2ba852680e70014412807283a70ef45628a750d162882039c065000622cc033d0eb05f22eb41ed84f7135e1e3c988864d05d62e4c15285a71f0216f42a381c503c624ac1c0827f061a01cc1c1846f1f9d0196063806503a60ee41c483910ea60df420e800311660c8c05a834f0f7e019a05ac32307720e243a9837d160622cc2d385ff0c9205c418d81e10169074e032837d1606000c45985a70bfe19242de80c7000a22cc2d3824d02e230a40f080c91f460d12032c005104a01920c6c6e50d12207a056c9990719019605680f9000622cc4fd90eb041a07b4935829109ee019400d818c80cb49ac03281d3165d07b60028015188a07844d78a2312ba1d6465984ec815b001400188b3015a07b2106c4fd0c9a4c42056c005104a083494180f9000602b4875829124d606369888bad000622cc3268b9305d60eb42d3838d20a6015c2de818d194616440eb8a6f102a046c12941d38be2145a056c419188a074c00880ad135d08360028003116600a40f6c82503d3194c27e41e1988200120edc5bb069d05f65438ebb14dd000e00288250005049e00281cd06da184c093416792e614ec53a40c7904a0012001c0c706460e243808003068a0dd4581841d0a5a13fc0b1c43f0b6a1d3438093e5061e161c5d98a9f04ca0e8c16f413b811e29a2087d259021d031e00180c715d62bd45438abf131a)))) (q (q (ReplayFast.packedGroup 6 0xffc0548a9f1702163438087c5032608244334015800a2094007800313d60be400a855d0c0e2eb404185170b4a025c1c4837501fa0c8a04bc59d250a025617c8bad0ada01dc59e8af901362bba041c31b048a10544e5800b010615643d9809507120dd4191834f0aee1654288855b153e16bc0ca81d8812b4a1417c8bad0a8601e4047c065135d01e632985a70a76407c5774065800a10a4297866f0cd6023c2f74015800a0be418d8245086a03e401480e106ae145c4848c03003a00541c485770b56148200ecaff15ea2ae415d8b0c802b15b403b8079167a2a7c57c400f818e10d400a800f01aa25e44f5806513ae270a007c015000600640028095022a00544bc824501f2037c4f5800f06fa130c1a7824d07220e1c7a284591d7a24e4275400f800a0254007801501be10d401889af00d614a400e879e80d700141e984ab0322025c035817b02e632441f24095800a005400784350006017409f80df006208444d74015800a003c4bc8825235e472c1f383cd07f61f2c00a805ba37247e200ac9d709b1003e0028003001e005441280198a1a0d342ae4015800a2094007809525060c6c4bc8245086a142c00a851700b61b242bb4015800a01441cb8149086a25e428580e325062eb400c8415001603dc1ee8015186d025600288250129043e2ad8388812b25e421a850b012a027e28b868d0d92165204ac9790a160be45d689eb1e8a137418d82450b8e1054005855909ee2a7c0ff82851252025419183910aee14843808c1d022e076438e40959e8a0bac59e81a880331a1c00c8594801f00144bc843501f200a4007809502ba019425f810f07fe027a04ac005104a02520aec3890986156a04ac0050b8e003c014928301f225e44f5850b0a1a0ffc1e686910d262eb427b83fb042e2e02007c005104a0014007831b005203e44bc850b012a097a007c005005225e421a80030686376c14883e707f615dc0188825001d051e0348b75028601941a587fc81ab0dd426180d4817f02fc0024143862a0d2c1e2413f878a0d341ca413783b60c8a096c3cd02de0dfa092c03d135d046e18a8355072903f6380816281df0ee41a483c481b30ee41a8831481ab13641e640ab8d56144a04fc00326762a042648a7f079a0c7c688409b8f8e0a5204ac005048a0c6c58b8435000603e401483571c162414483890911ce2eb42ed8f4505d606ec2139067040e075c54f87c715d501a651b834b14d9017e4de805f07f5004e00989c30519017e3488616802b1aec69a400f800a105407b800b211e03a441585e5099e15fc05e80af02860904034882d135e2a0c1dd400b800a1d3c31e4003800a2094001800b00be003c00a834f160601c41e28307116602541dc84530ba6169c03883c506460e441dc820f060e22cc20e8727087e16d42928705026e42a41d483a7095a124c0f182b90e290256459848d064622cc2928ccd0b750056301834e801f002c19183911606000c02f8071078a0c1c459841d012a0d142d6843f0a4a003c18a80150772174c6398ddf01aa0ea42b34015800a0f144598015199a0e54092837c801f1fac3be8c57173e12b41f3800f028d0256001805f01b20dca039c005116616b411991af181210ac064919516f1017e002882500160e4403983751606107400183231d7a02541e284c3060e38044e185a3212a374423a84590f9607ec03c820b11ba23cc47d805f0652189c26a81dd0669017e183818b03ba09e414c805f21d10256005837516060e44039834f0ed63af400187270636026c12580ff00f223cc04f83b90bea15946638d4d06fa1f2c34080951c4a0c541ca82ef18e1027e005837516060e44039834f1d7a026c12580ff050a0b14191841d0006015c1a2869702dd015e02b8bbd0621026e001800b072201cc1a7837506462c0c20e82c5049a180c01e83b9096a331c6a682b30f960d1404a831506220bbc39e8441095a062466584fa812b00141ad823318122f1c8e68051045603ba039c005104a002c1ba8b03000601cc04a83c50986168c84a8bdd0f96083c7218344812b01cc005839106460dd45818003098e02541dc85f50aca0b8c1be4095800a3af404a834509fe31e45ee40958b4e10741718e2f06fa16dc1ca86870c9236c43df81ae80e7002c1c8832306ea2c0c20e800300e60f142d190950f96083c721834516f603f2039c00b07220c8c1ba8b031d7a107400181d3062a01cc1dc84b51a9a0bbc22c84411e8206244a24073872200f4162405986fa0c8c1ba841d068a136421d816f0ada0dfa01ac5a5047500c65bf81a4803f044c57d85c48017001441289af0016007c0f44021893a29fc2778a86803f007c018800300161e3c393842d0b4e43ac0108ccd24d6194c80f931100b22bba010cc0f085a00d429d800c803f00c400180210622015c4468003006200841888057003e43aa02bc00506b21f8c19b8bbf050e03bc3f689748043000c018811500162ef4875801f0fd6333493582910ca642840899311060e02a40bb8a2b054a1d045a7868900ae164408d9254803f002c3c7801f012a3aba00fc0030e4e2c340398a8c801b007c67f8aca801722cc018800d09fa0084005842d181e027c5498a7d151a2a04543926d0f8e026a04fd285181e027c0558aef1d6622c454d40ab8f760752005c64711660fe400580aa8043) (q (ReplayFast.packedGroup 6 0x324423850d1136139c3e1833080a300141b683bf0c261aa401f820105fe22f4137810b0bbd00c600280290043180c2a1401f800a00a40018435052226bc00f800d16fe03aa00fc005000610d40148115135e1e3c1488979048a150c2858047175a197418285cb1f1e044c28680130f7606ac87d8aea80271974227800306f62be41da889b040d00360b580048013044c152800306f61f1424a801e8007001441280130012003400183b906a60e52007cc03071900260028825001a00244598003001e07a406c400f8006003401880050012003c31a8051085a00841918391069e0d1415d80730711008600680091166008427e90bf04510146002800f001222cc31a85a703e203e400183430336013430c82f90386004c20e8b0306460e4427f8345071216d4380843f061e22cc3de83730f7e053c61c8011249a166c24381850a1212b46444013801a00240f488b2801f003400488b3001e083409b400f800a003400488b30336083405a8390801b001441280030026003c0028825000a004c00488b3000600340a18c29055e0324074837d210a0d12006c0130012000c02882af001a1eec9ae4051801203e421a81ed00b5004e002882500060144009801880a3001441280050052004c00488b300a22c0c19183c5069e0c1c02f8109068a173c14d838880bf169c045837c80a3001401480f9086a0024028829b00b70024459829113d6194c04687bb0f821f0c988898d155a164456780a9031901460028029002600240288cc9135d014600488b3042a00841488653135e1eec3c787c10f864c445758a6f131a2ab40be813108aa1c2c5a787cc80270014412800922fe01440098059800a30a406488b302e204f2009c013001245fc4598067119626ba028c01b0011004e0028009000630a4064917f0636091421a88b301f200a40748357120e084c58b8c0f095204f405686530f86044c3e083af03ad002606380030012004c06c854b06a23b62009c005104a000c00480130083152c1a9855c8027001441280030012004c018c0ef006213d201ec4f50c0a1d7c67c40318f761bca009c0050012004c5e38825022246bc1f3842d181e00c458183b906460d3c1a2837505660e42018c005104a002409d89ae80270014412800513d6004c31a80310a2d004e17c89eb001225e42a583ef079a1a0402884be801300144128008801b29d41a58a3e80130034001800f000a004c369800d086a000c07c80090a9a2dd40a1805d007a01ac216834b12e629d45338a691ed2069a01ec005001a002402e831100a6000c1a1805900260734309841b024e04a422880e7055a001400892d325c208dc189845e8013010402c8003068600242ac801301c21c9c07c805b083a2c0c191839109fe0d142638ebd00ee00f434b812d0665016e02c8003068600242ac801301c203e402f8c0f00d243ac02d838c80d3049402c405f8026038415f85ed22f1016e07f8b3c80b3001400986d3001a000c4f580310a2e038458c81430a1a150c1a580788063300c0188041a50a0dd2018c5ed0b4a00c419180fd071100c6054809480270034001800f13d625e4006843500060d0c07c8013162e051c18d80470e4e00242ac803106fa0e4426c8059068a3d1475e80408063000c009843513d6003458b8147008e00c4092404792f2027c285401381f227ac4bc800d086a000c02383110522016c0a18069135e004c5e5805f0f9601f439f84f680fb25e404881991701016e023800d062225e404880030686376c1f383cd07f61a043e5805123721cf2028c00512f2000c1a18ddb07ce0fec27b807f1701011e002897900060d0c02e8ddb01d2313c1f38a95002b1a041e6400f82363a5c1aa8ed8801b000c006800f018e0062007c005001a003c3698245086a03e401480c7022a0054216807d16060dd41e284c306460e441a7852d068a0f342b686970d42168c2dc8203041624b44548047079d00560028029002a003400780c700b610745818375078a130c191824d07220d3c1838603079a131c2dc845900a2169c07f8a2b203e49341038625038a0cd414c8d2880fb000c875928500d710b4607806b0f863af43e080a903ca075c484835702f245e2035c11515662bbc24a87c50f8e02a4528405b800a20949428015001e43ac02d8b990a7601aa02dc05b01f200540078999071a01ae4d780518d52014202dc005002a056401480578c063a52028c005005201ac33583ba801b001400a8825235e0f9c0e9800d06ea131c02b85e9007900360028015104a020c07981d3046601447c6807d235e000c1a1805b01ea43f404789d1001a14bc3d3408f800a020c0018343002a003c07981d3104a016c07a91af082e472c5b98099181e43ac06483e700fa0f3434080970a76023a04bcc0f15662bbc9388ac50f8e1f142da80a9095e224202dc005235e0f9c8e58825177a016c18b89d08107001400a807d0ab246bc1f38233104a0c6c0078245086a000c07c802901c20d5c4828907121222ac02380971606020c1ba4097885a303c875808315962bd4586859d0f8a274a041c115085a0fec3e58747095a020c75e820700ee2aa471e8abe810704545598e3d15dd00560638005002a003c3698245000627ac28680190052150c3018083012e01e2041c15d06e901e617c8bad07c64a1403c85a31386) (ReplayFast.packedGroup 6 0x31fc03e80b1017900c6063803100fe001400183731fae11b40464031810601fc00286130006194c04684dd015a428408983a5054a00c494286b3228200ea018c009173643cc01886c70766030a056c07f011a0dcc0028613000602b4068c6b30099023632985a706e61e3c07c808d0f761f043e1898d02a6008c089404d807201340d88d190fe225743d7819726a102b6942807f0ca6020c286800306e6001400480f921e60fd41a484df02260a945cd84db0d8e0fec34087cb1a3202b404680c3a09a035a056c6130361020e002800300a2020c6ed80f1109e301203fc0030012001400ac8b306e600fc141806b0af50016063931100fe001458b8015001203e405687bb046a29ba002c07f002a0014004839900060dcc988825b12f2030c43c8d410f9604ca061c07f0d0e005400480f9011a1eec274407f818e22cc4bc8003000a0dcc98880bf1fae06040a5808500fe029435f80e718564c942f781cb0a5201f419e878b07c901fe58b8015001200a421b844f00fe29a2042c085249100560638005002a03442d386530012000c1cc80c312f2044c502931081a3031c0018005019302e405fc2ab06e502e62108094802b014400180831bb603a40788e2907ce108c2f2801512f1008e07c85bf02ca018c0f1893111920e0405c4005818e02fc3298005162e0bd40119310817f22cc06380be8187108c3618fa7012a227205fc00912f200142858517086e43ca011c00306f6193428b83e102ae044c34185ad02b6237415283ed0a7a07d2002c0c700120e6400180050046096c4d740238ca6002407c89790a1643cc34385ff051e0f3412e80ad0b96008c1fb87c301ad00162e38009000622cc4bc850b21e619742ff89af0226172c1d2844f00fe143404180bf000a08fc0f3857a80ff03e41a483f507f60b1c153400580720be445989791bb602fc1f380f707c60fec5c0807f000903060f88004817f0b6400240bd917a001205acf49000902a65fc8004813f2f14002409b817a001204cc6790009025e0798004812b0b44002408fa7720012045d1af0009020e847800480fb406c0024079a04e001203bc359000901ce18c800480d70f1c0024069877e0012033c201000901760fb800480af0dac002405386b60012028c35d000900e61b78004806712643638f77054a169c3298a6b00060dec1fb93771dc6183200fc37500120ee41be8581069e180c07c80030636007c08e852d068a136424d8715090a14e4259401f800a0c6c1ba80f9003d00c60028009164203e44fd86530062171c4d78bad0f1e00cc54d8a3915d629bc8c586c711363b8c1fa8f2b20a207ec18580da806700245908113054a03e43e280330d8e0ecc1818295114e4ddc51d84a7009209441fd4033854a000c1bd8a9d14ca17642d3889b1dc6073c0b2815b0d3a170c1ef80d1050900c600480f90ca60bd41c6865313f600e493b82f502260ecc15286c70af20a541708b63157d00a62f08a9880432b7434384e8803f097c1248388803b00140fb89f0802f17bc0d1879d0a6202fc11e4009800a2094002800306da007400b8009083a0c8c1c88375003e169c01081cd157601741e28053069e09343018a2b0e2a493405887bf0b7204a40eb861302f20d12010c01f0006007400b800906ea0e441bd837d0792067401483c4803f0014001801d002e0024191831506da0efc00f81cd1576008402e84c7069e093401890811c4100c61c887bf0da6107400186470f7a182c926852d043e184c35483bb0512030a00fc0050006007400b800906ea0e441918315083a0db41df837d079217fc014904500ba0f1416284a1069e00cc22485b9014a0a143238182802f00141b683bf11662f142098f4908120b2c18c845f0182070400b4009800a0074001843501f200c455d805d0012023402b801e8013001400e800300622aec048843506f600845cd800915ea2bbc3e08051022626bc28a816b02ca42340da4051935e0014001801d00622aec333800914de017457a8aef0b721f0451c834b155a00143e1816b15d6267c102840724a90026002801d000600c455d805d00422e6c2a184350012199c4d787bb000a1f140018a3f14ea01440b58af880a3125410d87011bc2312423c84b103dd00860028003003a2aec02e80208063001400e8003086a03e41e4802900ba037c4d7926b00b600c4028405b80060dec4c68add24922bbc2c881130f8205843724051800a10d4001816b0122142c5d6865d001100a6002836d077e103423082cb274d00760028003077e00a400e8323069e0144459841300b6017a028c005000600a400e834f0c0609341c88323083a0454122836d077e10d41bd8375098e019c02885a71456095c92680b1063207ac288848b0e4e0a2c3df811f0b72075c116892102f21f5c40084c119bd01460028029069e0c8c0068397071215dc02890bd09e5019e0028375000600a41a78391083a09141b683bf01f20df414e8187001a043a00ec005000600a41df843501f2007445984130062016e4418b3a8063000c1bd8291011a1eec3e087c3131a037200ec005005210d407c801d011a00c400fc6530b4e000c1bd87bb0b7a263455684910f86037200ec9af000a00a4001801f00621b4c08a8245086a03e400683970a862eb402885170b4a0074242859d0b0e414c1f184b719ca))) (q (q (ReplayFast.packedGroup 6 0x142ae9285109615c41fa846b00fd00c62ce85a5175a000c1bd8113250a033428a82a50ae212142cf803500fe1f646be401d8006007402986470cba06b42858681043e323c20f822f1a5d001e3c78019000a000c1bd855d0c0e2eb401880390ca6169c7c0801f1eee3a9c3ab80b307624a142a3806303ea00cc2d4893111ba1164003851b094500e60188019175a1434002855d0c0e000c942801521e6136c1fa850b010a126434986911afa06e45fa807e806300640028bad0aba181c001805301e2435400885590062194c2d3801f1eee3a9c3ab82a5250a151c36381c500fe15bc103403180a643540788011003a00c40528145018a26dc2aa8015067900c602980f1106a0c040084019935e000c016800500320e3c21a801f008e087c055829300ca1c0c0444019803226ba016c40f051202d200cc435000a006400f80238c0e3a5a00fc5a70ca6000c1bd81130b7a0a94013854701b90066001802d003e1e3c21a8245000a0dec942855d0a1a00643038bad007e4c440428023168a12843dd81130f8216e4105805b0a2a22a40258106805b01a403382ff25b9008e3039311010a2d140098112803f015c03480f1011e00b42068079267a472486a89b702a2155405240098d3a101c1e64005800a0024007c0c70a1d00260638005003e0c54004800f01de0c8c1e283910772107400183730f7a1efc01183e70aa60fc41f9803907121c0410d803116b6307c1a287d3097212ec22640399fae0742018c7010a9e2d6a011c009000a0ee41c882ef083a000c1bd8ddf1e8213c200fc01f00720024002800f00060dcc011803100760e247eb809d0fd6050427f81d104ae1e8476180b107260964039403b803e00141a285ad001e0c8c1e28391083a1c04051843f06120c2c27f8a1908960c92018c00f000a007c011800306e60c8c018870107121fac097814080630dcc0078005003e008c01880030b4e0e4419187bf0f7a0f1420e80f908f210fc1848c390caa49342df824d0ac21854340804c8063001400185e70bfe180c1be80d1069d008e00283c5001203bc1c883b901f20dd42a9856f17f60fec40185cc803f0024002800f0722000c45983750aa60b142d083fb07121f2c05f83d91a3201ec887809b015d003e0638005072200241dc841d00060dec191800f012a169c1ba801f01b20c5412582ef0ade1b1c103811f0caa3d0480f83e700da02641a2401f800a000c004809506ea007c1a286970b2a0f341f3808a803f001400483230ba205d402f8542801f00141b98323072200241dc841d01f222cc1ba800f01b20c54177856f003e0d1429684ff0ada15c410582071152047c92684950e36012461e401f800a22cc028800302be0474280801e801f0014459837506460c6c1c8800907721074122800f068a14b427f856d0ae215bc105820711e2047c926824d0e2e044421f85770712077c832400f916601440028003023a376c1c483e70ab500160638005000600c4007803b0f76015495385ad0f861f043d5800906e64a144c68a9b0fd63f5c1af808d07ce194c2f6809d004622c202ac0c7000a028434b805500e200ec3dd843914dd028601d87bb00624a9a041cabf0d2e13a2038c00f00e225ec0638003001e02e401d87bb000a00c41b98abf0e3e1a5c0bb405580761f0400280310012000c1bd8229152e0434089403b8106001605e8031000a002402a80ad181e2c8400188b3001e1b4c07c87c10f8600ec5538a35160e126417780a1055607d403e8181029623941ce81bd19ad00ee0048031015a02f43e18c0f018217b42ce803b0069030605e8009000a00c4056800f0da6000c54b883114d20fd42b782ab0302163205ec0bd0e2600c40048055015a303c59088b3161a2a8453a9153158a2d8c1508499088e11642a88828817b02f40188009181e22cc94287bb0f862a6c55f84990ade17b401a40bd8062002402a80ad181e2c8445980f9161a2a8451f8a7522a62b1493882bf15de2d8c2c382a1093245940a68479187102b606380030192003a02ac055018e22cc0188009250a02b43dd87c3131a2a6c55f8a6f0bda0d241fa84df0ade00d2056c003001e031c05f818111664a14002805500621b4c00480f91542266453a915309ea2b14938815915de137c3e3830315b623840de899d07f501560078003018e022c21080be801f01540074095924e108c04a895d0209015606382f8807715bc2dc8a64801f031c00183730076003c02a80512122108c04a895d1a323eda02ac00f10ae02b401d8031001203e45908b9b00aa1eec3e191ff15362afc5378aeb147216b408c8c950436032c024824f0612229c47481f280ab2e6c1b9878f15de2a8451f8af914ea2b1409187c70f8a015422687010436253c399856b09721fa432b82bd05923d040f1400f801e02b601880091166145c94285ed18061694879856d093215c403f87c30ade2b6a03fcaef172a2be201dc031001200ec03f88b30ca60bd404187bb15362afc537821d15d5020e01880f9037d01fe01d800500621b4c00480f90a2e14349428c0321e60fd41a484df079a2d8c2b983fb054207140fa87ad11ca07f201dc00500060dcc018803b001e108c17d80c1233a02e4008400f806203e428b92850d2e17b400787bb0a662baa01dc0390062001400185170bda040c323866b0526) (ReplayFast.packedGroup 5 0x141ca83230c0e00241dc8353002200341ba83910ade1074009831505de005c1a2856d0ae2081c08f81b31e76110a00bc0ed007e0c44035828305e21d6c3b7401380060dd4009802507f60f343e58681035a0a4c03582830f3e18e41d0401187220ee41ba841d07121c0460e858b0ab6083c1f38553055206cc05b8fcb020100360038375000a0e5400483b9072215bc00183530c0e0c8c20e837d0aae345c2c084a1040e07fc494800d00220f9c00983151baa0e941ce839b029601bc16b40118ade12842c0828507f61104176880504e100361c88375083a0e242ca8c25023e197c072857d08ed002600384c7002e000c0038375000a0e5401683910032003400883c5001216e4160824b040e0d144e58de5000e169c00283950c0e0c8c20e824d0a69004600180691fba004200cc0070006005c034837506fa07240064017886a001c19183890e020dd420e800306f60e442ca85770ab61cbc0ca8569183a09cc04084e480270f9c0458552800f26bc0118007135d0046002800323924e9c03b802b081201ca003c005000e025c3c7801d0022004c002801706ee001c00180bf1fae052c0188113074a067c6b7878b050606b405485ef02f6010a00bc003000e02fc7eb814b08420e741d280310225004e001800d000d00464d7878f0032000c00380250026004400f80bf1fae052c0188113074a067c6b78017073900c6323821f0109009602e831c803f26bc119800300a6022c21081d319ea1c7c76190b4802b00340014011935e00440028013000e025c3c7801d000e00140128007000a000c00a80bf010a0f740a586bf0226177c1d281a30739004e4d78003000a001c04b8435003e0032008c0070006014c11990d501e2004442489ae800f26bc01189af000a1e3c2ae80070c0e0072003c0050aba001c00985170bf62eb401886c10a9600cc3699285000a15742fd80070b3a2eb401a8af914761f0c0308086806b17ec2ce857900721f1c01a4031800a157400985170bf610d40238003005a00c4323821e8073117451c8aef1702033a009c0050aba000c0038607175a004c36080150065004e0038bad00061e3c01680a50c8e044c0498005250a0a940018069086a157430383c90a1611945a283050a1a004c3dd85b91d3a068457583fd0ead00ce2a580050aba142c4bc81b90b0241a421380270af215bc57c4027a0ce013a003c9af000e008e459878f0033006400ec5a70ca6000c1bd801f022616f41d983b1004e3e042a3806303ea24c446e84a308de07e200cc0050045001e4d78019000a001c1c78bad0aba145c02085a50b3a00c43298665003a14340698fdf0a96)) (q (ReplayFast.packedGroup 4 0xc0008353023604fc1dc8fdd05ba0162000c3730002002400187eb001600342ac87af1e5a0742006c00700120e4400283950c0e22cc19184970002000c00583b9001a004c1bd87bf07720e4420e81c509e2081c23582b507ce0742006c005072a22cc0098003083a0dec03a8e79068a00dc1e283f3068e11ac17684f08017027c3568c1902561a04053400186e6001c0048391000a0e54303838900160ee445985a706461c0421f8013083a000400886d3001a0d145c182bb031e1f544a240138b4e181c2194011800e0c8c0048391071222cc2d38701087e002c1dc8001001a1b4c20e80110fa6006c2909221078a15a42b1821b08f21c841f64011800e00241c88005072a181c00985c71166215c191841d00060dec00840138646028c00d83c4802307ec24f894511ba19540aa400d8e0222cc00283950c0e125c2d38003083a0dec0c080751cf225741a286b310ee3e2c1f383c5054211ac23c830909e205a46294001800a001c1ca80091166000c1be81210002192407d834480170c8c38087a9000a000c04f812b08260e54303832307a200b409a83d111660df405386490d021a143418689233a04e41a2800b0789002600384c7000e00141ca800907720dd43038323083a0e442b7800d0d8e169c12582070866047a006c003000e) (ReplayFast.packedGroup 3 0x440c000800f018e000c04880008007031c0028001022a26bc0068003013a00bc0348d6f1831001606389af00020454006800503a6181404b8007007a004400486531d4e1c6404180bb00410026002800d012e074c00180250422002c0098681035a19ac149807d00120a0c0338bcd033d004e21c8f188023187457a4007800a003404b800306f610d40088f810ca62dfc7bb8ea702ca001a008c015001b031c17c8001818e0002005c00512d2373c014856f0f8601142508581004e06dc0d0400980fa0e741cd8145276d001e2a38514800300240028007072a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458863 : (runProg 6 (evenMask 217) (s2458863,get4 s2458863 0) p2458863).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h26 h42 h54 h58 h59 h64 h120 h122 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2458863 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u54 Z2862 54),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z882,(R Z4007 u120 120),Z882,Z882⟩,Z1549,(R u42 Z2236 42)⟩,⟨⟨(R u71 Z311 71),Z3297,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1037,Z4080,Z1037,Z1037⟩,(R u65 Z1673 65),Z2382⟩,⟨⟨(R Z550 u140 140),Z3548,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨(R Z1212 u120 120),(R Z4158 u120 120),(R Z1212 u120 120),(R Z1212 u120 120)⟩,Z1839,(R u57 Z2490 57)⟩,⟨⟨Z686,Z3916,Z686,Z686⟩,Z1433,(R u71 Z2004 71),Z2688⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u122 (R u121 Z2977 121) 122),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z916,(R Z4028 u120 120),Z916,Z916⟩,Z1572,Z2276⟩,⟨⟨(R u1 Z379 1),Z3327,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1074 6),(R Z4098 u120 120),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1731,Z2401⟩,⟨⟨Z575,Z3642,Z575,Z575⟩,Z1333,Z1880,(R u122 Z2582 122)⟩,⟨⟨(R u71 Z727 71),Z3935,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1479 u89 89) u125 125),(R Z2061 u120 120),(R (R (R Z2748 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z3124 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z949,Z4045,Z949,Z949⟩,(R (R Z1612 u64 64) u160 160),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z459,Z3388,Z459,Z459⟩,⟨(R u7 Z1124 7),Z4126,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1772,Z2422⟩,⟨⟨Z612,Z3752,Z612,Z612⟩,(R (R Z1374 u89 89) u123 123),(R u6 Z1920 6),(R Z2643 u113 113)⟩,⟨⟨Z771,Z3959,Z771,Z771⟩,Z1509,(R (R (R u42 Z2141 42) u58 58) u170 170),(R u54 Z2767 54)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z992,(R Z4062 u26 26),Z992,Z992⟩,Z1635,Z2343⟩,⟨⟨Z503,Z3470,Z503,Z503⟩,⟨Z1163,Z4142,Z1163,Z1163⟩,Z1801,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u6 Z647 6),Z3896,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1406,(R u7 Z1968 7),Z2659⟩,⟨⟨(R u1 Z808 1),Z3978,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1531,(R (R Z2220 u105 105) u123 123),Z2821⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u54 Z2875 54),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z892,Z4015,Z892,Z892⟩,Z1555,Z2240⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3312 u120 120),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1045,Z4084,Z1045,Z1045⟩,(R u42 Z1695 42),Z2386⟩,⟨⟨Z554,Z3586,Z554,Z554⟩,⟨(R u57 Z1231 57),(R Z4162 u120 120),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1847,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z695 7),Z3923,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1450 u157 157),Z2019,(R Z2695 u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3052,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z925,(R Z4032 u26 26),Z925,Z925⟩,Z1578,(R Z2297 u173 173)⟩,⟨⟨(R u65 Z396 65),Z3353,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),Z4103,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1744 u106 106),Z2409⟩,⟨⟨Z579,Z3651,Z579,Z579⟩,(R (R Z1344 u59 59) u155 155),Z1886,Z2604⟩,⟨⟨Z735,Z3941,Z735,Z735⟩,Z1484,(R u57 (R u42 Z2072 42) 57),(R u54 Z2754 54)⟩⟩,⟨⟨⟨Z163,(R u54 Z3167 54),Z163,Z163⟩,⟨Z963,(R Z4049 u26 26),Z963,Z963⟩,Z1620,(R u42 Z2330 42)⟩,⟨⟨Z474,Z3415,Z474,Z474⟩,⟨(R u7 Z1130 7),Z4130,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1777,Z2429⟩,⟨⟨Z619,Z3810,Z619,Z619⟩,Z1382,(R u54 (R u6 Z1925 6) 54),Z2647⟩,⟨⟨Z778,Z3964,Z778,Z778⟩,Z1513,Z2181,(R u54 Z2776 54)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3246,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1000,Z4067,Z1000,Z1000⟩,Z1639,Z2353⟩,⟨⟨Z510,Z3489,Z510,Z510⟩,⟨Z1174,Z4146,Z1174,Z1174⟩,(R Z1824 u164 164),Z2467⟩,⟨⟨(R u6 Z653 6),Z3903,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1411,(R u7 Z1976 7),Z2663⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3986,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1535,(R u42 Z2224 42),Z2830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z2925 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z899,Z4019,Z899,Z899⟩,Z1563,Z2254⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3317,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1056 u69 69),Z4088,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u42 Z1704 42),Z2390⟩,⟨⟨Z560,Z3606,Z560,Z560⟩,⟨(R u122 Z1308 122),Z4166,(R u122 Z1308 122),(R u122 Z1308 122)⟩,Z1851,(R u57 Z2506 57)⟩,⟨⟨(R u7 Z703 7),Z3927,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1454 u157 157),Z2028,(R u54 Z2701 54)⟩⟩,⟨⟨⟨Z88,(R u57 Z3110 57),Z88,Z88⟩,⟨Z931,Z4036,Z931,Z931⟩,Z1585,(R Z2301 u173 173)⟩,⟨⟨Z421,Z3375,Z421,Z421⟩,⟨(R u70 Z1100 70),Z4108,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1749,Z2413⟩,⟨⟨Z590,Z3670,Z590,Z590⟩,(R (R Z1348 u59 59) u155 155),Z1895,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z749,Z3949,Z749,Z749⟩,Z1496,(R u57 Z2080 57),(R u54 Z2758 54)⟩⟩,⟨⟨⟨Z189,(R u122 Z3197 122),Z189,Z189⟩,⟨(R Z975 u148 148),(R Z4054 u26 26),(R Z975 u148 148),(R Z975 u148 148)⟩,Z1626,(R u42 Z2334 42)⟩,⟨⟨Z481,Z3425,Z481,Z481⟩,⟨(R u71 Z1146 71),Z4134,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1786,Z2433⟩,⟨⟨(R Z628 u69 69),Z3825,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1393,(R u70 Z1944 70),Z2651⟩,⟨⟨Z787,Z3968,Z787,Z787⟩,Z1518,(R (R Z2191 u59 59) u171 171),Z2811⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3259 u123 123) u125 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1004,Z4071,Z1004,Z1004⟩,(R u1 Z1649 1),Z2363⟩,⟨⟨Z519,Z3501,Z519,Z519⟩,⟨Z1184,Z4150,Z1184,Z1184⟩,Z1829,Z2480⟩,⟨⟨(R u70 Z667 70),(R Z3908 u26 26),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1418,(R u71 Z1991 71),Z2667⟩,⟨⟨(R Z866 u26 26),Z3995,(R Z866 u26 26),(R Z866 u26 26)⟩,Z1539,Z2228,Z2846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z905,Z4024,Z905,Z905⟩,Z1567,Z2267⟩,⟨⟨Z368,Z3321,Z368,Z368⟩,⟨(R u6 Z1065 6),Z4094,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1716,Z2395⟩,⟨⟨Z564,Z3632,Z564,Z564⟩,(R Z1316 u89 89),(R Z1874 u5 5),(R u54 Z2553 54)⟩,⟨⟨(R u71 Z717 71),(R Z3931 u120 120),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1468,Z2038,Z2713⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z3117 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z939,Z4041,Z939,Z939⟩,Z1592,Z2311⟩,⟨⟨(R Z442 u26 26),Z3382,(R Z442 u26 26),(R Z442 u26 26)⟩,⟨(R u7 Z1116 7),Z4112,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1760,Z2418⟩,⟨⟨(R Z601 u5 5),Z3743,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1370 u89 89) u123 123),(R u6 Z1909 6),Z2630⟩,⟨⟨Z758,Z3953,Z758,Z758⟩,(R Z1504 u26 26),(R u42 Z2126 42),(R u54 Z2762 54)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3226,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z981,(R Z4058 u26 26),Z981,Z981⟩,Z1631,Z2339⟩,⟨⟨Z495,Z3443,Z495,Z495⟩,⟨(R u71 Z1153 71),Z4138,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1797,Z2440⟩,⟨⟨(R u6 Z638 6),Z3868,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1402,Z1958,Z2655⟩,⟨⟨(R u1 Z795 1),(R Z3972 u120 120),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1523,Z2214,Z2815⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3291,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1027 u5 5),Z4075,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1656 1),(R Z2376 u106 106)⟩,⟨⟨Z527,Z3522,Z527,Z527⟩,⟨Z1190,(R Z4154 u120 120),Z1190,Z1190⟩,Z1833,Z2484⟩,⟨⟨(R u70 Z676 70),Z3912,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1427,(R u71 Z1999 71),Z2681⟩,⟨⟨Z875,Z4001,Z875,Z875⟩,Z1544,Z2232,(R Z2853 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u54 Z2863 54),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z884,(R Z4008 u120 120),Z884,Z884⟩,Z1550,(R u42 Z2237 42)⟩,⟨⟨(R u71 Z312 71),Z3300,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1039,Z4081,Z1039,Z1039⟩,(R u65 Z1679 65),Z2383⟩,⟨⟨(R Z551 u140 140),Z3550,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨(R Z1213 u120 120),Z4159,(R Z1213 u120 120),(R Z1213 u120 120)⟩,Z1841,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z688 7),Z3919,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1434,Z2005,Z2689⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u122 (R u121 Z2979 121) 122),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z919,Z4029,Z919,Z919⟩,Z1573,Z2279⟩,⟨⟨(R u1 Z382 1),Z3328,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4099,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R Z1741 u106 106),Z2404⟩,⟨⟨Z576,Z3644,Z576,Z576⟩,Z1334,Z1881,Z2583⟩,⟨⟨(R u71 Z729 71),Z3936,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1480 u89 89) u125 125),(R Z2062 u120 120),(R (R Z2750 u118 118) u125 125)⟩⟩,⟨⟨⟨Z141,Z3129,Z141,Z141⟩,⟨Z950,Z4046,Z950,Z950⟩,(R (R Z1613 u64 64) u160 160),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R Z469 u106 106),Z3390,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u7 Z1126 7),Z4127,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1773,Z2424⟩,⟨⟨Z613,Z3754,Z613,Z613⟩,Z1375,(R u54 (R u6 Z1921 6) 54),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z772,Z3960,Z772,Z772⟩,Z1510,(R (R (R u42 Z2142 42) u58 58) u170 170),(R u54 Z2768 54)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z995,Z4063,Z995,Z995⟩,Z1636,Z2345⟩,⟨⟨Z504,Z3471,Z504,Z504⟩,⟨Z1168,(R Z4143 u120 120),Z1168,Z1168⟩,(R Z1820 u164 164),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u6 Z648 6),Z3897,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1407,(R u7 Z1971 7),Z2660⟩,⟨⟨(R u65 Z821 65),(R Z3983 u26 26),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1532,(R Z2221 u123 123),Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z2884 u64 64) u184 184),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z894,(R Z4016 u26 26),Z894,Z894⟩,Z1560,Z2241⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3314 u120 120),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1048,Z4085,Z1048,Z1048⟩,Z1696,Z2387⟩,⟨⟨Z555,Z3598,Z555,Z555⟩,⟨(R u57 Z1232 57),(R Z4163 u120 120),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1848,(R u57 Z2502 57)⟩,⟨⟨(R u7 Z697 7),Z3924,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1451 u157 157),Z2022,(R Z2698 u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3096,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z926,Z4033,Z926,Z926⟩,Z1579,(R Z2298 u173 173)⟩,⟨⟨(R u65 Z399 65),Z3357,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),Z4105,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1745 u106 106),Z2410⟩,⟨⟨Z580,Z3661,Z580,Z580⟩,(R (R Z1345 u59 59) u155 155),Z1889,Z2610⟩,⟨⟨Z739,Z3946,Z739,Z739⟩,Z1485,(R u57 (R u42 Z2074 42) 57),(R u54 Z2755 54)⟩⟩,⟨⟨⟨Z164,(R u54 Z3178 54),Z164,Z164⟩,⟨Z965,(R Z4050 u26 26),Z965,Z965⟩,Z1621,Z2331⟩,⟨⟨Z477,Z3417,Z477,Z477⟩,⟨(R u71 Z1139 71),Z4131,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1778,Z2430⟩,⟨⟨Z622,Z3817,Z622,Z622⟩,Z1384,(R u70 Z1935 70),Z2648⟩,⟨⟨Z781,Z3965,Z781,Z781⟩,Z1514,Z2183,Z2806⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3247,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1001,Z4068,Z1001,Z1001⟩,Z1640,Z2357⟩,⟨⟨Z512,Z3491,Z512,Z512⟩,⟨Z1176,Z4147,Z1176,Z1176⟩,(R Z1825 u164 164),Z2469⟩,⟨⟨(R Z656 u142 142),Z3905,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1412,(R u7 Z1977 7),Z2664⟩,⟨⟨Z845,Z3987,Z845,Z845⟩,Z1536,(R u42 Z2225 42),Z2843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2926 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z900,Z4020,Z900,Z900⟩,Z1564,Z2256⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3318,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1057,Z4089,Z1057,Z1057⟩,Z1705,Z2392⟩,⟨⟨Z561,Z3610,Z561,Z561⟩,⟨Z1312,Z4167,Z1312,Z1312⟩,Z1852,Z2541⟩,⟨⟨(R u7 Z704 7),Z3928,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1456,Z2033,(R u54 Z2704 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z3111 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z933,Z4038,Z933,Z933⟩,Z1586,(R Z2302 u173 173)⟩,⟨⟨(R u42 Z425 42),Z3376,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R Z1105 u118 118),(R Z4109 u120 120),(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1751,Z2414⟩,⟨⟨Z592,Z3689,Z592,Z592⟩,Z1353,(R Z1900 u69 69),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z751,Z3950,Z751,Z751⟩,Z1497,(R u57 Z2081 57),(R u54 Z2759 54)⟩⟩,⟨⟨⟨Z190,Z3200,Z190,Z190⟩,⟨(R Z976 u148 148),(R Z4055 u26 26),(R Z976 u148 148),(R Z976 u148 148)⟩,Z1627,(R u42 Z2335 42)⟩,⟨⟨Z484,Z3427,Z484,Z484⟩,⟨(R u71 Z1148 71),Z4135,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1789,Z2435⟩,⟨⟨(R Z630 u69 69),Z3854,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1394,(R u70 Z1946 70),Z2652⟩,⟨⟨Z789,Z3969,Z789,Z789⟩,Z1519,(R (R Z2193 u59 59) u171 171),Z2812⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3260 u123 123) u125 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1019,Z4072,Z1019,Z1019⟩,(R u1 Z1650 1),Z2365⟩,⟨⟨Z521,Z3505,Z521,Z521⟩,⟨Z1186,Z4151,Z1186,Z1186⟩,Z1830,Z2481⟩,⟨⟨(R u70 Z668 70),Z3909,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1420,(R u71 Z1993 71),Z2675⟩,⟨⟨(R Z870 u26 26),Z3997,(R Z870 u26 26),(R Z870 u26 26)⟩,Z1540,Z2229,Z2847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u122 (R u121 Z2973 121) 122),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z907,Z4025,Z907,Z907⟩,Z1569,Z2269⟩,⟨⟨(R u1 Z370 1),Z3322,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4095,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1720,Z2396⟩,⟨⟨Z566,Z3633,Z566,Z566⟩,Z1322,(R Z1875 u5 5),(R u54 Z2560 54)⟩,⟨⟨(R u71 Z721 71),(R Z3932 u120 120),(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1476 u89 89) u125 125),Z2042,(R Z2726 u181 181)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z3118 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z942,Z4042,Z942,Z942⟩,Z1595,Z2317⟩,⟨⟨Z448,Z3384,Z448,Z448⟩,⟨(R u7 Z1118 7),Z4123,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1763,Z2419⟩,⟨⟨(R Z602 u5 5),Z3746,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1371 u89 89) u123 123),(R u6 Z1912 6),Z2639⟩,⟨⟨Z760,Z3954,Z760,Z760⟩,(R Z1506 u26 26),(R u42 Z2135 42),(R u54 Z2764 54)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3227,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z984,(R (R Z4059 u26 26) u120 120),Z984,Z984⟩,Z1632,(R u42 Z2340 42)⟩,⟨⟨Z496,Z3445,Z496,Z496⟩,⟨(R u71 Z1155 71),Z4139,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1798,Z2444⟩,⟨⟨(R u6 Z641 6),Z3870,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1403,(R u7 Z1962 7),Z2656⟩,⟨⟨(R u1 Z798 1),Z3974,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1528,(R (R Z2217 u105 105) u123 123),Z2817⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3293,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1032,Z4076,Z1032,Z1032⟩,(R u1 Z1659 1),(R Z2378 u106 106)⟩,⟨⟨Z528,Z3524,Z528,Z528⟩,⟨Z1191,Z4155,Z1191,Z1191⟩,Z1834,Z2485⟩,⟨⟨(R u70 Z677 70),Z3913,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1428,(R u71 Z2000 71),Z2682⟩,⟨⟨Z876,Z4002,Z876,Z876⟩,Z1545,Z2233,(R Z2854 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2869,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z886,Z4011,Z886,Z886⟩,Z1552,(R u42 Z2238 42)⟩,⟨⟨(R u71 Z313 71),Z3306,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1041,Z4082,Z1041,Z1041⟩,(R (R Z1687 u105 105) u113 113),Z2384⟩,⟨⟨(R Z552 u140 140),Z3581,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨(R Z1214 u120 120),Z4160,(R Z1214 u120 120),(R Z1214 u120 120)⟩,Z1842,(R u57 Z2496 57)⟩,⟨⟨(R u7 Z691 7),Z3920,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1440,Z2011,Z2693⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u122 (R u121 Z2981 121) 122),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z921,Z4030,Z921,Z921⟩,Z1575,Z2280⟩,⟨⟨(R u1 Z383 1),Z3351,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4100,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1742,Z2406⟩,⟨⟨Z577,Z3645,Z577,Z577⟩,Z1336,Z1883,(R (R Z2590 u113 113) u118 118)⟩,⟨⟨(R u71 Z730 71),Z3937,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1481,(R u57 (R u42 Z2067 42) 57),(R (R (R Z2751 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨Z161,Z3158,Z161,Z161⟩,⟨Z951,Z4047,Z951,Z951⟩,Z1616,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R Z472 u106 106),Z3412,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u7 Z1127 7),(R Z4128 u120 120),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1774,Z2425⟩,⟨⟨Z616,Z3756,Z616,Z616⟩,Z1380,(R u6 Z1923 6),(R Z2645 u123 123)⟩,⟨⟨Z775,Z3961,Z775,Z775⟩,Z1511,(R (R (R u42 Z2143 42) u58 58) u170 170),(R u54 Z2770 54)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z998,Z4064,Z998,Z998⟩,Z1637,(R u42 Z2346 42)⟩,⟨⟨Z506,Z3472,Z506,Z506⟩,⟨Z1170,Z4144,Z1170,Z1170⟩,(R Z1821 u164 164),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u6 Z650 6),Z3899,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1408,(R u7 Z1973 7),Z2661⟩,⟨⟨(R u65 Z824 65),(R Z3984 u26 26),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1533,(R (R Z2222 u105 105) u123 123),Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2923 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z896,Z4017,Z896,Z896⟩,Z1561,Z2242⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3315 u120 120),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1051 u69 69),(R Z4086 u120 120),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u42 Z1698 42),Z2388⟩,⟨⟨Z557,Z3602,Z557,Z557⟩,⟨(R u57 Z1234 57),(R Z4164 u120 120),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1849,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z700 7),Z3925,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1452 u157 157),Z2023,(R Z2699 u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3103 u123 123),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z928,Z4034,Z928,Z928⟩,Z1581,(R Z2299 u173 173)⟩,⟨⟨(R u65 Z405 65),Z3372,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1095 70),Z4106,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1746,Z2411⟩,⟨⟨Z586,Z3663,Z586,Z586⟩,(R (R Z1346 u59 59) u155 155),Z1890,Z2613⟩,⟨⟨Z745,(R Z3947 u26 26),Z745,Z745⟩,Z1490,(R u57 Z2076 57),(R u54 Z2756 54)⟩⟩,⟨⟨⟨Z187,(R (R (R Z3181 u58 58) u64 64) u190 190),Z187,Z187⟩,⟨(R Z972 u148 148),(R Z4051 u26 26),(R Z972 u148 148),(R Z972 u148 148)⟩,Z1622,Z2332⟩,⟨⟨Z478,Z3420,Z478,Z478⟩,⟨(R u71 Z1142 71),Z4132,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1780,Z2431⟩,⟨⟨Z625,Z3823,Z625,Z625⟩,Z1385,(R u70 Z1938 70),Z2649⟩,⟨⟨Z784,Z3966,Z784,Z784⟩,Z1516,Z2185,Z2807⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3257,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1002,Z4069,Z1002,Z1002⟩,(R u1 Z1644 1),Z2358⟩,⟨⟨Z513,Z3495,Z513,Z513⟩,⟨Z1178,Z4148,Z1178,Z1178⟩,Z1827,Z2473⟩,⟨⟨(R u70 Z661 70),Z3906,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1413,(R u7 Z1978 7),Z2665⟩,⟨⟨Z849,Z3989,Z849,Z849⟩,Z1537,(R u42 Z2226 42),Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z2927 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z902,Z4022,Z902,Z902⟩,Z1565,Z2258⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3319,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1060 6),Z4090,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u42 Z1707 42),Z2393⟩,⟨⟨Z562,Z3611,Z562,Z562⟩,(R u122 Z1314 122),Z1857,Z2544⟩,⟨⟨(R u7 Z706 7),Z3929,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1457,Z2034,(R u54 Z2706 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z3112 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z935,Z4039,Z935,Z935⟩,Z1587,Z2304⟩,⟨⟨(R u42 Z428 42),Z3378,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨Z1110,Z4110,Z1110,Z1110⟩,Z1752,Z2415⟩,⟨⟨Z596,Z3690,Z596,Z596⟩,Z1356,(R Z1901 u69 69),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z752,Z3951,Z752,Z752⟩,(R Z1502 u26 26),(R u57 Z2083 57),(R u54 Z2760 54)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3208 u118 118) u125 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z977 u148 148),(R Z4056 u26 26),(R Z977 u148 148),(R Z977 u148 148)⟩,Z1628,(R u42 Z2336 42)⟩,⟨⟨Z490,Z3430,Z490,Z490⟩,⟨(R u71 Z1150 71),(R Z4136 u120 120),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1794,Z2437⟩,⟨⟨Z633,Z3866,Z633,Z633⟩,Z1395,(R u70 Z1949 70),Z2653⟩,⟨⟨Z790,Z3970,Z790,Z790⟩,Z1520,(R (R Z2194 u59 59) u171 171),Z2813⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z3261 u125 125),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1022,(R Z4073 u120 120),Z1022,Z1022⟩,(R u1 Z1653 1),Z2369⟩,⟨⟨Z522,Z3517,Z522,Z522⟩,⟨Z1187,Z4152,Z1187,Z1187⟩,Z1831,Z2482⟩,⟨⟨(R u70 Z670 70),Z3910,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1424,(R u71 Z1994 71),Z2676⟩,⟨⟨Z872,Z3999,Z872,Z872⟩,Z1541,Z2230,Z2849⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u122 (R u121 Z2974 121) 122),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z911,Z4026,Z911,Z911⟩,Z1570,(R Z2272 u106 106)⟩,⟨⟨(R u1 Z373 1),Z3323,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1069 6),Z4096,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1722,Z2398⟩,⟨⟨Z569,Z3635,Z569,Z569⟩,Z1327,(R Z1876 u5 5),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u71 Z723 71),Z3933,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1477 u89 89) u125 125),Z2048,Z2742⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z3122 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z945,Z4043,Z945,Z945⟩,(R (R Z1609 u64 64) u160 160),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z450,Z3385,Z450,Z450⟩,⟨(R u7 Z1120 7),Z4124,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1768,Z2420⟩,⟨⟨Z609,Z3749,Z609,Z609⟩,(R (R Z1372 u89 89) u123 123),(R u54 (R u6 Z1915 6) 54),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z761,Z3955,Z761,Z761⟩,(R Z1507 u26 26),(R (R (R u42 Z2138 42) u58 58) u170 170),(R u54 Z2765 54)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3231,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z986,(R Z4060 u26 26),Z986,Z986⟩,Z1633,(R u42 Z2341 42)⟩,⟨⟨Z500,Z3446,Z500,Z500⟩,⟨(R u71 Z1156 71),Z4140,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1799,Z2450⟩,⟨⟨(R u6 Z642 6),Z3871,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1404,(R u7 Z1965 7),Z2657⟩,⟨⟨(R u1 Z804 1),Z3975,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1529,(R Z2218 u105 105),Z2819⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3294,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1034,Z4077,Z1034,Z1034⟩,(R Z1661 u161 161),(R Z2380 u106 106)⟩,⟨⟨Z532,Z3545,Z532,Z532⟩,⟨Z1194,Z4156,Z1194,Z1194⟩,Z1835,Z2486⟩,⟨⟨(R u70 Z679 70),Z3914,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1429,(R u71 Z2002 71),Z2683⟩,⟨⟨Z878,Z4003,Z878,Z878⟩,Z1546,(R u42 Z2234 42),(R Z2855 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u54 Z2871 54),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z889,Z4012,Z889,Z889⟩,Z1553,(R u42 Z2239 42)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3311 u120 120),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1043,Z4083,Z1043,Z1043⟩,Z1693,Z2385⟩,⟨⟨(R Z553 u140 140),Z3582,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨(R u57 Z1229 57),Z4161,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1846,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z694 7),Z3921,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1449 u157 157),Z2016,(R Z2694 u120 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u122 (R Z2998 u106 106) 122),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z924,Z4031,Z924,Z924⟩,Z1576,Z2289⟩,⟨⟨(R Z391 u137 137),Z3352,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u70 Z1086 70),Z4101,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1743 u106 106),Z2407⟩,⟨⟨Z578,Z3649,Z578,Z578⟩,Z1339,Z1884,Z2594⟩,⟨⟨(R u71 Z732 71),Z3938,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1483,(R u57 (R u42 Z2070 42) 57),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨Z162,(R u54 Z3166 54),Z162,Z162⟩,⟨Z957,(R Z4048 u26 26),Z957,Z957⟩,Z1617,Z2329⟩,⟨⟨(R Z473 u106 106),Z3413,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u7 Z1129 7),Z4129,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1775,Z2427⟩,⟨⟨Z618,Z3757,Z618,Z618⟩,Z1381,(R u54 (R u6 Z1924 6) 54),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z777,Z3963,Z777,Z777⟩,Z1512,Z2170,(R u54 Z2771 54)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3245,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z999,Z4065,Z999,Z999⟩,Z1638,(R u42 Z2348 42)⟩,⟨⟨Z507,Z3473,Z507,Z507⟩,⟨Z1172,Z4145,Z1172,Z1172⟩,(R Z1823 u164 164),Z2463⟩,⟨⟨(R u6 Z651 6),Z3901,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1409,(R u7 Z1974 7),Z2662⟩,⟨⟨(R u65 Z830 65),Z3985,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1534,Z2223,Z2829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2924 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z898,Z4018,Z898,Z898⟩,Z1562,Z2243⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3316 u120 120),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1053 u69 69),Z4087,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u42 Z1701 42),Z2389⟩,⟨⟨Z558,Z3603,Z558,Z558⟩,⟨(R u57 Z1235 57),Z4165,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1850,(R u57 Z2505 57)⟩,⟨⟨(R u7 Z701 7),Z3926,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1453 u157 157),Z2025,Z2700⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z3106 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z929,Z4035,Z929,Z929⟩,Z1584,(R Z2300 u173 173)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3373,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1097 70),Z4107,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1748,Z2412⟩,⟨⟨Z587,Z3665,Z587,Z587⟩,(R (R Z1347 u59 59) u155 155),Z1892,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z746,(R Z3948 u26 26),Z746,Z746⟩,Z1491,(R u57 Z2078 57),(R u54 Z2757 54)⟩⟩,⟨⟨⟨Z188,(R u122 Z3196 122),Z188,Z188⟩,⟨(R Z973 u148 148),(R Z4053 u26 26),(R Z973 u148 148),(R Z973 u148 148)⟩,Z1623,Z2333⟩,⟨⟨Z480,Z3422,Z480,Z480⟩,⟨(R u71 Z1144 71),Z4133,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1783,Z2432⟩,⟨⟨(R Z627 u69 69),Z3824,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1392,(R u70 Z1940 70),Z2650⟩,⟨⟨Z786,Z3967,Z786,Z786⟩,Z1517,Z2188,Z2808⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3258 u123 123) u125 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1003,Z4070,Z1003,Z1003⟩,(R u1 Z1647 1),Z2359⟩,⟨⟨Z516,Z3500,Z516,Z516⟩,⟨Z1181,(R Z4149 u120 120),Z1181,Z1181⟩,Z1828,Z2477⟩,⟨⟨(R u70 Z664 70),(R Z3907 u26 26),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1415,(R u71 Z1988 71),Z2666⟩,⟨⟨Z858,Z3991,Z858,Z858⟩,Z1538,(R u42 Z2227 42),Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z2928 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z903,Z4023,Z903,Z903⟩,Z1566,Z2259⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3320,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1063 6),Z4092,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u42 Z1710 42),Z2394⟩,⟨⟨Z563,Z3613,Z563,Z563⟩,(R u122 Z1315 122),Z1866,(R u54 Z2547 54)⟩,⟨⟨(R u71 Z714 71),Z3930,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1462,Z2035,(R u54 Z2707 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z3116 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z937,Z4040,Z937,Z937⟩,Z1590,Z2306⟩,⟨⟨(R u42 Z434 42),Z3380,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u7 Z1113 7),Z4111,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1754,Z2416⟩,⟨⟨Z599,Z3696,Z599,Z599⟩,Z1365,Z1905,Z2626⟩,⟨⟨Z755,Z3952,Z755,Z755⟩,(R Z1503 u26 26),(R u42 Z2122 42),(R u54 Z2761 54)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3211,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z978,(R Z4057 u26 26),Z978,Z978⟩,Z1629,Z2337⟩,⟨⟨Z493,Z3441,Z493,Z493⟩,⟨(R u71 Z1152 71),Z4137,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1795,Z2439⟩,⟨⟨(R u6 Z635 6),Z3867,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1396 u26 26),(R Z1952 u118 118),Z2654⟩,⟨⟨Z792,(R Z3971 u120 120),Z792,Z792⟩,Z1522,(R (R Z2195 u59 59) u171 171),Z2814⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z3263 u123 123) u125 125),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1025 u5 5),Z4074,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1655 1),Z2371⟩,⟨⟨Z526,Z3521,Z526,Z526⟩,⟨Z1189,Z4153,Z1189,Z1189⟩,Z1832,Z2483⟩,⟨⟨(R u70 Z673 70),Z3911,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1426,(R u71 Z1997 71),Z2677⟩,⟨⟨Z873,Z4000,Z873,Z873⟩,Z1543,Z2231,Z2850⟩⟩⟩,⟨⟨⟨⟨Z35,(R u122 (R u121 Z2976 121) 122),Z35,Z35⟩,⟨Z913,Z4027,Z913,Z913⟩,Z1571,(R Z2275 u106 106)⟩,⟨⟨(R u1 Z376 1),Z3325,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4097,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1725,Z2399⟩,⟨⟨Z574,Z3641,Z574,Z574⟩,Z1328,Z1879,(R u122 Z2581 122)⟩,⟨⟨(R u71 Z726 71),Z3934,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1478 u125 125),(R Z2060 u120 120),(R (R (R Z2747 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z3123 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z947,(R Z4044 u120 120),Z947,Z947⟩,(R (R Z1610 u64 64) u160 160),(R Z2324 u105 105)⟩,⟨⟨Z453,Z3386,Z453,Z453⟩,⟨(R u7 Z1122 7),Z4125,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1769,Z2421⟩,⟨⟨Z610,Z3750,Z610,Z610⟩,(R Z1373 u123 123),(R u6 Z1918 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z763,Z3956,Z763,Z763⟩,Z1508,(R (R (R u42 Z2140 42) u58 58) u170 170),(R u54 Z2766 54)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z990,(R Z4061 u26 26),Z990,Z990⟩,Z1634,(R u42 Z2342 42)⟩,⟨⟨Z501,Z3469,Z501,Z501⟩,⟨Z1158,Z4141,Z1158,Z1158⟩,Z1800,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u6 Z644 6),Z3895,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1405,(R u7 Z1967 7),Z2658⟩,⟨⟨(R u1 Z806 1),Z3976,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1530,(R (R Z2219 u105 105) u123 123),Z2820⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3296,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1035,Z4078,Z1035,Z1035⟩,(R u65 Z1670 65),(R Z2381 u106 106)⟩,⟨⟨Z538,Z3546,Z538,Z538⟩,⟨Z1200,Z4157,Z1200,Z1200⟩,Z1837,Z2487⟩,⟨⟨Z682,Z3915,Z682,Z682⟩,Z1431,(R u71 Z2003 71),Z2687⟩,⟨⟨Z880,Z4005,Z880,Z880⟩,Z1547,(R u42 Z2235 42),(R Z2857 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458863 ok2458863)
