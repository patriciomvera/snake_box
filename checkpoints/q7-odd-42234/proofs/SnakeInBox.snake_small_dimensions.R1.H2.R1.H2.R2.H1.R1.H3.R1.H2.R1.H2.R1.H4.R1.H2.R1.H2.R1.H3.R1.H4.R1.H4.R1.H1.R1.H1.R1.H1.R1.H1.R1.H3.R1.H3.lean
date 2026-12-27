import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2177443 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506485) (lf 155653) (lf 155653)) (node (lf 58827831861283) (lf 15704342592) (lf 58827831861283) (lf 58827831861283)) (lf 981897982156300482) (lf 9076843046387410583718)) (node (node (lf 10403111059) (lf 3285391) (lf 10403111059) (lf 10403111059)) (lf 12550856883) (lf 48933972369429) (lf 130307900350669)) (node (node (lf 7969822190145161560200) (lf 1089662) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101717107875993) (lf 52232909905947) (lf 1859763)) (node (node (lf 1351717) (lf 125354526933016) (lf 1351717) (lf 1351717)) (lf 4362592289) (lf 1008928926708973726) (lf 8121098305))) (node (node (node (lf 172037) (lf 3547567) (lf 172037) (lf 172037)) (node (lf 11879686315) (lf 123159664394326) (lf 11879686315) (lf 11879686315)) (lf 8707854109071898132676) (lf 16175145191)) (node (node (lf 117110136316053) (lf 3187075) (lf 117110136316053) (lf 117110136316053)) (lf 846777897163571348) (lf 1761367) (lf 9298240007367613317292)) (node (node (lf 6241361941) (lf 14362001415) (lf 6241361941) (lf 6241361941)) (lf 94905178124558541550665754) (lf 53332555817045) (lf 136905708208312)) (node (node (lf 125906229502117) (lf 131952670539816) (lf 125906229502117) (lf 125906229502117)) (lf 14295802051) (lf 1013431976714698912) (lf 3211529))) (node (node (node (lf 9739988966106397196292) (lf 3359063) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7449600047) (lf 126458870415456) (lf 7449600047) (lf 7449600047)) (lf 16040714439) (lf 61030211084363)) (node (node (lf 118208171548823) (lf 10201636888) (lf 118208171548823) (lf 118208171548823)) (lf 105015642841239) (lf 1777753) (lf 132507192058063)) (node (node (lf 86441664369572614550798358) (lf 16912449543) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723570860085) (lf 139103053766813) (lf 16980598971)) (node (node (lf 100617059377319) (lf 138550545711156) (lf 100617059377319) (lf 100617059377319)) (lf 127008023044291) (lf 15772475619) (lf 3408153))) (node (node (node (lf 1433735) (lf 3391845) (lf 1433735) (lf 1433735)) (node (lf 132503030849705) (lf 15436071014) (lf 132503030849705) (lf 132503030849705)) (lf 6107619411) (lf 1941613)) (node (node (lf 84628054252196339615170568) (lf 14630821978) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 31339772715033) (lf 136904298930391) (lf 1085497268139327664)) (node (node (lf 87046201075363972919820304) (lf 16107315312) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 69823350956091) (lf 69825498701915) (lf 14093884496544365527102)) (node (node (lf 89464347826477860678565896) (lf 117660227125306) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1044953874766020804) (lf 1062977070777794724) (lf 3260711)))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 1204357) (lf 1204357)) (node (lf 102816082649251) (lf 1032256) (lf 102816082649251) (lf 102816082649251)) (lf 6241755205) (lf 66527500755045)) (node (node (lf 1220629) (lf 3391859) (lf 1220629) (lf 1220629)) (lf 12550824083) (lf 12544200349672429731908) (lf 139104396091621)) (node (node (lf 50031738707987) (lf 11274616839) (lf 50031738707987) (lf 50031738707987)) (lf 136901614280873) (lf 104576584825608357357895706) (lf 16712130775)) (node (node (lf 55528357437477) (lf 136349643374616) (lf 55528357437477) (lf 55528357437477)) (lf 96716463925156082222497824) (lf 1843297) (lf 3187075))) (node (node (node (lf 1220741) (lf 3195211) (lf 1220741) (lf 1220741)) (node (lf 11879686309) (lf 131955757547606) (lf 11879686309) (lf 11879686309)) (lf 7449731147) (lf 15638257833)) (node (node (lf 7822230220957885309060) (lf 3473789) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1499191) (lf 12617996333166656897094) (lf 62129856929871)) (node (node (lf 10537361557) (lf 15033171975) (lf 10537361557) (lf 10537361557)) (lf 103916399583387) (lf 68725987057749) (lf 8523849851)) (node (node (lf 8412526040113757855876) (lf 100067638165556) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 15369674949) (lf 6913040483) (lf 3244301))) (node (node (node (lf 237573) (lf 3490135) (lf 237573) (lf 237573)) (node (lf 16040468655) (lf 138553498501216) (lf 16040468655) (lf 16040468655)) (lf 12396644407632502292496) (lf 59930564976683)) (node (node (lf 118209782145171) (lf 12080685108) (lf 118209782145171) (lf 118209782145171)) (lf 9076653869361651925142) (lf 66526963769431) (lf 1076488969238724782)) (node (node (lf 14966595743) (lf 10200743953) (lf 14966595743) (lf 14966595743)) (lf 95509714830349899919622172) (lf 139103322218701) (lf 2072701)) (node (node (lf 127005338427555) (lf 116560447045686) (lf 127005338427555) (lf 127005338427555)) (lf 14564253893) (lf 8634112179769926238370) (lf 3162395))) (node (node (node (lf 1695919) (lf 3539301) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 15704506474) (lf 1466419) (lf 1466419)) (lf 14430150867) (lf 59930565189709)) (node (node (lf 101715094462601) (lf 15301910628) (lf 101715094462601) (lf 101715094462601)) (lf 35737953542169) (lf 136903762043033) (lf 811091)) (node (node (lf 1008894837821505680) (lf 16912621692) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 34638576148527) (lf 69825364451415) (lf 8523849793)) (node (node (lf 128105521160359) (lf 126456320278586) (lf 128105521160359) (lf 128105521160359)) (lf 1044953874766020744) (lf 57731273252903) (lf 3522857)))) (node (node (node (node (lf 1335431) (lf 3359035) (lf 1335431) (lf 1335431)) (node (lf 1053944579064430763) (lf 125358553464916) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 14832738507) (lf 66527500754985)) (node (node (lf 46731190542357) (lf 3539315) (lf 46731190542357) (lf 46731190542357)) (lf 11363464596172608782372) (lf 12544200349672429617172) (lf 139104396091565)) (node (node (lf 120407194820755) (lf 12214255623) (lf 120407194820755) (lf 120407194820755)) (lf 1116994424628641944) (lf 121510733373595) (lf 16577650871)) (node (node (lf 95119098552483) (lf 100066832859176) (lf 95119098552483) (lf 95119098552483)) (lf 15235326147) (lf 123710025212121) (lf 3252619))) (node (node (node (lf 188423) (lf 3408207) (lf 188423) (lf 188423)) (node (lf 15906218149) (lf 123159932829786) (lf 15906218149) (lf 15906218149)) (lf 100949364644900102929465414) (lf 16712016101)) (node (node (lf 47832447000599) (lf 3408255) (lf 47832447000599) (lf 47832447000599)) (lf 11437260579666835947542) (lf 12617996332616565440534) (lf 61030076833871)) (node (node (lf 12684894365) (lf 15435874311) (lf 12684894365) (lf 12684894365)) (lf 9224218816401005428890) (lf 123709890978005) (lf 8523833451)) (node (node (lf 56628540153895) (lf 117659824472116) (lf 56628540153895) (lf 56628540153895)) (lf 56630687883331) (lf 7181492323) (lf 3244303))) (node (node (node (lf 1417373) (lf 3440987) (lf 1417373) (lf 1417373)) (node (lf 16040452263) (lf 131956697071716) (lf 16040452263) (lf 16040452263)) (lf 15101206733) (lf 109412288176133265261609002)) (node (node (lf 7896026205551489900678) (lf 12483338298) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1515577) (lf 53332287332377) (lf 132507192107185)) (node (node (lf 12819095703) (lf 12080783412) (lf 12819095703) (lf 12819095703)) (lf 139100905971885) (lf 9298167940976811344076) (lf 139105067180221)) (node (node (lf 8486322021408760414342) (lf 126456051843126) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 14027382921) (lf 13134568226422340206660) (lf 3440925))) (node (node (node (lf 663569) (lf 3457383) (lf 663569) (lf 663569)) (node (lf 3557187603) (lf 138555109113976) (lf 3557187603) (lf 3557187603)) (lf 14698602707) (lf 68726792429613)) (node (node (lf 101715094446217) (lf 15704563818) (lf 101715094446217) (lf 101715094446217)) (lf 66524279119897) (lf 16711885013) (lf 2056439)) (node (node (lf 2886000675) (lf 98966247473176) (lf 2886000675) (lf 2886000675)) (lf 69823216705567) (lf 69825364418591) (lf 8523751521)) (node (node (lf 8560118009301034123428) (lf 138550948364346) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 58829979623499) (lf 13208364209916567142438) (lf 3260715)))) (node (node (node (node (lf 1597603) (lf 3522875) (lf 1597603) (lf 1597603)) (node (lf 4094042157) (lf 136353669906516) (lf 4094042157) (lf 4094042157)) (lf 15906513101) (lf 136904835916005)) (node (node (lf 99516071190675) (lf 3449251) (lf 99516071190675) (lf 99516071190675)) (lf 11363464596172608667668) (lf 990910679573217428) (lf 9298240007368016167084)) (node (node (lf 981871590655615122) (lf 524295) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638576050203) (lf 9224371956933029609626) (lf 136905775325369)) (node (node (lf 125906229436579) (lf 119858042454056) (lf 125906229436579) (lf 125906229436579)) (lf 8338874188302428700867) (lf 123709622460577) (lf 3514795))) (node (node (node (lf 1237127) (lf 3424597) (lf 1237127) (lf 1237127)) (node (lf 7449485359) (lf 136354072559706) (lf 7449485359) (lf 7449485359)) (lf 13893198023) (lf 136905372803241)) (node (node (lf 84023517546408279781031942) (lf 139269) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 101717107957927) (lf 9076798002144061571222) (lf 69826438291503)) (node (node (lf 14832607389) (lf 16107044871) (lf 14832607389) (lf 14832607389)) (lf 35738222026797) (lf 121510733455565) (lf 8255266875)) (node (node (lf 88859811120685952352403462) (lf 126455917625396) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 15503777987) (lf 15504023779) (lf 3211543))) (node (node (node (lf 9961593105864873607174) (lf 3277151) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 35737416605737) (lf 128658296356966) (lf 35737416605737) (lf 35737416605737)) (lf 5839167571) (lf 8781713157805590528170)) (node (node (lf 48930482233367) (lf 14228168788) (lf 48930482233367) (lf 48930482233367)) (lf 66524279136309) (lf 14564384981) (lf 1085498367919587504)) (node (node (lf 1318945) (lf 1187904) (lf 1318945) (lf 1318945)) (lf 1135011022027194524) (lf 9298167940976408625308) (lf 139104999932092)) (node (node (lf 57727649128487) (lf 138550679928886) (lf 57727649128487) (lf 57727649128487)) (lf 14027366537) (lf 1062977070778040516) (lf 3195173))) (node (node (node (lf 1543675923) (lf 3391851) (lf 1543675923) (lf 1543675923)) (lf 12282405043) (lf 14698569875) (lf 139104396091627)) (node (node (lf 6789122479188201341064) (lf 16644087928) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279021593) (lf 15101272217) (lf 2056419)) (node (node (lf 15235063971) (lf 116558433779736) (lf 15235063971) (lf 15235063971)) (lf 105015575691422) (lf 123710025195679) (lf 8389599297)) (node (node (lf 8560118009301034107016) (lf 14630469696) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12175328519692063703115) (lf 131407143297191) (lf 3375413))))) (node (node (node (node (node (lf 286725) (lf 3522869) (lf 286725) (lf 286725)) (node (lf 10994520702001000833058) (lf 16107044928) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1053955576194228418) (lf 9076870068535266164902)) (node (node (lf 12013756563) (lf 3408241) (lf 12013756563) (lf 12013756563)) (lf 12282388643) (lf 46734814781461) (lf 130307900350637)) (node (node (lf 1269787) (lf 1187975) (lf 1269787) (lf 1269787)) (lf 136901614297257) (lf 50033349713947) (lf 1728691)) (node (node (lf 55528088969251) (lf 126454038577176) (lf 55528088969251) (lf 55528088969251)) (lf 35738221944865) (lf 1008928926708908190) (lf 8120967233))) (node (node (node (lf 303109) (lf 3457347) (lf 303109) (lf 303109)) (node (lf 11611234469) (lf 125358687682646) (lf 11611234469) (lf 11611234469)) (lf 1695823) (lf 132506789404841)) (node (node (lf 117110136348821) (lf 3219847) (lf 117110136348821) (lf 117110136348821)) (lf 828761849185206420) (lf 52232775720983) (lf 1957999)) (node (node (lf 6241624093) (lf 14362402902) (lf 6241624093) (lf 6241624093)) (lf 94905178124558541550600218) (lf 51133398294605) (lf 1121531562716496056)) (node (node (lf 6641602578041397330052) (lf 136350717116456) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 15369543875) (lf 1013431976446263456) (lf 3227913))) (node (node (node (lf 9740061023700435124228) (lf 3408215) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11879702699) (lf 128657893703776) (lf 11879702699) (lf 11879702699)) (lf 16040845519) (lf 61030211084331)) (node (node (lf 118209782161559) (lf 11274616837) (lf 118209782161559) (lf 118209782161559)) (lf 105015642742935) (lf 53332287348821) (lf 132507192058031)) (node (node (lf 10805829787) (lf 16912539772) (lf 10805829787) (lf 10805829787)) (lf 35738221977645) (lf 123709890928845) (lf 16846250203)) (node (node (lf 127005338443943) (lf 12080627764) (lf 127005338443943) (lf 127005338443943)) (lf 127008023109831) (lf 15504007363) (lf 3473689))) (node (node (node (lf 1695879) (lf 3424613) (lf 1695879) (lf 1695879)) (node (lf 132503030833321) (lf 131957099724906) (lf 132503030833321) (lf 132503030833321)) (lf 5839151171) (lf 62129722712165)) (node (node (lf 84628054252200188107194376) (lf 15033171973) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 66524279136297) (lf 123709622509721) (lf 1007715)) (node (node (lf 123705863954585) (lf 16643981329) (lf 123705863954585) (lf 123705863954585)) (lf 35738356211759) (lf 53332690001999) (lf 8523849849)) (node (node (lf 97318121824421) (lf 119859250413626) (lf 97318121824421) (lf 97318121824421)) (lf 972891882010476680) (lf 1892455) (lf 3375401)))) (node (node (node (node (lf 1335429) (lf 3473719) (lf 1335429) (lf 1335429)) (node (lf 129205167022243) (lf 117661971955796) (lf 129205167022243) (lf 129205167022243)) (lf 7315497029) (lf 57731273498665)) (node (node (lf 29138736029715) (lf 3424627) (lf 29138736029715) (lf 29138736029715)) (lf 6863008549520194945170) (lf 12544200349672429731860) (lf 132507057823949)) (node (node (lf 10404224882845128286226) (lf 11275395112) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614280857) (lf 104576584816600607743361050) (lf 16712130743)) (node (node (lf 55528894308389) (lf 138548666662936) (lf 55528894308389) (lf 55528894308389)) (lf 97322144410151951708749891) (lf 6510338141) (lf 3195139))) (node (node (node (lf 1351813) (lf 3260747) (lf 1351813) (lf 1351813)) (node (lf 12685025453) (lf 136353804124246) (lf 12685025453) (lf 12685025453)) (lf 6375989319) (lf 136905372803301)) (node (node (lf 1237015) (lf 3506557) (lf 1237015) (lf 1237015)) (lf 34638441930775) (lf 12617996333166656897046) (lf 69826572574823)) (node (node (lf 12684861595) (lf 15033491552) (lf 12684861595) (lf 12684861595)) (lf 9224227824150620029098) (lf 53332555767837) (lf 8389615723)) (node (node (lf 1368103) (lf 102266661453876) (lf 1368103) (lf 1368103)) (lf 8412670172895966150788) (lf 7181475939) (lf 3326221))) (node (node (node (lf 368645) (lf 3539287) (lf 368645) (lf 368645)) (node (lf 12819226795) (lf 15033417824) (lf 12819226795) (lf 12819226795)) (lf 15101206735) (lf 61030076604459)) (node (node (lf 118209782210711) (lf 12214255621) (lf 118209782210711) (lf 118209782210711)) (lf 9076626847213796245654) (lf 53332287348761) (lf 1974385)) (node (node (lf 10671579287) (lf 10201735192) (lf 10671579287) (lf 10671579287)) (lf 139100906021045) (lf 139103322218653) (lf 8389501021)) (node (node (lf 127005875298467) (lf 117659958689846) (lf 127005875298467) (lf 127005875298467)) (lf 15637995717) (lf 1876069) (lf 3195163))) (node (node (node (lf 927837191354318982) (lf 3359079) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3691421747) (lf 136355548954736) (lf 3691421747) (lf 3691421747)) (lf 14698586323) (lf 59930565189677)) (node (node (lf 119309428007063) (lf 15435874309) (lf 119309428007063) (lf 119309428007063)) (lf 66524816023605) (lf 15101272277) (lf 811059)) (node (node (lf 1008894837687255184) (lf 1032209) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 34638576148511) (lf 52232909938719) (lf 8523817073)) (node (node (lf 101716705222821) (lf 128655343566906) (lf 101716705222821) (lf 101716705222821)) (lf 1044953874766004360) (lf 13208364209916567371846) (lf 3162411)))) (node (node (node (node (lf 1597575) (lf 3391803) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 126458065109076) (lf 1417261) (lf 1417261)) (lf 15906480331) (lf 62129454227497)) (node (node (lf 46732801155093) (lf 3252619) (lf 46732801155093) (lf 46732801155093)) (lf 11363464596172608782356) (lf 121510599237829) (lf 139104127590605)) (node (node (lf 120409073901723) (lf 12214919222) (lf 120409073901723) (lf 120409073901723)) (lf 1531963) (lf 9224371956933029675210) (lf 2039929)) (node (node (lf 99517145063587) (lf 11274813480) (lf 99517145063587) (lf 99517145063587)) (lf 13624729795) (lf 123710025212113) (lf 3285391))) (node (node (node (lf 319495) (lf 3211601) (lf 319495) (lf 319495)) (node (lf 15906349229) (lf 126458467762266) (lf 15906349229) (lf 15906349229)) (lf 14027448523) (lf 136904835899561)) (node (node (lf 47832446984211) (lf 3441023) (lf 47832446984211) (lf 47832446984211)) (lf 11437233557518980268054) (lf 122609976533143) (lf 61030076833839)) (node (node (lf 14832378013) (lf 15436144742) (lf 14832378013) (lf 14832378013)) (lf 9224227823600260169882) (lf 123709890977997) (lf 8523833435)) (node (node (lf 56628540137507) (lf 119858847760436) (lf 56628540137507) (lf 56628540137507)) (lf 56630687948871) (lf 6913024035) (lf 3260687))) (node (node (node (lf 1679517) (lf 3490139) (lf 1679517) (lf 1679517)) (node (lf 16040583343) (lf 136354743648356) (lf 16040583343) (lf 16040583343)) (lf 132506252353741) (lf 109412288176132714901618730)) (node (node (lf 7896026205551422750854) (lf 524293) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 35737953558581) (lf 66526426865689) (lf 132507057856721)) (node (node (lf 14966579351) (lf 12215001142) (lf 14966579351) (lf 14966579351)) (lf 139100905971869) (lf 8265136760400524181660) (lf 139104127525053)) (node (node (lf 8486322024707362447494) (lf 128655075131446) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 14564253833) (lf 13134568226422340206628) (lf 3522847))) (node (node (node (lf 1319057) (lf 3506535) (lf 1319057) (lf 1319057)) (node (lf 3959873587) (lf 16644030584) (lf 3959873587) (lf 3959873587)) (lf 14430134467) (lf 110016824881924623630434348)) (node (node (lf 119309428007061) (lf 16107044869) (lf 119309428007061) (lf 119309428007061)) (lf 35737953443865) (lf 14564368537) (lf 2023651)) (node (node (lf 3422871587) (lf 100065759117336) (lf 3422871587) (lf 3422871587)) (lf 105015911309487) (lf 105785658228184424664121374) (lf 8523751489)) (node (node (lf 8560081976655523119240) (lf 12483280954) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 58829979639883) (lf 13208364209366475784230) (lf 3457325)))) (node (node (node (node (lf 873787397950718084) (lf 3178813) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 7315234853) (lf 138552693194836) (lf 7315234853) (lf 7315234853)) (lf 14832738501) (lf 15638257893)) (node (node (lf 117108257235091) (lf 3473785) (lf 117108257235091) (lf 117108257235091)) (lf 103915996995733) (lf 972894631594852500) (lf 8855504637150434525356)) (node (node (lf 981886983952629915) (lf 1105984) (lf 981886983952629915) (lf 981886983952629915)) (lf 32439015923739) (lf 9224362949183415074970) (lf 136904835801273)) (node (node (lf 99517413531813) (lf 123156577386536) (lf 99517413531813) (lf 99517413531813)) (lf 1613893) (lf 1013431976714764496) (lf 3547567))) (node (node (node (lf 1368199) (lf 3473749) (lf 1368199) (lf 1368199)) (node (lf 3154468903) (lf 138553095848026) (lf 3154468903) (lf 3154468903)) (lf 14966972619) (lf 16175145129)) (node (node (lf 100615582834835) (lf 1187845) (lf 100615582834835) (lf 100615582834835)) (lf 105015777091751) (lf 9076770979996205891734) (lf 132507192090855)) (node (node (lf 1302559) (lf 16107233392) (lf 1302559) (lf 1302559)) (lf 35738222026781) (lf 139103053766869) (lf 8255135803)) (node (node (lf 96218610196643) (lf 128654940913716) (lf 96218610196643) (lf 96218610196643)) (lf 14430101703) (lf 15772459235) (lf 3227927))) (node (node (node (lf 1302673) (lf 3408225) (lf 1302673) (lf 1302673)) (node (lf 62126769446953) (lf 131956831289446) (lf 62126769446953) (lf 62126769446953)) (lf 6107603027) (lf 9224444023324234301610)) (node (node (lf 48932092846103) (lf 14362001413) (lf 48932092846103) (lf 48932092846103)) (lf 35737953558569) (lf 136903762043093) (lf 8892402629997261095088)) (node (node (lf 35736342749209) (lf 15033573472) (lf 35736342749209) (lf 35736342749209)) (lf 1564735) (lf 1826911) (lf 1139548160517701820)) (node (node (lf 89462576903014139050622984) (lf 12214845494) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 15638143173) (lf 1062977070778040484) (lf 3162407))) (node (node (node (lf 1812127763) (lf 3441003) (lf 1812127763) (lf 1812127763)) (lf 12550840499) (lf 8043744303020015894674) (lf 132507057873101)) (node (node (lf 7969714099905612644488) (lf 16912449541) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107974313) (lf 136904298930329) (lf 2056403)) (node (node (lf 12013854883) (lf 117657945423896) (lf 12013854883) (lf 12013854883)) (lf 35738356260913) (lf 123710025162959) (lf 8389533761)) (node (node (lf 1400875) (lf 15033172032) (lf 1400875) (lf 1400875)) (lf 12175328519691929477186) (lf 9076870068535266394310) (lf 3391797))))) (node (node (node (node (node (lf 548869) (lf 3359031) (lf 548869) (lf 548869)) (node (lf 10994736874783114616866) (lf 16643981376) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1679437) (lf 1908841)) (node (node (lf 14161240211) (lf 3482023) (lf 14161240211) (lf 14161240211)) (lf 12282388627) (lf 51133264076821) (lf 139104127639757)) (node (node (lf 50031738724379) (lf 10200743943) (lf 50031738724379) (lf 50031738724379)) (lf 136901614297241) (lf 104576584825608357357961290) (lf 1126035161941164210)) (node (node (lf 55528894275619) (lf 128653061865496) (lf 55528894275619) (lf 55528894275619)) (lf 4362575905) (lf 1008928926440472734) (lf 7584096321))) (node (node (node (lf 565253) (lf 3490115) (lf 565253) (lf 565253)) (node (lf 12684992683) (lf 126458199326806) (lf 12684992683) (lf 12684992683)) (lf 5436465227) (lf 16712016103)) (node (node (lf 6641530511650192507012) (lf 3416479) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 846776247694688404) (lf 48934106488855) (lf 62129856929895)) (node (node (lf 85837127663781805736280084) (lf 14630469639) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 94905178124557991190806554) (lf 68725718605909) (lf 136904768684216)) (node (node (lf 8412490009117514285188) (lf 138549740404776) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14295867589) (lf 1013430876934635680) (lf 3178765))) (node (node (node (lf 11342651529) (lf 3424599) (lf 11342651529) (lf 11342651529)) (node (lf 11879702695) (lf 131956428636256) (lf 11879702695) (lf 11879702695)) (lf 8781650092566125297862) (lf 59930565173323)) (node (node (lf 100615985488019) (lf 11275378728) (lf 100615985488019) (lf 100615985488019)) (lf 7010591510958326464662) (lf 66526426882133) (lf 1080995317913796814)) (node (node (lf 10805829783) (lf 1032199) (lf 10805829783) (lf 10805829783)) (lf 35738221977629) (lf 139103322218709) (lf 16846250171)) (node (node (lf 127005875314855) (lf 102266795671606) (lf 127005875314855) (lf 127005875314855)) (lf 8486466157489704943750) (lf 15504007331) (lf 3490073))) (node (node (node (lf 1433759) (lf 3457381) (lf 1433759) (lf 1433759)) (node (lf 797232803100295312) (lf 136355146301546) (lf 797232803100295312) (lf 797232803100295312)) (lf 6107586627) (lf 68727060930667)) (node (node (lf 88520954929301) (lf 15033475168) (lf 88520954929301) (lf 88520954929301)) (lf 66524279136281) (lf 16711885015) (lf 1007699)) (node (node (lf 123705863938201) (lf 16644186232) (lf 123705863938201) (lf 123705863938201)) (lf 35738356211743) (lf 69825498701911) (lf 8523849841)) (node (node (lf 128104447402149) (lf 123157785346106) (lf 128104447402149) (lf 128104447402149)) (lf 1044949476048404616) (lf 57731273482279) (lf 3408169)))) (node (node (node (node (lf 1597573) (lf 3506487) (lf 1597573) (lf 1597573)) (node (lf 837765199746654370) (lf 119860995244116) (lf 837765199746654370) (lf 837765199746654370)) (lf 7315628109) (lf 66528037642343)) (node (node (lf 46732801122323) (lf 3473779) (lf 46732801122323) (lf 46732801122323)) (lf 1482805) (lf 12544182333624451366932) (lf 132507057823917)) (node (node (lf 10404368998033204142098) (lf 12080021511) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614182553) (lf 104576584825607806998102042) (lf 16577781975)) (node (node (lf 55528894341157) (lf 10201579544) (lf 55528894341157) (lf 55528894341157)) (lf 13356277955) (lf 6510338081) (lf 3219847))) (node (node (node (lf 1613957) (lf 3342667) (lf 1613957) (lf 1613957)) (node (lf 15906250925) (lf 138552827412566) (lf 15906250925) (lf 15906250925)) (lf 7449731143) (lf 16175145189)) (node (node (lf 47830433718291) (lf 3359103) (lf 47830433718291) (lf 47830433718291)) (lf 30239992635415) (lf 12617969311018801217558) (lf 62129856897103)) (node (node (lf 14832345243) (lf 15301640199) (lf 14832345243) (lf 14832345243)) (lf 9224227824150620029082) (lf 68725718556749) (lf 8389615707)) (node (node (lf 56627600613411) (lf 12080119860) (lf 56627600613411) (lf 56627600613411)) (lf 1630279) (lf 6778806339) (lf 3162383))) (node (node (node (lf 630789) (lf 3359067) (lf 630789) (lf 630789)) (node (lf 16040452267) (lf 126459138850916) (lf 16040452267) (lf 16040452267)) (lf 16174948559) (lf 58830516477995)) (node (node (lf 6715326495144419672198) (lf 12214902838) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 9076653869361651826838) (lf 66526426882073) (lf 111225344864161882050265136)) (node (node (lf 12819095707) (lf 11274616849) (lf 12819095707) (lf 12819095707)) (lf 139100906021037) (lf 139103053717709) (lf 14020088513050138345532)) (node (node (lf 127005875364007) (lf 123157516910646) (lf 127005875364007) (lf 127005875364007)) (lf 13356277897) (lf 59930430971941) (lf 3244315))) (node (node (node (lf 139273) (lf 3408231) (lf 139273) (lf 139273)) (node (lf 3959857203) (lf 138554572243056) (lf 3959857203) (lf 3959857203)) (lf 14295916739) (lf 68727060930661)) (node (node (lf 101715631349909) (lf 15436128358) (lf 101715631349909) (lf 101715631349909)) (lf 31339638497305) (lf 136904298930389) (lf 679987)) (node (node (lf 2617548835) (lf 1187966) (lf 2617548835) (lf 2617548835)) (lf 69823216705591) (lf 69825364451407) (lf 8523817057)) (node (node (lf 97318121808009) (lf 131953878499386) (lf 97318121808009) (lf 97318121808009)) (lf 1663051) (lf 13208364209916567371814) (lf 3195179)))) (node (node (node (node (lf 1335443) (lf 3440955) (lf 1335443) (lf 1335443)) (node (lf 3288703019) (lf 128657088397396) (lf 3288703019) (lf 3288703019)) (lf 14027432133) (lf 66527500738601)) (node (node (lf 46732801187861) (lf 3375481) (lf 46732801187861) (lf 46732801187861)) (lf 11363446580124630417428) (lf 121510330671253) (lf 139104127590573)) (node (node (lf 120409073868947) (lf 12482723847) (lf 120409073868947) (lf 120409073868947)) (lf 33539064422427) (lf 8191345281055680184474) (lf 1693419987324829752)) (node (node (lf 125905424130211) (lf 116559507521576) (lf 125905424130211) (lf 125905424130211)) (lf 15235342531) (lf 123710025179345) (lf 3416479))) (node (node (node (lf 581639) (lf 3375445) (lf 581639) (lf 581639)) (node (lf 3288719403) (lf 128657491050586) (lf 3288719403) (lf 3288719403)) (lf 14966989007) (lf 15638241449)) (node (node (lf 47832447049751) (lf 57349) (lf 47832447049751) (lf 47832447049751)) (lf 11437260579666835849238) (lf 9076798002144061571270) (lf 69826438324303)) (node (node (lf 12684861589) (lf 15704342535) (lf 12684861589) (lf 12684861589)) (lf 1548349) (lf 139103322218715) (lf 8523833403)) (node (node (lf 56628540203047) (lf 123157382692916) (lf 56628540203047) (lf 56628540203047)) (lf 12027664488512300269574) (lf 7181459523) (lf 3227925))) (node (node (node (lf 1679533) (lf 3539291) (lf 1679533) (lf 1679533)) (node (lf 8781505959783715651750) (lf 138553766936676) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 16175079633) (lf 9224444023324234498250)) (node (node (lf 1253401) (lf 1089600) (lf 1253401) (lf 1253401)) (lf 31339772813353) (lf 66526963769369) (lf 132507057660081)) (node (node (lf 14966841503) (lf 12482723857) (lf 14966841503) (lf 14966841503)) (lf 851282596235411612) (lf 9298167940976811344028) (lf 139105000063196)) (node (node (lf 8486322024707295297670) (lf 131953610063926) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 14564335813) (lf 13134550210374361710628) (lf 3178785))) (node (node (node (lf 1450129) (lf 3539303) (lf 1450129) (lf 1450129)) (node (lf 3959840803) (lf 16912466044) (lf 3959840803) (lf 3959840803)) (lf 14430134419) (lf 110016824881924623227781164)) (node (node (lf 101715631349897) (lf 16107217008) (lf 101715631349897) (lf 101715631349897)) (lf 66524816023593) (lf 136903762026649) (lf 2023635)) (node (node (lf 11208532131) (lf 102264782405656) (lf 11208532131) (lf 11208532131)) (lf 105015911309471) (lf 123710025195735) (lf 8523620417)) (node (node (lf 8560118005452542083208) (lf 14227767360) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 58829979607107) (lf 131407277777063) (lf 3178801)))) (node (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 7315365933) (lf 14228111444) (lf 7315365933) (lf 7315365933)) (lf 15906480325) (lf 128108608659625)) (node (node (lf 99516339658901) (lf 3506553) (lf 99516339658901) (lf 99516339658901)) (lf 103915996881045) (lf 990909030104334484) (lf 9298240007368015970476)) (node (node (lf 1286173) (lf 14227767303) (lf 1286173) (lf 1286173)) (lf 67623924883483) (lf 9224371956382669815962) (lf 136905708339416)) (node (node (lf 125905692598437) (lf 125355600674856) (lf 125905692598437) (lf 125905692598437)) (lf 55531042021443) (lf 8302034753247350751392) (lf 3383707))) (node (node (node (lf 1630343) (lf 3490133) (lf 1630343) (lf 1630343)) (node (lf 4228243495) (lf 14630764634) (lf 4228243495) (lf 4228243495)) (lf 16040714443) (lf 16712016041)) (node (node (lf 118207768879251) (lf 1187973) (lf 118207768879251) (lf 118207768879251)) (lf 105015777091735) (lf 9076798002144061472918) (lf 132507192090831)) (node (node (lf 2080595991) (lf 16643981319) (lf 2080595991) (lf 2080595991)) (lf 33539064504365) (lf 121510733455517) (lf 16980599019)) (node (node (lf 100616656707747) (lf 131953475846196) (lf 100616656707747) (lf 100616656707747)) (lf 15503843527) (lf 15369789635) (lf 3277079))) (node (node (node (lf 1695889) (lf 3514795) (lf 1695889) (lf 1695889)) (node (lf 91882494649641645491191824) (lf 136354877866086) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 5704933443) (lf 9224435015574619766954)) (node (node (lf 84626873552489231146975240) (lf 14362386518) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 35737953558553) (lf 119311441764505) (lf 1085498367919390896)) (node (node (lf 35736342732825) (lf 15301640209) (lf 35736342732825) (lf 35736342732825)) (lf 35738356244535) (lf 53332690034775) (lf 139104060407996)) (node (node (lf 89464347826477860678582308) (lf 12482773050) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 15638143185) (lf 1044961022799544484) (lf 3211559))) (node (node (node (lf 10134659219) (lf 3457387) (lf 10134659219) (lf 10134659219)) (lf 12148170915) (lf 1744981) (lf 132507057873069)) (node (node (lf 7969822186296669536392) (lf 16912523388) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107974297) (lf 16711884953) (lf 2056371)) (node (node (lf 15235113123) (lf 119856968712216) (lf 15235113123) (lf 15235113123)) (lf 35738356260897) (lf 123710025162911) (lf 8389402689)) (node (node (lf 58827831877675) (lf 15301640256) (lf 58827831877675) (lf 58827831877675)) (lf 129207314800843) (lf 9076870068535266394278) (lf 3424565))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408183) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 102815948431523) (lf 16912449600) (lf 102815948431523) (lf 102815948431523)) (lf 7315529805) (lf 62129454243941)) (node (node (lf 7748434236364146507923) (lf 3359091) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550824099) (lf 48933972254741) (lf 139104127639725)) (node (node (lf 50031738740763) (lf 10201653272) (lf 50031738740763) (lf 50031738740763)) (lf 101716973658265) (lf 104576584825608357357961242) (lf 16712130791)) (node (node (lf 29140078370853) (lf 131951596797976) (lf 29140078370853) (lf 29140078370853)) (lf 4362477601) (lf 1004422578034032798) (lf 3162371))) (node (node (node (lf 1122437) (lf 3211591) (lf 1122437) (lf 1122437)) (node (lf 15906218155) (lf 128657222615126) (lf 15906218155) (lf 15906218155)) (lf 6375989323) (lf 136904835915945)) (node (node (lf 7822122132367603810436) (lf 3441021) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 846777897163456660) (lf 52232641470487) (lf 69826572574827)) (node (node (lf 10805813403) (lf 14630838362) (lf 10805813403) (lf 10805813403)) (lf 105016045559963) (lf 51133398294557) (lf 2056315)) (node (node (lf 8412526040113556504708) (lf 11275321384) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 15369609413) (lf 1859683) (lf 3195149))) (node (node (node (lf 6198790635083801870468) (lf 3473751) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12819243183) (lf 136354475212896) (lf 12819243183) (lf 12819243183)) (lf 62128917192783) (lf 59930565173291)) (node (node (lf 118208171532435) (lf 12080021509) (lf 118208171532435) (lf 118208171532435)) (lf 9076653869361651925158) (lf 48934106603545) (lf 1080995317913796782)) (node (node (lf 12819112095) (lf 1106046) (lf 12819112095) (lf 12819112095)) (lf 68723839311925) (lf 123709890928797) (lf 16846119099)) (node (node (lf 100617059360931) (lf 12214337590) (lf 100617059360931) (lf 100617059360931)) (lf 14027382981) (lf 15772442819) (lf 3522841))) (node (node (node (lf 1695903) (lf 3506533) (lf 1695903) (lf 1695903)) (node (lf 1080961228892078224) (lf 138554169589866) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 6107586579) (lf 68726792478821)) (node (node (lf 119307817394327) (lf 15301640197) (lf 119307817394327) (lf 119307817394327)) (lf 35737953542185) (lf 14564384921) (lf 1007667)) (node (node (lf 725166411895472272) (lf 16912449553) (lf 725166411895472272) (lf 725166411895472272)) (lf 69823350956087) (lf 52232909938767) (lf 8523849825)) (node (node (lf 128104984289447) (lf 125356808634426) (lf 128104984289447) (lf 128104984289447)) (lf 1044953874094915720) (lf 61029942616103) (lf 3457321)))) (node (node (node (node (lf 1204359) (lf 3522871) (lf 1204359) (lf 1204359)) (node (lf 1053937981860438178) (lf 123159530176596) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13758980293) (lf 62129454243881)) (node (node (lf 29139004497941) (lf 3506547) (lf 29139004497941) (lf 29139004497941)) (lf 93089501971846011145191444) (lf 12544200348022960848916) (lf 139104396091597)) (node (node (lf 120409073885339) (lf 12080701492) (lf 120409073885339) (lf 120409073885339)) (lf 833265998702641304) (lf 122610379350171) (lf 16577781943)) (node (node (lf 88255274378863047984037892) (lf 98967321215016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13624713411) (lf 106389051217826615441096736) (lf 3227907))) (node (node (node (lf 73735) (lf 3359055) (lf 73735) (lf 73735)) (node (lf 12684992677) (lf 14362329174) (lf 12684992677) (lf 12684992677)) (lf 7449862223) (lf 132506789388457)) (node (node (lf 47830836387863) (lf 3383707) (lf 47830836387863) (lf 47830836387863)) (lf 11437260579666835947558) (lf 12617996333166656798742) (lf 69826438324327)) (node (node (lf 10805813397) (lf 15301927012) (lf 10805813397) (lf 10805813397)) (lf 9224227824150619963546) (lf 105181121531399715726917660) (lf 8389615675)) (node (node (lf 56628003282983) (lf 116560312827956) (lf 56628003282983) (lf 56628003282983)) (lf 56630151012419) (lf 6778806307) (lf 3211535))) (node (node (node (lf 9887797121271134814212) (lf 3391835) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12819226791) (lf 128658162139236) (lf 12819226791) (lf 12819226791)) (lf 132506252353743) (lf 109412288176133265261609034)) (node (node (lf 7895918115861830975622) (lf 12482723845) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 9076653868811560468630) (lf 66526963769429) (lf 132507192107217)) (node (node (lf 14966579355) (lf 12080021521) (lf 14966579355) (lf 14966579355)) (lf 139100906021021) (lf 139103053717661) (lf 139105067180253)) (node (node (lf 6715398561535624495238) (lf 125356540198966) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 14564335815) (lf 57731139018789) (lf 3277083))) (node (node (node (lf 401425) (lf 3424615) (lf 401425) (lf 401425)) (node (lf 3557187619) (lf 16107159664) (lf 3557187619) (lf 3557187619)) (lf 14295916691) (lf 68726792429645)) (node (node (lf 119307817394325) (lf 15704342533) (lf 119307817394325) (lf 119307817394325)) (lf 66524279119913) (lf 123709622493337) (lf 1666398938913718322)) (node (node (lf 2885984291) (lf 92369177608216) (lf 2885984291) (lf 2885984291)) (lf 69823216705583) (lf 69825364451359) (lf 8523817025)) (node (node (lf 101716705222793) (lf 136351925076026) (lf 101716705222793) (lf 101716705222793)) (lf 50032947060803) (lf 13208337187768711561254) (lf 3244331)))) (node (node (node (node (lf 1597587) (lf 3506491) (lf 1597587) (lf 1597587)) (node (lf 3020251173) (lf 131955623329876) (lf 3020251173) (lf 3020251173)) (lf 14832771277) (lf 132506789404901)) (node (node (lf 83417800140907063963435012) (lf 3408249) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11363464594523139899412) (lf 990910679573217476) (lf 9298240007368016167116)) (node (node (lf 837756402579759250) (lf 12483354682) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638576115755) (lf 9224371956933029675162) (lf 136905775456441)) (node (node (lf 125905692565667) (lf 117659019165736) (lf 125905692565667) (lf 125905692565667)) (lf 14161633475) (lf 123709890961617) (lf 3482023))) (node (node (node (lf 1122439) (lf 3391829) (lf 1122439) (lf 1122439)) (node (lf 3288719399) (lf 131956025983066) (lf 3288719399) (lf 3288719399)) (lf 16040730831) (lf 16712081641)) (node (node (lf 84023517438318590189256710) (lf 1105925) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 105015777091763) (lf 8191327264458147414166) (lf 69826438324271)) (node (node (lf 14832345237) (lf 15704580202) (lf 14832345237) (lf 14832345237)) (lf 35738222026805) (lf 123709890977949) (lf 8255266907)) (node (node (lf 88859811084653856798556166) (lf 125356405981236) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14430036163) (lf 7181459491) (lf 3162391))) (node (node (node (lf 918828892453732484) (lf 3342685) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1450033) (lf 15301853284) (lf 1450033) (lf 1450033)) (lf 1728595) (lf 9224444023324234498218)) (node (node (lf 31338296188951) (lf 14227767301) (lf 31338296188951) (lf 31338296188951)) (lf 31339772813337) (lf 123709622509781) (lf 1085498367919587536)) (node (node (lf 8191210140627843104918) (lf 524305) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1135011022429847708) (lf 9298154428528259072156) (lf 139105000063164)) (node (node (lf 1384489) (lf 136351656640566) (lf 1384489) (lf 1384489)) (lf 15638077637) (lf 13134568224772871192612) (lf 3178789))) (node (node (node (lf 1712273) (lf 3359083) (lf 1712273) (lf 1712273)) (lf 3959840787) (lf 14698569923) (lf 132507057873125)) (node (node (lf 119309428072601) (lf 16643981317) (lf 119309428072601) (lf 119309428072601)) (lf 66524816023577) (lf 16711950553) (lf 2023603)) (node (node (lf 11476967587) (lf 10201071640) (lf 11476967587) (lf 11476967587)) (lf 105015844126878) (lf 123710025195727) (lf 8389599345)) (node (node (lf 8560118009301034123400) (lf 14362001472) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 12175328513094859710530) (lf 131407143526599) (lf 3211569)))) (node (node (node (node (lf 73733) (lf 3408193) (lf 73733) (lf 73733)) (node (lf 90673421238059478307651620) (lf 119861129461846) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 15906611405) (lf 136905372803303)) (node (node (lf 117108525703317) (lf 3539321) (lf 117108525703317) (lf 117108525703317)) (lf 846777897163571364) (lf 990910679573102740) (lf 9298226494919463764140)) (node (node (lf 4093878293) (lf 14228185172) (lf 4093878293) (lf 4093878293)) (lf 94905178124558541550665770) (lf 1810525) (lf 136905708339384)) (node (node (lf 125906229469349) (lf 126455112319016) (lf 125906229469349) (lf 125906229469349)) (lf 55531042086981) (lf 1013431976714764448) (lf 3178761))) (node (node (node (lf 1122313) (lf 3539285) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 125359358771296) (lf 7449468967) (lf 7449468967)) (lf 14966972615) (lf 1925227)) (node (node (lf 100615985504407) (lf 10200743941) (lf 100615985504407) (lf 100615985504407)) (lf 101717107859607) (lf 9076798001593970114710) (lf 132507192090799)) (node (node (lf 4228112407) (lf 16644104312) (lf 4228112407) (lf 4228112407)) (lf 33539064504349) (lf 139103053766861) (lf 16980599003)) (node (node (lf 127004935774371) (lf 136351522422836) (lf 127004935774371) (lf 127004935774371)) (lf 15503909063) (lf 15369789603) (lf 3375385))) (node (node (node (lf 1302663) (lf 3375461) (lf 1302663) (lf 1302663)) (node (lf 132503030849709) (lf 138553901154406) (lf 132503030849709) (lf 132503030849709)) (lf 5704933395) (lf 9224444022773874507946)) (node (node (lf 84628054252200188107210772) (lf 14630469637) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 66524816023607) (lf 15101272279) (lf 1085498367650955440)) (node (node (lf 53330676293657) (lf 16107044881) (lf 53330676293657) (lf 53330676293657)) (lf 35738356244511) (lf 53332690034767) (lf 8523735103)) (node (node (lf 89464347826474012186542088) (lf 116560715481146) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 14564335753) (lf 1062975421309026468) (lf 3227943))) (node (node (node (lf 10403094675) (lf 3342701) (lf 10403094675) (lf 10403094675)) (lf 12148170899) (lf 48933972369477) (lf 139104127639781)) (node (node (lf 7969822190145161576584) (lf 1032197) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614297269) (lf 1794139) (lf 1859795)) (node (node (lf 8338730055520019054755) (lf 123155503644696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738356162593) (lf 1008928926708973774) (lf 8121098337)) (node (node (lf 58827831894059) (lf 15435874368) (lf 58827831894059) (lf 58827831894059)) (lf 129207314768067) (lf 8781695141208057757862) (lf 3473717))))))
set_option maxRecDepth 524288 in
private def p2177443 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1814147c4e50e3906e63088ae311d505860ec81ab01b2035c09e80ab0046008400f828f0162232c0b088f715da231c0dc81e10fca1e543fd88d3070a0a6218ecaed0d52231a0dcc8cb0356012445c8003000222d411b837f063a06e41c180590f5e1e343e5844782161cec086437f8356232c1bf823715da231c02488b90006000445a831d03720e0c02c87af0f1a1f2c085826d0abe2bec18f83fb8f3a20421c1caed118e1c2c21188d307060c64467826d0b1a2bec37186e50f3a210443587e086330a0418c82ce863b012400087dd0f1a1f2c085810d0e7617920b0c0d901ae008c00f816106390c6645d88b706ea0dcc0354161846e0a3c05880d901ae04f445c88b515e604f418c838715e208dc09e804d0096012445c8005000220bc420886b15fa04343e487cb0f9e1e243c687930faa1fd43dc87dd1056058412e8ad90d5a0fec2234319846e000c45a81b915d61f6a147c1d90356036406b813d01560124011801f000222d418c88cb01721edc3dc87890f1a1f2c085810d0e760a3c47b8aed118e1aa43fd87950fca17940f046a984da179e0118021052917960d5858d95da231c136855f15f61e742c6837f86fe234a2c6c811063e157e1c188d2894f0efc3f5428f8046007c14781af0efe0c760f086a90fcd0a3e46d81ab051e23aa18dc295118d0c6605580d701b206ac0d888eb051e236a18ac67f0e7a1d5a147c70d004a008c0108adf077e225c3f5879511ae20dc430848d0dd2175457741d98356035c09e80ab0046008411d8ad706320c6c18a831d03b2157c0d888cb15ba18142f285e70c2223dc3858aed118e0a3c3fc879d110e22b42c688db15ce129c3774b0189e21c722c6c58d11fd2b76465813d15ae0c5418d80d901ae02ac56e4af98eda23fa57ac76f11fd1f861d984a9085e17aa2afc1d9027a08ec56b831d062a0c6c18c81ab01b2035c05580491172008c0108003000222d4475855f119606e438787dd0fbe1f843c687910f261f2c3d887bd021a016405c856708c22b743028af911ee2bb4463828f0ff21e74420888715e92be6302861511ce16e42fe86010d460eb447f8af789521d84422889911652b760118021003e07843f287e70f2a1e5c3fd889b15f1157e47581ab01b2035c05580b111b6157c5718adc8b1b1d842c6871d09c2238a571c6050e1a185447385b90fe30efc300455f91b623ac011801f03c21f9c3cb889b15bd076609e823b15ae0c7418a831b0356036406b80ab0096012445c8003000222d40ec87f1021a157c4658ae311b6118457b8afb0f3a21044438afd00b21ebc3c687ed040a2bfe2d886ee95fb11842b383b309512bee01180210ff2225457cc28f118e2bb438a88f695ef1184465823b035622e40118021000622d447581b90e1e1f6c3ef87890f221ec402c85670efe23dc57688c7051e1fe43ce8841110e189457ac4a9075a18042d386ee95c7232c11d81ab0156012c45c80230042000c00088b509421c4405c87b70f721eec3de87890f1a1e443c987ed0f621f841028059037216c4358877f11ee2bb4463828f0ff220043ce879910d620f42728ae3075a17aa571c02500421fac25d88d708ae12322afc049027a000411d8ad706360c5418e87f1021a0c640d580ab117222d405881b115c623dc2af8af380b22bac3d647eb88d2136425d455f8476012c001855f040a1fac575c7890efd157e05881b103b206ac06c80d70156157a354c79711361c522afc8db11d61c341df855f0d522bac578c79d112a1c52577c8e70b72186c3004aeb915a2b9e3b088fe8d531a8c35486030c4223ca2afc55b0abe12f426f88e295c7236c56d88ea95c31c3457347f183b208ec0d580ab009622e400188b50f921f2c3e787890f1a1e4c3d787b90fba1fc402c820515c2231c57588cb15c62bb613c870b05fe0b2a575c0b10362236c4758ae315d31c344698ae782be096c47188f309c22b9630f871c95c723dc3bfc7f50faa012c02488b9070e05843bf825c95c306ac06c80d70156008c010828f0ff21fec3ce879510d6225c56c80b10362236c4758adf8e2a2b7647b8adb8e1a0efc31284e50c021bfc25d4ad98006000445a80b903720ecc2d886b10bd52b5e02580490006000408582030f9e2b5644087f095a709ac16a81b1052a17bc3fc8ad1915e21aa567c6f70dea126424d82a102722b3620d8056959716a42e94abb88222aea564c46909b612e2563c23504052b162ee85db083a1a3402b4abf88822afa561c5ab0cc61942560c1bf0c4e180243bc8af10ed2afe129806a8ca716ac3294abd844e015a55dc4130ea92ae605a80b315692ade4058871910a21c255ac1b3036a2a1e54380069567045428b4ab18f2e2192557c0b105612ab61688aab83620aba552caa510812aa63ca87fb05252a9e2e08704954b1e7441a4aa38c0a1c72548c007031a2a42550c53f00ad2a7e1a78a8c953b195c32f82330826015a54dc7af0f4f013c3c687a695331a942f647878f0e001a54bc5c707fe197254ac0951527001c548c04f0f0e22843d24a8f915e2012546c6870d0a015a545c7010dee29fa544c3bf09692a1e02c878b11461eba542c7af00b12a0e44388af11292a0606184ba94ff071430044478766158c223843094fb0bac4e34a7b938e29e617a899094ef0b644e382eb13510b6616c82df1359) (q (ReplayFast.packedGroup 6 0x1c72354c0ab0006236c384881111d6036c260813d02c21f2c3c687b9116a000405c86ad0d51204626083bf11fe12ec399847111bd1aa63848a8b11861b9c0d882af100a1e743f18b048007000c1c2c38511ed06e6012802303710bce1d485d885db1a3c57e4003800623fa024c2d10e160bcc024400381ae000c05888cb055a0bb435488d28fdb16a42f547918b5217ba354c2d10e160bcc461871f0c722ba22c7caf111ad10962d486ab0c0e17b2176c8ff05da234a1fbc1c50bf90e263858aed05fe06ac579871e85db040c3b4877511f6238c17688cf15de231c19b800485db0a042f283350696001446342ad8162232c26084cd01b623dc12dc70b004a008c00f87210e3a0c0c30286370c4a18c446188d311e623ac473825b0b5207842ea810b90c21f92026c3bf0bf5000e1c2800280970b4417680499056230a002c0230042007c071829916061f02001c6ad11ee012409e8001116a0ab415480b90f721e343e5810d02161eec3c887b11052236c06b80250042000c02582d10712138426d88e311ae148422d8491106a20dc3ce8795109a22b442d88ff009a22e400288b50ac214142c7842500b20fdc35b876087131c443904235849e01aa025c711004a008400f80e30f821e543fd88370d52231c43584e109b6238c46b85210921000e024813d000222d415682a901721ee43c687cb021a042c3dd87910f621fb406b80db098223dc46d8711009622e400188b511a621ac46386a904da0cdc3fc87fb0f3a1e5440888ad103e0c7c1c4823500b2081447f856d0d6a1d82156c2ad11a50d2640d8348960b1c74579c023003e181431e8af2960722943fd4861914a218257ec69100ad1f1642e87c4855b236c1568afb91b623fc2608afb0ede23da57dc70915f31c743b9863711e52bd635785f295b70e9424b4ac983562b6c5644ae98ee623ca564c8eb0c7a111e0d888c2855b232c16e80d70156008400f80e30f7e1f043ce8795100a20dc22382ad15ea0d6c4658103004a008447f876f055e23dc13486ed04d609cc384848d118e233c46b874106960cc4564824b02aa0de2223c7bf0f3a20141568af5020623fc1b382af04d209ac13988c7119e0d2c57442ad855a111a57ac8fb0ed223fa223c8ff0ede23dc384831b09c20e1e3ba88e286371f0c3cb87e70f821e543fd802300421c8438e837f11860c2418d437f8c0a008c00f81b103c223ac12d861f11e5035e06b88d282c30124000844681b32bd447b40d782be238c1bf80b11196058406c80d70206008c0108af511ee0e1c47d8aef118e2be41a3829895f31c2c011801f0ff620043ca87990fca20f457888d709da1c8438e83030c0a2bce0ef88c295e300940108ae6870f008c010838715de231c14a829904d209b419a88cf0bcb1d0445d801d0bc92bbe38582ff09ee1c82575c4970df61d52574c74106590e1e3858025004220043cc883d070e230c181872109da235c573c45909190e1e3fd87950fca008c00f838703b52b8e3cb87e695c31bbc3fc88af110d2b7e47f87270e521ccc47d88df08e214d42ba851695471a5402b46ad91a60e0647f813d0092000445a836106ce042c05c87cb11461ee21bfc38111b60e1447b816101b2035c09e80ab0092000445a837f119602e43dc878d0f96042c35688c3063a1c240118021003e138443588c704da0a543fd87950fca2a8c0ef486b85fe1c82356c8d306061c240af88e309c21c821bfc6ad11860dfc475886b055e1bb44698709004a008c010801f02be2b8447181db09c21f943ca8837091a235c2348add877e12ea435c023003e20143ce87e315d2076a1bfc70906fe1c2401280230042007c0ef87e30fca1e743ca880510d620dc15786eb0dda17bc24683ad11ae136c23484ba8d5b2af446387090d5a23ac3138ad986121c7a55ec023004209ac14a82af0f5f2a3c3fc46ad8d5a0c723c9c63d0f5d1ab638480250046138447f8abd0dd609ac46387930d5a18cc31c88e711e6175435588610bda2b5e3ca886c957b1c240118021055e20143ce87f9052a231c545c63d0f251f862ad84b887030e04469416182c21f8405888cb11860e1447b88b786061c2c415482f87722a2a415c63d0e3d200e3cd88028d5b181435647f595f2238a3f0c8db02c2230c1c288f70c7a1ab23efc79910791f76432888510751f5614a87cf907a1f2642e88008d5b1ab446947b7914a20da3d7c7090e3d1e4e18487228eff2ac43ff46ad82be238c2c6c4e10abf1c2438e431d91c60c660af88d283b322bc45641b98b5217520b0c1ab01b2035c09e80ab004a008c01081d902c218140dc80b111960e1447b870b15da231c18c831d0dca1b9c14a88010f3220f424688d711a6057c2c688e2863b108c0d58aed118e1c2c0ac81031176012445c80230042007400088b5063a233c08582810f960b3c3c6835b0f5e234c47f805902be08fc471855f115a1e743fc8299066a0d1c47d87410bcb1d6419887570a96107c55e455f8ec2156c2b487730ed2237c47988fb0a6a113c2d0431d95da231c18e826d0ff21e7440888d3066e157c18f431995da231c385802500420c6446988cf02be0cdc18e826d11c61fe4400879d0f32204441e855f063e1b9424688d70b1b13b438e455f86c223fa1c2c8ff0ede234a1c1c8930fbd06e60b088db035606e447b870906ff) (ReplayFast.packedGroup 6 0x62c57884d4957b005c00c8abc872f145c28c839708052bce2d485ab14b1042e08581de8f5b22843d64af18efe0a42576c38f08052ba6014813505d90176377805d09512b9e014802d09392b9613682909073226441c48639132218a473c4d911cd2b7e2d886af1175203e410880e95af16ec2ec48e78e1a239a567c4a90bd62b264388846957b0a2c3824ab98e0e2b92550c07700e6168a41ec4010cb91f2641e87c905252a6e44b87149517198c4b04a8381620b74420836701e60ac24b4c015003211ea4b0c5ab0ba523be1588ab9055d1ec63d8805891d7185c2ec48e788d22a223fac5a90fe9238e13d832c91bf1a942d885ea900b09ac14845918206141a2c2c5850e0913560c58aca87030e04402405b80b616444ad84d512c225b43b6896511b71c2431b828e89ab164426a48d781260a5245dc1b10bd916464b6805b0b2217244b2870911761c72465c1b10dde17b456b88889013226440448bb92b21dcc45d48c7916621be44c886e8f33189438e44878ff2217c14a84870ba917263cc896c81e7212442e880c81d703cc07580868b0b005400b85c880bb210c452888880b7017402d896d0b0a161c29a89690ed22562435c70b10d5210605884aa8f3b20d4058879d108212aa45ac8b50525230e19a8290917718dc4b048b988b2122245ac1610ff122b623c811690cb1c1c38f485b88b2122a422c60910771bbc5418714906f072c300482b8e7e14d43ac48298806147240fc6af0bd5206e13982b090231abc2f647fb81620d7415847f5836217ba3f4c5ab0cd20e7c2e847bf900a22bc3df44d589aa256a3f3c73f0ea91f963a0832a8f17228c3c547cb953601623e1c26b05611e960498ae68f370bac136833705211e663b789588f2f1e94027479588b21e26049848a8f0f1e243c3478d81260a4a3adc1fd0402141c282810502120fd41f88a928dcf0e3c20783aa8d5b11ac28b46a98eb21d5c2a782ec8787106420a85d883931b0c0e485fc81c70f0c071468b883e015c2a5869e8bcb106c1d5458f8d861b7a26ac77112d9128e2a08aa0892310f421986de888f13e42d14385870a1fea1c4c6210bf90e1e13086de863b1b8412486d6837706ec0fa431b837a0b2a071c6c10bf503661178056803b000445f88f701c61c9c06c82d1088e1bdc38588cb11fe1cd43948731119e23ec477801d118e0b4c469401d91760074185834b0eb21d5c150813715190aae185872083730c2c38f40e391ee036416881b9063a1c2c46582ab01c6231c16a863d1185038e47f870711d61c2446d8001117e13f401280210636235c22c8387091a20ec3cb886501c50e1e251863701c623cc42f86ab0f3a22b43b0431d800222fc27e82d10e4106e61688001063222fa071c6050c62189407140d991ee03644638001117e008c010838711b60c74248870b0e0e232c475826b052a1ffc40087970f32219441e83890e4a18140dc863111cd124600088bf01b2231c1c388db063a111e27e8720863b008c0108305061a232c46988c304d60a543fd88010f2a1e643f2883d063a0e2438e870711d623fc0d8836715790e2626084f50b1d0e1e00088bf09d21c243908709000222fc27480d9118e008c0108305061a232c46988c304d60a543fd87950fca1c7418ec023003e181418e4385914a1f921c0c8af10bd0dfe44c884481b30364469431989fa1c920b0c8af1081036618c80d911fe000445f830b06fe1dd447184fb0e420c6c46b8af110761e5c432816115d10dfe39284fb070e23fa06cc001117e130418587210e4a1c2c38388cb11d618f422380d8863b0dfc0ef431b8dee22ec00e80a1159e0a8411782a28633236c3848001117e0ab618584e90e41036630286310c4a036457941618c0a187c31580e381c623aa06cc8eb01b2239a071c1b911cd035e0cf862f0bb5012e34883510ead012624a82a4800300041c24005877e0fa2000c0d70156058405888cb0e16000400288c70096232c00288c70dce008c010801f052a0c6c3fd88010f2a1e643e0883d01c62bc446b84ed063900160028021003e2bbc47180490f2e1f0c15640498fce0e22000c1610162232c00080058092234a000c0d70156058405888cb00020c6c4698023004200140af88e309da235c57788c715e220ec41e87970f3221944008299052a0cd41a3833704d21bac47d88cf0e8222ec0128023003a17943ab8759025a198420f80570bae1a544734005804a008400f80e30f7e1f043e1879d0f2a1e5c42688370fce0e24463800506320cd419b88fb119e1d043ac851f0922235c276853b11c6237c230855d0a0d0c6e12d88ca86330d1c00242ad8632038a0b0c8db09ca234c46d870915f223fa06bc2ad01ad036e1a5875a81b3042c0dc40d795f6234a05cc68b00ad000e3cd87e8800302ac06b8003000202c446588d30172036446980490dce008c010801f01c61f043e187950f2e1fec3f382950712231a05cc2ad0003000c08188db000223dc56f87f48003036c09e800302c21f2c3c687b9116a000405c88db01ae0e04356831a87030b74469431b8e121b940128021003e038c3e08795106e123446b84db11a61b9c3df879d100a0c6c15740db91b6000c08180db11ee135456f88e281b7234c00180ab027a05843e5878d11b61ee445a80010172036c35488c707022af43848ac90982))) (q (ReplayFast.packedGroup 6 0x1325bcc56516c92ad63858ab48fc302ac3f04b77812a02343cb878f0f0e1e8c0d6804103bd2dd639f83150cfe16ec31887550bb608bc2514b6b89fa2daa5b9c459145d2dc6504835d13b52b763d9885f0ba508fe1418285110d01be2738adc80db01b403781e0847308e411f81dc8f770ac412087bb016d2d563888b5496df1aac4ff48f191d219fc34488f10d4e23d25b6c5ab144d2dae318871c96d31c241474b6789fa1e6222ec45d0b6a1f425b2c45909552d8e22c87d0867f09b419f8b61812a0a4a5afc013001e00ea5aec5b90c2e176a58ec0b113152c6e39f87590eaa2c6c28b4ae7951a1d5a493c73f0a761d643aa823308d62b9c58e8b5d026a015c55d851b00fe249a5aec46b0a762d6e278849896b31aec2fd4483852a1ba424185d496af1ebc48147d581261f543c44a8188ba117c3c3478989a21e22339c673009e21fa2afc7111501136e26d855e96ab030c25c4b538b6a11944184b5189ba125a5a7c5dd0bb208c40d14b4d8d121b5a0c3c18705212d2e2338465020e2a1a5a4c81510a21d6c18f4b478b761cf433f87550eae176420d8b458272154a5a1c62b0bb52d061b682b0967f1a242ec4b238e162c8a3ccc7070f31087e0c4833904b207f410f4b3d8e1613d4591c3050e412c660848a9296130d745044af184da20c210fc66b043d2ad6182871e94631cd439d8a3c8f771eec3d8439995760e6420e841b0ea9251e4a382f505d6263a4a3c99305de26b2481c3371205158639a873313c515762ae8561146215a451045618ac2159450f455d949628bc2ae8a3c928709cc157493f886a10fc1f444af816212ba49dca570c2a269a49bc0690876197c462820c926718842fd492f887e0992408c5b1102124ae1b0836d138d249e0a78116924729a452b891f8b5617423faca57134e29843fa89da8b0300ac01482a28aff1604033857e9237170c2fd491785420a9c13e81a49227126c09b8496921f088432b44c9911a132445048af82ee22ba485c2a3054208bc0d249078c4a1c8a481c26d05ce23f60c5829091c318c439148c58caa089c32f48af8446068a452c1891595228e3058af0803723d400d48a191ba228a44cc8d91141224e46a889891232334449488f91fa2242446c8e5111d222e47c888c910f2404445488591e2221a440c8c911092176460888090a723b442e484f91d2214a426c8c5109d2126468884c903b238442445e58e0e1792035c8bd103900de0138036808f009c023404180da0102021c06d008501060178040808700bc0214013802601aa008c01100d5003e007806a803724ec00d48a39246006a450c91f0035226648d801a9127244c00d48919286006a447c92b0035223649f801a9117251c00d4887926e006a442c90f00352206483801a90bb24cc00d4853925e006a427c90b0035213648b801a9093249c00d481d9206006a030c0610035017e02f801a807b00f400d403b8076006a01bc0370035018e031801a807300e400d404f903a013a02cc88100b1001e44980068f77224c3dd47b591261ed23d1c8930f451f6645187d88fb722843ed47d191321f42418c8a516112096452884e9027229440947b3915e1eca410c8af1099050641081409033208440c47c790421f1a3d4c85d0f51208e42e88528fe72174424438b910a0e2a10fc885043d1bbe44886ee8fa7223c37747d191161bba3d9c8870ddd1eae44686ee886320c4218438b90460e2a3d4c8250715087e3f9821e82831f4c0a041258fa2049202cc7b300b1013e3d5804e8f1f1ea402740078f1e001a3adc7390eb502160198ab48107020c0424af58b622bd2563c7410eb10c661868318958300f458c44d58e1e2c8a224c60b09a907262e281c8816f00c405b425d80de09720c7c023031d06de01981b6876b00d41da407180e211222f2c5c51581010600f80408087007c02140978042025a253c02d0bc90f1638684a684cb00f41e240a580520292053c029014d01d603a826484cf01d4133416780e6059a023c037008d05ae039816a842b08545634abf807a2afa066c0390199033e01c80ce81a300e406841d38076074a0e7c03b039d034e01c80d2815300a405441a9805606a20b4c07302d1074601d81d083ab00ec0ea4a978e862a5a1d5c02d0755069e01581a6834b00ac0d241a38056068a576c40f15d91b9e01686e6967713dc3924aff8c761b82444c8a511122bfa59cc443086a1b7a59bc6d9086e1b8259ac04507d12cce16b8aae90fb221443e4b31877e137c1f04b2f808a0402071c70d01c50136386804c8ffb22643fe4879914a21e2596c14f06591eb63d680589657089c1074241848208fc1574b298ad21184254478b8f16001a593c33501120a4a18cc63d063112de37a84b6941b1d9450d469988c2283234bc3a70bb102e634680b88b0b1a5c02a8698810b02142c24b258e86195a591c1c5058d2c86139836d06412c7e02980510d352c76235853b0eb21ab458dc513046604ac55d8056859b0ef430042c5859a1bdc16243f78e1e0fda41bc5c50e1e20da58cc375157d2c5e2a7854d00ad2c562a4854b00ad2c4e029805506a92c4626188b8961f0a8c14f8135014d2c3616d827306ba0aba585c63915b12c2644486ee960f06542ed4235807608d2582c029005a126a57ec62b0bc12bee115835495f309b413589c495e3) (q (ReplayFast.packedGroup 6 0x9ac1a382930ff22a3c1588365047a1ff445388010f8a1c5c38c896b128a23fc0ae80dd01c205640af84c71496287404786610cda19bc53787a70482108c542408f94120d1c38c82030bae29bc045c4550b4901660c6818501620d1c2d4826b12d6251447f80890126023c0458a1d09320164455880d10e6175c11e82b10cde17341b2878f0f4e001c5428463076217ac214842f0716211c2584059816216a44b5894511fe1fcc21385d7114e22a443188090ba20acc11e82b10bd20d9402c808514962ed451e872d08c21f42042c4cb0ac612ba02cc7f301620fe402c808510b2118c1c584b1095a0fbc26585728baf147c3a6872d0efa28f42988a4a87f3013c3c78797105a001c5e684630762201c3d488310e561cb41fc44278fe616a4333866f009e1e3c3cb882d000e118c1d884b10f52109c5e683f9100e1cb44184405945e02c453a8a09068e075c53085a9073609ac168896b128a23fc14887ff0ff220043fe8ab1151e05843e285d70baa0acc11e82b10cc219b4338866f0bd206cc1ad835d06ca29bc4f98125008605743d38797150a108c120808b0f0e118c1c584270961090651782d101ba03840af84c71496287422a83a10dc209940f783e882bb023c0ae80dc824b0d1c14687a10f4e0474047815d17ba040c3a58124846f29842d485cb13b609ac4b58945134e06c40c5860b1716217c4348ad1151e000c3fa85ed0566077c1d98241016a02c411b42578e16276c135828d0e0e298438b86f10dee1bcc168840514ea2f6c18689a7141206c45e8834705221ffc3fc8ae310e22a3c157835b06ba27cc5848a570b52228c30586610cda07742f68a6f04ae1a8c36c4b098bba2d3c0cb88af06560ccc3e0c12b06b1101638589db04d61c1c53087170e321bc437982d10f82269c0d88bd1080a27cc5bb866116121d645ea8a5711462f5e19b8a0897ab25b44808695062a2df43448b1714d228f45188a6f143a16c422d88310c1e1a9443685ec961306c4135833505221fe45478b09055d2dde4d38bd114c2276c0d8826b0eae176419a8a570522182c3ff8ae310e22f5a202c6f30e2e1f044d38bd10e0e298438589db036209ac1468709145e1bc4168896d12d6251448088ff17aa1d5c3aa85d9066a0d341a7851f14120c3c52b8291162a2c5c02b80d50c161ffc4008a4b143a101457187df09862c440ee885b073a09645bb4bd58f82269c38589db04d61c1c53082d112da24043308bd5066a0d3c451895d14ad2f563e086f30e321c5c383870b0de21bdc1688bd50eb11f0638589db0e1228bc38b87190de21bdc37a82d1061a1f045044bd58cc2276c1468a6112da24044d381b117a22f5452b860b0892217c4348ad100062f5e3fa8bd703bd2f562ee895d115e04b41984bd18302062c5ef47c184d60a344b68901131a02c45e88be313e62f943e0880705620d6c5ea8a1d098e2f6406f837d05252f964c68bd1051a25b448087b716060a4c19a87570eb2147c5f28a1d17cf131c3ca4be589362c5c30d822706612f8e135835d066e2f861588aa99552201a5efc5dd14ad2f6e37a8719131a2f443848a2f0e16276c058826b051a1c5c1688a7517b61fe45ec8a8f143a0ac424d891306b6186c5ee8a0906ba27ca5eec6f10dee0cb4199822506b12f6e38589db04d60b44149834714112f6626384590ff220040b087c5095a03845ebc3ad007e0f9a5eac49b092e186c58b8bd3865a08941994bd18112024c24d8a1c84071dec5044171847605c41014b2b91c60cc41258b2a979f067c2ed4a8b8b562a845454bcd856208f41b287ac977315143aa875904662ee402b84191797166c2d2814902cd2ee6098813517712f264ad8011001e2232548c18515212d662e08b58978f16bc13788308f9f0a4c3e7848a819b052c066423d856208f41594bc594d2298454cc5b115312f0e2ad859a978300440098038977f1aec2fe4b81805200b424f45e78efe2e2a102c45b0a0d05be2628b64803f05bc10b8204803b008400f801d0bce2e0445f4bbd8f8e212a5ddc7df0fa51e36174878c9773151424f84990b4a1bd41eb871c976f08cc1aa4bb588d614c424c4bb38c262a2e0c58a8a97631f3c2464aa38afa15ec5af4aa195621eaa4aec693154501b6036818b12b901de09785a480b7016c5504073805200b446c8545093d016e039807700b61692573c54508d2126212ec73d15cd08de3d6879f008107860f081df046e09725d7c50d0a0a0424082852315252eb63ac86fb093101362dc804c97570bbc1738a049753137c2a2846916fd2e9e049848c9513137c54445b384ee0c820d6c5b3035a17b203cc079016d137626e8498974b11ac29d849891c313f44704ba38c62176a413c7070e1627421dac8270769241e27e8906974316a43e84b9f89e22dfa5cec43908052e3e5c78512973719dc2ec4b998bbe22bc32e4b9788f20a143824b958c2e16e434485da972729942d58a529723053c0434b8f829e146a30dc12900fe0292026c61b00992e363868a8896830dc41b78a8492a309cc5a0488192a2003c0098011110104360618711059101ee09e807b02192e2e2d4860b0ba92e26008884c970f00444454b858d5e2972000c021003e00040704b83875217825c0c8010f8a03825bfc3a9092d117e22f808d09152df639f87590eae1a542514b7b8c42) (ReplayFast.packedGroup 6 0x11ec3998569094a214c0d882af100e202441888b30b4e16a43b088e911e22e8a252c52d001a002c00487070e3a1294442873d154d15ce08088d5119a0d9c006800b0012056446084a109f6009c186884d04d60b4c3bd82af036215cc476477b8e7e14d43aa8961001a002c004880716060a440c588e90d12158a3a6c20f06611c6e1a28b60820300340058009085101ce0ac88c1001a002c004847d09de01cc4478b810a6220743968461160a056446084a1004e2e0428f88d5068e233413582d3005a0034005800900561bfc3bc88f90e360a44186884d031623a42ee862b0ef6006a013c029004e002407e8101028a034a38dc02d001a002c004802b0ff21ff43d988a70e9a1dec33088f50bbe2ae447485a910a50566006800b00120564214c88b06cb1c6c46a4159920210a4466826b11aa0b4c49188dd01621f244548093098e0d942f487950526156c28f88010f8a13dc06f81590b3d0d9649188dd0f9222a42638093119a02c413588d505a625841b2882c8f9313dc46a8009001600344478347051a233449188dd01aa09ac169802d00522a0c28f87951132126c37a88d50ef61c8438e88f50c720c3a3cac093098e1f243ca4a8391aa0d1c466892311ba02c413582d3005a00a424f88d901260a4c3fc8a8f0d020ac24b0c00d0016002419a8347066e223c56388489247138438480d5051a1c8438e863d061d1e7622d84c70f2a15a43ce48cb8bba22f6379871c916b18dc39248af8d6a1eb22e7c7d30dde20c43ef8803112e123414a85cf0e2922ae235849c8e9700b401386050e9501ce004800d001622642778072884723441b682730aca108a454c00d0016002444c84ed00e5108e26584228c27184c54548598f66225241fc6a50b62232a416c00d0016002428f8535103a1fd622d848a8247048c08f885a8f8306341a182908f3f0d9c157474b88aa0faa38dc76f120114b646a8901001a002c004852d0e2f1dbc44546838c021b0c0e7468186ce2402338c30d0e4119be31b866d89ee1c7230cc6f70e4117a622c84c7012622d442045d7898e2a0a2b9cab90ac71dcc00d452d880a1bdc006800b001213dc38e863700362354294c77312011296006800b0012181430c861f0c4e23a400d8a8b109910a621488e4890b1bdc38082b90e361802231c39f073a2a4a217c4c308b22104552878888531dd446a44278876146a211c8bd001a002c00480b1056220343f9884116ca118444c89271039101646a83f991ca1dd448043ef831a25821d3c6830d02015a1c5c0a105410df602980510d3d0d8e2568ac90bdd095e31b83ea846f0ec41d98a86811f0d441a98056810b1d5c3aa835106a62b32021c70714c21c2c4ed8709145e1c5c37886f305a225b4480826b04ae0e6c0218085131a0c344d381b1011e287422c823714ae0e9c1b18a690b6203644ae868914de183c5e2886d10621cdc51e8b7d0e720d3c4f940d98eae1d542ed813901b10d8e5ba867f062a2d1c3aa85db045e2c52047c39b046e0ea452b40858086095c3838a610e16276c3848a2f0de21bdc1688a0901620e6c135808f06c6287422c84c7012602142468365906a20fc54787c705620df406f436394ae16a41cd896d1202057451e846106c627cc0ed87570eb21aa43308b1714de1a1c3038a6912461cdc55041db869a0d3c0ed436386ba28c41588241901e1bba0edcb1700ae10743aa415d924e14ec3ac8755069a0d3c20e8056811f0e6c0ae80b104d625b44808459098e024c042848d066a0cdc41a87570eb227cc547895d025a0ac41ad832c8087095c3858709145e29d40218a57011e26341cd89db04d60b440ed408f8de6010c52b8717011e19842ed818114ea1c2c4ed826b051a1c1c53086f10dee0b4418689a7115e28240d8834705221fe454782af06b60d744f98333065608bc3e04203840629ba0edca09068e02140aec3a91439049e22c84c7174d023e04780e194de080c53a408f94121c2451782570086295c1d48a1d08b20e8c1d38a7507361c2c4ed826b051a1c1c53087170e321bc437b86f305a225b44808347010a263418689a70362023c044809502ba060445782910ffe1fe40708ae3151e084c12c82b3055e015c0ed80ab06b60d7401f89f301f6049c199415d92da24042ed8ac50cee29a439585b10fa2229c3a6877d0a3e292c22a81650b49038622c896b128a23fc3ff87f910021ff44388a8f02c21f7c45382b3055e02d41b180e10912147c29685290f4e292c54284550766166c2ad84a881c3129424284c30e9a292c371872b08aa17cc53486a30cee1b5a047c2d1145e02144c68459052620043ef848d091e130c28f8a4b08aa16942cd80f5125e0fa2042c459098e024c02cc7c90919010e53a825707361c2c4ed826b0e0e29843848a2f0e2e1c6437a82d112d625142d48237061a28244c68347016210140c6805905261ffc3fc8ab1151e0584159820314de03842e885e9011e010c01f879f179a108c04280dd1496049622a83e881c329d4168870b0e0e1c245178257073608dc50489db061a2634058826b068e1bd438c8a610e2e101402c82930ff22a3c158835d13e60d6c3fe818d12d623fc337812500870b4438587070e1228bc12b839b046e075c021808e81bb0e34132408f8e16276c16887070e1228bc12b839b046e2824186898d0162)))) (q (q (ReplayFast.packedGroup 6 0x2aa64588760954f18dc27b83e0954726ac13989a8954310442014a9f85a60b9c4c8477b80b6003c3bd4a9d818212e2549c1c1058d00ae04982e9005523be22c84c300ba1bbc1d983b1101e23ba548caa9155d223e02d80110026003c4474a8d87ce0fa420a83aa907f054455f46c784a21a2a362c0cb09711a2e02d868a82471cec09146038c1e20fa2e4c2dd0b9117a613585e887df19ac1f745ff8c0617fa2aac6c500d21b1a2a8c55100a61552091c45b175d008e0118122843b008c10e4237806a08da2f4c2d70bd1232e2d588ca82e70b9c0b9410185ce0402452c60b11492a2e39b8b52926f110c49b481f8b62207a42ec6c310b901be386806e920f1c1c4834a838e6a2c82466c7411199135e26b8ae6880b05dc20240cd81020332429c05b0022003c00988529127016c008800f0026224a53fc153059d08d602d82348d170044345496d8e160c14470496986da250a4b2c2ff0e3d20161698804855b1c24156496192d21c124aec09305ae0a4a40ec3671039016e02d896c92b705dc0d2481b86ba206a4acc30709e60284597495384d60aca4a5c26b1665016e4ac805b0eea256a491c25701ba0fa2480c5a90bd923e62618b7891eb19e43aa44af8aca132c55780f3095d23c61a3826b052523b616e8093068e09ac55485c88ae302bc2b884aa8b930d9c557405b80b617244b248e98c3a29fa02dc4f700b50e561ca826483d30b3c0f482c8815313f427880a887230e441d548e5822a146a46ec831100e2aba301c6f30c052366050849891ab0fa406e83ea91a31c2c31c83030e3d23361a5827b0655232e331864e9193005c05346e785460a7c09a86e6912309f42df82a3053e176c2ee8135083a1b9e11980568b3b1bc437b832d066604e41128056888b0c2418580468393011c1f240e3883e04e402b40c784f60e2a026c4550c42254c38683bf09be2cc402680c71192038c1d586e7083a0724222884d0afa16740a284bc888b1b042bd844483931b0c30182450db5038e4a98621077e137c22a8b311192031c3868469078a239c0a9857b109a0724448807d0931031e02689530c420efc26f84551662232420d84a70a8e0f14473805702a615ec426825f0b1d01364a98621077e137c22a8b3111920fa438685b9009a038c30086c3109a15f425e80c1018e011c0df803691931c3400c84730722246c25a86010d861f22460c8a70e82152c2c082ed11530d343ab48a78e821d643aa834f05d9223639e832f06a61d62445c45509d6166a42ec623038617f2426c9530022003c009889090931ab4503876f14e91ab63b187791411109e23584270d5920b64a580110026003c42e481d84d60b4c157480b8e061bd416382cb02a2033a042c13501490026004808482bb00240ae41db8012076a047c009011d1f260048aa28ef700245e04753801225721d3c009074d0976004825c81b3002406c474b80122ee238bc00916351aa60048b7c8d1700245af40618012018202fc00900bd00e6004803880c70024031403b801200ea01ec00900791a060048b168173002405c458180122c522b9c009161d158e00486a88a5b002434542ed80120bb2251c009094512960048ac480af002402b442980122a72197c00915190a6e0048a9e852f0cd414b406b827204b4197400d801a13ac278888d11161e0c449400d8012003425284290dfa01ac29682ed151a0a6c3ac452d8e0612942968498801b1294381800d173e222a296c6fd026a1d62006c4290d12003214dc2330e061a6c58f83a5092e1274279829b01491296004842900d61bf43a986a900361514252888c8a5313cc07d44a58f0a224a23dc6fd0ea9103e2078400885704ac08b4429885222344498775110d10a637e84238a8a1d52202c22304190fe6096811884730a841528309034908761cf839d15210626256842b0955060e0d782390bd9048e0c481831525037e22c848d0316009c1ce829505321bac13881230ba6001c10e878e801b003400d4027830a09bc14a400d8ed6221a005c0b101bd0026004800b001a2404013888b0ede224a013c00d0016002444980270e1624043b9877511ea19bc472436589ee1e6212cc62307ed06361a1818d05310506083835f0281061e12c818903b905ce19b826d114500b62308569095500ae0af80de805305cc0b68290804f0034005800908520034004800b004e2324296802900560a8c185885d005a0a940c388cd12020d94447834b07f2237421184f711c90fe646a802d09c21dd447243658ed22352016c02711922354466800d00160024016827310920d94296802900560d2c152402d91aa233434088d5001a002c004802d06cb223c3b48900805b23541fc800d0012002c46a802d0a52006a016c36511f222a401388c90a5a00a40158187054a0d2c468800d0012002c1518309109a233455c802d0e96214c47481b10b520abc403880b10e224044088735110a20c433c873d08b61d5429a881c8707131c4204187804e232429682d10b0100b6016802b0c56232a080c343030d009e20289010012003400588d5004e2284080871682b30e0c0db410192020034005800911b6158a039c25306f1009e480800d0016002446a80270ed2223a013c8d5119a0d9c006800b001205644608101094213ec013830d109a01cc46c845904d60b4c0158573103a) (q (ReplayFast.packedGroup 6 0x29124cfca4d133e27fc48189b88bcf062c2f38902814f0a9414f830b014d291660a8c35186214d45224b0d83622c3261bc0bf0ef530d63f38c30801b1c3c0068704986713bc46c4b7196e227ca5eac36713b92dce5b98a1c828715e40a18514964b2f545924c31830630520a1c1430b4130be4e182eb14112dbe5b78a02985b09e417d829e98571d0c1fe85770a2530a651288411305309e513884113092ff65fe8a2b1432131c4c44bfd97fa282c2668978984b09cc02e4c2384e6275a03ec07d0071308632a824d0cb91e965168a1b13821e944c54c1f832205fa489c285122530763b289d498371d945014c198e8623d260bc9dd06ce2712094c5130252146a551caf9154504a60a78128982b2bcc609cc110fcd231e463876087b70f6c1eb859a982314ec2534117801e045a607c531094d30361ae89fc94b3303435586a714b1303652d86af14c51d361b982810e99302e38684b496db2db45114c09945a27044ec894b1315291631687858f0a3024522877313f530263b8877514051e165258a6f0f0a2822603c76f0ed6280a29bc53700ad301627d8b22980704dc09c82a498030bec5f64bff93c202c44ba4bfd89a613144bd4bfb82a2053402f8285010d2fe65fc8a490eea281a5fcc7690ece27ea5fbc1470b4523963a3847911c92fd63788426830718b40c148bf93de26fc13683208003000445f4bf384da0cdc1904bf18d5e1d825f7c76911252fb613c82a2961f2c3c4dc4beb93fa1da452b4a9994ce1abc52f4a7d83622a6216cc2d913ae0b4c50242d985b229f25f4cbe90e6a1cc44f54be993e61ce4534412980fe04a25ecc47708f201820c1cbd9030629cc3b28a6a86af014c02a835697cb18dc5afc20316be29d2101cbdb04052f8e12382530db9093e143824f041205fa5afcb5f14d92f6e3b28bda8e5709ac2eb47298e561ca453a46b38d66287228ac5150df61462094c129022d2f7e50b845914512e164f0845913bd0dde034806706ed1ca6394873114cd2d1e5c28a6495e72f445a3411f84d6047a527caf3149e16c45264bdd949628742618a2e97b729bc3b48a028e571ca43958a6897b329b453a876b14e12ace5598bd912f2132c5074bd98986131c4bf4ab39442282c268897a8cb71c3425d46598cb61be432c41df83160b9c0ef42f38c5a0bca359c4cf098a292c2ba8a2e86d711e4559436986d20dac54245ed835e1acc2f64bc58afa15ec576c0111789105620a841b0b49219630f8864884f11ac2138aed0a351e063c08a0897ab1b7436b8243044218bc03a4bd18d5a28143b48a72888f11542234bcf8b7218742fe4b19820a2c62006c28505060032489c28300bd029624d891301492f360e082c4905f18a44174bc197822f32474c5b911d12f360aa844304a62f160078013110d2f06221815504a600425dcc6c10d861dea5d7ca090f0229ba116c6df0dae08b403a4ba784f20bec26a4b9f8262059a450c013001e00444504b9184f20bec25e4a9384f20bec5494b8b8b8a170c01c423b89de150c24c4217877612da0dbc6bf04c21b6a0b6c16d0476085c0db4b8984fe09f444348af8d6e22ba3edc09d054112f60e2870f059512de25b84bc836f06dc3ed818e970f0c14181804685cb0b944bb82df12e50b9617b82e5138d278e39c873713c52dde2b18b7717031d5c3aa854d011d2df638386250e3d06560ca85dc96f31d643aa8b778d1e023a5bac9030b522b8208cc331029a0462596c34f069a015a3e5c3f10f95038e37f86f31511016e02d80e2888b016c222459d80b616720e4c05b0391230602d88c0914f016c453489180b62242004c05b0011057602d815c83b7016c0ed408f80b6023a3e4c05b0f911d4e02d8752874f016c1d3425d80b6097206cc05b01b11d2e02d874a8e2f016c38b46a980b61aa2493c05b124d004602d8010801f016c007401380b6004a340c05b0d0102e602d80b89583016c560458180b61602574c05b15d1158e02d85628a5b016c29642ed80b60bb2251c05b0945129602d84a4808f016c0234abf80b62afa02bc05b00ad10a602d8428865f016c197429b80b60a6a1fcc331065605341fc468b8c421b041de85fe8a7b016c345800f0026004401e85fe8a73016c29e853900ad256602d84f90dfa1bec18389590142126c0b282a30932106c0cd805696431cfc51e483f80b6023c3ab823105491dde02d8013170d1b9e3a18654885b016c0cf8bcf0bba1074373437b94de0d9c50143498de61bd459042a7846608c415342b380b618941f283e109fa011a157c05b00262e2210cc05b011e1a2434b41dd80b61c3c1658601107e17f20c1c7770ef2280a09fc1551659047e16a81b10c1616a40c585d510be21a45688a8f0006200c48085ef055e0acc0c181dd05220a54216813f04320dec08f87ad06912d8612881ce8a87016c2a1854700ad2d7e3b98a068e5b2d7c53a872d14792d7e39487331475083632e8655049a0832446c05b111a1d525a9ca010ede29925a3c84914e12cce4ee876f13dd2cc602d86890d2e0362590c05b07522dfc2ec85dd1226107c118805696371c0437f815317211fc631487f0962f04bc0b34b158c2e17f2587c6af13751f6e3ed87d6907716ac41d492392462c2602d81ef008d2c161868b2e95cf1d944de4acd8ed226b2564c1cd0bf92b1e1b68ac59062) (ReplayFast.packedGroup 6 0x2242297c19f085a17741d18b8888131e94204852e85af024c16b8a90960b13f45824caf87aa1b82656c4fb195132ae27d830b0e492cee5af877d16760f746524ca9861a1c92653cc9b05ba25c2652c4f708aa1c7439285a30b361bcc49181650a6e129405c8ca384521b82610cc21080a197264fc30d0e3d238618588e0888f13dc39284471245259638589648ff709cc16e87fa96772cec5af42ef85de287259dc77d07ba16343be8b3b193e0f74651844788aa111c2cd80f504ae0fa41c68c0e99470f74491c4550b46166c099853702ce019c032892319431b8436f867d0d91327e27b877c96771df41ee8b3a993b1da45304c9b85a60b5c4bb4c9989fa260a405c27304822c322b9c2731062201c2e4417584f211e423b880b02ea15ca64bca3f141e292c4da899b1486273464ac60b159d324e20f84170dc13246510879512fd323e4fe89f7138e27d44c989fb12ee062c22c82d50fa931b64d089ed14b629444de8a0316ae3182632c083002e11e4632851c8a3304ac09883970a3210cc2d046b38e7e1aa4349808e87bb31b439f86b3191e14d4415875504660d5409883dc991f037c31b8784991b2984645ca410eea27fa591c4fd164532264f989e50eea2772643ca57190b27f43ba8a3e884f2874507877513e9050e39f853510561d5404784130832050c21346b381be31b4641878509ee20ac359808e91f3285451388f91485320e39f804b09462de262bcc5713151a8620f86a099032874517879513191a9652c86a514d131fe235853118fb13b424b40d181a2021a485c07d121531ee114822b054931b66368b5e909f003c4274bed830202245f64c798ff2240a63bc7f30fa505d60ba803a98eb2984639ca5f0ed227fa638ca1b13ea1da450e4c6f8ed227f2636c63701bd2c3e58789c28d271a4c29f8754915702544554be1816602345f04c6b902a0c825b1cb63145531a634a81970bbd235e4fa89ad11ae25da633c9e513be26ac4ee802b12e9319621e840298c7296c630ca0313aa2c344d04c5f944e2abc4c24c5d8256015a62dc5a913fd31664e689c913521e244b94c4988123122452cbdf114a2752213c053083e109a62bca1b145a2f9c4e04c5598aa297208ac47902290ff62dd83fc98ab2c344eb4c538e721f72452c2731061213e0088013109d20a633588a4822f045c00988288dcf02f401c40df81be1b9c628cbaf14e522ae046821c8dcf037c37341298a7611ac39f87590eaa0d2c047841d082604a44554b2f8b522cba5d2c32f0a821cfc14d8758965f2b2c10e85d095e30cd43ae4a0d8e6a2bc242bc4f9060e02740b28b2e8a5f013c42b852e915b0bac4b846d3825e04c415046b38a6611442cd42ef941a285a0c1ca290eca28b206fc63b01be060c53986d315e6291c4d38a570c0a301c4e182ef0d661c5444b88ad14111ace29a873f09821acc5d2856318332ba43aa48ad980e270c5818903183227ca06fc18301be29745298af30da6156c39f8a47140a14d460389bf183227bc39a836111ea2d4c357876111661ff4481863b13451b4e4568af30e7e291c29a87550da6312c1764c198a6a229a456c8ad15e52b3e13587310b52062c16a8adf090621b2456c82b148d1f7613687b2884f144c456851885131f7422440df81be2bcc143c73f0a76158c47a875505da2ba409584271155037e5238c510aea2bcc603855b050e060c3b7860513fa27d44ff891912ae234c4d689f70b52131422c8c1916a61cc4357863b159e251c4c983b10e2a225c43087b7160620c45e387e907de0a2406f4c51948e2bcc603828703061dbc4fe89f518322d4c4d688d312ae2464302863b08aa251c4c9859b0982137c27c871513ee25dc44b809310c21edc58187e901bd2f260098bc88907218458184831061313e2358496989b278413689b0989704c42d04a95811e1d62144c271152904561448114855f003c15746b9845601d20d7c1af0d722402624c40d0ba130d601a80330bdd256e111895a980f1cfc29a8b788a73115426f859a830714e439f81829023296c4088a628f030bd417b896e8eef1abc500453983061ddc539878114de14e452347778306291c29c86e7975e301a29cc6890a7102ee05d80388ab330d453945398a6a1d521b5c1b115be09ac55b879e822b04541b58bd3065a147429c8537027210442ac43dd8b420f742cf46bd801e1dda29bc5330a6d0ff61fe86bd0dcd311e3578ace91c7238c198824b041d311623b801302261472454c8a90945310e4958b7098831da45004a45807a00e425b47e78fce291431b87850a6a2d7a61eca61134e29a450489db13e629f455b8b0c948b1f9c143caf30a6a291a103c287040e0cca3f3c7e7148a2d7a5fcca17145227542f489868efb2fe453a8a4b0efa2822522c63714892e3e13588a2948b29141c78477002e30f4579873f0a362e3c215875c981b30344f34c3d95e630f461fcbaf14e6301e535877314092ebe6038bae987b2304523cc3b14e628143ba8a46987730ec3b7876d13f530ee5258783141130e64d7818b132930d64eb8367140929ee53d8c3185be0b8c4c9420b850e082a21ac43508861b7260ac9d306ce2802609ca6f134e276c135860286f70dec4ea420b84160cca5f2c1130af21452526cbd9041d29165268c13148907360e682c6948b2f945224a4d8c62))) (q (q (ReplayFast.packedGroup 6 0x261433084f7155a2a645b9845917be1dcc4fb4aad8cc21cd45f48a090cfe295c0b989a70c7a228e451871c953313dc4c2826d0f661bbc418885f0ff2203c4588aad160a2c94602871715323182592c26d051a2c443188433089222f44c94b118e3a1c94385830e960b09b45048795134e301458689da955b09b458288b70f2a1c5c5fc8a998d561d824c2c9f5143a25b63b98a16919f1cfc29a8759051a1d5411983550262022e27b808a8683162c05685770af2156c6388341116b28bc41ac9f70a571da4516434188b22d7c2958341140e29d452a873506c2283445887610d462a6422a89848683116413683410e5e1ecc37787f9101e20d427d88b50ed227f4315831912da1c944c98717155a271a45aca570c6e2dac451c0430e4920d621987950c561da44bb84f70bd21c7438589c68a572d7c22c826d106a14ac5038a750e6a1ecc3fc890306322692295c4fb08b209b41a0872f0a561ecc3fc88b50ed218dc18e83190e4a19844c982d1114522d650489030632269a41acb5f08b209b441a8a0714ea262c19b873515c21e3241ac45904da0d0439787b30ff21e543b4897709ee024c14982d111691e56504878d131914ae5f78aec863b18dc22a831c886727f43c6898088571da450d40ad815a32343c285a90efa0f9464340838a36020c215429797ce263210ec98d1082276a074c00f002603a2056c0ad0f0903a60088898815b32242c5855b051a109c3be873f07ca02b41f28637164603a446740ad824e2acc0564127886628ba056c77d04da11643ca8a0913f624644ab897713fa1cd450680930dde1ecc4218803106a12ac295812717ce02b428f821d052e1d623cac45904da0cdc54b82e90f1a1e543fc851f18a61ecc495873514d12a5e4bf8775131922f619b826d0f1a240c4b743e58c560f9445e8cb494fb18e464f445f88be2cba2c5ca7d019e297454b873f0a6a162c2d485b114a62994553c67f0ea9162e53e8a97019e28145158a1913de162c535877314e5162e29a833704da11642c587b30ff211543c6859b09f2262254bc0cf15e52a2627c845516690d7e1af8bf28a570254295848a94fb033c52345738e6a15ca4c2c67713090b5e13582d682eb11c40ba4a158c5a2cc210cc62d043104563a381148c1f183c53e46a58d961a92446c73d1119012e025858116f1274639b8b48930b16ec592474b89da1d2a1b5c2e706d5238e13d88e28baf11642eb483f80aa20fa4aac27b165506be30581ae8bdb1d1c62244d18b6217b2015c4d10055057639f815c8d4b178c35241cd8e1e0732495c73d11e924563868a8891d3182438a47f188aa2a9a391c70d0fe1076e3a081da8e2f0c4c62146a98b7e31a234dc53b189d1a4e39f869284171d1410542d9851a0b62303c70f11d1036e3a080da881f0e3c207405b8466016a2c5c73514e50ff6344875487bb19dc1fe40cf87ba2cec06787850a6a1c5c37a866c8a33298461e860f134d144661489d089d328bc4f9898d14122dcc4ed827304821fea248c4130d350e5e38484e90e45050e39f8535028620ac3aa8233162614641aa41d394ae181c61e40cf96761cfc1ee8c83019e19e447a87570a3e14d419a88db03a603a43858ab50e3e0b441cb8c8887bf27743ba89f2872f2724136891483a716ec65a40e98cf21cfc3ab88f50946089454b88db04562cdc13286d90d7e08bc6088397063213f40e9871d0e4a0f9c37986f50dee03a4078865d02fe14440438036872f1cfc47a86790eae128c6418aa30a6a236c115822f066a147c1cb89c9122a2a7c64743978dc20e5c1688914872f1c941ef81f8819f2cec641873f019e14d4415875516260bb4098812b0b42113c1cb40cf96760f74248870b0e3a0f9446d80ce87cb1cfc35486890eaa162c25140cf96760f74248870b0e3e0b4455a8c830e7e0f9428f853f0a82128c1768757066a08ac36c8b370d923194032825304a2033c1678269122b109c4e48c8119221dd44fb879512ed124659d8c8307ba124427e871d0de632d446d88cf863224ac52784fd0e4a0b445518be9130a233c4aa89e913be24544f089dd13e627142b2836711dd26165518be91886293c18c84fd0e3a1c9421389c905a2010c495877513fe234c4ab891913ee271c2b288ee9257325c520449191b62cec6418aa30e7e0f744c28c4309221aa43448cb50eaa1bcc251871d0b1708ac11786e107aa2bf2248cab319061cfc38983e50a3e150425182ed0eae0cd4115822f12561b6459b86c904a207c416884271392162c6408459086727dc3ba8a2087cb1cfc3aa87170eb20bb434786f508ee04ac38f83ab0a2a0e5c248843908662c241f2498593be27944f08b8513ba27cc4ba89c50aca175a495c9c9191e2a7c4c2892b190127264da89ad135f1dd44e14985884e2acc6478a9f1902162c3ba8459144125e61498c530ff1162e527858b1392271c4d4897313a60cdc4a4458b949e25e44c2858b13ee32cc4bb4985936225c44dd8b89155d162e527801d066e261416b858b1305261619b8a2712f6252662987f90f19162e16b8be112fe2524482898513021ce462988ef106a1fe42c5833f15ca08745884979941626bc4bc8cb1142932d639f86930d120362659ca011963252c5c4c73904812cee59d870907ba1c742728b3a95232adc56f4891939a2c344cd47a58332) (ReplayFast.packedGroup 6 0x15043c2403b807600f4300410f936e09ac4e740e993ea27dc4fd8a09135a271c4bb85650bd1033e30086c70bf502b631c8cac81070f940398575019e17b446d8b5e80e70f943898073015a020a039c3e509ee045431b84550e4a1c74385807301d2074c6558577124501ce039857917ed03a608983e509ee045431b871d0e161bdc3798725118211543a3810f088e15dc2bc88d504aa18dc18c81ef01d21b7c370824d06fa0d64195410f8c6e1d1c65285770af22cac34680b90a6e043c04581310659044e1f284f7022a18dc38e870b0de611540898209088e15e4039c07311da0de2104c637194a15e4104411387ca13dc08a86370e3a1c2c3798725118211540898209088e15dc46a824f04ab2c4407a808b0a66143c2ce424f8c6e0c640f780e90d7e1b7a104c3dd0cee2caa08ac3e5022a2d7c3a3853506961d620e8c5b10ca1060e1848724822b0f940c18bbd065204541048b5f0e8e14d43ac8755055e0d345968327082606a428d86ff049e2f6208acbbd03060d6c1f2858909fe29340e88255022a306c1a38ae684ab28745178a0913b6270c4c6834705ad07465168a1b11f629d44b38a0713b227044c5884f1296131c1a28343100e1edc2048c5683070f940e88ace822b060c08a82ef109e0ffc1bd82d715cd07460e88b5e841318f465641d186d601a45de83290e8e0f9427b85350eb21d544678319066a0d3459686610aaa12441338451083a082412a81d1003209941f08605109a29845048a5713b6270c4d382d3171d2136429888113ea21344fe48818ee6299a429c9c70ee627521b5c3e506d62b3a427ca0706ce2e6a1b5cbbd06520f945af82af8bda233c18c85770af2220457688530022003c42782af0c160daa5dec3e5180a2b3e5af8a4d8e8e13dc29a8759069e2cb42288bca86530f941948b5e898727dc4e3897708b20e0a089c57902250ca629a84c284131d1c1048329149a146a426c9ff132626b45008acf138d0dae15788930026214c1b5884c910b01d4110822b06550dae1b58884977708c40d34ba58086270a5cdca2d1436270416b898a91db091c36f482d8ed2271a074c893111e22840748aed109a20b4476888092bb05d44ff482b8ff22012261c74709861d622eeca691826270a274c26b12b90ffe3b2898686f71d941bd420b8bba08c42ec411589d2276a089c3ff02260454105805e87ff019403383fe8bdb1d1c29a882b0bda0d3c5968419157616842cd8be509f6059a1cbc63d072d1a7620f869c83ef09840e081f69123279444889fa97131dd457643e58f0a236c1f24b658dc21b5c1248074872f0c341cb4b3198c627b24cec9fd139e2c344ce4acd856225445ea4a0f93ca283c4fd897f136a0cdc3c6448189020a4a3ebc7d7031d2a8628e8aa10a2d0b4e16982db131d1f0e16987c294cf296c4de89a113e30dac53149a5833a176a1acc23306b10c6e061831a919f2e942f6478997761e2245ac05300a21a72454c05103421292319c633061210b2107cbd3041d1a4e3158b3089871a4c59643e587ca1e12015c4c300562ef45b24363806a00c401983628bdb1d1c454875487ff0ffc2f643e58e260f942a0c7470efa229c29f8541165a0bb43ab472f91560a42359c4f70c621c92274cc1d13b1020e04189ab13ba27cc2748c8313e113a646789f281072b3404186b316be033c2bb862b03a713dc22a8725088a2352041cacd010627fc5308c9d14be320c0bac77314b5020e56680cf0ab62e243978c830a6a22345278be903a6296404184e91531020e39f85350eb2023c55d888d019e15e438582ff180a05d404144e988b21c5c3b088b1114a1c5c3b088b30fa209cc3b989c683a72fa45278a6f15de074c18c84e88e5f22d439789a50b52299a397c72f0e6a29d24d2cb5f1712033c2ad89a50c6e25924d2c45917362f3450389d904e6175c418898b100e32ac586863913492f3622c8769138e18dc6558977098e162a5cdca0913b613a41398cab106218e44038b0d134d2e264fa8a1d18e2320c4b64acd935a270c56689c10e7e14d43aa882b162608cc02b813101162d263b989bc966316ec5cd4aa789fa2602533cbeb14a91d0e641877c87cb0f943a1878491eb26044e78841908203cc3fd47438efa320c4e4458b84e631dc42043e5815a162c1f289ef143228ac22c8a5d0ab623d42d485b114a629943a18a6715e523d65398a0506c21cd450688b10ec22bcc3b986af0e7e14d453588f514c90f960568a4686830c045e640ad8b1602b41f2834094cf14d455343e594ce1cfc29a875507ca2cc452d8a61166b1dcc4ff4b318b5216c45988b490b522cd21f2c3e51256293a5a4c67f14c62cee3b98a00966b27f43b98a509663295c33f8a6894cf299c63a4b058ed2297a533c5770af22d7c2d885a90b4e0a345828b25165619dc6208a66965713dc31b872508aa0c7437085db002208a40f581a2964b16a46378a54960b2bb452b8a690cee0c721a0c0ad0682284c51289e914c2116413687350f661fe41368a13051a27fc19b878d0ee61da44c18a5b14be13ec1f2899f155b18e46544341815a0d044f9828d13ba261439f85350eaa1d641198355026227cc04589f18ee627b24c2c9dd119f1da44f843418b1602b42ad83410e7e14d43aa875904660cd41468355026204d44678984953327dc3b98a28930b)) (q (ReplayFast.packedGroup 6 0x22f461c441f851a27f44fa818b08b20fe657088d686972d244d642dd8866284213dc8090fa216a416e4239944627f447a89e68237146453740d180ce046c068422380d20de2053c2ff13b501fe1a587410eb201fc05381778a76044a03fc34b0e821d5c3ac841f033209ec00a811904ba015c4aa807f107d046602881370471029e1a587410eae1d6420f819904f60fe4113868100ae029c09b81770471031e13d834b0e820c2c063829f0542044c04e80990232088c02b8757083e1d6208cc27b06961d0408c88cc833309ec1a587410eae1d6418a87530d2a04b4601819911c51dee17181b112d11af639b88888d0f19fc2dd8b98801f003c57640378d0e132a007c893001e1dbc35e401b844207ca009c52108b61f52008c4550c760fa2007c0130022003c01b801a8d0f0a6c34347438fe612aa01ec26d16e900de0088013001e00f401b812517922e244494583883a01545b2412589ee049200dc01b11261dcc57641258c6e0492264c011001e004c264801b0d7a1dac57644cf8a8a1262264c6bd09820044009800f0992226426784c50f4a2f22264c6bd09820044009800f007a1dec26487e708d2196a264c7430d7a13040098011001e037c44784c90b062912447c4c10022004c007803d006e223c22a83e28f4b1e94450488f91f615144478779112523ee47d858707b523ee26080110026003c3d2ca450f4a2f123a1c4c10022004c007803d006e0fa422a87428fcf0044009800f007a00dc26484550c420fa23d2c76f11251d0e5e48aed0eda1af2273ca490b121df2259c4df077e12da060c1390aad02f62738045060e030405e87a50079033e38684b302a6033a01dc86505fe00ea359cb610c011ac602383ea80df01bc5bd80c117710ade15d82b710262c0c1ad879b066e09b40c0831f052607ec0448bfb0b8a05fa2efc8b30ec1171e4ed8a2f143a263450489f3098e210229ec8d500ce24fc28ec59b0b4604cc0b341d38e121c1c27b863108aa074c3598069088a08b422083e8895f0fcc358864e871f016c09c85c70bbe176c20d838f0fce015c2ab82250e7a1972202c4ed17690ce60ff831e864f0cec19c42af8b8a0dec20280630a79082628e89e4807700ec2728ab88077082401d83270efa09ec3a088a706961d5c1768c03025a0aba193c2090076187c3838743064e2acc47d8c8310ca1574168890707be28844fd89cd108227921efc9070e2e0f7c5598a31121e271c50489f70cce09cc5ac83ad095d243e2ae812710821dd44ed4907931a25fc3ba897691f708243be47438e86130a2cacc1506ce1652427c35b06561c5a261c4c3109e282a38bcb710e2e305a476c94317fe0ad234cc45316c900ee30f87070e3a13dc01d819916ba1a243be44c3909e1a6201dc03b0e0e187c56c89650772130a472ca3b0ed227e246cc76916391496503852513e918ce38b8942807716e430f8707007609fc31989650e3a130c27b83c9167e1df2341c2970b1d130e2dc86830985233e3a0854503b522464e68775138d1efe398873314691a1e3ac86870b01085e2bd821689971d043ab8755069a16021a2c787068a1e5a005c94b09961efc005438b8716236402d8b808c4f1c1c313871e910f2fb42464881888e29a234bc0570ea61a5a427c45b08b2287a3d2c01903261e940dd8011109e0eec546484f8072034c0dec193037a07d2426c6fd0df213540e281dc88331d5420c85a4886f10dc22185a28ff721240258bae8f3311b42378886869318c427883488eff01d4121824706551d1e39785d904920f5436b472f995e1762363c45b14791afe3ab87550d371524047452f8e4a010e18489c300861c72208c63d061214ba1d3c92716fa020a106c5bb074e177c0d08199041a104402b467d826a1d4a336c9f7098a27d2333c9c713fa25dc139850e8c6b19f448786d88c5306842ed45ed8c8e0c7a2f4c4f90b3516562d589fc8acb0f3c2ff454189821e6229bc7fd100914ce489882f07720aca053cc03014d143e4fb8a010a1e2aba28eca21139a290c4fd897f147e09cc39c87fb0a1f16ac12044ad8fe612b2261c5b90c2e17ea11ec891148106263db8b030e5e1222059c78f0f2e001c0c480b30479127622b883083131eb43c380b3031112462dc8b1488ef0b7c53c433986721e9a223c7390b56017221cc9dd18a626b21eec9cf13520d644c841c38c52070a08bc75907ba1d52088c0170222045a0afc15f0a39104e180804503ed01b64a7806d12990b764ce89e684ab09544db42d985b229dc4df41958c6a06520afc43907262a82005c15f05ba002a12ac9cf181a0952202c5c30b8a01820f8c62903e107e612184048337098c0cd81f88813098c0fc82310db50ffe183842c87bb2c7c5db41db83b61d62088c11115410dee2e185c500bd0dae5328a530cce29c21acc9030efe2eca0e1c1c30bfd012602d8231009105764cf89e88253057434d408588d614ec094875902ba021424e434789e218f438e43438c622c02199c9e113be2e144e2838312e90ca626189f4864f0c2c48342ef8da605a216bcabb11c90b4e1dc8600855f256c198420f841e0cca14bc249048a17f2133c5950e39095651189cf12962602127c0f5008d093650e8297145d082630f82088227044c1b2808284131c1c33641ef88ee11e401d4115819e08d455f85fc8227) (ReplayFast.packedGroup 6 0x5340aa808913e62a841368337147a0a4c3fc8c5308c2116c5178a1d09b22e320f8c1c50c46135425e815103ba2ee42e281c50c4617fc345800f04c207dc0f883d117761b6a1dec62305f621944268a7314121e0c3fd8a4a85a7188c38781c50b860b4a0fcc6d70db2113c20781f90cb10e060a38145059d088e033822285ab295c53089db134e0b54135844907022aaa1d3c2730482250a10ec657087a1972021c47508e6017a015c09f02721262005c63d07fe270c0058a1d09e2228a005c63d07fe270c1ef8a4b08fa0874181830d0086276c4c68a0909ca024c517800b01621c5c01581130ab9087623e821d02260e9a10ec47d0f2618f41ff89c307be0ef45258a3d0aba148438f870b063208721ffc63d061201fc3c989f3145e189c18c88b70e4a1c7c530898d13b6130427884f70de62dcc04184110aba28c452b85a90b150f7e27b88a2877b18f42608bdd00861e4a1bcc88d0d3614ea195c331065605341bc43838226154403f851f077a1e14468828f0986109c1ef89cd06320e0a1efc427077a1e1414788d10632147c089855100fe0f7c089855100fe26bc559851f0eea08721efc9f7135a271c2178976878321843db845e870726d4510897f17ce2a941c143bd82261574147c7090c7a0a3a118ca611412276c4d38b0d13e506564ca8a11142616a430585d2832311bc236805f0dfe0ea40ca401b8322006c60f41a58b860f04051cc0b0af6196c0678c0a80c7028c2a3849880c308c40d2405f80be018c030800e85cb2bcc2e08a730e7a314435d86230c6a30ec2c0892a83371c3c0e28623033508765b98a2f049a2a9410e42398d861b0400741bf877a24ca0cdc5c1177d00762b084c30e2e2be43898ab30aba08e409384270336224464d801d037e24644ab89ff13f616a447741bf8bae2a5a0cdc55d0986187c383886505a20f7c48389fb0bae2732086c9e104e6272a079c6f10df62a7203bc2fd021901be37d849709320e940518056800b0b944e386f10df21c9c0cd89ad04d628245d78c3b1092230439e873f13ba1c5c50089f900ee27f42d5800513ee11842b48831100e22c4319876103561a8c357838913fd0016424873d140201dc4fe85ab0e7e27e461d8baf000a066c4d689c704d60b94393806f160620c422d89f50a8a135c044809f05260bb4578406f800a30ec27188490e7a28045d788c10e2e277450482e5138e1bc437d86f90e4e201c4588951015612e42ad87610d5e01bc4ff407790921cf45008c3b175e230438b89dd141200140cd89ad138e09ac17286f10df603cc4fb84e3037e201c03b87e112a106fe344873f13f21cf45008b03037e27fc35e845b13ea151426b8b270eb906fe37d86f900dd03ce344873f13f21cf45008a09138e09ac39389571232234c230856900ee2c0c4128a8b0d7a20c44ff85b716ba06041488335067a1d7428f85050a0e0fc458c40779412271c3788727100e22c4319876103561a8c357849113fd004627c8045002100164bb819b135a271c5048baf18762124460873f0e2e27e407989f7000a130426989f50a8a135c22a8077179500164e3819b135a25dc504884918762ebc46087170e7e27e407989f70e7a28044ee826b05ca1bc437d8727037e254405584df097212ec2ad83ad077e27fc3578761116622c44378005103d06fe403880f113e1c54002c73f13f21cf4500845509be00144c981bf13fe182435e89fd08b62ea44fa41bf8de21bec37c885d0e4624540df87c8800b18140eb8611008e00144ff40f3899a02c4079894a83370b944e38713033625dc1ff8993062228245d78c3b1092301c46089f913ba1c5c139868313ee13340588aaf01e703cc016468388aa1bc437d84df0d061ab42be85a3028a12e2356c00f0af61472341c73d140223044ee80650a1e16942c0874f04be1b7437086c30c0a1dec4ff450f8dfa1b4c0b343ff833625dc17289c70df21c9c5d78c3b1092301c46084550e7a0a744fc89dd0e2e28044fe82730b560ffc287868313ea134c22d8831100e225c31988e903561c8c4ff46838a8a135c0518bca8a1f27dc230850e87ff137c44c850e853b1a2406b419b975e30ec424819b180e27e20fac6830459066e37d8a09175e30ec42480a113ea116c0cd89930df602844e388c113ba09cc39e8a010df21c9c356877b053a27fc44b8621106207d42d583fe8d5b264c37c86050c2a07d41ffc8a913f90a7617289c70df61be43bd871513fe01bc33641f588aa13e42c08b650b4a0594176419b938e23044ee82730e7a280450482e50e4e0c1c1ff86ef101e18cc4a881ab0156011431d84f910ae066c07e81f505da160414e875c85cb29dc5d78c3b1092301c17240a1814213bc26742e593f228244e38c3114ee0b941688727008a1ab4503873d0e8228044ee871707fe09cc5d78c3b0c7613e44ac885708aa066c4fa82ed0b02116c36b859b0fa21a8c2ad85de87ff1bf437c85b10b5627fc4fe861d07fd02f61db80bc8ef72b7c55b877a91431cd4504489988c2116c4fb84d913e9224e018803312a62442447c5450eb10d3e3a084cb0ea6152c1a78758911315a4623434386920d0a41fc5bb0cfe1cf43aa85d90fcf106c06c47d5930e0c644d047a58f1a13a44e3453b8e7a1d642a5825c88672dcc3d987f905ba27dc20f899285bb0a3419b829105ba))))) (q (q (q (ReplayFast.packedGroup 6 0x1fcc40783290eea08f200bcc03023205e44b0401580120bb409b86910d0207ac02d868f0dee0054086811902be0a8400b8019008e1c641d58256821b0024348868109461c240f586790a5a1c2c38386f705da04dc096805b0cc20434261855d03d602a652780a8802b00243488681094607ac33c82ed0d1e005400486910d02128c38484c303d619e4296855d0e0e293c38586f705da04dc096805b0cc21134054810d0232057c1508019008e1c6413283e6821b1c24261855d0e161c1c37b80d3065a0cc41ad81fb021a0b544e1410d8f7e1c1c527870b01f222cc45888630fa221e408780fb021a09ac2248990821b26ec587865081f71c1c4dc826b104d03e6384855d0e0e1d8407786af191503be50087751485034e5278be915461f443d986ef11661fe4407871702ba08c411e87610eea1dda068c36d17e102a628f83830632002c5f48ab3002e2a8c3e887d311661f7c3f98c59066614441b68bf1184d005e18482a0802b1c24261852d0aba1c1c38586f7026e04cc096805b094e0f541ec801700321c9408c8ba5002a0e0c5568ab3003a0ffa00aca4f061e03ec05580d302a21674551871717d207543e987b311661fcc3fc876111f21abc0ae400983d61d543ab8335027202a400a87070e161c2406880090836015c5968225045e08ac55187170dc21b6459b86a301de0a1c2498545092a157420781cf0e4a19741688ba507b22fa4364876103e60194459830f02d21ff4404852902f602ac56640ef883601cc22a855281a3005438386f701521d543ab81390222015455d8c930a92153420b86d7049209ec03f8b6506121c94260800b01a20bbc0b5806701de1b2461082a281a31c2c3aa87090a921c1c37b86f5191601fc3aa853f0ac215242ae87170d461d84459854d098607ac068810d1742288a068c37f10720c2403f87550a9a14fc26185490aba2aec3ab81390a3e12ac25480ab075a0e64068808910b6109a068c249054630840c981ed0d92017c07c80d084f704e45b2838306a9044600a87550eae04e419a8057011e2cb411586e108aa04420f7ca250ad228ca0eacaa30ffa09ec0ae41cf87a6075436480191079044636c86a30e162a8c38b87090e0e1bd40f581110aa61574278872509360b445d280890ac21d8445987fd1012073c18c8891052625c44d685c91361073e551815d02f62aac149898e82f726a44e788fd13210446383828707c9005605487550eae04e438f871d056e0b4402b808f165a08ac37086d9166e165c35184e509fa13c41e782cd07ca2d643618601002a044438281ef0bca20dc1874111857205ec145401583562fa400a8b9708f204440e787170ab6002c3b088b3101223b444840a98eaa1d5c09c86f30dfe1c7415b8057011e2cb411586e10db22cdc2cb84f101520f3c16683e516b208e4361837b1636044215bc13900aa15242a6841716ca0e0c585835483d718ac34483c3056e1bcc37c871f0eaa1d5c09c822b00ae106c20b8afd03d62d9215bc6890c5617641f186f1056e1c721f1c7e70ea90ade1e1862b0d12176c378871f03d60ada1e1c6890c561b841f183c301b21bc4397871c87ff270c4b889ad136626ac4d889a90ad221021f1c6890c561b8437986f90e3a1d543ab8c930272015c1ea822f15f90f4e12882450db10ade39782b70bb50f363b98992868b264c3b789a6853309240074027804e06341a28298877b15143ae414b8d6617ea00dc3250036142a08ac1150295020631888e10de61bdc103808106a6057a169c6bf041e0d4c3a942cd8eaa2d143ab42b78e8e09fe114807484fb16e4475423f84fa09fc02f403f807e0f8a106c58116ca1d74229808e8333066439e867f111a0c5400481390419083e3ab87590d2a1602103c6950c51069e2b4876082bf0c2c3ed414d8b7619dc5a1414b8e7a16ec33f83150eaa04e402b822f1745045639e86850eaa2aec20d8686810318c434b401b9046205a006c62314ae1c3c0cd81c514d216ac169823f077a270c0f88303060229cc4c6801b059e02ac0068b8b019203145178bb9099a17fc1d6808113e62fa41368af3014a2dcc2308287147902060e2862305a608fc387801b059e066c1de89c303e20c0c180898d001a2e2c0628bb90bfe02042e286f9041e2f4c13081a703e60f442c7400d847e1c3c16780ab14e6282430085fd075a08e41c080cb0296054c0628a2f00be133400689f30f06292c57984550b421d041038580801b28bc52b8a690b5609b439c8af3014a2dcc2308b2108ae0032052c4ad0fa5006e169823f077a07c4504830314e60c041688a571386066c53485ab038a1c3c311835b057a0ffc30085fd059a217408a86a315822f040a689f317d209b419b82b7082210bc0af879b05261e540c08089143a2fec043817f0422006c1e983cd0149057e1d68a690b5625ac4a288ff0ffe1fe443e83fb06420c7c3bc820103fa07fc53a8407147a2c840af440796961194280850308622c64203864e885f0cdc136835b0fa21ecc40a87f9063e1e6c14981fb030202240bf8bfa8823282419b826d08ae1f443d988150ff20c7c3cd879503f6060450e817f0f310ade13682d1093a0ada1ffc2d3047e0ef40f8830314e628241688a571386066c53485ab038a188c37c86ff0b8a1a2c1ff800f04c21e0c52584550b1d0ffe5348bfb06ea) (q (ReplayFast.packedGroup 6 0x2065368a0316ce296c06a84a1010226f409b8bdf010628dc18c87d516462a7c4ea81b114de26f413587330f3e201c41886bd0b52298c08a8a50810312845b38a5b010229442d480c713da0c2c27e8319055621ac30c8b310dea1bc4403838b00e628c44524137967a04dc528828d16ce296c06a89d506321f54636860b01de04e63a08139069a0a6c340875482731d642a7825c826f0d245b5413386a6245a096c26b03161ecc415412784d6062c56e4113822618e409384ed0e4a049c27681130c720c34184840518fe14c430d8bf50e3904ae11c85fe818b03144b989a905d2271a093c083010a0d943be411396be021600080850106043e1b28784810b249c39f808481f31c9c07c872917d202160bb811302521d6427a8b2d05ae021207cc7bf14d21cdc51e40ef8002280c4de80ef134103ae4d6826b01d503be4f88a6e81d7264c3018a0081d3306c50340d383320452062cca7193626b2052c3f30f95000631b800080db26642b489a680d7039c162403b86ba0e9a00eca2f08c228f200bc9c314ae27cc50489a714c228c401e4015944627844d889f7132e00f451240098ac6151460c84ce80030004378871d09e20004378871d09fa0022009cc5318f1002600086f10e3a1c7c168873d0e821cfc39381eb09ca19bc261855d00120bfc38b85c7002a1dd4104400980021bc4337871d09ca1c7c168873d0e821cfc39381eb002e002459089c314ae292c088898d134e004c50e40178de219bc38e84e50982234400e400985a2321c05280e8800307ac00486790002229c5bc801700761c7c38e82d100d6139433784fd00da2fa464380a5024e031464380d31392109c136845915c222f2074c0c501a62724261826d15c20b72069c77513c903164d6899313ee2774136841e8153019c03286c880db005c0008b7900761c7c004871d09fa139403582d1114e19e40f5806c8027062c009406d97d2270c52b8a6913e616ac03640a58b5603ba035cb010077005c00482ed00021d640988ae916f2229c33c81eb0dea2d6c3858aa30e0e293c38b8be90e1201cc26187d10dde22cc407806b0461005e00482ed00021d640988ae916f2229c33c81eb11a22a8c00b87070e122fa438b8a4f007601cc26187d11166002c035c08b01f100ee37a8b5a802f0d1c01d801708ae002417680010eb2229c46886790e3a130453e8b7902561a3c0f5806b11b60072043c08700bd01ae1f2851b0a2e10ec20185c3157900ee00b871d0002229c004867909c213b426181430af2020c2bb8267007308e41c3800e802f19bc00480010eb2229c46887170cf22fa438f82d114fa1c745bc8aa3066a07ac27284f1001603a444880170ff21dd4507401795462a3c3d9813904a9005633389dc8003002417681370d221a0425181eb0cf214b402d88db00020e0c46880150e3a005c53e84c100390056468855d098607ac37b8707015100060f580090cf21a4429684a311b61a0400a86d505da04dc02d86610072000401d8917088a005c38c807500d2235201dc55d0986147c01d80a50e3a01ac06940a5814a293c26180eb138628f45348737018903ae52784c30f7e20c443680c5136e26ec4c789b91352182c56f40c5818a28fc5088789154d03163d58ab1018a30e40ca40c58fa61f7c3d58ab117ce03142248c98818b13f44b740a5945e26c45058997144628944e58c95144d01ae37b877e807709a43bf8aa2800300e43858000807307ac00486790d2214b425188db0aba1a0426180150da20bb409b812d0a3e1c1c4328ab90076150403a8247048a090c14b85ff00d6169c37f87010b860abc1d6810f010e03ac0558039189a12a442587c718ce09b44e44039814a26c45058a2112f62db43c4401580121a4434084a303d619e429680150e3e1c742608017007229f41c1830309ca0076261855d07fe00742e3406d84da10ca01cc039002a005c000871d0e3e13f41874001801219e40f58a4f002e1c74260871f05a21a4434084a30a5a147c3308ab509ca03143df89c9018a32142618c8b0002264c3ba899a80031574224860b10be219c4348ad102c220843d987c5000606bc13782710002049c03684a9095608dc2b8813d0a0e25f2062c9c3134e295c5308289049900e600a871d09ca03143768269001219e434884a300b60bb409680150e3e05740af810f002e07ac0d4871d026e04cc340852d0d1e15742bf811102d205e41dc83cf0dbe163c11c85f90bee084401c815682d313041ad82bb02d21a8c367876111660dfc093816b095104464f9826d1385031600486790d22016c176812d002a1c7c0ae815f002e1c7409b81330d02128c0f5852d0d1e1394261810f035215742bf8c87022205e41dc83cf07921b7c2c782390bee17e410881570a6600e60bf80c5007105e62428179126617fc48d86ff055e0afc04341798d9e08e4159815707220afc300411189820d6c15d81690d461b3c088816b875a0acc1c88600822304444f98881145d04460888ac482d3159436f415f85020cb41ba83310e9a0aec11c817d0bf9057600a80170e3e2d9c18741398b56317a088c6e315ee2db200bc71d0e3e00243488681094607ac33c852d00b60bb417f807f161606e400b410f93c627ac39d8a34802f00ec5f48a4f09ca005a086c6c71439005e2ae84c30b8e005c13487d30dde) (ReplayFast.packedGroup 6 0x20c07c804989861dcc42980eb13fd0066029845109ee030400c871d16221bc454a8b5e8033016c0238053089613dc06083650e3a2c4437986f70de21c2402483e704ca006410580ef041e1a7200cc01900b6046403082a5050e2322024c6f706ca016c22880f501e21554077853b0756012435040f580b600641d183a10232018446482a481e31bc41b280f104060b4c25340f188961144078834301de020c45a855681e31bc437985850d42303c20088c480a713dc0298047027e147403380f080a7076c0608b5f09ee1c94029859b0b4a093c08d405389ee1c946558211174a1bc437b858d018200fc182805305a2016c2c085350a8a152c12e820f044e130c087884f00da0cac034806501e2161c07a85a280db293c07c81a9002a06e40a083a700da06c40f7405389ee1c94060805303a6166c2d1824f07d60fa41c6871d0de61bc45af854501b2129a0e9c05309ee1c9409f8047088a03d42d28b8703a6076e383821083a7030401f855b09ee1c940a782110b1a132c29a85450de61bc45d28561098603640d7c1b90ee62dba0a7c0c116bd04fe27b811a80a713dc39280c100a60fac02380f50b4a15245af405380a613dc392841b082a166c5e580f5023724fc078c4f706ca1c7438488d4818318dc22a811b0b06046c07881af09ee18dc39284550182022c2cd80f502c6059449f8125001e0e3418e80b90755030608d80f109ee18dc39281af060a32ac22a80011572236c33780830de61bdc37880c10aae01440b28b650b4604fc33b81db045a10dc364413f80a22d9439683ab06fa04fc00c893700d22ce41118884827f156c261858700ca04fc11680170d4606e208dc7f108aa13dc31b8725035e095c07a85a3087e156c2d280f1060a32ac0008ab911b619bc041892f072a1bdc3788ba50e5a130c2c3801900ca05540a78b4f045a1a8c36481b9023619ec2ce41b98e2e07542ef40f1835e13dc31b872508aa19bc37a81b9093603c412b41b98cde1bc437a86f30c6e136c10481af09ee1c9422a83a1074a06e409280f101ea101411d85a303a6076e03480650b0d074e11684370802328436486d1044219720dcc0dd00d2110411641af88aa18dc27b8047024a0fac1c68283035e0eac10484db0a7906be31b84f7035e074c588411b88aa0c7444286e0814f00043be402781c229a4537811b14ae198c0138a1d0f0a13b40dc89c3022e06ec05381a90ce228241ac89a6822f1514378823d03b6045a053c4ed114618142a2872103761d2c16880a703521bec267849701120e6c48f886910062f5c14941b98f0a009c50e81b904071514378823d111e1afc20e808e8373009c50e878509da21ac03f8a6f0e420c241b285188237009c1a18a1c804f1e1423e8203054629d451e810d023618c452b810f14de0aac4e18a690cc628244b588ff128a03e4312863d14c2269c2ee844905ce062c602885f10d2263443b88030126232c0dc83f507e2009a155c07f0c4a18f45778518814f06a413980a70221046e1b284f707be002c38e89c30e1601fc08d410f8f0a0d9408742a3810a29d2087c2ab021e0a8a155ca6f021f043c52c41bb89da1c842a28741119e223c3a5849f03762cb2154c8610f6e221c2ea414193a60f744e340af815e0502151c6a514c100de39e80368537172c389893b0c120b9453042978e621a9c46542958c221af454d428b8ace15ac3d84289956e2aaa143c54516bd06f650189a1007a296a0ddc0ed0831064e2768724817b2c2429e4099876e0eec02284c1017a03f407f809902c6064c0dd84c8817701140de845509f22a241f5838d013202ec07e42858e2215f4362428380a6114c20d8bca84f7115457f42678c1609ac0c582910ffe1fe44388a8f11761d7c555425584d62b8427442478af615f4007423f8c4607142ff41f78d8208fa0e1c1c50d1604f431084d5097a05440078239048e07dc0e183d10db5093636c8b370d91090e13982e3018d08fe310844d0dad08f637a8c7c846f098c57f423183ba0b1a10bc4e30abd084627d871c841313b455c41f389f60aaa0d7c62b0e3906160c281af178d06960d289dc83db135c29d875503d704d419741cf838a1c3c09e82ce837309c40468294835f1b9437486ed090506a64ee89f3034b26145998773000227b203ec5c30b8a01f20ccc273000e1e2c3d88369067106563fe878c81471bec37c83bf09be028a0c3c301109905f62718b5482f716c444440d18e6203420bcc2a90c6505de1358be082df08fc485416b8c221dea0b4c5b1095d057e154859482bb0a0c18d415788e606920a1c545111501de13c8076827b20bc064c2830279017e064805e8137026c02f40998132017a09ec28500bd04de29289f8823f027c2a383a9093d02d62b580b502dd045601f89868217130c51d89d9143630244c58a2d101a02c426385690e8504064fc845b13e903be33f867716bd035626f8216818f185441d408188b6285a01fca6f17b60204514803f055a26f201fca6d010228a41cb89a114060a3438484fd16ce296c06a8b230e3a2dac4ea860514a231b4077826b0362031c4af89390626047c1cd8a6d0e82062c2d482e70c7e04e450b839f0202047438d809504ba0cbc3ff8ad3165a1d5457183ad082e00fc0ef410192be23cc3c786730f462b2c020810a818f0b9c0808385030d))) (q (ReplayFast.packedGroup 6 0x118430d89ff135a27f4062897704d616a405886ef01de09ac00586f10dee200c40782930562254419a835b065a06a2089c07313f103b6000852b06ce000407680f38ed2297c52a8a3b138216a4230826b04821f0a076c00101621da406f898a81172d7c04584ed0de21bd426782030a8a1d543ac81eb022d022e27686f10dea2d7c2678545041e19f43aa4085918e2402039c7090e0e01cc04280f3002e022c5af4085810a1df45af81130181020604080ec8007000c040828a8333000c0408198814b020400180a483db020419341df800602041e041db8006020423140b38006020405941898102000c0c441d5810219ca0e9c081000622aa0e6c08100062cba0e4c00301022c620dec003010222ba011c0030102008a091c0030102048a0dcc003150106be00180811681064600180810f750576001878a829f020400189d0800f000c003414d80061e1a0a0c00301022a1209fc00301021ec2094c08100061eb2027c081009d0496040878e81bb02043d340ad81021e5a051c00301021d6a045c707014602b404540a381be1c24383807318fe028c37a8c2b01ba011c09240ef8e1603bc4ec800b0002214a077c00b0e1620b206fc0ad0181028e2988072805f294c50c8a5d0b52116c01740838c42028a037c34505f21e044bb403589f20722019c54309d601ba018c017148d00be4f78a051346202c4eb4019984627ba001c1af1232000c49487751289000e00183651261000e0d780351242000c06f892d0c160a3c4844003806a24840d780030b5200644964003806600bc61a88750006037c4968031027e00c461a8875101e06bc01a89210f260b441818892806300d449081af051e06bc4868c3510ea00d4490890900622444272886a806300d449081af055a2414407803300620b8415a80831231037e0d780350032248205ec71106020572041c367128900d64a28141010624942308033006200d42b484b1108e21c457a8935017a24f43068609127224b43b18129128102f60de80350066020c4928461006215a4258884710e22bd449a80df017a17cc2d4814f03a624b205ec0350066020c4928461006215a4258884710e22bd449a814101be12842f186a30d5624e4077892d0c16242427b8455015a1c9405e86de81df16ec0778693029a1b5c0fc844f0e8a103c32a414f8ed224620a0c083124a118406f8033006200d40a0893d029e25040dc84b1108e21c43c885ef0be224b42d886a3126a03bc4a286ab12721d9c0708928829f050449e8083124a11840188035000224e40c88935029e237a0c8c083124a118406f8033006200d441f81908283020c492846101be073448e84c506c616c42d48935125a05040e9c83f128107360e689290eda25120e6c083124a11840198031006a25142b487630ed612c44a08939108e1514495887115ea24d2041c083035f24f44a2876f1231020e4a280df0bc607340e98939035e016e04184ed00b5074e0418405011214c4276846b0002064c4a082d10e3a1c2c488808b1866243448c88930f5e23c2045c0830a6210142768455011604bc5e541cd928a06f64948771127200043b38940835f1d944a040df81be24f40d78637127106e62b4800a835f00d40198605037224b43c888730fe6037c49e8031128a1d944a08085035d06e606f8631127906be49284610ad212c209fc90903be246206fc6050bc600cc01880350e26037c4928461027e06464968791029f21cc3f984b10ad2251209fc62d027d05063b18944805716fc2de802a827f24e43b58944827309e40e28ba705f62e440ee807d054104a639e85bb1429046e51b8001147104660b185a4821b06445bf408192d604344b5808112ce00044af877312ad04364b1876f12ad040630a871481eb1dcc00540a7844a160200ac0570a862b6a005c015002e002c27b8b5f014e0052079c139124d03c627180f281db24f447b8a8681c3115436b40a78c7214ba040c9570ed225aa036c5af04ea1eca030c70f039a30dc164402b8136126a013c22f026a015a00ec9f700560ca200cc63116d1005600a8017814e1e1200ac0171386005431b802706f22d7a00bc0150c6e009c030836509ee269c1468a0905ce038402d80370352005c00e8018802f0d9403080150c6e0384013873d006e13dc02d828d180a1d2c00b40618c62005200ec0c1004e270c030801d0c620ea40778ad680c328c439681390351007652b8a61134e282401380e10a8a04e439e81ed0352007401e405389ee15143aa875d0df6133c24b813507ae2f2c07685a48093030400a86310c4a06a4518805305a20064591804912b9014e51b8a51137a02040de40498ee604044fe8993135a16a40c5826d07f100665188c6d002e0d2c00c8335066e214c29d89ff020203aa00bc10d002d00661a5877310a627f44c989ff0b52099a00ac0c109ee1c94168805308a200641b2871d0de61bc43858709029e132c35f805b01b21d543ab81a90e2e31b45d285810a96151439a806d044a130c0ea8429002a22cc35187730ec200ae2b489f88033030400c84f70e4a0c1465582d106ca1c743848ba500c22d7c384803f00b600ac01b80f9022e012202dc129010500ae0d487350e121bd401f806d0a760cbc02d81650056167c261855b035d01b638b8709021e045c261806c80c3030401f834301de) (q (ReplayFast.packedGroup 6 0x6320f8cc2f0015071649d800a800b00140c641c1828e2e7a064c239038902f628a8084809300c431d8413008a012422a8a89001e110421f86d7169a10242cd86790a5902c606180bd008605f410b824703820d04058824b04a61c0437e80c90726197a0e2c623038a1c3c5e783f70e0207c2058c71101860c041654001800202c210ac00117a108460008b4680ff000403f40e9800203a2038c00100e1082e00082d881830004060401980020062040c001010108260008c3e840700045c94099800202620fcc00105c907ce000836a83df00045b141eb800215620eec001117d06ee0008bfc8363000457941af80022d4a0d6c001175506760008310832700044d1418f800223da0c6c0011409060e0008a6482eb00044eb4173800229aa0b8c00114e105a60008a2a82bf000450c415d800226fa0abc001131105360008a5c827f0004529402f800200ba059c5ad0b5e02ca09ec105015904de399850c8123134c244848b0122076a099c00111ee27bc5328109020a044a04ec1c50e1e04f42dc8230802f09cc120881a8003000400b405180a2027409940a58ca20294327401d820e0c8a000c01d0001046e2308c770955045613681070fa231aa005c00b14e5044e1fa83f10225043e17587c0821b115426f851c81ff1f640c74085947a27e4042876f147103ee02586f9053903d622a862d0dad03be16181dc805713cc01540e996ae3152058c7270d4608e4562855b0ad203c451540a18d122e5430b81a1041901fe5bb86fb0142291a038ca1908b61af202fc4df0e220efc310883702ae010c02f84ba808f18b41d484eb08aa016c1f5819d008d016e31683a909d611542a1810d0d6101561f885230a09014e02a86988093058c05f80fe803b00745ed800a803b0074337403f87ea0fc40fe8112806f05740d787608003002c08d8001003a0d9427b871d0c6218f401b81f3180a00fc05880010016016c1a58049003a1c84168871d0c0a03bc042818b01ea234c4e38b6f13fe06c4135842501d221b45008b03118614ea024c3cd001500de08d801d09ee1c7431e800b000200dc1e689a0806f13dc08d807f15de007438e863d0c621c841b2805b001600040388a5114b6280c4de8037035201240b9866100a500de000807f15de01c44de84f714060d9452d8115006e298c00e871d0c6229440878a4f0e420b4412d860500b603bc042800b0626132c0dd8661142e112422d809310be21a456888770f66200c40881ad0c9e1944138818d02e20fd400387ee80e300dc03f800b00e22cea01bc4f700fe2bbc00e871d0c7a1c841b2805b001600dc39e874b009101c600e84f70e420b4412d8aef0e3a18c4302836500b603bc042800b0b1200041a580fb04de09c413681a90996198405886a71766217c430887711060a5c56183f307ea0fc40ae800710661fbc03882150d9903ee0058365166a002c353801d09ee1c84168825b0e3a18c4302836500b603bc04280b101d3198c5d9861310be1184232846715a221dc3f681ad02d203ea03fc365003a13dc39082d10e3a18f4302800b00020c3c03f837903521c5c07481750e2e03a43b98a6318c2268454889d481d3280450189c713fe264c13980e882372d7c00e866f09cd045e1cf85231171042e0de80ac81fb10fc1658155046903ee0ae83b4811b023404a811281f31b9c07e402b87520bcc37f802a81e71d0419840bb8c7602ea042c00b0e26021408d88e4810b021400540ef801603e439680370ac1033e5bd88e7078a188436080ce81db1a3c3ae40a583fe07f4052406380c62f2a075c6f10dfa2c5c0a38145059103a6144860e81bf11a426e40d38c5a2e0a039c2cb059206ac03940c180321eca045c007027d02163b989f8803b007400b407386b6021200ec08b001600744fa842b0016022c00e89f5000225b200ec07300161c4c00e89f901821dcc08d40c1801601cc472401d81e6022c03980ef00161c24385873301a60d9c38b89f701820d9c261800100fe00dc1a78a03135a057c075826b10620c64421801c81a7002c39980f30e1201cc04584c301de1c2c38380ed13ee15a406f800101f62dbc4d6876104d622cc4588ac506fe1af42d48329140227f418c80d281bf002c38480ed13ee01cc04580ef018304dc06089ad0f3a25dc06f80e88183002c06080e881db042c0768b5f018313dc31b8183018103b6085808b00e6002c384870b16be037c0764113829a02b2085c00b0e1201cc04584c301de000407d8773145204544de85690e5503ee000800b0e661c24039808b098603bc38386f105a601fc1bc81a9021e293c1398ac50ad22a62079c70900e6022c2618707142627fc079898301be002c383870900e6130c50980f313061dcc01f40f38e1201cc383800b03de289407784c70bae210407d81a900fe2c12076c7690215031609480ac81631dcc4fe408b8692022c05880c50c720c240c940c58182022a058c08b01be022c000800b0e0e31cc04580ed0002002c592870b018a02c42a1851f01160004039872d01de002c38386f10dee03cc08989ad12ee15a4230826b11ba1f441ad871710a216445e940f3800223641b380f281db00040058709106902c6045800100e61cb4077800b0e121c1c07689f70116037c383870b0e12002c07780730116000439684ed0dea126404480ed0226) (ReplayFast.packedGroup 6 0x10e0c1814d0b62002c1088031036208ec2a2815f08b6160410987310036147c0c680010cc2156c21a857b00860884115804f04d204fc334809711621d841ad83610fca06a204bc45b031e209405c82050352040c079405b80ce0354061810c803700c40b6801a803b185c6518b5c803700c400d85930ab6147c0c68183031e19840af805b047a091c2be873708b6002c0d885810426097c36e86e10d4608e40a685b10c5a04fc334801c80b7060c018818d0036156c04b8737015e057c0b484590b26147c0c786610016016c2c0804f042604fc1018669020a06a41b080b911621d8435186210dad02be018801b0b26147c0c680af012f08ec04b800a815f060c0a685b102be05a422c855b031a063c33087370016094c10880a90dae18b40f9813f0cd219ac00ec10503520d8405c8aa88037002c0bc801b003a013c02dc05b02e1025e3b48170809f172c0af816908b2147c0c686cb000200c40c1818f0e9208ec2c0854b069e002c39b8213035215a41b0809702ba0cdc136804f00860154323885510320c7a04bc04b03421be431684a4803b05e40af801b02d2116428f818d000200c40c1818f03e604fc101823b0b0219a4335800b0e6e15a4021810503520d8405c826d04ee09d445887610c861adc35a80fd10a2215441c8819012e0c8c00e813c812f116419d81ed024a00940a087b5091e02bc04b40438e6e1f4442885070a0a040c3208ac506b60d840d482810e822f4a00dc17902be147c0c680010062060c0c78661008607cc09f823b0cd219ac005873702fe1bec460804b0eae06a40ae833506c209b400d804682ff05fc26f828482ff05f40864043800200c433081b10086017c36480f48087000401884df00ca1604330819b02fa030c381804302fe12dc35483c717c5066e22a851c82ff1c4416781c704a2091402184b90b2e1b720bcc03102db15140d8416787d2110446a414987b610f4210412d889e110c36b4129889e09042d040878b6a021a02dc769031900060008031042a05c4094834f00b504a6000821502e204164608030813711545b2409587262e72027c45b009e149c082801b102a214419286490a15021e2db80208037116c22e87d10b6e191c32281c90035011e40a88b3008d000610481b100621984000801583b608ec3aa400183520634000815d066e082c0ba835d00322fa400a815f0306063c330845b013604b40a685b100e2030408a807d0fa2005c1d3886d0ff2022404a8815015606d40d9880503ba0c7c0c0821b0206190c04386690b9a008405685eb075e04a2043c13f0c5e05bc2ed86ff0e0216f4043413584360344023856d0cd204a43eb412d8136075c00a815f08b606a40c6800102ba0cdc105817506ba00645f48183031e178c005812d141a314c3e883a711621fe440a8805063e086c0b68669008d04b60d4818d0002057419b817506ba00645f481830406191c5ca831f030214dc40a409b802a057c22d81a9031a00040ae833702ea0d7400c8be90306064c013802f029a2e540c088050ff20fec2f68c52805f16c440540278326057c22d81a9031a0cdc5f48175027e080c096400182ea06a40c6835d00322fa400a815f0062060c0c78661004e07cc09f820300b608b402586690cd6002c22d87d1106220544598807008e0cd43ae85810136027401781790356000411484550c421b82000c6f10dfa1be422d829f033a00041c4409b84c609ea023c321063e041c082864303fe02b43b0856d0251009e0d48be9002a057c01881830cc2009c1048b5d008e064c07d81b0804f08240cf819303522fa400a815f0062060c013804782ea06340a685b11016116c11681b0804f067c01880a103610056018866109d6011c0f9813f00b6050c2118545077a230422a86f90df61bf457585a5093204d40d483a50742052400a808f004e059c11b8225045606340ae809b032605fc37086dd0bea03a2023c03109d6198401583a9008e05c42a28aea82e7076c3aa416f8b7e2c1a0a8c5b90c3a269209cc46916a1013e027887f0ce9047e00c8ac681a70c7c19281ed01a503f639886b50d6e19042848107020a0312069c107028100763988643003a06f205cc737104a02e41fa850481732094418820504ea072202dc18302e6198c09f4047830619940b9402b808e047c05c802a808f011c02d868d01a5027623b817505b6064a046c6f10dfa1bec061855f01fa2d5203ec26d12f1015e3108279013a1c3c16582c70d1602340a885b90b8601f4007816f05420dcc0e180570d1e0d5a04ec70f0b8a072c118405785f6066c04e81c3054e015c34f8353027108b60ed804a809300c41058947135a0bc44bb820905a213e402481b08013076c277822d0011095e1d6801082b722843ee40b38dd202ca057c15b015d015639b8054811b0af4046425389fe161a127c4ff0801021628980848497145c04242438af20212120c577010908f62ba8084847714d4042423588e20212116c46b0109076e39f808481671bac05941998e720662052c737014902661838098831306243e740af8ad602ba0bdc739048503be230817a802b13ac00a405588b60152046c2c101dd0086010808c806b00d41f040bb85fa02ea012c02503b5047e279811e844f1c3c56441bf8d8206fa026c05f009903c62be80f084470a6c00542178cda)))) (q (q (ReplayFast.packedGroup 6 0x16c4139880b11ba269c4c6862f08aa03d402284f902cd011e067820900ba23045f487170d1200243b781af034a27d44fb8005138e27fc2d8827308b2011c3578ac50ad208ea035c20b01f601aa067c20900ba23045f487170d1200245ca86170b7209f40c0839b07c61bf40ed8005019e03443b78a1d16e6276c53489f304e602844e183370f3601643fc880107f61ecc3ef831f0b6e16d424481fd0a460082050c0fb0141034634484c10376115407a801d0472160408c40cf85a2082c216806a80bb0824004805d149e02145f4809f1412287452b8b73145e276c4f98a61098a0b7c1398844813f00243b781a513ea27f44fb8217000a271c4ff827308b2012c304883104162a6a02ec20908aa002431080850e2e2fa402e8a09143a295c5b98a2f13b629a44f985ab098a0b7c139817b11ba269c4c684f9008a00441f583ad077230942538bc280bb188422a80090ede06bc0d289f513fa27dc10b8005138e1164025817b041626b44c980390ede06bc39989f513fa27dc4e3845b0b5615a413587d300ba031c3f983ad1326004419440859182082201cc1db04761d643aa82ed026204a42d0824300710206205840d117101fe39a81a880c708f411d82350109002603182090062230422a807f0a8a13ac004813901be1694067809f01ca1bc404082ed15f61fac1e586e081731a8c1d6823e80d31cec083835e801300242778545028611542d2816502c60bb412983bd00d202e203fc54509d601fa067c5450eb22ba421140cb80920bdc456407f88aa2f2c2d2812f02622eb2031c209006213ac2a2807f0096115437d8062815f0bec426408b84ee0c5c32983f507e6022a04eca0905ea269a040c0310a8a1d74176820880d7027453d818c807f1cdc31f8001031e193c01f865080cf057c22d87370c7e00040c787ab0fa22b1443e885106e2194405285270145013e0ba811f035100ce01380d10ab614e2015c3610e621d8402788b103fa21e40e840278066053431084550c7e019c101802700d606a4019814d0b021a44109854502be08ec28f86d70d46063402f818f005605a2033c06b035200cc0a6823b0a8a057c22d85810d22152428f818f172a16e430b815104fa06040d0801d01b2064c1e3815d0b26165c37d8c0b04da06340d6816906c20cdc2b482910ffa053a013c033029a16043488549004e2e542dc861702a209f40cb801d01b20f1c378814a804f01ac0d4817506da0064019814d047615140af845b0b021a44398863f04061f44459802702ba0d443ab862108aa020c36b81690d46069a013c15f08b6006431f82030f661fe43e8887b027e05d40d48001031e0a34033820b067e009c351823902760292013c6910db2098c013406b8b021a4426540678c0a188c093819280671604348854502be08ec28f85b10d5e115401988c1031a084c0c781a90032013c136855b0ad205740b483510eae137c37d828516aa1472019c18d0b021abc2d8823b0a8a057c22d82130a3e1cc431f80010fa2205443d81d111821cc431f80010c9e0fd40c781a906c2013c100856f006501960ed87550eb208cc042824b15763172019c1a90306000432881ff0c9e063c05283f302660cec2d98080805715a4027401b8a3e1fd411d4001841200cc33080310002006c03580670362060c0a685b1031a1d741a7800b0eaa2fa40d482110df2076c1b0802b02be116c03281690ad202bc56240658eaa076c0c1814d0b621d741a78be900160844067802b02be116c37881a9066a11ec0c6817d02ae036c03285a108a6023c0ae826d129101962cc8b9f0382019405480cb169a1b740f486b881b705f41428b9f0b3d033e005818d069e06a41b0814d0ab61d84458802b0eaa076c37c834f03521d7403880af84da08640ae4067803600c433081f30eba02bc03480670173110c05c4067889e019c2d0859b09f22e7a03ac44f00d211ec3ae804b01b6023c1a88377019e014c03a843502921b72067c6f1089e01a417d82c70592039c126843503ca033a073c2fb089e079c0f1812d019f30042d0859b01ce03aa057c0330cc200c40f9801b0eba02bc36480b988aa1b7436b822b0c7601d2057c001006207cc330801b00b7019423d875d08aa2f8c05786dd04a2016a057c45517c6019423d875d048a016e02d817304a61c4426f82cf0b4a030c5cf406b8cc2006c37d80478eaa06c2021c5b90c2e003c032825900ea1b62007c23904b2089c007844f04fe1b6a019c1b1003600c4330875d0086057c211804706a200ca023c0310cc2010c0af842303b6006c3ae88c10df2033c0b48461001606340d48361066a00ac0ae826d03061cc40c7813f040619a433587d1008d010e00d86610086116c0b9404380361984018875d0306010c1a6822f06a208ac0d48b9502ba04fc101801304f6064a009c0130319010e01884550cc2006c018847b00021c3c02186dd0dc208e42fa83810b42055453f40438cc200c400d875d008600040358261001e02bc0aa8153039d02be2d08145028e073a035c6610c422d9202dc5a10b362e7c07b806a808701a422786c10dba1b5c115862300e9006e330801b03ee00c40d8823b0a8a057c2c081830016006c28f818d000205341088043015e15a402d8168815f16c4109818f009e025e46081a8809f116c39883610ec222c441280550171) (q (ReplayFast.packedGroup 6 0x25dc02082571326062c0f0402d801227d4025802d0982085c269803b12ed00b602586f10df609e44ff8a01001227d422d89fd11a6293c01689f7006e23a4168845509be0a1401d850f0d5a011c03740378c121abc22d88d31136013c438855b103e0eb426f84b4805b182435787330ad203bc1d983b1009e23a41688073015600b408d837f04ea09dc4598036809f1ccc44b889510f220c40ec806d0ec20dbc1b8808a808f1694549874f17c500ee03b82fd011900d611d8065041208b40178a4f001202145f4876f13ea27f44ff89ad13ba01244fb82170c1209b438a845910b100be002820900be082401788c117d2002401a876f13ea28044fe89ad13ba01244fb821708b616ac1368569018e173c223899301260eb405a40358412001401788c117d21c3c004827900961be4019876f11a627d450089fd13ba27dc10b8993006a0d6c01d82d100de06fc030403b86e20dbc22d8101018e225c13a88790ebe022a01ac9fd041200140258033132618542b485ab001227d422d86f90e1e011c168806f00a20bb401a82a9108622c401d403980721d8201ac39b08aa188402b86d70bf200d2023c56908b6040444a81d902c200ee3b084a900731a8c1d689328067188c057402f84760194460822d17d2002400f89470ede264c4fa8a0113fa26b44ee89f7042e09b422c80c6803f188c22a803880330b440658947097a02fc064401780121dbc4fa40058412001400581eb00321cf433c80170eaa013411d401782ea1cf4025815d04d6082c33c863f0012057c0c6813f00f205342d488c1035201fc19b80e90326017422d87d10dde00ec00b8255022a20544598803036a077418f802915ca042405b801f15aa1ef2014c7330ad21d8435184550c761b5a00cc00502ea07ac004815f001606340c782090002060c013873100521a24460806b0eaa06a400c86f903b6116c019814d042216c4017804f01821f440c9856f0ff221ec06b80a5067e0572019c00902be1a24013875503b6116c3ae8335118206a4398818d031e2e54050818102ba2b943fc83fb1042314c0348a83063e16dc2da810903fa19340cc856d024500a6002818302ea00240af800b031a08241018029029a084404281a90032011c0b480cf00e222c4019404783521cc4013817508b215cc02781570ab611542f44029800a04fc101800b03061cc4000817503d600240af818d031e08242f18085035200640148169012a116c41887b30dde1f4440387f9103221ec041804b02ba082c19b833f17e601a43d280a502121ad40c84029803206a4398817508b220c43d986ef0fa6201c3fc88191046011c116815d04160cdc3e1881d067e240c5f9831f005201ec0ff81590f99011e22c801903521cc40c78569009e015435a86b701a607f432580a3026e149c083810a800b08240048047000a1cf4025820b0132033c026809f141228744ed8a611386295c22d826b0b5223044f9873b007a20c44d388970021013639e804b0cf2002446085bb062a1d540268b130166160204fc209008e02640678733000a1cf4025820b0cf200243b789f513fa271c4ff89ad08b616a41358831100e115446087171556264c31d8237036e160412385388133082400280798e7a19e435d85c10cae013649580a70a75001602384a104120024042871717d201340678005141228744ed8a6913e6298416f845b04e600bc2d886bd0f661bbc4d383a7002e225c3fc8819036600442e580fb13860cdc3cd80690f1a01f418f807903fa03fc3dc4011801228741048a5711d2130426984550c7626340088045076e02641f583ab094e0332002c0c50412027c0358047009a033c0428be90e2e00243b788d313ea280400289dd13fe116c025820f04e605ac35785b10d7a10e44d683350dde1f441d388b10ff20cfc08a82910052206443d81b5026a029206cc2070419027e04f80c58ede271a04fc04d149e011c067808517d21c5c004809f04162a8c3b788d313ea28044fe89dd135a27fc22d8c530d5e18241d3885f0ff22b141f787e9036a0cfc2b6856f0189033e11d8065846a08f4032409f819e0822026c08517d21c5c0238209001202540268a09143a276c53489f308b6027c52b86890c2e16e413e808307c5027e16f85ab002e0e9c05581ab0c420efc259857d0255013602686890c2e16e413e809f07c5013604a8009019e0134105870d17d206bc3b781a513ea27f422d85ab074e06ac31083bf025618042be80e2819f012c04fc76f0009025638681db045a08ec11a823d00c6092c0668095013e302a066cb1301d902d60088976813f12fc27180cc808f082400480470e7a19e4025809f118216ec18a87551626160411d8225016708bc10e865d071e093a04fc209008e1cf4025820b0c7e1b2c0048749010a1c5c551809f11fe282450e8a5716e628bc4ed89f313860cdc11184c502ee1c5444b88611606062438d810f1206269c0fc8a610b52073462481d4813f0824023873d009602145518717041600243b781a500fe234c4fa89fd13ee085c4e389ad0166316c04f40b3841219e439e86bb0b82195c0fd805d01661c5430280e08167116444b88950f6e2c0c4098831151e058408b833f063e02d419e80b280bb08ec49540478412002402e868911821c5c5f480cf00d6011c5048b73145e276c53489f314c2) (ReplayFast.packedGroup 5 0x23a444b8a0d08b6116411d89f7047a14e2007c20900f2000a003c679009a0052001c005041200240078a1d00061a2400384c509a60074517802f1319001e004800f143a08240018689002a116c46089f317d229a45048005000e07c408889c3066e004453085b1052a1ecc03e89a70ff20224317816f0f361e540c083010bc2115407a83a309f2011407c81668023003c1048003118227cc504800713860cdc08881f100122874344801508b600145ca86170b7209f40c0839b07c61e6c02c880101261f7c4c68489030e147c3ae822f0135001e10480190007003c5348009143a2824002820914ae16ac00d8a610006130426284d3145e26344608be913e6001c0f8811113860cdc01188970022269c2f3847f0079008e58184811061001e01d804a8007003c52b801b14c229a40048a1d14120014104808517d200d400188e9013a0bdc05d898c800700240078a1d041229a452b801b14c202145f48035045a116c02586fb13e618242d58a0911fe001444b889b112a227443087b7104a20c4438806d04ee11540168037134e20a42688003145e137c01d82850a3a2634356857b0122147c02d4003905218243f4845b0b56000c2ea848d091204842d5802302260ec43d44003873a009400381c90a4e000c102403784121154002863b04f608dc36b82490b0201d4364402d8b5619843a8802d0ba6087c0c08c2d134d00d64f986090b5623fc0f88111138623a444b8861160620c40c287e907de0cfc0dc80ac8037003c5348a570b56002450e8a09000a082400681c5013a269c00e8715112e226c44a88610f6e2c0c0428be913e6087c48189c304f208b422d80c700da09dc01684550c421b84029820d011e31ec3ae8089003500b633082ed0ba20474012401d898a017c517400f800a0824004802d0d12003c3b789f5003a085c2698977005f115431680f501861b8405480d5053100763b78209005a23043448015001227d422d8005001e27fc500801913ba26b41368049052a264c13d826304c2115407a85810d921d742218c4b15f50066316804b0df203ec34480d8801f23043448009172a185c2dc827d01420604007839b07c61bf40ed8019005e1dbc4fa8a0113ba26b422d826d003a27dc078897711ae024c5d8401d935a09f41cd81810c2e15a401a884316520eb430388370346115400e403588b61edc5818825141a12345728055067a021a017c6170d1216e413e83e30df6130414280d0805b001410486cb001200bc5278035010a1dbc46989f5140227f44ff89dd08b6182401689ad009210e4506885f0fc61fe444a886d0fd20fbc19f8715103e037426987a10fee))) (q (q (ReplayFast.packedGroup 4 0x4fc3448b9504fa1d74117839b00861a8c03387610b6e16d445988b11072204c412848d063e01540fe8020801b09b4005818d06c21cc42d5800d088e2b1405c819280230014104805f00060824002815d009600cc042800f0352002c0c1802702d200443ae808f0c42014a008c569009600cc37c80a1040600240af870f031a0d840c1873105da04740088843116200e4594401188b621e4418827504ee00fc22a86210d4607d2007c0030352002c1048183004e019400182090016060c01381db07fa04fc101822d02ba00240af8169003e11640098192801b16ac0094003800a082400480030e7a19e40258007001e295c5048a1d1386003426084c509a600740428a2f131a29844f980150162116c39d803d134d0036001800f0412001c52b82230e7a012c4e181f10012287450488ff0cf218fc00286cb0e921c5444b87b7160602144f98111066e0cfc4818795021e269c00680b114c228bc008808103a900462d48b0310c2174c2e881cd03be074c138851f15e20a4a007c2090006001c39e804b0cf20014004801700221304269800f010a1dbc4fe89ff13ba26b4024821712ee16a4304826d0162264c0c5801508b6056c2434015847608d411e80db0eb900461048003002e001c39e804b001e23043b789fd13fe27744d680490b52) (ReplayFast.packedGroup 3 0x634007809680230034001800b0412060c0138009000a017c26081bb08aa18842d2816302ca08e417686d6801b000c00581830412009c004815f031a001404281a9001a0534108800f0002156c2b4853902d1000622d81830b620d843988001031e00ac56287610a4e09d413b88b110f200fa007c183029a16c41088731004e00040ed822d02ba09b419b800f00c608f411a83ed02fa193c0ab819510f5003e136814d0b620d84398816903de116440a887b158a2fcc327855b02060fb405e400d800602140d4820903060014007801100be000c0c6833704da00240af845b00160d843988209004e00140b48569001a)) (q (ReplayFast.packedGroup 2 0x5342d48085035201fc1368337001a003c22d803d0dde064c40180b10f1a055a007c4df0029003639e804b02ba06a4136836100fe05342d4867902d207bc22c88b3007a064c014805c80030024001815f0016063400282090306009c00684c100220534108800f010a06a4000855b08aa166a007c00902be) (ReplayFast.packedGroup 1 0x36200c40048209000a000c0c6800b02be000439e8679000e012c09f815d00f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2177443 : (runProg 6 (evenMask 217) (s2177443,get4 s2177443 0) p2177443).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h58 h59 h64 h96 h100 h122 h127
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2177443 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3569,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1022,(R Z4097 u96 96),Z1022,Z1022⟩,(R Z1900 u69 69),Z2644⟩,⟨⟨(R u65 Z405 65),Z3823,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1255 121),Z2121,Z2785⟩,⟨⟨Z579,(R Z3938 u127 127),Z579,Z579⟩,Z1409,Z2289,(R u121 Z2943 121)⟩,⟨⟨Z845,Z4025,Z845,Z845⟩,(R u64 Z1597 64),(R Z2431 u127 127),(R u64 Z3282 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3620,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u70 Z1086 70),Z4124,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1952,(R u100 Z2679 100)⟩,⟨⟨Z463,Z3866,Z463,Z463⟩,(R Z1318 u122 122),Z2170,Z2805⟩,⟨⟨(R u6 Z651 6),Z3959,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1451,Z2330,(R (R Z3101 u122 122) u128 128)⟩,⟨⟨Z889,Z4044,Z889,Z889⟩,(R u100 Z1721 100),(R Z2485 u128 128),Z3352⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3716,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u7 Z1130 7),Z4141,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u71 Z2003 71),Z2703⟩,⟨⟨Z507,Z3904,Z507,Z507⟩,Z1360,Z2223,Z2838⟩,⟨⟨Z709,Z3975,Z709,Z709⟩,Z1488,Z2365,(R u121 Z3138 121)⟩,⟨⟨Z929,Z4061,Z929,Z929⟩,Z1786,(R u121 Z2525 121),Z3433⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3776,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1196,(R Z4157 u127 127),Z1196,Z1196⟩,(R u57 Z2076 57),Z2753⟩,⟨⟨Z551,Z3922,Z551,Z551⟩,Z1383,Z2255,(R Z2911 u128 128)⟩,⟨⟨Z763,Z4008,Z763,Z763⟩,Z1538,Z2385,(R Z3237 u59 59)⟩,⟨⟨Z977,Z4080,Z977,Z977⟩,(R u100 Z1846 100),(R Z2593 u122 122),Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1041,(R (R Z4101 u96 96) u127 127),Z1041,Z1041⟩,(R u6 Z1923 6),Z2649⟩,⟨⟨Z421,Z3835,Z421,Z421⟩,(R u121 Z1261 121),(R Z2138 u58 58),Z2790⟩,⟨⟨Z599,Z3945,Z599,Z599⟩,Z1416,Z2300,(R u121 Z3028 121)⟩,⟨⟨Z858,Z4029,Z858,Z858⟩,Z1608,Z2435,Z3318⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3663,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u70 Z1095 70),Z4128,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u7 Z1974 7),(R u100 Z2683 100)⟩,⟨⟨Z473,Z3877,Z473,Z473⟩,Z1322,(R Z2191 u59 59),Z2809⟩,⟨⟨(R u70 Z664 70),Z3963,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1462,Z2341,(R u57 Z3106 57)⟩,⟨⟨Z897,Z4048,Z897,Z897⟩,(R u100 Z1733 100),(R u57 Z2490 57),Z3375⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3722,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u71 Z1146 71),Z4145,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z2033 u36 36),Z2710⟩,⟨⟨Z516,Z3908,Z516,Z516⟩,Z1371,Z2229,(R Z2858 u127 127)⟩,⟨⟨(R u71 Z721 71),Z3979,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1505,Z2369,Z3158⟩,⟨⟨Z937,Z4066,Z937,Z937⟩,(R u100 Z1827 100),Z2537,Z3441⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3783,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1216,(R Z4161 u127 127),Z1216,Z1216⟩,(R u121 Z2093 121),Z2759⟩,⟨⟨Z561,Z3926,Z561,Z561⟩,Z1387,Z2259,(R u57 Z2926 57)⟩,⟨⟨(R Z789 u96 96),Z4012,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1545,Z2394,(R u64 Z3268 64)⟩,⟨⟨Z986,Z4084,Z986,Z986⟩,(R u100 Z1850 100),Z2604,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3589,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1054 u69 69),Z4116,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u70 Z1940 70),Z2656⟩,⟨⟨Z434,Z3841,Z434,Z434⟩,(R Z1291 u58 58),(R Z2143 u58 58),Z2794⟩,⟨⟨Z619,Z3949,Z619,Z619⟩,(R Z1426 u96 96),Z2311,(R u121 Z3041 121)⟩,⟨⟨Z872,Z4033,Z872,Z872⟩,(R u65 Z1676 65),Z2462,Z3322⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3682,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u70 Z1102 70),Z4132,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1979,(R u100 Z2687 100)⟩,⟨⟨Z484,Z3882,Z484,Z484⟩,(R Z1345 u59 59),(R Z2196 u59 59),Z2818⟩,⟨⟨(R u70 Z673 70),Z3967,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1479,Z2356,(R u57 Z3116 57)⟩,⟨⟨Z907,Z4053,Z907,Z907⟩,Z1760,(R u57 Z2499 57),Z3385⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3737,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1155 71),Z4149,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z2048 100),Z2722⟩,⟨⟨Z525,Z3912,Z525,Z525⟩,Z1375,Z2236,Z2889⟩,⟨⟨(R u71 Z729 71),Z3984,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1525,Z2376,Z3193⟩,⟨⟨Z948,Z4071,Z948,Z948⟩,(R u100 Z1832 100),(R Z2562 u58 58),Z3454⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3789,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u57 Z1226 57),Z4165,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u121 Z2102 121),Z2771⟩,⟨⟨Z567,Z3930,Z567,Z567⟩,Z1391,(R u100 Z2263 100),(R u121 Z2935 121)⟩,⟨⟨(R u1 Z804 1),Z4016,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1550,Z2401,(R u64 Z3272 64)⟩,⟨⟨Z999,Z4088,Z999,Z999⟩,Z1860,(R Z2619 u59 59),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3596,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u6 Z1071 6),Z4120,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u70 Z1947 70),Z2675⟩,⟨⟨Z450,Z3861,Z450,Z450⟩,(R Z1295 u58 58),(R Z2166 u122 122),Z2801⟩,⟨⟨(R Z628 u69 69),(R Z3953 u96 96),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1442,Z2326,Z3088⟩,⟨⟨Z880,Z4039,Z880,Z880⟩,Z1687,Z2479,Z3337⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3710,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1120 7),Z4137,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u71 Z1997 71),Z2691⟩,⟨⟨Z500,Z3899,Z500,Z500⟩,Z1350,Z2219,Z2824⟩,⟨⟨(R u70 Z679 70),Z3971,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1483,Z2360,(R u57 Z3123 57)⟩,⟨⟨Z924,Z4057,Z924,Z924⟩,(R u100 Z1775 100),(R u121 Z2516 121),Z3424⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3754,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1174,Z4153,Z1174,Z1174⟩,(R u57 Z2067 57),Z2749⟩,⟨⟨Z534,Z3918,Z534,Z534⟩,Z1379,(R u100 Z2251 100),(R Z2907 u128 128)⟩,⟨⟨Z739,(R Z3990 u96 96),Z739,Z739⟩,(R Z1533 u96 96),Z2381,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z958,Z4075,Z958,Z958⟩,(R u100 Z1838 100),(R Z2588 u122 122),Z3489⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3803,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 Z1246 121),(R u121 Z2109 121),Z2781⟩,⟨⟨Z574,Z3934,Z574,Z574⟩,Z1395,(R u100 Z2267 100),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z828 65),Z4021,(R u65 Z828 65),(R u65 Z828 65)⟩,(R (R Z1585 u96 96) u127 127),Z2412,(R u64 Z3277 64)⟩,⟨⟨Z1003,(R Z4093 u96 96),Z1003,Z1003⟩,(R Z1876 u5 5),Z2639,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3570,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1025 u5 5),(R Z4098 u96 96),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1901 u69 69),Z2645⟩,⟨⟨(R u65 Z411 65),Z3827,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1257 121),Z2126,Z2786⟩,⟨⟨Z580,Z3942,Z580,Z580⟩,Z1410,Z2294,(R u121 Z2944 121)⟩,⟨⟨Z849,Z4026,Z849,Z849⟩,Z1601,(R Z2432 u127 127),(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3627,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u70 Z1089 70),Z4125,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1958,Z2680⟩,⟨⟨Z466,Z3868,Z466,Z466⟩,(R Z1319 u122 122),Z2177,Z2806⟩,⟨⟨(R u6 Z653 6),Z3960,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1452,Z2334,(R Z3102 u122 122)⟩,⟨⟨Z892,Z4045,Z892,Z892⟩,(R u100 Z1722 100),(R Z2486 u128 128),Z3353⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3718,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u71 Z1139 71),Z4142,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u71 Z2004 71),Z2704⟩,⟨⟨Z510,Z3905,Z510,Z510⟩,Z1365,Z2224,Z2839⟩,⟨⟨(R u71 Z714 71),Z3976,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1492,Z2366,(R u121 Z3148 121)⟩,⟨⟨Z931,(R Z4062 u127 127),Z931,Z931⟩,Z1789,(R u121 Z2528 121),Z3436⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3778,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1202,Z4158,Z1202,Z1202⟩,(R u57 Z2078 57),Z2754⟩,⟨⟨Z553,Z3923,Z553,Z553⟩,Z1384,Z2256,(R u57 Z2923 57)⟩,⟨⟨Z772,Z4009,Z772,Z772⟩,Z1539,Z2387,(R u64 Z3265 64)⟩,⟨⟨Z978,Z4081,Z978,Z978⟩,(R u100 Z1847 100),Z2594,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3577,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1048,Z4113,Z1048,Z1048⟩,(R u6 Z1924 6),Z2651⟩,⟨⟨Z424,Z3837,Z424,Z424⟩,Z1263,(R Z2140 u58 58),Z2791⟩,⟨⟨(R Z601 u5 5),Z3946,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1417,Z2301,(R u121 Z3029 121)⟩,⟨⟨Z860,Z4030,Z860,Z860⟩,Z1661,(R u64 Z2438 64),Z3319⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3666,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1097 70),Z4129,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u7 Z1976 7),Z2684⟩,⟨⟨Z474,Z3878,Z474,Z474⟩,Z1328,(R Z2193 u59 59),Z2811⟩,⟨⟨(R u70 Z667 70),Z3964,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1476,Z2342,(R u57 Z3110 57)⟩,⟨⟨Z898,Z4049,Z898,Z898⟩,Z1744,(R u57 Z2493 57),Z3380⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3724,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u71 Z1150 71),(R Z4146 u127 127),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z2042 100),Z2716⟩,⟨⟨Z519,Z3909,Z519,Z519⟩,Z1372,Z2230,Z2859⟩,⟨⟨(R u71 Z723 71),Z3980,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1514,Z2371,(R u64 Z3172 64)⟩,⟨⟨Z939,Z4067,Z939,Z939⟩,(R u100 Z1828 100),Z2541,Z3443⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3784,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u57 Z1220 57),Z4162,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u121 Z2096 121),Z2760⟩,⟨⟨Z563,Z3927,Z563,Z563⟩,Z1388,(R u100 Z2260 100),(R u57 Z2927 57)⟩,⟨⟨(R Z791 u96 96),(R Z4013 u127 127),(R Z791 u96 96),(R Z791 u96 96)⟩,Z1546,Z2395,(R u64 Z3269 64)⟩,⟨⟨Z988,Z4085,Z988,Z988⟩,(R u100 Z1851 100),(R Z2615 u59 59),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3591,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1057,Z4117,Z1057,Z1057⟩,(R u70 Z1941 70),Z2660⟩,⟨⟨Z437,Z3854,Z437,Z437⟩,(R Z1292 u58 58),Z2154,Z2796⟩,⟨⟨Z622,Z3950,Z622,Z622⟩,Z1428,Z2323,Z3052⟩,⟨⟨Z873,(R Z4035 u96 96),Z873,Z873⟩,(R u65 Z1679 65),Z2463,Z3324⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3690,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z1103 70),Z4134,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u71 Z1988 71),Z2688⟩,⟨⟨Z490,Z3883,Z490,Z490⟩,(R Z1346 u59 59),Z2214,Z2819⟩,⟨⟨(R u70 Z674 70),Z3968,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1480,Z2357,(R u57 Z3117 57)⟩,⟨⟨Z913,Z4054,Z913,Z913⟩,Z1763,(R u57 Z2503 57),Z3386⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3739,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u71 Z1156 71),Z4150,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z2051,Z2726⟩,⟨⟨Z526,(R Z3913 u96 96),Z526,Z526⟩,Z1376,Z2239,Z2897⟩,⟨⟨(R u71 Z730 71),Z3986,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1526,Z2377,Z3204⟩,⟨⟨Z949,Z4072,Z949,Z949⟩,(R u100 Z1834 100),(R Z2563 u58 58),Z3467⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3791,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u57 Z1229 57),(R Z4166 u127 127),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u121 Z2104 121),Z2777⟩,⟨⟨Z569,Z3931,Z569,Z569⟩,Z1392,(R u100 Z2264 100),(R u121 Z2936 121)⟩,⟨⟨(R u1 Z806 1),Z4017,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1571,Z2406,(R u64 Z3273 64)⟩,⟨⟨Z1000,(R Z4089 u127 127),Z1000,Z1000⟩,Z1866,(R Z2620 u59 59),Z3531⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3598,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u6 Z1076 6),Z4121,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u70 Z1949 70),(R u100 Z2676 100)⟩,⟨⟨Z451,Z3862,Z451,Z451⟩,Z1301,(R Z2167 u122 122),Z2802⟩,⟨⟨(R Z630 u69 69),(R Z3954 u96 96),(R Z630 u69 69),(R Z630 u69 69)⟩,Z1445,Z2327,Z3098⟩,⟨⟨Z882,Z4040,Z882,Z882⟩,Z1693,(R Z2482 u128 128),Z3339⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3712,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1122 7),Z4138,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u71 Z1999 71),(R u100 Z2692 100)⟩,⟨⟨Z503,Z3900,Z503,Z503⟩,Z1353,Z2220,Z2833⟩,⟨⟨Z686,Z3972,Z686,Z686⟩,Z1484,Z2361,(R u57 Z3124 57)⟩,⟨⟨Z925,Z4058,Z925,Z925⟩,(R u100 Z1777 100),(R u121 Z2519 121),Z3425⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3759,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1181,Z4154,Z1181,Z1181⟩,(R u57 Z2070 57),Z2750⟩,⟨⟨Z537,Z3919,Z537,Z537⟩,Z1380,Z2252,Z2908⟩,⟨⟨Z745,Z4000,Z745,Z745⟩,Z1534,Z2382,(R Z3209 u122 122)⟩,⟨⟨Z972,(R Z4076 u127 127),Z972,Z972⟩,(R u100 Z1839 100),(R Z2589 u122 122),Z3498⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3805,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u121 Z1249 121),Z2112,Z2782⟩,⟨⟨Z575,Z3935,Z575,Z575⟩,Z1403,Z2268,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z832 65),Z4022,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1589,Z2413,(R u64 Z3279 64)⟩,⟨⟨Z1004,(R Z4094 u96 96),Z1004,Z1004⟩,(R Z1877 u5 5),Z2641,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3572,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1027 u5 5),(R Z4099 u96 96),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1905,Z2647⟩,⟨⟨(R u65 Z412 65),Z3830,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u121 Z1258 121),Z2130,Z2787⟩,⟨⟨Z590,Z3943,Z590,Z590⟩,Z1411,Z2297,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z854,Z4027,Z854,Z854⟩,(R u64 Z1603 64),(R Z2433 u127 127),(R u64 Z3284 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3629,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u70 Z1091 70),Z4126,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u7 Z1962 7),(R u100 Z2681 100)⟩,⟨⟨Z468,Z3875,Z468,Z468⟩,(R Z1320 u122 122),Z2179,Z2807⟩,⟨⟨Z656,Z3961,Z656,Z656⟩,Z1454,Z2335,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z894,Z4046,Z894,Z894⟩,(R u100 Z1730 100),(R Z2487 u128 128),Z3372⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3719,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u71 Z1142 71),Z4143,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z2005,Z2706⟩,⟨⟨Z512,Z3906,Z512,Z512⟩,Z1369,Z2226,(R Z2853 u127 127)⟩,⟨⟨(R u71 Z717 71),(R Z3977 u127 127),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1493,Z2367,(R u121 Z3149 121)⟩,⟨⟨Z933,Z4063,Z933,Z933⟩,Z1798,(R u121 Z2529 121),Z3437⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3780,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1210 u96 96),Z4159,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u57 Z2081 57),Z2755⟩,⟨⟨Z554,Z3924,Z554,Z554⟩,Z1385,(R u100 Z2257 100),(R u57 Z2924 57)⟩,⟨⟨Z778,Z4010,Z778,Z778⟩,Z1540,Z2388,(R u64 Z3266 64)⟩,⟨⟨Z981,Z4082,Z981,Z981⟩,(R u100 Z1848 100),Z2598,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3578,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1051 u69 69),Z4114,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u6 Z1925 6),Z2652⟩,⟨⟨Z431,Z3839,Z431,Z431⟩,Z1269,(R Z2141 u58 58),Z2792⟩,⟨⟨(R Z602 u5 5),Z3947,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1421,Z2302,(R u121 Z3039 121)⟩,⟨⟨Z863,(R Z4031 u127 127),Z863,Z863⟩,(R u65 Z1670 65),(R u64 Z2445 64),Z3320⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3670,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1099 70),Z4130,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u7 Z1977 7),(R u100 Z2685 100)⟩,⟨⟨Z478,Z3880,Z478,Z478⟩,Z1336,(R Z2194 u59 59),Z2812⟩,⟨⟨(R u70 Z668 70),Z3965,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1477,Z2346,(R u57 Z3111 57)⟩,⟨⟨Z902,(R Z4050 u96 96),Z902,Z902⟩,Z1746,(R u57 Z2496 57),Z3382⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3733,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u71 Z1152 71),Z4147,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z2043 100),Z2719⟩,⟨⟨Z521,Z3910,Z521,Z521⟩,Z1373,Z2233,Z2882⟩,⟨⟨(R u71 Z726 71),Z3981,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1516,Z2372,(R Z3183 u58 58)⟩,⟨⟨Z942,Z4069,Z942,Z942⟩,(R u100 Z1829 100),Z2554,Z3445⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3786,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u57 Z1223 57),Z4163,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u121 Z2098 121),Z2764⟩,⟨⟨Z565,Z3928,Z565,Z565⟩,Z1389,Z2261,(R u57 Z2928 57)⟩,⟨⟨(R u1 Z795 1),(R Z4014 u127 127),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1547,Z2396,(R u64 Z3270 64)⟩,⟨⟨Z989,Z4086,Z989,Z989⟩,Z1852,(R Z2616 u59 59),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3593,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u6 Z1060 6),Z4118,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u70 Z1944 70),Z2662⟩,⟨⟨Z440,Z3858,Z440,Z440⟩,(R Z1293 u58 58),Z2161,Z2797⟩,⟨⟨Z625,Z3951,Z625,Z625⟩,Z1436,Z2324,(R (R Z3076 u58 58) u59 59)⟩,⟨⟨Z875,Z4037,Z875,Z875⟩,(R u65 Z1682 65),Z2466,Z3331⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3707,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1113 7),Z4135,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u71 Z1993 71),(R u100 Z2689 100)⟩,⟨⟨Z493,Z3895,Z493,Z493⟩,(R Z1347 u59 59),Z2217,Z2820⟩,⟨⟨(R u70 Z676 70),Z3969,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1481,Z2358,(R u57 Z3118 57)⟩,⟨⟨Z916,Z4055,Z916,Z916⟩,(R Z1768 u36 36),(R u57 Z2505 57),Z3415⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3741,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1158,Z4151,Z1158,Z1158⟩,(R u100 Z2054 100),Z2747⟩,⟨⟨Z527,(R Z3914 u96 96),Z527,Z527⟩,Z1377,Z2242,Z2901⟩,⟨⟨(R u71 Z732 71),Z3987,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1528 u96 96),Z2378,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z950,Z4073,Z950,Z950⟩,(R u100 Z1836 100),(R Z2565 u58 58),Z3469⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3792,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u57 Z1234 57),(R Z4167 u127 127),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u121 Z2106 121),Z2779⟩,⟨⟨Z570,Z3932,Z570,Z570⟩,Z1393,Z2265,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z821 65),Z4018,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1572,Z2409,(R u64 Z3274 64)⟩,⟨⟨Z1001,(R Z4091 u96 96),Z1001,Z1001⟩,Z1869,Z2627,Z3545⟩⟩⟩,⟨⟨⟨⟨Z35,Z3613,Z35,Z35⟩,⟨(R u6 Z1077 6),(R Z4122 u127 127),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u70 Z1950 70),Z2677⟩,⟨⟨Z459,Z3863,Z459,Z459⟩,Z1312,(R Z2168 u122 122),Z2803⟩,⟨⟨Z633,Z3957,Z633,Z633⟩,Z1448,Z2328,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z884,Z4041,Z884,Z884⟩,Z1701,Z2483,Z3341⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3713,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1127 7),(R Z4139 u127 127),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u71 Z2000 71),(R u100 Z2693 100)⟩,⟨⟨Z504,Z3902,Z504,Z504⟩,Z1354,Z2221,Z2835⟩,⟨⟨(R u7 Z697 7),Z3973,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1486,Z2362,(R u121 Z3136 121)⟩,⟨⟨Z926,Z4059,Z926,Z926⟩,(R u100 Z1778 100),(R u121 Z2522 121),Z3427⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3763,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1187,Z4155,Z1187,Z1187⟩,(R u57 Z2072 57),Z2751⟩,⟨⟨Z548,Z3920,Z548,Z548⟩,Z1381,Z2253,(R Z2909 u128 128)⟩,⟨⟨Z751,Z4001,Z751,Z751⟩,Z1535,Z2383,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z973,(R Z4077 u96 96),Z973,Z973⟩,(R u100 Z1842 100),(R Z2591 u122 122),Z3500⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3806,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1251 121),Z2117,Z2783⟩,⟨⟨Z577,Z3936,Z577,Z577⟩,Z1404,(R u100 Z2269 100),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z837 65),Z4023,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1590,Z2415,(R u64 Z3280 64)⟩,⟨⟨Z1013,(R Z4095 u96 96),Z1013,Z1013⟩,Z1892,Z2642,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3574,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1035,(R Z4100 u96 96),Z1035,Z1035⟩,(R u6 Z1921 6),Z2648⟩,⟨⟨Z417,Z3833,Z417,Z417⟩,(R u121 Z1260 121),Z2132,Z2788⟩,⟨⟨Z596,Z3944,Z596,Z596⟩,Z1415,Z2299,(R u121 Z3027 121)⟩,⟨⟨Z856,Z4028,Z856,Z856⟩,(R u64 Z1607 64),(R Z2434 u127 127),Z3317⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3644,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z1093 70),Z4127,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u7 Z1973 7),Z2682⟩,⟨⟨Z469,Z3876,Z469,Z469⟩,(R Z1321 u122 122),Z2183,Z2808⟩,⟨⟨(R u70 Z661 70),Z3962,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1457,Z2336,Z3105⟩,⟨⟨Z896,(R Z4047 u127 127),Z896,Z896⟩,(R u100 Z1731 100),Z2488,Z3373⟩⟩,⟨⟨⟨Z188,Z3721,Z188,Z188⟩,⟨(R u71 Z1144 71),Z4144,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z2019,Z2707⟩,⟨⟨Z513,Z3907,Z513,Z513⟩,Z1370,Z2227,(R Z2854 u127 127)⟩,⟨⟨(R u71 Z720 71),(R Z3978 u127 127),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1494,Z2368,(R u121 Z3150 121)⟩,⟨⟨Z935,(R Z4064 u96 96),Z935,Z935⟩,(R u100 Z1826 100),(R u121 Z2531 121),Z3439⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3782,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1215 u96 96),Z4160,(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R u57 Z2083 57),Z2758⟩,⟨⟨Z560,Z3925,Z560,Z560⟩,Z1386,(R u100 Z2258 100),(R u57 Z2925 57)⟩,⟨⟨(R Z786 u96 96),Z4011,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1541,Z2393,(R u64 Z3267 64)⟩,⟨⟨Z984,Z4083,Z984,Z984⟩,(R u100 Z1849 100),Z2601,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3579,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1053 u69 69),Z4115,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u70 Z1938 70),Z2654⟩,⟨⟨Z433,Z3840,Z433,Z433⟩,Z1290,(R Z2142 u58 58),Z2793⟩,⟨⟨Z616,Z3948,Z616,Z616⟩,(R Z1422 u96 96),Z2306,(R u121 Z3040 121)⟩,⟨⟨Z868,Z4032,Z868,Z868⟩,(R u65 Z1673 65),Z2457,Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3680,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u70 Z1100 70),(R Z4131 u127 127),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u7 Z1978 7),Z2686⟩,⟨⟨Z481,Z3881,Z481,Z481⟩,(R Z1344 u59 59),(R Z2195 u59 59),Z2817⟩,⟨⟨(R u70 Z670 70),Z3966,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1478,Z2353,(R u57 Z3112 57)⟩,⟨⟨Z905,Z4052,Z905,Z905⟩,Z1758,(R u57 Z2497 57),Z3384⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3735,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u71 Z1153 71),Z4148,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z2045,Z2721⟩,⟨⟨Z522,Z3911,Z522,Z522⟩,Z1374,Z2235,Z2888⟩,⟨⟨(R u71 Z727 71),Z3983,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1517,Z2374,Z3192⟩,⟨⟨Z945,Z4070,Z945,Z945⟩,(R u100 Z1830 100),Z2557,Z3446⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3787,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u57 Z1225 57),(R Z4164 u127 127),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u121 Z2100 121),Z2770⟩,⟨⟨Z566,Z3929,Z566,Z566⟩,Z1390,Z2262,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u1 Z798 1),Z4015,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1549,Z2398,(R u64 Z3271 64)⟩,⟨⟨Z994,Z4087,Z994,Z994⟩,Z1857,(R Z2618 u59 59),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3595,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u6 Z1063 6),Z4119,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u70 Z1946 70),Z2674⟩,⟨⟨Z442,Z3859,Z442,Z442⟩,(R Z1294 u58 58),(R Z2164 u122 122),Z2800⟩,⟨⟨(R Z627 u69 69),Z3952,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1439,Z2325,Z3087⟩,⟨⟨Z878,Z4038,Z878,Z878⟩,(R u65 Z1684 65),Z2472,Z3335⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3708,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1116 7),Z4136,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u71 Z1994 71),(R u100 Z2690 100)⟩,⟨⟨Z496,Z3896,Z496,Z496⟩,Z1349,Z2218,Z2821⟩,⟨⟨(R u70 Z677 70),Z3970,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1482,Z2359,(R u57 Z3122 57)⟩,⟨⟨Z921,Z4056,Z921,Z921⟩,(R u100 Z1774 100),(R u57 Z2506 57),Z3422⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3749,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1163,(R Z4152 u127 127),Z1163,Z1163⟩,Z2064,Z2748⟩,⟨⟨Z533,Z3917,Z533,Z533⟩,Z1378,Z2250,(R Z2906 u128 128)⟩,⟨⟨Z735,(R Z3989 u96 96),Z735,Z735⟩,(R Z1531 u96 96),Z2380,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z951,Z4074,Z951,Z951⟩,(R u100 Z1837 100),(R Z2566 u58 58),Z3488⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3801,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1235 57),(R u121 Z2107 121),Z2780⟩,⟨⟨Z572,Z3933,Z572,Z572⟩,Z1394,(R u100 Z2266 100),(R u121 Z2938 121)⟩,⟨⟨(R u65 Z824 65),(R Z4019 u96 96),(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1584 u96 96) u127 127),Z2410,(R u64 Z3275 64)⟩,⟨⟨Z1002,(R Z4092 u96 96),Z1002,Z1002⟩,(R Z1875 u5 5),Z2632,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3615,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1079,Z4123,Z1079,Z1079⟩,(R u70 Z1951 70),Z2678⟩,⟨⟨Z460,Z3864,Z460,Z460⟩,(R Z1317 u122 122),(R Z2169 u122 122),Z2804⟩,⟨⟨(R u6 Z650 6),Z3958,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1450,Z2329,(R (R Z3100 u122 122) u128 128)⟩,⟨⟨Z886,Z4042,Z886,Z886⟩,Z1710,(R Z2484 u128 128),Z3351⟩⟩,⟨⟨⟨Z141,Z3715,Z141,Z141⟩,⟨(R u7 Z1129 7),Z4140,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u71 Z2002 71),Z2700⟩,⟨⟨Z506,Z3903,Z506,Z506⟩,Z1356,Z2222,Z2836⟩,⟨⟨(R u7 Z703 7),Z3974,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1487,Z2363,(R u121 Z3137 121)⟩,⟨⟨Z928,Z4060,Z928,Z928⟩,(R u100 Z1780 100),(R u121 Z2523 121),Z3432⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3775,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1193,Z4156,Z1193,Z1193⟩,(R u57 Z2074 57),Z2752⟩,⟨⟨Z550,Z3921,Z550,Z550⟩,Z1382,(R u100 Z2254 100),(R Z2910 u128 128)⟩,⟨⟨Z758,Z4007,Z758,Z758⟩,Z1537,Z2384,(R u64 Z3220 64)⟩,⟨⟨Z975,Z4079,Z975,Z975⟩,(R u100 Z1843 100),(R Z2592 u122 122),Z3501⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3817,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1252 121),Z2119,Z2784⟩,⟨⟨Z578,(R Z3937 u127 127),Z578,Z578⟩,Z1405,Z2276,(R u121 Z2942 121)⟩,⟨⟨Z840,Z4024,Z840,Z840⟩,Z1595,(R Z2429 u127 127),(R u64 Z3281 64)⟩,⟨⟨Z1019,(R Z4096 u96 96),Z1019,Z1019⟩,Z1895,Z2643,Z3568⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2177443 ok2177443)
