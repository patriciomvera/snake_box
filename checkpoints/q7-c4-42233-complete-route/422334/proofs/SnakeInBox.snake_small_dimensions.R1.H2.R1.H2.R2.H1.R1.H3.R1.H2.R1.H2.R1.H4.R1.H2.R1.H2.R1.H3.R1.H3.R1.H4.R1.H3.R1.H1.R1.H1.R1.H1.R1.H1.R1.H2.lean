import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1831831 : Store4 := (node (node (node (node (node (node (lf 141841429446674) (lf 3383707) (lf 141841429446674) (lf 141841429446674)) (lf 1466419) (lf 16040714439) (lf 139104127590605)) (node (node (lf 119307280490633) (lf 128655746220096) (lf 119307280490633) (lf 119307280490633)) (lf 855787295844221098) (lf 104576584825608357357961242) (lf 958563)) (node (lf 1008911880453062808) (lf 106115691421881) (lf 123710025212121) (lf 8523751521)) (node (lf 58827831861283) (lf 48933166964805) (lf 57731273498697) (lf 3350935))) (node (node (node (lf 148439304618014) (lf 131951596797976) (lf 148439304618014) (lf 148439304618014)) (lf 101716973740197) (lf 1728595) (lf 69826572574767)) (node (node (lf 120407060603027) (lf 1867876) (lf 120407060603027) (lf 120407060603027)) (lf 106115557187765) (lf 68725987057755) (lf 8389566565)) (node (lf 29140078370853) (lf 13356277955) (lf 6913040483) (lf 3514795)) (node (lf 1053944578930204834) (lf 119310502109321) (lf 15638257865) (lf 3424599))) (node (node (node (lf 7748434236364146507923) (lf 102266661453876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4362543157) (lf 103367511405016791359471638) (lf 131407411994831)) (node (node (lf 14832345237) (lf 126458467762266) (lf 14832345237) (lf 14832345237)) (lf 7084401006900703232156) (lf 69825498701915) (lf 15571026104)) (node (lf 1026919682631073957) (lf 125907840311491) (lf 8634112179769926238370) (lf 3490073)) (node (lf 4228259887) (lf 129206509461699) (lf 130307900334251) (lf 3408231))) (node (node (node (lf 47830836387863) (lf 117660227125306) (lf 47830836387863) (lf 47830836387863)) (lf 12953526441) (lf 53332287348761) (lf 132507192107241)) (node (node (lf 14966841503) (lf 128658296356966) (lf 14966841503) (lf 14966841503)) (lf 106115691405487) (lf 140202833862815) (lf 16980345020)) (node (lf 89464347826474012186542088) (lf 118210990497987) (lf 1062977070777794724) (lf 3391797)) (node (lf 8781505959783715651750) (lf 15906480325) (lf 68726792429645) (lf 3359091)))) (node (node (node (node (lf 13020446866) (lf 92369177608216) (lf 13020446866) (lf 13020446866)) (lf 483379) (lf 53331750412361) (lf 8855504637150434525356)) (node (node (lf 6789122479188201341064) (lf 1638472) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 855786745484361882) (lf 121510733439179) (lf 974931)) (node (lf 11476967587) (lf 106115691389089) (lf 123710025179297) (lf 8389533761)) (node (lf 102816082665643) (lf 99135754527527676485877768) (lf 57731273269289) (lf 3178821))) (node (node (node (lf 13825851550) (lf 105564391079976) (lf 13825851550) (lf 13825851550)) (lf 101716973625493) (lf 6107586627) (lf 69826438291535)) (node (node (lf 837756402579759250) (lf 2064508) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399665325) (lf 139103053766861) (lf 8523800679)) (node (lf 99517145063587) (lf 13624729795) (lf 7181492323) (lf 3211529)) (node (lf 7315365933) (lf 7969930299079227113608) (lf 15638241481) (lf 3391835))) (node (node (node (lf 1243008891927830546) (lf 117659824472116) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 4362543129) (lf 122610110881991) (lf 140203773452495)) (node (node (lf 2080595991) (lf 139652607492186) (lf 2080595991) (lf 2080595991)) (lf 9298010295745849426076) (lf 69825364451415) (lf 8389615675)) (node (lf 6912548903) (lf 125357748953282) (lf 107598382910851810972958756) (lf 3473695)) (node (lf 4228243495) (lf 1053955576194228418) (lf 1071986469458493610) (lf 3539303))) (node (node (node (lf 118208171548823) (lf 126456320278586) (lf 118208171548823) (lf 118208171548823)) (lf 1531963) (lf 15101272279) (lf 132507057856721)) (node (node (lf 35736342732825) (lf 131957099724906) (lf 35736342732825) (lf 35736342732825)) (lf 140200686117023) (lf 140202699612367) (lf 8523735135)) (node (lf 101716705222821) (lf 127008023060679) (lf 108203214755541699262988326) (lf 3522869)) (node (lf 11216124835161333678124) (lf 5436465227) (lf 132507057873101) (lf 3506547)))) (node (node (node (node (lf 11275534473) (lf 109961363914776) (lf 11275534473) (lf 11275534473)) (lf 12550824099) (lf 132505178595529) (lf 1957999)) (node (node (lf 7969822190145161560200) (lf 125357748158536) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33539064504365) (lf 122610245001371) (lf 811091)) (node (lf 12013854883) (lf 106115288670369) (lf 123709622460577) (lf 3187075)) (node (lf 129205167038635) (lf 128106595147973) (lf 62129453998121) (lf 3375433))) (node (node (node (lf 10403094675) (lf 119858042454056) (lf 10403094675) (lf 10403094675)) (lf 846776247694688404) (lf 14430134419) (lf 132507192090831)) (node (node (lf 10805813403) (lf 125358687682646) (lf 10805813403) (lf 10805813403)) (lf 139100906021021) (lf 1135030266232520908) (lf 974951)) (node (lf 99517413531813) (lf 15235375299) (lf 15772459235) (lf 3326221)) (node (lf 11879686309) (lf 58829979623499) (lf 16175145129) (lf 3490145))) (node (node (node (lf 85772108734610) (lf 126455917625396) (lf 85772108734610) (lf 85772108734610)) (lf 31339638497305) (lf 122609976533143) (lf 8855513644349823500462)) (node (node (lf 10805829783) (lf 131956428636256) (lf 10805829783) (lf 10805829783)) (lf 69823350956091) (lf 123710025195735) (lf 8255266907)) (node (lf 127004935774371) (lf 47833655337027) (lf 128108474425509) (lf 3408169)) (node (lf 12819243183) (lf 7315497029) (lf 62129722712165) (lf 3457387))) (node (node (node (lf 117658348617879) (lf 139650460008506) (lf 117658348617879) (lf 117658348617879)) (lf 105016045559987) (lf 123709622395033) (lf 1085498367919587536)) (node (node (lf 123705863954585) (lf 139654083887216) (lf 123705863954585) (lf 123705863954585)) (lf 1144019871287689390) (lf 9371954918371161194702) (lf 17114710238)) (node (lf 6789194545579406164104) (lf 127008023109831) (lf 128108608413863) (lf 3473719)) (node (lf 132503030849705) (lf 14027448523) (lf 130307900350637) (lf 3449251)))) (node (node (node (node (lf 1417373) (lf 123155503644696) (lf 1417373) (lf 1417373)) (lf 93091568025198314593337380) (lf 132506252353737) (lf 69826572574823)) (node (node (lf 50031738707987) (lf 138551887888456) (lf 50031738707987) (lf 50031738707987)) (lf 68723839311925) (lf 999920078253801626) (lf 1859795)) (node (lf 1351717) (lf 869299194036617376) (lf 1013431976714698912) (lf 3260675)) (node (lf 129205167022243) (lf 128107668906183) (lf 128108608659625) (lf 3490121))) (node (node (node (lf 12013723795) (lf 128654135607336) (lf 12013723795) (lf 12013723795)) (lf 11437512781245633052694) (lf 1761367) (lf 132507192058031)) (node (node (lf 10805813397) (lf 138552827412566) (lf 10805813397) (lf 10805813397)) (lf 139101174472877) (lf 1135030266232406172) (lf 1900728)) (node (lf 810742502202319010) (lf 55530505183301) (lf 15504007363) (lf 3260687)) (node (lf 15906218149) (lf 120410282221763) (lf 109412288176133265261609034) (lf 3424613))) (node (node (node (lf 1237015) (lf 139650057355316) (lf 1237015) (lf 1237015)) (lf 12953526453) (lf 999917878962077846) (lf 1974385)) (node (node (lf 12819095707) (lf 128658162139236) (lf 12819095707) (lf 12819095707)) (lf 4228341791) (lf 123710025162959) (lf 114852565098911132447113276)) (node (lf 126455515512999) (lf 56630687899719) (lf 1062977070778040516) (lf 3195179)) (node (lf 16040452267) (lf 14027432133) (lf 59930565189677) (lf 3375473))) (node (node (node (lf 84628054252200188107210760) (lf 119859653066816) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 105015911276715) (lf 52232909905995) (lf 1085498367650955440)) (node (lf 123708011454621) (lf 1581121) (lf 9371954918370892693662) (lf 140203706269886)) (node (lf 8560118009301034107016) (lf 1035945575865450695) (lf 1071984270166769830) (lf 3440955)) (node (lf 132504104607913) (lf 13893198023) (lf 132507057823949) (lf 3391869))))) (node (node (node (node (node (lf 1335443) (lf 3408255) (lf 1335443) (lf 1335443)) (lf 434227) (lf 16040845519) (lf 139104127590573)) (node (node (lf 119309428007061) (lf 131954281152576) (lf 119309428007061) (lf 119309428007061)) (lf 855787295844221082) (lf 122610379350227) (lf 958547)) (node (lf 2885984291) (lf 106115691421873) (lf 123710025212113) (lf 8523751489)) (node (lf 10994520702001000833058) (lf 40136939708425) (lf 57731273498665) (lf 3547567))) (node (node (node (lf 1433759) (lf 138548666662936) (lf 1433759) (lf 1433759)) (lf 103915996995749) (lf 6107619411) (lf 69826438324327)) (node (node (lf 120409073885339) (lf 1884262) (lf 120409073885339) (lf 120409073885339)) (lf 106115557187757) (lf 123709890977997) (lf 8389566517)) (node (lf 55528357437477) (lf 13624713411) (lf 7181475939) (lf 3547567)) (node (lf 1417261) (lf 128107668971721) (lf 15638257833) (lf 3473751))) (node (node (node (lf 1220629) (lf 105565196386356) (lf 1220629) (lf 1220629)) (lf 3825639465) (lf 103367511432038939215052822) (lf 131407411994799)) (node (node (lf 14832607389) (lf 128657491050586) (lf 14832607389) (lf 14832607389)) (lf 9298023808194401697964) (lf 69825498701911) (lf 8523849851)) (node (lf 1368103) (lf 125907840344261) (lf 1876069) (lf 3522841)) (node (lf 7449485359) (lf 129207314800843) (lf 130307900137643) (lf 3424615))) (node (node (node (lf 5838675991) (lf 119859250413626) (lf 5838675991) (lf 5838675991)) (lf 12953526425) (lf 48934106505241) (lf 132507192107217)) (node (node (lf 8191210140627843104918) (lf 131956831289446) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691405471) (lf 122610245099727) (lf 139104060407996)) (node (lf 89464347826477860678582280) (lf 127007083520195) (lf 1892455) (lf 3424565)) (node (lf 1450033) (lf 15906611405) (lf 110016824881924623630434348) (lf 3391859)))) (node (node (node (node (lf 1122313) (lf 98966247473176) (lf 1122313) (lf 1122313)) (lf 12550840499) (lf 62128917192777) (lf 9298240007368015970476)) (node (node (lf 7969714099905612644488) (lf 117661166649416) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1548349) (lf 121510733439131) (lf 974899)) (node (lf 12013838499) (lf 106115691323553) (lf 123710025113761) (lf 8389402689)) (node (lf 129204361732267) (lf 99135754527527676485861384) (lf 62129454227529) (lf 3260741))) (node (node (node (lf 1812127763) (lf 109962437656616) (lf 1812127763) (lf 1812127763)) (lf 846777897163571364) (lf 6107586579) (lf 69826438291503)) (node (node (lf 981871590655615122) (lf 2080894) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399665309) (lf 139103053766813) (lf 8523800663)) (node (lf 125905424130211) (lf 14161600707) (lf 6913024067) (lf 3178765)) (node (lf 11611234469) (lf 8560226109437932765320) (lf 15638241449) (lf 3440987))) (node (node (node (lf 99516071190675) (lf 119858847760436) (lf 99516071190675) (lf 99516071190675)) (lf 3825541145) (lf 122610110881943) (lf 140203773452463)) (node (node (lf 4228112407) (lf 125359358771296) (lf 4228112407) (lf 4228112407)) (lf 9298023808193998979228) (lf 52232909938719) (lf 8523833451)) (node (lf 6912532515) (lf 125358017388738) (lf 107598678058756990325784612) (lf 3391779)) (node (lf 7449468967) (lf 1053962173398221003) (lf 1062978719843958954) (lf 3359083))) (node (node (node (lf 118208171532435) (lf 128655343566906) (lf 118208171532435) (lf 118208171532435)) (lf 94905178124558541550665770) (lf 14564384969) (lf 132507057856689)) (node (node (lf 53330676293657) (lf 138554169589866) (lf 53330676293657) (lf 53330676293657)) (lf 140200551866543) (lf 140202699612319) (lf 8523735103)) (node (lf 128104984289445) (lf 118211393151171) (lf 108203214782563847118569510) (lf 3359031)) (node (lf 106114751783085) (lf 7449731147) (lf 132507057873069) (lf 3539315)))) (node (node (node (node (lf 13423018121) (lf 1245208) (lf 13423018121) (lf 13423018121)) (lf 12550824083) (lf 132506252353743) (lf 62129856929895)) (node (node (lf 1269787) (lf 126457259802696) (lf 1269787) (lf 1269787)) (lf 33539064504349) (lf 120410684874907) (lf 811059)) (node (lf 15235080355) (lf 869299194305118384) (lf 1013431976714764496) (lf 3195139)) (node (lf 102816082649251) (lf 110514274869385) (lf 132506789404901) (lf 3408201))) (node (node (node (lf 12013707411) (lf 123156577386536) (lf 12013707411) (lf 12013707411)) (lf 846777897163456660) (lf 14698569923) (lf 132507192090799)) (node (node (lf 10537361557) (lf 126458199326806) (lf 10537361557) (lf 10537361557)) (lf 106115557138605) (lf 1008927827197264028) (lf 974935)) (node (lf 125905692598437) (lf 8338874188302428700867) (lf 15369789635) (lf 3162383)) (node (lf 12685025453) (lf 58829979639883) (lf 15638012073) (lf 3514795))) (node (node (node (lf 98966248267922) (lf 128654940913716) (lf 98966248267922) (lf 98966248267922)) (lf 35737953443865) (lf 999917878962176198) (lf 9372026984762365821102)) (node (node (lf 12819112095) (lf 138553498501216) (lf 12819112095) (lf 12819112095)) (lf 4362592287) (lf 123710025195727) (lf 8255266875)) (node (lf 127005338427555) (lf 56629748359235) (lf 130307766132933) (lf 3457321)) (node (lf 16040468655) (lf 13758980293) (lf 68727060930667) (lf 3506539))) (node (node (node (lf 117658348609682) (lf 109964048269376) (lf 117658348609682) (lf 117658348609682)) (lf 105016045559963) (lf 15101272217) (lf 1085498367919587504)) (node (node (lf 123708011454623) (lf 139654889193596) (lf 123708011454623) (lf 123708011454623)) (lf 1144019871287689374) (lf 8265145767599913156766) (lf 17114710206)) (node (lf 8560081976655523119240) (lf 963883583378350274) (lf 1071984270166999238) (lf 3506487)) (node (lf 132504104607919) (lf 14027448519) (lf 139104127639757) (lf 3187075)))) (node (node (node (node (lf 1679517) (lf 125354526933016) (lf 1679517) (lf 1679517)) (lf 93091568025198314593337364) (lf 1008921229322191048) (lf 62129856897103)) (node (node (lf 10404224882845128286226) (lf 1753174) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 68723570810925) (lf 990912328639266970) (lf 1859763)) (node (lf 29139809902627) (lf 869298094524989600) (lf 1013431976446263456) (lf 3326211)) (node (lf 837765199746654370) (lf 119311039013061) (lf 16175145191) (lf 3178833))) (node (node (node (lf 14161207443) (lf 131952670539816) (lf 14161207443) (lf 14161207443)) (lf 11437512784544570589206) (lf 52232641470487) (lf 140203907735759)) (node (node (lf 12684894365) (lf 139652339056726) (lf 12684894365) (lf 12684894365)) (lf 139101174472861) (lf 1826911) (lf 1769656)) (node (lf 1026915284316102818) (lf 1459221259950268482) (lf 15504007331) (lf 3490067)) (node (lf 15906349229) (lf 129206375243971) (lf 109412288176133265261609002) (lf 3457381))) (node (node (node (lf 1677910035) (lf 105565599039546) (lf 1677910035) (lf 1677910035)) (lf 101716973658265) (lf 999917328870719638) (lf 7584211053)) (node (node (lf 14966579355) (lf 131956697071716) (lf 14966579355) (lf 14966579355)) (lf 8523341883) (lf 140202833862871) (lf 139104127525053)) (node (lf 126455515504802) (lf 56630687883331) (lf 1062977070778040484) (lf 3178801)) (node (lf 12819226791) (lf 14832771277) (lf 68727060930661) (lf 3408241))) (node (node (node (lf 101715631349911) (lf 123158187999296) (lf 101715631349911) (lf 101715631349911)) (lf 105015911276699) (lf 52232909840411) (lf 1085497268139327664)) (node (lf 123708011454617) (lf 35738356260913) (lf 9371950412022486253726) (lf 8523849841)) (node (lf 1400875) (lf 1035945575865442498) (lf 1071983720075411622) (lf 3522875)) (node (lf 864788446912544936) (lf 14966972619) (lf 132507057823917) (lf 3416479))))) (node (node (node (node (node (lf 1597587) (lf 3441023) (lf 1597587) (lf 1597587)) (lf 3959857203) (lf 8781650092566125297862) (lf 9298240007368016167116)) (node (node (lf 101715631349897) (lf 138551351017536) (lf 101715631349897) (lf 101715631349897)) (lf 855787295844155546) (lf 122610379350219) (lf 958515)) (node (lf 87650737709102135901454371) (lf 106115691421857) (lf 123710025212065) (lf 8523620417)) (node (lf 10994736874783114616866) (lf 48933703852101) (lf 62129454243913) (lf 3457347))) (node (node (node (lf 1695903) (lf 98967321215016) (lf 1695903) (lf 1695903)) (lf 103916265447589) (lf 5839151171) (lf 61030076833871)) (node (node (lf 120409073901723) (lf 1917034) (lf 120409073901723) (lf 120409073901723)) (lf 106115557187741) (lf 139103322218715) (lf 7852564533)) (node (lf 55528894308389) (lf 14161584323) (lf 6778806339) (lf 3383707)) (node (lf 3288703013) (lf 128107132035209) (lf 16175145189) (lf 3490135))) (node (node (node (lf 29138736029715) (lf 109963242962996) (lf 29138736029715) (lf 29138736029715)) (lf 3825639449) (lf 122610110882003) (lf 140203773485263)) (node (node (lf 8117414157133615939732) (lf 131956025983066) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9298023808194401697948) (lf 53332690001951) (lf 8389615723)) (node (lf 56627600613411) (lf 112163609419970) (lf 107598678076773038304280644) (lf 3162395)) (node (lf 4228243499) (lf 129207314768067) (lf 1071986469458690250) (lf 3457383))) (node (node (node (lf 5838659603) (lf 123157785346106) (lf 5838659603) (lf 5838659603)) (lf 12416524441) (lf 53332287234073) (lf 132507192107185)) (node (node (lf 1318945) (lf 138553901154406) (lf 1318945) (lf 1318945)) (lf 140200686117051) (lf 140202699612375) (lf 139104060407996)) (node (lf 89464347826477860678565896) (lf 118211393167559) (lf 108203214782563847118798918) (lf 3473717)) (node (lf 62126769446953) (lf 8707854109071898132676) (lf 132507057873125) (lf 3424627)))) (node (node (node (node (lf 40134926082057) (lf 102264782405656) (lf 40134926082057) (lf 40134926082057)) (lf 12148170915) (lf 12396644407632502292552) (lf 9298226494919463764140)) (node (node (lf 7969822186296669536392) (lf 119860189937736) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35738222026805) (lf 122610245066955) (lf 1007715)) (node (lf 15235063971) (lf 106115557171377) (lf 123709890961617) (lf 7584096321)) (node (lf 102815948431523) (lf 114912455614661) (lf 62129454227497) (lf 3342661))) (node (node (node (lf 82814444134824463330082835) (lf 1376296) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 846777897163571348) (lf 14698602707) (lf 132507192090855)) (node (node (lf 1286173) (lf 119861129461846) (lf 1286173) (lf 1286173)) (lf 139100906021045) (lf 139103322218701) (lf 1040503)) (node (lf 99517413499043) (lf 15235342531) (lf 6913024035) (lf 3195149)) (node (lf 12684992683) (lf 8560262142083443769480) (lf 128108474212521) (lf 3375457))) (node (node (node (lf 99516339626131) (lf 123157382692916) (lf 99516339626131) (lf 99516339626131)) (lf 35737953542185) (lf 119311441649815) (lf 9372026984762366017742)) (node (node (lf 86441664369572614550798358) (lf 126458870415456) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1564735) (lf 69825364418639) (lf 8523833435)) (node (lf 6912598055) (lf 125358017413317) (lf 107598678076773038304034852) (lf 3522851)) (node (lf 11879702699) (lf 1053962173263995074) (lf 1071985919098699946) (lf 3391851))) (node (node (node (lf 86871620378770) (lf 131953878499386) (lf 86871620378770) (lf 86871620378770)) (lf 94905178124558541550665754) (lf 14564384921) (lf 132507057660081)) (node (node (lf 123705863954589) (lf 139653681234026) (lf 123705863954589) (lf 123705863954589)) (lf 140200551866527) (lf 140202699579599) (lf 115457101795695841518534718)) (node (lf 128105521160357) (lf 127007486173379) (lf 131407277777095) (lf 3408183)) (node (lf 132503030849709) (lf 6375989319) (lf 139104127639781) (lf 3277173)))) (node (node (node (node (lf 13423149193) (lf 117657945423896) (lf 13423149193) (lf 13423149193)) (lf 837768498751226002) (lf 123709085556937) (lf 69826572574827)) (node (node (lf 50031738724379) (lf 128656283091016) (lf 50031738724379) (lf 50031738724379)) (lf 68723570860085) (lf 999920078253867210) (lf 679987)) (node (lf 12013887651) (lf 869299194305118368) (lf 8302034753247350751392) (lf 3219847)) (node (lf 129204361715875) (lf 119311039013063) (lf 15638257893) (lf 3424585))) (node (node (node (lf 14161191059) (lf 125355600674856) (lf 14161191059) (lf 14161191059)) (lf 11437512784544570687526) (lf 14698569875) (lf 140203907735783)) (node (node (lf 12684861595) (lf 128657222615126) (lf 12684861595) (lf 12684861595)) (lf 106115557138589) (lf 1135030266232520860) (lf 15638143161)) (node (lf 125906229469349) (lf 1613893) (lf 15369789603) (lf 3211535)) (node (lf 15906250925) (lf 58829979607107) (lf 8855486620552901755048) (lf 3375461))) (node (node (node (lf 98966516703378) (lf 131953475846196) (lf 98966516703378) (lf 98966516703378)) (lf 106115288703145) (lf 999917878962176150) (lf 9372026984762097385646)) (node (node (lf 14966595743) (lf 139653010145376) (lf 14966595743) (lf 14966595743)) (lf 8523358271) (lf 140202833862875) (lf 8255135803)) (node (lf 95668787273890) (lf 47834058006599) (lf 130307766132901) (lf 3522857)) (node (lf 11745452199) (lf 14832738507) (lf 62129722712141) (lf 3342701))) (node (node (node (lf 13745439023113) (lf 1572928) (lf 13745439023113) (lf 13745439023113)) (lf 103916399648923) (lf 14564270233) (lf 8892402629997261095088)) (node (lf 106113677893785) (lf 1144019871287591070) (lf 9371954918371161194654) (lf 17114579134)) (node (lf 8560118005452542083208) (lf 1035941177416278210) (lf 1071984270166999206) (lf 3522871)) (node (lf 106114751766697) (lf 14966989007) (lf 139104127639725) (lf 3219847)))) (node (node (node (node (lf 1679533) (lf 126454038577176) (lf 1679533) (lf 1679533)) (lf 93091568007182266614972436) (lf 1080978823360118984) (lf 62129856897071)) (node (node (lf 120407194837147) (lf 1785946) (lf 120407194837147) (lf 120407194837147)) (lf 68723570810909) (lf 999919527894007962) (lf 1728691)) (node (lf 55528088969251) (lf 4765294659) (lf 1013430876934635680) (lf 3416479)) (node (lf 1053937981860438178) (lf 128107132035269) (lf 132506789404873) (lf 3359063))) (node (node (node (lf 12013756563) (lf 138549740404776) (lf 12013756563) (lf 12013756563)) (lf 11437512784544167936022) (lf 103367511432038939215151174) (lf 140203907735727)) (node (node (lf 14832378013) (lf 123159932829786) (lf 14832378013) (lf 14832378013)) (lf 139100905971885) (lf 53332690034775) (lf 15571026104)) (node (lf 1026919682362613922) (lf 112713432342723) (lf 15772442819) (lf 3277077)) (node (lf 8707709976289488486564) (lf 129207314784459) (lf 131407546245323) (lf 3539301))) (node (node (node (lf 47830433718291) (lf 109963645616186) (lf 47830433718291) (lf 47830433718291)) (lf 12416622761) (lf 1777753) (lf 7584194609)) (node (node (lf 12819095703) (lf 138553766936676) (lf 12819095703) (lf 12819095703)) (lf 8523341855) (lf 123710025162911) (lf 16980476124)) (node (lf 1384489) (lf 56630687948871) (lf 1044961022799544484) (lf 3211569)) (node (lf 16040452263) (lf 15906513101) (lf 68727060930637) (lf 3441009))) (node (node (node (lf 119309428007063) (lf 125357211287616) (lf 119309428007063) (lf 119309428007063)) (lf 105015911211163) (lf 104576584825608357357961290) (lf 974965)) (node (lf 864779649745649816) (lf 35738356162593) (lf 1843297) (lf 8523849825)) (node (lf 58827831877675) (lf 1646665) (lf 1908841) (lf 3178813)) (node (lf 1080961229026328744) (lf 16040714443) (lf 139104396091597) (lf 3441021))))) (node (node (node (node (node (lf 1597603) (lf 3473791) (lf 1597603) (lf 1597603)) (lf 3557187603) (lf 1712209) (lf 9298240007368016167084)) (node (node (lf 119307817394313) (lf 139650862661696) (lf 119307817394313) (lf 119307817394313)) (lf 846779546229620890) (lf 122610379350171) (lf 1007735)) (node (lf 11208532131) (lf 106115691389105) (lf 123710025179345) (lf 8389533793)) (node (lf 96218878664867) (lf 99135754527523827993837576) (lf 62129454243881) (lf 3490115))) (node (node (node (lf 1695919) (lf 102265856147496) (lf 1695919) (lf 1695919)) (lf 103916265447573) (lf 5839151123) (lf 61030076833839)) (node (node (lf 120409073868947) (lf 1966192) (lf 120409073868947) (lf 120409073868947)) (lf 139101174472891) (lf 123709890977949) (lf 1675407238955302964)) (node (lf 55528894341157) (lf 15235326147) (lf 6778806307) (lf 3178761)) (node (lf 4094042157) (lf 8560262142083443769540) (lf 132506789388489) (lf 3539287))) (node (node (node (lf 29139004497941) (lf 1474612) (lf 29139004497941) (lf 29139004497941)) (lf 4362543145) (lf 119311441748167) (lf 140203773485231)) (node (node (lf 1302559) (lf 138553095848026) (lf 1302559) (lf 1302559)) (lf 9298023808194401632412) (lf 52232909938767) (lf 8389615707)) (node (lf 56628003282983) (lf 1026932878649893058) (lf 107598678076773038304280612) (lf 3440927)) (node (lf 7449468971) (lf 981897982156300482) (lf 1071986469458690218) (lf 3506535))) (node (node (node (lf 5838725143) (lf 125356808634426) (lf 5838725143) (lf 5838725143)) (lf 864792845361676440) (lf 123709622509769) (lf 132507192074449)) (node (node (lf 53328528793625) (lf 139653412798566) (lf 53328528793625) (lf 53328528793625)) (lf 140200686117039) (lf 122610245099679) (lf 2089087)) (node (lf 101716168335525) (lf 127007486189767) (lf 108203214782563847118798886) (lf 3506485)) (node (lf 11215908654132681343016) (lf 1695823) (lf 139104396091627) (lf 3473779)))) (node (node (node (node (lf 145140367032329) (lf 105563317338136) (lf 145140367032329) (lf 145140367032329)) (lf 12148170899) (lf 123709085573321) (lf 9298240007367613317292)) (node (node (lf 7969822190145161576584) (lf 123158724870216) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 68723839311931) (lf 122610245066907) (lf 1007667)) (node (lf 11476983971) (lf 106115557171361) (lf 123709890961569) (lf 3162371)) (node (lf 129204227498147) (lf 119310502125765) (lf 57731139051561) (lf 3211591))) (node (node (node (lf 10134659219) (lf 117659019165736) (lf 10134659219) (lf 10134659219)) (lf 828761849185206420) (lf 14430134467) (lf 140203907735787)) (node (node (lf 4093878293) (lf 123159664394326) (lf 4093878293) (lf 4093878293)) (lf 139100906021037) (lf 139103322218653) (lf 7986798679)) (node (lf 125906229436579) (lf 14161633475) (lf 15504023779) (lf 3244301)) (node (lf 15906218155) (lf 8560262142083443753096) (lf 16175145161) (lf 3440993))) (node (node (node (lf 99516339658901) (lf 125356405981236) (lf 99516339658901) (lf 99516339658901)) (lf 35737953542169) (lf 122609976631495) (lf 9372026984762366017710)) (node (node (lf 10805829787) (lf 128657893703776) (lf 10805829787) (lf 10805829787)) (lf 4362592315) (lf 69825364418591) (lf 8523833403)) (node (lf 96218610196643) (lf 1630279) (lf 128108474425541) (lf 3375401)) (node (lf 11879702695) (lf 1679437) (lf 1941613) (lf 3441003))) (node (node (node (lf 117657945956498) (lf 138550948364346) (lf 117657945956498) (lf 117657945956498)) (lf 94905178115550791936065562) (lf 15101272265) (lf 132506789224625)) (node (node (lf 106113677910169) (lf 138554572243056) (lf 106113677910169) (lf 106113677910169)) (lf 864796144299262110) (lf 140202699579551) (lf 140203773386943)) (node (lf 101716705222793) (lf 127008023044291) (lf 131407277777063) (lf 3424567)) (node (lf 106114751783081) (lf 7449731143) (lf 130307900350669) (lf 3252619)))) (node (node (node (node (lf 147339658756124) (lf 119856968712216) (lf 147339658756124) (lf 147339658756124)) (lf 1482805) (lf 132506252353741) (lf 62129856929839)) (node (node (lf 50031738740763) (lf 131954818023496) (lf 50031738740763) (lf 50031738740763)) (lf 35738221977645) (lf 999920078253867162) (lf 111830139851395718072385586)) (node (lf 8338730055520019054755) (lf 869299194305052832) (lf 1013431976714764448) (lf 3227907)) (node (lf 129205167055019) (lf 128107132035271) (lf 128108608659657) (lf 3457353))) (node (node (node (lf 10403111059) (lf 126455112319016) (lf 10403111059) (lf 10403111059)) (lf 11437512784544570687510) (lf 981902380672499858) (lf 132507192058063)) (node (node (lf 14832345243) (lf 131955757547606) (lf 14832345243) (lf 14832345243)) (lf 139101174472885) (lf 1135028616763637916) (lf 1900760)) (node (lf 125906229502117) (lf 55530236715075) (lf 15772475619) (lf 3244303)) (node (lf 12684992677) (lf 120410416455883) (lf 1925227) (lf 3391845))) (node (node (node (lf 98966516727957) (lf 138550545711156) (lf 98966516727957) (lf 98966516727957)) (lf 106115288703129) (lf 972895731106496662) (lf 9372022478413690945710)) (node (node (lf 10671579287) (lf 126459138850916) (lf 10671579287) (lf 10671579287)) (lf 4228341807) (lf 123710025195679) (lf 2072701)) (node (lf 126455112851618) (lf 56630151028807) (lf 128108474179749) (lf 3162411)) (node (lf 12819226795) (lf 15906480331) (lf 68726792478821) (lf 3285391))) (node (node (node (lf 84628054252200188107210772) (lf 117660629778496) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 103916399583387) (lf 1008925627905540248) (lf 1085498367919390896)) (node (lf 123705863938201) (lf 1144019321196232862) (lf 9371954918371161129118) (lf 140203706269886)) (node (lf 8560118009301034123400) (lf 1035945575462789314) (lf 1044962122311188646) (lf 3391803)) (node (lf 132504104607917) (lf 16040730831) (lf 139104396091621) (lf 3375485)))) (node (node (node (node (lf 13691617436) (lf 128653061865496) (lf 13691617436) (lf 13691617436)) (lf 103916265447603) (lf 1080987069898670284) (lf 69826572574799)) (node (node (lf 102814874558611) (lf 1835104) (lf 102814874558611) (lf 102814874558611)) (lf 95509714830349899919622172) (lf 1810525) (lf 15168323762)) (node (lf 55528894275619) (lf 97322144410151951708749891) (lf 1859683) (lf 3482023)) (node (lf 1053944579064430763) (lf 128107668906181) (lf 132506789404841) (lf 3408215))) (node (node (node (lf 14161240211) (lf 139649252048936) (lf 14161240211) (lf 14161240211)) (lf 1515577) (lf 103367511432038939215151126) (lf 140203773485287)) (node (node (lf 12684861589) (lf 125358956118106) (lf 12684861589) (lf 12684861589)) (lf 139100905971869) (lf 53332690034767) (lf 15571026104)) (node (lf 1026919682631049378) (lf 125907571876035) (lf 15772442787) (lf 3408153)) (node (lf 1433647) (lf 120410416439491) (lf 131407546245291) (lf 3359079))) (node (node (node (lf 2080579607) (lf 1523770) (lf 2080579607) (lf 2080579607)) (lf 12416622745) (lf 53332287348809) (lf 111225344864161882050265136)) (node (node (lf 14966579351) (lf 139653278580836) (lf 14966579351) (lf 14966579351)) (lf 96114251527134608856825886) (lf 140202833862863) (lf 16980476092)) (node (lf 89464347826477860678582308) (lf 12027664488512367419458) (lf 1062975421309026468) (lf 3375413)) (node (lf 16040583343) (lf 14832738501) (lf 68727060930605) (lf 3482023))) (node (node (node (lf 119307817394325) (lf 126456722931776) (lf 119307817394325) (lf 119307817394325)) (lf 102816351084699) (lf 104575551798932480008470554) (lf 1007733)) (node (lf 1008894837821505688) (lf 4362477601) (lf 106389051217826615441096736) (lf 8523849793)) (node (lf 58827831894059) (lf 44535120453701) (lf 62129454243941) (lf 3277119)) (node (lf 1080969475564863656) (lf 14966972615) (lf 139104396091565) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p1831831 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ac43f387e10fbe20043dd87c50ebe15142b2856704360cdc1ab872a86bb18d431788a1143e298c31e863b0c22229445180290d5e1b7406385cf0cc217f44cb86b7015a0ac405a845d10be08143698927113a108c1ae4927924e29ae24b8499065e0f2250fc5210a4623823f9c6b3140a287c50e435d8d2e1f9c3f187df0ff61f443cf85b90b760d741d8817d02fe1cd2399c7f30e6529a64b9821894cf0c8c1e4477f8aca1dfc2a24a658d2e287c21e4a639152297c530c6a51141297e36e86e1136a211a3dbc7fb0f6d29761028218949f1abc5274a5b811e0244017807294b324d411a4a57840624aa52ac63f0de11ee63f887b88f2b1fc43ca47758f061dd2529c03d0151294631a86f0949f10f42b28a4d92661e8a525c375000a001c1968a49842a1a7a523c5950ae92916107869e9487174451e4a4180c6092450e82d5144608da51fc003000e10da51ec5230a8d24e611b893904691cde39b80209427289c11b47b18f661ec2483c005014e284a13fc69d078a241c13f849c9477052411c4a3984160a0a3dbc7b712b928de3098a358a521592519c20304311dae3b587bf046a159c16686110de528c62a0869e945f1a94092895c937b26f43b54a2d88da27021b4c3690b4211ac1d64a2b88d61af2514c1490acd1c760a486970ace1c743f14a27900a1dbe3f8876e944b20143e1c7f10f85288e3d287b30ee52886041807d0081150600180050a81287e3cf87fb0fc528763598063087d286e1458218943310d405449a99352151a50bc25d0d71285625286e094270f2424e4a118a821a7a507c209046d2836311856694170ce42a24387866e0d441c34a09859e08da503c59b0d71281636982090d2d280e074804700ed1c4e3fa87128e6b1cd40104a0180c608e24ffc04704351cae02289308e231cac00b470f8e221c3a4fec35908792646216899093f705f40c0848108fa025404c83b5076224124fcc9730a8d0b1619183d306950b0e16280190585269e20b89a6807300e40364975857625d24fbc3dd07b215624fac63902a615d24f9c9f3095a180436e49f3931e1b7436f84af12e927c637886f505d225524e3c371138d27be1f1801f095e18324f6c3df068927ae003836f13d315cc4f3c5770c7205524f2c8cb08d222c24f1c3df069527564ea89e31056163444849e38b22162c41a49e18c7219e24e5c9cb107620ac01485850c9220da4e5c9e10b2216244e588e293c3225c01485870c92224a4eac9d511b5276e4eb86010c06276a4efc52f0ab927764eb85ff0bfa276e48e801f13b30aec37049d78dba1b7c15c891c93ab225c2c7883a93a72744449858f106d27462c085831055273e06880dd062d2476255891c939b0d9c2b949cb8c9200a24a6c639129927260f886788f2f1f7c3cb49c78c6e15ca4e2c1b7003d270e28f81430ae9270612f86ba8fff097c35c47258f6a186439287ff0dd926fe31786f0937b20043da47a18fe21e823cec8010f3926ee0f281648eff25843da47398e721f5c3bf49b5857e0af44da49b986b215924dbc5310d3d26d62fe801e9367082c150822a8f231efc400879093631d3c0b0499b885a266a4d7c32106e926b60538288935717e400f4755856e1b82391c7230ea926a64b887b4934f17e433d49978bfa265a2a6c5210ac915262a486810a9926962008678934713b44d0c6490de125e637989790de9267e0ed80288efb166c35b429f8efa0a7a4cec2590d751d863fd87609337134422a49998ff61eda4cbc5ff003d26563cd874e8e831ecc3a047538b5e1ada3a2c7f30e891c7e38f875293271a5c3af88010fc1264627183c30939263e301801e931b168c4c5c2610d71262631a86f28ff31fec3fc498788d21ada4c2c46909b6146c22a8459085e0fcc35b839706e9260e23586b693031e6c3af490185ca240238ec71d0f8125fe26d845492fb0f1424e47698e461da24bdc26103f205da4bcc4ef12ef18f401449758572007a4b9c92d0ec925c640087fe92df139422d47998b2a1ada390c7210f3125b62f686de92d710f437689698f421fc4402496784b21ae2263c4dd0a350d763578423098e0d7421e4965840a0a5410c49638ebe258640087be92bf0f7c00f495d8a42151a4adc4730d7525061ea894092b315742ad83e10bf6007a4abc55d0ab60f841a249558802252a4a9c1990b99254629185d10b75253e0a885a30aed253631b80288f9720043e5494b83be00a24a4c3d7035e007a4a3c3d709352516120857f0d1a1a1c0f28149024a159c4a1c15f0f7e20043a7494187ae1b7249fc189050924f617682eb005124ee31d86f09273019c0328930926f08d42b389358ee224ce3ef87c49263052c0a688fb91f60002497c0a7092d24b638f87ba9257018c11b4929829208d2493c4eb124b13a401449238936248621a891f8866002248ec4a9003d246e158890292330ac4157801e922f084448ac2130011244e2e385cd03760f5c00f49118146240a487c3bd003d2436323890b8c8a00a239ac7350e5b005c38ac7150e59242630985668e1f1c3c00049078a7a0f142e549058002005c38787f30e551e6e400876a8eaf1d5c3f9879a920717d42f9801e9203082c150828291ff0da422948fd8d5e159247dc0210e261fd439a48f98e6a008247bc3270646171247ac42f08620022094c129045d) (q (ReplayFast.packedGroup 6 0x2ace1908576870b0e142c08ab28fa31f7c3e84ab391422ac61308a708ec71fc43b14aaf899222723e6c7fb0f992ab605883149527130c5494aa98bde17141e98558950f02dc1414a358bd217ac00f473386e21012010c7330041262e0d7819c8717136c37a433b86b228d218ec38907160c7419d44a1894222723ecc5110cf51f1633983dd0cf10e164c58261155222a4543889b154222242d585a30b62228445188a7070a1efe37d88aa870b0d642908aa911521a842ed86b30de61bd4308877f0aca1efc3e288010fbe1f643d183850cbe1c1c0f1889f0632135407d889d1026108c3f1438589760d642058385113e293c26a8a629527080c3598063048a08e45118442950f09845438a93115609845548aab8df622a2554c2a70dbe1b841898315036a0f8c553c0bd003d2a4e1308a93154b11b435d4aa38b561af2550c26115391d7607c83168e53148445047158e521c4e389800083cf079c00b87150eb92a7e15386de953b16cc35c4a9b8ba2229254cc0310166015254bc111021e0a0254ac06310251ce62bb814304711876358814b0a5a159a16fc61b0c3a008439c82de95271bcc37a840309de136c49381ef06260c6415280fe952306641404a8f880600a2546c42d0d3d2a2e06780b101fd2a2607980a501c52a1e4538a738b621ae2538c5ab0d7128ae2d98a2a94d316cc35e4a638846227252fc4190cf126ae1a1855892270a2414080b51225181e2fd89aa8c0b181400e8606946300fc518490d85da24324d8c5210d5218642b349af84120b6c13649858d5a1acc45d497991ce1aac45949378036006430442f3892a06ec05a8941003d0bc6179802305e11f8e031846308811eee25684af003d1eb600d801d05811dae117822b017e01421c0c3dd08350dfe1238209059e08d217fc5b1142d087e5418979150629dc10f863d03a21bc426d8a730b622a1c45186b1150624f442f8a771506087c31e81d10de2136c53987bb04120bfc416435d8fc61a5a17fc21f05ce0bfc11f824704961aec236880e85ff0524543821f03a218f437884db150629dc5398a690cee179c50f857d09760b9c01182cd06ba08d43b5877110021f7c3da87ad0e9e1f142b48a5f10ea173c4cb80c3069e15f453b86e1093e03044238889113e0bfc2a48119046608c435a825f0d3a00e422b42ff87020dfc1c184ff05fe058a3ddc5a51141087e541893d059a0d745438a77005213bc17480d301ba1bc44df89850c22298c10f842f06ea116423689af14e21eec2be85a510fa235c46c8867103620d412982090d62052429489368f772a1c1ae8a7102b21a7434c8a83005213bc4df8a770d7208fc13387bb0bee17fc46b889111b2219c40d8835033e23d410486b1029200342948589022e1dac08c8801136129c634c85b10d72097442788f50bee04ac2ad49af86ba26bc2d886b904ba211a4d7ca83005213bc4df8a87143e037453b821f085e0dd422c846d0de21844174893d059a274c42f88751146204c416825304121ac40a489368f771b7c33d82bd03f5087e27786f10c2203744df82e9150624f41668a8714ee1eec22a845b08da0d3c4d78375065a1a7c1008a890dbe088c10f85610d7215f42d88a8b10fa206c41a825314e12a2e50f88a3105a2a2c43a82530e552a2e40782470e552a2630885f70cc21ae411f825d14e2287c4e9882d11461cae358872a94e3235c44888d9106a1ac429485890e57052452c856486bb2a1c5418a77042e0d74272842d0dea1bc449e863d005203743dd435d950625e45438a710e562a0c49e835d0dbe17dc4504a87950618d4528877d0b361bcc2778a858892267c2bc4a719506179c31786df0de624f4538472b95061cac2e786df150a0d72395ca830e562a164938a7b8c7a29b617586f28e571a945418a7714f60d74536846d08d21b8436f85b107c61ae420d823f04c22a043954a8389da24ea395ca1f042e00a406384ef0dea1bc406e86110f761084101885f10ea227444488a310260a3436a86b10e561a5a540c1f10c7a19e2536ca7b14ee0d7436f85f70b9e29b431a8a510b361bcc224857314ff15e429d8a6f83b60552536ca6113a629bc53e86f51276080c01489d305d229b2537c63d14de1bca53ec4ef09da00a253dc35d0dbe17dc2e7877d0d6e15f42d886610de21bcc27684ef005229be53082e7040629bc536ca6d10be0a3443a4a6f94c2219c43e828d040a29ba53bc46b0ea50d76538863d0c7618bc1ae8a7709ca10b425486f50052036406e849d08b60ca41e44a7786ba030c538863b0c7a18d453b801d005213bc37a80d301ba26142594a7786ba030c538863d0c76085c1608a7714f313bc01445618b4a158253bc63b0c7a29d637a82e900510d7653886d70dba17dc1ae4a638cc6298a538c6f10de6136c27684ef149629c435b846b05de0744539c6730cf217f420d4a718de61bc427684ef1496136c2be859b0b4a16bc2d88a6905160bbc0e886770b9e29841018a6f914229b64168243140a228a534c66914c7106c1ed86dc94970b9c0144927805224f427786f486bb298c450835d124d28160928a69145d249e31a862f143e0a2c10b863d0c76184444d88a5114600a436e80c709de173c33089970dea1ae435b82b101ba08fc236846b10be204c44482050d621cac50284210f77292c22d472b8b02) (ReplayFast.packedGroup 6 0xc041184bbd8eea08e25ddc26312b52ee6033843e94870d643f1458d8b1a290a5dbc93515b52ed630985290e392ece0e981fc976303ec0444baf823e1c5a5d6c4d50de92eae0cb85c697530b5411a4ba781c2036c1424ba589be24ea5d1c46913392e8613286ba973f1e143f148fd86b214a447e4b9d8d6624aa5cdc5a106e52e6617286f4961715a40308b0a972f14a45274b95820203f428480d30de927f635789fc91fb184c47e4a3d824e28f25c9c5f10bde007a5c8c01b003218325c7c6af08822e3652685688f231e441c442fd8292018c35783590b1200343f187a30f4e1c7c3a1877502c601e417e823a971716bc1d74b89857a0afc00f495f8dbe1b7415e82bf12bd271636f86dd0ab6030c4e24b878eea1a5a5c2c32106f52e0e14181ad05110b7e101857f0a4228bc3c581490f6a0a644b0879b0ace08e411a80cb05bd2e0651c828703ae262a5afc1350ab5290e352852316be290a5bfc5470d26086206ac0d501f92df65af854496f717c42f7822b045e02fc00f4b7987aa007a587c537161d2dde06b806c96eb14e45b9c53b0011072611b81c90471081e022820704352426294890896e318b42ba4b6f8232259258ac5cf0bce2c525b6c4c911612dae0fb8676838f071c47c4b6983760b025b3c39106420d1a5b2c58d14852d8e1458a5c96c32c4c25786e0948704945214b5b88d2226a4f9c46f163927664f984af13b12b8e57184af16b52d7e496874696bb04940b0498f8c02263a5adcae316260ae43dd4b598a520d725abc5d10a892d562b2869108792d4e0a48ada96a314b40a28566969f0c8c1e98346969b07040b14b4b88ea1eca3c7c55b0abe16a41a2435f8f1e0d7a47fc46b11fd2d26562849a93ff27fc24a4b478bca15625a2c55f16871e942e54b418a7e1a7a4ffc0db09350a4e102829313fd2bce1048af2967f14842c1854a967b16bc4534b3b92661d1a59cc5a908ed2cde429861510a92cd637086df0c062472599c5310ab52cc6087819a965f11d458e4b2d859e221a595c7490f6a151a594c92d0a8d2c9e1b880288387070c0e5815e964b11ac5754b238c3221fa590c8db0c2a236258fc52311692c762d486b6963712ac4ec4aa584c62a92148c2910242297258cc47515d52c5e29885f10abd18ae29785930ab50f460928521145e18ac1e84549824a1522179c6e10dba0bcc24b4b15947a2292574cae3095212ac5744b1392061b7a588c3fb14cd2c3e3168572961b21f42ca887e8fab166c45145e388561c5a1e8c54b11f20f4439640178bc6005c3ea410583020412585c147028a23ea203c4070cf52c262038676960f15742ac81b902712c164fb841a941b05245064b03885610a404b88fa960314c42f686dd0dbe15641ef8aff818612ca57ec155000e041c4ab4afb913e117c4444af986b2293a57bc5a50ab52bd616d89288d83098c3604af385b608da578c40106e51cf629785950ae51c662fb85588093012438c873c95df02644824aed81ca0c62575c5a10d6d2ba648189750dbd1e3636a889c800300043c64ae78a42148c451863f11492b9613186ba87d70fac47c4ae38dba1b8415d890295c3212c25e88488a4f227c44e84bd11351496292852711f51f7e14687de95bf1b3c366886295bb2b7456f88bd099222ba56fc4c1098622b256ec8d5117612f44644adb841208d20c5c18b0b912b661fa83ff0759244e0cc891295af21ac44082cf04d92b5606a80fe95a707640ee811695a3054c2bd4acf804e0fec2e687a903352b362ce857295971b24362886a941b14a43548a0c93d727ac564c8ed0bae237a563c6130b712b1606d80a893d723b44f588de940b287c2eb854493d7148c2a245d38ba623a42eb88da9003008c27c44f58a7e083434f44f189ea009427847fb8d921b0c43840df81be01ca3fac5390ae51fc61168233041a04ea3f7c247049220222e9c5d30bb623623f6c063102d1fae36386c910c51fa600d80a88fcf17143d4860e8f4b04243d247e5824a25923f0c22f045a06dc09d47df840a093409282188faf0f1419947b38b521af23d4c5c5035e17323d2c1ab02711e2e2c18a048f0314e44f540178f02005a000c78100011c663eb87188f0f1f5c3c547178fde1c5a3acc7f50eb11d2e3f8874a86bb1fec1ae41058ff604123c1c7fb0f511dde3fd87768e9320043a447318f061cc23bdc7830ef51d0e3c187428e771ecc39d402d8f6600b23c2c7b30f490c7e3ef831e8d4f1fb435346978fd61a5a3a6c7e90d2d1d2e3f286968e931f8434b47478fce1a5a18fc785063d1cee3c3831e820b1d2c08247318e9a0412066c74901991cbe3a380cc805b1cec01640178e62005a38dc72f002d000638d80008e331c6400047178e2e00024a9c53f12a524e6358893893f71b4c4fd42df8c320b7a520c6b3148128163528a048eff14843bf4a31807a28c2483c435120d2aa62988aa88fc71acc3f14a03849e280a4d8c57f136128be2c18a2e93eb14ec4fa49658d4625924a7c53b129d26ce12c89b294cf0f4c5334ac38a6217bc2ad4ac1818612e455fc01d05952af61538a14870b098453983849577100c1fa8678957319cc1fb867a870b0e1417288ab114e1bec38088a9113e09841538a9f0d761b843dd850f156f06d418d4ab5924212521c2c98d07092a8637e889e870b228c1c28aa11111))) (q (ReplayFast.packedGroup 6 0x1bca15ac04f04590ace15a82b3003d243e24b84950146243a49cc76f0e9614ac49c4b31855e1a7436f81af17d200fc14347a98d3217343d48b30998310d40044cbf8ffe270423a85b481ab147406a851290c71b4c3688862997b193c4b987e49977168435c4cb9825615724dac6e1136a1b724c9c7df0d4a14844c94af18aea2bc42bb4cb780220ea20cac1950051292e37886f301c2137c525412d8d3a04b415e8230996b15ec2ba859706e532ce32586f299630a94151801e8e6b0ec439a4caf86b213244464cad8d421a8c4274cab8c6218cc0144be9850e0a0406c8be899530a041418191194f028c00f459d8b3a18dc652c3670af1328e21184bd13f9306e2918c1a994306dc09f4c9f816a02aa64ecb890dbe326e0dc8230993312ec37a479d826a2d7c2ae83e10f39325e28b851b07b6107264ac6b1146e24d411b439789b60e2c37881df05de318c0698459072e146a4b7c4db07161bc4176895508a61164218806c881306ec0dc823287df16841d583a708ea004217dc2b1055e09cc00f891d077a126214fc3fd085a12744b78495006f02dc01b41c3805e01b20d3c35708120e22057c24302921ac42c185210d4a04942a587b50f7a25843cd87230ed230cc2b482350472070c0af8219043a0fbc06581a705f602bc010829e992707740aa497f88d225fa363cc9311e61b1c4644c938d861b344634c8b9416324c2f686db120617d405b80c11916082c143819917cd322e645885e9927322c36f82ad10bd066e2e585c503b2066a648c06f01c5323e2e285c90a7e32360eb819a99171b54505889d191312a42558b891625282e50586dc990f17dc4d589c4990b05242c4856897bb09845ee444386b2118c3578c51149a110a641c3f906520f1a640c3bd003e129c04e849698ff168c2ba46f98422002206bc64b0df100de06b803698fb188c4294c7b8ce619c40fb84170f7625d43714c7981ba010263bc2db041208f263ac41d0a2531ce28580f9146a19da638c46908a531be1ae88030dd91dfe1ac86230efd31b623786ff0df6210c42a85af1786297c131826103e6004456c802898d7215437d8858971716bc20c846f1786144c131826100222e2c1d6832113c531a6104884098cf0f541e44a0984822822632c86d10ce209c16f886898c703741774c61803212e201bc03701512d9637a8b650de1317e2c0857f112d1286250889e98bb0b1424e8495016e0f7c25c4c5b8da2316659d8a3698af13b462ac6450de1314e32386f29827077c3284bb585d2292a5b2c0dd12a9295e0ee802885bf176c16f4a058b0e2ed217ec46305f916de2db8a04947b091452b45d98bb228f2327c6a516c91936059801e896b1934013864e896312c400d84b4976b1ac45da45498d4a152217ec24705f92be63098af8940b1a8450246ab8a46304a030c6ab00c12ea63568ba894af1acc52b4bd5849a2f521aac6ab06a90a5e1268296947b1a9451e4acf88062b3a628c58511f92f4e3558bd295a314ec56847df8d4a1f7a4d7c6cf135d303629f8c0c966307545984c2d87f230b25f7c10917dd2dde01b8b76939b27340144c4f854e1b82519c24114652ace5598344989b0c941a2444784221a7a129c4470d6d0596006825302c9312e0838576865f0cbc1e34c498b4a259a623ca3f0d3d3116088815498872ef43e44549848604942a4897314b93106084813a987f0ab4372496f885a25ba61ec00300a9283e1678a0e96ff26643b08b7e987718bc61cc2e50de530de1018238932b08e44ca8160986b2a940364c338a42159a618c141022d30be083813a985b0ca41ba4c2b88621a7a614c5e70db9309e21184c913f930962ca86b898470bd4087828880c30184267843e925f10d449749bb801a094c4dd4c21878a125260fc3250d3d2be62c2852915f10cb61968374983b029c1434c1b8bae151a041c08300ad3066193834a982f029c24d42df8d620b7a60ac2430f1524ae1ae876d12550ebe1d68b85075d27e62c7812513f21f7a609c5d10b7130464388a0d10d5303e0028050981b06642e5479d845e08ac05f879c96ab0aa4155801e9617083429a822f0456156c2ae80bf07c21e760dd801e887b25843ce8b55087a110c3148691084a109c5854b5592c21e745aa4c0b84ba097c0084af988c62be2604c3e30186007a2f1c4290bc5301e60184af0f76265c602c2af0dbd300e37086dd0562265a505c903057e1b822eac6810cfe17541d885b88bc31a842f08a0a9803268c5fd8bff805213bc5fec2e90de92fee32582e70de52fe601a805297ef2d4c3598235046e0524031881c96a722cc43086b116a52fd606180b705090b7e12182de97e70f4c1e34bf1816a02a25f7c1ab03352fb605c831697d702f407f4be9816e02aa5f3c22d0462097409d43ed88820fb421f41c3828e070c2b34be582460474482407780c601da5f1c5af17ad2f862378aea97bf11bc5e14bdd8b621afa5d5c5370c862eaa5edc63f0de52f66331851897af11bc35b4bd5851a08143c54bd38846132421f4bd1884612f421f4bcf892a100c2e24bcd944611025e5c6c516b10a5e14b812104312f2603980df01ba1bd22cfc59f0ae92f1e0ef82f485a71acc101824105a6019c11b4355899a0d5421e4bc58d761adc2d58266978716bc35f4bc182aa15ea16ec6ad05ba017c11b4bbf845e) (q (ReplayFast.packedGroup 6 0x30444134b37966e216269dc3d306460d12677c03d060a037c173854f124233ba5a9cb53105d33be69f89251a6d00f601e82f0872333bc3458709110d00f669f83050aae153c06f8d3b097613a437784e514ce267c1c8857b0b4a16a4490869f093600f46898ac5016a08546a2c2331a87097c221c8a51136222445188130886229a6a0c87710e621fc62888829a7f00945338d169a7b0814146826c9a77037c4908497092a03645338d39804e0bba69bc69f092e125401e8d329a6b188c3764d3386460022656ccad1a6531f663e88508eff175c3bf4a2791d6215c45c88e51046188c51e8a270dd934ce46e86a510ad0e461c88d3186420dca697c8550e12210a696c39d07b2106a5e0c5a3178134ae490849b1a53029c0044d21893631b613d869e956b05244844305860a1fa616280df1242126c053827b00120c9c34f430581be0c141628d1705ee0b1401484e915690c1616280df1242126c18280230fd216845188bf10dc915262a486cf0d9621aa2a4c8710da623b2182c023058a037c490849b1a261fa41cf849503be347419a857d1a4234a469585a10b6627ac5cb851d060a03e40548005007a0d2c00e8be711521bec2a48c6c9a2700c46894d2b858a248424a82f11a530b9c26a8d279a4a23bc442870d11a534964538d238e1221d2565cacb10de1b4c4754d21804616bc3f44b5791ba23ac5ab88ee8fd30d241a680050fd134761ce83d906990b1e00d801d058d34661c8832106912b2668e88f28533237c42c883f11ce221c564820304860a643c54d158d5a1ac4473444380c6110a60dc44906e527ae46f88f30d4215c436245d38ba6346446e45a78d42306a06fc0df000e34544f585350aae24f468f8029014a038424c8a67077a06641a285c70b2e169c32a4d1f8422076c678c193022d30c6176802893d7345410880df000e0cd42be834b058a0d2400e83d9181a0e7c4f580e10052267c0c982e105d616842d985af1a3e30fc6788c309a3f33ec2b886c50d163476477870311091a2e37d8cee8ae31b0c4c2868b09a215c268cc8eb0ba223ba678c6990dca09cc24d49eb99e21264052802905d616bc2898b968d8b20fc47988e711da23c44f581490f6a258448446c38d8a1b0a68ac0070006345434c854f06960b1400d8b490929345606f8d190b52345268dc1df03ae171a68ac0df1a320e741c8839f000e0cd41a582c51a2e006c68a801d0052077c2e28d1b0b6605044ce82f08d871b0c479468b8d5a1a2c344883f11ce28144764d1b800602a424c802903a2077c17384d509ca126c33b8ad108421b7467d857d1a3533f667e88a699f733ec4544d1b943e33cc68e886f11ba23bc47586d30ba2346a68eca1f19e6174c56588a71142346c42d870d10c9346e1048b7c9a33001c1a483450a6a155c00d83d31a2b345468bc0e101b2126268ac0030052267c05481d709361a7408b4d13816602a2688c019033d343e2d28b979a062e5a2a4c8e910da236c477883b0bae0a542a44d098af6044434f40df800e342429a855701be0edc3c74d0d8a52159a685c8a50a52228a06fc0df004e009417b8d090aae14d406f8025000e000c68080a900361e3a684c0df004e0094003800306960b1400d80a905ee340627484988b6f152c2db8853024a20e2361c6c30d9623aa67fc8d90c46235a06fc0df000e33b62d785a506912e5e68588ee815f2374472883d10ae080c057457191e23404477456f91e222dc26188d0888f14ec34f40df99da001c2b885350b52155c1a2856f00360f4c27184d3181a111c21086dd097616a42d580150b2a000c2be8d0901be11745cb8cff1a1723cc38088d299ff15f42d4859519fe2e5e45b88f111c623a46838623172d3426681889911de22e447588e515f2208a683c8e306b2225a682c159022d15c6676800706960b141a483d9072216842b884d31a061b744544a1f943e236429488d69a0733fc4788d018dfa234267fc6fb19fd037e013802505ea037c4d9826300aa023267fc70711a933be47886ff11051b1636186c511d925e644d86af12f115c660684b5080915be67785570a6a33b41088007068a15c41e98c0d093212d413e856f022d33be29a8211151933b61088027000e13a467685350b52155c2ca85ab02b2045c1a2827d07a61262676c00709d20b941a582c506920f64677839f19da33da67ec7090e0e21ea67dc6a1114133e644d881308c2227a67bc8a710ea33d6386889e99e71acc35888b299e3126413986e48ae3155c29a8211000e0d141e983d90932101413e83770ae2045a677c34b06920f641c8840499db33442894ceb87360f641a24c778d5a31da164c01b003a0b22674c125049a0582610c4331841339e0a386270acd31662948c5899cb0af42ff86de99c7007c15982b499c3083c0044cdf8256255a577c09515dd337636e86e10576263a66dc63d0de5336626f86f0994b1924652459f8c6a167a66bc36f0011335620e851c99a7074433b4cd1880603844a540e581ca01e2667c6790ce206d40fd4ccd817603f21d6c0110759332e0d881fc99930fcc1b94cc786ca1162640c4d719013316107820d00112a2e1f18cc5062e0c4c05e8263003e06bc14282811516033c10984a5015533161f181b5003e02dc5fa8283039a08440fe85e703392a9e1308313062a07d45534cc385d2) (ReplayFast.packedGroup 6 0x1a7434c8c3e93db0664144464d8c9a278c2d489ec987f00a40a78cf08c9b0b2401e864d177e30fc6c0834b0692347468c801b0b5e16846c280091b0e0a846934d8784160a040848d729b0b2efc61f820b175a360c0048c0d096a34fc014819305020a841c84d83814a135c24c4d81859200f461f85570b4a26cc69389b3187e2eb41c84cf199e200a26bfc4eb005135f660680089aef17145ab86548c9b082c1e982c516aa155c1408a390ae2029c326818d1a650b2603f82c913c61b72400c02710010b2603f83490b5e0b24687cd4d115531a616d885e80ff01fc2d489ed0db92ec6514882480ff16a42ca85a50aae153c164803d0f1e27b4634807e845f12ec221407f87b2007400d85a91a7627b42a78a531aee01fc34f85a50b2a16a42d58015085a10d468780551ad602a403984990976110c1318bb080ff16a469d8a530b5616942ab854f04b208bc492843500a2270403f831903fa07340e78117124135ee239899c9aef16941c842c99aee0b246bcc5950b420d226bbc6dd0dbe0f7c4f1891d036e153c3c74c6598ca21026bac8d7106e21fc3ef88509aab0b3c43f42c9807a2eb46aa834b0692006c00e839f0b5e16cc6ba899d0dea1bcc16484eb17660c4c18b826301fd35d65d68d269aab00f42a785570b4a16a43c789ed1a76006c529869f0dea1bcc27584e91aba35543284afb95f6226a6b9c2310456097c0284a538d3a126c4ff8a529ae30dd422c437f82920dfa6b7c42d09a212526b6c66f06312cb659688709ad7135c24c80cf0a312f3e1e18bce99df07ac0de4b239646220a634cd3b068a33bc2e285cb16ae006c0018c69004a19526b4c0b514a5359e1e184d30929359624b849b09d2299a6b1c8b3143a2072137c8b5143a207a0e2c8971042341c3f1418584de09b40e28184955b02d45564d61926632126afc86110ee0b3c5a94d5d8d3a2b4c4904bed817e2fb251dc8a3147620b26aacd3b1a6f2d5c0144d13859e220a670c02915a20022636c2cf10e931a60548195080612625abc5c503b2172a16ac2d510b500be0178008831f14fc0c785ca924b1254492849a944b080c634492581b6344a1ceca250dd90b0e16d886e84fb0e7c1ce851284e3049442b403d807a0f7c1618c6d08660c8c193827d0fd234dc2ab85a5124a338400c827100520bd454f84b909a62d5a6a6caab114d09c60e882710d3d351612c822c9a6f0b0c636827d08661fa41938321064600f41ef834d1a3a16bc2d985a1086624946708019096a34dc25c839105c200a469fc4d3080934de54f82af05ea2a3c4f5869e99c3247400f84a7172d2496219892516ad31b601e83df18da153c2ab878e98db278c01e49eb841627aa1a3c5a50b5e0d1a547c1d703a206f247bc49d016e12e213ec327064610cc2e58d1b11ee09f424e80e1151d2496175892496af31b424e4b1f8322172a3f4c0e10fd12b2648b869e944f2c7c45849eb842204f22b8c20b1a6d120e06e802884e309e413881bc858700f41ef85710a9e155c1618d1b0f1e001c69f84828a0308ac119820f00a1120e219848289eb1a7c27a8ce0890700141e28b56858715c42ab803d07be0b342be8ac9097603846aa833f090615242d285950b5600546a2897913d6134c2538505094a1404014801f03ae07440de8d5d05860c044558d4d14b61bec5134d5d85660bc24f5c0e113d535162688d5d1a1d1c363868d4511a21c0c43d4d458e021c14441470d91aa23c438688869a5b129c00f4cd381c2138c4cf802903be15ea241c5711aaa0cfc1908007000a2b24070803d090612ec2ab854f07be139426a86ef09d21a7c4cf80291a5a08542bd8cd312be12e406080c31a8935764ed82f0959300f46aa800508660c8c5ab439187222b226adc0c1018608c217bc02505ed35664308063101932560318c949aaf077c3784d558ae2155c2a7803d07be1e3a690c3090a352b3e1048a048ae315c401e8d21090a0c1407083df13c630640038ace99a7077c66948d39aaa234c38288849aab1bfc37e887a9aa7022c1334b5781be12723f4c02501b2299c24e4571807a0f7c4f18c190fd215c24f5c4f905ef009c17b47e98866001c00287258dbe2e245244571807a0f7c1a689e31a3a0b1419a87e91a4212ec5658cfb059a15f42d785b30b4227ac50f85711aa223bc5ab872511c9354637d88a69a4300f416289e3000a037c668c43309391fa600280df0866127407086ef09d2135401481d105ce19dc69340df816e0364054403d8fd216a406f8d21007a34ec66840df9a4200f406f8c211a9f24bc0044d3796aa08c23f4c7e91a41334666885c50b921a6413e849a9a4300f4690854f1a36037c69b8d3f81c22b3e56780289a6f00f4690854f01be30842d48cef9a7633bc1a24d21807a037c1628d17060a00a44908495159e100c60c801d191d33be00e819a860b077c0c58c8e807b037c182803d0a9e16a469d8bbf001210cc6904c17925e34cc24a4bbf886a305a01ec6dd19de00f418285570a9e037c2be85a50b2a16ac2d482cd1a6e2efc5cb84d11a9e22aa5dfc4bb1a7e0bdc0138a67124209646a382b3068200241078bbf00962e5c26884429a6f248469b4d4f95563536474886d116e238c41d88551a0e0814294862304861caa6a5c8a90d46211a6a4c45b08a611b45bb4d478466344c24d4c1190d2)))) (q (q (ReplayFast.packedGroup 6 0x7ea0d5c5e9034206aa1dec53d0fad06ae2f483bd09460f92067c1ab188102c606780b101f90f4631483d0941304942d340c98c462202015c2091a7a2824064802b1261301601284d714d52dee2aa8b7a96cf013c1194b4d8a5615921ccc45b07321152161c2c31251154e14a820504d5051e0a38b4c807b154c01e45c3921e126434e85c3050d2c7e1e48bbe958b13a449d4aad84f60efc24e4a39829228341018935175124fe1098c1c91ef10cc24b849501460ee400f475b814e24bc5c18283093a18c406183d509710e8e28c83a30a2d095e12b8ce28c63128c696454f985a116a242c3c30c6217120f4c0210eb607a21cfc01d18c10dae51c828703ae06721a5c42d093a029c0c6818900120dac03f41a183420f7c6a0803c80ff10cc01480a5093900f6242803d0dea01fc2a781a0858b301448e407f83420f7c03f834b0866121401e82c5175a3172162c8f703420f7c03f834d069610cc002839f1a3a0b142428c5d093a129c05480cf0a3523de0d083df00fe0d342d9893f069610cc68e8c19058a2d9c242803d18ba127425380a5003e2c7c25a840500520e445a78aac80ff121401e86f5034201fc2a7c4a507be24fc562407f8a9e01fc1918433090a06841ef803d182e2eb447b4d8d804a361e0688c96982f06841ef84850a9e01fc2198323067e24fc002803d093a02dc054801f097200940678391192e1ad418a81b30631155e41788b3116a0524686454f890a00f437a854e8817227c20588888a9f16942ab854f090a06841ef85a90f1e34ec219849d016e007c60b8d0e9af305244164d779a1a15ac1ac88949a7f104c69f4d658a4226e2242c1a107be12146a0c5950b420d32242c1a107be24fc01e8485175a35941a685b31a813596242803d03422eb41ef893f0b5635066a089d719ed350625c8d27003202f40618d40890b06841ef893f007a2b146b28c19069a0d2c2d984849acb06841ef893f158a00f42a785570b5612143c74ac5972e275c3864485800e121425284a709a614146828391003e35dc25a8ac49a9f3454473883f11da221c4388ab51a8f24d41bf4d4399620a12695ca61108d305e1578b34958b07ac18b8157035a078249fc5a50b5e0d3246ac85d1056224c1bf8872859307640ea857a83df0abc49f41a183de00142198323064e09f40d0849484fb1b9424d89ff0d3e09d45f841a1859207bc191832704fa10cc002803d182e06845d68d6509d62b145f880190162235469585b31a4e350618b8bb30de534ae6b28ac500360d3246ac4eb086635940028bf10646139425d80070aae0cfc2ca8d2b042a350c6a341a1982e0b240f78323064e09f401e8b97064610cc00281a11a3a23520d0cd41064610cc0038005067e0d040d048d591aa0e420d0c027083a16ac2ca88d5096a126c5628019034207fc0ab81e091ab126c56288d501621ad428e4d419a0a2e5a69bc4030ca534162698c6b89ae00a260bc2c903de0c8c219803d093627fc0518c17172e31ac6934cef91961c1c46d4ced8c262292653cd41110131ae2748029169e32cc1c28aad955a001c09e85b5067a0d1a60bc2c9007a2eb46874b4f84160a8412c8b49850207341894aad8aae0d041a3ccb1068e007a164c1ef06460b242d785a5086600141a6801b169123565568ac485931b740f78433064627fc5a782c9182e234e46988f311aa1c2c4434c1783de0c8c21989ff169e22ac2d885a503de001c2d7834d003a04ec4d982c90b360cd41348aa1015d2f3e105869e969f13a453d8028837b09d44f581bc85931b740f78323064e135c269802916ae00f45d6859b09a225e42d785a5066a15f416488aa962322ac50088a8859333ec45082c91149299e101878a94031bfc43a49159402204a3bfc8470d8b0494416464d96aa0a021a4c2a3068f062467742c99152226c444877f114509f621989ff179e34da0f7c03d059231ac36e81ef125e125465383d3068e1bd45cb834904fa305c5338b4f042235e40c680270aae34121a4c2c907a60d1c01e839100120a8c54841ef85921b7463582690c9a00f419a891516222efc4ff81ef175a13a400482111af200a46958a7b069216cc05788a70e0e213441988cd05be232a0f7c2c918d61b7448a8b1113fe2efc134864d007a0cd42be8009042235e46768391172e12d426984d1005225e40c98d2b195a07bc0578d510d8907be0f78d869a0b153c2d58d049a57153c34f4915922a00f41648d8f1a560b141648c6b0a9e16a469d8d8c922b0b2401e8a911a9e00f41648a911a56124448a82829b1f303424889ec952308445484d8d893609dc2e549ed842227b26c5c1fb0ced361e0a781e0994f125424b83d3194d35f605282889a33090c0068063132933c61ff84030af53306108853b19e2054c0144c6b859210d463582c51afa1b746608c6b069216bc68c8b969b0b080c4234d19998210d46358d79069216bc00484b51a320b1468e869d059200f46c18d3f0052064c144848f04f9330663583490b6616bc1a5801d1af2193401e8141086a1a7434c8d85001131ae21a82c90b5234ec6be86dd1af216ac2d284210c9a00f46608d87115231ac47486fb11d931ae6a58c6b1b121b0c6a888f1107e080c5024d8991c61bec4734d878b4a155c34e86991b0b1bd437984e915a619426c0c20318b109c6138883c987f) (q (ReplayFast.packedGroup 6 0x10d46dd849c99130e8c1bc8b531912351c04084f49a8f0de41d18b5319121ba427a4d1d8dea1b7449b8cb6967b06e436f43a386f20e8c59e84a5142a180436e85ed131e0fc605a80bb14d612641f88518967b0de459e83a29473091c51c4b3d93b616943864409966a18045c443a386f2102459e84a5142a1b7460e81bb14321eb41608609016a02ec24c851907860e8c20e4a19942a129458d897512820f746b58a18967b2cf42d88d179a2e229a59ecb3d1a2f22ac683c701113d2cf659e83790b6a341c50a84a5183a1b72683c3790b6a33f64ee8bb79156227c38288748a031a94423440986f204c45db8b5301021c32098c4a5142a1b745c483d707ba35ac6d5408184ba275c3aa8501026224744e08081081132de68b8a18976f0de45a985b50dd21c342378a151a3a2e22374cb5313ae096458d82b70eaa247465f822b83721024374822a96a7339448e89b486f30de445146e9806601421bcc6e9196e16a46ef83990b560de42be8dd7175a0b34378861119e62d4c4378899107a22e442b8359048605245db856a96a71ba465b85a91bbe0e641bc85ab1bae28945d686f10c220b342be8cfd09ea229c4168bbb108e090c6838cf30aae24d45a94d07848615f464ac889102622941ac8c9499fb16a41cc86f10c2216ac6838bad0de219140ef8a751a452cee59d89b880570b3c0154cb78dd2377c65b8399885a0e6265bc3790dd232dc67e88a8930326043ef4cfd914216cc45385db10be211c60a882c996f22a445086e91a4a217c2be86e906f232b46ef86f10c22229c2ed86f505d20b9c6798dd314ea0ff41fb8d931432127c55bc6c9108e366414a87c10ff21b62477c8ef0c3223ca2a8c3e30c1d13d637a86f1077b0efc60943799152377c65b803d0dd20de46ea8bad0de2304c6d783f707fa0efc6e08d9304b22674159801f1432154409b850f156e157a1bccddf196e16a401e853119fa00dc5d686f10c8e19141bc83bd14ea0bbc25384f50abe10d46d64d0799e615f443688b71076341c6e881490ad6351c4414cfd9bbe1ba437886470c8a29d467e4de18e0e227a4a5c435086636b23c8c7910ac90e6637a829f0de20e6462b894a9bb706c40d98230996f22a46eb86e91bb618140d08ddf175a1bc46d78c1312aa37041fb83fd196e097435d83bf0566364c00f8a1903ea143c18d4cb78b6a32fc2378cb69bbf1ba46874ddb8dd2376c37886470c8a29d46924ddd90da1c2442d4ddb8dd237663df88a69baf22a46eac6e91ba7227c38388a69ba31bd4378890b85ce0ba4485480791ce1bf446646e99146201c4df88ab11522a8437f88750b4a22842d780371ba2217a21ec6a906b237344168847102609443f287650ebe24cc21e86e91ac937462d885af011e373e444889b0a421aa41ac882d1af2204c1048c85049624d448a4ca98fc6018c1258ca90f4d35b63c2874c9a3320b46bc88470efe3464409408f8b5e16c400a826301f611cc047851b14b603746b64dcd88c6204a6e5c0fb08e6023c52d80dd062936fe0838008900f22a44038dbf1b93227c6e3c6fd1155371643a8dc38dfe22aa565c85f114a228441688470bae30524cdc00500d9201e6df85b10b4a16bc2be80371136228c11e843b98d222aa01bc469085a266c2298c2d006d08f621c8979143e2b2c67d88ab0c4622244dc87c912661dd440386ed10be35e4104823d08761d1a63ecc7d10b133fe67f88de8c47229431188aa9b83009400d84a3076e28626d4c86f113220f46d488849b7f2b146cb86f5176a169450f85b10b5e226c4518cf31b7a217a46ac7470d2e24cc3ba89b911a936f643a88891b5220b214fc6f1053e1bd2300c60109521b7214fc29f182500de24a8037093912263b78b9c831f247424485f5031d36ee1fe83c89b73238c6dbc88306fe20ea6dac8e111020dfc41c4db3916a2e7440f4a49800e14cc5244bf1894a1bc46d78db3086a285437a8bf11b6a304a6d9c6f1094a36ca6dac3fd093136ce24a83fd18261bd269cc8a11b66228a1dfc0251a7102a60128005077e02a424e4db38c261aaa6d8c2cf173936be01280230ca1129e5c985bd094e027424c429f88020a7a2a8c69b0aa208aa6d6c12f00112b1e2948ac69b57006c1f18a189b23247425481b31b2136a61ac8da786fe24d46424c17886a305a242c5310909369606982ee9b470f5424e4da190be35e456d4d9f914635e448a45538d92154a60ac209052a30526ceca350909366e30886f69b33228c44d8d651111198637886610db9365e21684e51b1e2b1437a863d073200a26cac20904d90e6627280dd01b212741cc854e9b27135425380f90a31364620d86769b1f139437843bd88660ef2696c9030956318648d86e084ab064449f413184aa0adc48e813103ea3184115820d02b6076c189450184aa0adc48e84ab02621402644cc891415347625184150a25338e1088286983b19a460e8996880b075c14143e5876e10141f24c7383e618cc6394a19892a286424c44058cc21012654c7750475062e51a8633031531e665882e1062d318612a813102e115062a08c5d84261a7a620ccb1195106ae20b81aa8b87028c31885c3183b02ec28c475b84261d6c63c80289323028c24e44e7885a029c109875b13220a2427381970051244e29f82111225305e109875a8faf2e2437246298366) (ReplayFast.packedGroup 6 0x239c6a78587107d201e44d887513a2204a392c3d70c11198623686bc81bf00dc06f83f1894a04c450a86dd037628643d683f10581037e06f82c31a2d153e44f85338e02229a27ac0df0e190b0e06f8037058630a42528cfc858700dc4ee8b530586129450a86dd0f5a265c05d80b50a32104c5354399966a17dc1cc86dd0a6624740db81b30ac233ac33d441b88ea1ada198c67b1572106a161c03701be33f214fc2db115504ce42688430e0a216206fc03702661bc437a81df01be2ba417780d91b5a129467b40df806e00f435b8133053e1ae437a86f117e213d46098daf13b6275c130826313e20c041fb83fd1b56004423b86e1075628c406f8cd113c504ce01b86f10dea077c4ee82ef0266034c2528bd90db904ce01b89dd16a626fc10f803d0d6e1ae411f86f10dea077c16682ef01b204cc34c842107320b0c132847506610e6630085f713890cc66798a9911450b0e5128cf308ee321c50f8d2b10be056411b86610ed9056654a889a82672b144df82f3093a292425484ab14620f244cb800706621c9201bc03d02b2261c01e86b7100e153c01b81591396098412c823f007a11ac5cb8d15073228940998dc911e620f447588990b120b0c585c9351419272e01e86b712160a7a2a7c9cb1a4d0a7e378829f0dea315c323854e939700f40ac86b711a6242e37886f5158a18f42a747fb8d6208da267c4cf0b12161441d44cf912e161c41544cd92f2217c451889b1156204c6348889105a35e4031835918ee32a43b886911ac112160978b0a82b300f40ac89671a96056401b8b171152226c2428dd9090a00f419d8bad17fa1bc435b86b915620b9c237823f1396242c1668a25114e32544514485807a0eb4266889a875b0cec29885e5026612142ac846f08322e145da83ac899b217c01e833b19e633bc081c8ab0ff62894451884718d222943118813052a28f4122876d0ede1d843bb8bcb100a081c4b28553084a1bb4081817f099a133c47d4b1791522c5c6e94bb597ba07e41cd867a962f056458b8dc896cb077c32b4b17976a1bd20acc159115104ce0998b4283e311cc58b4159806e32245b281590722056401e8bd71a3a129c42f801303e225e44518db1113507c609a825d161605e40ba81f102b5129e23985da82b32eb437881df094e05641774b659a8e0e4464480371a8e129e01e86b708de2eb437881df09ea0bbc29884a70ab2156c69d8b649a8f32246a38036968714c42f285590ab634ec5a14d479a8e37126d8cd0b1b79364e63282491015351e01e8bad137e1bc435b86b9158a18f4237847305de099c06c8a490d3210d42198cdf0011347629885e50ab2156c69d8137025e066a099c5310bca15642ad8d3b026604ac0cd4d11825e255a65bcd3b18bf2d5c5b2cbef0b952ade13286b892b311d458b47e984be2d2a0acc6f5007a1ae4378863b0c7a26fc17f81590fd21a6434e84350866002409789591a22045a3f4c0d90fd2125c24e83d5079214cc34f82210ab9292624b849d07aa0f246a38a48806f00dc454496388d211545b28c708bb7097c35e4037806e258c234803d0d6d00de450885f006e228a19dc4730d8100de4b1833b006e33ec68e8c5f19e600f445386fb0bb622ac5d686f105ce184453a83fd07ee364c65b849f12ce2ada68ec963067600dc01e8dd908de1afc5d68bfd05ce3406690840f0051274610482491b610cee692803792c6201c45188a106762e2c12c826104c6289444489d10d62346401b889a8677217c01e86b708de11a423988a311361abc19d88a0887b2744444889b087a22aa650c6bf08d211cc23780130a22228c4508dcf115505de0fc817702f2041c650813f063606e43ec451183f205dc0bc810702b607740ed86790a220c62677cbad176b2b145da433b90ea204c636888911361bfc12482090b0222ac5ce89bf0de21dc4452861112660cea632c241048a203a4b1c8a906f2347437886111a02201c11f825904c2319467789630e0e176c4668dc11099258e47188551076148435887e50b06258c5144dc1982a20ca68ecd271a030de437a8ac5176a3226454870b8e16227a2a7c42d08d600a406c80dd0a9e1272385c70b10e9307601880b300a12c5e13286bc9533217c450889b0a4236f21d1c3e30745274e4e988a0900f00f435c43a387b619ea1bcc379113d0e6640388e486f3371c45440a99532022201ec379074602a42d2803d0c022cd437a86f105e61b7421985ed131e36ec60980b51a0100f605485a507460de459a89db007a24740db8b1709e902a61bc83a3191202a42528a150dba06ec60e8a1905822fc405a8dac815302a42d88cf7015216c41d185b3073232241bc86f50de218442be89d704c22ba41748a2519e61aec50f8c1308ee0ff468e8dab123a1b6c51881f50372037c18d849d010e10840b88143108e298445185670f82217c330c35d0da62292054c661015233da6d6c6f10dba16f424c4981907621b447188db10aa220c4c08db69aa7213c2e88852946328c46a340a98cc216d41d183790dea1bc44eb89f116362ba41748c1307fa0fdc68e891d0db606d46a986b504c600441d489e3086602a26a9c6bb063611d407f466199120de41d186f10dea077c2d7821f137e277400a8661095212ac1778c6301a603646a380551b5a1ad46a94dad8d76022423b4d47800a))) (q (q (ReplayFast.packedGroup 6 0x352424e4b4184222d025bbc42d08a61154629836516ed11964448465102530c6216845308aa30b46184ce79b7221b2672c23715320b52669c2650cc1334643a8249102532de2d5825d02b532a61e280088b23133c47188370b22224a5bbcb7718cf12746338496994716d435b4ca18482091c4124c739aa6215202bc0bf00ad316e4718855107628e651c88e884fb09f437283b91231314e216845308aa0ca4618cb7709392d2e1898d0e94d306dc0a04797885a114c61684948aa306ec2a8434d87c20d32189cd2d0589021e18980870e2a0c4c3cb8a68862729a40438b4b13660a8412c8d1705ca1ae45a7831302d6332a5a5cb4b14d2021c68b8c3104d2228c1c288471142229c45482df105930c617282a7189e12a45eacaa70db52d2e0438b4b0e2a29a44ed83789787098c23b4b4b94d2276c519494784c62d2a307c0cf027606dc49f45518c1e15444a34a7184ba29c2025c04b00111e762d5825d0f392d365c1819c86b71abc1ad8b4c8dd316943744b5f89d60bb437a424d905a09346bc820317512d1e300891896371c0c43a4a6994d233da162c2c50db92c261e2807e95971c244534ac593da0022534c08714d22a7660184a9095624644cb86de94d329a44694991878626446ce4a69810e1c5653d8ac51afe29ec61886f4847b00dc26a8715114600dc26b84d30102135424282590052228444485811156226c6348ca10b6208f4266801518e629862398a5a94bf091c5d444858b5e12123d9c5ab16bd121623784190d7e302c1d7417588de1eca056c847006e135443a88ab02ea2d4c056439992b2201a0bac399006d056e09a848502f205d40e7815a8dd314c45a340878092021c37488468e2b020468746e98dd202041bc46e981021c54519408193b6020437447b78f822cca38ac715006d15fe12e8a9c8913206c21eca1d14462742213c2091ada2872081cc5b1171021e02488470e1622a45a98cf6809300dc04380490206217a1d6c4a50bda1b72081c4d509a6135c1d688a30afe085c081442584c229a21d6c399094a1b7445185211a1617b4450439989aa2c42024c8a310be00dc04384d5097608141d684a50dba1b840248ae913ba25d41ee854912f2226c4558623073211bc23984428733147463480fb0dda204c402824509110126024887505a322ac056c703114d012625286e1042e1b740dd82c1015a0a2c4bc83990bce1524530820510ea226c45588a10c460b4437688050ec61dbc3a58241173a10942138048875b00dc04384d509a6135c10b810316210e06237841917ba00441d74165867603ec131847312ee1eda081cd4b12f2226c45588a900521bec453810311561bec453854302ca297c2a188ab0df6229c00983810879040e45085a5075a0cec0814a5f867603ec13184730f6f16c4319c01514b50e062d8817784c205dc5ee416583e616bc2378a5f17ba18cc5654087806e021c45183810afe05941c08b970f2f27741bc4381976e059627484eb070205922bfc9db15d2287a1c0cd0b01fe00a2127c679070219ca0b2c4eb09d2148428f8d0b114200a467b824f19b5021e451803702ca021c3cb8d1682e31c04455408799e613ac2748797010d03fe1738c52810f217c4538029040a0b9c379861114ae074c51989db13ae2c6c53088a10b9e15fc58480ff04c61ae435d8475010e36642da81710f8204643db4b0986320c5c11f826105161e2c4164a33913e229c38388a892ef098c3d8c47517851e5e4ee83790e2b13a42758029080f0b9c66d416582ca33da1c4c26514e101261208a330436047c024416590be059401b424f8bca346a0b2c70b097621d4454839911422edc27484eb02ca327455b8889105a27e42e786dd0dbe25dc6c841658732228444f889b10ea085c67c8813049e11dc44486b706b216042d8882d0efe1f7c4fc800d0eca173c38f879702ca0e244bb81e31611093e43a881301d6093c1cc88a114c20a3444d820506fa16bc203880702b21db43b987610e821e14103821900f2287408f800f084a1c52203c7df17aa1d9c2e787b10dba1b7c24f891d09fe06cc20343998b4a0e6435b4ab78b622ada64ec5af0835085600280070429286650c89d688e311c4078851687a3160c1e84c778d5e31da36dc6db153d2ed62c08bb4975b0dbc5d64ab58b0e2ad2642c63f1b1e14dc5ed89a30de213bc6424c9599ca1eec4da49598b662562643c63f0de2135429b84df0de60384642c99f0af600a40eb85cd1a360f5c64149398d6624e21e8c6a507a100ae358802a98ef160468c439788ce0e5a59dc6af1675316e3578da88eb7029c3ad4c298a52316a60dc6b31951155e67985568b8700642e14c098d62369a047c08f06752fce3578d7696930b845a4436b84160daa545c53b1a111b6e36d8a8a97e3007464e49f98d4a27e25c0c20b17012d3e1708b4e976b1abc6b24a298d6228a25d6c53919a52ad63588ab4970b14a467349b98d5e26e2599c6b11909062e00c818a962f13845fe437f8d620dfa579c45f19452a663568af2952b0be46c94a498d323572345c6e70d15189e1ff8c1a84eb09d46b444f586462fca161c1bb1811037e2f68b32807b189c0a68d0c806f0b0c01b80df15d200f427a8ae9094a04c450a86dd0f5a240c05a80bb0d6e126428c846f07861072518c5310bda156465b855a9397) (ReplayFast.packedGroup 6 0xbc2cd8b75020218dc043857306da0fcc0048a9711a619e418686b882032a7460b802f0b360404165821113ea00a405282830d72098c1878c9085972a7460b802f0b36195c0048433037a0e7c67e823d00520d8c0f98639049d040654e8c17005e166c0518007042227d41c080290c5a02945c1828305120424087857706e6040400d80c314d5040616583ef04be01bc08080e287df1ec43b540a3953a305c017859b0cae002421981bd07de0ca403f849d0c72028c2ba84b9039e0f8c1ed8674837b125424b80a5037a08f232bcc170a0a28d400480a3124225f21f7ca9d073e00bc2cd85770ae6002431c8a57086606740528bcf15820a121b3c36707dd1836017870d0c0f2e5c2fdc98d0db517e610884468b87148c45245118406213a282c4e7175600a225ac5770ae60774329448587f2244a22acce107f3190c01443e58ca62f021d3c61511490e062ba8153021e35f401443778af633840878d7c86972294196c8a70c2a22aa193c53716ea241c254892e84ff2a6c4504277920609fa11ec57714ae15ca0ffc373129e00220dec329001100de2978373006e255a056c3fd07f215ca043c575080215da01bcdbf0aed00be043802f09aa00dc38a8087005e135401b82c51732023e43a8acb1151020612f895a80a70fcc28d4049803a128c487402f810e01242688469006e0b140298aa5186200bc5bb4053810e01242688037058a0e44268842d08d211546388a770d6e1aec3cb8c2d0b4a16c4318849d069630c403d851b082619a4337832d037a1a7a024c08700a6023c0248037015a211c2698259010212140ba823d0a09023e0438053011e07fc4bb85af0702134c4f98b8a84e7307414341ff810e023c55e8d0e83e30b841718d00811f021c029846f0ea6023a0e1c0d30a35055e5e389dd05e9023e043808f0722129415686e0811f014c0438157011e07c40e18391094a1b8436e8327055e246413983d70282126c34c8d1f124107c60298377010d023e043808f07210786202893f0df1055e029808706ee055c68741c38b6607c20abc3e5004e070c043805308de129437086dd0626256414582af1232173c25a872503fe10541f0827703c2055c003837b074e15f428888e7110e237c42c883f1942299a288c8750e06316a1bbc3771a1d0f9604383271a1d0dde23784a50dc20ac448c841501a90c9e68282c480af015c20241eb834200220e1c05313e6021a0d0c2131359023e2528b4680a7021c0f58053009202b44238c49047a217a029c08703d6296c029820b13660a8412c822d1892023c0098c1d050e033c2d88510811f0cec60d85b10029014e52d81eb010e014c17182e1011e021c2d280290826134c0b28177157217ec303863101f22f620b2c41309a619e40fb830b0c621462029c1eb010e296c029802302ca068406281c284ef064c13b8922834307cc04385a5134e31e407c86070fb21ada029c1eb010e296c02981a1011f031400a808f0387211c10183268357080c59d41a1810e169419d80130a222d0c32b841309a605dc4d38ab919621d74303417783ee18c428c83110d71014e0f58087180e296c02980c5002a05dc0d5808f1a0a305c0378a89005206845c88949038632c41408201064f226c451888918ee22820e1c01d0946070a0d0c41316d6068431888f70a320ddc07c83e5003d023e04784d714c106ae0d58c410d361a74682899109ce00a20bbc08700a6301c19d8d05182e05dc0378a890052104c33c867103ee18c430681c391ee0edc69641779a0a139c01484130b8619c2062c5b102ee07c40094053810e169419d80130a222d0c02984171962031433981c303ee1e9409c82110501031620b8cb10bf6181c336863101f2028c5f680c4838716942b083270ab5014e33c867103ee17e43038631196203e405180c50a32147418a8c0500a6070c5fc84d301051446130851117b934fe28686b69293262c4a48007005234b61bb8d3e8b87170c51a4d1d837204fa65bc63111ed2d2e20b850d1809296e04381eb180e2c424eec1d10cf121b60038b06899b169413386b8864f0c9c1a241eb810e07ac02480ad108e133411e80810a0b21c443686fb10dd13360438049015a211c01b84d714b6004c65b84cc83d7021c4ee84d309ae2d2c68e8505094618c401481eb18f134765a58c4f1a1d296e19d826301f611cc52d85ab0029298613180fb14c1328e05c831a9837098c6e54b4b810e2d2c25283909697277425d8b4b1836021c2218c5388e62e846514c1b87222d1e5a386e096830d640a48c1a961318c44874ac58aba06e42ac49dd810e242e1628d0e8eb70b141c846239172239444c882305fa20f2273c4e5014a305c56244e58046009458442c5894a28541628c4f056224641ee89410a32144c6c1847301f9021e04384e709ca00dc5cc86231b2e242c35b4623810e139c27280371a4e139437883130dea2d7c609895507fa314a305c46b163902fe31188a28107084c05380290082101405f808289cf27741bc436187c6182a017c46b085a114c22a836506c22d042168009005e139c170875a93bb2edc4ee8d169a3329cc6874d0985c60b840144a7384c229ca67ec02500460294004807f033a0f546a146db8db6313a677c86510f60dfc4194405880a0a1a675c67b0ce2074c0fd45d7914a175c4504c53885a)) (q (ReplayFast.packedGroup 6 0x12403884e300520b843034071805e015c13a80a30a6e14ec29c8049100200245cb89d7054e262c49f405784ea00bc051852f0a761a6c34c804909a2134c4c6818d0b420054530807116ea029c3078029008226cc02b42758e1a0124269802f01461a6c5ba80a7005210141c884a5123225045df41ff85ea06f20c6c02f014614dc29d8539009213442698bd706e606344cf82770af106360c680290af200240f5c1d50341063669b81d903d5028e024818d153a028c26b837883db008c0f641e197861ae2051c02f009206342cd81ef014627d401440a3814600bc0c6859b009207bc11e81e109f20dbc0c781ff04ea00220f0c1ef18d6064631c81f313c21f142858c78831b00bc0518049031a03842fd84d7172d0636024802f031a06442198435085a078400483ef09f10786247842d08661a7401784d3060624820c8c0a3031a2ba4024802f032209ec2ca81e104fa0fbc014427d805e0124051818d15d2064413d859503c200a4574859503c2168c108427b83de08f415184f8832300bc57484d3032216540f080288323134c0c7848509a60644635418d814601240178d0f0bf6313c1708487005234dc0c683ff178207ba108c15519e1028e024802f0146166c54e81ef042227d413d8028842300bc02480a304222a7413dc4d711a508462cd81ef031e0844004802904eb02a40d042118b3607bc002802904f618e40bb81650cf107be1ff84030ae5028e024802f01460b2c0f780070422111c546848f0606008c07089ed0ca60e045cd837683df0b2c48f8391014601240f784d70e1907be017804905961a7c1858009005209d427c8cd7175a0b2413e81ef050a24741a4891884fb00bc1658487092209f419983e11a8109d62528a15123209d41a4c3b909350c2e004827b047a12941948a1504ea126a181c02903260a240c781df0b420bee1b98ad0858b1ab445542a386de2b220f0cbab0c86065c2e68491078a15440f0427b89f2335c11e41ff89f22c9c11e41ed922e06f65a682888323190c0cb85cd034232a20bbc1d3039e15d20b2c5070d6d02a60ea81d90ae9028e024802f004e33c41ff84030ae6168c0518c450d3d028e01380250d3a24842478c22809300bc05182c500921a6429c853b0a6e06442cd817702ca02a40044165801218dc0b28c1682ef14dc29d85390d3206f41628176837b02a45ba4177804a009c00482f5182d0126051802f009206442cd8637082602b433c8671036a18c428c8513093211cc0bb80b08323242c0514189909e22c451e881a827b0e9c453407f922a226a024c0a3005e01242cd807f027a000c003821113ea00a40528c67085a1ae435b846f08e62d2c0ff83730aee043c14382890602034c133851909462d5209ec02f0146012403f859b124202a400481bd196e128c09e8cb103ee062401482e3139e2a220c4c59b03da34fc4f0413d81460b14588407f8b3618b4587807f161232dc21682a280ff06442f585c68093028c017804900fe001c09e842d04f6263417d85950b420dcc181802919822d3c534818886070844003800300460b8c329837685f712d4151c6b708de0dca0c4c211020e04242bd8277050104f6245807f9242028c1628049005e01fc2ca86050b462f3c054813d001209ec65b8349054600a405280a90012168c2ca8bcf027a0b14302849d092e0ca431883e503122a3c142407f8092028c162802f124212d45e780a9001206f41908329094618c403f8023031e2b14302827b069232c4553813c84f71d6c05141019642237a024c02f0092000c00382fb0b4217e4216837308aa00bc0518049058a09ec08042fb805e028c16280490202063c13dc2e3072109561c685148203139c2424049924200bc13d859501460b140248b0902020bec497825500520b0c5d542fb87f200241e287e684f7028c162802f12420124584827b031e305c28280090be20f1401486430fcd09ee490810189ca317400440a3805e040454e80a30d3214ec29b8b75014e24bc054849d073e009c1db84aa8153029c13d892e814700bc080859b014612a40018007042227d417d80250c6e271c04389cd0ae60544083810f1992005417a8073136619e4185830706061afc14380a908ed12e600d8abe895300bc080859b12420bec31b80ad0ae612741b68d2885f70404051802f0b36063c1718bb6820300bc080802705f61a6429c853b0a6e0024053892f093a0f54254839f095712e40ce80c3127d12a608082fb0d3200bc29d85390012029c24e892f07aa14dc01380250146246449f898b153e0bd217dc2fb172d0fbe1e183ee89170844223802e87df19044a942fb85f6084434f83ef189e122c0c643ef81460404193c027004a0bd20c6c2110952247448c818d050d0bee051810112420b2c34f8aad001109ee6d18906820304045cb418f847a267c4aa8574820300bc19380a3005e0b2c08080070422111c546818f04ee0bec2d0837304f6338217dc0a3005e04041088447031e09dc2ba899f04f70b8c386427783be194a0c7c21105f6063c0cc86e512220a1a080c2cb123e0b2c080869f04f6125c24e84ab04ee002419483e503be076c2bd427784ee0022165c43518b9040600484330d3e06f413d84ab093a09dc19484b4814700bc306859b153a305c080842d16ea271c2fc82cb014504063068a9d182e) (ReplayFast.packedGroup 6 0x39603189d1087a1dcc25d874101ca325a13ac2750d220bf2253c5b112f5121606184b6886f1d5426a893709650ebe297873d0647324c2bb42f1875e009456c82d58a26146c163c0bd01f90aa61d986250b710a8e2378424835b0b0c061853d0abe0f7c191801f035a172a114c0ff18ae2ffa056c2cb16e602b415142278a720c844f441db8b3601244b38bb6837b204c56e8cf910be226c21e88748093166c4b384a7130e285c35b845d0092001c29c89e9069e06f46038b5300de11520dec59b142e01240038539044e166c31a857502aa076c30781650ded06e6455813b82ae01ba058c80f090a21f2024c59b0d6e11bc50b898712ce02c4024813b0a76312a09dc59b08a2285c4b389870d6e11bc0588049037a18d430886b90452088411280cf161e1174253813b13d200746ed81b90d3236ec33d8c9502ca1434361849505520b34140829e837b15cc2bc853b02aa30bc0e781b90ce502c61b98cc9004e1832024c59b0d6e117450b8987094e259c587804913d21a6c64a82c701060b5436182f10c2218dc31c80b1037a0b34154c985113622ac0ac889d17a625a431540b1983a02c411882a905862f6406d84fa85e315e40aa81cf03b607543e2864c85ab166c31a8a7b02aa15e2163c59b192a259c11386350de21bcc2bc84e103b60bba113c59b12ce2c42037ca63113501262cd8b0f0d7208fc35b8a17130e129c4b38003041a14ec03785730aee18d431b8a570286181c113843709ae0124178864304620a2c16383c90cc6024c32b829f965a0a7c16a4657930a1b0c11d876d0eee365432b88708cc7135c24c850f01c5195e42d86ff10dd08ee56d8d590475190e60e80510172038a21bc59b000608344c38437088d18ae37684c90c8515c63f688ac855308c42b882a90c55089e1138231057a2e24315c41719d5089e113805101821b8a303c6350b361adc22e8987094e259c3318b11180e2d4c4cb84af01da146425d88ab10ea226c409885f0412298c52044518b3614bc3038007025e1adc228846f12ad11462cd89670cae114431a8607025e18ac2fb88d28caf14bc2cd8607025e157400386b7071e255a306c637199d181e29786070b36285c306832b0d720c844ef82210d3d190e45c86ff10ed186e14f8ada8c0f14bc2cd8009041e1e7430386b70c1a190c237838f0e32186a321ccc906e6183c0aa80868c37166c4b38c888c1f05dc4f0460d8a5e279c22846078a5e00242188a448bf705241ab861b0ad517ae36586cd1185086e352821a88c3018c359846117a116b637085f50f7516761a9835711f501d610187b50f7a1e6c3918769186e058403a821c89431284454459389b2331a157c6df0dba0abc3dd457b8b461ae22a8c87110c221944208a9310190f2605683c88a2b0ba40c7450b803e263c4d545078d361a7419944f389e6055c27c44b387c612ca039c00500e5141636e83dd0a3913ae1fb84030a3513a60fd81cd03a20a02272c4e70ab2009c0e984e50ce1139e2ac8ab90cf613961cd8b0489c7091c0a489431451135615b86de898b1b7c36e84b9895a2e221dbc52f0b2a021c1db44ab8d3a136c4b144a982221a7434d80870aea190c2de89ff0051128e322863f06e90fbe2988b930abe04dc0978b79033507fe0a1857882af07fc26a802f14a2055c69284a283433774437415783fe135401781a107de055c01444a383fe13540178083190e0fc4454449d80522c5c43a449186ba270c11a427b9aae0e2a0ffc02f034207fc0ab8bfb005107fe01781a1010633dc2cd877d14a218d413d84eb03fe1bcc4cf81d113c20e542bc448f88ba2bac57d448b8b46285a243cd5b1ae5121643b88810d662e742918b8688ab226c42f8159100e1acc5e644418f0a1102228c52f0b2615ca225ccef1199043e087815486c315645628360889314ec3f0435b86b624c21f6c0210e1e01941f64405859e21aa1fcc53b02a2021a1f7c64b0de10f962628bb887731b4c2918a64876f14bc65a423d8b2a14bc11e43a78d6616321cfc40b114d0c0e37083030db90e3644d88a7111223f445143818586326a1bbc8dd0a9a23921b1c5ad197109262cb852f158901de075824900ed0d26475852311b90ca61b183328617263c00f86e5036e156a181c93716d10bd63ef89730c9d09ee0d086f10de613ac17781db04f6063a165c3290fe90a8e1b9857284fb14e434f427b8af214e431342778a4627e213ac18d0d2a0bf20ffc6f10de613ac17741ed90fe203c43b8873031a20a2081c10311c907ae6ba8868834313a44d04191831a0d6434887e2831b0d6435781490496018c6218b3282af13ac5fe40d786e608f2053c0ad065208f2052c6430b99020e02b8b5f00ae020c274802f0052028e3258a6c810700bc02b8083134200a2041c2eb01ad01c64d0893c80af00bc02480a30a7214ec29b8057014a03840f64057805e015c2cd80a30a761a640248071014e29cc4b386b90d6e098c5ba815709c6112c041415789f2200423b81550b39029e0388057153a00bc2cd80a30a6e14ec29c869b0d3201245ba80a703fe009c31c8801080a055c0c68579133e07aa0c6c4510892010411386bc82af12e45608b1e80e300bc02b859b009201c40c88d0480e300bc02480570b360594269815700e200a40d081cd13c101c60178b750145015e02b8275005e))))) (q (q (q (ReplayFast.packedGroup 6 0x15741a2404d82d6352c01d8cfb093a04dc00f8531025e142c2f286e903360ad4228802f113a228c09a889f067e0024026822d047e35e423088f5136d157e6bc824b08c3204c342867d113601fc51184608abb05ac67d8325136d066e105820f1a66066a285c16b14650ad612f82b4893b05ac67d83d99152374c1d0c5310bca2bda0adc5ab02b62a8c2ae83a1002508ce11980b907330c5418d81d103f905ae01d81ad1a562e2450586df16262d842f38399007606b46958a0b17122c4c05e80c10dbe17d41ec82590fe20c6c0b58a1687b300ec0d68d2b17121b7c2f38b6119ed0f4e44f86830b422c942478b1912ce226c4098875097a10f21ccc0c10466096467b41ad8a6217b44b686dd0186007c0db81ad0f1d0c162d18cd2807700ec1828d2b07320eee2f986dd12820f7c30643998b561222182c03b0be61354182882d098a0bfc67b4305807617cc262889f09aa21d4018885f073222243a188a30d020dfc2c48c090ee20d64499889b14521c1430888ab0de229f44a083050de50e6601d85f3077614c469584d50062217c450874311461a14340867f18da0e643b687710eee24cc36e83d50afe1b7c416828b0b0628a4135861102f617221ccc87506fe20b412e8a2b07310eee01d801b003a0eec695857f0e8600ec00d801d077634ac2f984d510ea00c442f88a1114619f441685831af20dfc3b88933186618444a085c4877716a4285403b99f617bc298803b068616a42ac403b99f622a401d8ac30b4a374c67d8d4b0a6217bc01d8ac30b4a229c2af83d907be0f4c00d8aab115602043618b570b8a03545ca86450a320d062708028807733ec6a5812f111214c42f787b3105a1d0c017889d11461a14340803b0c2217141dd8009041e1a7c47a889b06b2063459988130f8e0204046c78500ef2bcc44f403b99f601dc2d288a71a9604bc3a188a30a6217bc3d9882d1112162400a88a9005e2274342868106820eec004820f0d3e23d401d8035113626e43e3818d0f0a204c579825f011a11cc44f4341825e046445185310f6620b42c4802f113a1a0462f8b570b8a2f3c47a889b13721f1c3e487850e462bcc44f87bf0c8a127404089bb102501de67d8d4b025e04643a188a30a6217bc3d9882d11121624017889d0d0215641e9834100122aa462f80770e561844150889b10ea176c27188ab03ca18bc45345db8d061a041ac84c9149e11742ed8dcc8e57352c67d812f0bde14c42ac83410012083c1e9874311461ecc41685890d0a1a045548c5f00ee1a7c308889b007e00d41ac8283045a0b3411f872a8e8714dc3a18d4b19f617bc2ca87b30ab2156c1a183d3068204bc0048c5f16ae01dc37c8af08e871d0c2ca84888e8734ac4a085f309aa131429b85c50c7e2eda393c37319922692220c4410e99165e043857715e234c443641e18b2a07843cc42498b2e277c124852f1562276c34f8967164a28fc09c44ff8486080c51789bd125112e61058286896324d4514447f84122e1c56d44438d3210bc21685c70b9a0f5c1e343e98b4616c42d5825d01d608ae50584b916c103ae23980eb0f7612bc15e822b0c5503ae21c802f08e603ac36e87550dc224dc5c48b9507ba08bc28c40eb887222ac5578442813712b43b54077842630aa007c083093e12c401883851002219c443806f0b620574134884710ea227455b889b0d660904101889f19f2204c0ac8a1d01d61e7c3d387a10d6e1e0c3a187750f5e11dc03b807914060b4c0e484ff06fa011400787270e8a008404d83e908fd221e10f8bb690e328fc223486f926e1b7a420c9a31081219e1c28cf690b7268c49e88418dea32cc53c4801870a020c258889f113a130425e88ab1136087c67b47f599622f523f6c8e7110e20fc1bf88708fcf20b445088a30a42160c2a347e18332338a3efc53b02a62b4c2ba47d98f76144c50586dd07ba1822281c9e30a060ea2108c211005119c629b83d7190619c23e2c8df1196130445f47b185c60a023cbc16b06351dae49b822b0c111d9e2d189668ce316f42b945e98bd2105c338475d99620b8c18b475b88e61df23acc53716e11d4e36786d51176055c45641bd80de1b9c0de471990d221fc4e8881c8e2b136c37b470f94462f4a163c2c70a251be60838154830b1b3c36a888702ae21e204cc7590e2602640c246d388462cea361cb1701fe1afe01484df18a91af617286da8ceb190c4b3427b85620e2c26d827b13b20efc339cda5192d0ac6157898f095e0ac437046698ab615640b383df1565122629885ed0dba15641ef89c4890f21e441887df117d0ab667688a684e722c443e848910cd06be1df86f308061bd2084c22d019e09ca018c03101060422018c2ad0dbe1b841f1836b0416000c00c8b13003e2e040188bf0803300640608be682130ab436f86e107c60dac1058be9035e007c24380c102122f9a1b5c20b055a1b7c370896d131e180c05b8d5b025e0daa331c25910e9190e12c84d5056e26743aa86630c86276423785b48cc70adc26a8259197e195e4c7864d8aaa2d9a321c643062a1bd405e8ad48c870ba41738beb063606d40fe463789b609ea315c2bd0dbd189644885d11129183e3688b588c1b17b42988b448b33166429785768b5b0abc48d85ac8c0f16ac2f682af146100b61028423013201740228207005a1d9a27dc2051325) (q (ReplayFast.packedGroup 6 0x139c27281f7061a1be409c86e30aee001c1ef838f06890236297859b0bee156c4b38a7318f6261c5f086390df2165a01dc0010042229c01d877d08ba281c2cd8683011a01244c3875b1a5614bc2fb855b01ca059c22a834f0b3103963ad804904ce281a046c0010042229c503877d0b360234695852f0bee139c272855b036205a40fd408d80020084453803b10be1df42cd87ff16a6076c44e821f07a611da01dc77d0b36301c6018031001e34ac29785f709ce2a7c36f84e50c51008632c802110ea1c2467b88a9007600c41588d2a80c3137c1a0403b8cb2008467b885f011a11cc409845d0002018445588750136226c5f0888902ae227401d88a50d0a1a0c33f8455100e31b4668843d06a21db43b984bb0eee1f343a087850de218442ea80e5108e0a3469e826b030205f457740e58076229403088ab02ae227401088750e1222a4046845d0cb233dc23988130002026c44d8683087a12ec37886110baa132c0ac8be111121a0433e867f0916131441685cf001a16ec03c818102fe05f407483ed0e2102360008659004201844558cf710ea1c24454809b11362f8444486830d6e1aec3cc85a3047e34ac4168081011a204c6e68649001a039204dcbe1071611a426d863710b6268c339408d80c222ac37884bb0062217c01088750d06020426d88131136373421e406180422c6a02ec80710bd008632c80010076229433e867f004222ac30a808d113601742ca80610e02227c4b38d4b13b60ac444e8c6902d50186000805d0b2a018413186b880c320143d0800100ba023444d8659004222ac0308d4b13b61e6444e845d02b22f4a030c00100ba16544b3405d811a226c01d88a50cb20084455861500021a0c33e867f19f62284695803104b20adc3b38967133a217c65d882d0afa11744448701113e2854239889d102613240068c690dda201440187950f421f341c38355087e01844a8805d030205fc47d408d8cb20084455808d1a562e8c683408d8cb2008445580010b2a261c6834021800200ec04d852f0b2a008442089a30a29008600080210119026e0ab8cfb1a5610dc0408259056e1d5404d84d4811b16540f0896713b2352a010c157113a00044c685a117c22c6401086b912ce227c11f8d2b1a96118429781430aee0e3c4ef8b0702160922000c02f11462274075822102de227c000802108d611d40974021933a1adc2d48d2a8003228c075808d114e00ec4168587114a19f40008d791211000604680eb114600bc44e88a700760ab4110816f113e102c00086b90b6a150c35d845d111220b42c388a50f821f1c3e487cd0e421e1439187750baa2bcc383889b154a204c00681a7063a1e243c386a704a220b445186850cfa28ec494805f028e0082000c889105a161c01d88a50d0a1a0433e823f04c6096440984650a02211c6bc800d0f222ad41a987c10f8e1f243e687210e461dd42ea816104720c7408d805b000105be45180eb105a02344538587007600bc44e88a50cfa05d44558aab044634ac15889f3111205bc35d823f18d22ad449a8da082df228c22e816f08d21f1c44d8785184d088e12c822308de1aea111c175115600bc44e8ba31136132404688a7114600ec452868311122be46bd881282eb228c075882d011a1a143408bbb1026088c6a58cfb04b22e8c0ba889b031a2222111c67513b234aa110c08d114e03ac41688a300762294342867d10ea35e455a82470f921dd4065823506fe22ac166885f19ee0e2c03f80811a560ac46a541c18dea1bcc6d781a5880613ca0cdc95508b105be23784690719032e4168d7914bd023604680cb026e33ea065c08d019634ac09bc5a50d6d032e07588a301960234017889d1382325409b416b89921bb2065c08d01d620b4451803b114a19f435d86b7047e15f42d28cfb1a56087c01888ab1af2217c50689350c350236046846901d620b4451816b1112162401d88a501962834455821f1a9622a467d8c490e15032e075882d011a11b4409824b114635e40b58889001a11a444f858908ba1964342867d0f8e1f2439087230eea069c0b18161125208e40e081a5059a032c0f482cf1752217c4558a7b14fa1bd2046c16b111203ac416802f113a228c342868111360d640c68b3310261f1c239808c82d703ac017889d114611bc23a846b026f227c097c8130abe20b2075c12f1a560bfc0978d2b19f600ec12e802f0afe1aec075843719ed03ae0758b5a825f04dc539812f14e2352c09b895914ee17dc2d5802f113a21d40b5846f083205d433d816f05e105ae409889b0d06227c67c84bd087a217c00786dc826f04bc0b585ab17ad04be53885ab11460e24097889b026e261c0b5cab119ed04de4518a710712352c097889b0b56261c5398886825f204c4448d4b00762294341843906b237343f187a31266314445385f714e62f1422a82af08ed013619083ae807705ac6a5803b009a0acc67d88a9025e088c1d08d24825f05ac67d85310d3e04bc0b58d4b007601341598cfb115231343748d24825f05ac67d85a9026e1ae40b58d4b009a33ec11283d8809b0134097813788de05ac58e8cfa825f05ac026812f115204dc45586c31a4904de09788a702d62aaa097c16b19f6352c01d86e90b4a0e841a286b9064a08844db404d82d633ec2988d4b0076127409b812f0a161794374819b009a) (ReplayFast.packedGroup 6 0x1adc00c8c03011a179c234806f07e2135c01784d302ca25344e48028808302344cb80190dc20aec60180410bce1adc55b89b5024601f4234854900022614512885f00ba02c634b8775100d01f6046899700321b8415d806b80822eda02ec5c31141010655b8019136a300c04689970dc202ec15d85e7008201745ec86f080bb01840b28a8080831b9c10f81b90002055c11681af144a048c10980c90c6a287c67986970eea017200cc08d0bfe179c09189ef00fa199400c821f0de61bc406486b9060e074427981fb001e06ba00cc07d011a17fc48e81230bce27bc0358019001e07e455b81148033048c04685e70bfe2474035807d132e02dc16185cf008200640588979143e01bc08988c911da1b440714113943e01bc2f580e3914200043a3892d0efe1f9a058c201144a13a414183070d710106091808d0bce17fc4f7891d00d601bc03e8665132e030405b8a0703b6123c05881fb03a2073c0e681770af22fd428f86990d3614e45b9834f045a010402c80e310be081409940e380022614220889a816308fc56e806f060e098c4c286db045a226c4558a25000202c450e879f0f4e1dd463484908163203440d881f05b6148c1dc847f069e07fa035c08d00fa19b43328997017a02dc2ff891d0246179c2fe85cf14ee1ae435b8019016229cc0f983070db622ac16280e30f0201ac31385790ae6044c0aa40e3908e31a40f5406b8f020f34399802901c611340358b750ae502c604685ff0246179c4f7888680fb02342ff891d0246179c4f7807d156e003c53980b1110e04560de88aa816302342f385ff123a048c4f7807d001e08b400c86b9144a29cc55b86b708ba08fc000849f0b9e1b9c10f819d0372084c06486110c6a287c679835d0d2e1d1c3a5876d0f3e1dec3e887ab113e045425d81750dea0b3411b80b11b6615c46ac85b908f634f208ac22d10ea217c1378a0f0b7627ec2b840c98de60384378407d80321ae4091808d0bce17fc4f780c9043e067403e8c9d022a084e01484f30c7a1bc208ac997017a0b0c13382e9062d01f6064821f00fa006435b86b9011a17fc09185e713de0b0c4cb85cf08ee098c10f8cf30246211c08a81eb9146228427f882c833b2aec49d4115859a336c43a82cf10be02dc5fa8283022a0672064c08d0bce048c03e80190d7217fc4cb80bd016e24744f782c30bfa173c06481eb04c62eda0f5c8ab0d72099c18b821305ee0b3435b84771a2a07ac3e2889f0982212c46084ff1061084e5b2824e83d70c5c1668c790eba00a455d81eb08421504036845b07e6255433c41eb8bd6345450f821304020a1c0bd81eb0dda080c63e41eb90061f3410181ea819334542f38123143e1adc35c85ff0002265c05e891d13de0b0c2fe846b08ea01bc56e88ab0022099c06485eb062e31e43ae82cd0052104433c8611080231bc1d582011832307c4f14213915617ac4e98a1f00020d74401821319fe1f14376421380021d1c496877f0a8d083610a8c6e83bb11ac21c88cf109a20cc44789e510f609dc432407d80321ae411f86b7011a265c05e80b70bfe247409185e713de0b0c2e7807d04ce0c5c16681dd08d6087c1068611129a0b8c116889f11560b14000889d11422294416877f11121304291858f13521bb2106c24f004e0dc44e385790a7605520eec47703ba19e41ca8a7f1599077603782cd0c2218d44a68add130a0b8c512822d115600043768c6f100a1dbc0c485231b6501f635b845d0d7200042368b1900fa01bc106869b0d3a08040ee85f904260884004834f06da093c3088635129a2b744c284f101c60b3445582150bd631ba10ac68d12d6289a106c20d000e14e434f832b04410836393820d0d3214ec5108008841b1a7c51f822083bb1a6c10a872715e215cc0ee8c4480331adc35c823f011a17fc48e81230bce27bc16189970bfa259c01882ff0ffe2edc373821f035e06e423b801907961a6c34e820d041e002410d82270651086e1168a1f043508b6431886b0daa230a10dccf30402000434b8775021b367c6af40199ab600640868c4683d7214c63e85ba8193287c0008549144a1d2c3a687490d2e20143c2875f0eea086c4bb829f03d61fb422586ed0e0a032210dc54919f2217c6b1826f11560b6c69a41b786ba200c63486ec83072db445f4169944a07ac4948825043620d2061c76f0475023636e86df01861adc0b4801f12ea06cc33d850d011a055c5db41698d72030c00e83a3095a0f6c1868ceb001e0bfc16041238b4a17dc09186b90dba1b7c06181b3061a007c1ef83db0ac205a467541238bee169433d86b70dba1b7c28683a301860cc400f839b036e158208ec123023a060a112c4db0de215b422c4223992e006c05e8c7484430c8c2b941f784b62d9a0f0c2b70dc506c637084b30dbd06b615f886e82ff261c23485a904f505d64248ae10986055c42c416f80c6092c50e8a23153105ae1dd81ac8223044443841478c9a2e4a09cc0070a6a3442097c0e109e503ae21e88b681d30adc4cb85ff0cd6328c3f8408d8dba2bfc36f402180420af415f898f0119002e00583a881cb22ac30c8c95114d02363dd86dc80770dac2f68a0b12da257c06183ee80431b7c37086030f7500060008021114e00ec6a5845119f500ee0008021114e166c3be8a07007629cc4b38d2b0a5e17dc2ac855b011a))) (q (q (ReplayFast.packedGroup 6 0x133c41d809b02da28e4478406981fe050444f88a70ac6034423689870b4a1aec0bd8069107e20f437f882880d321d42b1817b00d2215c37f885880d310b42b1817b0d8e08fc2108203030e01a4655866701e2131a034c421047e158c0bd842d0d8e080c0c3842f02fe0dd40f3806909ba11620bfc421047e158c0bd842d0d8e080c0c386b111ea1364193817f122604520c3c1490d62158c0008a1f06ba1db45d48299115105fe2b1817b085a10bc0bf845906ea0fcc01384010a36144c07b84b7003a0f8c6c5417f829208fc2be86b100b230dc0ba88df0dfe23720bdc42f174a136c31b8375005201a422c414181a211b45d081410cb203fc2b180d108da00042168421113e026c629816d056208b451289cb0e0620a4502888082db1adc0b585b4828303fc44f86590ac60344236842f0d76050426d86f50de205ec60984eb080205b20bdc4db18ae128c64b816d80f611620a0c659072103fe06880ff060a228a07fc0ff113e050400b88a70136053c43a409b930e005c04d817f0b69053e38188aa8283227c07f80d1029e050437383908283228c0a088aa829f1d6c45141418eb611b435b84db12b608944d1807b192d03fe55280d181a2227c07f88ab0a66034400b80ff06f1034607f8001085a10c421788f50d3a1084234814f130e15f435d823f04c2061c00b859b0b4a1b1c68a88ab1152073c1ba80d109761374014816d144a05ec08c8141003a0f1c0c58a1f033a1a5c3b687c10ed230444b2885115ea20920bdca2500523454000842d11ea1a74210869915a6079c0ce8a1f0f82200c3a58c110ef20b6c23f86ed028631f408b817b0aa5034600b898708d210b42188459186a034428b851b082e19bc24289ce839f10b4218802509b2104c03684590a36144c200831101f212dc1f18676830f053c23486bb04c2261c218821f13b216d40e7818709b207720c3c0f311ea1a7434c802902a6045c1648187089e1eec64b830f0dc1073e0a08a69167903ce01280f309ba325a0c9cd8911c905b60c982e10512327c140414f930e073c26c84dd005211a447a869d0d3208542d585b1029e087c35d816d022e30fc0ca81870f760c0a0e7c4690426261c10d8469086210bc2d881cf08b23634036421f81fe343a10dc98708d2168c109421588d2084e13386ba83bb00940ee41eb83d607fe27583f7058d07ee0f581f381a6325a0f5cc97044603f20e7c37507e6009416a40ff885e03fc0e781eb03e611a431b84db12de318c1df8d7083e703fc09180ff191107ae0f584ed0de907ae37a80ff11ea1a7434c844509de00a437986b70d762b4c0b6826683cf23d40ca844283bb0dc40368458839f03fc0e782670d76111407f81cf04ce1aec23486b90b2a321442d8a5103ce077446588cf0ba223420f3c4fd19ed073e47a85a304a6253a07fcc01085a10840e7844509de13b435d802904c203fc203889d114a211c36882030351073e37a82e905ce00a462b86f10c762e64308819b085a1084451822d144a0be400086b1035205745588261143e067435c874b0e921f043ed857d0f9e1ed43af856710be05344528847113a000445388a104fe34e4409839f0bb20ec4122865f0526079a0cdc431162e0e2c23484db149630d40cd41a98002229c41688a5140a228a01dc03b02d5063629a8cde828b2a5463288428247005c67b410587661cd2074cbdb14aa03840d784f281c712ec4df40cb90a21abc42440778d4a08143a6401986b22e344fe4017802e03a406580e3003216bc2d8857d02462284444889d105a21d429080771136087c51688ab108e05d4126407786b22ccc60487c710be1e146038076802f03a4065801701c600642d7859b0b62048c5528cf300022284444889d105a226c290835916661f043e3878515e6227c6038ae3010228940ce40e98faa0062065c0190b36228c0658031002e038c00c85af0b62048c00088a111122274416881310be35e429086b104961b54104818d08fe226c10f843a8197005c07180190b5e166c2d8857d01960004444889d105a228c40988470efe35e429086b104a200341018161132a1d440ac835d043e1b3445540e5831a2122065c1231141011e167847e802f00642cd80e3114616bc4448123114201bc10f85b10afa011c43a80170efe096415b80e90dbd011e41688ab0d2a1a4406587050ee205d444f8933108e03945144017803216c42cd80e3114635e42d7888902462284416806f0d0615f45528813049600340b087511332005c58a84d5108d005e071889d003216c4416812311420494128859b114616bc44486950d221a0c2be86590dae26643b08a2f0a96086410e8339162a06a40238a9f10be1a5434880170e36178c0a28104837b1a543488423111a20c440b818d1181067650f822d06b905d6352877112661c7c3b689990a420524599812519d20e0c59f4165913a1b540894133916221844248877105e13ec45941159122211442e882b10e613ec44941139142217c41688a3108e13ec43a40e38032166c017408d8d22289c291804080fb0b6c5ce406b8a462282020c86b107205bc40f4019808200644da86b9011a265c37082bb0d6e01ac23a826680d7006437089b5008202342f38123132e0aec60185cf114a2284444882d0a4621d442389f910bd010600c808d132e1b8415d806b0082) (ReplayFast.packedGroup 6 0x173c29880a90dce02e4100820b009e02b43618081025a12ac16681b9011203b417786470de212ec2848b1d0256188c44480bb1b9a0242044c1af0dce06e407586b70b521074111812b0976188c44480891b9a02ee38488b68113222405d80890ff903ae37381b919e604a40d7845d08de107409580bb0ffa1dbc08640bb8c461fac00080910976146424f86d9051e0682048c6230e1206840758820811304a43b787a11abe27f438c404f94e202e410780a9022e097c3f480150d72024412f8b93009e051c05d8bc90111024612f8b93009e11b433080910176051a08bc5ed0152179408b82291a4d04a63f7880f049620a208bcc89133a2ce44b340b98bca02a405c810b0bda17bc5aa81171872349a08bc6470c8a16fc01482ed0501042e09682ed05d61afa05cc0a9172617bc2f2810b0b5215545bd86b51ab6096408b80c3017602e411841178bda1794693410b8bda179435c82591a4e045c35c8259021614c4054869f0f3a021c2f88b930bde17b42f285cf130e06bc20e800102720cbc0968c8d0252173424f86470dde14640768028825b1bd4379864700c104a612c823f0d3e1084166812b0c461fac094412b90fe21dc4078829168221ca094c129025621a4413886105fa2172095c28f0db21ff43b789d11abd04a63848820822f2f5c35c85ed04b23222085c5f10bde17b42f2808104ae349a07dc463087902a62f685e501520e42056c25d026a056c2398aa2815317bc15982590be22e4c2f289670b56155411940a1863603ec18a40878bda021c0ab809d8bca2e5a043c5f10c622e4c2988087000a10d405084971ace134426b802f0b2a2f8406b40878be218c42988087001230841e28d05005e165405480a4810f02b42f8863101062e4c298809d005e1654254869f092604a432087a9010d02b62f88631172614c408b842d005e16540958499078616f40568a470e7a042c23781070052277c07682548257135c269848d025300a40ca80a4822f17c4318849b092e359c64085bd09a200a4017810b800e054c1db410188ce164a05ac43909fa12f405a856e81f7074466540e981e2322c0b540d586b2108c35885290c1e1eda061c5170a3a137c20e40b582ae2312053c1490486160c5ae409384060494595408d8a6e18fc5ed8c8714aa03a406482eb042213cc1fd895280af11cc131833b01f616842d18b170c650146070818e803b347409f801d0661007e00f84a5002e055c68b401f802e00bc0ab8057003e014423987990d762704131830280a3055c00f808d154a0142046c01f005e05ec0ab898500ae005c078818b13b61d5451288a71a0e06e405a4051802e1c3201bc1571155007e01b801f000a00bc36e808d0b2a14bc2048601131e1ae41e4805104cd023600b802f02ae007c002803700ae0c0c662848b086a1b7437081bb0e4a2494522844905a2198a01bc01f086a005c017815700ae276c4eb85cf126e1b843aa82f3051625d44a083e107ba126c4ff8a5301261a7c01b8d6f1a2d00de25d898d011a2614455885f0a3e26340788036811b0d9c5f084f8806f2754000882d05b626bc3bc87770f721dbc40181890dda151c0928b36803f005c017815700ae029c5ba801f13b6275c4c689370dc21d545298a690d3e10cc00480370b4222ac046869f08662a3450c8d0509a62b4c17d408d802e153a01bc017005e2dd4053815700ae007c4ed89d7126e294c34f843300121084370897507ba2a3415c898d0eaa29a4145800101e21ae435b87df130a289411f845d033e045c0a18037096a00a41a78d6b0aa202d421d817f011a024c24c84bb041a29940208523020102d6476885911e2237c2c6883e811b289413680c30ef100de01281ef1b55007e0178b75014e055c02b801f0b2a00dc4c78a5306161b942ad869f12961eb201bc017005e007c2ca8b7502ae015c01b81ef07e21c3201bc017005e029c00f808d000e2dd402880110036165401b841f016a2a341b4810b12ad02d60ab8017014e007c017808d000e00dc2ca8b75096a0d3c02b8cf901aa02d424a40d5814e005c0178b75003e023400380370b2a33e40ab84b5069e015c27989ff016b108422a4037805e16546b78be1006d014600b802f02ae0144046c921093602d459a40518b2a001c0c6812b07f205444a7836318fe0e4c329817702e5007e00b815700ae0c0c0538017005e055c02b80d500a2294c00f81290119035600d89370fad007e053802f02ae015c529801f011b0024219827c803f014401780a702ae015c5298447025a007c29d8a8d0842001c00080f1030e15f42d0818b098a04c42e783dd0976134c26b80d506e600a4670845d130a0a7c4558a490c2209cc08c86ed011a26a20c5c01702ae1c320c3c017005e055c02b8a530a762a3400386dd07ba1c345f081311ad6134c06b417f944e11fc430412984ba04a2053c6dd002e00bc0ab83d7014e165430481bb0dc1029e05382cb16e60f22053c3fd0ca636ec0118b75014d03c60788157010615220bdc2650af501c603886f481ff07940a4858704821a3c34380fe82db313c54f82e507c61fd2078c16d01e2230a0b6c6d1114905064ac8c5281ff04944a2815f0c221d3c379879b059a24a2078c6d11139026e4128a0510a501a60688aa501a211b45d0814101fe158c068846d00d2005c46888551106)) (q (ReplayFast.packedGroup 6 0x18202bc07110be015c102884680af015c02e86b70b4620b202bc8a100ae0574038885f190e01743be8139116a22dc66c80c905ea00a45fd887682bb212409cc4db0de1015e0ae8439027232840a9824300ae210a09cc8470d6610e43798c8701e222843738139002e229c0dc858d114904e616686b3087201c442f8c8701e2228402e81570d6e1df42be85d30256108c04983490a461f94474875f0e121e6c44080571b6504ae46388c5197a230a051c2e705d200a4030893a80e703c436a810b10bd01ae018805d133a06bc26280170102018437881fb0fb22f842fa865080bb11a423980a3059a06ac42f8073190e03c402e848b00d6035e37381b90002229444d8813105a2284291820904960652035c07300ba012464381ab014611bc2348c250b2a14bc010825902720efc0c78051025634c406983610a31017606b81ab00e6321c05182cd0dce11a40dc847300ba147c0b38a2501e20004035898d028a065444d405d81ae06ac5128073190e03c405182cd0dce11a40dc805d0af6059c035c06b04960914412406b91360004452806b032b1acc495405d81ae06ac0398c8708d2059c44d845d01e208fc35a805c82cf11cc409405d944a1b9c0dc800100c601740ca40d780e6321c0d580a308d211bc2398c250a5e06840dd83bf04ce059c45480d7114d059e29785950c6a167c39e81671a62277a0ddc52f0b2a0b9c4c681ca834301cc2978595184a06ac051846f08e6005c4ec83bf04ce063c02880d3025614643dd86030cd104ae4fb841c80e711a4039889a825300044518889113a342c42382050da501ce0d5885f01460b343738469037211bc239845d038a04ac3b6879f00e612ec0dd81291562201a094c6e7037204a44158809148620da094c85f041233cc37381b902ae2fdc11f81290496054c35c8dd11892207440b88a71022208c2be81a0837706ac051846f002e1bc44ec81af1826181c01d412b914607140d5885f01460b34373846903720004237847302560734444412b841233cc078835d0a5206ec40f87a700c61dd411b812b04962ac441c41cd86b206ac23486e7037211cc22e86c308a904ae4e88a3d025629c442141c588d233cc0d5885f0dce06e4000846f08e6055c0e2889111ae206c1ac82090fc61e7c3d3819d0eea2744361887c838b228c0ab846900021b9c0dc81ab10be33cc2908209038a1e341ae41c588ba11a4239846f0dce06e40e2807309761f044448bb50c221bc20e2c52108d233cc3d387750f3e06ac42f86e708d206e4000847302ae08241ae819d0daa1b0c40b89d110f106ae05186e708d206e4237847300e20bac176806100521bc4308863b039a06ac46d88b711c6225c0cf8a4d176906ae0858071039a287c0e280a305d60184378861101e21b9c23481b9000211bc5ad88a90062211c45188890b0a06aa0e6c1c5056222a20e2c0a305da0bac01480610de218ec1728d24833f071445b41939146229444485850719028e234846f08e604b40c980710146067a0d0c001034206ec1ac8c2882a7090c125880a81af217c11f86b501ae20b44c68d2281af057445281cd0047165c0e580270046054c06b823d06422c1a0e6c8a1197a211a0e5cafd0b2d06ee44a8a43103d068635780010f3e22941048bca8327062c0c98659025a11a42378473033f08bc37a4139891604e411041958d661a5c2208775069e1ce20c9c8a7025a22940c989891145064e5ad812d01e211a4237847308ba14a4357856310be1b9c0dc800104121d343c28c9900e506360a48046814729ec051418b9966028e03086f480e301c40518060831311bc2d986b6830f2664504417f8ad2072c2b2417797ca05820baca7b1506249a0b9c2a3018905ae2c18203024a08643b2875f12661e6c51486eb0155056e2038a8317fd05462eb80171151051e31a8c38825f0fec097413f81561a4c514413588ea2b92098c4db08a50066290801881271a940494075849601d208bc6b3084d043635085b680e710e403940198d5e0062076c58f02e903ae00b864281871ac42fd40c18d5a339203ec20900f902e635884fe815b14a415440ab8d6224a2054c6b307c900f6358803c813f0c4c00f409d875a007a02acae9003d002604f8008806700cc004403f807e002201ac035001100160028054810f00140554003800602aa036c00300d9013e2f285ed002a013c68786c3011d013e5588d26802b17942f68015015a02a400a8d150bda021c363804f0bca164404e84fd032637644798857107a23bc1018243029224a43b8876f126620142b586ed069e32bc25d88b900d231c204ec0150bda0272054c0150bda17945cb80c101720b340548015009e2e4c07c843b0be217bc2f2853119622a4418b8b0703fa2ecc0e68d3b0b99030605c82cd015200542f88b930bde17b42f2843b19622e5c07c8399062e1ad40fe81cd004e2fd466a40b9802a17b42f280ad963a11bc5cb40a98bca17b400a8390812322cc2c3882e802b00542f685e514650226311888480e733cc6b1843f13fa018c4084015821604b43618087172617bc2f28531035e022407b8473165e005411180c309b6018427086ef0182075c2e6808b00e60f1a044c04f0216289409682cd0d86021c5c985ef0bda17942e78bc508d203ac28480ed0de2191c177404f810e2e4c2f785ed0bca) (ReplayFast.packedGroup 6 0x2ca200dc8a10d4a017435d823f0d6e15f40c4802b000a0184323864b143e03c431e804902ae00b40928837105e20c43578423003500b63b187b90d4a151c2e785d3055e1b7c5b1885e8037080c3a5401180ba10944ce802b000a0184323864b01e218f4024801102da04ec51281a880230124015800500c2192c02e8cf30d7608fc35b857d177610944ce864701e207640e9863d0dde138430888a102ae1b9c2e98605002228940168033109100460088a1f006a080448b89eb007e006c07c8c78807f32b40438347050a105419e828b061e14741d4849f069e06e43a3874912661fdc36c8376806b0a0414482a5010e000c01f8a10806722d445b88b3117220bc65e82de800b00ac02e80051ba21aec5f18aeb0dea34842078c12800b00ac37a81df059a015c02488a100ba055c37386b70d762f8c5758189047e02bc035808510be0ef45b082ef19e6099c14580d3130211c428d84af074a00040dc808b0086001461e8033006a1a7c28f80b10daa0614460883101fe212a058ca2506ba1d243b6875f02d1021637a802b03be02bc035805d0d6e15f40c48aeb17c61aec02488a102ae1b9c08582ed055e03c46098a1f19e6099c4aa85cf000206e420784eb0a2602143dd84ad07522cc460c83350d3e08045be40af80ba1adc2be818915d62f8c35d86f50056184445080b104d2042c49e82ed143e103c275840105aa021404088a707520cd4057810d0f6a1c244b08829145221fa058c05d0d7608fc35b857d03122bac5f1802b00921844450885f008e01de44288e5107a1484258837e80af00ac02b80770de9028e0b38205031d01de0ef848280af00ac02e8025081e13ac16a807b0d750126015805d09b61aec02b8049004a0d94207810109d6114c03d819b05a9012602b84db130e01244bf86f5033624f41cb404980ae261c2d0805d0056012403b8637005101de6d780dd0259015e02e802b130e012426d80570c9619241128d870051015e02e802b130e012435d84db09fa16d412e806912c5012626d863d0c76199c014851b01a60e2a015c13900ae00ac02e86bb04ba08fc35b8081133a01c442f88a102ae01dc0518c870092045425d80b110e621e440788771102118c211852300021fca058c02b010201c442f82cf00ba015c4ce88a10d6e1aec12e8157047e01dc0518c8701e2035a051c85f0412055c2da8cf31182224c459887f103a005c21189d108c623943b6843d0d42038c0ce407790be08242be85630a4216d40f68017059e040c35087eb00ee20c4404882f0846065203bc28f0fd61a8416786b10a42158c104814917ee06343b68771037a26643bb871f115a222c40a85e104da10a4215800d012a05da02bc6f300e20174015899d0d6e1aec12e8be30b42020402b8cf3114208fc023885f02ae082403b88c111661c6447284230eda08ac000819c80ef2f8c453852100e201744ce86b70d7609745f185a10102015c11f8047059a01dc11588a880ef217c104815701e201dc4188809105e108c000819480ef03c442f820902ae2fdc3b88933156a230c45a8073884606a202bc071072d011e0ab87eb0d42217c02382cd1aaa344c09682cf105221e443b888108462b3a023ccf30fd61a84023882910f221fc43b81490846148423f404799e61fac35080bb0e12231441d88e3084614840c6402b80ae228c095805d0d7608fc35b815d00ae01c442f88a102ae14840158bbb04c216d400b80a3195a04b438a80f1008e33cc039882f1172175c60a40738a4206f403b87470e921e14499875f00e620ac3f2889880e70d643f18b331011011e422880b01ca2092015c8a10a4204ac02e86bb047e1adc038885f02ae00ac4258845108601cc3588047002e16c46568825181206341a78359084204c44244047908604ac42281571096015c038885f00ba314c40581150976136c424842301f500ae450812b00ba1adc0ae805700e2055c07685b10282045425d84db00de33cc42f85210d4a049c02e86bb047e055c167802b111622344088073032900ae352852100ba1aec11f80b106ae0d641a987530e960d7402387790eda00aa058c6a50a4204cc3a980b08267055c09986d501f6205a099c6a51b9a2992093c18510e6203c358874d0f0a290c43b41158dee0efc0fd40ed914204ac02e86bb047e1adc0ae805700e2055c27e85b501da045426d80690e2a25fc4df82cd00b21a94093876d0ff5049e358819c81db055c038885f0266017435d823f0d12108c0938715059a3684416887501da2222099c88d106221e4076837e824f222c6af887701da20ba08ac5210b6a005c08187eb19e61a942be885f02661d2c3a3835d0e9204543bc892d12661db43af83591676178424389650fca05fc08f812710520b3c1698d3d012a2bbc396833707d60c7a095c1890de6032466c802905ce015c37884db19e601c442f81570dce06e40b2402d81e232b40c4805d0d6e16bc35d823f0afa217c450815702ce2eec0d0812b087233cc2e98a1f195a108c3a4874b0e8e1ed43e789330a8e04941388837101220ec41c8295032a184c48480ad005a0b641ad41a190a2212c42a84230135059e2e98a1f195a059c0c7cd2f10ad059e0b38423025704ac4184167914e059c47088e5197a20da0b3c6af0e921ed42a38a2f04e21c24414415d944a01c637986f105d6)))) (q (q (ReplayFast.packedGroup 6 0x1bc437980e109e6009c0f78ca50a7605544c68867035d014637880510de501761a580530c22010c01f86f10d6e1bcc07084f3004e0ffc0f785790a7605540bd847680af0ffc3784053807e04f4021861111561adc37886f30192268c5424043827a010a024c005003e03ac5388436808700fc30888ab0de2010c53e8bfb10ea22ac453800519e9010e2d085950b46010c30888ab01921bc4002801f0afa03c427980570092014c4534049912e223444a882b1122222c31288450846012202bc005003e015a029c8ab000a184402180c90de213cc2ca801f00a6015e0188437035d014e2be80430b46165444d801f01e2014c4618831117e212c2e885230d6606e404940538b2a22842be80431156184406486f10b46165400284f3004e0f9c44d842301e2007c02983ff00ae20e4429805d0a3e2f0451f8a8a80bb1acc2be80f10cb6024a02bc6b30846117c30886f10976185c2e8852300ae209435282030e9a1d245be87850f6a0cdc054843f0a8e1cdc0328bae80af148c2e886b30846024c4234053917a20cc46788cb109a108c2e880498a461acc049404380862292023c7070df6233c00288ec808722a419688a7000a378201fc2ad114500d61fd85cc80671b2c30a86aa805b24d4055402b90861c0c42a401b954a00464538b1b001722ac002c4fd00ba001409b86b70d7616a40058081002201a44bf807b0035004600880f1000a002c02e8137114e020435d82630d6e16a42d5879902ae00ac0168033144a00d403988c0806b28942be86e70c2614a4679800103722352019c02d00560014005808100ba1aec13186b70b5616a42a18157056200cc586887310f220a444288430d46080c06a4033800a0ac402e8137114e1e64019870911c900ce00282b100ba04dc00588a7010200cc384885680670014158802d005601743cc8cf3002203c409b88a70d6e16ac2d4857d02ae00cc4158831107a0d6421186a31b0100ce016805d000a04dc158802b114e1adc2d481570e122264463820300020352016c02b000a002c02e8799002204dc45380810d76098c35b85ab0b5215f40ab88c3107223844408853005a0ac438488ea805b0524101889506b22204078885f080a0a341bf8c090eda1dc4340852b0a5a1d843bb8933052e2b5c1358bf30186026404b81c68057004401588b480230014005805d0d76098c35b85a90f3204dc085812d009e14c40d78d1b002100ae002800b00ba1adc2d5882f0f3222cc35d826310ee04dc453823f0e122ad445c87c905621dd46af401b89b6114c0298c9680170174005801b000a1b0c3cc84db0d6e16a409b822e80371b0c02e80050d761e6409b86f10dea304c18484ea8017001402e86b70b521e6409b800b021604b40278531077e346c03081fa8017001402e86b70b521e6409b800b09b6006c08a8daf03d5006e02e896e8017002c002805d0d6e16a43cc813702ae006c439887910ee329c015880e8037001402e86b70b5616a409b8157003620ec417882b106220e44048c5100570d642118b9f0f8d006e44d80f1000a017435b85a90afa1e6409b81570056006c44b86130e12226415880210252217a00dc01b000a017435b85ab0b5215f43cc813702ae00b442f8071056206f4308808913721c243e38785033d00b61ac801b181100ae002805d0d6e16a444a8275103d006e002805d0f32342a005c05d000a1e644514005800a00ac02e800b0c6a192c324818b00230184014802503e5002e015805d0d6e002c37a81df002218ec33381c30051004602e86bb0d6e00140158c530b6a09840fd802503fd002e002802b00c218f462980490c8e08ba002c0490056055c00280610c8e192c07880110312006c005802d1096032c4248423022500b6005885f00ba1aec11f86b70afa0624008802b000a0184323864b143e03c431e84df09c2012430888a102ae02046058cf3008e04ec03b84c5035a00042e780fd00661b843dd84ad079600b460783810d361a74100874706ba2df4499876d066a155c6738db506661c641a78c5880672e2416185048017017435d80110056001403081d90c961bbc26f84e10092055c00580811816082c140828916aa0aac6668087082a1474016c37b0a05002e373804903720004015800500c2192c67982690036017435d823f0d6e15f40c480110c8e287c07881d90c7a06fc37784df09c20df430888a102ae13f4421885110aa2094639809b17620794016814904021f24157828105121c8c49b8919010e058c20a83e106f6002a016c1e5005a28a427187090f821f0c47587cd0fba2b1c4a880ad0cbe0ec408e8757081900b646288790e12231a00dc04902ae01bc016801100560014030863d0c8e0124450801b10ee22d445b803305ea217a00dc8a1005a049402e86b70afa0044015800500c2191c3258a1f0c7a18440ab801b1182231443c81e509c5006e00d87ab042e017435d823f0d6e15f40c480110056001403086470c9603c431e81bf097622840ab803310be028c181849f0f76120423e81a3012a025c01a86af020a238201ac217022500ce016805d0d6e15f4015800500c2191c3258a1f01e218f402488a119e6024c2e782af0ba500b645086a500ba1adc2be81890056001403086470c96287c078863d0092055c41b882f106220e441d86af0846174410187470d8a) (q (ReplayFast.packedGroup 6 0x211c452888904fe162c10285230076019403784690d7631a4130877f0a8e1ed44b880330dd9019601d8ae3114a148c00b88a7000216341ae882d0f8209844c686bb08d2064a01dc0050589006e00288ab002e11cc040801b114e2e8435d8985047e098c01d808b013e227406280a3015e20a442188770406049421184c90b1a22045b085ad0516217c14f8a5d0ebe25c43cd87490dda0304310861f00ce0194292409f88e61aec1318081002e129400f809f142a1b743d6890301ee145c28e84d30839028e00b80e1114d00ee23986bb04c608fc00280171742229c45582b10f3200ec42f829f0e06038a045c4730d76098c0028017114e022c455402b800a22ac454801706fa2f8423786b70d7616a42d980a30102098c453808b002e0014455802f005602d44168d150d7608fc35b857d018a227409280e1164621fc0a48203136202543e088810ec2286c5b040e1800a053a051c085115102562e8864f0b1a1ed42118429085625843e5854d16a202b4070408588de1adc2d980051156039404282cd0db631a2042c01717c211bc00286b70b661aec11f8d1501ca267457188a30afa22ac04288e910762154506814904062962042c01717c211bc35b85a90b661aec11f80e5133a2b8c451800b0afa021441c88d910a602540a4812501721d3c32e815e810b005c5f0846f005e001406286b70b5216cc35d823f1a2a03944ce8ae31146002c50f857d113a22ac0748825106a202405182030ba203ac3768c6f010a20144018429085605340a5876f0f9a1c4c16e80ad11f103ae23786b70b5216cc41a85d1104a080c0518be1005e00140628d151146287c2be889d115600cc3da877f12b900ce3e5874908f200ca074cbe108de1adc2d486bb047e267445180e90a2200b2074c01717c211bc0178005018a1adc2d986bb047e34544ce8ae31146002c2be88ab005a052451280850db612ec0f840e5800a2f8423786bb047e1adc2d9857d1156005c13380310456217c14f80e301ca1c0c47140e5853e038c68a870311d236dc585883a81c72204441887f1052082401640e18e260d7a06fc1d5021d027604e88d081b3036444f40d7919a035c45940dd9066035c41740db919e035c45a40d99136035e26184bd018722ac0ab889c80e71b7c49b81b080e30014061807080a309640028901173201440398c3881a71484350824302d5032e1058259054226cc6bd8108818b22ac07886c70b5a2b7a061c01704b20adc0308a0b017a06c205dc6f3025e1712036c06d13362842055c24b015502d601586a5011502be057887c805b00b455a40b1974e13da057c6a5108502a60e48104814720d43528824813b02d445b402989e600a46ab86f481372c042d5803a81331ca44514037806e22ca04ac9610f3604fa048c25917be343a044c82d1026226c44485890111022e381887c81130d640a4806308c6092c3f18b8f0f4e1a4c5de40458e36011438b4085873a30ca03dc2a10f6101de2d388a880a730341ea805280e7036c0d2407182ae10da030c2b7073218ac02bc31b036a0e62028c2a104162e645a48a7c803b031400e40478c7e14dc2b9805700a1007613081f90b62129c17f8179020e007201bc5211161001e01b8047000e1fe436482950d461b5c13488ab000a128436c85cf0bae374c38589bf0c5e08a466186f309e60fd41fd8b6b191d00de0038036808f001c01b889d000e22ac00286d709421d843fc86c9052a1a8c36c85cf00f6011c612859500e1011e3b082950d92001c45587f90d461b642e7807b00e6011c03040738b4a1ae4038c55b047e2dba023c6910ff20a5436486a30db200143c18d2500e214a4296852b114e1b242ef85dd008e374457784bb0901018603d80770ff20a5436486a30db2173c0038073115600143b08205010a01844b281190ab616946e9407b80ee1b24351800700e622ac0028205042e147c29780850112374c0ad807a81131334692408588da01ee0dc8cf306b901de00388ab000a2ac43854073800e1b5c45580050d6e16945194071919a1c1c4714061842e054c1228808800f2a845008007005e085c03088a117c201ae4c685950a5e261c01140619402001c0178761042e150c37d88a70b360cec0b9804d902601c4128882c800f1bfc43a86e71b9201843b0806b047e09844b2811900e222842ca852f13be2f844ab8007009901c6362896480d70184034c6fb140e229a030c89d00c21bfc3b086a3040a21d445088a30d5235442d286fd113e0cec4c3881300de09143078965114a04641d0406191461bfc37386c90d46081437d86a90a420d7443a806f0ec20a543518217114e37242348bdd0efe20b41218a5c80bb318436e4053800e14fc02940158b520054298805c80430084687405d8ab615643d28343067e014a010c9f3176e01844f9805d004216a44558a9f0db60a9c627848901d2182c301898f059a02f409e8add130a1bb41cc880504c61dbc423889b147a204a030c9f300ba22ac42f80610c1601bc56e8cf900d21c04419881902de22ba034c83b104205bc45b40618b5211d45eb86c1176d01764ed809d176d00862d4896700422eda013c53101be17b462f855909ea0d0c19f802717de014a001c0d90005014e2e385cb07fa0f1a021c6fd115100fe0488556801704f40058611008600fc029805d0696) (ReplayFast.packedGroup 6 0xc42f88e311ae2074428883711c20494352864f0f6a1ef43e587690d562544148821d05260ed41d881810089009e003879e804b000c42f86d50d9e030a00fc0030b52009a008c14b029a161429486b100b6017c2ce8931146e10a41da83370e761f1a007c20901ce017c16c809704721dbc3974009815a069c39087d28007003c44d8011105a002445180310486009400f88a90d46012c1018009001e33cc00180f10292020c037889d114a342c1ae80d50eda22244bb807e804b00ec00f88a900960094681401f8096004401d8031040600240078cf3000603c400b801f02da1b6c005889d11562b7416688a70dda20143e1803f084600046858c6e802300441c288748077006c01d838500a200240188203001e33cc00180f1010601bc451808917c606a2028c03100361a8c004803b000a080c0078cf3000603c419d8083070a01bc68580bf114620b42be871c8063004443a80311776211c00d86d7000a00240078cf301060e1403788a301220222018c01110ea00c400b88a9108e01446e4404b802221d2019c797014100c60078009000600cc0188b9705ca0702018c033006205b4426817110a900ce00888430062023a008c2f90066004400b8c8880230be40198cf6801f003c0258009114620b445085830022005c454817511561bfc007800900062294451882d10ea37245068ba30f82061c423401180a6004467b80538096000c02986d7003e0a9c00d807280a7003c025800904d222a44538d0f114620b4450805105be211a007c385001e00ec00d400f870a003a025c04b070a014c02b801702ea0de202bc0530096374c45486bd1a2d014e002801b08d222ac09b8d508097003c002801b08d222ac09b868a801f33dc0ba8bb68013002400788a90036048a007c00910ea1bfc45580050e150026004800f0096005c4548dc90012012c2cd8986809700240078037915600d6453854f0df6006a007c2e510810026004800f002e051c010cbe306f1003e1c28009001e211c101889b0d66020c037882d0006229407888a70b1a22840108be1004b05b451940098012003e018805103b6343a004c88911361acc041806f070a20b400188a501e2211c10180231142148c2c7858d0126054445340038106000c0048531001e16540128035070a2f844b38987039500d643a80030067001445586ff0035003e00780030036228c00480051156020c6a8800511561ab409b85a5130e2f8c239806f0111003e001801b070a00ea004c003000a22ac00d8009070a2802004c0030036020c00488a3001e229c00ac0050f7d003e29b862d0b3617a42b980370ae90026001801b000a22ac5008003003616b400288ab1a9a228441685831af21ab400080cb17c6211c5dd877f1112080c12180d310260a7414d800d00ea029c4ca874f00be25841e88c32800709a400488a9001e0e144168035002a2284001884705be229c61d8dc8802b005402588aa802b00d43588563001e0e140418051045230ec00a806f00660222025c009154222a201ac0091152003c45180351b9100de06f8c830b9900d631f8c38804b14dc0cb8bab0ce20292001c00f070a020c10582a11366351406784b9050201ec60e80b3010e000c025400f991200260048a9f0245002600b803100ba014c48d89030012009434f88f50bda003c05b808300ae0a1c2df8d171872023445182cd0b9e228442380b910590096481805d016e17b448d80170d3a00d42df828503be243401b8059004a100c200803880b316fc2de8917010619540588058806f00d4481805d016e246c2df8285121a077c1668201017a003c2fa85ed006e19046848bb6806f020c56e806f113a22ac3668611002e00046798bb70caa0e641f38c6f0dda08fc01b88051272228a01ac90300ba003c029891b001201845db86f30de209e401a893c80c3245c36d82791a120f042e640598d3a0dbc47f834d0a0d002634d80088073114c22d846d0071014e029891b12061f8405b805c80a7020c0cc80530db9015e54381b0801314f42e08009050d013e5fd89a114e9010636a81490b1202ac125800d0eda1dc43bb871f126609b41358163170a025c0be81e8807721d40028dc2804714bc01140339ba2013c29880bb034a1bbc077826306320c540d98bb280570444537401582ae005200dc01b014622a200dc8a9005600cc0188d85055e00c400d8017007608fc0a286bb054e313c28787bb063607d402b403b8106010443a806f070a00ea020c5ad01e20ac401888a110ea0194423403b800a22ac35680170b5a002c07882b10062006c4c3846901a216d435d82670db603cc16682e1164e0162019c8a9005621d40198041114211a435d8261047e217c019803b144a261c0028ae31156005c2ca806080b311a400288ab18e2115c25d805914261bb2030c8a518d220b4451802d114d0106454802b10be21d4019803b000a015444e801b11562764427881b112222c4122807d00c6118c38740238b2a008a01dc055133a259c5d1806f007609644ce80171562018428780f9131e078201dc45d00360014455881b1162060c0b783e9106900ce02a889d15c6217c019899d12ce2e8c0378209113600144c2845d0002005c00588ab10be1b3c00d84c907d2010429181b68067150c0028055113a005c571800b1156217c3678001114e))) (q (q (ReplayFast.packedGroup 5 0xb340164009802a012c22e801f06fa2b942324001802a13f442380210096003c00088a900121c1c0ad88a6801322a46e38014800313f4010804b002e229c000822902e1000600b88a704fe002c45284fd0042012c5528813003e0df41cf88a31142160404c800310be0814000889d00e60a2c4ba86b1048a0f3c3c5882d04c200240088c290aca10a401387c080230914358801f0b02000c42f8205004a0d5c1a98383004e2df42a287c1085624b4686861d007a16740088b0301ce0b640664009848a1ac400f85810006217c102804b004a00243c88353004e1cfc3b687c10fb6343432f801103c608dc03c82cd15d9009e4cc876116fe17641038293023e2412007c01509fa211c01088a3113a007c1be804b004e00c44548017154a2ac404d839f00161644409882d001a1ac43c8882d04a2229400f837d0b22002c453800310be08144518025035235e4514802d0856003c3e482d70b3a060408d87308063211c44e801f00960be4001885f000e1d443c987c11b8e08a45528ab1114a204c41687070b12003412881a71af21ac401e800f02c6058409081e8804f13f4010804b1a1608a4455809b00850086001885f040a228c000889d003e0df4012806f11362bec29389fd0d5e1e7c307835d000e229404c809b11510056010889f114611a401380150035009e001885f0036211c14a80051156012c453813717ba2284069882c8043227c42388a3113a0014455889b0006217c00d80070f3e007c0258c271776373200fc889004200c400f80270b5e16842d9804b000a28cc09a800519f2000437381b90076000c42f8209009612ec6e880508063012c09a846b0d76008400f80270b5e012c114800b0b4211ac4ce85b30afa000c42f820902ae2274012823f00621ac4450882d108e229c04a88a4804f106c4c1804b12ce000c42f8209000a1b9c00081b9004e011445484bb0d7237441308050808b1b9c0dc804b12ce000c42f800502ae000467c80271152005c35c804500e60c04379889b1142204c4528ae70fe501160028cf9008e00ea00fc04b004200140ab86e7128e16a430589670372009c454801f0089014600b80050096009425d809d01ba036c0278a0501ad0116025800512ce1b9c0dc80271152337424f80170006289435c823f19f22ac40ab889d0002009442f889b1026149c4168159108e06a445286b3143a013c297879f0f4e07bc27987610f061dd40638293052202a423e402799f2000c42f80d91136204c4238027143900fe00b8378807700bc0378001004a000c42f889b1026026408b40218076005c010403b809622ac6878135010a153a018c00b004a) (ReplayFast.packedGroup 4 0xc12c8071036203d401981f68013000c5194007800a000c519804b000209644b382b70cae1352002c003000a005c4548dc9000a000c00f837d009600044ce815b08ed0016001889f0002007c1be804b114e00d4455899d12ce11dc11487071152300402440038096000412c801f0006217c002801b174635ec45589851136204c003882d087608240ac824b046e1dcc3c2819100d2228a003c01b0dae012c0028d188003000400d80051156001c6a84001800222ac003854e8003000c5128001009626340ab8007003e0df40128c0100de008c4538009009600040278c01131a055c29b863f17b603240158cf10051002642388a1105a22941d3889a800f001c000801f06fa012c503877d04c611dc0ad803e800f000400f837d009601ac00b88a9009600042cd833b1026007c004882d001a211c128800310be001c3a888a10efe01342c781610eca050c496875900ee2292004c01f06fa012c000859b0676004c558801c800300bc00f837d0096227400a84fd108e008400480010976130425f88ab0452002c00789f10de22a946d780d1007201b422d400f82b6012a005c04b0452342c452800310be0814451801f05f22ac4552882d10261624128800b0cb2005c4548d79000e0a5435880410f82159c1668d9a8017228c45288a70dea)) (q (ReplayFast.packedGroup 1 0x412c801f000600140038c4912ce0bfc4ce8a07145a15f422e802f01b201bc450889b114635e400c4007806e012c0008009056e259c02a8007000a) (ReplayFast.packedGroup 0 0x96))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1831831 : (runProg 6 (evenMask 217) (s1831831,get4 s1831831 0) p1831831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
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
  intro h42 h60 h64 h91 h106 h122 h123 h125 h128
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have u27 := (R (R (R Z4066 u42 42) u91 91) u106 106)
  have u124 := (R (R (R Z4120 u42 42) u60 60) u106 106)
  have good : Claims4 f s1831831 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3881,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1216,(R u71 Z2003 71),Z2796⟩,⟨⟨Z568,Z4097,Z568,Z568⟩,(R Z1476 u125 125),Z2299,(R u57 Z2916 57)⟩,⟨(R Z791 u72 72),Z1614,Z2462,(R u64 Z3272 64)⟩,⟨Z1022,Z1801,Z2650,Z3613⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4028,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1297,Z2064,Z2815⟩,⟨⟨Z613,(R (R Z4116 u42 42) u106 106),Z613,Z613⟩,Z1508,Z2332,(R u57 Z2951 57)⟩,⟨Z856,(R u65 Z1670 65),(R u57 Z2490 57),Z3337⟩,⟨(R Z1055 u69 69),Z1840,(R u124 Z2681 124),Z3719⟩⟩,⟨⟨⟨Z417,Z4049,Z417,Z417⟩,(R u27 Z1376 27),Z2194,Z2844⟩,⟨⟨(R u70 Z677 70),Z4134,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1528,Z2385,(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨(R Z897 u66 66),Z1725,Z2537,Z3437⟩,⟨(R u7 Z1118 7),Z1890,Z2733,Z3786⟩⟩,⟨⟨⟨Z481,Z4080,Z481,Z481⟩,(R u124 Z1419 124),Z2230,Z2886⟩,⟨⟨(R u71 Z732 71),Z4153,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1562,Z2418,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨Z975,Z1774,(R Z2593 u122 122),Z3564⟩,⟨Z1158,(R u70 Z1950 70),Z2770,Z3833⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4015,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u57 (R u27 Z1229 27) 57),Z2016,Z2802⟩,⟨⟨Z574,(R (R Z4102 u42 42) u106 106),Z574,Z574⟩,(R Z1480 u125 125),Z2307,(R u57 Z2921 57)⟩,⟨(R u65 Z824 65),Z1619,Z2468,(R u64 Z3279 64)⟩,⟨Z1032,Z1824,Z2657,Z3632⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4035,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1309,(R u57 Z2081 57),Z2823⟩,⟨⟨(R Z627 u69 69),(R (R Z4121 u42 42) u106 106),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1512,Z2363,(R u57 Z3010 57)⟩,⟨Z873,(R u65 Z1679 65),(R u57 Z2499 57),Z3352⟩,⟨(R u6 Z1077 6),Z1847,(R u124 Z2687 124),Z3735⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u42 42),Z4053,(R (R Z443 u2 2) u42 42),(R (R Z443 u2 2) u42 42)⟩,(R u27 Z1381 27),Z2201,Z2849⟩,⟨⟨(R u7 Z697 7),Z4139,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1532,Z2394,(R u57 Z3112 57)⟩,⟨(R u27 Z907 27),(R (R Z1743 u66 66) u106 106),Z2564,Z3464⟩,⟨(R u7 Z1127 7),(R Z1901 u69 69),(R Z2750 u125 125),Z3792⟩⟩,⟨⟨⟨Z507,Z4084,Z507,Z507⟩,Z1428,(R u124 Z2255 124),Z2897⟩,⟨⟨Z751,Z4158,Z751,Z751⟩,Z1570,Z2422,(R u64 Z3219 64)⟩,⟨Z988,Z1780,Z2618,Z3570⟩,⟨(R Z1187 u8 8),(R u7 Z1962 7),Z2782,Z3840⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4020,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u121 Z1260 121),Z2043,Z2806⟩,⟨⟨Z579,Z4106,Z579,Z579⟩,Z1486,Z2317,(R u57 Z2926 57)⟩,⟨(R u65 Z832 65),Z1630,Z2479,Z3318⟩,⟨Z1039,Z1828,Z2666,Z3652⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4039,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1320 u122 122),(R u121 Z2106 121),Z2835⟩,⟨⟨(R u70 Z661 70),Z4125,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1517,(R Z2376 u106 106),(R u57 (R u27 Z3014 27) 57)⟩,⟨Z882,(R u65 Z1685 65),(R u121 Z2519 121),Z3380⟩,⟨(R u70 Z1095 70),Z1860,(R u124 Z2691 124),Z3762⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u106 106),Z4057,(R (R Z469 u66 66) u106 106),(R (R Z469 u66 66) u106 106)⟩,Z1389,Z2214,Z2855⟩,⟨⟨(R u71 Z717 71),Z4143,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1538,Z2409,(R u57 Z3122 57)⟩,⟨Z928,Z1748,Z2571,Z3509⟩,⟨(R u71 Z1144 71),(R u6 Z1924 6),Z2754,Z3806⟩⟩,⟨⟨⟨(R (R Z525 u67 67) u91 91),Z4089,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,Z1455,Z2267,(R Z2906 u128 128)⟩,⟨⟨Z772,Z4164,Z772,Z772⟩,(R Z1582 u91 91),Z2429,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨Z998,Z1789,Z2630,Z3577⟩,⟨Z1196,(R u71 Z1988 71),Z2786,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4024,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1291,Z2054,Z2811⟩,⟨⟨Z599,Z4111,Z599,Z599⟩,Z1494,(R Z2326 u125 125),(R u121 Z2942 121)⟩,⟨Z845,(R Z1638 u128 128),(R Z2485 u128 128),Z3323⟩,⟨Z1048,Z1833,Z2677,Z3658⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4043,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u27 Z1346 27),Z2170,Z2839⟩,⟨⟨(R u70 Z670 70),Z4130,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1522,(R Z2381 u106 106),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨(R Z892 u66 66),Z1705,(R u121 Z2528 121),Z3386⟩,⟨(R u70 Z1102 70),Z1883,Z2721,Z3778⟩⟩,⟨⟨⟨Z474,Z4062,Z474,Z474⟩,(R u124 Z1414 124),(R Z2221 u123 123),Z2859⟩,⟨⟨(R u71 Z726 71),Z4148,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u27 Z1546 27),Z2413,Z3183⟩,⟨(R (R Z949 u67 67) u91 91),Z1754,(R Z2588 u122 122),Z3519⟩,⟨(R u71 Z1152 71),(R u70 Z1944 70),Z2760,Z3826⟩⟩,⟨⟨⟨Z552,Z4093,Z552,Z552⟩,Z1465,Z2287,(R Z2910 u128 128)⟩,⟨Z781,Z1587,Z2433,(R (R Z3263 u123 123) u125 125)⟩,⟨Z1003,(R Z1797 u67 67),(R Z2645 u123 123),Z3593⟩,⟨Z1207,(R u71 Z1997 71),Z2791,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3882,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 (R u27 Z1220 27) 57),(R u71 Z2004 71),Z2797⟩,⟨⟨Z569,Z4098,Z569,Z569⟩,(R Z1477 u125 125),Z2303,(R u57 Z2917 57)⟩,⟨(R u1 Z798 1),Z1615,Z2463,(R u64 Z3273 64)⟩,⟨(R Z1025 u5 5),Z1803,Z2651,Z3620⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4030,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1300,(R u57 Z2076 57),Z2817⟩,⟨⟨Z616,(R (R Z4117 u42 42) u106 106),Z616,Z616⟩,Z1509,Z2357,(R u57 Z2953 57)⟩,⟨Z858,(R u65 Z1673 65),(R u57 Z2493 57),Z3339⟩,⟨Z1057,Z1842,(R u124 Z2682 124),Z3721⟩⟩,⟨⟨⟨Z421,Z4050,Z421,Z421⟩,(R u27 Z1377 27),Z2195,Z2845⟩,⟨⟨(R u70 Z679 70),Z4135,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1529,Z2388,(R u57 Z3106 57)⟩,⟨Z898,Z1731,Z2541,Z3439⟩,⟨(R u7 Z1120 7),Z1892,Z2736,Z3787⟩⟩,⟨⟨⟨(R u27 Z484 27),Z4081,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u124 Z1420 124),Z2232,Z2888⟩,⟨⟨Z735,Z4154,Z735,Z735⟩,Z1563,Z2419,(R (R Z3208 u125 125) u128 128)⟩,⟨Z976,Z1775,Z2594,Z3566⟩,⟨Z1163,(R u70 Z1951 70),Z2777,Z3835⟩⟩⟩,⟨⟨⟨⟨Z141,Z4016,Z141,Z141⟩,(R u121 Z1249 121),Z2028,Z2803⟩,⟨⟨Z575,Z4103,Z575,Z575⟩,Z1481,Z2309,(R u57 Z2922 57)⟩,⟨(R u65 Z826 65),Z1621,Z2470,(R u64 Z3280 64)⟩,⟨Z1034,Z1825,Z2659,Z3637⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4036,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1317 u122 122),(R u57 Z2083 57),Z2824⟩,⟨⟨(R Z628 u69 69),(R (R Z4122 u42 42) u106 106),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1513,Z2365,(R u57 Z3011 57)⟩,⟨Z875,(R u65 Z1681 65),(R u57 Z2502 57),Z3372⟩,⟨(R u70 Z1089 70),Z1848,(R u124 Z2688 124),Z3737⟩⟩,⟨⟨⟨Z450,Z4054,Z450,Z450⟩,(R u27 Z1383 27),Z2203,Z2850⟩,⟨⟨(R u7 Z703 7),Z4140,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1533,Z2395,(R u57 Z3116 57)⟩,⟨(R u27 Z913 27),(R (R Z1744 u66 66) u106 106),Z2565,Z3479⟩,⟨(R u7 Z1129 7),(R Z1902 u69 69),(R Z2751 u125 125),Z3801⟩⟩,⟨⟨⟨Z513,Z4085,Z513,Z513⟩,Z1450,(R u124 Z2257 124),Z2898⟩,⟨⟨Z758,Z4160,Z758,Z758⟩,Z1575,Z2424,(R u64 Z3220 64)⟩,⟨Z990,Z1783,Z2619,Z3572⟩,⟨Z1191,(R u7 Z1974 7),Z2783,Z3841⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z4021 u42 42) u106 106),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u121 Z1261 121),Z2045,Z2807⟩,⟨⟨Z580,Z4107,Z580,Z580⟩,Z1487,Z2320,(R u57 Z2927 57)⟩,⟨(R u65 Z834 65),(R Z1635 u128 128),(R Z2482 u128 128),Z3319⟩,⟨Z1041,Z1829,Z2674,Z3653⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4040,(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1321 u122 122),(R u121 Z2107 121),Z2836⟩,⟨⟨(R u70 Z664 70),Z4126,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1518,(R Z2377 u106 106),(R u57 (R u27 Z3015 27) 57)⟩,⟨Z884,Z1687,(R u121 Z2522 121),Z3382⟩,⟨(R u70 Z1097 70),Z1866,(R u124 Z2693 124),Z3763⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u106 106),Z4058,(R (R Z471 u66 66) u106 106),(R (R Z471 u66 66) u106 106)⟩,Z1392,(R Z2217 u123 123),Z2856⟩,⟨⟨(R u71 Z720 71),Z4145,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u27 Z1540 27),Z2410,(R u57 Z3123 57)⟩,⟨Z937,Z1749,Z2579,Z3512⟩,⟨(R u71 Z1146 71),(R u70 Z1938 70),Z2755,Z3808⟩⟩,⟨⟨⟨(R (R Z526 u67 67) u91 91),Z4090,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,Z1457,(R u124 Z2268 124),(R Z2907 u128 128)⟩,⟨⟨Z775,Z4167,Z775,Z775⟩,(R Z1583 u91 91),Z2430,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z1000,(R Z1794 u67 67),(R Z2641 u123 123),Z3578⟩,⟨Z1198,(R u71 Z1991 71),Z2787,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4025,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1292,(R Z2059 u72 72),Z2812⟩,⟨⟨(R Z601 u5 5),(R (R Z4113 u42 42) u106 106),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1499,(R Z2327 u125 125),(R u121 Z2943 121)⟩,⟨Z847,(R Z1639 u128 128),(R Z2486 u128 128),Z3327⟩,⟨(R Z1051 u69 69),Z1836,(R u124 Z2678 124),Z3689⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4044,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u27 Z1347 27),Z2183,Z2840⟩,⟨⟨(R u70 Z673 70),Z4131,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1523,Z2382,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨(R Z894 u66 66),(R (R Z1718 u2 2) u42 42),(R u121 Z2529 121),Z3408⟩,⟨(R u70 Z1103 70),Z1884,Z2722,Z3780⟩⟩,⟨⟨⟨(R u27 Z477 27),Z4077,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1415,(R Z2222 u123 123),(R u64 Z2861 64)⟩,⟨⟨(R u71 Z727 71),Z4149,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u27 Z1547 27),Z2414,Z3204⟩,⟨(R (R Z950 u67 67) u91 91),Z1760,(R Z2589 u122 122),Z3545⟩,⟨(R u71 Z1153 71),(R u70 Z1946 70),Z2764,Z3827⟩⟩,⟨⟨⟨Z559,Z4094,Z559,Z559⟩,Z1466,Z2291,(R Z2911 u128 128)⟩,⟨Z784,Z1589,Z2434,(R u64 Z3266 64)⟩,⟨Z1004,(R Z1798 u67 67),(R Z2646 u123 123),Z3596⟩,⟨(R Z1210 u72 72),(R u71 Z1999 71),Z2792,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3883,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1223 57),Z2005,Z2800⟩,⟨⟨Z570,Z4100,Z570,Z570⟩,(R Z1478 u125 125),Z2304,(R u57 Z2918 57)⟩,⟨Z814,Z1616,Z2465,(R u64 Z3274 64)⟩,⟨(R Z1027 u5 5),Z1810,Z2653,Z3627⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4032,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1306,(R u57 Z2078 57),Z2818⟩,⟨⟨Z622,(R (R Z4118 u42 42) u106 106),Z622,Z622⟩,Z1510,Z2358,(R u57 Z2955 57)⟩,⟨Z860,(R u65 Z1675 65),(R u57 Z2496 57),Z3341⟩,⟨(R u6 Z1069 6),Z1844,(R u124 Z2684 124),Z3722⟩⟩,⟨⟨⟨Z424,Z4051,Z424,Z424⟩,(R u27 Z1378 27),Z2197,Z2846⟩,⟨⟨Z682,Z4136,Z682,Z682⟩,Z1530,Z2389,(R u57 Z3110 57)⟩,⟨Z902,(R (R Z1741 u66 66) u106 106),Z2562,Z3441⟩,⟨(R u7 Z1124 7),Z1895,(R Z2747 u125 125),Z3789⟩⟩,⟨⟨⟨(R u27 Z490 27),Z4082,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u124 Z1421 124),Z2241,Z2889⟩,⟨⟨Z739,Z4156,Z739,Z739⟩,Z1564,Z2420,(R (R Z3209 u122 122) u125 125)⟩,⟨Z977,Z1777,Z2615,Z3568⟩,⟨Z1181,Z1952,Z2780,Z3837⟩⟩⟩,⟨⟨⟨⟨Z161,Z4018,Z161,Z161⟩,(R u121 Z1251 121),(R Z2033 u8 8),Z2804⟩,⟨⟨Z577,Z4104,Z577,Z577⟩,Z1482,Z2313,(R u57 Z2923 57)⟩,⟨(R u65 Z828 65),Z1624,Z2472,(R u64 Z3284 64)⟩,⟨Z1035,Z1826,Z2660,Z3641⟩⟩,⟨⟨⟨Z391,(R (R Z4037 u42 42) u106 106),Z391,Z391⟩,(R Z1318 u122 122),(R u121 Z2102 121),Z2833⟩,⟨⟨Z633,Z4123,Z633,Z633⟩,Z1514,Z2369,(R u57 (R u27 Z3012 27) 57)⟩,⟨Z876,(R u65 Z1682 65),(R u57 Z2503 57),Z3373⟩,⟨(R u70 Z1091 70),Z1850,Z2689,Z3758⟩⟩,⟨⟨⟨Z453,Z4055,Z453,Z453⟩,Z1386,Z2205,Z2853⟩,⟨⟨Z709,Z4141,Z709,Z709⟩,Z1534,Z2399,(R u57 Z3117 57)⟩,⟨(R u27 Z916 27),(R (R Z1745 u66 66) u106 106),Z2567,Z3486⟩,⟨(R u71 Z1139 71),(R Z1903 u69 69),(R Z2752 u125 125),Z3803⟩⟩,⟨⟨⟨(R (R Z521 u67 67) u91 91),Z4086,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,Z1451,(R u124 Z2259 124),Z2901⟩,⟨⟨Z769,Z4161,Z769,Z769⟩,Z1576,Z2425,Z3237⟩,⟨Z992,Z1784,Z2626,Z3574⟩,⟨Z1193,(R u7 Z1976 7),Z2784,Z3847⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4022,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R Z1263 u91 91),Z2048,Z2808⟩,⟨⟨Z590,Z4108,Z590,Z590⟩,Z1488,(R Z2323 u125 125),(R u57 Z2928 57)⟩,⟨(R u65 Z835 65),(R Z1636 u128 128),Z2483,Z3320⟩,⟨Z1043,Z1830,(R u124 Z2675 124),Z3654⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4041,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u27 Z1344 27),(R u121 Z2109 121),Z2837⟩,⟨⟨(R u70 Z667 70),Z4127,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1519,(R Z2378 u106 106),(R u124 Z3098 124)⟩,⟨Z886,Z1693,(R u121 Z2523 121),Z3384⟩,⟨(R u70 Z1099 70),Z1869,Z2696,Z3775⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u106 106),Z4059,(R (R Z472 u66 66) u106 106),(R (R Z472 u66 66) u106 106)⟩,Z1412,(R Z2219 u123 123),Z2857⟩,⟨⟨(R u71 Z721 71),Z4146,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u27 Z1541 27),Z2411,(R u57 Z3124 57)⟩,⟨(R (R Z945 u67 67) u91 91),Z1751,Z2580,Z3515⟩,⟨(R u71 Z1148 71),(R u70 Z1940 70),Z2756,Z3817⟩⟩,⟨⟨⟨Z529,(R (R Z4091 u42 42) u106 106),Z529,Z529⟩,Z1460,(R u124 Z2269 124),Z2908⟩,⟨Z777,(R Z1585 u91 91),Z2431,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z1001,(R Z1795 u67 67),(R Z2642 u123 123),Z3579⟩,⟨Z1200,(R u71 Z1993 71),Z2788,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4026,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1293,(R Z2060 u72 72),Z2813⟩,⟨⟨Z610,(R (R Z4114 u42 42) u106 106),Z610,Z610⟩,Z1500,(R Z2328 u125 125),(R u121 Z2944 121)⟩,⟨Z849,(R u1 Z1644 1),(R Z2487 u128 128),Z3331⟩,⟨(R Z1053 u69 69),Z1837,Z2679,Z3716⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4046,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u27 Z1348 27),Z2191,Z2841⟩,⟨⟨(R u70 Z674 70),Z4132,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1525,Z2383,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨(R Z895 u66 66),Z1720,(R u121 Z2531 121),Z3417⟩,⟨Z1105,Z1886,Z2729,Z3783⟩⟩,⟨⟨⟨Z478,Z4078,Z478,Z478⟩,(R u124 Z1416 124),Z2223,(R u64 Z2874 64)⟩,⟨⟨(R u71 Z729 71),Z4151,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u27 Z1553 27),Z2415,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨Z951,Z1763,(R Z2591 u122 122),Z3546⟩,⟨(R u71 Z1155 71),(R u70 Z1947 70),Z2767,Z3828⟩⟩,⟨⟨⟨Z563,Z4095,Z563,Z563⟩,Z1468,Z2297,(R u57 Z2914 57)⟩,⟨(R Z786 u72 72),Z1595,Z2435,(R u64 Z3267 64)⟩,⟨Z1013,Z1799,Z2647,Z3598⟩,⟨(R Z1212 u72 72),(R u71 Z2000 71),Z2793,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z3884,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 Z1226 57),Z2011,Z2801⟩,⟨⟨Z571,Z4101,Z571,Z571⟩,(R Z1479 u125 125),Z2306,(R u57 Z2919 57)⟩,⟨(R u65 Z821 65),Z1618,Z2466,(R u64 Z3278 64)⟩,⟨Z1031,Z1823,Z2654,Z3629⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4034,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1307,(R u57 Z2080 57),Z2819⟩,⟨⟨Z625,(R (R Z4119 u42 42) u106 106),Z625,Z625⟩,Z1511,Z2359,(R (R Z2972 u42 42) u60 60)⟩,⟨Z863,(R u65 Z1676 65),(R u57 Z2497 57),Z3351⟩,⟨(R u6 Z1071 6),Z1846,Z2685,Z3724⟩⟩,⟨⟨⟨Z433,(R (R Z4052 u42 42) u106 106),Z433,Z433⟩,(R u27 Z1380 27),Z2198,Z2847⟩,⟨⟨Z686,Z4138,Z686,Z686⟩,Z1531,Z2393,(R u57 Z3111 57)⟩,⟨Z905,(R Z1742 u66 66),Z2563,Z3463⟩,⟨(R u7 Z1126 7),(R Z1900 u69 69),(R Z2748 u125 125),Z3791⟩⟩,⟨⟨⟨(R u27 Z493 27),Z4083,(R u27 Z493 27),(R u27 Z493 27)⟩,(R Z1422 u91 91),Z2254,Z2891⟩,⟨⟨Z746,Z4157,Z746,Z746⟩,Z1569,Z2421,Z3211⟩,⟨Z979,Z1778,Z2616,Z3569⟩,⟨(R Z1184 u8 8),Z1958,Z2781,Z3839⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4019,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u121 Z1252 121),Z2042,Z2805⟩,⟨⟨Z578,Z4105,Z578,Z578⟩,Z1485,Z2315,(R u57 Z2925 57)⟩,⟨(R u65 Z830 65),Z1625,Z2474,Z3317⟩,⟨Z1037,Z1827,Z2663,Z3644⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4038,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1319 u122 122),(R u121 Z2104 121),Z2834⟩,⟨⟨(R u6 Z650 6),Z4124,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1516,Z2371,(R u57 Z3013 57)⟩,⟨Z880,(R u65 Z1684 65),(R u121 Z2516 121),Z3375⟩,⟨(R u70 Z1093 70),Z1851,(R u124 Z2690 124),Z3760⟩⟩,⟨⟨⟨Z459,Z4056,Z459,Z459⟩,Z1387,Z2207,Z2854⟩,⟨⟨(R u71 Z714 71),Z4142,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u27 Z1535 27),Z2401,(R u57 Z3118 57)⟩,⟨Z925,Z1746,Z2570,Z3508⟩,⟨(R u71 Z1142 71),Z1905,Z2753,Z3805⟩⟩,⟨⟨⟨(R (R Z524 u67 67) u91 91),Z4088,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,Z1453,(R u124 Z2266 124),Z2904⟩,⟨⟨Z771,Z4163,Z771,Z771⟩,(R Z1581 u91 91),Z2427,Z3257⟩,⟨Z994,Z1786,Z2627,Z3575⟩,⟨Z1194,(R u7 Z1977 7),Z2785,Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4023,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1269,Z2051,Z2810⟩,⟨⟨Z596,Z4109,Z596,Z596⟩,Z1492,(R Z2325 u125 125),(R u57 Z2929 57)⟩,⟨Z840,(R Z1637 u128 128),(R Z2484 u128 128),Z3321⟩,⟨Z1045,Z1831,Z2676,Z3656⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4042,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u27 Z1345 27),(R Z2112 u106 106),Z2838⟩,⟨⟨(R u70 Z668 70),Z4128,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1520,(R Z2380 u106 106),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨Z889,Z1696,(R u121 Z2525 121),Z3385⟩,⟨(R u70 Z1100 70),Z1880,Z2700,Z3776⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u106 106),Z4061,(R (R Z473 u66 66) u106 106),(R (R Z473 u66 66) u106 106)⟩,Z1413,(R Z2220 u123 123),Z2858⟩,⟨⟨(R u71 Z723 71),Z4147,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u27 Z1545 27),Z2412,Z3158⟩,⟨(R (R Z948 u67 67) u91 91),Z1752,Z2583,Z3517⟩,⟨(R u71 Z1150 71),(R u70 Z1941 70),Z2758,Z3823⟩⟩,⟨⟨⟨Z550,Z4092,Z550,Z550⟩,Z1462,(R Z2271 u106 106),(R Z2909 u128 128)⟩,⟨Z778,(R Z1586 u91 91),Z2432,(R (R Z3262 u123 123) u128 128)⟩,⟨Z1002,(R Z1796 u67 67),(R Z2644 u123 123),Z3591⟩,⟨Z1204,(R u71 Z1994 71),Z2790,Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4027,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1296,(R Z2061 u72 72),Z2814⟩,⟨⟨Z612,(R (R Z4115 u42 42) u106 106),Z612,Z612⟩,Z1505,Z2329,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨Z854,Z1661,Z2488,Z3335⟩,⟨(R Z1054 u69 69),Z1839,Z2680,Z3718⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4047,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1375,Z2193,Z2843⟩,⟨⟨(R u70 Z676 70),Z4133,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1526,Z2384,(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨(R Z896 u66 66),Z1722,(R u121 Z2532 121),Z3433⟩,⟨Z1110,Z1889,Z2730,Z3784⟩⟩,⟨⟨⟨(R u27 Z480 27),(R (R Z4079 u42 42) u106 106),(R u27 Z480 27),(R u27 Z480 27)⟩,(R u124 Z1417 124),Z2228,Z2882⟩,⟨⟨(R u71 Z730 71),Z4152,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1558,Z2416,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨Z973,(R Z1768 u3 3),(R Z2592 u122 122),Z3563⟩,⟨(R u71 Z1156 71),(R u70 Z1949 70),Z2768,Z3830⟩⟩,⟨⟨⟨Z566,Z4096,Z566,Z566⟩,Z1471,Z2298,(R u57 Z2915 57)⟩,⟨(R Z787 u72 72),(R u64 Z1607 64),Z2457,(R u64 Z3268 64)⟩,⟨Z1019,Z1800,Z2648,Z3610⟩,⟨(R Z1215 u72 72),(R u71 Z2002 71),Z2794,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1831831 ok1831831)
